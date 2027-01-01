/*
 * _wave25_ape2_3step_kernel.c
 *
 * Wave 25 Rank-#1 Pillar-4 C Kernel:
 *   - FIRST-EVER 3-Step Iterated 3D-Smeared `ape2^3` (16^4 -> 8^4 -> 4^4 -> 2^4)
 *     for 4D SU(2), 4D O(2), and 4D U(1)!
 *   - Fast 2-Step Iterated 3D-Smeared `ape2^2` (12^4 -> 6^4 -> 3^4) for subcritical
 *     alpha = 1.0 vs alpha = 4.0 comparison!
 *   - Exact 1e-15 gauge covariance, exact w_st = 0 str2^3 reduction, AND exact
 *     3-step b_0 = 0, w_st = 0.25 cold-start joint-Gibbs detailed-balance self-test!
 *
 * Strictly confined to mass_gap_swarm_20261221/route_f_formal_comp/.
 */

#include <math.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

/* ======================= RNG (xoshiro256**) ======================= */
typedef struct {
    uint64_t s[4];
    int has_gauss;
    double gauss_spare;
} rng_t;

static inline uint64_t splitmix64(uint64_t *x) {
    uint64_t z = (*x += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

static void rng_init(rng_t *r, uint64_t seed) {
    uint64_t x = seed ^ 0x7e4d29a1c8b350f7ULL;
    for (int i = 0; i < 4; i++) r->s[i] = splitmix64(&x);
    r->has_gauss = 0;
    r->gauss_spare = 0.0;
}

static inline uint64_t rotl64(const uint64_t x, int k) { return (x << k) | (x >> (64 - k)); }

static inline uint64_t rng_u64(rng_t *r) {
    const uint64_t res = rotl64(r->s[1] * 5, 7) * 9;
    const uint64_t t = r->s[1] << 17;
    r->s[2] ^= r->s[0]; r->s[3] ^= r->s[1]; r->s[1] ^= r->s[2]; r->s[0] ^= r->s[3];
    r->s[2] ^= t; r->s[3] = rotl64(r->s[3], 45);
    return res;
}

static inline double rng_u01(rng_t *r) { return (rng_u64(r) >> 11) * (1.0 / 9007199254740992.0); }
static inline double rng_u01_pos(rng_t *r) { double u = rng_u01(r); return (u < 1e-16) ? 1e-16 : u; }

static inline double rng_normal(rng_t *r) {
    if (r->has_gauss) { r->has_gauss = 0; return r->gauss_spare; }
    double rad = sqrt(-2.0 * log(rng_u01_pos(r)));
    double ang = 2.0 * M_PI * rng_u01(r);
    r->gauss_spare = rad * sin(ang);
    r->has_gauss = 1;
    return rad * cos(ang);
}

/* ======================= Group Algebra & Exact Polar Projections ======================= */
typedef struct { double a0, a1, a2, a3; } su2_t;
typedef struct { int s; double th; } o2_t;
typedef struct { double c, s; } u1mat_t;
typedef struct { double a, b, c, d; } o2mat_t;

static inline double wrap_pi(double x) {
    while (x >  M_PI) x -= 2.0 * M_PI;
    while (x < -M_PI) x += 2.0 * M_PI;
    return x;
}

static inline su2_t su2_mul(su2_t a, su2_t b) {
    return (su2_t){
        a.a0*b.a0 - a.a1*b.a1 - a.a2*b.a2 - a.a3*b.a3,
        a.a0*b.a1 + a.a1*b.a0 + a.a2*b.a3 - a.a3*b.a2,
        a.a0*b.a2 - a.a1*b.a3 + a.a2*b.a0 + a.a3*b.a1,
        a.a0*b.a3 + a.a1*b.a2 - a.a2*b.a1 + a.a3*b.a0
    };
}
static inline su2_t su2_dag(su2_t a) { return (su2_t){a.a0, -a.a1, -a.a2, -a.a3}; }
static inline su2_t su2_mul_dag(su2_t a, su2_t b) { return su2_mul(a, su2_dag(b)); }
static inline su2_t su2_dag_mul(su2_t a, su2_t b) { return su2_mul(su2_dag(a), b); }
static inline su2_t su2_add(su2_t a, su2_t b) { return (su2_t){a.a0+b.a0, a.a1+b.a1, a.a2+b.a2, a.a3+b.a3}; }
static inline su2_t su2_sub(su2_t a, su2_t b) { return (su2_t){a.a0-b.a0, a.a1-b.a1, a.a2-b.a2, a.a3-b.a3}; }
static inline su2_t su2_scale(su2_t a, double c) { return (su2_t){c*a.a0, c*a.a1, c*a.a2, c*a.a3}; }
static inline double su2_dot(su2_t a, su2_t b) { return a.a0*b.a0 + a.a1*b.a1 + a.a2*b.a2 + a.a3*b.a3; }
static inline double su2_norm(su2_t a) { return sqrt(su2_dot(a, a)); }

static inline su2_t su2_proj(su2_t m) {
    double n = su2_norm(m);
    if (n > 1e-14) return su2_scale(m, 1.0 / n);
    return (su2_t){1.0, 0.0, 0.0, 0.0};
}

static inline o2_t o2_mul(o2_t a, o2_t b) {
    return (o2_t){ a.s ^ b.s, wrap_pi((b.s ? -a.th : a.th) + b.th) };
}
static inline o2_t o2_inv(o2_t a) { return (o2_t){ a.s, a.s ? a.th : -a.th }; }

static inline void o2_add_field(double H[4], o2_t W, double coeff) {
    if (W.s == 0) { H[0] += coeff * cos(W.th); H[1] -= coeff * sin(W.th); }
    else          { H[2] += coeff * cos(W.th); H[3] += coeff * sin(W.th); }
}

static inline double o2_dot_elem(o2_t V, o2_t B) {
    o2_t d = o2_mul(o2_inv(V), B);
    return (d.s == 0) ? cos(d.th) : 0.0;
}

static inline double o2_dot_field(o2_t U, const double H[4]) {
    if (U.s == 0) return H[0] * cos(U.th) + H[1] * sin(U.th);
    else          return H[2] * cos(U.th) + H[3] * sin(U.th);
}

static inline void o2mat_add(o2mat_t *M, o2_t g, double w) {
    if (g.s == 0) { M->a += w * cos(g.th); M->b += w * sin(g.th); }
    else          { M->c += w * cos(g.th); M->d += w * sin(g.th); }
}

static inline o2mat_t o2mat_sub(o2mat_t M, o2_t g, double w) {
    if (g.s == 0) { M.a -= w * cos(g.th); M.b -= w * sin(g.th); }
    else          { M.c -= w * cos(g.th); M.d -= w * sin(g.th); }
    return M;
}

static inline o2mat_t o2mat_plus(o2mat_t M, o2_t g, double w) {
    if (g.s == 0) { M.a += w * cos(g.th); M.b += w * sin(g.th); }
    else          { M.c += w * cos(g.th); M.d += w * sin(g.th); }
    return M;
}

static inline double o2mat_norm(o2mat_t M) {
    double rp = sqrt(M.a*M.a + M.b*M.b);
    double rm = sqrt(M.c*M.c + M.d*M.d);
    return (rp >= rm) ? rp : rm;
}

static inline o2_t o2_proj(o2mat_t M) {
    double rp = sqrt(M.a*M.a + M.b*M.b);
    double rm = sqrt(M.c*M.c + M.d*M.d);
    if (rp >= rm) {
        if (rp > 1e-14) return (o2_t){0, atan2(M.b, M.a)};
        return (o2_t){0, 0.0};
    } else {
        if (rm > 1e-14) return (o2_t){1, atan2(M.d, M.c)};
        return (o2_t){1, 0.0};
    }
}

static inline double u1_proj(u1mat_t M) {
    double n = sqrt(M.c*M.c + M.s*M.s);
    return (n > 1e-14) ? atan2(M.s, M.c) : 0.0;
}

/* ======================= Exact Heat-Bath Samplers ======================= */
static su2_t su2_sample_hb(rng_t *r, double kappa) {
    if (kappa < 1e-7) {
        su2_t q = {rng_normal(r), rng_normal(r), rng_normal(r), rng_normal(r)};
        return su2_scale(q, 1.0 / su2_norm(q));
    }
    double x0;
    if (kappa < 1.2) {
        double em = exp(-kappa), ep = exp(kappa), span = ep - em;
        for (;;) {
            x0 = log(em + rng_u01(r) * span) / kappa;
            if (x0 < -1.0) x0 = -1.0;
            if (x0 >  1.0) x0 =  1.0;
            double v = rng_u01(r);
            if (v * v <= 1.0 - x0 * x0) break;
        }
    } else {
        double lam2;
        for (;;) {
            double r1 = rng_u01_pos(r), r2 = rng_u01_pos(r);
            double c3 = cos(2.0 * M_PI * rng_u01(r));
            lam2 = -(log(r1) + c3 * c3 * log(r2)) / (2.0 * kappa);
            if (lam2 > 1.0) continue;
            double u = rng_u01(r);
            if (u * u <= 1.0 - lam2) break;
        }
        x0 = 1.0 - 2.0 * lam2;
    }
    double rad = sqrt(fmax(0.0, 1.0 - x0 * x0));
    double v1 = rng_normal(r), v2 = rng_normal(r), v3 = rng_normal(r);
    double vn = sqrt(v1*v1 + v2*v2 + v3*v3);
    if (vn < 1e-15) return (su2_t){x0, rad, 0.0, 0.0};
    double sc = rad / vn;
    return (su2_t){x0, sc*v1, sc*v2, sc*v3};
}

static double sample_vonmises(rng_t *r, double kappa) {
    if (kappa < 1e-2) {
        for (;;) {
            double th = (2.0 * rng_u01(r) - 1.0) * M_PI;
            if (rng_u01(r) <= exp(kappa * (cos(th) - 1.0))) return th;
        }
    }
    double tau = 1.0 + sqrt(1.0 + 4.0 * kappa * kappa);
    double rho = (tau - sqrt(2.0 * tau)) / (2.0 * kappa);
    double rv = (1.0 + rho * rho) / (2.0 * rho);
    for (;;) {
        double z = cos(M_PI * rng_u01(r));
        double f = (1.0 + rv * z) / (rv + z);
        double c = kappa * (rv - f);
        double u2 = rng_u01_pos(r);
        if (c * (2.0 - c) - u2 > 0.0 || log(c / u2) + 1.0 - c >= 0.0) {
            double fcl = f < -1.0 ? -1.0 : (f > 1.0 ? 1.0 : f);
            return (rng_u01(r) > 0.5 ? 1.0 : -1.0) * acos(fcl);
        }
    }
}

static double log_i0(double x) {
    double ax = fabs(x);
    if (ax < 3.75) {
        double y = (ax / 3.75); y *= y;
        return log(1.0 + y*(3.5156229 + y*(3.0899424 + y*(1.2067492 + y*(0.2659732 + y*(0.0360768 + y*0.0045813))))));
    } else {
        double y = 3.75 / ax;
        double p = 0.39894228 + y*(0.01328592 + y*(0.00225319 + y*(-0.00157565
                   + y*(0.00916281 + y*(-0.02057706 + y*(0.02635537 + y*(-0.01647633 + y*0.00392377)))))));
        return ax - 0.5 * log(ax) + log(p);
    }
}

static o2_t o2_sample_from_vec(rng_t *r, const double H[4]) {
    double kp = sqrt(H[0]*H[0] + H[1]*H[1]);
    double km = sqrt(H[2]*H[2] + H[3]*H[3]);
    double lp = log_i0(kp), lm = log_i0(km);
    double mx = (lp > lm) ? lp : lm;
    double wp = exp(lp - mx), wm = exp(lm - mx);
    if (rng_u01(r) < wp / (wp + wm)) {
        double phi0 = (kp > 1e-14) ? atan2(H[1], H[0]) : 0.0;
        return (o2_t){0, wrap_pi(phi0 + sample_vonmises(r, kp))};
    } else {
        double phi1 = (km > 1e-14) ? atan2(H[3], H[2]) : 0.0;
        return (o2_t){1, wrap_pi(phi1 + sample_vonmises(r, km))};
    }
}

/* ======================= Lattice & Exact 3D-Smeared ape2 Map ======================= */
typedef struct {
    int L, V;
    int *up;
    int *dn;
    int *par;
    int *coords;
} lat_t;

static inline int l_idx(int L, int x0, int x1, int x2, int x3) {
    return ((x0 * L + x1) * L + x2) * L + x3;
}

static void lat_init(lat_t *lat, int L) {
    lat->L = L;
    lat->V = L * L * L * L;
    lat->up = (int *)malloc((size_t)lat->V * 4 * sizeof(int));
    lat->dn = (int *)malloc((size_t)lat->V * 4 * sizeof(int));
    lat->par = (int *)malloc((size_t)lat->V * sizeof(int));
    lat->coords = (int *)malloc((size_t)lat->V * 4 * sizeof(int));
    for (int x0 = 0; x0 < L; x0++)
    for (int x1 = 0; x1 < L; x1++)
    for (int x2 = 0; x2 < L; x2++)
    for (int x3 = 0; x3 < L; x3++) {
        int id = l_idx(L, x0, x1, x2, x3);
        int c[4] = {x0, x1, x2, x3};
        lat->par[id] = (x0 + x1 + x2 + x3) & 1;
        for (int mu = 0; mu < 4; mu++) {
            lat->coords[4*id + mu] = c[mu];
            int cp[4] = {c[0], c[1], c[2], c[3]}; cp[mu] = (cp[mu] + 1) % L;
            int cm[4] = {c[0], c[1], c[2], c[3]}; cm[mu] = (cm[mu] + L - 1) % L;
            lat->up[4*id + mu] = l_idx(L, cp[0], cp[1], cp[2], cp[3]);
            lat->dn[4*id + mu] = l_idx(L, cm[0], cm[1], cm[2], cm[3]);
        }
    }
}

static void lat_free(lat_t *lat) {
    free(lat->up); free(lat->dn); free(lat->par); free(lat->coords);
}

typedef struct {
    int len;
    int lnk[4];
    int dag[4];
    double w;
} ape_path_t;

typedef struct {
    int e;
    int p_idx;
    int pos;
} ape_inc_t;

typedef struct {
    int Nf, Nc;
    double w_st;
    ape_path_t *paths;
    int *inc_off;
    ape_inc_t *inc_list;
} ape2_t;

static void build_ape2(const lat_t *flat, const lat_t *clat, double w_st, ape2_t *m) {
    m->Nf = 4 * flat->V;
    m->Nc = 4 * clat->V;
    m->w_st = w_st;
    m->paths = (ape_path_t *)malloc((size_t)m->Nc * 7 * sizeof(ape_path_t));

    int *cnt = (int *)calloc((size_t)m->Nf, sizeof(int));
    for (int X = 0; X < clat->V; X++) {
        int x0 = l_idx(flat->L, 2*clat->coords[4*X+0], 2*clat->coords[4*X+1],
                       2*clat->coords[4*X+2], 2*clat->coords[4*X+3]);
        for (int mu = 0; mu < 4; mu++) {
            int e = 4 * X + mu;
            int x1 = flat->up[4*x0 + mu];
            int x2 = flat->up[4*x1 + mu];
            ape_path_t *ep = m->paths + 7 * e;
            ep[0].len = 2; ep[0].w = 1.0;
            ep[0].lnk[0] = 4*x0 + mu; ep[0].dag[0] = 0;
            ep[0].lnk[1] = 4*x1 + mu; ep[0].dag[1] = 0;
            ep[0].lnk[2] = ep[0].lnk[3] = -1; ep[0].dag[2] = ep[0].dag[3] = 0;
            int pi = 1;
            for (int nu = 0; nu < 4; nu++) {
                if (nu == mu) continue;
                int x0p = flat->up[4*x0 + nu];
                int x1p = flat->up[4*x1 + nu];
                ep[pi].len = 4; ep[pi].w = w_st;
                ep[pi].lnk[0] = 4*x0  + nu; ep[pi].dag[0] = 0;
                ep[pi].lnk[1] = 4*x0p + mu; ep[pi].dag[1] = 0;
                ep[pi].lnk[2] = 4*x1p + mu; ep[pi].dag[2] = 0;
                ep[pi].lnk[3] = 4*x2  + nu; ep[pi].dag[3] = 1;
                pi++;
                int x0m = flat->dn[4*x0 + nu];
                int x1m = flat->dn[4*x1 + nu];
                int x2m = flat->dn[4*x2 + nu];
                ep[pi].len = 4; ep[pi].w = w_st;
                ep[pi].lnk[0] = 4*x0m + nu; ep[pi].dag[0] = 1;
                ep[pi].lnk[1] = 4*x0m + mu; ep[pi].dag[1] = 0;
                ep[pi].lnk[2] = 4*x1m + mu; ep[pi].dag[2] = 0;
                ep[pi].lnk[3] = 4*x2m + nu; ep[pi].dag[3] = 0;
                pi++;
            }
            int np = (w_st == 0.0) ? 1 : 7;
            for (int p = 0; p < np; p++)
                for (int k = 0; k < ep[p].len; k++)
                    cnt[ep[p].lnk[k]]++;
        }
    }

    m->inc_off = (int *)malloc((size_t)(m->Nf + 1) * sizeof(int));
    m->inc_off[0] = 0;
    for (int u = 0; u < m->Nf; u++) m->inc_off[u + 1] = m->inc_off[u] + cnt[u];
    m->inc_list = (ape_inc_t *)malloc((size_t)m->inc_off[m->Nf] * sizeof(ape_inc_t));
    int *cur = (int *)malloc((size_t)m->Nf * sizeof(int));
    memcpy(cur, m->inc_off, (size_t)m->Nf * sizeof(int));

    int np = (w_st == 0.0) ? 1 : 7;
    for (int e = 0; e < m->Nc; e++) {
        const ape_path_t *ep = m->paths + 7 * e;
        for (int p = 0; p < np; p++)
            for (int k = 0; k < ep[p].len; k++) {
                int u = ep[p].lnk[k];
                m->inc_list[cur[u]++] = (ape_inc_t){ e, p, k };
            }
    }
    free(cnt);
    free(cur);
}

static void free_ape2(ape2_t *m) {
    free(m->paths); free(m->inc_off); free(m->inc_list);
}

/* ======================= Path & Block Evaluation Helpers ======================= */
static inline su2_t eval_path_su2(const ape_path_t *pt, const su2_t *U) {
    su2_t acc = pt->dag[0] ? su2_dag(U[pt->lnk[0]]) : U[pt->lnk[0]];
    for (int k = 1; k < pt->len; k++) {
        su2_t g = pt->dag[k] ? su2_dag(U[pt->lnk[k]]) : U[pt->lnk[k]];
        acc = su2_mul(acc, g);
    }
    return acc;
}

static inline su2_t eval_M_su2(const ape2_t *m, const su2_t *U, int e) {
    const ape_path_t *ep = m->paths + 7 * e;
    su2_t M = eval_path_su2(&ep[0], U);
    if (m->w_st != 0.0) {
        for (int p = 1; p < 7; p++)
            M = su2_add(M, su2_scale(eval_path_su2(&ep[p], U), ep[p].w));
    }
    return M;
}

static inline void eval_LR_su2(const ape_path_t *pt, int pos, const su2_t *U, su2_t *L, su2_t *R) {
    su2_t l = {1.0, 0.0, 0.0, 0.0}, r = {1.0, 0.0, 0.0, 0.0};
    for (int k = 0; k < pos; k++) {
        su2_t g = pt->dag[k] ? su2_dag(U[pt->lnk[k]]) : U[pt->lnk[k]];
        l = su2_mul(l, g);
    }
    for (int k = pos + 1; k < pt->len; k++) {
        su2_t g = pt->dag[k] ? su2_dag(U[pt->lnk[k]]) : U[pt->lnk[k]];
        r = su2_mul(r, g);
    }
    *L = l; *R = r;
}

static inline double eval_path_u1(const ape_path_t *pt, const double *U) {
    double a = 0.0;
    for (int k = 0; k < pt->len; k++) a += pt->dag[k] ? -U[pt->lnk[k]] : U[pt->lnk[k]];
    return a;
}

static inline u1mat_t eval_M_u1(const ape2_t *m, const double *U, int e) {
    const ape_path_t *ep = m->paths + 7 * e;
    double a0 = eval_path_u1(&ep[0], U);
    u1mat_t M = { cos(a0), sin(a0) };
    if (m->w_st != 0.0) {
        for (int p = 1; p < 7; p++) {
            double ap = eval_path_u1(&ep[p], U);
            M.c += ep[p].w * cos(ap);
            M.s += ep[p].w * sin(ap);
        }
    }
    return M;
}

static inline double eval_rest_ang_u1(const ape_path_t *pt, int pos, const double *U) {
    double a = 0.0;
    for (int k = 0; k < pt->len; k++) {
        if (k == pos) continue;
        a += pt->dag[k] ? -U[pt->lnk[k]] : U[pt->lnk[k]];
    }
    return a;
}

static inline o2_t eval_path_o2(const ape_path_t *pt, const o2_t *U) {
    o2_t acc = pt->dag[0] ? o2_inv(U[pt->lnk[0]]) : U[pt->lnk[0]];
    for (int k = 1; k < pt->len; k++) {
        o2_t g = pt->dag[k] ? o2_inv(U[pt->lnk[k]]) : U[pt->lnk[k]];
        acc = o2_mul(acc, g);
    }
    return acc;
}

static inline o2mat_t eval_M_o2(const ape2_t *m, const o2_t *U, int e) {
    const ape_path_t *ep = m->paths + 7 * e;
    o2mat_t M = {0.0, 0.0, 0.0, 0.0};
    o2mat_add(&M, eval_path_o2(&ep[0], U), 1.0);
    if (m->w_st != 0.0) {
        for (int p = 1; p < 7; p++)
            o2mat_add(&M, eval_path_o2(&ep[p], U), ep[p].w);
    }
    return M;
}

static inline void eval_LR_o2(const ape_path_t *pt, int pos, const o2_t *U, o2_t *L, o2_t *R) {
    o2_t l = {0, 0.0}, r = {0, 0.0};
    for (int k = 0; k < pos; k++) {
        o2_t g = pt->dag[k] ? o2_inv(U[pt->lnk[k]]) : U[pt->lnk[k]];
        l = o2_mul(l, g);
    }
    for (int k = pos + 1; k < pt->len; k++) {
        o2_t g = pt->dag[k] ? o2_inv(U[pt->lnk[k]]) : U[pt->lnk[k]];
        r = o2_mul(r, g);
    }
    *L = l; *R = r;
}

/* ======================= Plaquette Staples ======================= */
static inline su2_t su2_plaq_staple(const lat_t *lat, const su2_t *U, int x, int mu) {
    su2_t H = {0, 0, 0, 0};
    int xpm = lat->up[4*x + mu];
    for (int nu = 0; nu < 4; nu++) {
        if (nu == mu) continue;
        int xpn = lat->up[4*x + nu];
        su2_t Wf = su2_mul_dag(su2_mul_dag(U[4*xpm + nu], U[4*xpn + mu]), U[4*x + nu]);
        int xmn = lat->dn[4*x + nu];
        int xpmmn = lat->dn[4*xpm + nu];
        su2_t Wb = su2_mul(su2_mul_dag(su2_dag(U[4*xpmmn + nu]), U[4*xmn + mu]), U[4*xmn + nu]);
        H = su2_add(H, su2_add(su2_dag(Wf), su2_dag(Wb)));
    }
    return H;
}

static inline void u1_plaq_staple(const lat_t *lat, const double *th, int x, int mu, double *Hc, double *Hs) {
    double c = 0.0, s = 0.0;
    int xpm = lat->up[4*x + mu];
    for (int nu = 0; nu < 4; nu++) {
        if (nu == mu) continue;
        int xpn = lat->up[4*x + nu];
        double af = th[4*xpm + nu] - th[4*xpn + mu] - th[4*x + nu];
        c += cos(af); s -= sin(af);
        int xmn = lat->dn[4*x + nu];
        int xpmmn = lat->dn[4*xpm + nu];
        double ab = -th[4*xpmmn + nu] - th[4*xmn + mu] + th[4*xmn + nu];
        c += cos(ab); s -= sin(ab);
    }
    *Hc = c; *Hs = s;
}

static inline void o2_plaq_staple(const lat_t *lat, const o2_t *U, int x, int mu, double H[4]) {
    H[0] = H[1] = H[2] = H[3] = 0.0;
    int xpm = lat->up[4*x + mu];
    for (int nu = 0; nu < 4; nu++) {
        if (nu == mu) continue;
        int xpn = lat->up[4*x + nu];
        o2_t Wf = o2_mul(o2_mul(U[4*xpm + nu], o2_inv(U[4*xpn + mu])), o2_inv(U[4*x + nu]));
        int xmn = lat->dn[4*x + nu];
        int xpmmn = lat->dn[4*xpm + nu];
        o2_t Wb = o2_mul(o2_mul(o2_inv(U[4*xpmmn + nu]), o2_inv(U[4*xmn + mu])), U[4*xmn + nu]);
        o2_add_field(H, Wf, 1.0);
        o2_add_field(H, Wb, 1.0);
    }
}

/* ======================= Exact Detailed-Balance Sweeps ======================= */
static void sweep_su2_ape_layer(
    const lat_t *lat, const ape2_t *m_dn, const ape2_t *m_up,
    const su2_t *V_dn, su2_t *U, const su2_t *V_up, const double *V_up_sgn,
    double b0, double k_dn, double k_up, int or_only_unpinned, int n_hit,
    rng_t *rng, double *acc_hits, double *tot_hits
) {
    for (int p = 0; p < 2; p++)
    for (int mu = 0; mu < 4; mu++)
    for (int x = 0; x < lat->V; x++) {
        if (lat->par[x] != p) continue;
        int u = 4 * x + mu;
        int i0 = m_up->inc_off[u], i1 = m_up->inc_off[u + 1];
        int n_inc = i1 - i0;
        if (or_only_unpinned && n_inc > 0 && k_up > 0.0) continue;

        su2_t H_base = {0.0, 0.0, 0.0, 0.0};
        if (b0 > 0.0) H_base = su2_scale(su2_plaq_staple(lat, U, x, mu), b0);
        if (m_dn != NULL && k_dn > 0.0) {
            su2_t B_dn = su2_proj(eval_M_su2(m_dn, V_dn, u));
            H_base = su2_add(H_base, su2_scale(B_dn, k_dn));
        }

        if (n_inc == 0 || k_up <= 0.0) {
            double nrm = su2_norm(H_base);
            if (or_only_unpinned) {
                if (nrm > 1e-12) {
                    su2_t Hhat = su2_scale(H_base, 1.0 / nrm);
                    double d = su2_dot(U[u], Hhat);
                    U[u] = su2_sub(su2_scale(Hhat, 2.0 * d), U[u]);
                    double un = su2_norm(U[u]);
                    if (un > 1e-12) U[u] = su2_scale(U[u], 1.0 / un);
                }
            } else {
                su2_t X = su2_sample_hb(rng, nrm);
                U[u] = (nrm > 1e-12) ? su2_mul(X, su2_scale(H_base, 1.0 / nrm)) : X;
            }
            continue;
        }

        su2_t M_rest[8], L_arr[8], R_arr[8], Ve_arr[8];
        double w_arr[8];
        int dag_arr[8];
        su2_t H_lin_pin = {0.0, 0.0, 0.0, 0.0};
        double S_old = 0.0;
        for (int k = 0; k < n_inc; k++) {
            ape_inc_t inc = m_up->inc_list[i0 + k];
            const ape_path_t *pt = m_up->paths + 7 * inc.e + inc.p_idx;
            su2_t M_full = eval_M_su2(m_up, U, inc.e);
            su2_t L, R;
            eval_LR_su2(pt, inc.pos, U, &L, &R);
            int isd = pt->dag[inc.pos];
            su2_t Ug = isd ? su2_dag(U[u]) : U[u];
            su2_t term_old = su2_scale(su2_mul(su2_mul(L, Ug), R), pt->w);
            M_rest[k] = su2_sub(M_full, term_old);
            L_arr[k] = L; R_arr[k] = R; w_arr[k] = pt->w; dag_arr[k] = isd;
            su2_t Ve = (V_up != NULL) ? V_up[inc.e] : (su2_t){V_up_sgn[inc.e], 0.0, 0.0, 0.0};
            Ve_arr[k] = Ve;
            S_old += k_up * su2_dot(Ve, su2_proj(M_full));
            double denom = (m_up->w_st == 0.0) ? 1.0 : fmax(0.5, su2_norm(M_rest[k]));
            double sc = k_up * pt->w / denom;
            su2_t f_lin = isd ? su2_mul(su2_mul_dag(R, Ve), L)
                              : su2_mul_dag(su2_dag_mul(L, Ve), R);
            H_lin_pin = su2_add(H_lin_pin, su2_scale(f_lin, sc));
        }

        su2_t H_tot = su2_add(H_base, H_lin_pin);
        double nrm_tot = su2_norm(H_tot);
        su2_t H_hat = (nrm_tot > 1e-12) ? su2_scale(H_tot, 1.0 / nrm_tot) : (su2_t){1.0, 0.0, 0.0, 0.0};
        double lin_old = su2_dot(U[u], H_lin_pin);

        int hits = (m_up->w_st == 0.0) ? 1 : n_hit;
        for (int h = 0; h < hits; h++) {
            su2_t X = su2_sample_hb(rng, nrm_tot);
            su2_t Up = (nrm_tot > 1e-12) ? su2_mul(X, H_hat) : X;
            if (m_up->w_st == 0.0) {
                U[u] = Up;
                (*acc_hits) += 1.0; (*tot_hits) += 1.0;
                break;
            }
            double S_new = 0.0;
            for (int k = 0; k < n_inc; k++) {
                su2_t Ug = dag_arr[k] ? su2_dag(Up) : Up;
                su2_t M_new = su2_add(M_rest[k], su2_scale(su2_mul(su2_mul(L_arr[k], Ug), R_arr[k]), w_arr[k]));
                S_new += k_up * su2_dot(Ve_arr[k], su2_proj(M_new));
            }
            double lin_new = su2_dot(Up, H_lin_pin);
            double dE = (S_new - lin_new) - (S_old - lin_old);
            (*tot_hits) += 1.0;
            if (dE >= 0.0 || rng_u01(rng) < exp(dE)) {
                U[u] = Up;
                S_old = S_new;
                lin_old = lin_new;
                (*acc_hits) += 1.0;
            }
        }
    }
}

static void sweep_u1_ape_layer(
    const lat_t *lat, const ape2_t *m_dn, const ape2_t *m_up,
    const double *V_dn, double *U, const double *V_up, const double *V_up_sgn,
    double b0, double k_dn, double k_up, int or_only_unpinned, int n_hit,
    rng_t *rng, double *acc_hits, double *tot_hits
) {
    for (int p = 0; p < 2; p++)
    for (int mu = 0; mu < 4; mu++)
    for (int x = 0; x < lat->V; x++) {
        if (lat->par[x] != p) continue;
        int u = 4 * x + mu;
        int i0 = m_up->inc_off[u], i1 = m_up->inc_off[u + 1];
        int n_inc = i1 - i0;
        if (or_only_unpinned && n_inc > 0 && k_up > 0.0) continue;

        double Hbc = 0.0, Hbs = 0.0;
        if (b0 > 0.0) { u1_plaq_staple(lat, U, x, mu, &Hbc, &Hbs); Hbc *= b0; Hbs *= b0; }
        if (m_dn != NULL && k_dn > 0.0) {
            double b_ang = u1_proj(eval_M_u1(m_dn, V_dn, u));
            Hbc += k_dn * cos(b_ang); Hbs += k_dn * sin(b_ang);
        }

        if (n_inc == 0 || k_up <= 0.0) {
            double kap = sqrt(Hbc*Hbc + Hbs*Hbs);
            double phi0 = (kap > 1e-14) ? atan2(Hbs, Hbc) : 0.0;
            if (or_only_unpinned) { if (kap > 1e-14) U[u] = wrap_pi(2.0 * phi0 - U[u]); }
            else                  { U[u] = wrap_pi(phi0 + sample_vonmises(rng, kap)); }
            continue;
        }

        u1mat_t M_rest[8];
        double rest_ang[8], w_arr[8], Ve_arr[8];
        int dag_arr[8];
        double Hpc = 0.0, Hps = 0.0;
        double S_old = 0.0;
        for (int k = 0; k < n_inc; k++) {
            ape_inc_t inc = m_up->inc_list[i0 + k];
            const ape_path_t *pt = m_up->paths + 7 * inc.e + inc.p_idx;
            u1mat_t M_full = eval_M_u1(m_up, U, inc.e);
            double ra = eval_rest_ang_u1(pt, inc.pos, U);
            int isd = pt->dag[inc.pos];
            double a_old = ra + (isd ? -U[u] : U[u]);
            M_rest[k].c = M_full.c - pt->w * cos(a_old);
            M_rest[k].s = M_full.s - pt->w * sin(a_old);
            rest_ang[k] = ra; w_arr[k] = pt->w; dag_arr[k] = isd;
            double Ve = (V_up != NULL) ? V_up[inc.e] : ((V_up_sgn[inc.e] < 0.0) ? M_PI : 0.0);
            Ve_arr[k] = Ve;
            S_old += k_up * cos(Ve - u1_proj(M_full));
            double nr = sqrt(M_rest[k].c*M_rest[k].c + M_rest[k].s*M_rest[k].s);
            double denom = (m_up->w_st == 0.0) ? 1.0 : fmax(0.5, nr);
            double sc = k_up * pt->w / denom;
            double tgt = isd ? (ra - Ve) : (Ve - ra);
            Hpc += sc * cos(tgt);
            Hps += sc * sin(tgt);
        }

        double Htc = Hbc + Hpc, Hts = Hbs + Hps;
        double kap = sqrt(Htc*Htc + Hts*Hts);
        double phi0 = (kap > 1e-14) ? atan2(Hts, Htc) : 0.0;
        double lin_old = Hpc * cos(U[u]) + Hps * sin(U[u]);

        int hits = (m_up->w_st == 0.0) ? 1 : n_hit;
        for (int h = 0; h < hits; h++) {
            double Up = wrap_pi(phi0 + sample_vonmises(rng, kap));
            if (m_up->w_st == 0.0) {
                U[u] = Up;
                (*acc_hits) += 1.0; (*tot_hits) += 1.0;
                break;
            }
            double S_new = 0.0;
            for (int k = 0; k < n_inc; k++) {
                double a_new = rest_ang[k] + (dag_arr[k] ? -Up : Up);
                u1mat_t M_new = { M_rest[k].c + w_arr[k] * cos(a_new), M_rest[k].s + w_arr[k] * sin(a_new) };
                S_new += k_up * cos(Ve_arr[k] - u1_proj(M_new));
            }
            double lin_new = Hpc * cos(Up) + Hps * sin(Up);
            double dE = (S_new - lin_new) - (S_old - lin_old);
            (*tot_hits) += 1.0;
            if (dE >= 0.0 || rng_u01(rng) < exp(dE)) {
                U[u] = Up;
                S_old = S_new;
                lin_old = lin_new;
                (*acc_hits) += 1.0;
            }
        }
    }
}

static void sweep_o2_ape_layer(
    const lat_t *lat, const ape2_t *m_dn, const ape2_t *m_up,
    const o2_t *V_dn, o2_t *U, const o2_t *V_up, const double *V_up_sgn,
    double b0, double k_dn, double k_up, int n_hit,
    rng_t *rng, double *acc_hits, double *tot_hits
) {
    for (int p = 0; p < 2; p++)
    for (int mu = 0; mu < 4; mu++)
    for (int x = 0; x < lat->V; x++) {
        if (lat->par[x] != p) continue;
        int u = 4 * x + mu;
        double Hb[4] = {0.0, 0.0, 0.0, 0.0};
        if (b0 > 0.0) { o2_plaq_staple(lat, U, x, mu, Hb); for (int j = 0; j < 4; j++) Hb[j] *= b0; }
        if (m_dn != NULL && k_dn > 0.0) {
            o2_t B_dn = o2_proj(eval_M_o2(m_dn, V_dn, u));
            o2_add_field(Hb, o2_inv(B_dn), k_dn);
        }

        int i0 = m_up->inc_off[u], i1 = m_up->inc_off[u + 1];
        int n_inc = i1 - i0;
        if (n_inc == 0 || k_up <= 0.0) {
            U[u] = o2_sample_from_vec(rng, Hb);
            continue;
        }

        o2mat_t M_rest[8];
        o2_t L_arr[8], R_arr[8], Ve_arr[8];
        double w_arr[8];
        int dag_arr[8];
        double Hp[4] = {0.0, 0.0, 0.0, 0.0};
        double S_old = 0.0;
        for (int k = 0; k < n_inc; k++) {
            ape_inc_t inc = m_up->inc_list[i0 + k];
            const ape_path_t *pt = m_up->paths + 7 * inc.e + inc.p_idx;
            o2mat_t M_full = eval_M_o2(m_up, U, inc.e);
            o2_t L, R;
            eval_LR_o2(pt, inc.pos, U, &L, &R);
            int isd = pt->dag[inc.pos];
            o2_t Ug = isd ? o2_inv(U[u]) : U[u];
            o2_t g_old = o2_mul(o2_mul(L, Ug), R);
            M_rest[k] = o2mat_sub(M_full, g_old, pt->w);
            L_arr[k] = L; R_arr[k] = R; w_arr[k] = pt->w; dag_arr[k] = isd;
            o2_t Ve = (V_up != NULL) ? V_up[inc.e] : (o2_t){0, (V_up_sgn[inc.e] < 0.0) ? M_PI : 0.0};
            Ve_arr[k] = Ve;
            S_old += k_up * o2_dot_elem(Ve, o2_proj(M_full));
            double denom = (m_up->w_st == 0.0) ? 1.0 : fmax(0.5, o2mat_norm(M_rest[k]));
            double sc = k_up * pt->w / denom;
            o2_t W_lin = isd ? o2_mul(o2_mul(o2_inv(L), Ve), o2_inv(R))
                             : o2_mul(o2_mul(R, o2_inv(Ve)), L);
            o2_add_field(Hp, W_lin, sc);
        }

        double Ht[4] = { Hb[0]+Hp[0], Hb[1]+Hp[1], Hb[2]+Hp[2], Hb[3]+Hp[3] };
        double lin_old = o2_dot_field(U[u], Hp);

        int hits = (m_up->w_st == 0.0) ? 1 : n_hit;
        for (int h = 0; h < hits; h++) {
            o2_t Up = o2_sample_from_vec(rng, Ht);
            if (m_up->w_st == 0.0) {
                U[u] = Up;
                (*acc_hits) += 1.0; (*tot_hits) += 1.0;
                break;
            }
            double S_new = 0.0;
            for (int k = 0; k < n_inc; k++) {
                o2_t Ug = dag_arr[k] ? o2_inv(Up) : Up;
                o2_t g_new = o2_mul(o2_mul(L_arr[k], Ug), R_arr[k]);
                o2mat_t M_new = o2mat_plus(M_rest[k], g_new, w_arr[k]);
                S_new += k_up * o2_dot_elem(Ve_arr[k], o2_proj(M_new));
            }
            double lin_new = o2_dot_field(Up, Hp);
            double dE = (S_new - lin_new) - (S_old - lin_old);
            (*tot_hits) += 1.0;
            if (dE >= 0.0 || rng_u01(rng) < exp(dE)) {
                U[u] = Up;
                S_old = S_new;
                lin_old = lin_new;
                (*acc_hits) += 1.0;
            }
        }
    }
}

/* ======================= Helpers ======================= */
static double avg_plaq_su2(const lat_t *lat, const su2_t *U) {
    double s = 0.0;
    for (int x = 0; x < lat->V; x++)
    for (int mu = 0; mu < 4; mu++)
    for (int nu = mu + 1; nu < 4; nu++) {
        int xpm = lat->up[4*x + mu], xpn = lat->up[4*x + nu];
        su2_t P = su2_mul_dag(su2_mul_dag(su2_mul(U[4*x+mu], U[4*xpm+nu]), U[4*xpn+mu]), U[4*x+nu]);
        s += P.a0;
    }
    return s / (6.0 * (double)lat->V);
}

static double avg_plaq_u1(const lat_t *lat, const double *U) {
    double s = 0.0;
    for (int x = 0; x < lat->V; x++)
    for (int mu = 0; mu < 4; mu++)
    for (int nu = mu + 1; nu < 4; nu++) {
        int xpm = lat->up[4*x + mu], xpn = lat->up[4*x + nu];
        s += cos(U[4*x+mu] + U[4*xpm+nu] - U[4*xpn+mu] - U[4*x+nu]);
    }
    return s / (6.0 * (double)lat->V);
}

static double avg_plaq_o2(const lat_t *lat, const o2_t *U) {
    double s = 0.0;
    for (int x = 0; x < lat->V; x++)
    for (int mu = 0; mu < 4; mu++)
    for (int nu = mu + 1; nu < 4; nu++) {
        int xpm = lat->up[4*x + mu], xpn = lat->up[4*x + nu];
        o2_t P = o2_mul(o2_mul(o2_mul(U[4*x+mu], U[4*xpm+nu]), o2_inv(U[4*xpn+mu])), o2_inv(U[4*x+nu]));
        s += (P.s == 0) ? cos(P.th) : 0.0;
    }
    return s / (6.0 * (double)lat->V);
}

static double avg_align_su2(const ape2_t *m, const su2_t *V_dn, const su2_t *V_up) {
    double s = 0.0;
    for (int e = 0; e < m->Nc; e++) s += su2_dot(V_up[e], su2_proj(eval_M_su2(m, V_dn, e)));
    return s / (double)m->Nc;
}

static double avg_align_u1(const ape2_t *m, const double *V_dn, const double *V_up) {
    double s = 0.0;
    for (int e = 0; e < m->Nc; e++) s += cos(V_up[e] - u1_proj(eval_M_u1(m, V_dn, e)));
    return s / (double)m->Nc;
}

static double avg_align_o2(const ape2_t *m, const o2_t *V_dn, const o2_t *V_up) {
    double s = 0.0;
    for (int e = 0; e < m->Nc; e++) s += o2_dot_elem(V_up[e], o2_proj(eval_M_o2(m, V_dn, e)));
    return s / (double)m->Nc;
}

/* ======================= Exported 3-Step Joint-Gibbs Cold-Start DB Test ======================= */
/*
 * Exact b_0 = 0, w_st = 0.25 3-step joint Gibbs test on 16^4 -> 8^4 -> 4^4 -> 2^4
 * (sampling U, V1, V2, V3 jointly from COLD start I):
 *   out_res[6] = [<P_U>, <V1.B1>, <V2.B2>, <V3.B3>, acc_U, acc_V2]
 * Under exact detailed balance: <P_U> == 0.0000 and ALL THREE alignments == Bessel(kappa)!
 */
void run_ape2_3step_joint_haar_test(
    int group_id, int L3, double w_st, double kappa,
    int n_therm, int n_meas, uint64_t seed, double *out_res
) {
    int L2 = 2 * L3, L1 = 4 * L3, L0 = 8 * L3;
    lat_t lat0, lat1, lat2, lat3;
    lat_init(&lat0, L0); lat_init(&lat1, L1); lat_init(&lat2, L2); lat_init(&lat3, L3);
    ape2_t m1, m2, m3;
    build_ape2(&lat0, &lat1, w_st, &m1);
    build_ape2(&lat1, &lat2, w_st, &m2);
    build_ape2(&lat2, &lat3, w_st, &m3);
    rng_t rng;
    rng_init(&rng, seed);

    double acc0 = 0.0, tot0 = 0.0, acc1 = 0.0, tot1 = 0.0, acc2 = 0.0, tot2 = 0.0;
    double sp0 = 0.0, sal1 = 0.0, sal2 = 0.0, sal3 = 0.0;

    if (group_id == 0) {
        su2_t *U  = (su2_t *)malloc((size_t)m1.Nf * sizeof(su2_t));
        su2_t *V1 = (su2_t *)malloc((size_t)m1.Nc * sizeof(su2_t));
        su2_t *V2 = (su2_t *)malloc((size_t)m2.Nc * sizeof(su2_t));
        su2_t *V3 = (su2_t *)malloc((size_t)m3.Nc * sizeof(su2_t));
        for (int i = 0; i < m1.Nf; i++) U[i]  = (su2_t){1.0, 0.0, 0.0, 0.0};
        for (int i = 0; i < m1.Nc; i++) V1[i] = (su2_t){1.0, 0.0, 0.0, 0.0};
        for (int i = 0; i < m2.Nc; i++) V2[i] = (su2_t){1.0, 0.0, 0.0, 0.0};
        for (int i = 0; i < m3.Nc; i++) V3[i] = (su2_t){1.0, 0.0, 0.0, 0.0};
        for (int t = 0; t < n_therm + n_meas; t++) {
            sweep_su2_ape_layer(&lat0, NULL, &m1, NULL, U,  V1, NULL, 0.0, 0.0,   kappa, 0, 2, &rng, &acc0, &tot0);
            sweep_su2_ape_layer(&lat1, &m1,  &m2, U,    V1, V2, NULL, 0.0, kappa, kappa, 0, 2, &rng, &acc1, &tot1);
            sweep_su2_ape_layer(&lat2, &m2,  &m3, V1,   V2, V3, NULL, 0.0, kappa, kappa, 0, 2, &rng, &acc2, &tot2);
            for (int e = 0; e < m3.Nc; e++)
                V3[e] = su2_mul(su2_sample_hb(&rng, kappa), su2_proj(eval_M_su2(&m3, V2, e)));
            if (t >= n_therm) {
                sp0  += avg_plaq_su2(&lat0, U);
                sal1 += avg_align_su2(&m1, U, V1);
                sal2 += avg_align_su2(&m2, V1, V2);
                sal3 += avg_align_su2(&m3, V2, V3);
            }
        }
        free(U); free(V1); free(V2); free(V3);
    } else if (group_id == 2) {
        double *U  = (double *)calloc((size_t)m1.Nf, sizeof(double));
        double *V1 = (double *)calloc((size_t)m1.Nc, sizeof(double));
        double *V2 = (double *)calloc((size_t)m2.Nc, sizeof(double));
        double *V3 = (double *)calloc((size_t)m3.Nc, sizeof(double));
        for (int t = 0; t < n_therm + n_meas; t++) {
            sweep_u1_ape_layer(&lat0, NULL, &m1, NULL, U,  V1, NULL, 0.0, 0.0,   kappa, 0, 2, &rng, &acc0, &tot0);
            sweep_u1_ape_layer(&lat1, &m1,  &m2, U,    V1, V2, NULL, 0.0, kappa, kappa, 0, 2, &rng, &acc1, &tot1);
            sweep_u1_ape_layer(&lat2, &m2,  &m3, V1,   V2, V3, NULL, 0.0, kappa, kappa, 0, 2, &rng, &acc2, &tot2);
            for (int e = 0; e < m3.Nc; e++)
                V3[e] = wrap_pi(u1_proj(eval_M_u1(&m3, V2, e)) + sample_vonmises(&rng, kappa));
            if (t >= n_therm) {
                sp0  += avg_plaq_u1(&lat0, U);
                sal1 += avg_align_u1(&m1, U, V1);
                sal2 += avg_align_u1(&m2, V1, V2);
                sal3 += avg_align_u1(&m3, V2, V3);
            }
        }
        free(U); free(V1); free(V2); free(V3);
    } else {
        o2_t *U  = (o2_t *)malloc((size_t)m1.Nf * sizeof(o2_t));
        o2_t *V1 = (o2_t *)malloc((size_t)m1.Nc * sizeof(o2_t));
        o2_t *V2 = (o2_t *)malloc((size_t)m2.Nc * sizeof(o2_t));
        o2_t *V3 = (o2_t *)malloc((size_t)m3.Nc * sizeof(o2_t));
        for (int i = 0; i < m1.Nf; i++) U[i]  = (o2_t){0, 0.0};
        for (int i = 0; i < m1.Nc; i++) V1[i] = (o2_t){0, 0.0};
        for (int i = 0; i < m2.Nc; i++) V2[i] = (o2_t){0, 0.0};
        for (int i = 0; i < m3.Nc; i++) V3[i] = (o2_t){0, 0.0};
        for (int t = 0; t < n_therm + n_meas; t++) {
            sweep_o2_ape_layer(&lat0, NULL, &m1, NULL, U,  V1, NULL, 0.0, 0.0,   kappa, 2, &rng, &acc0, &tot0);
            sweep_o2_ape_layer(&lat1, &m1,  &m2, U,    V1, V2, NULL, 0.0, kappa, kappa, 2, &rng, &acc1, &tot1);
            sweep_o2_ape_layer(&lat2, &m2,  &m3, V1,   V2, V3, NULL, 0.0, kappa, kappa, 2, &rng, &acc2, &tot2);
            for (int e = 0; e < m3.Nc; e++) {
                o2_t B = o2_proj(eval_M_o2(&m3, V2, e));
                double H[4] = {0.0, 0.0, 0.0, 0.0};
                o2_add_field(H, o2_inv(B), kappa);
                V3[e] = o2_sample_from_vec(&rng, H);
            }
            if (t >= n_therm) {
                sp0  += avg_plaq_o2(&lat0, U);
                sal1 += avg_align_o2(&m1, U, V1);
                sal2 += avg_align_o2(&m2, V1, V2);
                sal3 += avg_align_o2(&m3, V2, V3);
            }
        }
        free(U); free(V1); free(V2); free(V3);
    }

    out_res[0] = sp0  / (double)n_meas;
    out_res[1] = sal1 / (double)n_meas;
    out_res[2] = sal2 / (double)n_meas;
    out_res[3] = sal3 / (double)n_meas;
    out_res[4] = (tot0 > 0.0) ? (acc0 / tot0) : 1.0;
    out_res[5] = (tot2 > 0.0) ? (acc2 / tot2) : 1.0;
    free_ape2(&m1); free_ape2(&m2); free_ape2(&m3);
    lat_free(&lat0); lat_free(&lat1); lat_free(&lat2); lat_free(&lat3);
}

/* ======================= Exported 3-Step ape2^3 Runner (16^4 -> 8^4 -> 4^4 -> 2^4) ======================= */
void run_ape2_3step_ward_chain(
    int group_id,      /* 0 = SU(2), 1 = O(2), 2 = U(1) */
    int L3,            /* coarsest side (2 -> L2=4, L1=8, L0=16!) */
    int bg_mode,       /* 0 = V_3 = I, 1 = V_3 = V_flip */
    double b0,
    double kappa1,
    double kappa2,
    double kappa3,
    double w_st,
    int n_therm,
    int n_meas,
    int n_skip,
    uint64_t seed,
    double *out_diag,  /* length 10: [h_3, mdot_3, <P_U>, <P_V1>, <P_V2>, <V1.B1>, <V2.B2>, acc_U, acc_V1, acc_V2] */
    double *out_A_row  /* length 4 * L3^4 */
) {
    int L2 = 2 * L3, L1 = 4 * L3, L0 = 8 * L3;
    lat_t lat0, lat1, lat2, lat3;
    lat_init(&lat0, L0); lat_init(&lat1, L1); lat_init(&lat2, L2); lat_init(&lat3, L3);
    ape2_t m1, m2, m3;
    build_ape2(&lat0, &lat1, w_st, &m1);
    build_ape2(&lat1, &lat2, w_st, &m2);
    build_ape2(&lat2, &lat3, w_st, &m3);

    int N0 = m1.Nf, N1 = m1.Nc, N2 = m2.Nc, N3 = m3.Nc, V3 = lat3.V;
    int d = (group_id == 0) ? 3 : 1;

    double *V3_sgn = (double *)malloc((size_t)N3 * sizeof(double));
    for (int e = 0; e < N3; e++) V3_sgn[e] = 1.0;
    if (bg_mode == 1) V3_sgn[0] = -1.0;

    int *shift_tab = NULL;
    if (bg_mode == 0) {
        shift_tab = (int *)malloc((size_t)V3 * (size_t)V3 * sizeof(int));
        for (int X = 0; X < V3; X++) {
            int x0 = lat3.coords[4*X+0], x1 = lat3.coords[4*X+1],
                x2 = lat3.coords[4*X+2], x3 = lat3.coords[4*X+3];
            for (int dX = 0; dX < V3; dX++) {
                int y0 = (x0 + lat3.coords[4*dX+0]) % L3;
                int y1 = (x1 + lat3.coords[4*dX+1]) % L3;
                int y2 = (x2 + lat3.coords[4*dX+2]) % L3;
                int y3 = (x3 + lat3.coords[4*dX+3]) % L3;
                shift_tab[X * V3 + dX] = l_idx(L3, y0, y1, y2, y3);
            }
        }
    }

    rng_t rng;
    rng_init(&rng, seed);

    su2_t *U_su2 = NULL, *V1_su2 = NULL, *V2_su2 = NULL;
    double *U_u1 = NULL, *V1_u1 = NULL, *V2_u1 = NULL;
    o2_t *U_o2 = NULL, *V1_o2 = NULL, *V2_o2 = NULL;

    if (group_id == 0) {
        U_su2  = (su2_t *)malloc((size_t)N0 * sizeof(su2_t));
        V1_su2 = (su2_t *)malloc((size_t)N1 * sizeof(su2_t));
        V2_su2 = (su2_t *)malloc((size_t)N2 * sizeof(su2_t));
        for (int i = 0; i < N0; i++) U_su2[i]  = (su2_t){1.0, 0.0, 0.0, 0.0};
        for (int i = 0; i < N1; i++) V1_su2[i] = (su2_t){1.0, 0.0, 0.0, 0.0};
        for (int i = 0; i < N2; i++) V2_su2[i] = (su2_t){1.0, 0.0, 0.0, 0.0};
        if (bg_mode == 1) {
            int e2_0 = m3.paths[0].lnk[0];
            int e1_0 = m2.paths[7 * e2_0].lnk[0];
            int u0   = m1.paths[7 * e1_0].lnk[0];
            V2_su2[e2_0] = (su2_t){-1.0, 0.0, 0.0, 0.0};
            V1_su2[e1_0] = (su2_t){-1.0, 0.0, 0.0, 0.0};
            U_su2[u0]    = (su2_t){-1.0, 0.0, 0.0, 0.0};
        }
    } else if (group_id == 2) {
        U_u1  = (double *)calloc((size_t)N0, sizeof(double));
        V1_u1 = (double *)calloc((size_t)N1, sizeof(double));
        V2_u1 = (double *)calloc((size_t)N2, sizeof(double));
        if (bg_mode == 1) {
            int e2_0 = m3.paths[0].lnk[0];
            int e1_0 = m2.paths[7 * e2_0].lnk[0];
            int u0   = m1.paths[7 * e1_0].lnk[0];
            V2_u1[e2_0] = M_PI; V1_u1[e1_0] = M_PI; U_u1[u0] = M_PI;
        }
    } else {
        U_o2  = (o2_t *)malloc((size_t)N0 * sizeof(o2_t));
        V1_o2 = (o2_t *)malloc((size_t)N1 * sizeof(o2_t));
        V2_o2 = (o2_t *)malloc((size_t)N2 * sizeof(o2_t));
        for (int i = 0; i < N0; i++) U_o2[i]  = (o2_t){0, 0.0};
        for (int i = 0; i < N1; i++) V1_o2[i] = (o2_t){0, 0.0};
        for (int i = 0; i < N2; i++) V2_o2[i] = (o2_t){0, 0.0};
        if (bg_mode == 1) {
            int e2_0 = m3.paths[0].lnk[0];
            int e1_0 = m2.paths[7 * e2_0].lnk[0];
            int u0   = m1.paths[7 * e1_0].lnk[0];
            V2_o2[e2_0] = (o2_t){0, M_PI}; V1_o2[e1_0] = (o2_t){0, M_PI}; U_o2[u0] = (o2_t){0, M_PI};
        }
    }

    double a0 = 0.0, t0 = 0.0, a1 = 0.0, t1 = 0.0, a2 = 0.0, t2 = 0.0;
    for (int t = 0; t < n_therm; t++) {
        if (group_id == 0) {
            sweep_su2_ape_layer(&lat0, NULL, &m1, NULL,   U_su2,  V1_su2, NULL,   b0,  0.0,    kappa1, 0, 2, &rng, &a0, &t0);
            sweep_su2_ape_layer(&lat0, NULL, &m1, NULL,   U_su2,  V1_su2, NULL,   b0,  0.0,    kappa1, 1, 0, &rng, &a0, &t0);
            sweep_su2_ape_layer(&lat1, &m1,  &m2, U_su2,  V1_su2, V2_su2, NULL,   0.0, kappa1, kappa2, 0, 2, &rng, &a1, &t1);
            sweep_su2_ape_layer(&lat1, &m1,  &m2, U_su2,  V1_su2, V2_su2, NULL,   0.0, kappa1, kappa2, 1, 0, &rng, &a1, &t1);
            sweep_su2_ape_layer(&lat2, &m2,  &m3, V1_su2, V2_su2, NULL,   V3_sgn, 0.0, kappa2, kappa3, 0, 2, &rng, &a2, &t2);
            sweep_su2_ape_layer(&lat2, &m2,  &m3, V1_su2, V2_su2, NULL,   V3_sgn, 0.0, kappa2, kappa3, 1, 0, &rng, &a2, &t2);
        } else if (group_id == 2) {
            sweep_u1_ape_layer(&lat0, NULL, &m1, NULL,  U_u1,  V1_u1, NULL,   b0,  0.0,    kappa1, 0, 2, &rng, &a0, &t0);
            sweep_u1_ape_layer(&lat0, NULL, &m1, NULL,  U_u1,  V1_u1, NULL,   b0,  0.0,    kappa1, 1, 0, &rng, &a0, &t0);
            sweep_u1_ape_layer(&lat1, &m1,  &m2, U_u1,  V1_u1, V2_u1, NULL,   0.0, kappa1, kappa2, 0, 2, &rng, &a1, &t1);
            sweep_u1_ape_layer(&lat1, &m1,  &m2, U_u1,  V1_u1, V2_u1, NULL,   0.0, kappa1, kappa2, 1, 0, &rng, &a1, &t1);
            sweep_u1_ape_layer(&lat2, &m2,  &m3, V1_u1, V2_u1, NULL,  V3_sgn, 0.0, kappa2, kappa3, 0, 2, &rng, &a2, &t2);
            sweep_u1_ape_layer(&lat2, &m2,  &m3, V1_u1, V2_u1, NULL,  V3_sgn, 0.0, kappa2, kappa3, 1, 0, &rng, &a2, &t2);
        } else {
            sweep_o2_ape_layer(&lat0, NULL, &m1, NULL,  U_o2,  V1_o2, NULL,   b0,  0.0,    kappa1, 2, &rng, &a0, &t0);
            sweep_o2_ape_layer(&lat1, &m1,  &m2, U_o2,  V1_o2, V2_o2, NULL,   0.0, kappa1, kappa2, 2, &rng, &a1, &t1);
            sweep_o2_ape_layer(&lat2, &m2,  &m3, V1_o2, V2_o2, NULL,  V3_sgn, 0.0, kappa2, kappa3, 2, &rng, &a2, &t2);
        }
    }

    a0 = t0 = a1 = t1 = a2 = t2 = 0.0;
    double *b_dot = (double *)malloc((size_t)N3 * sizeof(double));
    double *b_t   = (double *)malloc((size_t)N3 * (size_t)d * sizeof(double));
    memset(out_A_row, 0, (size_t)N3 * sizeof(double));
    double sum_dot = 0.0, sum_t2 = 0.0;
    double sum_p0 = 0.0, sum_p1 = 0.0, sum_p2 = 0.0, sum_al1 = 0.0, sum_al2 = 0.0;
    int diag_cnt = 0;

    for (int m = 0; m < n_meas; m++) {
        for (int sk = 0; sk < n_skip; sk++) {
            if (group_id == 0) {
                sweep_su2_ape_layer(&lat0, NULL, &m1, NULL,   U_su2,  V1_su2, NULL,   b0,  0.0,    kappa1, 0, 2, &rng, &a0, &t0);
                sweep_su2_ape_layer(&lat0, NULL, &m1, NULL,   U_su2,  V1_su2, NULL,   b0,  0.0,    kappa1, 1, 0, &rng, &a0, &t0);
                sweep_su2_ape_layer(&lat1, &m1,  &m2, U_su2,  V1_su2, V2_su2, NULL,   0.0, kappa1, kappa2, 0, 2, &rng, &a1, &t1);
                sweep_su2_ape_layer(&lat1, &m1,  &m2, U_su2,  V1_su2, V2_su2, NULL,   0.0, kappa1, kappa2, 1, 0, &rng, &a1, &t1);
                sweep_su2_ape_layer(&lat2, &m2,  &m3, V1_su2, V2_su2, NULL,   V3_sgn, 0.0, kappa2, kappa3, 0, 2, &rng, &a2, &t2);
                sweep_su2_ape_layer(&lat2, &m2,  &m3, V1_su2, V2_su2, NULL,   V3_sgn, 0.0, kappa2, kappa3, 1, 0, &rng, &a2, &t2);
            } else if (group_id == 2) {
                sweep_u1_ape_layer(&lat0, NULL, &m1, NULL,  U_u1,  V1_u1, NULL,   b0,  0.0,    kappa1, 0, 2, &rng, &a0, &t0);
                sweep_u1_ape_layer(&lat0, NULL, &m1, NULL,  U_u1,  V1_u1, NULL,   b0,  0.0,    kappa1, 1, 0, &rng, &a0, &t0);
                sweep_u1_ape_layer(&lat1, &m1,  &m2, U_u1,  V1_u1, V2_u1, NULL,   0.0, kappa1, kappa2, 0, 2, &rng, &a1, &t1);
                sweep_u1_ape_layer(&lat1, &m1,  &m2, U_u1,  V1_u1, V2_u1, NULL,   0.0, kappa1, kappa2, 1, 0, &rng, &a1, &t1);
                sweep_u1_ape_layer(&lat2, &m2,  &m3, V1_u1, V2_u1, NULL,  V3_sgn, 0.0, kappa2, kappa3, 0, 2, &rng, &a2, &t2);
                sweep_u1_ape_layer(&lat2, &m2,  &m3, V1_u1, V2_u1, NULL,  V3_sgn, 0.0, kappa2, kappa3, 1, 0, &rng, &a2, &t2);
            } else {
                sweep_o2_ape_layer(&lat0, NULL, &m1, NULL,  U_o2,  V1_o2, NULL,   b0,  0.0,    kappa1, 2, &rng, &a0, &t0);
                sweep_o2_ape_layer(&lat1, &m1,  &m2, U_o2,  V1_o2, V2_o2, NULL,   0.0, kappa1, kappa2, 2, &rng, &a1, &t1);
                sweep_o2_ape_layer(&lat2, &m2,  &m3, V1_o2, V2_o2, NULL,  V3_sgn, 0.0, kappa2, kappa3, 2, &rng, &a2, &t2);
            }
        }

        for (int e3 = 0; e3 < N3; e3++) {
            double sg = V3_sgn[e3];
            if (group_id == 0) {
                su2_t B = su2_proj(eval_M_su2(&m3, V2_su2, e3));
                b_dot[e3] = sg * B.a0;
                b_t[3*e3 + 0] = sg * B.a1; b_t[3*e3 + 1] = sg * B.a2; b_t[3*e3 + 2] = sg * B.a3;
            } else if (group_id == 2) {
                double B = u1_proj(eval_M_u1(&m3, V2_u1, e3));
                b_dot[e3] = sg * cos(B); b_t[e3] = sg * sin(B);
            } else {
                o2_t B = o2_proj(eval_M_o2(&m3, V2_o2, e3));
                if (B.s == 0) { b_dot[e3] = sg * cos(B.th); b_t[e3] = sg * sin(B.th); }
                else          { b_dot[e3] = 0.0;            b_t[e3] = 0.0; }
            }
        }

        if (bg_mode == 0) {
            for (int e = 0; e < N3; e++) {
                sum_dot += b_dot[e];
                for (int a = 0; a < d; a++) { double v = b_t[e*d + a]; sum_t2 += v * v; }
            }
            for (int X = 0; X < V3; X++) {
                int e = 4 * X + 0;
                const int *sh = shift_tab + X * V3;
                if (d == 3) {
                    double t0v = b_t[3*e+0], t1v = b_t[3*e+1], t2v = b_t[3*e+2];
                    for (int dX = 0; dX < V3; dX++) {
                        int Y = sh[dX];
                        for (int nu = 0; nu < 4; nu++) {
                            int f = 4*Y + nu;
                            out_A_row[4*dX + nu] += t0v*b_t[3*f+0] + t1v*b_t[3*f+1] + t2v*b_t[3*f+2];
                        }
                    }
                } else {
                    double t0v = b_t[e];
                    for (int dX = 0; dX < V3; dX++) {
                        int Y = sh[dX];
                        for (int nu = 0; nu < 4; nu++)
                            out_A_row[4*dX + nu] += t0v * b_t[4*Y + nu];
                    }
                }
            }
        } else {
            sum_dot += b_dot[0];
            for (int a = 0; a < d; a++) { double v = b_t[a]; sum_t2 += v * v; }
            if (d == 3) {
                double t0v = b_t[0], t1v = b_t[1], t2v = b_t[2];
                for (int f = 0; f < N3; f++)
                    out_A_row[f] += t0v*b_t[3*f+0] + t1v*b_t[3*f+1] + t2v*b_t[3*f+2];
            } else {
                double t0v = b_t[0];
                for (int f = 0; f < N3; f++) out_A_row[f] += t0v * b_t[f];
            }
        }

        if ((m & 7) == 0) {
            if (group_id == 0) {
                sum_p0 += avg_plaq_su2(&lat0, U_su2);
                sum_p1 += avg_plaq_su2(&lat1, V1_su2);
                sum_p2 += avg_plaq_su2(&lat2, V2_su2);
                sum_al1 += avg_align_su2(&m1, U_su2, V1_su2);
                sum_al2 += avg_align_su2(&m2, V1_su2, V2_su2);
            } else if (group_id == 2) {
                sum_p0 += avg_plaq_u1(&lat0, U_u1);
                sum_p1 += avg_plaq_u1(&lat1, V1_u1);
                sum_p2 += avg_plaq_u1(&lat2, V2_u1);
                sum_al1 += avg_align_u1(&m1, U_u1, V1_u1);
                sum_al2 += avg_align_u1(&m2, V1_u1, V2_u1);
            } else {
                sum_p0 += avg_plaq_o2(&lat0, U_o2);
                sum_p1 += avg_plaq_o2(&lat1, V1_o2);
                sum_p2 += avg_plaq_o2(&lat2, V2_o2);
                sum_al1 += avg_align_o2(&m1, U_o2, V1_o2);
                sum_al2 += avg_align_o2(&m2, V1_o2, V2_o2);
            }
            diag_cnt++;
        }
    }

    double k3_over_d = (kappa3 * kappa3) / (double)d;
    if (bg_mode == 0) {
        double inv_all = 1.0 / ((double)n_meas * (double)N3);
        double mdot = sum_dot * inv_all;
        double mt2  = sum_t2 * inv_all / (double)d;
        out_diag[0] = kappa3 * mdot - kappa3 * kappa3 * mt2;
        out_diag[1] = mdot;
        double scale_row = -k3_over_d / ((double)n_meas * (double)V3);
        for (int f = 0; f < N3; f++) out_A_row[f] *= scale_row;
    } else {
        double invM = 1.0 / (double)n_meas;
        double mdot = sum_dot * invM;
        double mt2  = sum_t2 * invM / (double)d;
        out_diag[0] = kappa3 * mdot - kappa3 * kappa3 * mt2;
        out_diag[1] = mdot;
        double scale_row = -k3_over_d * invM;
        for (int f = 0; f < N3; f++) out_A_row[f] *= scale_row;
    }
    out_diag[2] = (diag_cnt > 0) ? (sum_p0  / (double)diag_cnt) : 0.0;
    out_diag[3] = (diag_cnt > 0) ? (sum_p1  / (double)diag_cnt) : 0.0;
    out_diag[4] = (diag_cnt > 0) ? (sum_p2  / (double)diag_cnt) : 0.0;
    out_diag[5] = (diag_cnt > 0) ? (sum_al1 / (double)diag_cnt) : 0.0;
    out_diag[6] = (diag_cnt > 0) ? (sum_al2 / (double)diag_cnt) : 0.0;
    out_diag[7] = (t0 > 0.0) ? (a0 / t0) : 1.0;
    out_diag[8] = (t1 > 0.0) ? (a1 / t1) : 1.0;
    out_diag[9] = (t2 > 0.0) ? (a2 / t2) : 1.0;

    free(b_dot); free(b_t);
    if (shift_tab) free(shift_tab);
    free(V3_sgn);
    if (U_su2) { free(U_su2); free(V1_su2); free(V2_su2); }
    if (U_u1)  { free(U_u1);  free(V1_u1);  free(V2_u1);  }
    if (U_o2)  { free(U_o2);  free(V1_o2);  free(V2_o2);  }
    free_ape2(&m1); free_ape2(&m2); free_ape2(&m3);
    lat_free(&lat0); lat_free(&lat1); lat_free(&lat2); lat_free(&lat3);
}

/* ======================= Fast 2-Step ape2^2 Runner (12^4 -> 6^4 -> 3^4) ======================= */
void run_ape2_2step_fast_ward_chain(
    int group_id,
    int L2,
    int bg_mode,
    double b0,
    double kappa1,
    double kappa2,
    double w_st,
    int n_therm,
    int n_meas,
    int n_skip,
    uint64_t seed,
    double *out_diag,  /* length 7: [h_2, mdot_2, <P_U>, <P_V1>, <V1.B1>, acc_U, acc_V1] */
    double *out_A_row  /* length 4 * L2^4 */
) {
    int L1 = 2 * L2, L0 = 4 * L2;
    lat_t lat0, lat1, lat2;
    lat_init(&lat0, L0); lat_init(&lat1, L1); lat_init(&lat2, L2);
    ape2_t m1, m2;
    build_ape2(&lat0, &lat1, w_st, &m1);
    build_ape2(&lat1, &lat2, w_st, &m2);

    int N0 = m1.Nf, N1 = m1.Nc, N2 = m2.Nc, V2 = lat2.V;
    int d = (group_id == 0) ? 3 : 1;

    double *V2_sgn = (double *)malloc((size_t)N2 * sizeof(double));
    for (int e = 0; e < N2; e++) V2_sgn[e] = 1.0;
    if (bg_mode == 1) V2_sgn[0] = -1.0;

    int *shift_tab = NULL;
    if (bg_mode == 0) {
        shift_tab = (int *)malloc((size_t)V2 * (size_t)V2 * sizeof(int));
        for (int X = 0; X < V2; X++) {
            int x0 = lat2.coords[4*X+0], x1 = lat2.coords[4*X+1],
                x2 = lat2.coords[4*X+2], x3 = lat2.coords[4*X+3];
            for (int dX = 0; dX < V2; dX++) {
                int y0 = (x0 + lat2.coords[4*dX+0]) % L2;
                int y1 = (x1 + lat2.coords[4*dX+1]) % L2;
                int y2 = (x2 + lat2.coords[4*dX+2]) % L2;
                int y3 = (x3 + lat2.coords[4*dX+3]) % L2;
                shift_tab[X * V2 + dX] = l_idx(L2, y0, y1, y2, y3);
            }
        }
    }

    rng_t rng;
    rng_init(&rng, seed);

    su2_t *U_su2 = NULL, *V1_su2 = NULL;
    double *U_u1 = NULL, *V1_u1 = NULL;
    o2_t *U_o2 = NULL, *V1_o2 = NULL;

    if (group_id == 0) {
        U_su2  = (su2_t *)malloc((size_t)N0 * sizeof(su2_t));
        V1_su2 = (su2_t *)malloc((size_t)N1 * sizeof(su2_t));
        for (int i = 0; i < N0; i++) U_su2[i]  = (su2_t){1.0, 0.0, 0.0, 0.0};
        for (int i = 0; i < N1; i++) V1_su2[i] = (su2_t){1.0, 0.0, 0.0, 0.0};
        if (bg_mode == 1) {
            int e1_0 = m2.paths[0].lnk[0];
            int u0   = m1.paths[7 * e1_0].lnk[0];
            V1_su2[e1_0] = (su2_t){-1.0, 0.0, 0.0, 0.0};
            U_su2[u0]    = (su2_t){-1.0, 0.0, 0.0, 0.0};
        }
    } else if (group_id == 2) {
        U_u1  = (double *)calloc((size_t)N0, sizeof(double));
        V1_u1 = (double *)calloc((size_t)N1, sizeof(double));
        if (bg_mode == 1) {
            int e1_0 = m2.paths[0].lnk[0];
            int u0   = m1.paths[7 * e1_0].lnk[0];
            V1_u1[e1_0] = M_PI; U_u1[u0] = M_PI;
        }
    } else {
        U_o2  = (o2_t *)malloc((size_t)N0 * sizeof(o2_t));
        V1_o2 = (o2_t *)malloc((size_t)N1 * sizeof(o2_t));
        for (int i = 0; i < N0; i++) U_o2[i]  = (o2_t){0, 0.0};
        for (int i = 0; i < N1; i++) V1_o2[i] = (o2_t){0, 0.0};
        if (bg_mode == 1) {
            int e1_0 = m2.paths[0].lnk[0];
            int u0   = m1.paths[7 * e1_0].lnk[0];
            V1_o2[e1_0] = (o2_t){0, M_PI}; U_o2[u0] = (o2_t){0, M_PI};
        }
    }

    double a0 = 0.0, t0 = 0.0, a1 = 0.0, t1 = 0.0;
    for (int t = 0; t < n_therm; t++) {
        if (group_id == 0) {
            sweep_su2_ape_layer(&lat0, NULL, &m1, NULL,  U_su2,  V1_su2, NULL,   b0,  0.0,    kappa1, 0, 2, &rng, &a0, &t0);
            sweep_su2_ape_layer(&lat0, NULL, &m1, NULL,  U_su2,  V1_su2, NULL,   b0,  0.0,    kappa1, 1, 0, &rng, &a0, &t0);
            sweep_su2_ape_layer(&lat1, &m1,  &m2, U_su2, V1_su2, NULL,   V2_sgn, 0.0, kappa1, kappa2, 0, 2, &rng, &a1, &t1);
            sweep_su2_ape_layer(&lat1, &m1,  &m2, U_su2, V1_su2, NULL,   V2_sgn, 0.0, kappa1, kappa2, 1, 0, &rng, &a1, &t1);
        } else if (group_id == 2) {
            sweep_u1_ape_layer(&lat0, NULL, &m1, NULL, U_u1,  V1_u1, NULL,   b0,  0.0,    kappa1, 0, 2, &rng, &a0, &t0);
            sweep_u1_ape_layer(&lat0, NULL, &m1, NULL, U_u1,  V1_u1, NULL,   b0,  0.0,    kappa1, 1, 0, &rng, &a0, &t0);
            sweep_u1_ape_layer(&lat1, &m1,  &m2, U_u1, V1_u1, NULL,  V2_sgn, 0.0, kappa1, kappa2, 0, 2, &rng, &a1, &t1);
            sweep_u1_ape_layer(&lat1, &m1,  &m2, U_u1, V1_u1, NULL,  V2_sgn, 0.0, kappa1, kappa2, 1, 0, &rng, &a1, &t1);
        } else {
            sweep_o2_ape_layer(&lat0, NULL, &m1, NULL, U_o2,  V1_o2, NULL,   b0,  0.0,    kappa1, 2, &rng, &a0, &t0);
            sweep_o2_ape_layer(&lat1, &m1,  &m2, U_o2, V1_o2, NULL,  V2_sgn, 0.0, kappa1, kappa2, 2, &rng, &a1, &t1);
        }
    }

    a0 = t0 = a1 = t1 = 0.0;
    double *b_dot = (double *)malloc((size_t)N2 * sizeof(double));
    double *b_t   = (double *)malloc((size_t)N2 * (size_t)d * sizeof(double));
    memset(out_A_row, 0, (size_t)N2 * sizeof(double));
    double sum_dot = 0.0, sum_t2 = 0.0, sum_p0 = 0.0, sum_p1 = 0.0, sum_al1 = 0.0;
    int diag_cnt = 0;

    for (int m = 0; m < n_meas; m++) {
        for (int sk = 0; sk < n_skip; sk++) {
            if (group_id == 0) {
                sweep_su2_ape_layer(&lat0, NULL, &m1, NULL,  U_su2,  V1_su2, NULL,   b0,  0.0,    kappa1, 0, 2, &rng, &a0, &t0);
                sweep_su2_ape_layer(&lat0, NULL, &m1, NULL,  U_su2,  V1_su2, NULL,   b0,  0.0,    kappa1, 1, 0, &rng, &a0, &t0);
                sweep_su2_ape_layer(&lat1, &m1,  &m2, U_su2, V1_su2, NULL,   V2_sgn, 0.0, kappa1, kappa2, 0, 2, &rng, &a1, &t1);
                sweep_su2_ape_layer(&lat1, &m1,  &m2, U_su2, V1_su2, NULL,   V2_sgn, 0.0, kappa1, kappa2, 1, 0, &rng, &a1, &t1);
            } else if (group_id == 2) {
                sweep_u1_ape_layer(&lat0, NULL, &m1, NULL, U_u1,  V1_u1, NULL,   b0,  0.0,    kappa1, 0, 2, &rng, &a0, &t0);
                sweep_u1_ape_layer(&lat0, NULL, &m1, NULL, U_u1,  V1_u1, NULL,   b0,  0.0,    kappa1, 1, 0, &rng, &a0, &t0);
                sweep_u1_ape_layer(&lat1, &m1,  &m2, U_u1, V1_u1, NULL,  V2_sgn, 0.0, kappa1, kappa2, 0, 2, &rng, &a1, &t1);
                sweep_u1_ape_layer(&lat1, &m1,  &m2, U_u1, V1_u1, NULL,  V2_sgn, 0.0, kappa1, kappa2, 1, 0, &rng, &a1, &t1);
            } else {
                sweep_o2_ape_layer(&lat0, NULL, &m1, NULL, U_o2,  V1_o2, NULL,   b0,  0.0,    kappa1, 2, &rng, &a0, &t0);
                sweep_o2_ape_layer(&lat1, &m1,  &m2, U_o2, V1_o2, NULL,  V2_sgn, 0.0, kappa1, kappa2, 2, &rng, &a1, &t1);
            }
        }

        for (int e2 = 0; e2 < N2; e2++) {
            double sg = V2_sgn[e2];
            if (group_id == 0) {
                su2_t B = su2_proj(eval_M_su2(&m2, V1_su2, e2));
                b_dot[e2] = sg * B.a0;
                b_t[3*e2 + 0] = sg * B.a1; b_t[3*e2 + 1] = sg * B.a2; b_t[3*e2 + 2] = sg * B.a3;
            } else if (group_id == 2) {
                double B = u1_proj(eval_M_u1(&m2, V1_u1, e2));
                b_dot[e2] = sg * cos(B); b_t[e2] = sg * sin(B);
            } else {
                o2_t B = o2_proj(eval_M_o2(&m2, V1_o2, e2));
                if (B.s == 0) { b_dot[e2] = sg * cos(B.th); b_t[e2] = sg * sin(B.th); }
                else          { b_dot[e2] = 0.0;            b_t[e2] = 0.0; }
            }
        }

        if (bg_mode == 0) {
            for (int e = 0; e < N2; e++) {
                sum_dot += b_dot[e];
                for (int a = 0; a < d; a++) { double v = b_t[e*d + a]; sum_t2 += v * v; }
            }
            for (int X = 0; X < V2; X++) {
                int e = 4 * X + 0;
                const int *sh = shift_tab + X * V2;
                if (d == 3) {
                    double t0v = b_t[3*e+0], t1v = b_t[3*e+1], t2v = b_t[3*e+2];
                    for (int dX = 0; dX < V2; dX++) {
                        int Y = sh[dX];
                        for (int nu = 0; nu < 4; nu++) {
                            int f = 4*Y + nu;
                            out_A_row[4*dX + nu] += t0v*b_t[3*f+0] + t1v*b_t[3*f+1] + t2v*b_t[3*f+2];
                        }
                    }
                } else {
                    double t0v = b_t[e];
                    for (int dX = 0; dX < V2; dX++) {
                        int Y = sh[dX];
                        for (int nu = 0; nu < 4; nu++)
                            out_A_row[4*dX + nu] += t0v * b_t[4*Y + nu];
                    }
                }
            }
        } else {
            sum_dot += b_dot[0];
            for (int a = 0; a < d; a++) { double v = b_t[a]; sum_t2 += v * v; }
            if (d == 3) {
                double t0v = b_t[0], t1v = b_t[1], t2v = b_t[2];
                for (int f = 0; f < N2; f++)
                    out_A_row[f] += t0v*b_t[3*f+0] + t1v*b_t[3*f+1] + t2v*b_t[3*f+2];
            } else {
                double t0v = b_t[0];
                for (int f = 0; f < N2; f++) out_A_row[f] += t0v * b_t[f];
            }
        }

        if ((m & 7) == 0) {
            if (group_id == 0) {
                sum_p0 += avg_plaq_su2(&lat0, U_su2);
                sum_p1 += avg_plaq_su2(&lat1, V1_su2);
                sum_al1 += avg_align_su2(&m1, U_su2, V1_su2);
            } else if (group_id == 2) {
                sum_p0 += avg_plaq_u1(&lat0, U_u1);
                sum_p1 += avg_plaq_u1(&lat1, V1_u1);
                sum_al1 += avg_align_u1(&m1, U_u1, V1_u1);
            } else {
                sum_p0 += avg_plaq_o2(&lat0, U_o2);
                sum_p1 += avg_plaq_o2(&lat1, V1_o2);
                sum_al1 += avg_align_o2(&m1, U_o2, V1_o2);
            }
            diag_cnt++;
        }
    }

    double k2_over_d = (kappa2 * kappa2) / (double)d;
    if (bg_mode == 0) {
        double inv_all = 1.0 / ((double)n_meas * (double)N2);
        double mdot = sum_dot * inv_all;
        double mt2  = sum_t2 * inv_all / (double)d;
        out_diag[0] = kappa2 * mdot - kappa2 * kappa2 * mt2;
        out_diag[1] = mdot;
        double scale_row = -k2_over_d / ((double)n_meas * (double)V2);
        for (int f = 0; f < N2; f++) out_A_row[f] *= scale_row;
    } else {
        double invM = 1.0 / (double)n_meas;
        double mdot = sum_dot * invM;
        double mt2  = sum_t2 * invM / (double)d;
        out_diag[0] = kappa2 * mdot - kappa2 * kappa2 * mt2;
        out_diag[1] = mdot;
        double scale_row = -k2_over_d * invM;
        for (int f = 0; f < N2; f++) out_A_row[f] *= scale_row;
    }
    out_diag[2] = (diag_cnt > 0) ? (sum_p0  / (double)diag_cnt) : 0.0;
    out_diag[3] = (diag_cnt > 0) ? (sum_p1  / (double)diag_cnt) : 0.0;
    out_diag[4] = (diag_cnt > 0) ? (sum_al1 / (double)diag_cnt) : 0.0;
    out_diag[5] = (t0 > 0.0) ? (a0 / t0) : 1.0;
    out_diag[6] = (t1 > 0.0) ? (a1 / t1) : 1.0;

    free(b_dot); free(b_t);
    if (shift_tab) free(shift_tab);
    free(V2_sgn);
    if (U_su2) { free(U_su2); free(V1_su2); }
    if (U_u1)  { free(U_u1);  free(V1_u1);  }
    if (U_o2)  { free(U_o2);  free(V1_o2);  }
    free_ape2(&m1); free_ape2(&m2);
    lat_free(&lat0); lat_free(&lat1); lat_free(&lat2);
}


/* ======================= Wave 29 Extension: TRUE O(2) Ordered/Random Start + Det-Line Tracking ======================= */
static void eval_o2_det_lines_4d(const lat_t *lat, const o2_t *U, double det_out[4]) {
    int L = lat->L;
    double inv_slice = 1.0 / (double)(L * L * L);
    for (int mu = 0; mu < 4; mu++) {
        double s = 0.0;
        for (int a = 0; a < L; a++)
        for (int b = 0; b < L; b++)
        for (int c = 0; c < L; c++) {
            int p = 0;
            for (int k = 0; k < L; k++) {
                int x0, x1, x2, x3;
                if (mu == 0)      { x0 = k; x1 = a; x2 = b; x3 = c; }
                else if (mu == 1) { x0 = a; x1 = k; x2 = b; x3 = c; }
                else if (mu == 2) { x0 = a; x1 = b; x2 = k; x3 = c; }
                else              { x0 = a; x1 = b; x2 = c; x3 = k; }
                p ^= U[4 * l_idx(L, x0, x1, x2, x3) + mu].s;
            }
            s += (p == 0) ? 1.0 : -1.0;
        }
        det_out[mu] = s * inv_slice;
    }
}

void run_o2_ape2_3step_sector_chain(
    int L3,
    int bg_mode,       /* 0 = V_3 = I, 1 = V_3 = V_flip */
    int init_mode,     /* 0 = ordered (trivial det sector), 1 = random Haar (tracks det sector trapping!) */
    double b0,
    double kappa1,
    double kappa2,
    double kappa3,
    double w_st,
    int n_therm,
    int n_meas,
    int n_skip,
    uint64_t seed,
    double *out_diag,  /* length 14: [0..9 same as run_ape2_3step_ward_chain, 10..13 = det_lines_U[0..3]] */
    double *out_A_row  /* length 4 * L3^4 */
) {
    int L2 = 2 * L3, L1 = 4 * L3, L0 = 8 * L3;
    lat_t lat0, lat1, lat2, lat3;
    lat_init(&lat0, L0); lat_init(&lat1, L1); lat_init(&lat2, L2); lat_init(&lat3, L3);
    ape2_t m1, m2, m3;
    build_ape2(&lat0, &lat1, w_st, &m1);
    build_ape2(&lat1, &lat2, w_st, &m2);
    build_ape2(&lat2, &lat3, w_st, &m3);

    int N0 = m1.Nf, N1 = m1.Nc, N2 = m2.Nc, N3 = m3.Nc, V3 = lat3.V;
    double *V3_sgn = (double *)malloc((size_t)N3 * sizeof(double));
    for (int e = 0; e < N3; e++) V3_sgn[e] = 1.0;
    if (bg_mode == 1) V3_sgn[0] = -1.0;

    int *shift_tab = NULL;
    if (bg_mode == 0) {
        shift_tab = (int *)malloc((size_t)V3 * (size_t)V3 * sizeof(int));
        for (int X = 0; X < V3; X++) {
            int x0 = lat3.coords[4*X+0], x1 = lat3.coords[4*X+1],
                x2 = lat3.coords[4*X+2], x3 = lat3.coords[4*X+3];
            for (int dX = 0; dX < V3; dX++) {
                int y0 = (x0 + lat3.coords[4*dX+0]) % L3;
                int y1 = (x1 + lat3.coords[4*dX+1]) % L3;
                int y2 = (x2 + lat3.coords[4*dX+2]) % L3;
                int y3 = (x3 + lat3.coords[4*dX+3]) % L3;
                shift_tab[X * V3 + dX] = l_idx(L3, y0, y1, y2, y3);
            }
        }
    }

    rng_t rng; rng_init(&rng, seed);
    o2_t *U_o2  = (o2_t *)malloc((size_t)N0 * sizeof(o2_t));
    o2_t *V1_o2 = (o2_t *)malloc((size_t)N1 * sizeof(o2_t));
    o2_t *V2_o2 = (o2_t *)malloc((size_t)N2 * sizeof(o2_t));

    if (init_mode == 0) {
        for (int i = 0; i < N0; i++) U_o2[i]  = (o2_t){0, 0.0};
        for (int i = 0; i < N1; i++) V1_o2[i] = (o2_t){0, 0.0};
        for (int i = 0; i < N2; i++) V2_o2[i] = (o2_t){0, 0.0};
        if (bg_mode == 1) {
            int e2_0 = m3.paths[0].lnk[0];
            int e1_0 = m2.paths[7 * e2_0].lnk[0];
            int u0   = m1.paths[7 * e1_0].lnk[0];
            V2_o2[e2_0] = (o2_t){0, M_PI};
            V1_o2[e1_0] = (o2_t){0, M_PI};
            U_o2[u0]    = (o2_t){0, M_PI};
        }
    } else {
        for (int i = 0; i < N0; i++) U_o2[i]  = (o2_t){(rng_u01(&rng) < 0.5) ? 0 : 1, (2.0*rng_u01(&rng)-1.0)*M_PI};
        for (int i = 0; i < N1; i++) V1_o2[i] = (o2_t){(rng_u01(&rng) < 0.5) ? 0 : 1, (2.0*rng_u01(&rng)-1.0)*M_PI};
        for (int i = 0; i < N2; i++) V2_o2[i] = (o2_t){(rng_u01(&rng) < 0.5) ? 0 : 1, (2.0*rng_u01(&rng)-1.0)*M_PI};
    }

    double a0 = 0.0, t0 = 0.0, a1 = 0.0, t1 = 0.0, a2 = 0.0, t2 = 0.0;
    for (int t = 0; t < n_therm; t++) {
        sweep_o2_ape_layer(&lat0, NULL, &m1, NULL,  U_o2,  V1_o2, NULL,   b0,  0.0,    kappa1, 2, &rng, &a0, &t0);
        sweep_o2_ape_layer(&lat1, &m1,  &m2, U_o2,  V1_o2, V2_o2, NULL,   0.0, kappa1, kappa2, 2, &rng, &a1, &t1);
        sweep_o2_ape_layer(&lat2, &m2,  &m3, V1_o2, V2_o2, NULL,  V3_sgn, 0.0, kappa2, kappa3, 2, &rng, &a2, &t2);
    }

    a0 = t0 = a1 = t1 = a2 = t2 = 0.0;
    double *b_dot = (double *)malloc((size_t)N3 * sizeof(double));
    double *b_t   = (double *)malloc((size_t)N3 * sizeof(double));
    memset(out_A_row, 0, (size_t)N3 * sizeof(double));
    double sum_dot = 0.0, sum_t2 = 0.0;
    double sum_p0 = 0.0, sum_p1 = 0.0, sum_p2 = 0.0, sum_al1 = 0.0, sum_al2 = 0.0;
    double sum_det[4] = {0.0, 0.0, 0.0, 0.0};
    int diag_cnt = 0;

    for (int m = 0; m < n_meas; m++) {
        for (int sk = 0; sk < n_skip; sk++) {
            sweep_o2_ape_layer(&lat0, NULL, &m1, NULL,  U_o2,  V1_o2, NULL,   b0,  0.0,    kappa1, 2, &rng, &a0, &t0);
            sweep_o2_ape_layer(&lat1, &m1,  &m2, U_o2,  V1_o2, V2_o2, NULL,   0.0, kappa1, kappa2, 2, &rng, &a1, &t1);
            sweep_o2_ape_layer(&lat2, &m2,  &m3, V1_o2, V2_o2, NULL,  V3_sgn, 0.0, kappa2, kappa3, 2, &rng, &a2, &t2);
        }
        for (int e = 0; e < N3; e++) {
            double sg = V3_sgn[e];
            o2_t B = o2_proj(eval_M_o2(&m3, V2_o2, e));
            if (B.s == 0) { b_dot[e] = sg * cos(B.th); b_t[e] = sg * sin(B.th); }
            else          { b_dot[e] = 0.0;            b_t[e] = 0.0; }
        }
        if (bg_mode == 0) {
            for (int e = 0; e < N3; e++) { sum_dot += b_dot[e]; sum_t2 += b_t[e] * b_t[e]; }
            for (int X = 0; X < V3; X++) {
                int e = 4 * X + 0;
                const int *sh = shift_tab + X * V3;
                double t0v = b_t[e];
                for (int dX = 0; dX < V3; dX++) {
                    int Y = sh[dX];
                    for (int nu = 0; nu < 4; nu++) out_A_row[4*dX + nu] += t0v * b_t[4*Y + nu];
                }
            }
        } else {
            sum_dot += b_dot[0]; sum_t2 += b_t[0] * b_t[0];
            double t0v = b_t[0];
            for (int f = 0; f < N3; f++) out_A_row[f] += t0v * b_t[f];
        }
        if ((m & 7) == 0) {
            sum_p0 += avg_plaq_o2(&lat0, U_o2);
            sum_p1 += avg_plaq_o2(&lat1, V1_o2);
            sum_p2 += avg_plaq_o2(&lat2, V2_o2);
            sum_al1 += avg_align_o2(&m1, U_o2, V1_o2);
            sum_al2 += avg_align_o2(&m2, V1_o2, V2_o2);
            double dl[4]; eval_o2_det_lines_4d(&lat0, U_o2, dl);
            for (int k = 0; k < 4; k++) sum_det[k] += dl[k];
            diag_cnt++;
        }
    }

    double k3_sq = kappa3 * kappa3;
    if (bg_mode == 0) {
        double inv_all = 1.0 / ((double)n_meas * (double)N3);
        double mdot = sum_dot * inv_all;
        double mt2  = sum_t2 * inv_all;
        out_diag[0] = kappa3 * mdot - k3_sq * mt2;
        out_diag[1] = mdot;
        double scale_row = -k3_sq / ((double)n_meas * (double)V3);
        for (int f = 0; f < N3; f++) out_A_row[f] *= scale_row;
    } else {
        double invM = 1.0 / (double)n_meas;
        double mdot = sum_dot * invM;
        double mt2  = sum_t2 * invM;
        out_diag[0] = kappa3 * mdot - k3_sq * mt2;
        out_diag[1] = mdot;
        double scale_row = -k3_sq * invM;
        for (int f = 0; f < N3; f++) out_A_row[f] *= scale_row;
    }
    out_diag[2] = (diag_cnt > 0) ? (sum_p0  / (double)diag_cnt) : 0.0;
    out_diag[3] = (diag_cnt > 0) ? (sum_p1  / (double)diag_cnt) : 0.0;
    out_diag[4] = (diag_cnt > 0) ? (sum_p2  / (double)diag_cnt) : 0.0;
    out_diag[5] = (diag_cnt > 0) ? (sum_al1 / (double)diag_cnt) : 0.0;
    out_diag[6] = (diag_cnt > 0) ? (sum_al2 / (double)diag_cnt) : 0.0;
    out_diag[7] = (t0 > 0.0) ? (a0 / t0) : 1.0;
    out_diag[8] = (t1 > 0.0) ? (a1 / t1) : 1.0;
    out_diag[9] = (t2 > 0.0) ? (a2 / t2) : 1.0;
    for (int k = 0; k < 4; k++)
        out_diag[10 + k] = (diag_cnt > 0) ? (sum_det[k] / (double)diag_cnt) : 0.0;

    free(b_dot); free(b_t);
    if (shift_tab) free(shift_tab);
    free(V3_sgn);
    free(U_o2); free(V1_o2); free(V2_o2);
    free_ape2(&m1); free_ape2(&m2); free_ape2(&m3);
    lat_free(&lat0); lat_free(&lat1); lat_free(&lat2); lat_free(&lat3);
}
