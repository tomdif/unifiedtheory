/*
 * _wave31_o2_villain_and_blocked_sc_kernel.c
 *
 * Wave 31 Pillar-4 C Kernel (strictly inside mass_gap_swarm_20261221/route_f_formal_comp/):
 *   Part A: Exact RP-Positive TRUE 4D O(2) Villain `ape2^3` (16^4 -> 8^4 -> 4^4 -> 2^4)
 *           for floored-pin `kappa_j = max(2.5 b_0, 3.0)` KT-2 verification,
 *           with exact determinant-line tracking (`trivDet`) & `<alice_frac>` measurement,
 *           plus exact b_HK = 0 joint-Gibbs detailed-balance self-test.
 *   Part B: Exact Forward 1-Step & 2-Step `ape2(w_st=0.25, alpha=2.5)` Blocked
 *           `WILSON_SIGNED_CLOCKS` Tube Correlators on `8^3 x 32 -> 4^3 x 16 -> 2^3 x 8`
 *           (measuring BOTH soft-pinned V^(k) AND hard-projected B^(k) for 4D SU(2) and TRUE 4D O(2),
 *            plus exact gauge-covariance & parity self-test).
 *
 * Compile: clang -O3 -Wall -Wextra -Werror -shared -fPIC ... -lm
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
    uint64_t x = seed ^ 0x5c2f81e4a9d3b701ULL;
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

/* ======================= Group Algebra (SU(2) & TRUE O(2)) ======================= */
typedef struct { double a0, a1, a2, a3; } su2_t;
typedef struct { int s; double th; } o2_t;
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
static inline su2_t su2_add(su2_t a, su2_t b) { return (su2_t){a.a0+b.a0, a.a1+b.a1, a.a2+b.a2, a.a3+b.a3}; }
static inline su2_t su2_scale(su2_t a, double c) { return (su2_t){c*a.a0, c*a.a1, c*a.a2, c*a.a3}; }
static inline double su2_dot(su2_t a, su2_t b) { return a.a0*b.a0 + a.a1*b.a1 + a.a2*b.a2 + a.a3*b.a3; }
static inline double su2_norm(su2_t a) { return sqrt(su2_dot(a, a)); }
static inline su2_t su2_proj(su2_t m) {
    double n = su2_norm(m);
    return (n > 1e-14) ? su2_scale(m, 1.0 / n) : (su2_t){1.0, 0.0, 0.0, 0.0};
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
    if (rp >= rm) return (rp > 1e-14) ? (o2_t){0, atan2(M.b, M.a)} : (o2_t){0, 0.0};
    else          return (rm > 1e-14) ? (o2_t){1, atan2(M.d, M.c)} : (o2_t){1, 0.0};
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

/* Sample V in TRUE O(2) from exp(kappa * o2_dot_elem(V, B)) */
static o2_t o2_sample_vmf_around(rng_t *r, o2_t B, double kappa) {
    if (kappa <= 1e-12) {
        return (o2_t){ (rng_u01(r) < 0.5) ? 0 : 1, (2.0 * rng_u01(r) - 1.0) * M_PI };
    }
    double lp = log_i0(kappa), lm = 0.0;
    double mx = (lp > lm) ? lp : lm;
    double wp = exp(lp - mx), wm = exp(lm - mx);
    o2_t d;
    if (rng_u01(r) < wp / (wp + wm)) {
        d = (o2_t){ 0, sample_vonmises(r, kappa) };
    } else {
        d = (o2_t){ 1, (2.0 * rng_u01(r) - 1.0) * M_PI };
    }
    return o2_mul(B, o2_inv(d));
}

/* Exact RP-positive TRUE O(2) Villain plaquette log-weight:
 *   s=0: b + log sum_{m=-8..8} exp(-0.5*b*(th - 2*pi*m)^2)
 *   s=1: 0.0   (all character coefficients strictly positive for all b > 0!)
 *   b=0: 0.0   (exact uniform Haar measure on O(2))
 */
static inline double vil_logw_u1(double b, double theta) {
    if (b <= 1e-12) return 0.0;
    double th = wrap_pi(theta);
    double emax = -0.5 * b * th * th;
    double sum = 1.0;
    for (int m = 1; m <= 8; m++) {
        double tp = th + 2.0 * M_PI * (double)m;
        double tm = th - 2.0 * M_PI * (double)m;
        double ep = -0.5 * b * tp * tp - emax;
        double em = -0.5 * b * tm * tm - emax;
        if (ep > -700.0) sum += exp(ep);
        if (em > -700.0) sum += exp(em);
    }
    return emax + log(sum);
}

static inline double o2_vil_logw(double b, o2_t P) {
    if (b <= 1e-12) return 0.0;
    if (P.s != 0) return 0.0;
    return b + vil_logw_u1(b, P.th);
}

/* ======================= Anisotropic 4D Lattice & ape2 Map ======================= */
typedef struct {
    int L[4], V;
    int *up, *dn, *par, *coords;
} lat4_t;

static inline int l4_idx(const int L[4], int x0, int x1, int x2, int x3) {
    return (((x0 % L[0] + L[0]) % L[0]) * L[1] + ((x1 % L[1] + L[1]) % L[1])) * L[2] * L[3]
         + ((x2 % L[2] + L[2]) % L[2]) * L[3] + ((x3 % L[3] + L[3]) % L[3]);
}

static void lat4_init(lat4_t *lat, int L0, int L1, int L2, int L3) {
    lat->L[0] = L0; lat->L[1] = L1; lat->L[2] = L2; lat->L[3] = L3;
    lat->V = L0 * L1 * L2 * L3;
    lat->up = (int *)malloc((size_t)4 * lat->V * sizeof(int));
    lat->dn = (int *)malloc((size_t)4 * lat->V * sizeof(int));
    lat->par = (int *)malloc((size_t)lat->V * sizeof(int));
    lat->coords = (int *)malloc((size_t)4 * lat->V * sizeof(int));
    for (int x0 = 0; x0 < L0; x0++)
    for (int x1 = 0; x1 < L1; x1++)
    for (int x2 = 0; x2 < L2; x2++)
    for (int x3 = 0; x3 < L3; x3++) {
        int id = l4_idx(lat->L, x0, x1, x2, x3);
        lat->coords[4*id+0] = x0; lat->coords[4*id+1] = x1;
        lat->coords[4*id+2] = x2; lat->coords[4*id+3] = x3;
        lat->par[id] = (x0 + x1 + x2 + x3) & 1;
        int c[4] = {x0, x1, x2, x3};
        for (int mu = 0; mu < 4; mu++) {
            int cp[4] = {c[0], c[1], c[2], c[3]};
            int cm[4] = {c[0], c[1], c[2], c[3]};
            cp[mu] = (cp[mu] + 1) % lat->L[mu];
            cm[mu] = (cm[mu] + lat->L[mu] - 1) % lat->L[mu];
            lat->up[4*id + mu] = l4_idx(lat->L, cp[0], cp[1], cp[2], cp[3]);
            lat->dn[4*id + mu] = l4_idx(lat->L, cm[0], cm[1], cm[2], cm[3]);
        }
    }
}

static void lat4_free(lat4_t *lat) {
    free(lat->up); free(lat->dn); free(lat->par); free(lat->coords);
}

typedef struct { int len, lnk[4], dag[4]; double w; } ape_path_t;
typedef struct { int e, p_idx, pos; } ape_inc_t;
typedef struct {
    int Nf, Nc;
    double w_st;
    ape_path_t *paths;
    int *inc_off;
    ape_inc_t *inc_list;
} ape2_t;

static void build_ape2_4(const lat4_t *flat, const lat4_t *clat, double w_st, ape2_t *m) {
    m->Nf = 4 * flat->V;
    m->Nc = 4 * clat->V;
    m->w_st = w_st;
    m->paths = (ape_path_t *)malloc((size_t)m->Nc * 7 * sizeof(ape_path_t));
    int *cnt = (int *)calloc((size_t)m->Nf, sizeof(int));
    for (int X = 0; X < clat->V; X++) {
        int x0 = l4_idx(flat->L, 2*clat->coords[4*X+0], 2*clat->coords[4*X+1],
                        2*clat->coords[4*X+2], 2*clat->coords[4*X+3]);
        for (int mu = 0; mu < 4; mu++) {
            int e = 4 * X + mu;
            int x1 = flat->up[4*x0 + mu], x2 = flat->up[4*x1 + mu];
            ape_path_t *ep = m->paths + 7 * e;
            ep[0].len = 2; ep[0].w = 1.0;
            ep[0].lnk[0] = 4*x0 + mu; ep[0].dag[0] = 0;
            ep[0].lnk[1] = 4*x1 + mu; ep[0].dag[1] = 0;
            ep[0].lnk[2] = ep[0].lnk[3] = -1; ep[0].dag[2] = ep[0].dag[3] = 0;
            int pi = 1;
            for (int nu = 0; nu < 4; nu++) {
                if (nu == mu) continue;
                int x0p = flat->up[4*x0 + nu], x1p = flat->up[4*x1 + nu];
                ep[pi].len = 4; ep[pi].w = w_st;
                ep[pi].lnk[0] = 4*x0  + nu; ep[pi].dag[0] = 0;
                ep[pi].lnk[1] = 4*x0p + mu; ep[pi].dag[1] = 0;
                ep[pi].lnk[2] = 4*x1p + mu; ep[pi].dag[2] = 0;
                ep[pi].lnk[3] = 4*x2  + nu; ep[pi].dag[3] = 1;
                pi++;
                int x0m = flat->dn[4*x0 + nu], x1m = flat->dn[4*x1 + nu], x2m = flat->dn[4*x2 + nu];
                ep[pi].len = 4; ep[pi].w = w_st;
                ep[pi].lnk[0] = 4*x0m + nu; ep[pi].dag[0] = 1;
                ep[pi].lnk[1] = 4*x0m + mu; ep[pi].dag[1] = 0;
                ep[pi].lnk[2] = 4*x1m + mu; ep[pi].dag[2] = 0;
                ep[pi].lnk[3] = 4*x2m + nu; ep[pi].dag[3] = 0;
                pi++;
            }
            int np = (w_st == 0.0) ? 1 : 7;
            for (int p = 0; p < np; p++)
                for (int k = 0; k < ep[p].len; k++) cnt[ep[p].lnk[k]]++;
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
    free(cnt); free(cur);
}

static void free_ape2(ape2_t *m) { free(m->paths); free(m->inc_off); free(m->inc_list); }

/* Path evaluators */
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
    if (m->w_st != 0.0)
        for (int p = 1; p < 7; p++) M = su2_add(M, su2_scale(eval_path_su2(&ep[p], U), ep[p].w));
    return M;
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
    if (m->w_st != 0.0)
        for (int p = 1; p < 7; p++) o2mat_add(&M, eval_path_o2(&ep[p], U), ep[p].w);
    return M;
}
static inline void eval_LR_o2(const ape_path_t *pt, int pos, const o2_t *U, o2_t *L, o2_t *R) {
    o2_t l = {0, 0.0}, r = {0, 0.0};
    for (int k = 0; k < pos; k++) l = o2_mul(l, pt->dag[k] ? o2_inv(U[pt->lnk[k]]) : U[pt->lnk[k]]);
    for (int k = pos + 1; k < pt->len; k++) r = o2_mul(r, pt->dag[k] ? o2_inv(U[pt->lnk[k]]) : U[pt->lnk[k]]);
    *L = l; *R = r;
}

/* =========================================================================
 * PART A: TRUE 4D O(2) VILLAIN `ape2^3` (16^4 -> 8^4 -> 4^4 -> 2^4)
 * ========================================================================= */
static void sweep_o2_vil_U(
    const lat4_t *lat0, const ape2_t *m1, double b_hk,
    o2_t *U, const o2_t *V1, double k1, int n_hit,
    rng_t *rng, double *acc_u, double *tot_u
) {
    double b_prop = (b_hk > 1e-12) ? b_hk : 0.0;
    for (int p = 0; p < 2; p++)
    for (int mu = 0; mu < 4; mu++)
    for (int x = 0; x < lat0->V; x++) {
        if (lat0->par[x] != p) continue;
        int u = 4 * x + mu;

        o2_t W[6];
        double H_pl[4] = {0.0, 0.0, 0.0, 0.0};
        double S_vil_old = 0.0;
        if (b_hk > 1e-12) {
            int xpm = lat0->up[4*x + mu];
            int sj = 0;
            for (int nu = 0; nu < 4; nu++) {
                if (nu == mu) continue;
                int xpn = lat0->up[4*x + nu];
                o2_t Wf = o2_mul(o2_mul(U[4*xpm + nu], o2_inv(U[4*xpn + mu])), o2_inv(U[4*x + nu]));
                int xmn = lat0->dn[4*x + nu], xpmmn = lat0->dn[4*xpm + nu];
                o2_t Wb = o2_mul(o2_mul(o2_inv(U[4*xpmmn + nu]), o2_inv(U[4*xmn + mu])), U[4*xmn + nu]);
                W[sj++] = Wf; W[sj++] = Wb;
                o2_add_field(H_pl, Wf, b_prop);
                o2_add_field(H_pl, Wb, b_prop);
                S_vil_old += o2_vil_logw(b_hk, o2_mul(U[u], Wf));
                S_vil_old += o2_vil_logw(b_hk, o2_mul(U[u], Wb));
            }
        }

        int i0 = m1->inc_off[u], i1 = m1->inc_off[u + 1];
        int n_inc = i1 - i0;
        o2mat_t M_rest[8];
        o2_t L_arr[8], R_arr[8], Ve_arr[8];
        double w_arr[8];
        int dag_arr[8];
        double Hp[4] = {0.0, 0.0, 0.0, 0.0};
        double S_pin_old = 0.0;
        if (n_inc > 0 && k1 > 0.0) {
            for (int k = 0; k < n_inc; k++) {
                ape_inc_t inc = m1->inc_list[i0 + k];
                const ape_path_t *pt = m1->paths + 7 * inc.e + inc.p_idx;
                o2mat_t M_full = eval_M_o2(m1, U, inc.e);
                o2_t L, R;
                eval_LR_o2(pt, inc.pos, U, &L, &R);
                int isd = pt->dag[inc.pos];
                o2_t Ug = isd ? o2_inv(U[u]) : U[u];
                o2_t g_old = o2_mul(o2_mul(L, Ug), R);
                M_rest[k] = o2mat_sub(M_full, g_old, pt->w);
                L_arr[k] = L; R_arr[k] = R; w_arr[k] = pt->w; dag_arr[k] = isd;
                o2_t Ve = V1[inc.e];
                Ve_arr[k] = Ve;
                S_pin_old += k1 * o2_dot_elem(Ve, o2_proj(M_full));
                double denom = (m1->w_st == 0.0) ? 1.0 : fmax(0.5, o2mat_norm(M_rest[k]));
                double sc = k1 * pt->w / denom;
                o2_t W_lin = isd ? o2_mul(o2_mul(o2_inv(L), Ve), o2_inv(R))
                                 : o2_mul(o2_mul(R, o2_inv(Ve)), L);
                o2_add_field(Hp, W_lin, sc);
            }
        }

        double Ht[4] = { H_pl[0]+Hp[0], H_pl[1]+Hp[1], H_pl[2]+Hp[2], H_pl[3]+Hp[3] };
        double lin_old = o2_dot_field(U[u], Ht);
        int hits = (n_inc > 0 && k1 > 0.0) ? n_hit : 1;
        for (int h = 0; h < hits; h++) {
            o2_t Up = o2_sample_from_vec(rng, Ht);
            if (b_hk <= 1e-12 && (n_inc == 0 || k1 <= 0.0 || m1->w_st == 0.0)) {
                U[u] = Up;
                (*acc_u) += 1.0; (*tot_u) += 1.0;
                break;
            }
            double S_vil_new = 0.0;
            if (b_hk > 1e-12) {
                for (int sj = 0; sj < 6; sj++) S_vil_new += o2_vil_logw(b_hk, o2_mul(Up, W[sj]));
            }
            double S_pin_new = 0.0;
            if (n_inc > 0 && k1 > 0.0) {
                for (int k = 0; k < n_inc; k++) {
                    o2_t Ug = dag_arr[k] ? o2_inv(Up) : Up;
                    o2_t g_new = o2_mul(o2_mul(L_arr[k], Ug), R_arr[k]);
                    o2mat_t M_new = o2mat_plus(M_rest[k], g_new, w_arr[k]);
                    S_pin_new += k1 * o2_dot_elem(Ve_arr[k], o2_proj(M_new));
                }
            }
            double lin_new = o2_dot_field(Up, Ht);
            double dE = (S_vil_new + S_pin_new - lin_new) - (S_vil_old + S_pin_old - lin_old);
            (*tot_u) += 1.0;
            if (dE >= 0.0 || rng_u01(rng) < exp(dE)) {
                U[u] = Up;
                S_vil_old = S_vil_new;
                S_pin_old = S_pin_new;
                lin_old = lin_new;
                (*acc_u) += 1.0;
            }
        }
    }
}

static void sweep_o2_inter(
    const lat4_t *lat, const ape2_t *m_dn, const ape2_t *m_up,
    const o2_t *V_dn, o2_t *V, const o2_t *V_up, const double *V_up_sgn,
    double k_dn, double k_up, int n_hit, rng_t *rng, double *acc, double *tot
) {
    for (int p = 0; p < 2; p++)
    for (int mu = 0; mu < 4; mu++)
    for (int x = 0; x < lat->V; x++) {
        if (lat->par[x] != p) continue;
        int u = 4 * x + mu;

        double Hb[4] = {0.0, 0.0, 0.0, 0.0};
        if (k_dn > 0.0) {
            o2_t B_dn = o2_proj(eval_M_o2(m_dn, V_dn, u));
            o2_add_field(Hb, o2_inv(B_dn), k_dn);
        }

        int i0 = m_up->inc_off[u], i1 = m_up->inc_off[u + 1];
        int n_inc = i1 - i0;
        if (n_inc == 0 || k_up <= 0.0) {
            V[u] = o2_sample_from_vec(rng, Hb);
            (*acc) += 1.0; (*tot) += 1.0;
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
            o2mat_t M_full = eval_M_o2(m_up, V, inc.e);
            o2_t L, R;
            eval_LR_o2(pt, inc.pos, V, &L, &R);
            int isd = pt->dag[inc.pos];
            o2_t Ug = isd ? o2_inv(V[u]) : V[u];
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
        double lin_old = o2_dot_field(V[u], Hp);
        int hits = (m_up->w_st == 0.0) ? 1 : n_hit;
        for (int h = 0; h < hits; h++) {
            o2_t Up = o2_sample_from_vec(rng, Ht);
            if (m_up->w_st == 0.0) {
                V[u] = Up;
                (*acc) += 1.0; (*tot) += 1.0;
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
            (*tot) += 1.0;
            if (dE >= 0.0 || rng_u01(rng) < exp(dE)) {
                V[u] = Up;
                S_old = S_new;
                lin_old = lin_new;
                (*acc) += 1.0;
            }
        }
    }
}

static void avg_plaq_alice_o2(const lat4_t *lat, const o2_t *U, double *out_p, double *out_a) {
    double sp = 0.0, sa = 0.0;
    for (int x = 0; x < lat->V; x++)
    for (int mu = 0; mu < 4; mu++)
    for (int nu = mu + 1; nu < 4; nu++) {
        int xpm = lat->up[4*x + mu], xpn = lat->up[4*x + nu];
        o2_t P = o2_mul(o2_mul(o2_mul(U[4*x+mu], U[4*xpm+nu]), o2_inv(U[4*xpn+mu])), o2_inv(U[4*x+nu]));
        if (P.s == 0) sp += cos(P.th);
        else          sa += 1.0;
    }
    double norm = 6.0 * (double)lat->V;
    *out_p = sp / norm;
    *out_a = sa / norm;
}

static double avg_align_o2(const ape2_t *m, const o2_t *V_dn, const o2_t *V_up) {
    double s = 0.0;
    for (int e = 0; e < m->Nc; e++) s += o2_dot_elem(V_up[e], o2_proj(eval_M_o2(m, V_dn, e)));
    return s / (double)m->Nc;
}

static void measure_o2_det_lines(const lat4_t *lat, const o2_t *U, double det_avg[4]) {
    for (int mu = 0; mu < 4; mu++) {
        double sum = 0.0;
        int cnt = 0;
        int Lmu = lat->L[mu];
        for (int x = 0; x < lat->V; x++) {
            if (lat->coords[4*x + mu] != 0) continue;
            int s = 0, cur = x;
            for (int k = 0; k < Lmu; k++) {
                s ^= U[4*cur + mu].s;
                cur = lat->up[4*cur + mu];
            }
            sum += (s == 0) ? 1.0 : -1.0;
            cnt++;
        }
        det_avg[mu] = sum / (double)cnt;
    }
}

/* Self-test: b_hk = 0, w_st = 0.25, joint Gibbs on 16^4 -> 2^4 (or 8^4 -> 1^4 for speed) */
void run_o2_villain_b0_joint_test(
    int L3, double w_st, double kappa, int n_therm, int n_meas, uint64_t seed, double *out_res
) {
    int L2 = 2 * L3, L1 = 4 * L3, L0 = 8 * L3;
    lat4_t lat0, lat1, lat2, lat3;
    lat4_init(&lat0, L0, L0, L0, L0);
    lat4_init(&lat1, L1, L1, L1, L1);
    lat4_init(&lat2, L2, L2, L2, L2);
    lat4_init(&lat3, L3, L3, L3, L3);
    ape2_t m1, m2, m3;
    build_ape2_4(&lat0, &lat1, w_st, &m1);
    build_ape2_4(&lat1, &lat2, w_st, &m2);
    build_ape2_4(&lat2, &lat3, w_st, &m3);
    rng_t rng; rng_init(&rng, seed);

    o2_t *U  = (o2_t *)calloc((size_t)4 * lat0.V, sizeof(o2_t));
    o2_t *V1 = (o2_t *)calloc((size_t)4 * lat1.V, sizeof(o2_t));
    o2_t *V2 = (o2_t *)calloc((size_t)4 * lat2.V, sizeof(o2_t));
    o2_t *V3 = (o2_t *)calloc((size_t)4 * lat3.V, sizeof(o2_t));
    double acc_u = 0.0, tot_u = 0.0, acc_v = 0.0, tot_v = 0.0;
    double sp = 0.0, sa = 0.0, a1 = 0.0, a2 = 0.0, a3 = 0.0;
    for (int sw = 0; sw < n_therm + n_meas; sw++) {
        sweep_o2_vil_U(&lat0, &m1, 0.0, U, V1, kappa, 2, &rng, &acc_u, &tot_u);
        sweep_o2_inter(&lat1, &m1, &m2, U,  V1, V2, NULL, kappa, kappa, 2, &rng, &acc_v, &tot_v);
        sweep_o2_inter(&lat2, &m2, &m3, V1, V2, V3, NULL, kappa, kappa, 2, &rng, &acc_v, &tot_v);
        for (int e = 0; e < m3.Nc; e++) {
            o2_t B3 = o2_proj(eval_M_o2(&m3, V2, e));
            V3[e] = o2_sample_vmf_around(&rng, B3, kappa);
        }
        if (sw >= n_therm) {
            double p, al;
            avg_plaq_alice_o2(&lat0, U, &p, &al);
            sp += p; sa += al;
            a1 += avg_align_o2(&m1, U,  V1);
            a2 += avg_align_o2(&m2, V1, V2);
            a3 += avg_align_o2(&m3, V2, V3);
        }
    }
    double inv = 1.0 / (double)n_meas;
    out_res[0] = sp * inv;
    out_res[1] = sa * inv;
    out_res[2] = a1 * inv;
    out_res[3] = a2 * inv;
    out_res[4] = a3 * inv;
    out_res[5] = acc_u / fmax(1.0, tot_u);
    free(U); free(V1); free(V2); free(V3);
    free_ape2(&m1); free_ape2(&m2); free_ape2(&m3);
    lat4_free(&lat0); lat4_free(&lat1); lat4_free(&lat2); lat4_free(&lat3);
}

/* Main TRUE O(2) Villain `ape2^3` Ward chain on 16^4 -> 8^4 -> 4^4 -> 2^4 (L3 = 2, Nc = 64) */
void run_o2_villain_ape2_3step_ward_chain(
    int L3, double b_hk, double w_st, double k1, double k2, double k3,
    const double *V3_sgn, int init_mode,
    int n_therm, int n_meas, int n_skip, uint64_t seed,
    double *out_B3_dot, double *out_G_e, double *out_GG_ef, double *out_diag
) {
    int L2 = 2 * L3, L1 = 4 * L3, L0 = 8 * L3;
    lat4_t lat0, lat1, lat2, lat3;
    lat4_init(&lat0, L0, L0, L0, L0);
    lat4_init(&lat1, L1, L1, L1, L1);
    lat4_init(&lat2, L2, L2, L2, L2);
    lat4_init(&lat3, L3, L3, L3, L3);
    ape2_t m1, m2, m3;
    build_ape2_4(&lat0, &lat1, w_st, &m1);
    build_ape2_4(&lat1, &lat2, w_st, &m2);
    build_ape2_4(&lat2, &lat3, w_st, &m3);
    rng_t rng; rng_init(&rng, seed);

    int Nc = m3.Nc;
    o2_t *U  = (o2_t *)calloc((size_t)4 * lat0.V, sizeof(o2_t));
    o2_t *V1 = (o2_t *)calloc((size_t)4 * lat1.V, sizeof(o2_t));
    o2_t *V2 = (o2_t *)calloc((size_t)4 * lat2.V, sizeof(o2_t));
    if (init_mode != 0) {
        for (int u = 0; u < 4 * lat0.V; u++) U[u] = (o2_t){ (rng_u01(&rng) < 0.5) ? 0 : 1, (2.0*rng_u01(&rng) - 1.0)*M_PI };
        for (int u = 0; u < 4 * lat1.V; u++) V1[u] = (o2_t){ (rng_u01(&rng) < 0.5) ? 0 : 1, (2.0*rng_u01(&rng) - 1.0)*M_PI };
        for (int u = 0; u < 4 * lat2.V; u++) V2[u] = (o2_t){ (rng_u01(&rng) < 0.5) ? 0 : 1, (2.0*rng_u01(&rng) - 1.0)*M_PI };
    }

    double *dot_sum = (double *)calloc((size_t)Nc, sizeof(double));
    double *G_sum   = (double *)calloc((size_t)Nc, sizeof(double));
    double *GG_sum  = (double *)calloc((size_t)Nc * Nc, sizeof(double));
    double *G_cur   = (double *)malloc((size_t)Nc * sizeof(double));

    double acc_u = 0.0, tot_u = 0.0, acc_v1 = 0.0, tot_v1 = 0.0, acc_v2 = 0.0, tot_v2 = 0.0;
    double sp0 = 0.0, sa0 = 0.0, sp1 = 0.0, sp2 = 0.0, al1 = 0.0, al2 = 0.0;
    double det_acc[4] = {0.0, 0.0, 0.0, 0.0};
    double triv_cnt = 0.0;

    int total = n_therm + n_meas * n_skip;
    for (int sw = 0; sw < total; sw++) {
        sweep_o2_vil_U(&lat0, &m1, b_hk, U, V1, k1, 2, &rng, &acc_u, &tot_u);
        sweep_o2_inter(&lat1, &m1, &m2, U,  V1, V2,   NULL,   k1, k2, 2, &rng, &acc_v1, &tot_v1);
        sweep_o2_inter(&lat2, &m2, &m3, V1, V2, NULL, V3_sgn, k2, k3, 2, &rng, &acc_v2, &tot_v2);
        if (sw >= n_therm && ((sw - n_therm) % n_skip == 0)) {
            for (int e = 0; e < Nc; e++) {
                o2_t B3 = o2_proj(eval_M_o2(&m3, V2, e));
                double sgn = V3_sgn[e];
                double d_val = (B3.s == 0) ? (sgn * cos(B3.th)) : 0.0;
                double g_val = (B3.s == 0) ? (k3 * sgn * sin(B3.th)) : 0.0;
                dot_sum[e] += d_val;
                G_cur[e] = g_val;
                G_sum[e] += g_val;
            }
            for (int e = 0; e < Nc; e++) {
                double ge = G_cur[e];
                double *row = GG_sum + (size_t)e * Nc;
                for (int f = 0; f < Nc; f++) row[f] += ge * G_cur[f];
            }
            double p0, a0, p1, a1_tmp, p2, a2_tmp;
            avg_plaq_alice_o2(&lat0, U,  &p0, &a0);
            avg_plaq_alice_o2(&lat1, V1, &p1, &a1_tmp);
            avg_plaq_alice_o2(&lat2, V2, &p2, &a2_tmp);
            sp0 += p0; sa0 += a0; sp1 += p1; sp2 += p2;
            al1 += avg_align_o2(&m1, U,  V1);
            al2 += avg_align_o2(&m2, V1, V2);
            double dl[4];
            measure_o2_det_lines(&lat0, U, dl);
            int is_triv = 1;
            for (int mu = 0; mu < 4; mu++) {
                det_acc[mu] += dl[mu];
                if (dl[mu] <= 0.5) is_triv = 0;
            }
            if (is_triv) triv_cnt += 1.0;
        }
    }

    double inv = 1.0 / (double)n_meas;
    for (int e = 0; e < Nc; e++) {
        out_B3_dot[e] = dot_sum[e] * inv;
        out_G_e[e]    = G_sum[e] * inv;
        for (int f = 0; f < Nc; f++) out_GG_ef[(size_t)e * Nc + f] = GG_sum[(size_t)e * Nc + f] * inv;
    }
    /* out_diag[14]: P_U, alice_U, P_V1, P_V2, al1, al2, acc_U, acc_V1, acc_V2, det0..3, triv_frac */
    out_diag[0] = sp0 * inv;
    out_diag[1] = sa0 * inv;
    out_diag[2] = sp1 * inv;
    out_diag[3] = sp2 * inv;
    out_diag[4] = al1 * inv;
    out_diag[5] = al2 * inv;
    out_diag[6] = acc_u  / fmax(1.0, tot_u);
    out_diag[7] = acc_v1 / fmax(1.0, tot_v1);
    out_diag[8] = acc_v2 / fmax(1.0, tot_v2);
    for (int mu = 0; mu < 4; mu++) out_diag[9 + mu] = det_acc[mu] * inv;
    out_diag[13] = triv_cnt * inv;

    free(U); free(V1); free(V2);
    free(dot_sum); free(G_sum); free(GG_sum); free(G_cur);
    free_ape2(&m1); free_ape2(&m2); free_ape2(&m3);
    lat4_free(&lat0); lat4_free(&lat1); lat4_free(&lat2); lat4_free(&lat3);
}

/* =========================================================================
 * PART B: FORWARD `ape2(1/4, alpha=2.5)` BLOCKED `WILSON_SIGNED_CLOCKS`
 *         8^3 x 32 -> 4^3 x 16 -> 2^3 x 8 (SU(2) & Ordered TRUE O(2))
 * ========================================================================= */
static void sweep_wilson_su2(const lat4_t *lat, su2_t *U, double b, rng_t *rng) {
    for (int p = 0; p < 2; p++)
    for (int mu = 0; mu < 4; mu++)
    for (int x = 0; x < lat->V; x++) {
        if (lat->par[x] != p) continue;
        int u = 4 * x + mu;
        int xpm = lat->up[4*x + mu];
        su2_t H = {0.0, 0.0, 0.0, 0.0};
        for (int nu = 0; nu < 4; nu++) {
            if (nu == mu) continue;
            int xpn = lat->up[4*x + nu];
            su2_t Wf = su2_dag(su2_mul_dag(su2_mul_dag(U[4*xpm + nu], U[4*xpn + mu]), U[4*x + nu]));
            int xmn = lat->dn[4*x + nu], xpmmn = lat->dn[4*xpm + nu];
            su2_t Wb = su2_dag(su2_mul(su2_mul_dag(su2_dag(U[4*xpmmn + nu]), U[4*xmn + mu]), U[4*xmn + nu]));
            H = su2_add(H, su2_add(Wf, Wb));
        }
        double n = su2_norm(H);
        if (n < 1e-14 || b < 1e-12) {
            U[u] = su2_sample_hb(rng, 0.0);
        } else {
            su2_t Hhat = su2_scale(H, 1.0 / n);
            U[u] = su2_mul(su2_sample_hb(rng, b * n), Hhat);
        }
    }
}

static void sweep_wilson_o2(const lat4_t *lat, o2_t *U, double b, rng_t *rng) {
    for (int p = 0; p < 2; p++)
    for (int mu = 0; mu < 4; mu++)
    for (int x = 0; x < lat->V; x++) {
        if (lat->par[x] != p) continue;
        int u = 4 * x + mu;
        int xpm = lat->up[4*x + mu];
        double H[4] = {0.0, 0.0, 0.0, 0.0};
        for (int nu = 0; nu < 4; nu++) {
            if (nu == mu) continue;
            int xpn = lat->up[4*x + nu];
            o2_t Wf = o2_mul(o2_mul(U[4*xpm + nu], o2_inv(U[4*xpn + mu])), o2_inv(U[4*x + nu]));
            int xmn = lat->dn[4*x + nu], xpmmn = lat->dn[4*xpm + nu];
            o2_t Wb = o2_mul(o2_mul(o2_inv(U[4*xpmmn + nu]), o2_inv(U[4*xmn + mu])), U[4*xmn + nu]);
            o2_add_field(H, Wf, b);
            o2_add_field(H, Wb, b);
        }
        U[u] = o2_sample_from_vec(rng, H);
    }
}

static double avg_plaq_su2(const lat4_t *lat, const su2_t *U) {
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

/* 3D spatial APE smearing within each time slice t (dirs 0, 1, 2 only!) */
static void ape_smear_3d_su2(const lat4_t *lat, const su2_t *U_in, su2_t *U_out, int n_sm, double eps) {
    int Nf = 4 * lat->V;
    su2_t *cur = (su2_t *)malloc((size_t)Nf * sizeof(su2_t));
    su2_t *nxt = (su2_t *)malloc((size_t)Nf * sizeof(su2_t));
    memcpy(cur, U_in, (size_t)Nf * sizeof(su2_t));
    for (int step = 0; step < n_sm; step++) {
        memcpy(nxt, cur, (size_t)Nf * sizeof(su2_t));
        for (int x = 0; x < lat->V; x++)
        for (int mu = 0; mu < 3; mu++) {
            int xpm = lat->up[4*x + mu];
            su2_t M = cur[4*x + mu];
            for (int nu = 0; nu < 3; nu++) {
                if (nu == mu) continue;
                int xpn = lat->up[4*x + nu];
                su2_t Sf = su2_mul_dag(su2_mul(cur[4*x + nu], cur[4*xpn + mu]), cur[4*xpm + nu]);
                int xmn = lat->dn[4*x + nu], xpmmn = lat->dn[4*xpm + nu];
                su2_t Sb = su2_mul(su2_mul(su2_dag(cur[4*xmn + nu]), cur[4*xmn + mu]), cur[4*xpmmn + nu]);
                M = su2_add(M, su2_scale(su2_add(Sf, Sb), eps));
            }
            nxt[4*x + mu] = su2_proj(M);
        }
        su2_t *tmp = cur; cur = nxt; nxt = tmp;
    }
    memcpy(U_out, cur, (size_t)Nf * sizeof(su2_t));
    free(cur); free(nxt);
}

static void ape_smear_3d_o2(const lat4_t *lat, const o2_t *U_in, o2_t *U_out, int n_sm, double eps) {
    int Nf = 4 * lat->V;
    o2_t *cur = (o2_t *)malloc((size_t)Nf * sizeof(o2_t));
    o2_t *nxt = (o2_t *)malloc((size_t)Nf * sizeof(o2_t));
    memcpy(cur, U_in, (size_t)Nf * sizeof(o2_t));
    for (int step = 0; step < n_sm; step++) {
        memcpy(nxt, cur, (size_t)Nf * sizeof(o2_t));
        for (int x = 0; x < lat->V; x++)
        for (int mu = 0; mu < 3; mu++) {
            int xpm = lat->up[4*x + mu];
            o2mat_t M = {0.0, 0.0, 0.0, 0.0};
            o2mat_add(&M, cur[4*x + mu], 1.0);
            for (int nu = 0; nu < 3; nu++) {
                if (nu == mu) continue;
                int xpn = lat->up[4*x + nu];
                o2_t Sf = o2_mul(o2_mul(cur[4*x + nu], cur[4*xpn + mu]), o2_inv(cur[4*xpm + nu]));
                int xmn = lat->dn[4*x + nu], xpmmn = lat->dn[4*xpm + nu];
                o2_t Sb = o2_mul(o2_mul(o2_inv(cur[4*xmn + nu]), cur[4*xmn + mu]), cur[4*xpmmn + nu]);
                o2mat_add(&M, Sf, eps);
                o2mat_add(&M, Sb, eps);
            }
            nxt[4*x + mu] = o2_proj(M);
        }
        o2_t *tmp = cur; cur = nxt; nxt = tmp;
    }
    memcpy(U_out, cur, (size_t)Nf * sizeof(o2_t));
    free(cur); free(nxt);
}

/* Measure 4 single-slice `WILSON_SIGNED_CLOCKS` operators on each time slice t = 0..Lt-1:
 *   ch 0: inv_0pp  (0++ spatial plaquette sum, +++/+)
 *   ch 1: inv_adj  (adjoint Polyakov line in u,v, zero-momentum, +++/+)
 *   ch 2: Lp_adj   (+++ adjoint Polyakov line with transverse momentum p=2*pi/Ls, u<->v symm)
 *   ch 3: Z_mmp    (--+/+ single-slice clover bilinear B_u . B_v)
 */
static void clover_B_su2(const lat4_t *lat, const su2_t *U, int x, int mu, int nu, double B[3]) {
    int xpm = lat->up[4*x + mu], xpn = lat->up[4*x + nu];
    int xmm = lat->dn[4*x + mu], xmn = lat->dn[4*x + nu];
    int xmm_pn = lat->up[4*xmm + nu], xmm_mn = lat->dn[4*xmm + nu], xpm_mn = lat->dn[4*xpm + nu];
    su2_t Q1 = su2_mul_dag(su2_mul_dag(su2_mul(U[4*x+mu], U[4*xpm+nu]), U[4*xpn+mu]), U[4*x+nu]);
    su2_t Q2 = su2_mul(su2_mul_dag(su2_mul_dag(U[4*x+nu], U[4*xmm_pn+mu]), U[4*xmm+nu]), U[4*xmm+mu]);
    su2_t Q3 = su2_mul(su2_mul(su2_mul_dag(su2_dag(U[4*xmm+mu]), U[4*xmm_mn+nu]), U[4*xmm_mn+mu]), U[4*xmn+nu]);
    su2_t Q4 = su2_mul_dag(su2_mul(su2_mul(su2_dag(U[4*xmn+nu]), U[4*xmn+mu]), U[4*xpm_mn+nu]), U[4*x+mu]);
    B[0] = 0.25 * (Q1.a1 + Q2.a1 + Q3.a1 + Q4.a1);
    B[1] = 0.25 * (Q1.a2 + Q2.a2 + Q3.a2 + Q4.a2);
    B[2] = 0.25 * (Q1.a3 + Q2.a3 + Q3.a3 + Q4.a3);
}

static double clover_B_o2(const lat4_t *lat, const o2_t *U, int x, int mu, int nu) {
    int xpm = lat->up[4*x + mu], xpn = lat->up[4*x + nu];
    int xmm = lat->dn[4*x + mu], xmn = lat->dn[4*x + nu];
    int xmm_pn = lat->up[4*xmm + nu], xmm_mn = lat->dn[4*xmm + nu], xpm_mn = lat->dn[4*xpm + nu];
    o2_t Q1 = o2_mul(o2_mul(o2_mul(U[4*x+mu], U[4*xpm+nu]), o2_inv(U[4*xpn+mu])), o2_inv(U[4*x+nu]));
    o2_t Q2 = o2_mul(o2_mul(o2_mul(U[4*x+nu], o2_inv(U[4*xmm_pn+mu])), o2_inv(U[4*xmm+nu])), U[4*xmm+mu]);
    o2_t Q3 = o2_mul(o2_mul(o2_mul(o2_inv(U[4*xmm+mu]), o2_inv(U[4*xmm_mn+nu])), U[4*xmm_mn+mu]), U[4*xmn+nu]);
    o2_t Q4 = o2_mul(o2_mul(o2_mul(o2_inv(U[4*xmn+nu]), U[4*xmn+mu]), U[4*xpm_mn+nu]), o2_inv(U[4*x+mu]));
    double s = 0.0;
    if (Q1.s == 0) s += sin(Q1.th);
    if (Q2.s == 0) s += sin(Q2.th);
    if (Q3.s == 0) s += sin(Q3.th);
    if (Q4.s == 0) s += sin(Q4.th);
    return 0.25 * s;
}

static void measure_tube_ops_su2(const lat4_t *lat, const su2_t *Us, double *ops /* [4 * Lt] */) {
    int Lu = lat->L[0], Lv = lat->L[1], Ly = lat->L[2], Lt = lat->L[3];
    double inv_V3 = 1.0 / (double)(Lu * Lv * Ly);
    double inv_uv = 1.0 / (double)(Lv * Ly);
    for (int t = 0; t < Lt; t++) {
        double o_0pp = 0.0, o_iadj = 0.0, o_Lpadj = 0.0, o_mmp = 0.0;
        /* Spatial plaquettes & Z_mmp = B_u . B_v */
        for (int u = 0; u < Lu; u++)
        for (int v = 0; v < Lv; v++)
        for (int y = 0; y < Ly; y++) {
            int x = l4_idx(lat->L, u, v, y, t);
            for (int mu = 0; mu < 3; mu++)
            for (int nu = mu + 1; nu < 3; nu++) {
                int xpm = lat->up[4*x + mu], xpn = lat->up[4*x + nu];
                su2_t P = su2_mul_dag(su2_mul_dag(su2_mul(Us[4*x+mu], Us[4*xpm+nu]), Us[4*xpn+mu]), Us[4*x+nu]);
                o_0pp += P.a0;
            }
            double Bu[3], Bv[3];
            clover_B_su2(lat, Us, x, 1, 2, Bu);
            clover_B_su2(lat, Us, x, 2, 0, Bv);
            o_mmp += Bu[0]*Bv[0] + Bu[1]*Bv[1] + Bu[2]*Bv[2];
        }
        /* Polyakov loops along u (dir 0) with cos(2*pi*v/Lv) for Lp, and along v (dir 1) with cos(2*pi*u/Lu) */
        for (int v = 0; v < Lv; v++)
        for (int y = 0; y < Ly; y++) {
            su2_t Pu = {1.0, 0.0, 0.0, 0.0};
            for (int u = 0; u < Lu; u++) Pu = su2_mul(Pu, Us[4*l4_idx(lat->L, u, v, y, t) + 0]);
            double adj = 4.0 * Pu.a0 * Pu.a0 - 1.0;
            o_iadj  += adj;
            o_Lpadj += cos(2.0 * M_PI * (double)v / (double)Lv) * adj;
        }
        for (int u = 0; u < Lu; u++)
        for (int y = 0; y < Ly; y++) {
            su2_t Pv = {1.0, 0.0, 0.0, 0.0};
            for (int v = 0; v < Lv; v++) Pv = su2_mul(Pv, Us[4*l4_idx(lat->L, u, v, y, t) + 1]);
            double adj = 4.0 * Pv.a0 * Pv.a0 - 1.0;
            o_iadj  += adj;
            o_Lpadj += cos(2.0 * M_PI * (double)u / (double)Lu) * adj;
        }
        ops[0 * Lt + t] = o_0pp * (inv_V3 / 3.0);
        ops[1 * Lt + t] = 0.5 * o_iadj * inv_uv;
        ops[2 * Lt + t] = 0.5 * o_Lpadj * inv_uv;
        ops[3 * Lt + t] = o_mmp * inv_V3;
    }
}

static void measure_tube_ops_o2(const lat4_t *lat, const o2_t *Us, double *ops /* [4 * Lt] */) {
    int Lu = lat->L[0], Lv = lat->L[1], Ly = lat->L[2], Lt = lat->L[3];
    double inv_V3 = 1.0 / (double)(Lu * Lv * Ly);
    double inv_uv = 1.0 / (double)(Lv * Ly);
    for (int t = 0; t < Lt; t++) {
        double o_0pp = 0.0, o_iadj = 0.0, o_Lpadj = 0.0, o_mmp = 0.0;
        for (int u = 0; u < Lu; u++)
        for (int v = 0; v < Lv; v++)
        for (int y = 0; y < Ly; y++) {
            int x = l4_idx(lat->L, u, v, y, t);
            for (int mu = 0; mu < 3; mu++)
            for (int nu = mu + 1; nu < 3; nu++) {
                int xpm = lat->up[4*x + mu], xpn = lat->up[4*x + nu];
                o2_t P = o2_mul(o2_mul(o2_mul(Us[4*x+mu], Us[4*xpm+nu]), o2_inv(Us[4*xpn+mu])), o2_inv(Us[4*x+nu]));
                o_0pp += (P.s == 0) ? cos(P.th) : 0.0;
            }
            double Bu = clover_B_o2(lat, Us, x, 1, 2);
            double Bv = clover_B_o2(lat, Us, x, 2, 0);
            o_mmp += Bu * Bv;
        }
        for (int v = 0; v < Lv; v++)
        for (int y = 0; y < Ly; y++) {
            o2_t Pu = {0, 0.0};
            for (int u = 0; u < Lu; u++) Pu = o2_mul(Pu, Us[4*l4_idx(lat->L, u, v, y, t) + 0]);
            double adj = (Pu.s == 0) ? (2.0 * cos(Pu.th) * cos(Pu.th) - 1.0) : -1.0;
            o_iadj  += adj;
            o_Lpadj += cos(2.0 * M_PI * (double)v / (double)Lv) * adj;
        }
        for (int u = 0; u < Lu; u++)
        for (int y = 0; y < Ly; y++) {
            o2_t Pv = {0, 0.0};
            for (int v = 0; v < Lv; v++) Pv = o2_mul(Pv, Us[4*l4_idx(lat->L, u, v, y, t) + 1]);
            double adj = (Pv.s == 0) ? (2.0 * cos(Pv.th) * cos(Pv.th) - 1.0) : -1.0;
            o_iadj  += adj;
            o_Lpadj += cos(2.0 * M_PI * (double)u / (double)Lu) * adj;
        }
        ops[0 * Lt + t] = o_0pp * (inv_V3 / 3.0);
        ops[1 * Lt + t] = 0.5 * o_iadj * inv_uv;
        ops[2 * Lt + t] = 0.5 * o_Lpadj * inv_uv;
        ops[3 * Lt + t] = o_mmp * inv_V3;
    }
}

static void accum_corrs(const double *ops, int Lt, double *mean_acc, double *corr_acc) {
    int half = Lt / 2 + 1;
    for (int ch = 0; ch < 4; ch++) {
        const double *x = ops + ch * Lt;
        double m = 0.0;
        for (int t = 0; t < Lt; t++) m += x[t];
        mean_acc[ch] += m / (double)Lt;
        for (int dt = 0; dt < half; dt++) {
            double c = 0.0;
            for (int t = 0; t < Lt; t++) c += x[t] * x[(t + dt) % Lt];
            corr_acc[ch * half + dt] += c / (double)Lt;
        }
    }
}

/* Self-test: Exact gauge covariance of forward `ape2` blocking + gauge invariance of 4 ops */
void test_wave31_blocked_gauge_cov(int group_id, uint64_t seed, double *out_errs /* [3] */) {
    lat4_t lf, lc;
    lat4_init(&lf, 4, 4, 4, 8);
    lat4_init(&lc, 2, 2, 2, 4);
    ape2_t m1;
    build_ape2_4(&lf, &lc, 0.25, &m1);
    rng_t rng; rng_init(&rng, seed);

    double err_cov = 0.0, err_ops = 0.0, err_par = 0.0;
    if (group_id == 0) {
        su2_t *U  = (su2_t *)malloc((size_t)4 * lf.V * sizeof(su2_t));
        su2_t *Ug = (su2_t *)malloc((size_t)4 * lf.V * sizeof(su2_t));
        su2_t *G  = (su2_t *)malloc((size_t)lf.V * sizeof(su2_t));
        su2_t *B  = (su2_t *)malloc((size_t)4 * lc.V * sizeof(su2_t));
        su2_t *Bg = (su2_t *)malloc((size_t)4 * lc.V * sizeof(su2_t));
        for (int u = 0; u < 4 * lf.V; u++) U[u] = su2_sample_hb(&rng, 0.0);
        for (int x = 0; x < lf.V; x++) G[x] = su2_sample_hb(&rng, 0.0);
        for (int x = 0; x < lf.V; x++)
        for (int mu = 0; mu < 4; mu++)
            Ug[4*x + mu] = su2_mul_dag(su2_mul(G[x], U[4*x + mu]), G[lf.up[4*x + mu]]);
        for (int e = 0; e < m1.Nc; e++) {
            B[e]  = su2_proj(eval_M_su2(&m1, U,  e));
            Bg[e] = su2_proj(eval_M_su2(&m1, Ug, e));
            int X = e / 4, mu = e % 4;
            int x0 = l4_idx(lf.L, 2*lc.coords[4*X+0], 2*lc.coords[4*X+1], 2*lc.coords[4*X+2], 2*lc.coords[4*X+3]);
            int X2 = lc.up[4*X + mu];
            int x2 = l4_idx(lf.L, 2*lc.coords[4*X2+0], 2*lc.coords[4*X2+1], 2*lc.coords[4*X2+2], 2*lc.coords[4*X2+3]);
            su2_t expBg = su2_mul_dag(su2_mul(G[x0], B[e]), G[x2]);
            double d = fabs(Bg[e].a0 - expBg.a0) + fabs(Bg[e].a1 - expBg.a1) + fabs(Bg[e].a2 - expBg.a2) + fabs(Bg[e].a3 - expBg.a3);
            if (d > err_cov) err_cov = d;
        }
        double op1[16], op2[16];
        measure_tube_ops_su2(&lc, B,  op1);
        measure_tube_ops_su2(&lc, Bg, op2);
        for (int i = 0; i < 16; i++) {
            double d = fabs(op1[i] - op2[i]);
            if (d > err_ops) err_ops = d;
        }
        /* Check R_u parity on B: ch 0,1,2 even (+1), ch 3 (Z_mmp) odd (-1) */
        su2_t *Br = (su2_t *)malloc((size_t)4 * lc.V * sizeof(su2_t));
        for (int x = 0; x < lc.V; x++) {
            int u = lc.coords[4*x+0], v = lc.coords[4*x+1], y = lc.coords[4*x+2], t = lc.coords[4*x+3];
            int ur = (lc.L[0] - u) % lc.L[0];
            int xr = l4_idx(lc.L, ur, v, y, t);
            int ur_m = (lc.L[0] - u - 1 + lc.L[0]) % lc.L[0];
            Br[4*x + 0] = su2_dag(B[4*l4_idx(lc.L, ur_m, v, y, t) + 0]);
            for (int mu = 1; mu < 4; mu++) Br[4*x + mu] = B[4*xr + mu];
        }
        double opr[16];
        measure_tube_ops_su2(&lc, Br, opr);
        int sgn[4] = {+1, +1, +1, -1};
        for (int ch = 0; ch < 4; ch++)
            for (int t = 0; t < 4; t++) {
                double d = fabs(opr[ch*4 + t] - sgn[ch] * op1[ch*4 + t]);
                if (d > err_par) err_par = d;
            }
        free(U); free(Ug); free(G); free(B); free(Bg); free(Br);
    } else {
        o2_t *U  = (o2_t *)malloc((size_t)4 * lf.V * sizeof(o2_t));
        o2_t *Ug = (o2_t *)malloc((size_t)4 * lf.V * sizeof(o2_t));
        o2_t *G  = (o2_t *)malloc((size_t)lf.V * sizeof(o2_t));
        o2_t *B  = (o2_t *)malloc((size_t)4 * lc.V * sizeof(o2_t));
        o2_t *Bg = (o2_t *)malloc((size_t)4 * lc.V * sizeof(o2_t));
        for (int u = 0; u < 4 * lf.V; u++) U[u] = (o2_t){ (rng_u01(&rng) < 0.5) ? 0 : 1, (2.0*rng_u01(&rng)-1.0)*M_PI };
        for (int x = 0; x < lf.V; x++) G[x] = (o2_t){ (rng_u01(&rng) < 0.5) ? 0 : 1, (2.0*rng_u01(&rng)-1.0)*M_PI };
        for (int x = 0; x < lf.V; x++)
        for (int mu = 0; mu < 4; mu++)
            Ug[4*x + mu] = o2_mul(o2_mul(G[x], U[4*x + mu]), o2_inv(G[lf.up[4*x + mu]]));
        for (int e = 0; e < m1.Nc; e++) {
            B[e]  = o2_proj(eval_M_o2(&m1, U,  e));
            Bg[e] = o2_proj(eval_M_o2(&m1, Ug, e));
            int X = e / 4, mu = e % 4;
            int x0 = l4_idx(lf.L, 2*lc.coords[4*X+0], 2*lc.coords[4*X+1], 2*lc.coords[4*X+2], 2*lc.coords[4*X+3]);
            int X2 = lc.up[4*X + mu];
            int x2 = l4_idx(lf.L, 2*lc.coords[4*X2+0], 2*lc.coords[4*X2+1], 2*lc.coords[4*X2+2], 2*lc.coords[4*X2+3]);
            o2_t expBg = o2_mul(o2_mul(G[x0], B[e]), o2_inv(G[x2]));
            double d = (Bg[e].s != expBg.s) ? 1.0 : fabs(wrap_pi(Bg[e].th - expBg.th));
            if (d > err_cov) err_cov = d;
        }
        double op1[16], op2[16];
        measure_tube_ops_o2(&lc, B,  op1);
        measure_tube_ops_o2(&lc, Bg, op2);
        for (int i = 0; i < 16; i++) {
            double d = fabs(op1[i] - op2[i]);
            if (d > err_ops) err_ops = d;
        }
        o2_t *Br = (o2_t *)malloc((size_t)4 * lc.V * sizeof(o2_t));
        for (int x = 0; x < lc.V; x++) {
            int u = lc.coords[4*x+0], v = lc.coords[4*x+1], y = lc.coords[4*x+2], t = lc.coords[4*x+3];
            int ur = (lc.L[0] - u) % lc.L[0];
            int xr = l4_idx(lc.L, ur, v, y, t);
            int ur_m = (lc.L[0] - u - 1 + lc.L[0]) % lc.L[0];
            Br[4*x + 0] = o2_inv(B[4*l4_idx(lc.L, ur_m, v, y, t) + 0]);
            for (int mu = 1; mu < 4; mu++) Br[4*x + mu] = B[4*xr + mu];
        }
        double opr[16];
        measure_tube_ops_o2(&lc, Br, opr);
        int sgn[4] = {+1, +1, +1, -1};
        for (int ch = 0; ch < 4; ch++)
            for (int t = 0; t < 4; t++) {
                double d = fabs(opr[ch*4 + t] - sgn[ch] * op1[ch*4 + t]);
                if (d > err_par) err_par = d;
            }
        free(U); free(Ug); free(G); free(B); free(Bg); free(Br);
    }
    out_errs[0] = err_cov; out_errs[1] = err_ops; out_errs[2] = err_par;
    free_ape2(&m1); lat4_free(&lf); lat4_free(&lc);
}

/*
 * Main Forward 2-Step `ape2(w_st=0.25, alpha=2.5)` Blocked Signed-Clocks Chain:
 *   Fine lattice: L0 x L0 x L0 x (4*L0)  (L0 = 8 -> 8^3 x 32)
 *   Step 1:       L1 x L1 x L1 x (4*L1)  (L1 = 4 -> 4^3 x 16) [soft V1 AND hard B1]
 *   Step 2:       L2 x L2 x L2 x (4*L2)  (L2 = 2 -> 2^3 x 8)  [soft V2 AND hard B2]
 *
 * Output arrays (5 variants: 0=Fine U, 1=Step1 Soft V1, 2=Step1 Hard B1, 3=Step2 Soft V2, 4=Step2 Hard B2):
 *   out_plaqs[5] : avg unsmeared plaquette at each of the 5 variants
 *   out_means[5 * 4]
 *   out_c0[4 * (2*L0 + 1)], out_c1s[4 * (2*L1 + 1)], out_c1h[4 * (2*L1 + 1)],
 *   out_c2s[4 * (2*L2 + 1)], out_c2h[4 * (2*L2 + 1)]
 *   out_extra[6] : [al1, al2, det0, det1, det2, triv_frac]
 */
void run_ape2_blocked_signed_clocks_chain(
    int group_id, int L0, double b0, double w_st, double kappa,
    int n_therm, int n_meas, int n_skip, uint64_t seed,
    double *out_plaqs, double *out_means,
    double *out_c0, double *out_c1s, double *out_c1h, double *out_c2s, double *out_c2h,
    double *out_extra
) {
    int L1 = L0 / 2, L2 = L0 / 4;
    int Lt0 = 4 * L0, Lt1 = 4 * L1, Lt2 = 4 * L2;
    lat4_t lat0, lat1, lat2;
    lat4_init(&lat0, L0, L0, L0, Lt0);
    lat4_init(&lat1, L1, L1, L1, Lt1);
    lat4_init(&lat2, L2, L2, L2, Lt2);
    ape2_t m1, m2;
    build_ape2_4(&lat0, &lat1, w_st, &m1);
    build_ape2_4(&lat1, &lat2, w_st, &m2);
    rng_t rng; rng_init(&rng, seed);

    int h0 = Lt0 / 2 + 1, h1 = Lt1 / 2 + 1, h2 = Lt2 / 2 + 1;
    memset(out_plaqs, 0, 5 * sizeof(double));
    memset(out_means, 0, 20 * sizeof(double));
    memset(out_c0,  0, (size_t)4 * h0 * sizeof(double));
    memset(out_c1s, 0, (size_t)4 * h1 * sizeof(double));
    memset(out_c1h, 0, (size_t)4 * h1 * sizeof(double));
    memset(out_c2s, 0, (size_t)4 * h2 * sizeof(double));
    memset(out_c2h, 0, (size_t)4 * h2 * sizeof(double));
    memset(out_extra, 0, 6 * sizeof(double));

    double *ops0 = (double *)malloc((size_t)4 * Lt0 * sizeof(double));
    double *ops1 = (double *)malloc((size_t)4 * Lt1 * sizeof(double));
    double *ops2 = (double *)malloc((size_t)4 * Lt2 * sizeof(double));

    double al1_sum = 0.0, al2_sum = 0.0, det_sum[4] = {0,0,0,0}, triv_sum = 0.0;
    int total = n_therm + n_meas * n_skip;

    if (group_id == 0) {
        su2_t *U   = (su2_t *)malloc((size_t)4 * lat0.V * sizeof(su2_t));
        su2_t *Us  = (su2_t *)malloc((size_t)4 * lat0.V * sizeof(su2_t));
        su2_t *B1  = (su2_t *)malloc((size_t)4 * lat1.V * sizeof(su2_t));
        su2_t *V1  = (su2_t *)malloc((size_t)4 * lat1.V * sizeof(su2_t));
        su2_t *V1s = (su2_t *)malloc((size_t)4 * lat1.V * sizeof(su2_t));
        su2_t *B2  = (su2_t *)malloc((size_t)4 * lat2.V * sizeof(su2_t));
        su2_t *V2  = (su2_t *)malloc((size_t)4 * lat2.V * sizeof(su2_t));
        su2_t *V2s = (su2_t *)malloc((size_t)4 * lat2.V * sizeof(su2_t));
        for (int u = 0; u < 4 * lat0.V; u++) U[u] = (su2_t){1.0, 0.0, 0.0, 0.0};

        for (int sw = 0; sw < total; sw++) {
            sweep_wilson_su2(&lat0, U, b0, &rng);
            if (sw >= n_therm && ((sw - n_therm) % n_skip == 0)) {
                /* Level 0: Fine */
                out_plaqs[0] += avg_plaq_su2(&lat0, U);
                ape_smear_3d_su2(&lat0, U, Us, 3, 0.5);
                measure_tube_ops_su2(&lat0, Us, ops0);
                accum_corrs(ops0, Lt0, out_means + 0, out_c0);

                /* Step 1: ape2(w_st, kappa) */
                double a1 = 0.0;
                for (int e = 0; e < m1.Nc; e++) {
                    B1[e] = su2_proj(eval_M_su2(&m1, U, e));
                    su2_t noise = su2_sample_hb(&rng, kappa);
                    V1[e] = su2_mul(B1[e], noise);
                    a1 += noise.a0;
                }
                al1_sum += a1 / (double)m1.Nc;
                out_plaqs[1] += avg_plaq_su2(&lat1, V1);
                out_plaqs[2] += avg_plaq_su2(&lat1, B1);

                ape_smear_3d_su2(&lat1, V1, V1s, 2, 0.5);
                measure_tube_ops_su2(&lat1, V1s, ops1);
                accum_corrs(ops1, Lt1, out_means + 4, out_c1s);

                ape_smear_3d_su2(&lat1, B1, V1s, 2, 0.5);
                measure_tube_ops_su2(&lat1, V1s, ops1);
                accum_corrs(ops1, Lt1, out_means + 8, out_c1h);

                /* Step 2: ape2^2 from V1 -> V2 (soft) and B1 -> B2 (hard) */
                double a2 = 0.0;
                for (int e = 0; e < m2.Nc; e++) {
                    su2_t B2_from_V1 = su2_proj(eval_M_su2(&m2, V1, e));
                    su2_t noise = su2_sample_hb(&rng, kappa);
                    V2[e] = su2_mul(B2_from_V1, noise);
                    a2 += noise.a0;
                    B2[e] = su2_proj(eval_M_su2(&m2, B1, e));
                }
                al2_sum += a2 / (double)m2.Nc;
                out_plaqs[3] += avg_plaq_su2(&lat2, V2);
                out_plaqs[4] += avg_plaq_su2(&lat2, B2);

                ape_smear_3d_su2(&lat2, V2, V2s, 1, 0.5);
                measure_tube_ops_su2(&lat2, V2s, ops2);
                accum_corrs(ops2, Lt2, out_means + 12, out_c2s);

                ape_smear_3d_su2(&lat2, B2, V2s, 1, 0.5);
                measure_tube_ops_su2(&lat2, V2s, ops2);
                accum_corrs(ops2, Lt2, out_means + 16, out_c2h);
            }
        }
        free(U); free(Us); free(B1); free(V1); free(V1s); free(B2); free(V2); free(V2s);
    } else {
        o2_t *U   = (o2_t *)calloc((size_t)4 * lat0.V, sizeof(o2_t));
        o2_t *Us  = (o2_t *)calloc((size_t)4 * lat0.V, sizeof(o2_t));
        o2_t *B1  = (o2_t *)calloc((size_t)4 * lat1.V, sizeof(o2_t));
        o2_t *V1  = (o2_t *)calloc((size_t)4 * lat1.V, sizeof(o2_t));
        o2_t *V1s = (o2_t *)calloc((size_t)4 * lat1.V, sizeof(o2_t));
        o2_t *B2  = (o2_t *)calloc((size_t)4 * lat2.V, sizeof(o2_t));
        o2_t *V2  = (o2_t *)calloc((size_t)4 * lat2.V, sizeof(o2_t));
        o2_t *V2s = (o2_t *)calloc((size_t)4 * lat2.V, sizeof(o2_t));

        for (int sw = 0; sw < total; sw++) {
            sweep_wilson_o2(&lat0, U, b0, &rng);
            if (sw >= n_therm && ((sw - n_therm) % n_skip == 0)) {
                double p0, a0_tmp, p1s, p1h, p2s, p2h, dummy;
                avg_plaq_alice_o2(&lat0, U, &p0, &a0_tmp);
                out_plaqs[0] += p0;
                double dl[4];
                measure_o2_det_lines(&lat0, U, dl);
                int is_triv = 1;
                for (int mu = 0; mu < 4; mu++) { det_sum[mu] += dl[mu]; if (dl[mu] <= 0.5) is_triv = 0; }
                if (is_triv) triv_sum += 1.0;

                ape_smear_3d_o2(&lat0, U, Us, 3, 0.5);
                measure_tube_ops_o2(&lat0, Us, ops0);
                accum_corrs(ops0, Lt0, out_means + 0, out_c0);

                double a1 = 0.0;
                for (int e = 0; e < m1.Nc; e++) {
                    B1[e] = o2_proj(eval_M_o2(&m1, U, e));
                    V1[e] = o2_sample_vmf_around(&rng, B1[e], kappa);
                    a1 += o2_dot_elem(V1[e], B1[e]);
                }
                al1_sum += a1 / (double)m1.Nc;
                avg_plaq_alice_o2(&lat1, V1, &p1s, &dummy);
                avg_plaq_alice_o2(&lat1, B1, &p1h, &dummy);
                out_plaqs[1] += p1s; out_plaqs[2] += p1h;

                ape_smear_3d_o2(&lat1, V1, V1s, 2, 0.5);
                measure_tube_ops_o2(&lat1, V1s, ops1);
                accum_corrs(ops1, Lt1, out_means + 4, out_c1s);

                ape_smear_3d_o2(&lat1, B1, V1s, 2, 0.5);
                measure_tube_ops_o2(&lat1, V1s, ops1);
                accum_corrs(ops1, Lt1, out_means + 8, out_c1h);

                double a2 = 0.0;
                for (int e = 0; e < m2.Nc; e++) {
                    o2_t B2_from_V1 = o2_proj(eval_M_o2(&m2, V1, e));
                    V2[e] = o2_sample_vmf_around(&rng, B2_from_V1, kappa);
                    a2 += o2_dot_elem(V2[e], B2_from_V1);
                    B2[e] = o2_proj(eval_M_o2(&m2, B1, e));
                }
                al2_sum += a2 / (double)m2.Nc;
                avg_plaq_alice_o2(&lat2, V2, &p2s, &dummy);
                avg_plaq_alice_o2(&lat2, B2, &p2h, &dummy);
                out_plaqs[3] += p2s; out_plaqs[4] += p2h;

                ape_smear_3d_o2(&lat2, V2, V2s, 1, 0.5);
                measure_tube_ops_o2(&lat2, V2s, ops2);
                accum_corrs(ops2, Lt2, out_means + 12, out_c2s);

                ape_smear_3d_o2(&lat2, B2, V2s, 1, 0.5);
                measure_tube_ops_o2(&lat2, V2s, ops2);
                accum_corrs(ops2, Lt2, out_means + 16, out_c2h);
            }
        }
        free(U); free(Us); free(B1); free(V1); free(V1s); free(B2); free(V2); free(V2s);
    }

    double inv = 1.0 / (double)n_meas;
    for (int i = 0; i < 5; i++) out_plaqs[i] *= inv;
    for (int i = 0; i < 20; i++) out_means[i] *= inv;
    for (int i = 0; i < 4 * h0; i++) out_c0[i]  *= inv;
    for (int i = 0; i < 4 * h1; i++) { out_c1s[i] *= inv; out_c1h[i] *= inv; }
    for (int i = 0; i < 4 * h2; i++) { out_c2s[i] *= inv; out_c2h[i] *= inv; }
    out_extra[0] = al1_sum * inv;
    out_extra[1] = al2_sum * inv;
    out_extra[2] = det_sum[0] * inv;
    out_extra[3] = det_sum[1] * inv;
    out_extra[4] = det_sum[2] * inv;
    out_extra[5] = triv_sum * inv;

    free(ops0); free(ops1); free(ops2);
    free_ape2(&m1); free_ape2(&m2);
    lat4_free(&lat0); lat4_free(&lat1); lat4_free(&lat2);
}
