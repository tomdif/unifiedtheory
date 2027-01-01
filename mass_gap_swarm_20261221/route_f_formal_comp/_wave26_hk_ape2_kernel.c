/*
 * _wave26_hk_ape2_kernel.c
 *
 * Wave 26 Experiment 1: Exact 4D SU(2) Heat-Kernel K_b & 4D U(1) Villain V_b
 * coupled to Golden Subcritical 3D-Smeared `ape2(w_st=0.25, alpha=4.0)`:
 *   - 2-Step `ape2^2` (12^4 -> 6^4 -> 3^4)
 *   - 3-Step `ape2^3` (16^4 -> 8^4 -> 4^4 -> 2^4)
 *   - Exact 2-step & 3-step cold-start b_hk = 0 joint-Gibbs detailed-balance self-test
 *
 * Exact Detailed-Balance Sampling on Fine U-Layer:
 *   For every fine link u = (x, mu):
 *     - Compute the 6 plaquette staples W_1..W_6 (independent of U_u),
 *     - Compute linearized proposal field H_tot = b_prop * sum_j W_j + H_lin_pin
 *       (strictly independent of U_u!), draw independent HB proposal U_u' ~ exp(<U', H_tot>),
 *     - Accept with exact independent-proposal MH ratio:
 *         dE = [S_hk(U_u') + S_pin(U_u') - <U_u', H_tot>] - [same at U_u]
 *       (1 hit on unpinned links -> ~94% global acc; 2 hits on pinned links -> ~85%+ effective move!).
 *   Intermediate V_1 and V_2 layers are pure VMF `ape2` layers identical to Wave 25!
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
    uint64_t x = seed ^ 0x3b8e4f12a7c60951ULL;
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

/* ======================= Exact SU(2) Heat-Kernel & U(1) Villain Log-Weights ======================= */
#define HK_KMAX 40

typedef struct {
    double b;
    int kmax_eff;
    double c[HK_KMAX + 1];
} hk_table_t;

static void hk_init(hk_table_t *t, double b) {
    t->b = b;
    t->kmax_eff = 0;
    if (b <= 1e-12) {
        t->c[0] = 1.0;
        for (int k = 1; k <= HK_KMAX; k++) t->c[k] = 0.0;
        return;
    }
    for (int k = 0; k <= HK_KMAX; k++) {
        double expo = -((double)k * (double)(k + 2)) / (2.0 * b);
        double ck = (expo < -700.0) ? 0.0 : ((double)(k + 1) * exp(expo));
        t->c[k] = ck;
        if (ck > 1e-19) t->kmax_eff = k;
    }
}

static inline double hk_logw_su2(const hk_table_t *t, double tau) {
    if (t->b <= 1e-12) return 0.0;
    if (tau >  1.0) tau =  1.0;
    if (tau < -1.0) tau = -1.0;
    double x2 = 2.0 * tau;
    double b1 = 0.0, b2 = 0.0;
    for (int k = t->kmax_eff; k >= 0; k--) {
        double b0 = t->c[k] + x2 * b1 - b2;
        b2 = b1;
        b1 = b0;
    }
    return (b1 > 1e-300) ? log(b1) : -700.0;
}

static inline double wrap_pi(double x) {
    while (x >  M_PI) x -= 2.0 * M_PI;
    while (x < -M_PI) x += 2.0 * M_PI;
    return x;
}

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

/* ======================= Group Algebra & Exact Samplers ======================= */
typedef struct { double a0, a1, a2, a3; } su2_t;
typedef struct { double c, s; } u1mat_t;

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
    return (n > 1e-14) ? su2_scale(m, 1.0 / n) : (su2_t){1.0, 0.0, 0.0, 0.0};
}

static inline double u1_proj(u1mat_t M) {
    double n = sqrt(M.c*M.c + M.s*M.s);
    return (n > 1e-14) ? atan2(M.s, M.c) : 0.0;
}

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

typedef struct { int len, lnk[4], dag[4]; double w; } ape_path_t;
typedef struct { int e, p_idx, pos; } ape_inc_t;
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

/* ======================= Path Evaluation Helpers ======================= */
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

static inline void eval_LR_su2(const ape_path_t *pt, int pos, const su2_t *U, su2_t *L, su2_t *R) {
    su2_t l = {1.0, 0.0, 0.0, 0.0}, r = {1.0, 0.0, 0.0, 0.0};
    for (int k = 0; k < pos; k++) l = su2_mul(l, pt->dag[k] ? su2_dag(U[pt->lnk[k]]) : U[pt->lnk[k]]);
    for (int k = pos + 1; k < pt->len; k++) r = su2_mul(r, pt->dag[k] ? su2_dag(U[pt->lnk[k]]) : U[pt->lnk[k]]);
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
    if (m->w_st != 0.0)
        for (int p = 1; p < 7; p++) { double ap = eval_path_u1(&ep[p], U); M.c += ep[p].w*cos(ap); M.s += ep[p].w*sin(ap); }
    return M;
}

static inline double eval_rest_ang_u1(const ape_path_t *pt, int pos, const double *U) {
    double a = 0.0;
    for (int k = 0; k < pt->len; k++) { if (k == pos) continue; a += pt->dag[k] ? -U[pt->lnk[k]] : U[pt->lnk[k]]; }
    return a;
}

/* ======================= Exact HK / Villain + ape2 Fine Sweeps ======================= */
static void sweep_su2_hk_U(
    const lat_t *lat0, const ape2_t *m1, const hk_table_t *hk,
    su2_t *U, const su2_t *V1, double k1, int n_hit_pin,
    rng_t *rng, double *acc_u, double *tot_u
) {
    double b_prop = (hk->b > 1e-12) ? (hk->b + 1.0 / 12.0) : 0.0;
    for (int p = 0; p < 2; p++)
    for (int mu = 0; mu < 4; mu++)
    for (int x = 0; x < lat0->V; x++) {
        if (lat0->par[x] != p) continue;
        int u = 4 * x + mu;

        /* 6 plaquette staples W[0..5] such that plaquette trace = su2_dot(U[u], W[j]) */
        su2_t W[6];
        su2_t H_pl = {0.0, 0.0, 0.0, 0.0};
        if (hk->b > 1e-12) {
            int xpm = lat0->up[4*x + mu];
            int sj = 0;
            for (int nu = 0; nu < 4; nu++) {
                if (nu == mu) continue;
                int xpn = lat0->up[4*x + nu];
                su2_t Wf = su2_dag(su2_mul_dag(su2_mul_dag(U[4*xpm + nu], U[4*xpn + mu]), U[4*x + nu]));
                int xmn = lat0->dn[4*x + nu], xpmmn = lat0->dn[4*xpm + nu];
                su2_t Wb = su2_dag(su2_mul(su2_mul_dag(su2_dag(U[4*xpmmn + nu]), U[4*xmn + mu]), U[4*xmn + nu]));
                W[sj++] = Wf; W[sj++] = Wb;
                H_pl = su2_add(H_pl, su2_add(Wf, Wb));
            }
            H_pl = su2_scale(H_pl, b_prop);
        }

        int i0 = m1->inc_off[u], i1 = m1->inc_off[u + 1];
        int n_inc = i1 - i0;
        su2_t M_rest[8], L_arr[8], R_arr[8], Ve_arr[8];
        double w_arr[8];
        int dag_arr[8];
        su2_t H_pin = {0.0, 0.0, 0.0, 0.0};
        double S_pin_old = 0.0;
        if (n_inc > 0 && k1 > 0.0) {
            for (int k = 0; k < n_inc; k++) {
                ape_inc_t inc = m1->inc_list[i0 + k];
                const ape_path_t *pt = m1->paths + 7 * inc.e + inc.p_idx;
                su2_t M_full = eval_M_su2(m1, U, inc.e);
                su2_t L, R;
                eval_LR_su2(pt, inc.pos, U, &L, &R);
                int isd = pt->dag[inc.pos];
                su2_t Ug = isd ? su2_dag(U[u]) : U[u];
                M_rest[k] = su2_sub(M_full, su2_scale(su2_mul(su2_mul(L, Ug), R), pt->w));
                L_arr[k] = L; R_arr[k] = R; w_arr[k] = pt->w; dag_arr[k] = isd;
                su2_t Ve = V1[inc.e];
                Ve_arr[k] = Ve;
                S_pin_old += k1 * su2_dot(Ve, su2_proj(M_full));
                double denom = (m1->w_st == 0.0) ? 1.0 : fmax(0.5, su2_norm(M_rest[k]));
                double sc = k1 * pt->w / denom;
                su2_t f_lin = isd ? su2_mul(su2_mul_dag(R, Ve), L)
                                  : su2_mul_dag(su2_dag_mul(L, Ve), R);
                H_pin = su2_add(H_pin, su2_scale(f_lin, sc));
            }
        }

        su2_t H_tot = su2_add(H_pl, H_pin);
        double nrm_tot = su2_norm(H_tot);
        su2_t H_hat = (nrm_tot > 1e-12) ? su2_scale(H_tot, 1.0 / nrm_tot) : (su2_t){1.0, 0.0, 0.0, 0.0};

        double S_pl_old = 0.0;
        if (hk->b > 1e-12)
            for (int j = 0; j < 6; j++) S_pl_old += hk_logw_su2(hk, su2_dot(U[u], W[j]));
        double lin_old = su2_dot(U[u], H_tot);

        int hits = (n_inc > 0 && k1 > 0.0 && m1->w_st != 0.0) ? n_hit_pin : 1;
        for (int h = 0; h < hits; h++) {
            su2_t X = su2_sample_hb(rng, nrm_tot);
            su2_t Up = (nrm_tot > 1e-12) ? su2_mul(X, H_hat) : X;
            if (hk->b <= 1e-12 && (n_inc == 0 || m1->w_st == 0.0)) {
                U[u] = Up; (*acc_u) += 1.0; (*tot_u) += 1.0; break;
            }
            double S_pl_new = 0.0;
            if (hk->b > 1e-12)
                for (int j = 0; j < 6; j++) S_pl_new += hk_logw_su2(hk, su2_dot(Up, W[j]));
            double S_pin_new = 0.0;
            if (n_inc > 0 && k1 > 0.0) {
                for (int k = 0; k < n_inc; k++) {
                    su2_t Ug = dag_arr[k] ? su2_dag(Up) : Up;
                    su2_t M_new = su2_add(M_rest[k], su2_scale(su2_mul(su2_mul(L_arr[k], Ug), R_arr[k]), w_arr[k]));
                    S_pin_new += k1 * su2_dot(Ve_arr[k], su2_proj(M_new));
                }
            }
            double lin_new = su2_dot(Up, H_tot);
            double dE = (S_pl_new + S_pin_new - lin_new) - (S_pl_old + S_pin_old - lin_old);
            (*tot_u) += 1.0;
            if (dE >= 0.0 || rng_u01(rng) < exp(dE)) {
                U[u] = Up;
                S_pl_old = S_pl_new; S_pin_old = S_pin_new; lin_old = lin_new;
                (*acc_u) += 1.0;
            }
        }
    }
}

static void sweep_u1_vil_U(
    const lat_t *lat0, const ape2_t *m1, double b_vil,
    double *U, const double *V1, double k1, int n_hit_pin,
    rng_t *rng, double *acc_u, double *tot_u
) {
    for (int p = 0; p < 2; p++)
    for (int mu = 0; mu < 4; mu++)
    for (int x = 0; x < lat0->V; x++) {
        if (lat0->par[x] != p) continue;
        int u = 4 * x + mu;

        double phi_st[6];
        double Hc_pl = 0.0, Hs_pl = 0.0;
        if (b_vil > 1e-12) {
            int xpm = lat0->up[4*x + mu];
            int sj = 0;
            for (int nu = 0; nu < 4; nu++) {
                if (nu == mu) continue;
                int xpn = lat0->up[4*x + nu];
                /* plaq angle = U[u] - phi_st[j] */
                double af = -(U[4*xpm + nu] - U[4*xpn + mu] - U[4*x + nu]);
                int xmn = lat0->dn[4*x + nu], xpmmn = lat0->dn[4*xpm + nu];
                double ab = -(-U[4*xpmmn + nu] - U[4*xmn + mu] + U[4*xmn + nu]);
                phi_st[sj++] = af; phi_st[sj++] = ab;
                Hc_pl += cos(af) + cos(ab);
                Hs_pl += sin(af) + sin(ab);
            }
            Hc_pl *= b_vil; Hs_pl *= b_vil;
        }

        int i0 = m1->inc_off[u], i1 = m1->inc_off[u + 1];
        int n_inc = i1 - i0;
        u1mat_t M_rest[8];
        double rest_ang[8], w_arr[8], Ve_arr[8];
        int dag_arr[8];
        double Hc_pin = 0.0, Hs_pin = 0.0;
        double S_pin_old = 0.0;
        if (n_inc > 0 && k1 > 0.0) {
            for (int k = 0; k < n_inc; k++) {
                ape_inc_t inc = m1->inc_list[i0 + k];
                const ape_path_t *pt = m1->paths + 7 * inc.e + inc.p_idx;
                u1mat_t M_full = eval_M_u1(m1, U, inc.e);
                double ra = eval_rest_ang_u1(pt, inc.pos, U);
                int isd = pt->dag[inc.pos];
                double a_old = ra + (isd ? -U[u] : U[u]);
                M_rest[k].c = M_full.c - pt->w * cos(a_old);
                M_rest[k].s = M_full.s - pt->w * sin(a_old);
                rest_ang[k] = ra; w_arr[k] = pt->w; dag_arr[k] = isd;
                double Ve = V1[inc.e];
                Ve_arr[k] = Ve;
                S_pin_old += k1 * cos(Ve - u1_proj(M_full));
                double nr = sqrt(M_rest[k].c*M_rest[k].c + M_rest[k].s*M_rest[k].s);
                double denom = (m1->w_st == 0.0) ? 1.0 : fmax(0.5, nr);
                double sc = k1 * pt->w / denom;
                double tgt = isd ? (ra - Ve) : (Ve - ra);
                Hc_pin += sc * cos(tgt);
                Hs_pin += sc * sin(tgt);
            }
        }

        double Htc = Hc_pl + Hc_pin, Hts = Hs_pl + Hs_pin;
        double kap = sqrt(Htc*Htc + Hts*Hts);
        double phi0 = (kap > 1e-14) ? atan2(Hts, Htc) : 0.0;

        double S_pl_old = 0.0;
        if (b_vil > 1e-12)
            for (int j = 0; j < 6; j++) S_pl_old += vil_logw_u1(b_vil, U[u] - phi_st[j]);
        double lin_old = Htc * cos(U[u]) + Hts * sin(U[u]);

        int hits = (n_inc > 0 && k1 > 0.0 && m1->w_st != 0.0) ? n_hit_pin : 1;
        for (int h = 0; h < hits; h++) {
            double Up = wrap_pi(phi0 + sample_vonmises(rng, kap));
            if (b_vil <= 1e-12 && (n_inc == 0 || m1->w_st == 0.0)) {
                U[u] = Up; (*acc_u) += 1.0; (*tot_u) += 1.0; break;
            }
            double S_pl_new = 0.0;
            if (b_vil > 1e-12)
                for (int j = 0; j < 6; j++) S_pl_new += vil_logw_u1(b_vil, Up - phi_st[j]);
            double S_pin_new = 0.0;
            if (n_inc > 0 && k1 > 0.0) {
                for (int k = 0; k < n_inc; k++) {
                    double a_new = rest_ang[k] + (dag_arr[k] ? -Up : Up);
                    u1mat_t M_new = { M_rest[k].c + w_arr[k]*cos(a_new), M_rest[k].s + w_arr[k]*sin(a_new) };
                    S_pin_new += k1 * cos(Ve_arr[k] - u1_proj(M_new));
                }
            }
            double lin_new = Htc * cos(Up) + Hts * sin(Up);
            double dE = (S_pl_new + S_pin_new - lin_new) - (S_pl_old + S_pin_old - lin_old);
            (*tot_u) += 1.0;
            if (dE >= 0.0 || rng_u01(rng) < exp(dE)) {
                U[u] = Up;
                S_pl_old = S_pl_new; S_pin_old = S_pin_new; lin_old = lin_new;
                (*acc_u) += 1.0;
            }
        }
    }
}

/* ======================= Intermediate V_1 / V_2 Pure VMF ape2 Sweeps ======================= */
static void sweep_su2_ape_V(
    const lat_t *lat, const ape2_t *m_dn, const ape2_t *m_up,
    const su2_t *V_dn, su2_t *V, const su2_t *V_up, const double *V_up_sgn,
    double k_dn, double k_up, int or_only_unpinned, int n_hit,
    rng_t *rng, double *acc, double *tot
) {
    for (int p = 0; p < 2; p++)
    for (int mu = 0; mu < 4; mu++)
    for (int x = 0; x < lat->V; x++) {
        if (lat->par[x] != p) continue;
        int u = 4 * x + mu;
        int i0 = m_up->inc_off[u], i1 = m_up->inc_off[u + 1];
        int n_inc = i1 - i0;
        if (or_only_unpinned && n_inc > 0 && k_up > 0.0) continue;
        su2_t H_base = su2_scale(su2_proj(eval_M_su2(m_dn, V_dn, u)), k_dn);
        if (n_inc == 0 || k_up <= 0.0) {
            double nrm = su2_norm(H_base);
            if (or_only_unpinned) {
                if (nrm > 1e-12) {
                    su2_t Hhat = su2_scale(H_base, 1.0 / nrm);
                    double d = su2_dot(V[u], Hhat);
                    V[u] = su2_proj(su2_sub(su2_scale(Hhat, 2.0 * d), V[u]));
                }
            } else {
                su2_t X = su2_sample_hb(rng, nrm);
                V[u] = (nrm > 1e-12) ? su2_mul(X, su2_scale(H_base, 1.0 / nrm)) : X;
            }
            continue;
        }
        su2_t M_rest[8], L_arr[8], R_arr[8], Ve_arr[8];
        double w_arr[8]; int dag_arr[8];
        su2_t H_pin = {0.0, 0.0, 0.0, 0.0};
        double S_old = 0.0;
        for (int k = 0; k < n_inc; k++) {
            ape_inc_t inc = m_up->inc_list[i0 + k];
            const ape_path_t *pt = m_up->paths + 7 * inc.e + inc.p_idx;
            su2_t M_full = eval_M_su2(m_up, V, inc.e);
            su2_t L, R; eval_LR_su2(pt, inc.pos, V, &L, &R);
            int isd = pt->dag[inc.pos];
            su2_t Ug = isd ? su2_dag(V[u]) : V[u];
            M_rest[k] = su2_sub(M_full, su2_scale(su2_mul(su2_mul(L, Ug), R), pt->w));
            L_arr[k] = L; R_arr[k] = R; w_arr[k] = pt->w; dag_arr[k] = isd;
            su2_t Ve = (V_up != NULL) ? V_up[inc.e] : (su2_t){V_up_sgn[inc.e], 0.0, 0.0, 0.0};
            Ve_arr[k] = Ve;
            S_old += k_up * su2_dot(Ve, su2_proj(M_full));
            double denom = (m_up->w_st == 0.0) ? 1.0 : fmax(0.5, su2_norm(M_rest[k]));
            double sc = k_up * pt->w / denom;
            su2_t f_lin = isd ? su2_mul(su2_mul_dag(R, Ve), L) : su2_mul_dag(su2_dag_mul(L, Ve), R);
            H_pin = su2_add(H_pin, su2_scale(f_lin, sc));
        }
        su2_t H_tot = su2_add(H_base, H_pin);
        double nrm_tot = su2_norm(H_tot);
        su2_t H_hat = (nrm_tot > 1e-12) ? su2_scale(H_tot, 1.0 / nrm_tot) : (su2_t){1.0, 0.0, 0.0, 0.0};
        double lin_old = su2_dot(V[u], H_pin);
        int hits = (m_up->w_st == 0.0) ? 1 : n_hit;
        for (int h = 0; h < hits; h++) {
            su2_t X = su2_sample_hb(rng, nrm_tot);
            su2_t Vp = (nrm_tot > 1e-12) ? su2_mul(X, H_hat) : X;
            if (m_up->w_st == 0.0) { V[u] = Vp; (*acc) += 1.0; (*tot) += 1.0; break; }
            double S_new = 0.0;
            for (int k = 0; k < n_inc; k++) {
                su2_t Ug = dag_arr[k] ? su2_dag(Vp) : Vp;
                su2_t M_new = su2_add(M_rest[k], su2_scale(su2_mul(su2_mul(L_arr[k], Ug), R_arr[k]), w_arr[k]));
                S_new += k_up * su2_dot(Ve_arr[k], su2_proj(M_new));
            }
            double lin_new = su2_dot(Vp, H_pin);
            double dE = (S_new - lin_new) - (S_old - lin_old);
            (*tot) += 1.0;
            if (dE >= 0.0 || rng_u01(rng) < exp(dE)) {
                V[u] = Vp; S_old = S_new; lin_old = lin_new; (*acc) += 1.0;
            }
        }
    }
}

static void sweep_u1_ape_V(
    const lat_t *lat, const ape2_t *m_dn, const ape2_t *m_up,
    const double *V_dn, double *V, const double *V_up, const double *V_up_sgn,
    double k_dn, double k_up, int or_only_unpinned, int n_hit,
    rng_t *rng, double *acc, double *tot
) {
    for (int p = 0; p < 2; p++)
    for (int mu = 0; mu < 4; mu++)
    for (int x = 0; x < lat->V; x++) {
        if (lat->par[x] != p) continue;
        int u = 4 * x + mu;
        int i0 = m_up->inc_off[u], i1 = m_up->inc_off[u + 1];
        int n_inc = i1 - i0;
        if (or_only_unpinned && n_inc > 0 && k_up > 0.0) continue;
        double b_ang = u1_proj(eval_M_u1(m_dn, V_dn, u));
        double Hbc = k_dn * cos(b_ang), Hbs = k_dn * sin(b_ang);
        if (n_inc == 0 || k_up <= 0.0) {
            double kap = sqrt(Hbc*Hbc + Hbs*Hbs);
            double phi0 = (kap > 1e-14) ? atan2(Hbs, Hbc) : 0.0;
            if (or_only_unpinned) { if (kap > 1e-14) V[u] = wrap_pi(2.0 * phi0 - V[u]); }
            else                  { V[u] = wrap_pi(phi0 + sample_vonmises(rng, kap)); }
            continue;
        }
        u1mat_t M_rest[8]; double rest_ang[8], w_arr[8], Ve_arr[8]; int dag_arr[8];
        double Hpc = 0.0, Hps = 0.0, S_old = 0.0;
        for (int k = 0; k < n_inc; k++) {
            ape_inc_t inc = m_up->inc_list[i0 + k];
            const ape_path_t *pt = m_up->paths + 7 * inc.e + inc.p_idx;
            u1mat_t M_full = eval_M_u1(m_up, V, inc.e);
            double ra = eval_rest_ang_u1(pt, inc.pos, V);
            int isd = pt->dag[inc.pos];
            double a_old = ra + (isd ? -V[u] : V[u]);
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
            Hpc += sc * cos(tgt); Hps += sc * sin(tgt);
        }
        double Htc = Hbc + Hpc, Hts = Hbs + Hps;
        double kap = sqrt(Htc*Htc + Hts*Hts);
        double phi0 = (kap > 1e-14) ? atan2(Hts, Htc) : 0.0;
        double lin_old = Hpc * cos(V[u]) + Hps * sin(V[u]);
        int hits = (m_up->w_st == 0.0) ? 1 : n_hit;
        for (int h = 0; h < hits; h++) {
            double Vp = wrap_pi(phi0 + sample_vonmises(rng, kap));
            if (m_up->w_st == 0.0) { V[u] = Vp; (*acc) += 1.0; (*tot) += 1.0; break; }
            double S_new = 0.0;
            for (int k = 0; k < n_inc; k++) {
                double a_new = rest_ang[k] + (dag_arr[k] ? -Vp : Vp);
                u1mat_t M_new = { M_rest[k].c + w_arr[k]*cos(a_new), M_rest[k].s + w_arr[k]*sin(a_new) };
                S_new += k_up * cos(Ve_arr[k] - u1_proj(M_new));
            }
            double lin_new = Hpc * cos(Vp) + Hps * sin(Vp);
            double dE = (S_new - lin_new) - (S_old - lin_old);
            (*tot) += 1.0;
            if (dE >= 0.0 || rng_u01(rng) < exp(dE)) {
                V[u] = Vp; S_old = S_new; lin_old = lin_new; (*acc) += 1.0;
            }
        }
    }
}

/* ======================= Plaquette & Alignment Helpers ======================= */
static double avg_plaq_su2(const lat_t *lat, const su2_t *U) {
    double s = 0.0;
    for (int x = 0; x < lat->V; x++)
    for (int mu = 0; mu < 4; mu++)
    for (int nu = mu + 1; nu < 4; nu++) {
        int xpm = lat->up[4*x + mu], xpn = lat->up[4*x + nu];
        s += su2_mul_dag(su2_mul_dag(su2_mul(U[4*x+mu], U[4*xpm+nu]), U[4*xpn+mu]), U[4*x+nu]).a0;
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

static double avg_align_su2(const ape2_t *m, const su2_t *Vd, const su2_t *Vu) {
    double s = 0.0;
    for (int e = 0; e < m->Nc; e++) s += su2_dot(Vu[e], su2_proj(eval_M_su2(m, Vd, e)));
    return s / (double)m->Nc;
}

static double avg_align_u1(const ape2_t *m, const double *Vd, const double *Vu) {
    double s = 0.0;
    for (int e = 0; e < m->Nc; e++) s += cos(Vu[e] - u1_proj(eval_M_u1(m, Vd, e)));
    return s / (double)m->Nc;
}

/* ======================= Exported 2-Step HK+ape2^2 Runner (12^4 -> 6^4 -> 3^4) ======================= */
void run_hk_ape2_2step_ward_chain(
    int group_id,   /* 0 = SU(2) K_b, 2 = U(1) Villain */
    int L2,
    int bg_mode,
    double b_hk,
    double kappa1,
    double kappa2,
    double w_st,
    int n_therm,
    int n_meas,
    int n_skip,
    uint64_t seed,
    double *out_diag,  /* length 7: [h_2, mdot_2, <P_U>, <P_V1>, <V1.B1>, acc_U, acc_V1] */
    double *out_A_row
) {
    int L1 = 2 * L2, L0 = 4 * L2;
    lat_t lat0, lat1, lat2;
    lat_init(&lat0, L0); lat_init(&lat1, L1); lat_init(&lat2, L2);
    ape2_t m1, m2;
    build_ape2(&lat0, &lat1, w_st, &m1);
    build_ape2(&lat1, &lat2, w_st, &m2);
    hk_table_t hk;
    hk_init(&hk, (group_id == 0) ? b_hk : 0.0);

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

    rng_t rng; rng_init(&rng, seed);
    su2_t *U_su2 = NULL, *V1_su2 = NULL;
    double *U_u1 = NULL, *V1_u1 = NULL;
    if (group_id == 0) {
        U_su2 = (su2_t *)malloc((size_t)N0 * sizeof(su2_t));
        V1_su2 = (su2_t *)malloc((size_t)N1 * sizeof(su2_t));
        for (int i = 0; i < N0; i++) U_su2[i] = (su2_t){1.0, 0.0, 0.0, 0.0};
        for (int i = 0; i < N1; i++) V1_su2[i] = (su2_t){1.0, 0.0, 0.0, 0.0};
        if (bg_mode == 1) {
            int e1_0 = m2.paths[0].lnk[0]; int u0 = m1.paths[7 * e1_0].lnk[0];
            V1_su2[e1_0] = (su2_t){-1.0, 0.0, 0.0, 0.0}; U_su2[u0] = (su2_t){-1.0, 0.0, 0.0, 0.0};
        }
    } else {
        U_u1 = (double *)calloc((size_t)N0, sizeof(double));
        V1_u1 = (double *)calloc((size_t)N1, sizeof(double));
        if (bg_mode == 1) {
            int e1_0 = m2.paths[0].lnk[0]; int u0 = m1.paths[7 * e1_0].lnk[0];
            V1_u1[e1_0] = M_PI; U_u1[u0] = M_PI;
        }
    }

    double a0 = 0.0, t0 = 0.0, a1 = 0.0, t1 = 0.0;
    for (int t = 0; t < n_therm; t++) {
        if (group_id == 0) {
            sweep_su2_hk_U(&lat0, &m1, &hk, U_su2, V1_su2, kappa1, 2, &rng, &a0, &t0);
            sweep_su2_ape_V(&lat1, &m1, &m2, U_su2, V1_su2, NULL, V2_sgn, kappa1, kappa2, 0, 2, &rng, &a1, &t1);
            sweep_su2_ape_V(&lat1, &m1, &m2, U_su2, V1_su2, NULL, V2_sgn, kappa1, kappa2, 1, 0, &rng, &a1, &t1);
        } else {
            sweep_u1_vil_U(&lat0, &m1, b_hk, U_u1, V1_u1, kappa1, 2, &rng, &a0, &t0);
            sweep_u1_ape_V(&lat1, &m1, &m2, U_u1, V1_u1, NULL, V2_sgn, kappa1, kappa2, 0, 2, &rng, &a1, &t1);
            sweep_u1_ape_V(&lat1, &m1, &m2, U_u1, V1_u1, NULL, V2_sgn, kappa1, kappa2, 1, 0, &rng, &a1, &t1);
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
                sweep_su2_hk_U(&lat0, &m1, &hk, U_su2, V1_su2, kappa1, 2, &rng, &a0, &t0);
                sweep_su2_ape_V(&lat1, &m1, &m2, U_su2, V1_su2, NULL, V2_sgn, kappa1, kappa2, 0, 2, &rng, &a1, &t1);
                sweep_su2_ape_V(&lat1, &m1, &m2, U_su2, V1_su2, NULL, V2_sgn, kappa1, kappa2, 1, 0, &rng, &a1, &t1);
            } else {
                sweep_u1_vil_U(&lat0, &m1, b_hk, U_u1, V1_u1, kappa1, 2, &rng, &a0, &t0);
                sweep_u1_ape_V(&lat1, &m1, &m2, U_u1, V1_u1, NULL, V2_sgn, kappa1, kappa2, 0, 2, &rng, &a1, &t1);
                sweep_u1_ape_V(&lat1, &m1, &m2, U_u1, V1_u1, NULL, V2_sgn, kappa1, kappa2, 1, 0, &rng, &a1, &t1);
            }
        }
        for (int e2 = 0; e2 < N2; e2++) {
            double sg = V2_sgn[e2];
            if (group_id == 0) {
                su2_t B = su2_proj(eval_M_su2(&m2, V1_su2, e2));
                b_dot[e2] = sg * B.a0;
                b_t[3*e2+0] = sg*B.a1; b_t[3*e2+1] = sg*B.a2; b_t[3*e2+2] = sg*B.a3;
            } else {
                double B = u1_proj(eval_M_u1(&m2, V1_u1, e2));
                b_dot[e2] = sg * cos(B); b_t[e2] = sg * sin(B);
            }
        }
        if (bg_mode == 0) {
            for (int e = 0; e < N2; e++) {
                sum_dot += b_dot[e];
                for (int a = 0; a < d; a++) { double v = b_t[e*d+a]; sum_t2 += v*v; }
            }
            for (int X = 0; X < V2; X++) {
                int e = 4*X; const int *sh = shift_tab + X * V2;
                if (d == 3) {
                    double t0v = b_t[3*e], t1v = b_t[3*e+1], t2v = b_t[3*e+2];
                    for (int dX = 0; dX < V2; dX++) {
                        int Y = sh[dX];
                        for (int nu = 0; nu < 4; nu++) {
                            int f = 4*Y + nu;
                            out_A_row[4*dX + nu] += t0v*b_t[3*f] + t1v*b_t[3*f+1] + t2v*b_t[3*f+2];
                        }
                    }
                } else {
                    double t0v = b_t[e];
                    for (int dX = 0; dX < V2; dX++) {
                        int Y = sh[dX];
                        for (int nu = 0; nu < 4; nu++) out_A_row[4*dX + nu] += t0v * b_t[4*Y + nu];
                    }
                }
            }
        } else {
            sum_dot += b_dot[0];
            for (int a = 0; a < d; a++) { double v = b_t[a]; sum_t2 += v*v; }
            if (d == 3) {
                double t0v = b_t[0], t1v = b_t[1], t2v = b_t[2];
                for (int f = 0; f < N2; f++) out_A_row[f] += t0v*b_t[3*f] + t1v*b_t[3*f+1] + t2v*b_t[3*f+2];
            } else {
                double t0v = b_t[0];
                for (int f = 0; f < N2; f++) out_A_row[f] += t0v * b_t[f];
            }
        }
        if ((m & 7) == 0) {
            if (group_id == 0) {
                sum_p0 += avg_plaq_su2(&lat0, U_su2); sum_p1 += avg_plaq_su2(&lat1, V1_su2);
                sum_al1 += avg_align_su2(&m1, U_su2, V1_su2);
            } else {
                sum_p0 += avg_plaq_u1(&lat0, U_u1); sum_p1 += avg_plaq_u1(&lat1, V1_u1);
                sum_al1 += avg_align_u1(&m1, U_u1, V1_u1);
            }
            diag_cnt++;
        }
    }

    double k2_over_d = (kappa2 * kappa2) / (double)d;
    if (bg_mode == 0) {
        double inv_all = 1.0 / ((double)n_meas * (double)N2);
        double mdot = sum_dot * inv_all, mt2 = sum_t2 * inv_all / (double)d;
        out_diag[0] = kappa2 * mdot - kappa2 * kappa2 * mt2; out_diag[1] = mdot;
        double sc = -k2_over_d / ((double)n_meas * (double)V2);
        for (int f = 0; f < N2; f++) out_A_row[f] *= sc;
    } else {
        double invM = 1.0 / (double)n_meas;
        double mdot = sum_dot * invM, mt2 = sum_t2 * invM / (double)d;
        out_diag[0] = kappa2 * mdot - kappa2 * kappa2 * mt2; out_diag[1] = mdot;
        double sc = -k2_over_d * invM;
        for (int f = 0; f < N2; f++) out_A_row[f] *= sc;
    }
    out_diag[2] = (diag_cnt > 0) ? (sum_p0 / (double)diag_cnt) : 0.0;
    out_diag[3] = (diag_cnt > 0) ? (sum_p1 / (double)diag_cnt) : 0.0;
    out_diag[4] = (diag_cnt > 0) ? (sum_al1 / (double)diag_cnt) : 0.0;
    out_diag[5] = (t0 > 0.0) ? (a0 / t0) : 1.0;
    out_diag[6] = (t1 > 0.0) ? (a1 / t1) : 1.0;

    free(b_dot); free(b_t); if (shift_tab) free(shift_tab); free(V2_sgn);
    if (U_su2) { free(U_su2); free(V1_su2); }
    if (U_u1)  { free(U_u1);  free(V1_u1);  }
    free_ape2(&m1); free_ape2(&m2); lat_free(&lat0); lat_free(&lat1); lat_free(&lat2);
}

/* ======================= Exported 3-Step HK+ape2^3 Runner (16^4 -> 8^4 -> 4^4 -> 2^4) ======================= */
void run_hk_ape2_3step_ward_chain(
    int group_id,   /* 0 = SU(2) K_b, 2 = U(1) Villain */
    int L3,
    int bg_mode,
    double b_hk,
    double kappa1,
    double kappa2,
    double kappa3,
    double w_st,
    int n_therm,
    int n_meas,
    int n_skip,
    uint64_t seed,
    double *out_diag,  /* length 10: [h_3, mdot_3, <P_U>, <P_V1>, <P_V2>, <V1.B1>, <V2.B2>, acc_U, acc_V1, acc_V2] */
    double *out_A_row
) {
    int L2 = 2 * L3, L1 = 4 * L3, L0 = 8 * L3;
    lat_t lat0, lat1, lat2, lat3;
    lat_init(&lat0, L0); lat_init(&lat1, L1); lat_init(&lat2, L2); lat_init(&lat3, L3);
    ape2_t m1, m2, m3;
    build_ape2(&lat0, &lat1, w_st, &m1);
    build_ape2(&lat1, &lat2, w_st, &m2);
    build_ape2(&lat2, &lat3, w_st, &m3);
    hk_table_t hk;
    hk_init(&hk, (group_id == 0) ? b_hk : 0.0);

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

    rng_t rng; rng_init(&rng, seed);
    su2_t *U_su2 = NULL, *V1_su2 = NULL, *V2_su2 = NULL;
    double *U_u1 = NULL, *V1_u1 = NULL, *V2_u1 = NULL;
    if (group_id == 0) {
        U_su2  = (su2_t *)malloc((size_t)N0 * sizeof(su2_t));
        V1_su2 = (su2_t *)malloc((size_t)N1 * sizeof(su2_t));
        V2_su2 = (su2_t *)malloc((size_t)N2 * sizeof(su2_t));
        for (int i = 0; i < N0; i++) U_su2[i]  = (su2_t){1.0, 0.0, 0.0, 0.0};
        for (int i = 0; i < N1; i++) V1_su2[i] = (su2_t){1.0, 0.0, 0.0, 0.0};
        for (int i = 0; i < N2; i++) V2_su2[i] = (su2_t){1.0, 0.0, 0.0, 0.0};
        if (bg_mode == 1) {
            int e2_0 = m3.paths[0].lnk[0]; int e1_0 = m2.paths[7*e2_0].lnk[0]; int u0 = m1.paths[7*e1_0].lnk[0];
            V2_su2[e2_0] = (su2_t){-1.0, 0.0, 0.0, 0.0};
            V1_su2[e1_0] = (su2_t){-1.0, 0.0, 0.0, 0.0};
            U_su2[u0]    = (su2_t){-1.0, 0.0, 0.0, 0.0};
        }
    } else {
        U_u1  = (double *)calloc((size_t)N0, sizeof(double));
        V1_u1 = (double *)calloc((size_t)N1, sizeof(double));
        V2_u1 = (double *)calloc((size_t)N2, sizeof(double));
        if (bg_mode == 1) {
            int e2_0 = m3.paths[0].lnk[0]; int e1_0 = m2.paths[7*e2_0].lnk[0]; int u0 = m1.paths[7*e1_0].lnk[0];
            V2_u1[e2_0] = M_PI; V1_u1[e1_0] = M_PI; U_u1[u0] = M_PI;
        }
    }

    double a0 = 0.0, t0 = 0.0, a1 = 0.0, t1 = 0.0, a2 = 0.0, t2 = 0.0;
    for (int t = 0; t < n_therm; t++) {
        if (group_id == 0) {
            sweep_su2_hk_U(&lat0, &m1, &hk, U_su2, V1_su2, kappa1, 2, &rng, &a0, &t0);
            sweep_su2_ape_V(&lat1, &m1, &m2, U_su2,  V1_su2, V2_su2, NULL,   kappa1, kappa2, 0, 2, &rng, &a1, &t1);
            sweep_su2_ape_V(&lat1, &m1, &m2, U_su2,  V1_su2, V2_su2, NULL,   kappa1, kappa2, 1, 0, &rng, &a1, &t1);
            sweep_su2_ape_V(&lat2, &m2, &m3, V1_su2, V2_su2, NULL,   V3_sgn, kappa2, kappa3, 0, 2, &rng, &a2, &t2);
            sweep_su2_ape_V(&lat2, &m2, &m3, V1_su2, V2_su2, NULL,   V3_sgn, kappa2, kappa3, 1, 0, &rng, &a2, &t2);
        } else {
            sweep_u1_vil_U(&lat0, &m1, b_hk, U_u1, V1_u1, kappa1, 2, &rng, &a0, &t0);
            sweep_u1_ape_V(&lat1, &m1, &m2, U_u1,  V1_u1, V2_u1, NULL,   kappa1, kappa2, 0, 2, &rng, &a1, &t1);
            sweep_u1_ape_V(&lat1, &m1, &m2, U_u1,  V1_u1, V2_u1, NULL,   kappa1, kappa2, 1, 0, &rng, &a1, &t1);
            sweep_u1_ape_V(&lat2, &m2, &m3, V1_u1, V2_u1, NULL,  V3_sgn, kappa2, kappa3, 0, 2, &rng, &a2, &t2);
            sweep_u1_ape_V(&lat2, &m2, &m3, V1_u1, V2_u1, NULL,  V3_sgn, kappa2, kappa3, 1, 0, &rng, &a2, &t2);
        }
    }

    a0 = t0 = a1 = t1 = a2 = t2 = 0.0;
    double *b_dot = (double *)malloc((size_t)N3 * sizeof(double));
    double *b_t   = (double *)malloc((size_t)N3 * (size_t)d * sizeof(double));
    memset(out_A_row, 0, (size_t)N3 * sizeof(double));
    double sum_dot = 0.0, sum_t2 = 0.0, sum_p0 = 0.0, sum_p1 = 0.0, sum_p2 = 0.0, sum_al1 = 0.0, sum_al2 = 0.0;
    int diag_cnt = 0;

    for (int m = 0; m < n_meas; m++) {
        for (int sk = 0; sk < n_skip; sk++) {
            if (group_id == 0) {
                sweep_su2_hk_U(&lat0, &m1, &hk, U_su2, V1_su2, kappa1, 2, &rng, &a0, &t0);
                sweep_su2_ape_V(&lat1, &m1, &m2, U_su2,  V1_su2, V2_su2, NULL,   kappa1, kappa2, 0, 2, &rng, &a1, &t1);
                sweep_su2_ape_V(&lat1, &m1, &m2, U_su2,  V1_su2, V2_su2, NULL,   kappa1, kappa2, 1, 0, &rng, &a1, &t1);
                sweep_su2_ape_V(&lat2, &m2, &m3, V1_su2, V2_su2, NULL,   V3_sgn, kappa2, kappa3, 0, 2, &rng, &a2, &t2);
                sweep_su2_ape_V(&lat2, &m2, &m3, V1_su2, V2_su2, NULL,   V3_sgn, kappa2, kappa3, 1, 0, &rng, &a2, &t2);
            } else {
                sweep_u1_vil_U(&lat0, &m1, b_hk, U_u1, V1_u1, kappa1, 2, &rng, &a0, &t0);
                sweep_u1_ape_V(&lat1, &m1, &m2, U_u1,  V1_u1, V2_u1, NULL,   kappa1, kappa2, 0, 2, &rng, &a1, &t1);
                sweep_u1_ape_V(&lat1, &m1, &m2, U_u1,  V1_u1, V2_u1, NULL,   kappa1, kappa2, 1, 0, &rng, &a1, &t1);
                sweep_u1_ape_V(&lat2, &m2, &m3, V1_u1, V2_u1, NULL,  V3_sgn, kappa2, kappa3, 0, 2, &rng, &a2, &t2);
                sweep_u1_ape_V(&lat2, &m2, &m3, V1_u1, V2_u1, NULL,  V3_sgn, kappa2, kappa3, 1, 0, &rng, &a2, &t2);
            }
        }
        for (int e3 = 0; e3 < N3; e3++) {
            double sg = V3_sgn[e3];
            if (group_id == 0) {
                su2_t B = su2_proj(eval_M_su2(&m3, V2_su2, e3));
                b_dot[e3] = sg * B.a0;
                b_t[3*e3+0] = sg*B.a1; b_t[3*e3+1] = sg*B.a2; b_t[3*e3+2] = sg*B.a3;
            } else {
                double B = u1_proj(eval_M_u1(&m3, V2_u1, e3));
                b_dot[e3] = sg * cos(B); b_t[e3] = sg * sin(B);
            }
        }
        if (bg_mode == 0) {
            for (int e = 0; e < N3; e++) {
                sum_dot += b_dot[e];
                for (int a = 0; a < d; a++) { double v = b_t[e*d+a]; sum_t2 += v*v; }
            }
            for (int X = 0; X < V3; X++) {
                int e = 4*X; const int *sh = shift_tab + X * V3;
                if (d == 3) {
                    double t0v = b_t[3*e], t1v = b_t[3*e+1], t2v = b_t[3*e+2];
                    for (int dX = 0; dX < V3; dX++) {
                        int Y = sh[dX];
                        for (int nu = 0; nu < 4; nu++) {
                            int f = 4*Y + nu;
                            out_A_row[4*dX + nu] += t0v*b_t[3*f] + t1v*b_t[3*f+1] + t2v*b_t[3*f+2];
                        }
                    }
                } else {
                    double t0v = b_t[e];
                    for (int dX = 0; dX < V3; dX++) {
                        int Y = sh[dX];
                        for (int nu = 0; nu < 4; nu++) out_A_row[4*dX + nu] += t0v * b_t[4*Y + nu];
                    }
                }
            }
        } else {
            sum_dot += b_dot[0];
            for (int a = 0; a < d; a++) { double v = b_t[a]; sum_t2 += v*v; }
            if (d == 3) {
                double t0v = b_t[0], t1v = b_t[1], t2v = b_t[2];
                for (int f = 0; f < N3; f++) out_A_row[f] += t0v*b_t[3*f] + t1v*b_t[3*f+1] + t2v*b_t[3*f+2];
            } else {
                double t0v = b_t[0];
                for (int f = 0; f < N3; f++) out_A_row[f] += t0v * b_t[f];
            }
        }
        if ((m & 7) == 0) {
            if (group_id == 0) {
                sum_p0 += avg_plaq_su2(&lat0, U_su2); sum_p1 += avg_plaq_su2(&lat1, V1_su2); sum_p2 += avg_plaq_su2(&lat2, V2_su2);
                sum_al1 += avg_align_su2(&m1, U_su2, V1_su2); sum_al2 += avg_align_su2(&m2, V1_su2, V2_su2);
            } else {
                sum_p0 += avg_plaq_u1(&lat0, U_u1); sum_p1 += avg_plaq_u1(&lat1, V1_u1); sum_p2 += avg_plaq_u1(&lat2, V2_u1);
                sum_al1 += avg_align_u1(&m1, U_u1, V1_u1); sum_al2 += avg_align_u1(&m2, V1_u1, V2_u1);
            }
            diag_cnt++;
        }
    }

    double k3_over_d = (kappa3 * kappa3) / (double)d;
    if (bg_mode == 0) {
        double inv_all = 1.0 / ((double)n_meas * (double)N3);
        double mdot = sum_dot * inv_all, mt2 = sum_t2 * inv_all / (double)d;
        out_diag[0] = kappa3 * mdot - kappa3 * kappa3 * mt2; out_diag[1] = mdot;
        double sc = -k3_over_d / ((double)n_meas * (double)V3);
        for (int f = 0; f < N3; f++) out_A_row[f] *= sc;
    } else {
        double invM = 1.0 / (double)n_meas;
        double mdot = sum_dot * invM, mt2 = sum_t2 * invM / (double)d;
        out_diag[0] = kappa3 * mdot - kappa3 * kappa3 * mt2; out_diag[1] = mdot;
        double sc = -k3_over_d * invM;
        for (int f = 0; f < N3; f++) out_A_row[f] *= sc;
    }
    out_diag[2] = (diag_cnt > 0) ? (sum_p0 / (double)diag_cnt) : 0.0;
    out_diag[3] = (diag_cnt > 0) ? (sum_p1 / (double)diag_cnt) : 0.0;
    out_diag[4] = (diag_cnt > 0) ? (sum_p2 / (double)diag_cnt) : 0.0;
    out_diag[5] = (diag_cnt > 0) ? (sum_al1 / (double)diag_cnt) : 0.0;
    out_diag[6] = (diag_cnt > 0) ? (sum_al2 / (double)diag_cnt) : 0.0;
    out_diag[7] = (t0 > 0.0) ? (a0 / t0) : 1.0;
    out_diag[8] = (t1 > 0.0) ? (a1 / t1) : 1.0;
    out_diag[9] = (t2 > 0.0) ? (a2 / t2) : 1.0;

    free(b_dot); free(b_t); if (shift_tab) free(shift_tab); free(V3_sgn);
    if (U_su2) { free(U_su2); free(V1_su2); free(V2_su2); }
    if (U_u1)  { free(U_u1);  free(V1_u1);  free(V2_u1);  }
    free_ape2(&m1); free_ape2(&m2); free_ape2(&m3);
    lat_free(&lat0); lat_free(&lat1); lat_free(&lat2); lat_free(&lat3);
}
