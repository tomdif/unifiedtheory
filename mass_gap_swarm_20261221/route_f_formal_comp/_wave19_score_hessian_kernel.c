/*
 * _wave19_score_hessian_kernel.c
 *
 * Wave 19 Experiment 1: Direct Nonlinear 4D Measurement of Route D's Two-Level
 * Soft-Pin Score-Hessian Coarse Dobrushin Ratio (4D SU(2) vs 4D U(1) vs 4D O(2)):
 *
 *   rho_1(V) \propto \int exp( b_0 \sum_p \tau(U_p) + \kappa \sum_e <V_e, B_e(U)> ) dU,
 *   \kappa = \alpha * b_0.
 *
 * Exact Riemannian Bakry-Emery / Otto-Reznikoff Score-Hessian blocks of S_eff(V) = -log rho_1(V):
 *   H_{ee}(V) = (c_Ric(G) + \kappa E_{U|V}[<V_e, B_e>]) I_d - \kappa^2 Cov_{U|V}(B_e^\perp, B_e^\perp)
 *   H_{ef}(V) = -\kappa^2 Cov_{U|V}(B_e^\perp, B_f^\perp)   (e != f)
 * where c_Ric(SU(2) = S^3) = 2 (d = 3), c_Ric(U(1) = S^1) = 0 (d = 1), c_Ric(O(2)) = 0 (d = 1).
 *
 * Supports:
 *   - group_id = 0 (SU(2)), 1 (O(2)), 2 (U(1))
 *   - block_mode = 0 (straight-2 on 4^4 -> 2^4 AND 6^4 -> 3^4; exact heatbath + OR)
 *   - block_mode = 1 (polar-projected canonical 79-path sym27 on 4^4 -> 2^4; exact incremental MH)
 *   - bg_mode = 0 (V = I flat), 1 (V = Savvidy uniform (1,2) flux), 2 (V ~ rho_1 exact equilibrium)
 *
 * Noise-bias control:
 *   Runs 2 independent halves (chains 0..n/2-1 vs n/2..n-1) in Python/threads, outputting full
 *   per-pair covariance matrices Sigma_{ef} (averaged over all L_c^4 translations for V = I,
 *   or evaluated for all coarse links e at general V), enabling exact unbiased split-vector
 *   operator-norm sums alongside exact 18-plaquette-neighbor sums and raw plugin bounds.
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
    uint64_t x = seed ^ 0x517cc1b727220a95ULL;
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

/* ======================= Group Algebra ======================= */
typedef struct { double a0, a1, a2, a3; } su2_t;
typedef struct { int s; double th; } o2_t;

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

static inline su2_t su2_polar(su2_t a) {
    double n = su2_norm(a);
    if (n > 1e-14) return su2_scale(a, 1.0 / n);
    return (su2_t){1.0, 0.0, 0.0, 0.0};
}

/* O(2) = U(1) \rtimes Z_2: U = C^s R_th */
static inline o2_t o2_mul(o2_t a, o2_t b) {
    return (o2_t){ a.s ^ b.s, wrap_pi((b.s ? -a.th : a.th) + b.th) };
}
static inline o2_t o2_inv(o2_t a) { return (o2_t){ a.s, a.s ? a.th : -a.th }; }
static inline double o2_re(o2_t a) { return (a.s == 0) ? cos(a.th) : 0.0; }

/* Convert o2_t into 4-component matrix basis (even: a0,a1; odd: b0,b1) */
static inline void o2_to_mat4(o2_t u, double m[4]) {
    if (u.s == 0) {
        m[0] = cos(u.th); m[1] = sin(u.th); m[2] = 0.0; m[3] = 0.0;
    } else {
        m[0] = 0.0; m[1] = 0.0; m[2] = cos(u.th); m[3] = sin(u.th);
    }
}

static inline o2_t o2_polar_mat4(const double m[4]) {
    double rp2 = m[0]*m[0] + m[1]*m[1];
    double rm2 = m[2]*m[2] + m[3]*m[3];
    if (rp2 >= rm2) {
        if (rp2 > 1e-28) return (o2_t){0, atan2(m[1], m[0])};
        return (o2_t){0, 0.0};
    } else {
        return (o2_t){1, atan2(m[3], m[2])};
    }
}

/* Exact safe samplers (including Wave 18 small-kappa Best-Fisher NaN fix!) */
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
    /* P(s=0, th) \propto exp(H[0] cos th + H[1] sin th)
       P(s=1, th) \propto exp(H[2] cos th + H[3] sin th) */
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

static su2_t su2_random_step(rng_t *r, double eps) {
    double v1 = rng_normal(r), v2 = rng_normal(r), v3 = rng_normal(r);
    double vn = sqrt(v1*v1 + v2*v2 + v3*v3);
    if (vn < 1e-15) return (su2_t){1.0, 0.0, 0.0, 0.0};
    double ang = eps * (2.0 * rng_u01(r) - 1.0);
    double ca = cos(ang), sa = sin(ang) / vn;
    return (su2_t){ca, sa*v1, sa*v2, sa*v3};
}

/* ======================= Periodic 4D Lattice ======================= */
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

/* ======================= Canonical 79-path sym27 Stencil ======================= */
typedef struct { int len; int ax[8]; int sg[8]; double w; } sym27_path_t;
static sym27_path_t g_sym27[4][79];
static int g_sym27_ready = 0;

static void init_sym27_binomial(void) {
    if (g_sym27_ready) return;
    static const int perms[6][3] = {
        {0,1,2},{0,2,1},{1,0,2},{1,2,0},{2,0,1},{2,1,0}
    };
    static const int p_idx_h2[2] = {0, 2};
    for (int mu = 0; mu < 4; mu++) {
        int tr[3], ti = 0;
        for (int a = 0; a < 4; a++) if (a != mu) tr[ti++] = a;
        int cnt = 0;
        for (int d0 = -1; d0 <= 1; d0++)
        for (int d1 = -1; d1 <= 1; d1++)
        for (int d2 = -1; d2 <= 1; d2++) {
            int ds[3] = {d0, d1, d2};
            double w_off = 1.0;
            int nz_ax[3], nz_sg[3], h = 0;
            for (int k = 0; k < 3; k++) {
                w_off *= (ds[k] == 0) ? 0.5 : 0.25;
                if (ds[k] != 0) { nz_ax[h] = tr[k]; nz_sg[h] = ds[k]; h++; }
            }
            int nperm = (h == 0) ? 1 : ((h == 1) ? 1 : ((h == 2) ? 2 : 6));
            double w = w_off / (double)nperm;
            for (int pi = 0; pi < nperm; pi++) {
                int pp = (h == 2) ? p_idx_h2[pi] : pi;
                sym27_path_t *p = &g_sym27[mu][cnt++];
                p->w = w;
                int L = 0;
                for (int k = 0; k < h; k++) { p->ax[L] = nz_ax[perms[pp][k]]; p->sg[L] = nz_sg[perms[pp][k]]; L++; }
                p->ax[L] = mu; p->sg[L] = 1; L++;
                p->ax[L] = mu; p->sg[L] = 1; L++;
                for (int k = h - 1; k >= 0; k--) { p->ax[L] = nz_ax[perms[pp][k]]; p->sg[L] = -nz_sg[perms[pp][k]]; L++; }
                p->len = L;
            }
        }
    }
    g_sym27_ready = 1;
}

/* Precomputed fine-link -> coarse-link incidence table for fast sym27 incremental updates */
typedef struct {
    int n_fine_links;
    int n_coarse_links;
    int *coarse_list_off;  /* size n_fine_links + 1 */
    int *coarse_list_e;    /* distinct coarse links e touched by fine link u */
    int *ce_start_site;    /* fine starting site 2*X for coarse link e */
    int *ce_mu;            /* direction mu of coarse link e */
} sym27_inc_t;

static void build_sym27_inc(const lat_t *flat, const lat_t *clat, sym27_inc_t *inc) {
    init_sym27_binomial();
    int Nf = 4 * flat->V;
    int Nc = 4 * clat->V;
    inc->n_fine_links = Nf;
    inc->n_coarse_links = Nc;
    inc->ce_start_site = (int *)malloc((size_t)Nc * sizeof(int));
    inc->ce_mu = (int *)malloc((size_t)Nc * sizeof(int));

    unsigned char *touch = (unsigned char *)calloc((size_t)Nf * (size_t)Nc, 1);
    for (int X = 0; X < clat->V; X++) {
        int fx0 = 2 * clat->coords[4*X + 0];
        int fx1 = 2 * clat->coords[4*X + 1];
        int fx2 = 2 * clat->coords[4*X + 2];
        int fx3 = 2 * clat->coords[4*X + 3];
        int x_start = l_idx(flat->L, fx0, fx1, fx2, fx3);
        for (int mu = 0; mu < 4; mu++) {
            int e = 4 * X + mu;
            inc->ce_start_site[e] = x_start;
            inc->ce_mu[e] = mu;
            for (int pi = 0; pi < 79; pi++) {
                const sym27_path_t *p = &g_sym27[mu][pi];
                int cur = x_start;
                for (int s = 0; s < p->len; s++) {
                    int ax = p->ax[s], sg = p->sg[s];
                    int u_idx;
                    if (sg > 0) {
                        u_idx = 4 * cur + ax;
                        cur = flat->up[4 * cur + ax];
                    } else {
                        cur = flat->dn[4 * cur + ax];
                        u_idx = 4 * cur + ax;
                    }
                    touch[(size_t)u_idx * (size_t)Nc + (size_t)e] = 1;
                }
            }
        }
    }
    inc->coarse_list_off = (int *)malloc((size_t)(Nf + 1) * sizeof(int));
    int tot = 0;
    for (int u = 0; u < Nf; u++) {
        inc->coarse_list_off[u] = tot;
        for (int e = 0; e < Nc; e++) {
            if (touch[(size_t)u * (size_t)Nc + (size_t)e]) tot++;
        }
    }
    inc->coarse_list_off[Nf] = tot;
    inc->coarse_list_e = (int *)malloc((size_t)tot * sizeof(int));
    int pos = 0;
    for (int u = 0; u < Nf; u++) {
        for (int e = 0; e < Nc; e++) {
            if (touch[(size_t)u * (size_t)Nc + (size_t)e]) {
                inc->coarse_list_e[pos++] = e;
            }
        }
    }
    free(touch);
}

static void free_sym27_inc(sym27_inc_t *inc) {
    free(inc->coarse_list_off);
    free(inc->coarse_list_e);
    free(inc->ce_start_site);
    free(inc->ce_mu);
}

/* ======================= Exact Coarse Block Evaluations B_e(U) ======================= */
static inline su2_t eval_B_su2_str2(const lat_t *flat, const su2_t *U, int x_start, int mu) {
    int x1 = flat->up[4 * x_start + mu];
    return su2_mul(U[4 * x_start + mu], U[4 * x1 + mu]);
}

static inline double eval_B_u1_str2(const lat_t *flat, const double *th, int x_start, int mu) {
    int x1 = flat->up[4 * x_start + mu];
    return wrap_pi(th[4 * x_start + mu] + th[4 * x1 + mu]);
}

static inline o2_t eval_B_o2_str2(const lat_t *flat, const o2_t *U, int x_start, int mu) {
    int x1 = flat->up[4 * x_start + mu];
    return o2_mul(U[4 * x_start + mu], U[4 * x1 + mu]);
}

static su2_t eval_A_su2_sym27(const lat_t *flat, const su2_t *U, int x_start, int mu) {
    su2_t acc = {0.0, 0.0, 0.0, 0.0};
    for (int pi = 0; pi < 79; pi++) {
        const sym27_path_t *p = &g_sym27[mu][pi];
        int cur = x_start;
        su2_t prod = {1.0, 0.0, 0.0, 0.0};
        for (int s = 0; s < p->len; s++) {
            int ax = p->ax[s], sg = p->sg[s];
            if (sg > 0) {
                prod = su2_mul(prod, U[4 * cur + ax]);
                cur = flat->up[4 * cur + ax];
            } else {
                cur = flat->dn[4 * cur + ax];
                prod = su2_mul_dag(prod, U[4 * cur + ax]);
            }
        }
        acc = su2_add(acc, su2_scale(prod, p->w));
    }
    return acc;
}

static void eval_A_u1_sym27(const lat_t *flat, const double *th, int x_start, int mu, double out[2]) {
    double re = 0.0, im = 0.0;
    for (int pi = 0; pi < 79; pi++) {
        const sym27_path_t *p = &g_sym27[mu][pi];
        int cur = x_start;
        double ang = 0.0;
        for (int s = 0; s < p->len; s++) {
            int ax = p->ax[s], sg = p->sg[s];
            if (sg > 0) {
                ang += th[4 * cur + ax];
                cur = flat->up[4 * cur + ax];
            } else {
                cur = flat->dn[4 * cur + ax];
                ang -= th[4 * cur + ax];
            }
        }
        re += p->w * cos(ang);
        im += p->w * sin(ang);
    }
    out[0] = re; out[1] = im;
}

static void eval_A_o2_sym27(const lat_t *flat, const o2_t *U, int x_start, int mu, double out[4]) {
    out[0] = out[1] = out[2] = out[3] = 0.0;
    for (int pi = 0; pi < 79; pi++) {
        const sym27_path_t *p = &g_sym27[mu][pi];
        int cur = x_start;
        o2_t prod = {0, 0.0};
        for (int s = 0; s < p->len; s++) {
            int ax = p->ax[s], sg = p->sg[s];
            if (sg > 0) {
                prod = o2_mul(prod, U[4 * cur + ax]);
                cur = flat->up[4 * cur + ax];
            } else {
                cur = flat->dn[4 * cur + ax];
                prod = o2_mul(prod, o2_inv(U[4 * cur + ax]));
            }
        }
        double m[4];
        o2_to_mat4(prod, m);
        for (int k = 0; k < 4; k++) out[k] += p->w * m[k];
    }
}

/* ======================= Wilson Plaquettes & Staples ======================= */
static inline su2_t su2_plaq_staple(const lat_t *lat, const su2_t *U, int x, int mu) {
    /* Returns H such that sum_{p ni (x,mu)} Re(U_{x,mu} * H_p) = <U_{x,mu}, H^dag>
       Specifically, U_p = U_{x,mu} * W_p  =>  Re Tr(U_p)/2 = su2_dot(U_{x,mu}, W_p^dag). */
    su2_t H = {0, 0, 0, 0};
    int xpm = lat->up[4*x + mu];
    for (int nu = 0; nu < 4; nu++) {
        if (nu == mu) continue;
        int xpn = lat->up[4*x + nu];
        /* Forward plaquette: U(x,mu) * U(x+mu,nu) * U(x+nu,mu)^dag * U(x,nu)^dag */
        su2_t Wf = su2_mul_dag(su2_mul_dag(U[4*xpm + nu], U[4*xpn + mu]), U[4*x + nu]);
        /* Backward plaquette: U(x,mu) * U(x+mu-nu,nu)^dag * U(x-nu,mu)^dag * U(x-nu,nu) */
        int xmn = lat->dn[4*x + nu];
        int xpmmn = lat->dn[4*xpm + nu];
        su2_t Wb = su2_mul(su2_mul_dag(su2_dag(U[4*xpmmn + nu]), U[4*xmn + mu]), U[4*xmn + nu]);
        H = su2_add(H, su2_add(su2_dag(Wf), su2_dag(Wb)));
    }
    return H;
}

static inline void u1_plaq_staple(const lat_t *lat, const double *th, int x, int mu, double *Hc, double *Hs) {
    /* sum cos(th_{x,mu} + alpha_p) = Hc cos(th) + Hs sin(th) where Hc = sum cos(alpha_p), Hs = -sum sin(alpha_p) */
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
    /* Returns H[0..3] such that sum_p Re(U_{x,mu} * W_p) =
         (u.s==0) ? (H[0]*cos(u.th) + H[1]*sin(u.th)) : (H[2]*cos(u.th) + H[3]*sin(u.th)). */
    H[0] = H[1] = H[2] = H[3] = 0.0;
    int xpm = lat->up[4*x + mu];
    for (int nu = 0; nu < 4; nu++) {
        if (nu == mu) continue;
        int xpn = lat->up[4*x + nu];
        o2_t Wf = o2_mul(o2_mul(U[4*xpm + nu], o2_inv(U[4*xpn + mu])), o2_inv(U[4*x + nu]));
        int xmn = lat->dn[4*x + nu];
        int xpmmn = lat->dn[4*xpm + nu];
        o2_t Wb = o2_mul(o2_mul(o2_inv(U[4*xpmmn + nu]), o2_inv(U[4*xmn + mu])), U[4*xmn + nu]);
        o2_t Ws[2] = {Wf, Wb};
        for (int k = 0; k < 2; k++) {
            /* U * W has s = u.s ^ W.s. Re(U*W) != 0 iff u.s == W.s.
               If u.s == 0, W.s == 0: angle = u.th + W.th -> cos(u.th) cos(W.th) - sin(u.th) sin(W.th)
               If u.s == 1, W.s == 1: angle = -u.th + W.th -> cos(u.th) cos(W.th) + sin(u.th) sin(W.th) */
            if (Ws[k].s == 0) {
                H[0] += cos(Ws[k].th);
                H[1] -= sin(Ws[k].th);
            } else {
                H[2] += cos(Ws[k].th);
                H[3] += sin(Ws[k].th);
            }
        }
    }
}

/* ======================= Coarse Background Builders ======================= */
static void build_bg_su2(const lat_t *clat, su2_t *V, int bg_mode, double phi0) {
    int Nc = 4 * clat->V;
    for (int e = 0; e < Nc; e++) V[e] = (su2_t){1.0, 0.0, 0.0, 0.0};
    if (bg_mode == 1) {
        /* Uniform Savvidy magnetic flux phi0 in (1,2) plane, exact periodic on L_c^4 */
        int Lc = clat->L;
        for (int X = 0; X < clat->V; X++) {
            int x1 = clat->coords[4*X + 1];
            int x2 = clat->coords[4*X + 2];
            double a2 = phi0 * (double)x1;
            V[4*X + 2] = (su2_t){cos(a2), 0.0, 0.0, sin(a2)};
            if (x1 == Lc - 1) {
                double a1 = -(double)Lc * phi0 * (double)x2;
                V[4*X + 1] = (su2_t){cos(a1), 0.0, 0.0, sin(a1)};
            }
        }
    }
}

static void build_bg_u1(const lat_t *clat, double *V, int bg_mode, double phi0) {
    int Nc = 4 * clat->V;
    for (int e = 0; e < Nc; e++) V[e] = 0.0;
    if (bg_mode == 1) {
        int Lc = clat->L;
        for (int X = 0; X < clat->V; X++) {
            int x1 = clat->coords[4*X + 1];
            int x2 = clat->coords[4*X + 2];
            V[4*X + 2] = wrap_pi(phi0 * (double)x1);
            if (x1 == Lc - 1) {
                V[4*X + 1] = wrap_pi(-(double)Lc * phi0 * (double)x2);
            }
        }
    }
}

static void build_bg_o2(const lat_t *clat, o2_t *V, int bg_mode, double phi0) {
    int Nc = 4 * clat->V;
    for (int e = 0; e < Nc; e++) V[e] = (o2_t){0, 0.0};
    if (bg_mode == 1) {
        int Lc = clat->L;
        for (int X = 0; X < clat->V; X++) {
            int x1 = clat->coords[4*X + 1];
            int x2 = clat->coords[4*X + 2];
            V[4*X + 2] = (o2_t){0, wrap_pi(phi0 * (double)x1)};
            if (x1 == Lc - 1) {
                V[4*X + 1] = (o2_t){0, wrap_pi(-(double)Lc * phi0 * (double)x2)};
            }
        }
    }
}

/* ======================= Exact Fine Conditional Sweeps U | V ======================= */
/* Build straight-2 lookup: for each fine link u, pin_e[u] = coarse link e (-1 if none),
   pin_pos[u] = 0 (first link of pair) or 1 (second link of pair), pin_partner[u] = other fine link. */
typedef struct {
    int *pin_e;
    int *pin_pos;
    int *pin_partner;
    int *ce_start;
} str2_map_t;

static void build_str2_map(const lat_t *flat, const lat_t *clat, str2_map_t *m) {
    int Nf = 4 * flat->V;
    int Nc = 4 * clat->V;
    m->pin_e = (int *)malloc((size_t)Nf * sizeof(int));
    m->pin_pos = (int *)malloc((size_t)Nf * sizeof(int));
    m->pin_partner = (int *)malloc((size_t)Nf * sizeof(int));
    m->ce_start = (int *)malloc((size_t)Nc * sizeof(int));
    for (int u = 0; u < Nf; u++) { m->pin_e[u] = -1; m->pin_pos[u] = -1; m->pin_partner[u] = -1; }
    for (int X = 0; X < clat->V; X++) {
        int x0 = l_idx(flat->L, 2*clat->coords[4*X+0], 2*clat->coords[4*X+1],
                       2*clat->coords[4*X+2], 2*clat->coords[4*X+3]);
        for (int mu = 0; mu < 4; mu++) {
            int e = 4 * X + mu;
            int x1 = flat->up[4 * x0 + mu];
            int u0 = 4 * x0 + mu;
            int u1 = 4 * x1 + mu;
            m->ce_start[e] = x0;
            m->pin_e[u0] = e; m->pin_pos[u0] = 0; m->pin_partner[u0] = u1;
            m->pin_e[u1] = e; m->pin_pos[u1] = 1; m->pin_partner[u1] = u0;
        }
    }
}

static void free_str2_map(str2_map_t *m) {
    free(m->pin_e); free(m->pin_pos); free(m->pin_partner); free(m->ce_start);
}

/* ---- straight-2 EXACT Heatbath + Overrelaxation sweeps ---- */
static void sweep_su2_str2(const lat_t *flat, const str2_map_t *sm,
                           su2_t *U, const su2_t *V, double b0, double kappa,
                           int do_or, rng_t *rng) {
    for (int p = 0; p < 2; p++)
    for (int mu = 0; mu < 4; mu++)
    for (int x = 0; x < flat->V; x++) {
        if (flat->par[x] != p) continue;
        int u = 4 * x + mu;
        su2_t H = su2_scale(su2_plaq_staple(flat, U, x, mu), b0);
        int e = sm->pin_e[u];
        if (e >= 0 && kappa > 0.0) {
            su2_t pin_st;
            if (sm->pin_pos[u] == 0) {
                /* <V_e, U_0 U_1> = <V_e U_1^dag, U_0> */
                pin_st = su2_mul_dag(V[e], U[sm->pin_partner[u]]);
            } else {
                /* <V_e, U_0 U_1> = <U_0^dag V_e, U_1> */
                pin_st = su2_dag_mul(U[sm->pin_partner[u]], V[e]);
            }
            H = su2_add(H, su2_scale(pin_st, kappa));
        }
        double nrm = su2_norm(H);
        if (do_or) {
            if (nrm > 1e-12) {
                su2_t Hhat = su2_scale(H, 1.0 / nrm);
                /* Exact reflection on S^3 preserving <U, Hhat>: U' = 2 <U, Hhat> Hhat - U */
                double d = su2_dot(U[u], Hhat);
                U[u] = su2_sub(su2_scale(Hhat, 2.0 * d), U[u]);
                double un = su2_norm(U[u]);
                if (un > 1e-12) U[u] = su2_scale(U[u], 1.0 / un);
            }
        } else {
            su2_t X = su2_sample_hb(rng, nrm);
            if (nrm > 1e-12) U[u] = su2_mul(X, su2_scale(H, 1.0 / nrm));
            else U[u] = X;
        }
    }
}

static void sweep_u1_str2(const lat_t *flat, const str2_map_t *sm,
                          double *th, const double *V, double b0, double kappa,
                          int do_or, rng_t *rng) {
    for (int p = 0; p < 2; p++)
    for (int mu = 0; mu < 4; mu++)
    for (int x = 0; x < flat->V; x++) {
        if (flat->par[x] != p) continue;
        int u = 4 * x + mu;
        double Hc, Hs;
        u1_plaq_staple(flat, th, x, mu, &Hc, &Hs);
        Hc *= b0; Hs *= b0;
        int e = sm->pin_e[u];
        if (e >= 0 && kappa > 0.0) {
            /* kappa cos(th_u + th_partner - V_e) = kappa cos(th_u - (V_e - th_partner)) */
            double target = V[e] - th[sm->pin_partner[u]];
            Hc += kappa * cos(target);
            Hs += kappa * sin(target);
        }
        double kap = sqrt(Hc*Hc + Hs*Hs);
        double phi0 = (kap > 1e-14) ? atan2(Hs, Hc) : 0.0;
        if (do_or) {
            if (kap > 1e-14) th[u] = wrap_pi(2.0 * phi0 - th[u]);
        } else {
            th[u] = wrap_pi(phi0 + sample_vonmises(rng, kap));
        }
    }
}

static void sweep_o2_str2(const lat_t *flat, const str2_map_t *sm,
                          o2_t *U, const o2_t *V, double b0, double kappa,
                          rng_t *rng) {
    for (int p = 0; p < 2; p++)
    for (int mu = 0; mu < 4; mu++)
    for (int x = 0; x < flat->V; x++) {
        if (flat->par[x] != p) continue;
        int u = 4 * x + mu;
        double H[4];
        o2_plaq_staple(flat, U, x, mu, H);
        for (int k = 0; k < 4; k++) H[k] *= b0;
        int e = sm->pin_e[u];
        if (e >= 0 && kappa > 0.0) {
            /* Pin term: kappa * Re(V_e^{-1} U_0 U_1)
               If pos==0: Re(U_0 * (U_1 V_e^{-1})) -> W = o2_mul(U_1, o2_inv(V_e)), need U_0*W even
               Wait: Re(V_e^{-1} U_0 U_1) = Re(U_0 (U_1 V_e^{-1})) by cyclicity of trace!
               If pos==1: Re(U_1 * (V_e^{-1} U_0)) -> W = o2_mul(o2_inv(V_e), U_0). */
            o2_t W;
            if (sm->pin_pos[u] == 0) W = o2_mul(U[sm->pin_partner[u]], o2_inv(V[e]));
            else W = o2_mul(o2_inv(V[e]), U[sm->pin_partner[u]]);
            if (W.s == 0) {
                H[0] += kappa * cos(W.th);
                H[1] -= kappa * sin(W.th);
            } else {
                H[2] += kappa * cos(W.th);
                H[3] += kappa * sin(W.th);
            }
        }
        U[u] = o2_sample_from_vec(rng, H);
    }
}

/* ---- polar sym27 EXACT Multi-Hit Metropolis sweeps (on 4^4 -> 2^4) ---- */
static double sweep_su2_sym27_mh(const lat_t *flat, const sym27_inc_t *inc,
                                 su2_t *U, const su2_t *V,
                                 double b0, double kappa, double eps, int n_hits,
                                 rng_t *rng) {
    int Nf = 4 * flat->V;
    int Nc = inc->n_coarse_links;
    /* Maintain cached polar pin energy per coarse link */
    double *pin_en = (double *)malloc((size_t)Nc * sizeof(double));
    for (int e = 0; e < Nc; e++) {
        su2_t A = eval_A_su2_sym27(flat, U, inc->ce_start_site[e], inc->ce_mu[e]);
        pin_en[e] = su2_dot(V[e], su2_polar(A));
    }
    long acc = 0, tot = 0;
    for (int u = 0; u < Nf; u++) {
        int x = u >> 2, mu = u & 3;
        su2_t H = su2_scale(su2_plaq_staple(flat, U, x, mu), b0);
        int off0 = inc->coarse_list_off[u], off1 = inc->coarse_list_off[u + 1];
        for (int h = 0; h < n_hits; h++) {
            su2_t oldU = U[u];
            su2_t newU = su2_mul(su2_random_step(rng, eps), oldU);
            double un = su2_norm(newU);
            newU = su2_scale(newU, 1.0 / un);
            double dS = su2_dot(su2_sub(newU, oldU), H);
            U[u] = newU;
            double dPin = 0.0;
            /* Temporary storage for updated pin energies (max 64 coarse links on 2^4) */
            double new_pen[64];
            int k = 0;
            if (kappa > 0.0) {
                for (int idx = off0; idx < off1; idx++) {
                    int e = inc->coarse_list_e[idx];
                    su2_t A = eval_A_su2_sym27(flat, U, inc->ce_start_site[e], inc->ce_mu[e]);
                    double pe = su2_dot(V[e], su2_polar(A));
                    new_pen[k++] = pe;
                    dPin += pe - pin_en[e];
                }
            }
            dS += kappa * dPin;
            tot++;
            if (dS >= 0.0 || rng_u01(rng) < exp(dS)) {
                acc++;
                if (kappa > 0.0) {
                    k = 0;
                    for (int idx = off0; idx < off1; idx++) {
                        pin_en[inc->coarse_list_e[idx]] = new_pen[k++];
                    }
                }
            } else {
                U[u] = oldU;
            }
        }
    }
    free(pin_en);
    return (tot > 0) ? ((double)acc / (double)tot) : 0.0;
}

static double sweep_u1_sym27_mh(const lat_t *flat, const sym27_inc_t *inc,
                                double *th, const double *V,
                                double b0, double kappa, double eps, int n_hits,
                                rng_t *rng) {
    int Nf = 4 * flat->V;
    int Nc = inc->n_coarse_links;
    double *pin_en = (double *)malloc((size_t)Nc * sizeof(double));
    for (int e = 0; e < Nc; e++) {
        double A[2];
        eval_A_u1_sym27(flat, th, inc->ce_start_site[e], inc->ce_mu[e], A);
        double nrm = sqrt(A[0]*A[0] + A[1]*A[1]);
        double bth = (nrm > 1e-14) ? atan2(A[1], A[0]) : 0.0;
        pin_en[e] = cos(bth - V[e]);
    }
    long acc = 0, tot = 0;
    for (int u = 0; u < Nf; u++) {
        int x = u >> 2, mu = u & 3;
        double Hc, Hs;
        u1_plaq_staple(flat, th, x, mu, &Hc, &Hs);
        Hc *= b0; Hs *= b0;
        int off0 = inc->coarse_list_off[u], off1 = inc->coarse_list_off[u + 1];
        for (int h = 0; h < n_hits; h++) {
            double oldT = th[u];
            double newT = wrap_pi(oldT + eps * (2.0 * rng_u01(rng) - 1.0));
            double dS = (Hc * cos(newT) + Hs * sin(newT)) - (Hc * cos(oldT) + Hs * sin(oldT));
            th[u] = newT;
            double dPin = 0.0;
            double new_pen[64];
            int k = 0;
            if (kappa > 0.0) {
                for (int idx = off0; idx < off1; idx++) {
                    int e = inc->coarse_list_e[idx];
                    double A[2];
                    eval_A_u1_sym27(flat, th, inc->ce_start_site[e], inc->ce_mu[e], A);
                    double nrm = sqrt(A[0]*A[0] + A[1]*A[1]);
                    double bth = (nrm > 1e-14) ? atan2(A[1], A[0]) : 0.0;
                    double pe = cos(bth - V[e]);
                    new_pen[k++] = pe;
                    dPin += pe - pin_en[e];
                }
            }
            dS += kappa * dPin;
            tot++;
            if (dS >= 0.0 || rng_u01(rng) < exp(dS)) {
                acc++;
                if (kappa > 0.0) {
                    k = 0;
                    for (int idx = off0; idx < off1; idx++) {
                        pin_en[inc->coarse_list_e[idx]] = new_pen[k++];
                    }
                }
            } else {
                th[u] = oldT;
            }
        }
    }
    free(pin_en);
    return (tot > 0) ? ((double)acc / (double)tot) : 0.0;
}

static double sweep_o2_sym27_mh(const lat_t *flat, const sym27_inc_t *inc,
                                o2_t *U, const o2_t *V,
                                double b0, double kappa, double eps, int n_hits,
                                rng_t *rng) {
    int Nf = 4 * flat->V;
    int Nc = inc->n_coarse_links;
    double *pin_en = (double *)malloc((size_t)Nc * sizeof(double));
    for (int e = 0; e < Nc; e++) {
        double A[4];
        eval_A_o2_sym27(flat, U, inc->ce_start_site[e], inc->ce_mu[e], A);
        o2_t B = o2_polar_mat4(A);
        pin_en[e] = o2_re(o2_mul(o2_inv(V[e]), B));
    }
    long acc = 0, tot = 0;
    for (int u = 0; u < Nf; u++) {
        int x = u >> 2, mu = u & 3;
        double H[4];
        o2_plaq_staple(flat, U, x, mu, H);
        for (int k = 0; k < 4; k++) H[k] *= b0;
        int off0 = inc->coarse_list_off[u], off1 = inc->coarse_list_off[u + 1];
        for (int h = 0; h < n_hits; h++) {
            o2_t oldU = U[u];
            o2_t newU;
            /* Symmetric proposal: with prob 0.25 flip parity s, else continuous shift */
            if (rng_u01(rng) < 0.25) {
                newU.s = oldU.s ^ 1;
                newU.th = wrap_pi(oldU.th + eps * (2.0 * rng_u01(rng) - 1.0));
            } else {
                newU.s = oldU.s;
                newU.th = wrap_pi(oldU.th + eps * (2.0 * rng_u01(rng) - 1.0));
            }
            double e_old = (oldU.s == 0) ? (H[0]*cos(oldU.th) + H[1]*sin(oldU.th))
                                         : (H[2]*cos(oldU.th) + H[3]*sin(oldU.th));
            double e_new = (newU.s == 0) ? (H[0]*cos(newU.th) + H[1]*sin(newU.th))
                                         : (H[2]*cos(newU.th) + H[3]*sin(newU.th));
            double dS = e_new - e_old;
            U[u] = newU;
            double dPin = 0.0;
            double new_pen[64];
            int k = 0;
            if (kappa > 0.0) {
                for (int idx = off0; idx < off1; idx++) {
                    int e = inc->coarse_list_e[idx];
                    double A[4];
                    eval_A_o2_sym27(flat, U, inc->ce_start_site[e], inc->ce_mu[e], A);
                    o2_t B = o2_polar_mat4(A);
                    double pe = o2_re(o2_mul(o2_inv(V[e]), B));
                    new_pen[k++] = pe;
                    dPin += pe - pin_en[e];
                }
            }
            dS += kappa * dPin;
            tot++;
            if (dS >= 0.0 || rng_u01(rng) < exp(dS)) {
                acc++;
                if (kappa > 0.0) {
                    k = 0;
                    for (int idx = off0; idx < off1; idx++) {
                        pin_en[inc->coarse_list_e[idx]] = new_pen[k++];
                    }
                }
            } else {
                U[u] = oldU;
            }
        }
    }
    free(pin_en);
    return (tot > 0) ? ((double)acc / (double)tot) : 0.0;
}

/* ======================= Exact Equilibrium V ~ rho_1 Sampler ======================= */
static void sample_eq_V_su2(const lat_t *flat, const lat_t *clat, int block_mode,
                            su2_t *V, double b0, double kappa, int n_therm, rng_t *rng) {
    int Nf = 4 * flat->V;
    su2_t *U = (su2_t *)malloc((size_t)Nf * sizeof(su2_t));
    for (int u = 0; u < Nf; u++) U[u] = (su2_t){1.0, 0.0, 0.0, 0.0};
    str2_map_t sm;
    build_str2_map(flat, clat, &sm);
    su2_t *dummyV = (su2_t *)calloc((size_t)(4 * clat->V), sizeof(su2_t));
    for (int t = 0; t < n_therm; t++) {
        sweep_su2_str2(flat, &sm, U, dummyV, b0, 0.0, 0, rng);
        sweep_su2_str2(flat, &sm, U, dummyV, b0, 0.0, 1, rng);
    }
    init_sym27_binomial();
    for (int X = 0; X < clat->V; X++) {
        int x0 = sm.ce_start[4*X];
        for (int mu = 0; mu < 4; mu++) {
            int e = 4 * X + mu;
            su2_t B = (block_mode == 0) ? eval_B_su2_str2(flat, U, x0, mu)
                                        : su2_polar(eval_A_su2_sym27(flat, U, x0, mu));
            su2_t Z = su2_sample_hb(rng, kappa);
            V[e] = su2_mul(Z, B);
        }
    }
    free(dummyV);
    free_str2_map(&sm);
    free(U);
}

static void sample_eq_V_u1(const lat_t *flat, const lat_t *clat, int block_mode,
                           double *V, double b0, double kappa, int n_therm, rng_t *rng) {
    int Nf = 4 * flat->V;
    double *th = (double *)calloc((size_t)Nf, sizeof(double));
    str2_map_t sm;
    build_str2_map(flat, clat, &sm);
    double *dummyV = (double *)calloc((size_t)(4 * clat->V), sizeof(double));
    for (int t = 0; t < n_therm; t++) {
        sweep_u1_str2(flat, &sm, th, dummyV, b0, 0.0, 0, rng);
        sweep_u1_str2(flat, &sm, th, dummyV, b0, 0.0, 1, rng);
    }
    init_sym27_binomial();
    for (int X = 0; X < clat->V; X++) {
        int x0 = sm.ce_start[4*X];
        for (int mu = 0; mu < 4; mu++) {
            int e = 4 * X + mu;
            double bth;
            if (block_mode == 0) {
                bth = eval_B_u1_str2(flat, th, x0, mu);
            } else {
                double A[2];
                eval_A_u1_sym27(flat, th, x0, mu, A);
                double nrm = sqrt(A[0]*A[0] + A[1]*A[1]);
                bth = (nrm > 1e-14) ? atan2(A[1], A[0]) : 0.0;
            }
            V[e] = wrap_pi(bth + sample_vonmises(rng, kappa));
        }
    }
    free(dummyV);
    free_str2_map(&sm);
    free(th);
}

static void sample_eq_V_o2(const lat_t *flat, const lat_t *clat, int block_mode,
                           o2_t *V, double b0, double kappa, int n_therm, rng_t *rng) {
    int Nf = 4 * flat->V;
    o2_t *U = (o2_t *)malloc((size_t)Nf * sizeof(o2_t));
    for (int u = 0; u < Nf; u++) U[u] = (o2_t){0, 0.0};
    str2_map_t sm;
    build_str2_map(flat, clat, &sm);
    o2_t *dummyV = (o2_t *)calloc((size_t)(4 * clat->V), sizeof(o2_t));
    for (int t = 0; t < n_therm; t++) {
        sweep_o2_str2(flat, &sm, U, dummyV, b0, 0.0, rng);
    }
    init_sym27_binomial();
    for (int X = 0; X < clat->V; X++) {
        int x0 = sm.ce_start[4*X];
        for (int mu = 0; mu < 4; mu++) {
            int e = 4 * X + mu;
            o2_t B;
            if (block_mode == 0) {
                B = eval_B_o2_str2(flat, U, x0, mu);
            } else {
                double A[4];
                eval_A_o2_sym27(flat, U, x0, mu, A);
                B = o2_polar_mat4(A);
            }
            double H[4] = {0.0, 0.0, 0.0, 0.0};
            if (B.s == 0) { H[0] = kappa * cos(B.th); H[1] = kappa * sin(B.th); }
            else          { H[2] = kappa * cos(B.th); H[3] = kappa * sin(B.th); }
            V[e] = o2_sample_from_vec(rng, H);
        }
    }
    free(dummyV);
    free_str2_map(&sm);
    free(U);
}

/* ======================= Exported Single-Chain Conditional Score-Hessian Runner ======================= */
/*
 * Runs ONE conditional MCMC chain U | V at fixed (group_id, L_f, block_mode, bg_mode, b0, alpha, V_seed, chain_seed).
 * Outputs:
 *   out_mean_dot[Nc]         : E_{U|V}[ <V_e, B_e(U)> ] for each coarse link e
 *   out_mean_t[Nc * d]       : E_{U|V}[ B_e^\perp ]
 *   out_cov_flat[Nc*d * Nc*d]: Sample covariance Cov_{U|V}(B_e^\perp, B_f^\perp) (WITHOUT kappa^2!)
 *                              NOTE: For L_f = 6 (Nc = 324, d = 3 => 972), we compute the FULL
 *                              rows for a probe subset OR full matrix when out_full_rows == Nc,
 *                              or rows for e in [0, n_probe) when n_probe < Nc!
 *   out_meta[6]              : [mean_plaq_fine, mean_norm_A, acc_rate, lag1_B_auto, Sav_plaq12_err, Sav_other_err]
 */
void run_score_hessian_chain(
    int group_id,       /* 0 = SU(2), 1 = O(2), 2 = U(1) */
    int L_f,            /* 4 or 6 */
    int block_mode,     /* 0 = straight-2, 1 = polar sym27 */
    int bg_mode,        /* 0 = V=I, 1 = Savvidy, 2 = eq V ~ rho_1 */
    double b0,
    double alpha,
    int n_therm,
    int n_meas,
    int n_skip,
    int n_probe,        /* number of reference coarse links e = 0..n_probe-1 to compute full row Cov(e, f) */
    uint64_t bg_seed,
    uint64_t chain_seed,
    double *out_mean_dot,   /* length Nc */
    double *out_mean_t,     /* length Nc * d */
    double *out_cov_rows,   /* length n_probe * d * Nc * d */
    double *out_meta        /* length 6 */
) {
    int L_c = L_f / 2;
    lat_t flat, clat;
    lat_init(&flat, L_f);
    lat_init(&clat, L_c);
    int Nf = 4 * flat.V;
    int Nc = 4 * clat.V;
    int d = (group_id == 0) ? 3 : 1;
    double kappa = alpha * b0;
    double phi0 = (L_c == 2) ? (0.5 * M_PI) : (4.0 * M_PI / 9.0);

    str2_map_t sm;
    build_str2_map(&flat, &clat, &sm);
    sym27_inc_t inc;
    int use_sym27 = (block_mode == 1);
    if (use_sym27) build_sym27_inc(&flat, &clat, &inc);

    rng_t bg_rng, rng;
    rng_init(&bg_rng, bg_seed);
    rng_init(&rng, chain_seed);

    /* Allocate & build coarse background V */
    su2_t *V_su2 = NULL;
    double *V_u1 = NULL;
    o2_t *V_o2 = NULL;
    double sav_err12 = 0.0, sav_erroth = 0.0;

    if (group_id == 0) {
        V_su2 = (su2_t *)malloc((size_t)Nc * sizeof(su2_t));
        if (bg_mode == 2) sample_eq_V_su2(&flat, &clat, block_mode, V_su2, b0, kappa, 200, &bg_rng);
        else build_bg_su2(&clat, V_su2, bg_mode, phi0);
        if (bg_mode == 1) {
            double target = cos(phi0);
            for (int X = 0; X < clat.V; X++)
            for (int mu = 0; mu < 4; mu++)
            for (int nu = mu + 1; nu < 4; nu++) {
                int Xpm = clat.up[4*X + mu], Xpn = clat.up[4*X + nu];
                su2_t P = su2_mul_dag(su2_mul_dag(su2_mul(V_su2[4*X+mu], V_su2[4*Xpm+nu]),
                                                  V_su2[4*Xpn+mu]), V_su2[4*X+nu]);
                double err = fabs(P.a0 - ((mu == 1 && nu == 2) ? target : 1.0));
                if (mu == 1 && nu == 2) { if (err > sav_err12) sav_err12 = err; }
                else { if (err > sav_erroth) sav_erroth = err; }
            }
        }
    } else if (group_id == 2) {
        V_u1 = (double *)malloc((size_t)Nc * sizeof(double));
        if (bg_mode == 2) sample_eq_V_u1(&flat, &clat, block_mode, V_u1, b0, kappa, 200, &bg_rng);
        else build_bg_u1(&clat, V_u1, bg_mode, phi0);
        if (bg_mode == 1) {
            double target = cos(phi0);
            for (int X = 0; X < clat.V; X++)
            for (int mu = 0; mu < 4; mu++)
            for (int nu = mu + 1; nu < 4; nu++) {
                int Xpm = clat.up[4*X + mu], Xpn = clat.up[4*X + nu];
                double ang = V_u1[4*X+mu] + V_u1[4*Xpm+nu] - V_u1[4*Xpn+mu] - V_u1[4*X+nu];
                double err = fabs(cos(ang) - ((mu == 1 && nu == 2) ? target : 1.0));
                if (mu == 1 && nu == 2) { if (err > sav_err12) sav_err12 = err; }
                else { if (err > sav_erroth) sav_erroth = err; }
            }
        }
    } else {
        V_o2 = (o2_t *)malloc((size_t)Nc * sizeof(o2_t));
        if (bg_mode == 2) sample_eq_V_o2(&flat, &clat, block_mode, V_o2, b0, kappa, 200, &bg_rng);
        else build_bg_o2(&clat, V_o2, bg_mode, phi0);
        if (bg_mode == 1) {
            double target = cos(phi0);
            for (int X = 0; X < clat.V; X++)
            for (int mu = 0; mu < 4; mu++)
            for (int nu = mu + 1; nu < 4; nu++) {
                int Xpm = clat.up[4*X + mu], Xpn = clat.up[4*X + nu];
                o2_t P = o2_mul(o2_mul(V_o2[4*X+mu], V_o2[4*Xpm+nu]),
                                o2_mul(o2_inv(V_o2[4*Xpn+mu]), o2_inv(V_o2[4*X+nu])));
                double err = fabs(o2_re(P) - ((mu == 1 && nu == 2) ? target : 1.0));
                if (mu == 1 && nu == 2) { if (err > sav_err12) sav_err12 = err; }
                else { if (err > sav_erroth) sav_erroth = err; }
            }
        }
    }

    /* Initialize fine lattice U (cold aligned with V along coarse grid to avoid trapping) */
    su2_t *U_su2 = NULL;
    double *U_u1 = NULL;
    o2_t *U_o2 = NULL;
    if (group_id == 0) {
        U_su2 = (su2_t *)malloc((size_t)Nf * sizeof(su2_t));
        for (int u = 0; u < Nf; u++) U_su2[u] = (su2_t){1.0, 0.0, 0.0, 0.0};
        for (int e = 0; e < Nc; e++) {
            int x0 = sm.ce_start[e];
            int mu = e & 3;
            U_su2[4 * x0 + mu] = V_su2[e];
        }
    } else if (group_id == 2) {
        U_u1 = (double *)calloc((size_t)Nf, sizeof(double));
        for (int e = 0; e < Nc; e++) {
            int x0 = sm.ce_start[e];
            int mu = e & 3;
            U_u1[4 * x0 + mu] = V_u1[e];
        }
    } else {
        U_o2 = (o2_t *)malloc((size_t)Nf * sizeof(o2_t));
        for (int u = 0; u < Nf; u++) U_o2[u] = (o2_t){0, 0.0};
        for (int e = 0; e < Nc; e++) {
            int x0 = sm.ce_start[e];
            int mu = e & 3;
            U_o2[4 * x0 + mu] = V_o2[e];
        }
    }

    /* Auto-tune MH step size eps for polar sym27 during first half of thermalization */
    double eps = 0.6;
    if (use_sym27) {
        double scale = 1.0 / sqrt(1.0 + 0.5 * b0 + 0.15 * kappa);
        eps = fmin(2.5, fmax(0.08, 2.2 * scale));
    }

    double acc_sum = 0.0;
    int acc_cnt = 0;
    for (int t = 0; t < n_therm; t++) {
        if (!use_sym27) {
            if (group_id == 0) {
                sweep_su2_str2(&flat, &sm, U_su2, V_su2, b0, kappa, 0, &rng);
                sweep_su2_str2(&flat, &sm, U_su2, V_su2, b0, kappa, 1, &rng);
            } else if (group_id == 2) {
                sweep_u1_str2(&flat, &sm, U_u1, V_u1, b0, kappa, 0, &rng);
                sweep_u1_str2(&flat, &sm, U_u1, V_u1, b0, kappa, 1, &rng);
            } else {
                sweep_o2_str2(&flat, &sm, U_o2, V_o2, b0, kappa, &rng);
            }
        } else {
            double ar = 0.0;
            if (group_id == 0) ar = sweep_su2_sym27_mh(&flat, &inc, U_su2, V_su2, b0, kappa, eps, 3, &rng);
            else if (group_id == 2) ar = sweep_u1_sym27_mh(&flat, &inc, U_u1, V_u1, b0, kappa, eps, 3, &rng);
            else ar = sweep_o2_sym27_mh(&flat, &inc, U_o2, V_o2, b0, kappa, eps, 3, &rng);
            if (t < n_therm / 2) {
                if (ar > 0.55) eps = fmin(M_PI, eps * 1.12);
                else if (ar < 0.35) eps = fmax(0.02, eps * 0.88);
            }
        }
    }

    /* Accumulators */
    int Nd = Nc * d;
    int Np = n_probe * d;
    memset(out_mean_dot, 0, (size_t)Nc * sizeof(double));
    memset(out_mean_t,   0, (size_t)Nd * sizeof(double));
    memset(out_cov_rows, 0, (size_t)Np * (size_t)Nd * sizeof(double));

    double *t_cur = (double *)malloc((size_t)Nd * sizeof(double));
    double plaq_sum = 0.0, normA_sum = 0.0;
    double prev_b0 = 0.0, sum_b0 = 0.0, sum_b0_sq = 0.0, sum_b0_lag1 = 0.0;

    for (int m = 0; m < n_meas; m++) {
        for (int sk = 0; sk < n_skip; sk++) {
            if (!use_sym27) {
                if (group_id == 0) {
                    sweep_su2_str2(&flat, &sm, U_su2, V_su2, b0, kappa, 0, &rng);
                    sweep_su2_str2(&flat, &sm, U_su2, V_su2, b0, kappa, 1, &rng);
                } else if (group_id == 2) {
                    sweep_u1_str2(&flat, &sm, U_u1, V_u1, b0, kappa, 0, &rng);
                    sweep_u1_str2(&flat, &sm, U_u1, V_u1, b0, kappa, 1, &rng);
                } else {
                    sweep_o2_str2(&flat, &sm, U_o2, V_o2, b0, kappa, &rng);
                }
                acc_sum += 1.0; acc_cnt++;
            } else {
                double ar = 0.0;
                if (group_id == 0) ar = sweep_su2_sym27_mh(&flat, &inc, U_su2, V_su2, b0, kappa, eps, 3, &rng);
                else if (group_id == 2) ar = sweep_u1_sym27_mh(&flat, &inc, U_u1, V_u1, b0, kappa, eps, 3, &rng);
                else ar = sweep_o2_sym27_mh(&flat, &inc, U_o2, V_o2, b0, kappa, eps, 3, &rng);
                acc_sum += ar; acc_cnt++;
            }
        }

        /* Measure B_e(U), <V_e, B_e>, and tangent projection B_e^\perp */
        for (int e = 0; e < Nc; e++) {
            int x0 = sm.ce_start[e];
            int mu = e & 3;
            if (group_id == 0) {
                su2_t B;
                if (!use_sym27) {
                    B = eval_B_su2_str2(&flat, U_su2, x0, mu);
                    normA_sum += 1.0;
                } else {
                    su2_t A = eval_A_su2_sym27(&flat, U_su2, x0, mu);
                    normA_sum += su2_norm(A);
                    B = su2_polar(A);
                }
                /* Relative quaternion Q = V_e^\dag B_e:
                   Q.a0 = <V_e, B_e>, Q.a1..a3 = <V_e e_a, B_e> = (B_e^\perp)_a ! */
                su2_t Q = su2_dag_mul(V_su2[e], B);
                out_mean_dot[e] += Q.a0;
                t_cur[3*e + 0] = Q.a1;
                t_cur[3*e + 1] = Q.a2;
                t_cur[3*e + 2] = Q.a3;
            } else if (group_id == 2) {
                double bth;
                if (!use_sym27) {
                    bth = eval_B_u1_str2(&flat, U_u1, x0, mu);
                    normA_sum += 1.0;
                } else {
                    double A[2];
                    eval_A_u1_sym27(&flat, U_u1, x0, mu, A);
                    double nrm = sqrt(A[0]*A[0] + A[1]*A[1]);
                    normA_sum += nrm;
                    bth = (nrm > 1e-14) ? atan2(A[1], A[0]) : 0.0;
                }
                double dth = bth - V_u1[e];
                out_mean_dot[e] += cos(dth);
                t_cur[e] = sin(dth);
            } else {
                o2_t B;
                if (!use_sym27) {
                    B = eval_B_o2_str2(&flat, U_o2, x0, mu);
                    normA_sum += 1.0;
                } else {
                    double A[4];
                    eval_A_o2_sym27(&flat, U_o2, x0, mu, A);
                    double rp = sqrt(A[0]*A[0] + A[1]*A[1]);
                    double rm = sqrt(A[2]*A[2] + A[3]*A[3]);
                    normA_sum += (rp >= rm) ? rp : rm;
                    B = o2_polar_mat4(A);
                }
                /* V_e(\phi) = V_e R_\phi => Re(V_e(\phi)^{-1} B) =
                     (B.s == V.s) ? cos(dth - phi) : 0
                   => derivative w.r.t. phi at 0 is sin(dth), 2nd deriv is -cos(dth)! */
                o2_t Q = o2_mul(o2_inv(V_o2[e]), B);
                if (Q.s == 0) {
                    out_mean_dot[e] += cos(Q.th);
                    t_cur[e] = sin(Q.th);
                } else {
                    out_mean_dot[e] += 0.0;
                    t_cur[e] = 0.0;
                }
            }
        }

        /* Lag-1 autocorrelation monitor on t_cur[0] */
        double bval = t_cur[0];
        sum_b0 += bval;
        sum_b0_sq += bval * bval;
        if (m > 0) sum_b0_lag1 += bval * prev_b0;
        prev_b0 = bval;

        /* Accumulate means & outer products */
        for (int j = 0; j < Nd; j++) out_mean_t[j] += t_cur[j];
        for (int i = 0; i < Np; i++) {
            double ti = t_cur[i];
            double *row = out_cov_rows + (size_t)i * (size_t)Nd;
            for (int j = 0; j < Nd; j++) row[j] += ti * t_cur[j];
        }

        /* Fine plaquette monitor (every 8th measurement for speed) */
        if ((m & 7) == 0) {
            double ps = 0.0;
            int npl = 6 * flat.V;
            for (int x = 0; x < flat.V; x++)
            for (int mu = 0; mu < 4; mu++)
            for (int nu = mu + 1; nu < 4; nu++) {
                int xpm = flat.up[4*x + mu], xpn = flat.up[4*x + nu];
                if (group_id == 0) {
                    su2_t P = su2_mul_dag(su2_mul_dag(su2_mul(U_su2[4*x+mu], U_su2[4*xpm+nu]),
                                                      U_su2[4*xpn+mu]), U_su2[4*x+nu]);
                    ps += P.a0;
                } else if (group_id == 2) {
                    double ang = U_u1[4*x+mu] + U_u1[4*xpm+nu] - U_u1[4*xpn+mu] - U_u1[4*x+nu];
                    ps += cos(ang);
                } else {
                    o2_t P = o2_mul(o2_mul(U_o2[4*x+mu], U_o2[4*xpm+nu]),
                                    o2_mul(o2_inv(U_o2[4*xpn+mu]), o2_inv(U_o2[4*x+nu])));
                    ps += o2_re(P);
                }
            }
            plaq_sum += ps / (double)npl;
        }
    }

    double invM = 1.0 / (double)n_meas;
    for (int e = 0; e < Nc; e++) out_mean_dot[e] *= invM;
    for (int j = 0; j < Nd; j++) out_mean_t[j] *= invM;
    for (int i = 0; i < Np; i++) {
        double mi = out_mean_t[i];
        double *row = out_cov_rows + (size_t)i * (size_t)Nd;
        for (int j = 0; j < Nd; j++) {
            row[j] = row[j] * invM - mi * out_mean_t[j];
        }
    }

    int n_pm = (n_meas + 7) / 8;
    double mb = sum_b0 * invM;
    double vb = sum_b0_sq * invM - mb * mb;
    double lag1 = (n_meas > 1 && vb > 1e-14)
                  ? ((sum_b0_lag1 / (double)(n_meas - 1) - mb * mb) / vb) : 0.0;

    out_meta[0] = (n_pm > 0) ? (plaq_sum / (double)n_pm) : 0.0;
    out_meta[1] = normA_sum * invM / (double)Nc;
    out_meta[2] = (acc_cnt > 0) ? (acc_sum / (double)acc_cnt) : 0.0;
    out_meta[3] = lag1;
    out_meta[4] = sav_err12;
    out_meta[5] = sav_erroth;

    free(t_cur);
    if (U_su2) free(U_su2);
    if (U_u1) free(U_u1);
    if (U_o2) free(U_o2);
    if (V_su2) free(V_su2);
    if (V_u1) free(V_u1);
    if (V_o2) free(V_o2);
    if (use_sym27) free_sym27_inc(&inc);
    free_str2_map(&sm);
    lat_free(&flat);
    lat_free(&clat);
}
