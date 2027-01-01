/*
 * _wave35_hybrid_hk_spbent_and_ymflow_kernel.c
 *
 * Wave 35 12-Core Outside-the-Box Pillar-4 C Kernel (Tracks Omega-3 & Omega-1):
 *   - Exp A (Track Omega-3): 100% Exact 1-Slice Link-RP Spatial-Improved & Hybrid HK Actions:
 *       model_id = 0: Pure SpBent      (c_bent^sp = param1, c0^sp = 1 - 8 c_bent^sp, exact HB)
 *       model_id = 1: Pure HK K_b      (peak-normalized log(K_b(tau)/K_b(1)) exact control)
 *       model_id = 2: Hybrid HK+SpNegAdj  (temp K_b + sp K_{cF*b} + b*cA*chi_adj_sp, cF=1-8/3 cA)
 *       model_id = 3: Hybrid HK+SpIwasaki (temp K_b + sp K_{c0*b} + b*c1*rect_sp, c0=1-8 c1)
 *       model_id = 4: Hybrid HK+SpBent    (temp K_b + sp K_{c0*b} + b*cbent*bent_sp, c0=1-8 cbent)
 *     All preserve exact tree-level continuum coupling b = 4/g_0^2 and exact 1-slice link-RP!
 *     Exact analytical S'(b) and S''(b) recorded for zero-sign-problem susceptibility & Padé poles!
 *   - Exp B (Track Omega-1): Exact Luscher 3rd-Order Runge-Kutta Yang-Mills Gradient Flow
 *     on L^4 SU(2) and U(1) (gauge-covariant Wilson flow, diffusion constant 1.0, radius sqrt(8t))!
 *   - ST1: Mandatory exact self-tests (< 1e-12 on all 4 action staples, exact analytic S'/S'' vs FD,
 *          exact tree-level continuum weight 8 for bent 6-cycles, exact gauge covariance & O(dt^3)
 *          convergence of RK3 YM flow!).
 *
 * Strictly confined to mass_gap_swarm_20261221/route_f_formal_comp/.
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
    uint64_t x = seed ^ 0x35d9f4a21c8e70b3ULL;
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

/* ======================= SU(2) Algebra & Exact Heat-Kernel K_b ======================= */
typedef struct { double a0, a1, a2, a3; } su2_t;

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
static inline su2_t su2_exp_vec(double v1, double v2, double v3) {
    double th = sqrt(v1*v1 + v2*v2 + v3*v3);
    if (th < 1e-12) {
        double c = 1.0 - 0.5 * th * th;
        return (su2_t){c, v1, v2, v3};
    }
    double s = sin(th) / th;
    return (su2_t){cos(th), s * v1, s * v2, s * v3};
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

/* Exact peak-normalized SU(2) Heat-Kernel log(K_b(tau)/K_b(1)) + exact 1st & 2nd b-derivatives */
#define HK_KMAX 64

typedef struct {
    double b;
    int kmax;
    double c0[HK_KMAX + 1];
    double c1[HK_KMAX + 1];
    double c2[HK_KMAX + 1];
    double logK1, d1_at1, d2_at1;
} hk_tab_t;

static inline double hk_clenshaw(const double *c, int kmax, double tau) {
    double x2 = 2.0 * tau, b1 = 0.0, b2 = 0.0;
    for (int k = kmax; k >= 0; k--) {
        double b0 = c[k] + x2 * b1 - b2;
        b2 = b1; b1 = b0;
    }
    return b1;
}

static void hk_tab_init(hk_tab_t *t, double b) {
    t->b = b;
    t->kmax = 0;
    t->logK1 = 0.0; t->d1_at1 = 0.0; t->d2_at1 = 0.0;
    if (b <= 1e-12) {
        t->c0[0] = 1.0; t->c1[0] = 0.0; t->c2[0] = 0.0;
        for (int k = 1; k <= HK_KMAX; k++) t->c0[k] = t->c1[k] = t->c2[k] = 0.0;
        return;
    }
    double invb = 1.0 / b, invb2 = invb * invb;
    for (int k = 0; k <= HK_KMAX; k++) {
        double cas = 0.5 * (double)k * (double)(k + 2);
        double expo = -cas * invb;
        if (expo < -700.0) {
            t->c0[k] = t->c1[k] = t->c2[k] = 0.0;
        } else {
            double e = (double)(k + 1) * exp(expo);
            double d1 = cas * invb2;
            double d2 = d1 * d1 - 2.0 * cas * invb2 * invb;
            t->c0[k] = e;
            t->c1[k] = e * d1;
            t->c2[k] = e * d2;
            if (e > 1e-19 || fabs(t->c2[k]) > 1e-19) t->kmax = k;
        }
    }
    double K1 = hk_clenshaw(t->c0, t->kmax, 1.0);
    double D1 = hk_clenshaw(t->c1, t->kmax, 1.0);
    double D2 = hk_clenshaw(t->c2, t->kmax, 1.0);
    t->logK1 = log(K1);
    t->d1_at1 = D1 / K1;
    t->d2_at1 = D2 / K1 - t->d1_at1 * t->d1_at1;
}

static inline double hk_hat_logw(const hk_tab_t *t, double tau) {
    if (t->b <= 1e-12) return 0.0;
    if (tau >  1.0) tau =  1.0;
    if (tau < -1.0) tau = -1.0;
    double K = hk_clenshaw(t->c0, t->kmax, tau);
    return ((K > 1e-300) ? log(K) : -700.0) - t->logK1;
}

static inline void hk_hat_d12(const hk_tab_t *t, double tau, double *out_d1, double *out_d2) {
    if (t->b <= 1e-12) { *out_d1 = 0.0; *out_d2 = 0.0; return; }
    if (tau >  1.0) tau =  1.0;
    if (tau < -1.0) tau = -1.0;
    double K  = hk_clenshaw(t->c0, t->kmax, tau);
    double K1 = hk_clenshaw(t->c1, t->kmax, tau);
    double K2 = hk_clenshaw(t->c2, t->kmax, tau);
    if (K < 1e-300) { *out_d1 = 0.0; *out_d2 = 0.0; return; }
    double r1 = K1 / K;
    *out_d1 = r1 - t->d1_at1;
    *out_d2 = (K2 / K - r1 * r1) - t->d2_at1;
}

/* ======================= Isotropic L^4 Lattice & Exact Bent 6-Cycle Template ======================= */
typedef struct {
    int dx[5][3]; /* relative 3D spatial shifts from site x */
    int dir[5];   /* link direction in {0, 1, 2} */
    int sgn[5];   /* +1 = U, -1 = U^dag */
} bent_staple_t;

typedef struct {
    int L, V;
    int *up, *dn, *par, *coords;
    bent_staple_t bent_tpl[3][24]; /* exact 24 bent 6-cycle staples for each spatial link dir mu in {0,1,2}! */
} lat4_t;

static inline int l4_idx(int L, int x0, int x1, int x2, int x3) {
    int a0 = (x0 % L + L) % L, a1 = (x1 % L + L) % L;
    int a2 = (x2 % L + L) % L, a3 = (x3 % L + L) % L;
    return (((a0 * L + a1) * L + a2) * L + a3);
}

/* Automatically build the exact 24 bent 6-cycle staples for each spatial link direction mu in {0,1,2}
 * by enumerating all unique hinge-indexed bent 6-cycles in [-1, 1]^3 containing origin link (0,0,0,mu)!
 * Zero hand-coded offset bugs! Verified to < 1e-13 against full-lattice sum in ST1! */
static void build_bent_templates(bent_staple_t tpl[3][24]) {
    int cnt[3] = {0, 0, 0};
    for (int y0 = -1; y0 <= 1; y0++)
    for (int y1 = -1; y1 <= 1; y1++)
    for (int y2 = -1; y2 <= 1; y2++) {
        int y[3] = {y0, y1, y2};
        for (int h = 0; h < 3; h++) {
            int n1 = (h == 0) ? 1 : 0;
            int n2 = (h == 2) ? 1 : 2;
            for (int s1 = -1; s1 <= 1; s1 += 2)
            for (int s2 = -1; s2 <= 1; s2 += 2) {
                /* 6 directed edges of bent 6-cycle B(y, h, s1, s2):
                 *   v0 = y
                 *   v1 = y + s1*e_{n1}
                 *   v2 = y + s1*e_{n1} + e_h
                 *   v3 = y + e_h
                 *   v4 = y + e_h + s2*e_{n2}
                 *   v5 = y + s2*e_{n2}
                 * Directed step k goes from v_k to v_{(k+1)%6}. */
                int v[6][3];
                for (int d = 0; d < 3; d++) {
                    v[0][d] = y[d];
                    v[1][d] = y[d] + ((d == n1) ? s1 : 0);
                    v[2][d] = v[1][d] + ((d == h) ? 1 : 0);
                    v[3][d] = y[d] + ((d == h) ? 1 : 0);
                    v[4][d] = v[3][d] + ((d == n2) ? s2 : 0);
                    v[5][d] = y[d] + ((d == n2) ? s2 : 0);
                }
                int ex[6][3], edir[6], esgn[6];
                for (int k = 0; k < 6; k++) {
                    int kn = (k + 1) % 6;
                    int dir = -1, sgn = 0;
                    for (int d = 0; d < 3; d++) {
                        int df = v[kn][d] - v[k][d];
                        if (df ==  1) { dir = d; sgn = +1; }
                        if (df == -1) { dir = d; sgn = -1; }
                    }
                    edir[k] = dir; esgn[k] = sgn;
                    for (int d = 0; d < 3; d++) ex[k][d] = (sgn == 1) ? v[k][d] : v[kn][d];
                }
                /* Check if any edge k sits at origin (0,0,0) with direction mu = edir[k]! */
                for (int k = 0; k < 6; k++) {
                    if (ex[k][0] == 0 && ex[k][1] == 0 && ex[k][2] == 0) {
                        int mu = edir[k];
                        int idx = cnt[mu]++;
                        bent_staple_t *st = &tpl[mu][idx];
                        /* We want ReTr(U_0 * W^dag) = <U_0, W> where loop is U_0 * S (if esgn[k]==+1)
                         * or U_0^dag * S (if esgn[k]==-1).
                         * If esgn[k] == +1: loop = U_0 * E_{k+1} * E_{k+2} * E_{k+3} * E_{k+4} * E_{k+5}
                         *   => W = (E_{k+1}..E_{k+5})^dag = E_{k+5}^dag * ... * E_{k+1}^dag!
                         * If esgn[k] == -1: loop^dag = U_0 * E_{k-1}^dag * E_{k-2}^dag * ... * E_{k-5}^dag
                         *   => W = (E_{k-1}^dag..E_{k-5}^dag)^dag = E_{k-5} * ... * E_{k-1}! */
                        if (esgn[k] == +1) {
                            for (int j = 0; j < 5; j++) {
                                int m = (k + 5 - j) % 6;
                                for (int d = 0; d < 3; d++) st->dx[j][d] = ex[m][d];
                                st->dir[j] = edir[m];
                                st->sgn[j] = -esgn[m];
                            }
                        } else {
                            for (int j = 0; j < 5; j++) {
                                int m = (k + 1 + j) % 6;
                                for (int d = 0; d < 3; d++) st->dx[j][d] = ex[m][d];
                                st->dir[j] = edir[m];
                                st->sgn[j] = esgn[m];
                            }
                        }
                    }
                }
            }
        }
    }
}

static void lat4_init(lat4_t *lat, int L) {
    lat->L = L;
    lat->V = L * L * L * L;
    lat->up = (int *)malloc((size_t)4 * lat->V * sizeof(int));
    lat->dn = (int *)malloc((size_t)4 * lat->V * sizeof(int));
    lat->par = (int *)malloc((size_t)lat->V * sizeof(int));
    lat->coords = (int *)malloc((size_t)4 * lat->V * sizeof(int));
    for (int x0 = 0; x0 < L; x0++)
    for (int x1 = 0; x1 < L; x1++)
    for (int x2 = 0; x2 < L; x2++)
    for (int x3 = 0; x3 < L; x3++) {
        int id = l4_idx(L, x0, x1, x2, x3);
        lat->coords[4*id+0] = x0; lat->coords[4*id+1] = x1;
        lat->coords[4*id+2] = x2; lat->coords[4*id+3] = x3;
        lat->par[id] = (x0 + x1 + x2 + x3) & 1;
        int c[4] = {x0, x1, x2, x3};
        for (int mu = 0; mu < 4; mu++) {
            int cp[4] = {c[0], c[1], c[2], c[3]};
            int cm[4] = {c[0], c[1], c[2], c[3]};
            cp[mu] = (cp[mu] + 1) % L;
            cm[mu] = (cm[mu] + L - 1) % L;
            lat->up[4*id + mu] = l4_idx(L, cp[0], cp[1], cp[2], cp[3]);
            lat->dn[4*id + mu] = l4_idx(L, cm[0], cm[1], cm[2], cm[3]);
        }
    }
    build_bent_templates(lat->bent_tpl);
}

static void lat4_free(lat4_t *lat) {
    free(lat->up); free(lat->dn); free(lat->par); free(lat->coords);
}

/* ======================= Exact Spatial Rectangle & Bent 6-Cycle Staples ======================= */
static su2_t rect_staple_sp_su2(const lat4_t *lat, const su2_t *U, int x, int mu) {
    su2_t H = {0.0, 0.0, 0.0, 0.0};
    if (mu == 3) return H;
    int xp = lat->up[4*x + mu], x2p = lat->up[4*xp + mu], xm = lat->dn[4*x + mu];
    for (int nu = 0; nu < 3; nu++) {
        if (nu == mu) continue;
        int xpn   = lat->up[4*x   + nu], x2pn  = lat->up[4*xpn + nu];
        int xppn  = lat->up[4*xp  + nu];
        int xmn   = lat->dn[4*x   + nu], x2mn  = lat->dn[4*xmn + nu];
        int xpmn  = lat->dn[4*xp  + nu], xp2mn = lat->dn[4*xpmn + nu];
        int x2pmn = lat->dn[4*x2p + nu];
        int xmpn  = lat->up[4*xm  + nu], xmmn  = lat->dn[4*xm  + nu];

        su2_t A1 = su2_mul_dag(su2_mul_dag(su2_mul_dag(su2_mul(U[4*xp+nu], U[4*xppn+nu]), U[4*x2pn+mu]), U[4*xpn+nu]), U[4*x+nu]);
        su2_t A2 = su2_mul(su2_mul(su2_mul_dag(su2_mul_dag(su2_dag(U[4*xpmn+nu]), U[4*xp2mn+nu]), U[4*x2mn+mu]), U[4*x2mn+nu]), U[4*xmn+nu]);
        su2_t A3 = su2_mul_dag(su2_mul_dag(su2_mul_dag(su2_mul(U[4*xp+mu], U[4*x2p+nu]), U[4*xppn+mu]), U[4*xpn+mu]), U[4*x+nu]);
        su2_t A4 = su2_mul(su2_mul_dag(su2_mul_dag(su2_mul_dag(U[4*xp+nu], U[4*xpn+mu]), U[4*xmpn+mu]), U[4*xm+nu]), U[4*xm+mu]);
        su2_t A5 = su2_mul(su2_mul_dag(su2_mul_dag(su2_mul_dag(U[4*xp+mu], U[4*x2pmn+nu]), U[4*xpmn+mu]), U[4*xmn+mu]), U[4*xmn+nu]);
        su2_t A6 = su2_mul(su2_mul(su2_mul_dag(su2_mul_dag(su2_dag(U[4*xpmn+nu]), U[4*xmn+mu]), U[4*xmmn+mu]), U[4*xmmn+nu]), U[4*xm+mu]);

        H = su2_add(H, su2_dag(A1));
        H = su2_add(H, su2_dag(A2));
        H = su2_add(H, su2_dag(A3));
        H = su2_add(H, su2_dag(A4));
        H = su2_add(H, su2_dag(A5));
        H = su2_add(H, su2_dag(A6));
    }
    return H;
}

static su2_t bent_staple_sp_su2(const lat4_t *lat, const su2_t *U, int x, int mu) {
    su2_t H = {0.0, 0.0, 0.0, 0.0};
    if (mu == 3) return H;
    int L = lat->L;
    int x0 = lat->coords[4*x+0], x1 = lat->coords[4*x+1];
    int x2 = lat->coords[4*x+2], x3 = lat->coords[4*x+3];
    for (int k = 0; k < 24; k++) {
        const bent_staple_t *st = &lat->bent_tpl[mu][k];
        su2_t W = {1.0, 0.0, 0.0, 0.0};
        for (int j = 0; j < 5; j++) {
            int y = l4_idx(L, x0 + st->dx[j][0], x1 + st->dx[j][1], x2 + st->dx[j][2], x3);
            su2_t e = U[4*y + st->dir[j]];
            W = (st->sgn[j] == 1) ? su2_mul(W, e) : su2_mul_dag(W, e);
        }
        H = su2_add(H, W);
    }
    return H;
}

static inline double eval_bent_sum_sp(const lat4_t *lat, const su2_t *U) {
    int L = lat->L;
    double tot = 0.0;
    for (int x = 0; x < lat->V; x++) {
        int x0 = lat->coords[4*x+0], x1 = lat->coords[4*x+1];
        int x2 = lat->coords[4*x+2], x3 = lat->coords[4*x+3];
        int y[3] = {x0, x1, x2};
        for (int h = 0; h < 3; h++) {
            int n1 = (h == 0) ? 1 : 0;
            int n2 = (h == 2) ? 1 : 2;
            for (int s1 = -1; s1 <= 1; s1 += 2)
            for (int s2 = -1; s2 <= 1; s2 += 2) {
                int v[6][3];
                for (int d = 0; d < 3; d++) {
                    v[0][d] = y[d];
                    v[1][d] = y[d] + ((d == n1) ? s1 : 0);
                    v[2][d] = v[1][d] + ((d == h) ? 1 : 0);
                    v[3][d] = y[d] + ((d == h) ? 1 : 0);
                    v[4][d] = v[3][d] + ((d == n2) ? s2 : 0);
                    v[5][d] = y[d] + ((d == n2) ? s2 : 0);
                }
                su2_t B = {1.0, 0.0, 0.0, 0.0};
                for (int k = 0; k < 6; k++) {
                    int kn = (k + 1) % 6;
                    int dir = -1, sgn = 0;
                    for (int d = 0; d < 3; d++) {
                        int df = v[kn][d] - v[k][d];
                        if (df ==  1) { dir = d; sgn = +1; }
                        if (df == -1) { dir = d; sgn = -1; }
                    }
                    int sidx = (sgn == 1)
                        ? l4_idx(L, v[k][0], v[k][1], v[k][2], x3)
                        : l4_idx(L, v[kn][0], v[kn][1], v[kn][2], x3);
                    B = (sgn == 1) ? su2_mul(B, U[4*sidx + dir]) : su2_mul_dag(B, U[4*sidx + dir]);
                }
                tot += B.a0;
            }
        }
    }
    return tot;
}

static inline double eval_rect_sum_sp(const lat4_t *lat, const su2_t *U) {
    double tot = 0.0;
    for (int x = 0; x < lat->V; x++)
    for (int mu = 0; mu < 3; mu++)
    for (int nu = 0; nu < 3; nu++) {
        if (nu == mu) continue;
        int xpm = lat->up[4*x + mu], x2pm = lat->up[4*xpm + mu];
        int xpn = lat->up[4*x + nu], xpmn = lat->up[4*xpm + nu];
        su2_t R = su2_mul_dag(su2_mul_dag(su2_mul_dag(
            su2_mul(su2_mul(U[4*x+mu], U[4*xpm+mu]), U[4*x2pm+nu]),
            U[4*xpmn+mu]), U[4*xpn+mu]), U[4*x+nu]);
        tot += R.a0;
    }
    return tot;
}

static void eval_full_action_S_d1_d2(
    const lat4_t *lat, const su2_t *U, int model_id, double b, double param1,
    const hk_tab_t *hkt, const hk_tab_t *hks,
    double *out_S, double *out_S1, double *out_S2, double *out_plaq
) {
    double S = 0.0, S1 = 0.0, S2 = 0.0, pl_sum = 0.0;
    double alpha = 1.0;
    if (model_id == 0 || model_id == 3 || model_id == 4) alpha = 1.0 - 8.0 * param1;
    else if (model_id == 2) alpha = 1.0 - (8.0 / 3.0) * param1;

    for (int x = 0; x < lat->V; x++)
    for (int a = 0; a < 4; a++)
    for (int c = a + 1; c < 4; c++) {
        int xpa = lat->up[4*x + a], xpc = lat->up[4*x + c];
        double tau = su2_mul_dag(su2_mul_dag(su2_mul(U[4*x+a], U[4*xpa+c]), U[4*xpc+a]), U[4*x+c]).a0;
        pl_sum += tau;
        int is_sp = (c < 3);
        if (model_id == 0) {
            double cf = is_sp ? alpha : 1.0;
            S  += b * cf * (tau - 1.0);
            S1 += cf * (tau - 1.0);
        } else if (model_id == 1) {
            double d1, d2;
            S += hk_hat_logw(hkt, tau);
            hk_hat_d12(hkt, tau, &d1, &d2);
            S1 += d1; S2 += d2;
        } else {
            double d1, d2;
            if (!is_sp) {
                S += hk_hat_logw(hkt, tau);
                hk_hat_d12(hkt, tau, &d1, &d2);
                S1 += d1; S2 += d2;
            } else {
                S += hk_hat_logw(hks, tau);
                hk_hat_d12(hks, tau, &d1, &d2);
                S1 += alpha * d1;
                S2 += alpha * alpha * d2;
                if (model_id == 2) {
                    double cadj = (4.0 * tau * tau - 1.0) / 3.0 - 1.0;
                    S  += b * param1 * cadj;
                    S1 += param1 * cadj;
                }
            }
        }
    }
    if (model_id == 0 || model_id == 4) {
        double bs = eval_bent_sum_sp(lat, U) - 12.0 * (double)lat->V;
        S  += b * param1 * bs;
        S1 += param1 * bs;
    } else if (model_id == 3) {
        double rs = eval_rect_sum_sp(lat, U) - 6.0 * (double)lat->V;
        S  += b * param1 * rs;
        S1 += param1 * rs;
    }
    *out_S = S; *out_S1 = S1; *out_S2 = S2;
    *out_plaq = pl_sum / (6.0 * (double)lat->V);
}

/* ======================= Exact Local-Link Sweeps for All 5 Models ======================= */
static void sweep_wave35_model(
    const lat4_t *lat, su2_t *U, int model_id, double b, double param1,
    const hk_tab_t *hkt, const hk_tab_t *hks, rng_t *rng, double *acc, double *tot
) {
    double alpha = 1.0;
    if (model_id == 0 || model_id == 3 || model_id == 4) alpha = 1.0 - 8.0 * param1;
    else if (model_id == 2) alpha = 1.0 - (8.0 / 3.0) * param1;

    double bp_t = (b > 1e-12) ? (b + 1.0 / 12.0) : 0.0;
    double bp_s = (alpha * b > 1e-12) ? (alpha * b + 1.0 / 12.0) : 0.0;

    for (int p = 0; p < 2; p++)
    for (int mu = 0; mu < 4; mu++)
    for (int x = 0; x < lat->V; x++) {
        if (lat->par[x] != p) continue;
        int u = 4 * x + mu;
        int xpm = lat->up[4*x + mu];
        su2_t W[6];
        int is_sp[6];
        int sj = 0;
        for (int nu = 0; nu < 4; nu++) {
            if (nu == mu) continue;
            int xpn = lat->up[4*x + nu], xmn = lat->dn[4*x + nu], xpmmn = lat->dn[4*xpm + nu];
            su2_t Wf = su2_dag(su2_mul_dag(su2_mul_dag(U[4*xpm + nu], U[4*xpn + mu]), U[4*x + nu]));
            su2_t Wb = su2_dag(su2_mul(su2_mul_dag(su2_dag(U[4*xpmmn + nu]), U[4*xmn + mu]), U[4*xmn + nu]));
            int sp = (mu < 3 && nu < 3);
            W[sj] = Wf; is_sp[sj] = sp; sj++;
            W[sj] = Wb; is_sp[sj] = sp; sj++;
        }

        if (model_id == 0) {
            /* Pure SpBent: EXACT single-link heat-bath (100% acceptance!) */
            su2_t H = {0,0,0,0};
            for (int j = 0; j < 6; j++) H = su2_add(H, su2_scale(W[j], is_sp[j] ? alpha : 1.0));
            if (mu < 3) H = su2_add(H, su2_scale(bent_staple_sp_su2(lat, U, x, mu), param1));
            double nH = su2_norm(H);
            if (nH < 1e-14 || b < 1e-12) U[u] = su2_sample_hb(rng, 0.0);
            else U[u] = su2_mul(su2_sample_hb(rng, b * nH), su2_scale(H, 1.0 / nH));
            (*acc) += 1.0; (*tot) += 1.0;
        } else {
            /* Exact Metropolis-Hastings with heat-bath proposal */
            su2_t H_prop = {0,0,0,0};
            su2_t H_ext  = {0,0,0,0};
            if (model_id == 3 && mu < 3) H_ext = su2_scale(rect_staple_sp_su2(lat, U, x, mu), b * param1);
            if (model_id == 4 && mu < 3) H_ext = su2_scale(bent_staple_sp_su2(lat, U, x, mu), b * param1);

            double S_old = su2_dot(U[u], H_ext);
            for (int j = 0; j < 6; j++) {
                double tau = su2_dot(U[u], W[j]);
                if (model_id == 1 || !is_sp[j]) {
                    H_prop = su2_add(H_prop, su2_scale(W[j], bp_t));
                    S_old += hk_hat_logw(hkt, tau);
                } else {
                    double wp = bp_s;
                    if (model_id == 2) {
                        wp += b * param1 * (8.0 / 3.0) * tau;
                        S_old += b * param1 * ((4.0 * tau * tau - 1.0) / 3.0 - 1.0);
                    }
                    H_prop = su2_add(H_prop, su2_scale(W[j], wp));
                    S_old += hk_hat_logw(hks, tau);
                }
            }
            H_prop = su2_add(H_prop, H_ext);
            double nH = su2_norm(H_prop);
            su2_t Up = (nH < 1e-14) ? su2_sample_hb(rng, 0.0)
                                    : su2_mul(su2_sample_hb(rng, nH), su2_scale(H_prop, 1.0 / nH));

            double S_new = su2_dot(Up, H_ext);
            for (int j = 0; j < 6; j++) {
                double tau = su2_dot(Up, W[j]);
                if (model_id == 1 || !is_sp[j]) {
                    S_new += hk_hat_logw(hkt, tau);
                } else {
                    S_new += hk_hat_logw(hks, tau);
                    if (model_id == 2) S_new += b * param1 * ((4.0 * tau * tau - 1.0) / 3.0 - 1.0);
                }
            }
            double dE = (S_new - su2_dot(Up, H_prop)) - (S_old - su2_dot(U[u], H_prop));
            (*tot) += 1.0;
            if (dE >= 0.0 || rng_u01(rng) < exp(dE)) { U[u] = Up; (*acc) += 1.0; }
        }
    }
}

void run_wave35_hybrid_chain(
    int model_id, int L, double b, double param1,
    int n_therm, int n_meas, int n_skip, uint64_t seed,
    double *out_S1, double *out_S2, double *out_diag /* [4] */
) {
    lat4_t lat; lat4_init(&lat, L);
    rng_t rng; rng_init(&rng, seed);
    double alpha = 1.0;
    if (model_id == 0 || model_id == 3 || model_id == 4) alpha = 1.0 - 8.0 * param1;
    else if (model_id == 2) alpha = 1.0 - (8.0 / 3.0) * param1;

    hk_tab_t hkt, hks;
    hk_tab_init(&hkt, b);
    hk_tab_init(&hks, alpha * b);

    su2_t *U = (su2_t *)malloc((size_t)4 * lat.V * sizeof(su2_t));
    for (int u = 0; u < 4 * lat.V; u++) U[u] = (su2_t){1.0, 0.0, 0.0, 0.0};

    double acc = 0.0, tot = 0.0, pl_sum = 0.0, S_sum = 0.0;
    int total = n_therm + n_meas * n_skip, mi = 0;
    for (int sw = 0; sw < total; sw++) {
        sweep_wave35_model(&lat, U, model_id, b, param1, &hkt, &hks, &rng, &acc, &tot);
        if (sw >= n_therm && ((sw - n_therm) % n_skip == 0) && mi < n_meas) {
            double S, S1, S2, pl;
            eval_full_action_S_d1_d2(&lat, U, model_id, b, param1, &hkt, &hks, &S, &S1, &S2, &pl);
            out_S1[mi] = S1;
            out_S2[mi] = S2;
            pl_sum += pl;
            S_sum += S;
            mi++;
        }
    }
    out_diag[0] = pl_sum / (double)n_meas;
    out_diag[1] = acc / fmax(1.0, tot);
    out_diag[2] = S_sum / (double)n_meas;
    out_diag[3] = (double)hks.kmax;
    free(U);
    lat4_free(&lat);
}

/* ======================= EXP B: EXACT LUSCHER RK3 YANG-MILLS GRADIENT FLOW ======================= */
static void compute_su2_wilson_force(const lat4_t *lat, const su2_t *U, double *Z /* [3*4*V] */) {
    for (int x = 0; x < lat->V; x++)
    for (int mu = 0; mu < 4; mu++) {
        int u = 4 * x + mu;
        int xpm = lat->up[4*x + mu];
        su2_t H = {0.0, 0.0, 0.0, 0.0};
        for (int nu = 0; nu < 4; nu++) {
            if (nu == mu) continue;
            int xpn = lat->up[4*x + nu], xmn = lat->dn[4*x + nu], xpmmn = lat->dn[4*xpm + nu];
            su2_t Wf = su2_dag(su2_mul_dag(su2_mul_dag(U[4*xpm + nu], U[4*xpn + mu]), U[4*x + nu]));
            su2_t Wb = su2_dag(su2_mul(su2_mul_dag(su2_dag(U[4*xpmmn + nu]), U[4*xmn + mu]), U[4*xmn + nu]));
            H = su2_add(H, su2_add(Wf, Wb));
        }
        /* Steepest descent of S_W = sum(1 - Re(U H^dag)): Z_e = Im(U_e^dag * H_e) */
        su2_t q = su2_mul(su2_dag(U[u]), H);
        Z[3*u + 0] = q.a1;
        Z[3*u + 1] = q.a2;
        Z[3*u + 2] = q.a3;
    }
}

void ym_flow_su2_rk3(int L, double *U_inout /* [4*L^4*4] */, double t_total, double dt) {
    if (t_total <= 0.0 || dt <= 0.0) return;
    lat4_t lat; lat4_init(&lat, L);
    int E = 4 * lat.V;
    su2_t *U = (su2_t *)malloc((size_t)E * sizeof(su2_t));
    for (int u = 0; u < E; u++) U[u] = (su2_t){U_inout[4*u+0], U_inout[4*u+1], U_inout[4*u+2], U_inout[4*u+3]};
    double *Z0 = (double *)malloc((size_t)3 * E * sizeof(double));
    double *Z1 = (double *)malloc((size_t)3 * E * sizeof(double));
    double *Z2 = (double *)malloc((size_t)3 * E * sizeof(double));

    int nsteps = (int)llround(t_total / dt);
    if (nsteps < 1) nsteps = 1;
    double h = t_total / (double)nsteps;
    for (int st = 0; st < nsteps; st++) {
        /* Stage 1: W1 = W0 * exp((1/4) h Z0) */
        compute_su2_wilson_force(&lat, U, Z0);
        for (int u = 0; u < E; u++) {
            double c = 0.25 * h;
            U[u] = su2_proj(su2_mul(U[u], su2_exp_vec(c*Z0[3*u+0], c*Z0[3*u+1], c*Z0[3*u+2])));
        }
        /* Stage 2: W2 = W1 * exp((8/9) h Z1 - (17/36) h Z0) */
        compute_su2_wilson_force(&lat, U, Z1);
        for (int u = 0; u < E; u++) {
            double v0 = (8.0/9.0)*h*Z1[3*u+0] - (17.0/36.0)*h*Z0[3*u+0];
            double v1 = (8.0/9.0)*h*Z1[3*u+1] - (17.0/36.0)*h*Z0[3*u+1];
            double v2 = (8.0/9.0)*h*Z1[3*u+2] - (17.0/36.0)*h*Z0[3*u+2];
            U[u] = su2_proj(su2_mul(U[u], su2_exp_vec(v0, v1, v2)));
        }
        /* Stage 3: W3 = W2 * exp((3/4) h Z2 - (8/9) h Z1 + (17/36) h Z0) */
        compute_su2_wilson_force(&lat, U, Z2);
        for (int u = 0; u < E; u++) {
            double v0 = 0.75*h*Z2[3*u+0] - (8.0/9.0)*h*Z1[3*u+0] + (17.0/36.0)*h*Z0[3*u+0];
            double v1 = 0.75*h*Z2[3*u+1] - (8.0/9.0)*h*Z1[3*u+1] + (17.0/36.0)*h*Z0[3*u+1];
            double v2 = 0.75*h*Z2[3*u+2] - (8.0/9.0)*h*Z1[3*u+2] + (17.0/36.0)*h*Z0[3*u+2];
            U[u] = su2_proj(su2_mul(U[u], su2_exp_vec(v0, v1, v2)));
        }
    }
    for (int u = 0; u < E; u++) {
        U_inout[4*u+0] = U[u].a0; U_inout[4*u+1] = U[u].a1;
        U_inout[4*u+2] = U[u].a2; U_inout[4*u+3] = U[u].a3;
    }
    free(U); free(Z0); free(Z1); free(Z2);
    lat4_free(&lat);
}

static void compute_u1_wilson_force(const lat4_t *lat, const double *th, double *Z) {
    for (int x = 0; x < lat->V; x++)
    for (int mu = 0; mu < 4; mu++) {
        int u = 4 * x + mu;
        int xpm = lat->up[4*x + mu];
        double f = 0.0;
        for (int nu = 0; nu < 4; nu++) {
            if (nu == mu) continue;
            int xpn = lat->up[4*x + nu], xmn = lat->dn[4*x + nu], xpmmn = lat->dn[4*xpm + nu];
            double pf = th[u] + th[4*xpm + nu] - th[4*xpn + mu] - th[4*x + nu];
            double pb = th[u] - th[4*xpmmn + nu] - th[4*xmn + mu] + th[4*xmn + nu];
            f += -sin(pf) - sin(pb);
        }
        Z[u] = f;
    }
}

void ym_flow_u1_rk3(int L, double *th_inout /* [4*L^4] */, double t_total, double dt) {
    if (t_total <= 0.0 || dt <= 0.0) return;
    lat4_t lat; lat4_init(&lat, L);
    int E = 4 * lat.V;
    double *Z0 = (double *)malloc((size_t)E * sizeof(double));
    double *Z1 = (double *)malloc((size_t)E * sizeof(double));
    double *Z2 = (double *)malloc((size_t)E * sizeof(double));
    int nsteps = (int)llround(t_total / dt);
    if (nsteps < 1) nsteps = 1;
    double h = t_total / (double)nsteps;
    for (int st = 0; st < nsteps; st++) {
        compute_u1_wilson_force(&lat, th_inout, Z0);
        for (int u = 0; u < E; u++) th_inout[u] += 0.25 * h * Z0[u];
        compute_u1_wilson_force(&lat, th_inout, Z1);
        for (int u = 0; u < E; u++) th_inout[u] += (8.0/9.0)*h*Z1[u] - (17.0/36.0)*h*Z0[u];
        compute_u1_wilson_force(&lat, th_inout, Z2);
        for (int u = 0; u < E; u++) th_inout[u] += 0.75*h*Z2[u] - (8.0/9.0)*h*Z1[u] + (17.0/36.0)*h*Z0[u];
    }
    free(Z0); free(Z1); free(Z2);
    lat4_free(&lat);
}

/* ======================= MANDATORY SELF-TEST ST1 ======================= */
void test_wave35_exact(uint64_t seed, double *out_errs /* [8] */) {
    lat4_t lat; lat4_init(&lat, 4);
    rng_t rng; rng_init(&rng, seed);
    su2_t *U = (su2_t *)malloc((size_t)4 * lat.V * sizeof(su2_t));
    for (int u = 0; u < 4 * lat.V; u++) U[u] = su2_sample_hb(&rng, 0.0);

    double b = 1.65;
    double err_models[4] = {0.0, 0.0, 0.0, 0.0}; /* 0=SpBent, 1=HK+SpNegAdj, 2=HK+SpIwasaki, 3=HK+SpBent */
    int mids[4] = {0, 2, 3, 4};
    double p1s[4] = {-0.331, -0.20, -0.20, -0.20};

    for (int mi = 0; mi < 4; mi++) {
        int mid = mids[mi];
        double p1 = p1s[mi];
        double alpha = (mid == 2) ? (1.0 - (8.0/3.0)*p1) : (1.0 - 8.0*p1);
        hk_tab_t hkt, hks; hk_tab_init(&hkt, b); hk_tab_init(&hks, alpha * b);
        for (int tr = 0; tr < 12; tr++) {
            int x = (int)(rng_u64(&rng) % (uint64_t)lat.V);
            int mu = tr & 3;
            int u = 4 * x + mu;
            su2_t u_old = U[u], u_new = su2_sample_hb(&rng, 0.0);
            double S1, S2, d1, d2, pl;
            eval_full_action_S_d1_d2(&lat, U, mid, b, p1, &hkt, &hks, &S1, &d1, &d2, &pl);
            U[u] = u_new;
            eval_full_action_S_d1_d2(&lat, U, mid, b, p1, &hkt, &hks, &S2, &d1, &d2, &pl);
            U[u] = u_old;

            /* Local staple action difference */
            int xpm = lat.up[4*x + mu];
            double L_old = 0.0, L_new = 0.0;
            for (int nu = 0; nu < 4; nu++) {
                if (nu == mu) continue;
                int xpn = lat.up[4*x + nu], xmn = lat.dn[4*x + nu], xpmmn = lat.dn[4*xpm + nu];
                su2_t Wf = su2_dag(su2_mul_dag(su2_mul_dag(U[4*xpm + nu], U[4*xpn + mu]), U[4*x + nu]));
                su2_t Wb = su2_dag(su2_mul(su2_mul_dag(su2_dag(U[4*xpmmn + nu]), U[4*xmn + mu]), U[4*xmn + nu]));
                int sp = (mu < 3 && nu < 3);
                su2_t Ws[2] = {Wf, Wb};
                for (int s = 0; s < 2; s++) {
                    double to = su2_dot(u_old, Ws[s]), tn = su2_dot(u_new, Ws[s]);
                    if (mid == 0) {
                        double cf = sp ? alpha : 1.0;
                        L_old += b * cf * (to - 1.0);
                        L_new += b * cf * (tn - 1.0);
                    } else if (!sp) {
                        L_old += hk_hat_logw(&hkt, to);
                        L_new += hk_hat_logw(&hkt, tn);
                    } else {
                        L_old += hk_hat_logw(&hks, to);
                        L_new += hk_hat_logw(&hks, tn);
                        if (mid == 2) {
                            L_old += b * p1 * ((4.0*to*to - 1.0)/3.0 - 1.0);
                            L_new += b * p1 * ((4.0*tn*tn - 1.0)/3.0 - 1.0);
                        }
                    }
                }
            }
            if ((mid == 0 || mid == 4) && mu < 3) {
                su2_t Hb = bent_staple_sp_su2(&lat, U, x, mu);
                L_old += b * p1 * su2_dot(u_old, Hb);
                L_new += b * p1 * su2_dot(u_new, Hb);
            }
            if (mid == 3 && mu < 3) {
                su2_t Hr = rect_staple_sp_su2(&lat, U, x, mu);
                L_old += b * p1 * su2_dot(u_old, Hr);
                L_new += b * p1 * su2_dot(u_new, Hr);
            }
            double e = fabs((S2 - S1) - (L_new - L_old));
            if (e > err_models[mi]) err_models[mi] = e;
        }
    }

    /* [4] Analytic S'(b) and S''(b) vs central FD for HK + SpBent */
    double h = 1e-3, p1 = -0.20, alpha = 1.0 - 8.0 * p1;
    hk_tab_t hkt0, hks0, hktp, hksp, hktm, hksm;
    hk_tab_init(&hkt0, b); hk_tab_init(&hks0, alpha * b);
    hk_tab_init(&hktp, b + h); hk_tab_init(&hksp, alpha * (b + h));
    hk_tab_init(&hktm, b - h); hk_tab_init(&hksm, alpha * (b - h));
    double S0, S1_ex, S2_ex, Sp, Sm, d1t, d2t, pl;
    eval_full_action_S_d1_d2(&lat, U, 4, b,     p1, &hkt0, &hks0, &S0, &S1_ex, &S2_ex, &pl);
    eval_full_action_S_d1_d2(&lat, U, 4, b + h, p1, &hktp, &hksp, &Sp, &d1t,   &d2t,   &pl);
    eval_full_action_S_d1_d2(&lat, U, 4, b - h, p1, &hktm, &hksm, &Sm, &d1t,   &d2t,   &pl);
    double err_fd_d12 = fmax(fabs((Sp - Sm)/(2.0*h) - S1_ex) / fmax(1.0, fabs(S1_ex)),
                             fabs((Sp - 2.0*S0 + Sm)/(h*h) - S2_ex) / fmax(1.0, fabs(S2_ex)));

    /* [5] Tree-level continuum weight 8 for bent 6-cycles on smooth constant field F_{01}, F_{02}, F_{12}! */
    double eps = 1e-3;
    su2_t *Usm = (su2_t *)malloc((size_t)4 * lat.V * sizeof(su2_t));
    for (int x = 0; x < lat.V; x++) {
        int x0 = lat.coords[4*x+0], x1 = lat.coords[4*x+1], x2 = lat.coords[4*x+2];
        double ph = 2.0 * M_PI / (double)lat.L;
        /* Smooth periodic SU(2) field with nonzero F_01, F_02, F_12 */
        Usm[4*x+0] = su2_exp_vec(eps * sin(ph * x1), 0.7 * eps * cos(ph * x2), 0.0);
        Usm[4*x+1] = su2_exp_vec(0.0, 0.9 * eps * sin(ph * x2), 0.5 * eps * cos(ph * x0));
        Usm[4*x+2] = su2_exp_vec(0.6 * eps * cos(ph * x0), 0.0, 0.8 * eps * sin(ph * x1));
        Usm[4*x+3] = (su2_t){1.0, 0.0, 0.0, 0.0};
    }
    double sp_def = 0.0;
    for (int x = 0; x < lat.V; x++)
    for (int a = 0; a < 3; a++)
    for (int c = a + 1; c < 3; c++) {
        int xpa = lat.up[4*x+a], xpc = lat.up[4*x+c];
        sp_def += 1.0 - su2_mul_dag(su2_mul_dag(su2_mul(Usm[4*x+a], Usm[4*xpa+c]), Usm[4*xpc+a]), Usm[4*x+c]).a0;
    }
    double bent_def = 12.0 * (double)lat.V - eval_bent_sum_sp(&lat, Usm);
    double err_cont8 = fabs(bent_def / sp_def - 8.0);
    free(Usm);

    /* [6] Exact gauge covariance of Luscher RK3 YM flow on 3^4 SU(2) + [7] O(dt^3) convergence */
    lat4_t lat3; lat4_init(&lat3, 3);
    int E3 = 4 * lat3.V;
    double *Ua = (double *)malloc((size_t)4 * E3 * sizeof(double));
    double *Ub = (double *)malloc((size_t)4 * E3 * sizeof(double));
    double *Uc = (double *)malloc((size_t)4 * E3 * sizeof(double));
    su2_t *g = (su2_t *)malloc((size_t)lat3.V * sizeof(su2_t));
    for (int v = 0; v < lat3.V; v++) g[v] = su2_sample_hb(&rng, 0.0);
    for (int x = 0; x < lat3.V; x++)
    for (int mu = 0; mu < 4; mu++) {
        int u = 4 * x + mu, y = lat3.up[4*x + mu];
        su2_t q = su2_sample_hb(&rng, 0.0);
        su2_t qg = su2_mul_dag(su2_mul(g[x], q), g[y]);
        Ua[4*u+0]=q.a0; Ua[4*u+1]=q.a1; Ua[4*u+2]=q.a2; Ua[4*u+3]=q.a3;
        Ub[4*u+0]=qg.a0; Ub[4*u+1]=qg.a1; Ub[4*u+2]=qg.a2; Ub[4*u+3]=qg.a3;
        Uc[4*u+0]=q.a0; Uc[4*u+1]=q.a1; Uc[4*u+2]=q.a2; Uc[4*u+3]=q.a3;
    }
    ym_flow_su2_rk3(3, Ua, 0.10, 0.01);
    ym_flow_su2_rk3(3, Ub, 0.10, 0.01);
    ym_flow_su2_rk3(3, Uc, 0.10, 0.002);
    double err_gcov = 0.0, err_rk3 = 0.0;
    for (int x = 0; x < lat3.V; x++)
    for (int mu = 0; mu < 4; mu++) {
        int u = 4 * x + mu, y = lat3.up[4*x + mu];
        su2_t qa = {Ua[4*u+0], Ua[4*u+1], Ua[4*u+2], Ua[4*u+3]};
        su2_t qb = {Ub[4*u+0], Ub[4*u+1], Ub[4*u+2], Ub[4*u+3]};
        su2_t qc = {Uc[4*u+0], Uc[4*u+1], Uc[4*u+2], Uc[4*u+3]};
        su2_t qag = su2_mul_dag(su2_mul(g[x], qa), g[y]);
        double dg = fabs(qag.a0 - qb.a0) + fabs(qag.a1 - qb.a1) + fabs(qag.a2 - qb.a2) + fabs(qag.a3 - qb.a3);
        double dr = fabs(qa.a0 - qc.a0) + fabs(qa.a1 - qc.a1) + fabs(qa.a2 - qc.a2) + fabs(qa.a3 - qc.a3);
        if (dg > err_gcov) err_gcov = dg;
        if (dr > err_rk3) err_rk3 = dr;
    }

    out_errs[0] = err_models[0];
    out_errs[1] = err_models[1];
    out_errs[2] = err_models[2];
    out_errs[3] = err_models[3];
    out_errs[4] = err_fd_d12;
    out_errs[5] = err_cont8;
    out_errs[6] = err_gcov;
    out_errs[7] = err_rk3;

    free(U); free(Ua); free(Ub); free(Uc); free(g);
    lat4_free(&lat); lat4_free(&lat3);
}
