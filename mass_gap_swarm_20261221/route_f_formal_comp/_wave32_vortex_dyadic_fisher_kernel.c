/*
 * _wave32_vortex_dyadic_fisher_kernel.c
 *
 * Wave 32 Outside-the-Box Pillar-4 C Kernel (Tracks Omega-4 & Omega-3):
 *   - Part A (Track Omega-4): Exact 4D 't Hooft Magnetic-Twist / Center-Vortex Free Energy
 *       Delta F_twist(r, b) / (s*t) = -log(Z_twist / Z_untw) / (s*t)
 *       via exact lambda-seam thermodynamic integration on r x r x s x t lattices:
 *         action_id = 0: 4D SU(2) Wilson       (seam weight exp(b*(1-2*lam)*W_p))
 *         action_id = 1: 4D SU(2) Heat-Kernel  (seam weight K_b(U_p)^(1-lam) K_b(-U_p)^lam)
 *         action_id = 2: 4D U(1) Wilson        (smooth continuous flux twist cos(th_p - sgn*lam*pi))
 *         action_id = 3: TRUE 4D O(2) Wilson   (ordered start + det_lines, smooth flux twist!)
 *       Includes ST1 exact 2-seam gauge-invariance & single-link staple-vs-full-action self-test!
 *   - Part B (Track Omega-4): Direct `WILSON_DYADIC_MOMENTUM` (#50) Benchmark:
 *       (1) Single-cube vacuum pressure above bulk p_3(1/2, 1, 1; b, r) via exact plaquette
 *           difference on (r/2, r, r, 2r) vs bulk (2r, 2r, 2r, 2r);
 *       (2) Zero-momentum electric-neutral cube gap G^0_0(1, 1, 1; b, r) on (r, r, r, 2r).
 *   - Part C (Track Omega-3): Specific-Heat Peak C_V^max & Fisher-Zero Retreat Across Actions on L^4:
 *         act = 0: 4D SU(2) Pure Wilson  (c1 =  0.0)
 *         act = 1: 4D SU(2) Heat-Kernel  (exact dS/db & d^2S/db^2!)
 *         act = 2: 4D SU(2) Iwasaki      (c1 = -0.331,    c0 =  3.648)
 *         act = 3: 4D SU(2) DBW2         (c1 = -1.4088,   c0 = 12.2704)
 *       Includes ST2 exact 18-rectangle staple-vs-full-action difference check to 1e-15!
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
    uint64_t x = seed ^ 0x6a9d23f18c7b4053ULL;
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

/* ======================= Group Algebra & Exact Heat-Kernel K_b ======================= */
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

/* Exact SU(2) Heat-Kernel K_b(tau) + exact 1st & 2nd b-derivatives of log K_b(tau) */
#define HK_KMAX 44

typedef struct {
    double b;
    int kmax;
    double c0[HK_KMAX + 1]; /* (k+1) exp(-k(k+2)/(2b)) */
    double c1[HK_KMAX + 1]; /* dc0/db */
    double c2[HK_KMAX + 1]; /* d^2 c0/db^2 */
} hk_tab_t;

static void hk_tab_init(hk_tab_t *t, double b) {
    t->b = b;
    t->kmax = 0;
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
}

static inline double hk_eval_clenshaw(const double *c, int kmax, double tau) {
    double x2 = 2.0 * tau, b1 = 0.0, b2 = 0.0;
    for (int k = kmax; k >= 0; k--) {
        double b0 = c[k] + x2 * b1 - b2;
        b2 = b1; b1 = b0;
    }
    return b1;
}

static inline double hk_logw(const hk_tab_t *t, double tau) {
    if (t->b <= 1e-12) return 0.0;
    if (tau >  1.0) tau =  1.0;
    if (tau < -1.0) tau = -1.0;
    double K = hk_eval_clenshaw(t->c0, t->kmax, tau);
    return (K > 1e-300) ? log(K) : -700.0;
}

static inline void hk_logw_d12(const hk_tab_t *t, double tau, double *out_d1, double *out_d2) {
    if (t->b <= 1e-12) { *out_d1 = 0.0; *out_d2 = 0.0; return; }
    if (tau >  1.0) tau =  1.0;
    if (tau < -1.0) tau = -1.0;
    double K  = hk_eval_clenshaw(t->c0, t->kmax, tau);
    double K1 = hk_eval_clenshaw(t->c1, t->kmax, tau);
    double K2 = hk_eval_clenshaw(t->c2, t->kmax, tau);
    if (K < 1e-300) { *out_d1 = 0.0; *out_d2 = 0.0; return; }
    double r1 = K1 / K;
    *out_d1 = r1;
    *out_d2 = K2 / K - r1 * r1;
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

/* ======================= Anisotropic 4D Lattice ======================= */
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

static void measure_o2_det_lines(const lat4_t *lat, const o2_t *U, double det_avg[4]) {
    for (int mu = 0; mu < 4; mu++) {
        double sum = 0.0;
        int cnt = 0, Lmu = lat->L[mu];
        for (int x = 0; x < lat->V; x++) {
            if (lat->coords[4*x + mu] != 0) continue;
            int s = 0, cur = x;
            for (int k = 0; k < Lmu; k++) { s ^= U[4*cur + mu].s; cur = lat->up[4*cur + mu]; }
            sum += (s == 0) ? 1.0 : -1.0;
            cnt++;
        }
        det_avg[mu] = sum / (double)cnt;
    }
}

/* =========================================================================
 * PART A: 4D 't HOOFT MAGNETIC-TWIST / CENTER-VORTEX FREE ENERGY
 * ========================================================================= */
/* Return seam sign at anchored (0,1)-plaquette site x:
 *   n_seams == 1: +1 at (x0==0 && x1==0), else 0
 *   n_seams == 2: +1 at (x0==0 && x1==0), -1 at (x0==L0/2 && x1==0), else 0
 * (For SU(2), both +1 and -1 seams carry the same Z_2 factor 1 - 2*lam;
 *  for U(1)/O(2), +/-1 seams carry +/-lam*pi so 2-seam is an EXACT pure gauge transform!)
 */
static inline int seam_sign_01(const lat4_t *lat, int x, int n_seams) {
    int x0 = lat->coords[4*x + 0], x1 = lat->coords[4*x + 1];
    if (x1 != 0) return 0;
    if (x0 == 0) return +1;
    if (n_seams == 2 && x0 == lat->L[0] / 2) return -1;
    return 0;
}

/* For link u=(x,mu) and staple in plane (mu,nu) with side (0=fwd, 1=bwd),
 * find the anchor site of the plaquette and whether link u traverses the
 * canonical (0,1)-plaquette P = U(a,0) U(a+0,1) U(a+1,0)^-1 U(a,1)^-1
 * FORWARDS (+1) or BACKWARDS (-1). Returns 0 if not a (0,1) seam plaquette!
 */
static inline int link_seam_dir(const lat4_t *lat, int x, int mu, int nu, int is_bwd, int n_seams) {
    if (!((mu == 0 && nu == 1) || (mu == 1 && nu == 0))) return 0;
    int anchor, orient;
    if (mu == 0 && nu == 1) {
        if (!is_bwd) { anchor = x;                   orient = +1; } /* U(x,0) is bottom edge of P(x) -> fwd */
        else         { anchor = lat->dn[4*x + 1];    orient = -1; } /* U(x,0) is top edge of P(x-1)  -> bwd */
    } else { /* mu == 1, nu == 0 */
        if (!is_bwd) { anchor = x;                   orient = -1; } /* U(x,1) is left edge of P(x)   -> bwd */
        else         { anchor = lat->dn[4*x + 0];    orient = +1; } /* U(x,1) is right edge of P(x-0)-> fwd */
    }
    int ss = seam_sign_01(lat, anchor, n_seams);
    return ss * orient;
}

static void sweep_vortex_su2_wilson(const lat4_t *lat, su2_t *U, double b, double lam, int n_seams, rng_t *rng) {
    double c_seam = 1.0 - 2.0 * lam;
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
            double cf = (link_seam_dir(lat, x, mu, nu, 0, n_seams) != 0) ? c_seam : 1.0;
            double cb = (link_seam_dir(lat, x, mu, nu, 1, n_seams) != 0) ? c_seam : 1.0;
            H = su2_add(H, su2_add(su2_scale(Wf, cf), su2_scale(Wb, cb)));
        }
        double n = su2_norm(H);
        if (n < 1e-14 || b < 1e-12) U[u] = su2_sample_hb(rng, 0.0);
        else U[u] = su2_mul(su2_sample_hb(rng, b * n), su2_scale(H, 1.0 / n));
    }
}

static void sweep_vortex_su2_hk(const lat4_t *lat, su2_t *U, const hk_tab_t *hk, double lam, int n_seams, rng_t *rng, double *acc, double *tot) {
    double b_prop = (hk->b > 1e-12) ? (hk->b + 1.0 / 12.0) : 0.0;
    double c_seam = 1.0 - 2.0 * lam;
    for (int p = 0; p < 2; p++)
    for (int mu = 0; mu < 4; mu++)
    for (int x = 0; x < lat->V; x++) {
        if (lat->par[x] != p) continue;
        int u = 4 * x + mu;
        int xpm = lat->up[4*x + mu];
        su2_t W[6];
        int is_s[6];
        su2_t H = {0.0, 0.0, 0.0, 0.0};
        double S_old = 0.0;
        int sj = 0;
        for (int nu = 0; nu < 4; nu++) {
            if (nu == mu) continue;
            int xpn = lat->up[4*x + nu];
            su2_t Wf = su2_dag(su2_mul_dag(su2_mul_dag(U[4*xpm + nu], U[4*xpn + mu]), U[4*x + nu]));
            int xmn = lat->dn[4*x + nu], xpmmn = lat->dn[4*xpm + nu];
            su2_t Wb = su2_dag(su2_mul(su2_mul_dag(su2_dag(U[4*xpmmn + nu]), U[4*xmn + mu]), U[4*xmn + nu]));
            int sf = (link_seam_dir(lat, x, mu, nu, 0, n_seams) != 0);
            int sb = (link_seam_dir(lat, x, mu, nu, 1, n_seams) != 0);
            W[sj] = Wf; is_s[sj] = sf; sj++;
            W[sj] = Wb; is_s[sj] = sb; sj++;
            H = su2_add(H, su2_scale(Wf, sf ? b_prop * c_seam : b_prop));
            H = su2_add(H, su2_scale(Wb, sb ? b_prop * c_seam : b_prop));
            double tf = su2_dot(U[u], Wf), tb = su2_dot(U[u], Wb);
            S_old += sf ? ((1.0 - lam) * hk_logw(hk, tf) + lam * hk_logw(hk, -tf)) : hk_logw(hk, tf);
            S_old += sb ? ((1.0 - lam) * hk_logw(hk, tb) + lam * hk_logw(hk, -tb)) : hk_logw(hk, tb);
        }
        double nH = su2_norm(H);
        su2_t Up = (nH < 1e-14) ? su2_sample_hb(rng, 0.0) : su2_mul(su2_sample_hb(rng, nH), su2_scale(H, 1.0 / nH));
        double S_new = 0.0;
        for (int j = 0; j < 6; j++) {
            double tj = su2_dot(Up, W[j]);
            S_new += is_s[j] ? ((1.0 - lam) * hk_logw(hk, tj) + lam * hk_logw(hk, -tj)) : hk_logw(hk, tj);
        }
        double dE = (S_new - su2_dot(Up, H)) - (S_old - su2_dot(U[u], H));
        (*tot) += 1.0;
        if (dE >= 0.0 || rng_u01(rng) < exp(dE)) { U[u] = Up; (*acc) += 1.0; }
    }
}

static void sweep_vortex_u1(const lat4_t *lat, double *U, double b, double lam, int n_seams, rng_t *rng) {
    double phi = lam * M_PI;
    for (int p = 0; p < 2; p++)
    for (int mu = 0; mu < 4; mu++)
    for (int x = 0; x < lat->V; x++) {
        if (lat->par[x] != p) continue;
        int u = 4 * x + mu;
        int xpm = lat->up[4*x + mu];
        double Hc = 0.0, Hs = 0.0;
        for (int nu = 0; nu < 4; nu++) {
            if (nu == mu) continue;
            int xpn = lat->up[4*x + nu];
            int xmn = lat->dn[4*x + nu], xpmmn = lat->dn[4*xpm + nu];
            /* P_f = U(x,mu) + W_f where W_f = U(x+mu,nu) - U(x+nu,mu) - U(x,nu) */
            double wf = U[4*xpm + nu] - U[4*xpn + mu] - U[4*x + nu];
            /* P_b = U(x,mu) + W_b where W_b = -U(x+mu-nu,nu) - U(x-nu,mu) + U(x-nu,nu) */
            double wb = -U[4*xpmmn + nu] - U[4*xmn + mu] + U[4*xmn + nu];
            int df = link_seam_dir(lat, x, mu, nu, 0, n_seams);
            int db = link_seam_dir(lat, x, mu, nu, 1, n_seams);
            /* cos(U + wf - df*phi): peak at U = df*phi - wf */
            double af = df * phi - wf;
            double ab = db * phi - wb;
            Hc += cos(af) + cos(ab);
            Hs += sin(af) + sin(ab);
        }
        double kap = b * sqrt(Hc * Hc + Hs * Hs);
        double ang = (kap > 1e-14) ? atan2(Hs, Hc) : 0.0;
        U[u] = wrap_pi(ang + sample_vonmises(rng, kap));
    }
}

static void sweep_vortex_o2(const lat4_t *lat, o2_t *U, double b, double lam, int n_seams, rng_t *rng) {
    double phi = lam * M_PI;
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
            int xmn = lat->dn[4*x + nu], xpmmn = lat->dn[4*xpm + nu];
            o2_t Wf = o2_mul(o2_mul(U[4*xpm + nu], o2_inv(U[4*xpn + mu])), o2_inv(U[4*x + nu]));
            o2_t Wb = o2_mul(o2_mul(o2_inv(U[4*xpmmn + nu]), o2_inv(U[4*xmn + mu])), U[4*xmn + nu]);
            int df = link_seam_dir(lat, x, mu, nu, 0, n_seams);
            int db = link_seam_dir(lat, x, mu, nu, 1, n_seams);
            if (df != 0) Wf.th = wrap_pi(Wf.th - df * phi);
            if (db != 0) { if (U[4*xmn + nu].s) db = -db; Wb.th = wrap_pi(Wb.th - db * phi); }
            o2_add_field(H, Wf, b);
            o2_add_field(H, Wb, b);
        }
        U[u] = o2_sample_from_vec(rng, H);
    }
}

/* Self-test ST1: Verify exact single-link staple vs full twisted action difference to <1e-13
 * for ALL 4 action_ids (including U(1) & TRUE O(2) +/-phi seam orientations!) AND exact 2-seam
 * gauge invariance! Returns max_err[4] = [err_su2, err_u1, err_o2, err_2seam_gauge].
 */
void test_wave32_vortex_exact(uint64_t seed, double *out_errs /* [4] */) {
    lat4_t lat;
    lat4_init(&lat, 4, 4, 2, 2);
    rng_t rng; rng_init(&rng, seed);
    double b = 1.7, lam = 0.37, phi = lam * M_PI;

    /* 1. SU(2) Wilson staple check on all links touching seam plaquette (0,0,0,0) */
    su2_t *Us = (su2_t *)malloc((size_t)4 * lat.V * sizeof(su2_t));
    for (int u = 0; u < 4 * lat.V; u++) Us[u] = su2_sample_hb(&rng, 0.0);
    double err_su2 = 0.0;
    for (int trial = 0; trial < 20; trial++) {
        int x = (int)(rng_u64(&rng) % (uint64_t)lat.V);
        if (trial < 4) x = (trial == 0) ? l4_idx(lat.L, 0, 0, 0, 0)
                         : (trial == 1) ? l4_idx(lat.L, 1, 0, 0, 0)
                         : (trial == 2) ? l4_idx(lat.L, 0, 1, 0, 0)
                                        : l4_idx(lat.L, 2, 0, 0, 0);
        int mu = trial & 1;
        int u = 4 * x + mu;
        su2_t u_old = Us[u], u_new = su2_sample_hb(&rng, 0.0);
        /* Full action difference */
        double S1 = 0.0, S2 = 0.0;
        for (int pass = 0; pass < 2; pass++) {
            Us[u] = (pass == 0) ? u_old : u_new;
            double S = 0.0;
            for (int y = 0; y < lat.V; y++)
            for (int a = 0; a < 4; a++)
            for (int c = a + 1; c < 4; c++) {
                int ypa = lat.up[4*y + a], ypc = lat.up[4*y + c];
                su2_t P = su2_mul_dag(su2_mul_dag(su2_mul(Us[4*y+a], Us[4*ypa+c]), Us[4*ypc+a]), Us[4*y+c]);
                double mult = (a == 0 && c == 1 && seam_sign_01(&lat, y, 2) != 0) ? (1.0 - 2.0 * lam) : 1.0;
                S += b * mult * P.a0;
            }
            if (pass == 0) S1 = S; else S2 = S;
        }
        Us[u] = u_old;
        /* Staple field H */
        int xpm = lat.up[4*x + mu];
        su2_t H = {0,0,0,0};
        for (int nu = 0; nu < 4; nu++) {
            if (nu == mu) continue;
            int xpn = lat.up[4*x + nu], xmn = lat.dn[4*x + nu], xpmmn = lat.dn[4*xpm + nu];
            su2_t Wf = su2_dag(su2_mul_dag(su2_mul_dag(Us[4*xpm + nu], Us[4*xpn + mu]), Us[4*x + nu]));
            su2_t Wb = su2_dag(su2_mul(su2_mul_dag(su2_dag(Us[4*xpmmn + nu]), Us[4*xmn + mu]), Us[4*xmn + nu]));
            double cf = (link_seam_dir(&lat, x, mu, nu, 0, 2) != 0) ? (1.0 - 2.0 * lam) : 1.0;
            double cb = (link_seam_dir(&lat, x, mu, nu, 1, 2) != 0) ? (1.0 - 2.0 * lam) : 1.0;
            H = su2_add(H, su2_add(su2_scale(Wf, cf), su2_scale(Wb, cb)));
        }
        double dS_st = b * (su2_dot(u_new, H) - su2_dot(u_old, H));
        double e = fabs((S2 - S1) - dS_st);
        if (e > err_su2) err_su2 = e;
    }

    /* 2. U(1) staple check + exact 2-seam gauge invariance */
    double *Uu = (double *)malloc((size_t)4 * lat.V * sizeof(double));
    for (int u = 0; u < 4 * lat.V; u++) Uu[u] = (2.0 * rng_u01(&rng) - 1.0) * M_PI;
    double err_u1 = 0.0;
    for (int trial = 0; trial < 20; trial++) {
        int x = (trial == 0) ? l4_idx(lat.L, 0, 0, 0, 0)
              : (trial == 1) ? l4_idx(lat.L, 1, 0, 0, 0)
              : (trial == 2) ? l4_idx(lat.L, 0, 1, 0, 0)
              : (trial == 3) ? l4_idx(lat.L, 2, 0, 0, 0)
              : (trial == 4) ? l4_idx(lat.L, 3, 0, 0, 0)
              : (trial == 5) ? l4_idx(lat.L, 2, 1, 0, 0)
                             : (int)(rng_u64(&rng) % (uint64_t)lat.V);
        int mu = trial & 1;
        int u = 4 * x + mu;
        double u_old = Uu[u], u_new = (2.0 * rng_u01(&rng) - 1.0) * M_PI;
        double S1 = 0.0, S2 = 0.0;
        for (int pass = 0; pass < 2; pass++) {
            Uu[u] = (pass == 0) ? u_old : u_new;
            double S = 0.0;
            for (int y = 0; y < lat.V; y++)
            for (int a = 0; a < 4; a++)
            for (int c = a + 1; c < 4; c++) {
                int ypa = lat.up[4*y + a], ypc = lat.up[4*y + c];
                double th = Uu[4*y+a] + Uu[4*ypa+c] - Uu[4*ypc+a] - Uu[4*y+c];
                int ss = (a == 0 && c == 1) ? seam_sign_01(&lat, y, 2) : 0;
                S += b * cos(th - ss * phi);
            }
            if (pass == 0) S1 = S; else S2 = S;
        }
        Uu[u] = u_old;
        int xpm = lat.up[4*x + mu];
        double Hc = 0.0, Hs = 0.0;
        for (int nu = 0; nu < 4; nu++) {
            if (nu == mu) continue;
            int xpn = lat.up[4*x + nu], xmn = lat.dn[4*x + nu], xpmmn = lat.dn[4*xpm + nu];
            double wf = Uu[4*xpm + nu] - Uu[4*xpn + mu] - Uu[4*x + nu];
            double wb = -Uu[4*xpmmn + nu] - Uu[4*xmn + mu] + Uu[4*xmn + nu];
            int df = link_seam_dir(&lat, x, mu, nu, 0, 2);
            int db = link_seam_dir(&lat, x, mu, nu, 1, 2);
            double af = df * phi - wf, ab = db * phi - wb;
            Hc += cos(af) + cos(ab); Hs += sin(af) + sin(ab);
        }
        double dS_st = b * ((Hc * cos(u_new) + Hs * sin(u_new)) - (Hc * cos(u_old) + Hs * sin(u_old)));
        double e = fabs((S2 - S1) - dS_st);
        if (e > err_u1) err_u1 = e;
    }

    /* 3. TRUE O(2) staple check (exact for BOTH s=0 and s=1!) */
    o2_t *Uo = (o2_t *)malloc((size_t)4 * lat.V * sizeof(o2_t));
    for (int u = 0; u < 4 * lat.V; u++) Uo[u] = (o2_t){ (rng_u01(&rng) < 0.5) ? 0 : 1, (2.0*rng_u01(&rng) - 1.0)*M_PI };
    double err_o2 = 0.0;
    for (int trial = 0; trial < 20; trial++) {
        int x = (trial == 0) ? l4_idx(lat.L, 0, 0, 0, 0)
              : (trial == 1) ? l4_idx(lat.L, 1, 0, 0, 0)
              : (trial == 2) ? l4_idx(lat.L, 0, 1, 0, 0)
              : (trial == 3) ? l4_idx(lat.L, 2, 0, 0, 0)
              : (trial == 4) ? l4_idx(lat.L, 3, 0, 0, 0)
              : (trial == 5) ? l4_idx(lat.L, 2, 1, 0, 0)
                             : (int)(rng_u64(&rng) % (uint64_t)lat.V);
        int mu = trial & 1;
        int u = 4 * x + mu;
        o2_t u_old = Uo[u];
        o2_t u_new = (o2_t){ (rng_u01(&rng) < 0.5) ? 0 : 1, (2.0*rng_u01(&rng) - 1.0)*M_PI };
        double S1 = 0.0, S2 = 0.0;
        for (int pass = 0; pass < 2; pass++) {
            Uo[u] = (pass == 0) ? u_old : u_new;
            double S = 0.0;
            for (int y = 0; y < lat.V; y++)
            for (int a = 0; a < 4; a++)
            for (int c = a + 1; c < 4; c++) {
                int ypa = lat.up[4*y + a], ypc = lat.up[4*y + c];
                o2_t P = o2_mul(o2_mul(o2_mul(Uo[4*y+a], Uo[4*ypa+c]), o2_inv(Uo[4*ypc+a])), o2_inv(Uo[4*y+c]));
                int ss = (a == 0 && c == 1) ? seam_sign_01(&lat, y, 2) : 0;
                if (P.s == 0) S += b * cos(P.th - ss * phi);
            }
            if (pass == 0) S1 = S; else S2 = S;
        }
        Uo[u] = u_old;
        int xpm = lat.up[4*x + mu];
        double H[4] = {0,0,0,0};
        for (int nu = 0; nu < 4; nu++) {
            if (nu == mu) continue;
            int xpn = lat.up[4*x + nu], xmn = lat.dn[4*x + nu], xpmmn = lat.dn[4*xpm + nu];
            o2_t Wf = o2_mul(o2_mul(Uo[4*xpm + nu], o2_inv(Uo[4*xpn + mu])), o2_inv(Uo[4*x + nu]));
            o2_t Wb = o2_mul(o2_mul(o2_inv(Uo[4*xpmmn + nu]), o2_inv(Uo[4*xmn + mu])), Uo[4*xmn + nu]);
            int df = link_seam_dir(&lat, x, mu, nu, 0, 2);
            int db = link_seam_dir(&lat, x, mu, nu, 1, 2);
            if (df != 0) Wf.th = wrap_pi(Wf.th - df * phi);
            if (db != 0) { if (Uo[4*xmn + nu].s) db = -db; Wb.th = wrap_pi(Wb.th - db * phi); }
            o2_add_field(H, Wf, b);
            o2_add_field(H, Wb, b);
        }
        double d_old = (u_old.s == 0) ? (H[0]*cos(u_old.th) + H[1]*sin(u_old.th)) : (H[2]*cos(u_old.th) + H[3]*sin(u_old.th));
        double d_new = (u_new.s == 0) ? (H[0]*cos(u_new.th) + H[1]*sin(u_new.th)) : (H[2]*cos(u_new.th) + H[3]*sin(u_new.th));
        double e = fabs((S2 - S1) - (d_new - d_old));
        if (e > err_o2) err_o2 = e;
    }

    /* 4. Exact 2-seam Z_2 gauge invariance check on SU(2) at lam=1:
     * flipping U(x, 1) -> -U(x, 1) for x0 in [1, L0/2] at x1=0 maps S(lam=1, 2-seam) IDENTICALLY to S(lam=0)! */
    double S_untw = 0.0, S_2seam_flipped = 0.0;
    for (int y = 0; y < lat.V; y++)
    for (int a = 0; a < 4; a++)
    for (int c = a + 1; c < 4; c++) {
        int ypa = lat.up[4*y + a], ypc = lat.up[4*y + c];
        su2_t P = su2_mul_dag(su2_mul_dag(su2_mul(Us[4*y+a], Us[4*ypa+c]), Us[4*ypc+a]), Us[4*y+c]);
        S_untw += b * P.a0;
    }
    for (int y = 0; y < lat.V; y++) {
        int x0 = lat.coords[4*y + 0], x1 = lat.coords[4*y + 1];
        if (x1 == 0 && x0 >= 1 && x0 <= lat.L[0] / 2) Us[4*y + 1] = su2_scale(Us[4*y + 1], -1.0);
    }
    for (int y = 0; y < lat.V; y++)
    for (int a = 0; a < 4; a++)
    for (int c = a + 1; c < 4; c++) {
        int ypa = lat.up[4*y + a], ypc = lat.up[4*y + c];
        su2_t P = su2_mul_dag(su2_mul_dag(su2_mul(Us[4*y+a], Us[4*ypa+c]), Us[4*ypc+a]), Us[4*y+c]);
        double mult = (a == 0 && c == 1 && seam_sign_01(&lat, y, 2) != 0) ? -1.0 : 1.0;
        S_2seam_flipped += b * mult * P.a0;
    }
    double err_2s = fabs(S_untw - S_2seam_flipped);

    out_errs[0] = err_su2; out_errs[1] = err_u1; out_errs[2] = err_o2; out_errs[3] = err_2s;
    free(Us); free(Uu); free(Uo); lat4_free(&lat);
}

/* Main vortex seam integrator chain:
 *   action_id: 0=SU(2)_Wilson, 1=SU(2)_HK, 2=U(1)_Wilson, 3=TRUE_O(2)_Wilson (ordered start!)
 *   out_res[7]: [dF_dlam_per_area, avg_bulk_plaq, acc_rate, det0, det1, det2, triv_frac]
 */
void run_vortex_seam_chain(
    int action_id, int r, int s, int t, double b, double lam, int n_seams,
    int n_therm, int n_meas, int n_skip, uint64_t seed, double *out_res
) {
    lat4_t lat;
    lat4_init(&lat, r, r, s, t);
    rng_t rng; rng_init(&rng, seed);
    double area = (double)(s * t);
    double dF_sum = 0.0, pl_sum = 0.0, acc = 0.0, tot = 0.0;
    double det_sum[4] = {0,0,0,0}, triv_sum = 0.0;
    int total = n_therm + n_meas * n_skip;

    if (action_id == 0 || action_id == 1) {
        hk_tab_t hk;
        if (action_id == 1) hk_tab_init(&hk, b);
        su2_t *U = (su2_t *)malloc((size_t)4 * lat.V * sizeof(su2_t));
        for (int u = 0; u < 4 * lat.V; u++) U[u] = (su2_t){1.0, 0.0, 0.0, 0.0};
        for (int sw = 0; sw < total; sw++) {
            if (action_id == 0) { sweep_vortex_su2_wilson(&lat, U, b, lam, n_seams, &rng); acc += 1.0; tot += 1.0; }
            else                { sweep_vortex_su2_hk(&lat, U, &hk, lam, n_seams, &rng, &acc, &tot); }
            if (sw >= n_therm && ((sw - n_therm) % n_skip == 0)) {
                double df = 0.0, sp = 0.0;
                for (int x = 0; x < lat.V; x++) {
                    int ss = seam_sign_01(&lat, x, n_seams);
                    if (ss != 0) {
                        int xp0 = lat.up[4*x + 0], xp1 = lat.up[4*x + 1];
                        su2_t P = su2_mul_dag(su2_mul_dag(su2_mul(U[4*x+0], U[4*xp0+1]), U[4*xp1+0]), U[4*x+1]);
                        if (action_id == 0) df += 2.0 * b * P.a0;
                        else                df += hk_logw(&hk, P.a0) - hk_logw(&hk, -P.a0);
                    }
                    for (int a = 0; a < 4; a++)
                    for (int c = a + 1; c < 4; c++) {
                        int ypa = lat.up[4*x + a], ypc = lat.up[4*x + c];
                        su2_t P = su2_mul_dag(su2_mul_dag(su2_mul(U[4*x+a], U[4*ypa+c]), U[4*ypc+a]), U[4*x+c]);
                        sp += P.a0;
                    }
                }
                dF_sum += df / area;
                pl_sum += sp / (6.0 * (double)lat.V);
            }
        }
        free(U);
    } else if (action_id == 2) {
        double phi = lam * M_PI;
        double *U = (double *)calloc((size_t)4 * lat.V, sizeof(double));
        /* Initialize smooth classical flux configuration with seam at (x0=0, x1=0) for exact global minimum! */
        if (n_seams == 1) {
            double q = phi / (double)(r * r);
            for (int x = 0; x < lat.V; x++) {
                int i0 = (lat.coords[4*x + 0] + r - 1) % r;
                int i1 = (lat.coords[4*x + 1] + r - 1) % r;
                U[4*x + 1] = -q * (double)i0;
                if (i0 == r - 1) U[4*x + 0] = q * (double)r * (double)i1;
            }
        }
        for (int sw = 0; sw < total; sw++) {
            sweep_vortex_u1(&lat, U, b, lam, n_seams, &rng);
            acc += 1.0; tot += 1.0;
            if (sw >= n_therm && ((sw - n_therm) % n_skip == 0)) {
                double df = 0.0, sp = 0.0;
                for (int x = 0; x < lat.V; x++) {
                    int ss = seam_sign_01(&lat, x, n_seams);
                    if (ss != 0) {
                        int xp0 = lat.up[4*x + 0], xp1 = lat.up[4*x + 1];
                        double th = U[4*x+0] + U[4*xp0+1] - U[4*xp1+0] - U[4*x+1];
                        df += -ss * M_PI * b * sin(th - ss * phi);
                    }
                    for (int a = 0; a < 4; a++)
                    for (int c = a + 1; c < 4; c++) {
                        int ypa = lat.up[4*x + a], ypc = lat.up[4*x + c];
                        sp += cos(U[4*x+a] + U[4*ypa+c] - U[4*ypc+a] - U[4*x+c]);
                    }
                }
                dF_sum += df / area;
                pl_sum += sp / (6.0 * (double)lat.V);
            }
        }
        free(U);
    } else {
        double phi = lam * M_PI;
        o2_t *U = (o2_t *)calloc((size_t)4 * lat.V, sizeof(o2_t));
        /* Ordered trivial-det start with smooth classical flux centered on seam (x0=0, x1=0)! */
        if (n_seams == 1) {
            double q = phi / (double)(r * r);
            for (int x = 0; x < lat.V; x++) {
                int i0 = (lat.coords[4*x + 0] + r - 1) % r;
                int i1 = (lat.coords[4*x + 1] + r - 1) % r;
                U[4*x + 1] = (o2_t){0, wrap_pi(-q * (double)i0)};
                if (i0 == r - 1) U[4*x + 0] = (o2_t){0, wrap_pi(q * (double)r * (double)i1)};
            }
        }
        for (int sw = 0; sw < total; sw++) {
            sweep_vortex_o2(&lat, U, b, lam, n_seams, &rng);
            acc += 1.0; tot += 1.0;
            if (sw >= n_therm && ((sw - n_therm) % n_skip == 0)) {
                double df = 0.0, sp = 0.0;
                for (int x = 0; x < lat.V; x++) {
                    int ss = seam_sign_01(&lat, x, n_seams);
                    if (ss != 0) {
                        int xp0 = lat.up[4*x + 0], xp1 = lat.up[4*x + 1];
                        o2_t P = o2_mul(o2_mul(o2_mul(U[4*x+0], U[4*xp0+1]), o2_inv(U[4*xp1+0])), o2_inv(U[4*x+1]));
                        if (P.s == 0) df += -ss * M_PI * b * sin(P.th - ss * phi);
                    }
                    for (int a = 0; a < 4; a++)
                    for (int c = a + 1; c < 4; c++) {
                        int ypa = lat.up[4*x + a], ypc = lat.up[4*x + c];
                        o2_t P = o2_mul(o2_mul(o2_mul(U[4*x+a], U[4*ypa+c]), o2_inv(U[4*ypc+a])), o2_inv(U[4*x+c]));
                        if (P.s == 0) sp += cos(P.th);
                    }
                }
                dF_sum += df / area;
                pl_sum += sp / (6.0 * (double)lat.V);
                double dl[4];
                measure_o2_det_lines(&lat, U, dl);
                int is_triv = 1;
                for (int mu = 0; mu < 4; mu++) { det_sum[mu] += dl[mu]; if (dl[mu] <= 0.5) is_triv = 0; }
                if (is_triv) triv_sum += 1.0;
            }
        }
        free(U);
    }

    double inv = 1.0 / (double)n_meas;
    out_res[0] = dF_sum * inv;
    out_res[1] = pl_sum * inv;
    out_res[2] = acc / fmax(1.0, tot);
    out_res[3] = det_sum[0] * inv;
    out_res[4] = det_sum[1] * inv;
    out_res[5] = det_sum[2] * inv;
    out_res[6] = triv_sum * inv;
    lat4_free(&lat);
}

/* =========================================================================
 * PART B: `WILSON_DYADIC_MOMENTUM` (#50) PRESSURE p_3(1/2,1,1) & G^0_0(1,1,1)
 * ========================================================================= */
/* Measure average plaquette on arbitrary (L0,L1,L2,L3) for group_id 0=SU(2), 1=U(1), 2=O(2) */
void run_dyadic_plaq_chain(
    int group_id, int L0, int L1, int L2, int L3, double b,
    int n_therm, int n_meas, int n_skip, uint64_t seed, double *out_res /* [4] */
) {
    lat4_t lat;
    lat4_init(&lat, L0, L1, L2, L3);
    rng_t rng; rng_init(&rng, seed);
    double sp = 0.0, sp2 = 0.0, triv_sum = 0.0, alice_sum = 0.0;
    int total = n_therm + n_meas * n_skip;

    if (group_id == 0) {
        su2_t *U = (su2_t *)malloc((size_t)4 * lat.V * sizeof(su2_t));
        for (int u = 0; u < 4 * lat.V; u++) U[u] = (su2_t){1.0, 0.0, 0.0, 0.0};
        for (int sw = 0; sw < total; sw++) {
            sweep_vortex_su2_wilson(&lat, U, b, 0.0, 0, &rng);
            if (sw >= n_therm && ((sw - n_therm) % n_skip == 0)) {
                double p = 0.0;
                for (int x = 0; x < lat.V; x++)
                for (int a = 0; a < 4; a++)
                for (int c = a + 1; c < 4; c++) {
                    int ypa = lat.up[4*x + a], ypc = lat.up[4*x + c];
                    su2_t P = su2_mul_dag(su2_mul_dag(su2_mul(U[4*x+a], U[4*ypa+c]), U[4*ypc+a]), U[4*x+c]);
                    p += P.a0;
                }
                p /= (6.0 * (double)lat.V);
                sp += p; sp2 += p * p;
            }
        }
        free(U);
    } else if (group_id == 1) {
        double *U = (double *)calloc((size_t)4 * lat.V, sizeof(double));
        for (int sw = 0; sw < total; sw++) {
            sweep_vortex_u1(&lat, U, b, 0.0, 0, &rng);
            if (sw >= n_therm && ((sw - n_therm) % n_skip == 0)) {
                double p = 0.0;
                for (int x = 0; x < lat.V; x++)
                for (int a = 0; a < 4; a++)
                for (int c = a + 1; c < 4; c++) {
                    int ypa = lat.up[4*x + a], ypc = lat.up[4*x + c];
                    p += cos(U[4*x+a] + U[4*ypa+c] - U[4*ypc+a] - U[4*x+c]);
                }
                p /= (6.0 * (double)lat.V);
                sp += p; sp2 += p * p;
            }
        }
        free(U);
    } else {
        o2_t *U = (o2_t *)calloc((size_t)4 * lat.V, sizeof(o2_t));
        for (int sw = 0; sw < total; sw++) {
            sweep_vortex_o2(&lat, U, b, 0.0, 0, &rng);
            if (sw >= n_therm && ((sw - n_therm) % n_skip == 0)) {
                double p = 0.0, al = 0.0;
                for (int x = 0; x < lat.V; x++)
                for (int a = 0; a < 4; a++)
                for (int c = a + 1; c < 4; c++) {
                    int ypa = lat.up[4*x + a], ypc = lat.up[4*x + c];
                    o2_t P = o2_mul(o2_mul(o2_mul(U[4*x+a], U[4*ypa+c]), o2_inv(U[4*ypc+a])), o2_inv(U[4*x+c]));
                    if (P.s == 0) p += cos(P.th); else al += 1.0;
                }
                p /= (6.0 * (double)lat.V);
                al /= (6.0 * (double)lat.V);
                sp += p; sp2 += p * p; alice_sum += al;
                double dl[4];
                measure_o2_det_lines(&lat, U, dl);
                if (dl[0] > 0.5 && dl[1] > 0.5 && dl[2] > 0.5 && dl[3] > 0.5) triv_sum += 1.0;
            }
        }
        free(U);
    }
    double inv = 1.0 / (double)n_meas;
    out_res[0] = sp * inv;
    out_res[1] = sp2 * inv;
    out_res[2] = triv_sum * inv;
    out_res[3] = alice_sum * inv;
    lat4_free(&lat);
}

/* Measure zero-momentum electric-neutral cube correlators (0++ plaq, inv_adj Polyakov, Z_mmp)
 * on spatial cube r x r x r with clock 2r (L = (r, r, r, 2r)) for group_id 0=SU(2), 1=U(1), 2=O(2). */
static void ape_smear_3d_su2_c(const lat4_t *lat, const su2_t *U_in, su2_t *U_out, int n_sm) {
    int Nf = 4 * lat->V;
    su2_t *cur = (su2_t *)malloc((size_t)Nf * sizeof(su2_t));
    su2_t *nxt = (su2_t *)malloc((size_t)Nf * sizeof(su2_t));
    memcpy(cur, U_in, (size_t)Nf * sizeof(su2_t));
    for (int st = 0; st < n_sm; st++) {
        memcpy(nxt, cur, (size_t)Nf * sizeof(su2_t));
        for (int x = 0; x < lat->V; x++)
        for (int mu = 0; mu < 3; mu++) {
            int xpm = lat->up[4*x + mu];
            su2_t M = cur[4*x + mu];
            for (int nu = 0; nu < 3; nu++) {
                if (nu == mu) continue;
                int xpn = lat->up[4*x + nu], xmn = lat->dn[4*x + nu], xpmmn = lat->dn[4*xpm + nu];
                su2_t Sf = su2_mul_dag(su2_mul(cur[4*x + nu], cur[4*xpn + mu]), cur[4*xpm + nu]);
                su2_t Sb = su2_mul(su2_mul(su2_dag(cur[4*xmn + nu]), cur[4*xmn + mu]), cur[4*xpmmn + nu]);
                M = su2_add(M, su2_scale(su2_add(Sf, Sb), 0.5));
            }
            nxt[4*x + mu] = su2_proj(M);
        }
        su2_t *tmp = cur; cur = nxt; nxt = tmp;
    }
    memcpy(U_out, cur, (size_t)Nf * sizeof(su2_t));
    free(cur); free(nxt);
}

void run_dyadic_cube_gap_chain(
    int group_id, int r, double b,
    int n_therm, int n_meas, int n_skip, uint64_t seed,
    double *out_means /* [3] */, double *out_corrs /* [3*(r+1)] */, double *out_diag /* [3] */
) {
    int Lt = 2 * r, half = r + 1;
    lat4_t lat;
    lat4_init(&lat, r, r, r, Lt);
    rng_t rng; rng_init(&rng, seed);
    memset(out_means, 0, 3 * sizeof(double));
    memset(out_corrs, 0, (size_t)3 * half * sizeof(double));
    double sp = 0.0, triv_sum = 0.0;
    double *ops = (double *)malloc((size_t)3 * Lt * sizeof(double));
    double inv_V3 = 1.0 / (double)(r * r * r);
    double inv_A2 = 1.0 / (double)(r * r);
    int total = n_therm + n_meas * n_skip;

    if (group_id == 0) {
        su2_t *U  = (su2_t *)malloc((size_t)4 * lat.V * sizeof(su2_t));
        su2_t *Us = (su2_t *)malloc((size_t)4 * lat.V * sizeof(su2_t));
        for (int u = 0; u < 4 * lat.V; u++) U[u] = (su2_t){1.0, 0.0, 0.0, 0.0};
        for (int sw = 0; sw < total; sw++) {
            sweep_vortex_su2_wilson(&lat, U, b, 0.0, 0, &rng);
            if (sw >= n_therm && ((sw - n_therm) % n_skip == 0)) {
                double p = 0.0;
                for (int x = 0; x < lat.V; x++)
                for (int a = 0; a < 4; a++)
                for (int c = a + 1; c < 4; c++) {
                    int ypa = lat.up[4*x + a], ypc = lat.up[4*x + c];
                    p += su2_mul_dag(su2_mul_dag(su2_mul(U[4*x+a], U[4*ypa+c]), U[4*ypc+a]), U[4*x+c]).a0;
                }
                sp += p / (6.0 * (double)lat.V);
                ape_smear_3d_su2_c(&lat, U, Us, 3);
                for (int t = 0; t < Lt; t++) {
                    double o0 = 0.0, o1 = 0.0, o2 = 0.0;
                    for (int u = 0; u < r; u++)
                    for (int v = 0; v < r; v++)
                    for (int y = 0; y < r; y++) {
                        int x = l4_idx(lat.L, u, v, y, t);
                        for (int a = 0; a < 3; a++)
                        for (int c = a + 1; c < 3; c++) {
                            int xpa = lat.up[4*x+a], xpc = lat.up[4*x+c];
                            su2_t P = su2_mul_dag(su2_mul_dag(su2_mul(Us[4*x+a], Us[4*xpa+c]), Us[4*xpc+a]), Us[4*x+c]);
                            o0 += P.a0;
                        }
                    }
                    /* Adjoint Polyakov loops in all 3 spatial axes (0, 1, 2) for cubic symmetry! */
                    for (int dir = 0; dir < 3; dir++)
                    for (int a = 0; a < r; a++)
                    for (int c = 0; c < r; c++) {
                        su2_t Pl = {1,0,0,0};
                        for (int k = 0; k < r; k++) {
                            int x = (dir == 0) ? l4_idx(lat.L, k, a, c, t)
                                  : (dir == 1) ? l4_idx(lat.L, a, k, c, t)
                                               : l4_idx(lat.L, a, c, k, t);
                            Pl = su2_mul(Pl, Us[4*x + dir]);
                        }
                        o1 += 4.0 * Pl.a0 * Pl.a0 - 1.0;
                        o2 += Pl.a0; /* fundamental trace (0 in confined, order param test) */
                    }
                    ops[0*Lt + t] = o0 * (inv_V3 / 3.0);
                    ops[1*Lt + t] = o1 * (inv_A2 / 3.0);
                    ops[2*Lt + t] = o2 * (inv_A2 / 3.0);
                }
                for (int ch = 0; ch < 3; ch++) {
                    double m = 0.0;
                    for (int t = 0; t < Lt; t++) m += ops[ch*Lt + t];
                    out_means[ch] += m / (double)Lt;
                    for (int dt = 0; dt < half; dt++) {
                        double cc = 0.0;
                        for (int t = 0; t < Lt; t++) cc += ops[ch*Lt + t] * ops[ch*Lt + (t + dt) % Lt];
                        out_corrs[ch*half + dt] += cc / (double)Lt;
                    }
                }
            }
        }
        free(U); free(Us);
    } else if (group_id == 1) {
        double *U = (double *)calloc((size_t)4 * lat.V, sizeof(double));
        for (int sw = 0; sw < total; sw++) {
            sweep_vortex_u1(&lat, U, b, 0.0, 0, &rng);
            if (sw >= n_therm && ((sw - n_therm) % n_skip == 0)) {
                double p = 0.0;
                for (int x = 0; x < lat.V; x++)
                for (int a = 0; a < 4; a++)
                for (int c = a + 1; c < 4; c++) {
                    int ypa = lat.up[4*x + a], ypc = lat.up[4*x + c];
                    p += cos(U[4*x+a] + U[4*ypa+c] - U[4*ypc+a] - U[4*x+c]);
                }
                sp += p / (6.0 * (double)lat.V);
                for (int t = 0; t < Lt; t++) {
                    double o0 = 0.0, o1 = 0.0, o2 = 0.0;
                    for (int u = 0; u < r; u++)
                    for (int v = 0; v < r; v++)
                    for (int y = 0; y < r; y++) {
                        int x = l4_idx(lat.L, u, v, y, t);
                        for (int a = 0; a < 3; a++)
                        for (int c = a + 1; c < 3; c++) {
                            int xpa = lat.up[4*x+a], xpc = lat.up[4*x+c];
                            o0 += cos(U[4*x+a] + U[4*xpa+c] - U[4*xpc+a] - U[4*x+c]);
                        }
                    }
                    for (int dir = 0; dir < 3; dir++)
                    for (int a = 0; a < r; a++)
                    for (int c = 0; c < r; c++) {
                        double th = 0.0;
                        for (int k = 0; k < r; k++) {
                            int x = (dir == 0) ? l4_idx(lat.L, k, a, c, t)
                                  : (dir == 1) ? l4_idx(lat.L, a, k, c, t)
                                               : l4_idx(lat.L, a, c, k, t);
                            th += U[4*x + dir];
                        }
                        o1 += cos(2.0 * th);
                        o2 += cos(th);
                    }
                    ops[0*Lt + t] = o0 * (inv_V3 / 3.0);
                    ops[1*Lt + t] = o1 * (inv_A2 / 3.0);
                    ops[2*Lt + t] = o2 * (inv_A2 / 3.0);
                }
                for (int ch = 0; ch < 3; ch++) {
                    double m = 0.0;
                    for (int t = 0; t < Lt; t++) m += ops[ch*Lt + t];
                    out_means[ch] += m / (double)Lt;
                    for (int dt = 0; dt < half; dt++) {
                        double cc = 0.0;
                        for (int t = 0; t < Lt; t++) cc += ops[ch*Lt + t] * ops[ch*Lt + (t + dt) % Lt];
                        out_corrs[ch*half + dt] += cc / (double)Lt;
                    }
                }
            }
        }
        free(U);
    } else {
        o2_t *U = (o2_t *)calloc((size_t)4 * lat.V, sizeof(o2_t));
        for (int sw = 0; sw < total; sw++) {
            sweep_vortex_o2(&lat, U, b, 0.0, 0, &rng);
            if (sw >= n_therm && ((sw - n_therm) % n_skip == 0)) {
                double p = 0.0;
                for (int x = 0; x < lat.V; x++)
                for (int a = 0; a < 4; a++)
                for (int c = a + 1; c < 4; c++) {
                    int ypa = lat.up[4*x + a], ypc = lat.up[4*x + c];
                    o2_t P = o2_mul(o2_mul(o2_mul(U[4*x+a], U[4*ypa+c]), o2_inv(U[4*ypc+a])), o2_inv(U[4*x+c]));
                    if (P.s == 0) p += cos(P.th);
                }
                sp += p / (6.0 * (double)lat.V);
                double dl[4]; measure_o2_det_lines(&lat, U, dl);
                if (dl[0] > 0.5 && dl[1] > 0.5 && dl[2] > 0.5 && dl[3] > 0.5) triv_sum += 1.0;
                for (int t = 0; t < Lt; t++) {
                    double o0 = 0.0, o1 = 0.0, o2 = 0.0;
                    for (int u = 0; u < r; u++)
                    for (int v = 0; v < r; v++)
                    for (int y = 0; y < r; y++) {
                        int x = l4_idx(lat.L, u, v, y, t);
                        for (int a = 0; a < 3; a++)
                        for (int c = a + 1; c < 3; c++) {
                            int xpa = lat.up[4*x+a], xpc = lat.up[4*x+c];
                            o2_t P = o2_mul(o2_mul(o2_mul(U[4*x+a], U[4*xpa+c]), o2_inv(U[4*xpc+a])), o2_inv(U[4*x+c]));
                            if (P.s == 0) o0 += cos(P.th);
                        }
                    }
                    for (int dir = 0; dir < 3; dir++)
                    for (int a = 0; a < r; a++)
                    for (int c = 0; c < r; c++) {
                        o2_t Pl = {0, 0.0};
                        for (int k = 0; k < r; k++) {
                            int x = (dir == 0) ? l4_idx(lat.L, k, a, c, t)
                                  : (dir == 1) ? l4_idx(lat.L, a, k, c, t)
                                               : l4_idx(lat.L, a, c, k, t);
                            Pl = o2_mul(Pl, U[4*x + dir]);
                        }
                        o1 += (Pl.s == 0) ? (2.0 * cos(Pl.th) * cos(Pl.th) - 1.0) : -1.0;
                        o2 += (Pl.s == 0) ? cos(Pl.th) : 0.0;
                    }
                    ops[0*Lt + t] = o0 * (inv_V3 / 3.0);
                    ops[1*Lt + t] = o1 * (inv_A2 / 3.0);
                    ops[2*Lt + t] = o2 * (inv_A2 / 3.0);
                }
                for (int ch = 0; ch < 3; ch++) {
                    double m = 0.0;
                    for (int t = 0; t < Lt; t++) m += ops[ch*Lt + t];
                    out_means[ch] += m / (double)Lt;
                    for (int dt = 0; dt < half; dt++) {
                        double cc = 0.0;
                        for (int t = 0; t < Lt; t++) cc += ops[ch*Lt + t] * ops[ch*Lt + (t + dt) % Lt];
                        out_corrs[ch*half + dt] += cc / (double)Lt;
                    }
                }
            }
        }
        free(U);
    }

    double inv = 1.0 / (double)n_meas;
    for (int ch = 0; ch < 3; ch++) {
        out_means[ch] *= inv;
        for (int dt = 0; dt < half; dt++) out_corrs[ch*half + dt] *= inv;
    }
    out_diag[0] = sp * inv;
    out_diag[1] = triv_sum * inv;
    out_diag[2] = 0.0;
    free(ops); lat4_free(&lat);
}

/* =========================================================================
 * PART C: ACTION-SPACE SPECIFIC-HEAT PEAK C_V^max (WILSON / HK / IWASAKI / DBW2)
 * ========================================================================= */
/* Exact 18-rectangle staple sum around link u=(x,mu) such that
 *   sum_{rect ni u} ReTr(R)/2 = su2_dot(U[u], H_rect)
 * In each plane (mu, nu) (3 choices of nu != mu), there are 6 rectangles containing u=(x,mu):
 *   (1) 1_mu x 2_nu forward (+2nu):  x -> x+mu -> x+mu+nu -> x+mu+2nu -> x+2nu -> x+nu -> x
 *   (2) 1_mu x 2_nu backward (-2nu): x -> x+mu -> x+mu-nu -> x+mu-2nu -> x-2nu -> x-nu -> x
 *   (3) 2_mu x 1_nu (+mu, +nu):      x -> x+mu -> x+2mu -> x+2mu+nu -> x+mu+nu -> x+nu -> x
 *   (4) 2_mu x 1_nu (-mu, +nu):      x-mu -> x -> x+mu -> x+mu+nu -> x+nu -> x-mu+nu -> x-mu
 *   (5) 2_mu x 1_nu (+mu, -nu):      x -> x+mu -> x+2mu -> x+2mu-nu -> x+mu-nu -> x-nu -> x
 *   (6) 2_mu x 1_nu (-mu, -nu):      x-mu -> x -> x+mu -> x+mu-nu -> x-nu -> x-mu-nu -> x-mu
 * For any loop U[u] * A = R, ReTr(R)/2 = su2_dot(U[u], su2_dag(A))!
 */
static su2_t rect_staple_su2(const lat4_t *lat, const su2_t *U, int x, int mu) {
    int xp = lat->up[4*x + mu], x2p = lat->up[4*xp + mu], xm = lat->dn[4*x + mu];
    su2_t H = {0.0, 0.0, 0.0, 0.0};
    for (int nu = 0; nu < 4; nu++) {
        if (nu == mu) continue;
        int xpn   = lat->up[4*x   + nu], x2pn  = lat->up[4*xpn + nu];
        int xppn  = lat->up[4*xp  + nu];
        int xmn   = lat->dn[4*x   + nu], x2mn  = lat->dn[4*xmn + nu];
        int xpmn  = lat->dn[4*xp  + nu], xp2mn = lat->dn[4*xpmn + nu];
        int x2pmn = lat->dn[4*x2p + nu];
        int xmpn  = lat->up[4*xm  + nu], xmmn  = lat->dn[4*xm  + nu];

        /* (1) 1_mu x 2_nu (+2nu): A = U(xp,nu) U(xppn,nu) U(x2pn,mu)^d U(xpn,nu)^d U(x,nu)^d */
        su2_t A1 = su2_mul_dag(su2_mul_dag(su2_mul_dag(su2_mul(U[4*xp+nu], U[4*xppn+nu]), U[4*x2pn+mu]), U[4*xpn+nu]), U[4*x+nu]);
        /* (2) 1_mu x 2_nu (-2nu): A = U(xpmn,nu)^d U(xp2mn,nu)^d U(x2mn,mu)^d U(x2mn,nu) U(xmn,nu) */
        su2_t A2 = su2_mul(su2_mul(su2_mul_dag(su2_mul_dag(su2_dag(U[4*xpmn+nu]), U[4*xp2mn+nu]), U[4*x2mn+mu]), U[4*x2mn+nu]), U[4*xmn+nu]);
        /* (3) 2_mu x 1_nu (+mu,+nu): A = U(xp,mu) U(x2p,nu) U(xppn,mu)^d U(xpn,mu)^d U(x,nu)^d */
        su2_t A3 = su2_mul_dag(su2_mul_dag(su2_mul_dag(su2_mul(U[4*xp+mu], U[4*x2p+nu]), U[4*xppn+mu]), U[4*xpn+mu]), U[4*x+nu]);
        /* (4) 2_mu x 1_nu (-mu,+nu): A = U(xp,nu) U(xpn,mu)^d U(xmpn,mu)^d U(xm,nu)^d U(xm,mu) */
        su2_t A4 = su2_mul(su2_mul_dag(su2_mul_dag(su2_mul_dag(U[4*xp+nu], U[4*xpn+mu]), U[4*xmpn+mu]), U[4*xm+nu]), U[4*xm+mu]);
        /* (5) 2_mu x 1_nu (+mu,-nu): A = U(xp,mu) U(x2pmn,nu)^d U(xpmn,mu)^d U(xmn,mu)^d U(xmn,nu) */
        su2_t A5 = su2_mul(su2_mul_dag(su2_mul_dag(su2_mul_dag(U[4*xp+mu], U[4*x2pmn+nu]), U[4*xpmn+mu]), U[4*xmn+mu]), U[4*xmn+nu]);
        /* (6) 2_mu x 1_nu (-mu,-nu): A = U(xpmn,nu)^d U(xmn,mu)^d U(xmmn,mu)^d U(xmmn,nu) U(xm,mu) */
        su2_t A6 = su2_mul(su2_mul(su2_mul_dag(su2_mul_dag(su2_dag(U[4*xpmn+nu]), U[4*xmn+mu]), U[4*xmmn+mu]), U[4*xmmn+nu]), U[4*xm+mu]);

        su2_t sumA = su2_add(su2_add(A1, A2), su2_add(su2_add(A3, A4), su2_add(A5, A6)));
        H = su2_add(H, su2_dag(sumA));
    }
    return H;
}

static void total_plaq_rect_su2(const lat4_t *lat, const su2_t *U, double *out_p_sum, double *out_r_sum) {
    double sp = 0.0, sr = 0.0;
    for (int x = 0; x < lat->V; x++)
    for (int mu = 0; mu < 4; mu++)
    for (int nu = mu + 1; nu < 4; nu++) {
        int xpm = lat->up[4*x + mu], xpn = lat->up[4*x + nu];
        su2_t P = su2_mul_dag(su2_mul_dag(su2_mul(U[4*x+mu], U[4*xpm+nu]), U[4*xpn+mu]), U[4*x+nu]);
        sp += P.a0;
        /* 2_mu x 1_nu rectangle anchored at x */
        int x2pm = lat->up[4*xpm + mu], xpmpn = lat->up[4*xpm + nu];
        su2_t R1 = su2_mul_dag(su2_mul_dag(su2_mul_dag(su2_mul(su2_mul(U[4*x+mu], U[4*xpm+mu]), U[4*x2pm+nu]), U[4*xpmpn+mu]), U[4*xpn+mu]), U[4*x+nu]);
        sr += R1.a0;
        /* 1_mu x 2_nu rectangle anchored at x */
        int x2pn = lat->up[4*xpn + nu];
        su2_t R2 = su2_mul_dag(su2_mul_dag(su2_mul_dag(su2_mul(su2_mul(U[4*x+mu], U[4*xpm+nu]), U[4*xpmpn+nu]), U[4*x2pn+mu]), U[4*xpn+nu]), U[4*x+nu]);
        sr += R2.a0;
    }
    *out_p_sum = sp;
    *out_r_sum = sr;
}

/* Self-test ST2: Verify exact 18-rectangle staple vs full-action difference to <1e-13 AND exact HK d1,d2 vs FD! */
void test_wave32_rect_and_hk_deriv(uint64_t seed, double *out_errs /* [2] */) {
    lat4_t lat; lat4_init(&lat, 4, 4, 4, 4);
    rng_t rng; rng_init(&rng, seed);
    su2_t *U = (su2_t *)malloc((size_t)4 * lat.V * sizeof(su2_t));
    for (int u = 0; u < 4 * lat.V; u++) U[u] = su2_sample_hb(&rng, 0.0);
    double c1 = -0.331, c0 = 1.0 - 8.0 * c1;
    double err_rect = 0.0;
    for (int tr = 0; tr < 16; tr++) {
        int x = (int)(rng_u64(&rng) % (uint64_t)lat.V);
        int mu = tr & 3;
        int u = 4 * x + mu;
        su2_t u_old = U[u], u_new = su2_sample_hb(&rng, 0.0);
        double p1, r1, p2, r2;
        total_plaq_rect_su2(&lat, U, &p1, &r1);
        U[u] = u_new;
        total_plaq_rect_su2(&lat, U, &p2, &r2);
        U[u] = u_old;
        double dS_full = c0 * (p2 - p1) + c1 * (r2 - r1);
        /* Local staple H */
        int xpm = lat.up[4*x + mu];
        su2_t Hp = {0,0,0,0};
        for (int nu = 0; nu < 4; nu++) {
            if (nu == mu) continue;
            int xpn = lat.up[4*x + nu], xmn = lat.dn[4*x + nu], xpmmn = lat.dn[4*xpm + nu];
            su2_t Wf = su2_dag(su2_mul_dag(su2_mul_dag(U[4*xpm + nu], U[4*xpn + mu]), U[4*x + nu]));
            su2_t Wb = su2_dag(su2_mul(su2_mul_dag(su2_dag(U[4*xpmmn + nu]), U[4*xmn + mu]), U[4*xmn + nu]));
            Hp = su2_add(Hp, su2_add(Wf, Wb));
        }
        su2_t Hr = rect_staple_su2(&lat, U, x, mu);
        su2_t Htot = su2_add(su2_scale(Hp, c0), su2_scale(Hr, c1));
        double dS_loc = su2_dot(u_new, Htot) - su2_dot(u_old, Htot);
        double e = fabs(dS_full - dS_loc);
        if (e > err_rect) err_rect = e;
    }

    /* Check HK d1, d2 against central FD at b = 2.0, tau = 0.63 (optimal h=1e-4 for 2nd deriv) */
    double b0 = 2.0, h = 1e-4, tau = 0.63;
    hk_tab_t t0, tp, tm;
    hk_tab_init(&t0, b0); hk_tab_init(&tp, b0 + h); hk_tab_init(&tm, b0 - h);
    double d1, d2;
    hk_logw_d12(&t0, tau, &d1, &d2);
    double lp = hk_logw(&tp, tau), l0 = hk_logw(&t0, tau), lm = hk_logw(&tm, tau);
    double fd1 = (lp - lm) / (2.0 * h);
    double fd2 = (lp - 2.0 * l0 + lm) / (h * h);
    double err_hk = fmax(fabs(d1 - fd1), fabs(d2 - fd2));

    out_errs[0] = err_rect; out_errs[1] = err_hk;
    free(U); lat4_free(&lat);
}

static void sweep_rect_su2(const lat4_t *lat, su2_t *U, double b, double c0, double c1, rng_t *rng) {
    for (int x = 0; x < lat->V; x++)
    for (int mu = 0; mu < 4; mu++) {
        int u = 4 * x + mu;
        int xpm = lat->up[4*x + mu];
        su2_t Hp = {0,0,0,0};
        for (int nu = 0; nu < 4; nu++) {
            if (nu == mu) continue;
            int xpn = lat->up[4*x + nu], xmn = lat->dn[4*x + nu], xpmmn = lat->dn[4*xpm + nu];
            su2_t Wf = su2_dag(su2_mul_dag(su2_mul_dag(U[4*xpm + nu], U[4*xpn + mu]), U[4*x + nu]));
            su2_t Wb = su2_dag(su2_mul(su2_mul_dag(su2_dag(U[4*xpmmn + nu]), U[4*xmn + mu]), U[4*xmn + nu]));
            Hp = su2_add(Hp, su2_add(Wf, Wb));
        }
        su2_t Htot = su2_scale(Hp, c0);
        if (c1 != 0.0) Htot = su2_add(Htot, su2_scale(rect_staple_su2(lat, U, x, mu), c1));
        double n = su2_norm(Htot);
        if (n < 1e-14 || b < 1e-12) U[u] = su2_sample_hb(rng, 0.0);
        else U[u] = su2_mul(su2_sample_hb(rng, b * n), su2_scale(Htot, 1.0 / n));
    }
}

/* Measure exact d(log Z)/db and C_V^tot = d^2(log Z)/db^2 on L^4 for 4D SU(2):
 *   act_id = 0: Pure Wilson (c1 = 0)
 *   act_id = 1: Heat-Kernel K_b
 *   act_id = 2: Iwasaki (c1 = -0.331)
 *   act_id = 3: DBW2    (c1 = -1.4088)
 * out_res[6]: [<S1>/(6V), <S1^2>/(6V)^2, <S2>/(6V), <P_1x1>, <R_1x2>, acc]
 * (Then C_V^tot = (6V)^2 * (<s1^2> - <s1>^2) + (6V) * <s2>, and chi_pl = C_V^tot / (6V)!)
 */
void run_action_cv_chain(
    int act_id, int L, double b,
    int n_therm, int n_meas, int n_skip, uint64_t seed, double *out_res
) {
    lat4_t lat; lat4_init(&lat, L, L, L, L);
    rng_t rng; rng_init(&rng, seed);
    su2_t *U = (su2_t *)malloc((size_t)4 * lat.V * sizeof(su2_t));
    for (int u = 0; u < 4 * lat.V; u++) U[u] = (su2_t){1.0, 0.0, 0.0, 0.0};

    double c1 = (act_id == 2) ? -0.331 : (act_id == 3) ? -1.4088 : 0.0;
    double c0 = 1.0 - 8.0 * c1;
    hk_tab_t hk;
    if (act_id == 1) hk_tab_init(&hk, b);

    double s1_sum = 0.0, s1sq_sum = 0.0, s2_sum = 0.0, p_sum = 0.0, r_sum = 0.0;
    double acc = 0.0, tot = 0.0;
    double Np = 6.0 * (double)lat.V;
    int total = n_therm + n_meas * n_skip;

    for (int sw = 0; sw < total; sw++) {
        if (act_id == 1) {
            sweep_vortex_su2_hk(&lat, U, &hk, 0.0, 0, &rng, &acc, &tot);
        } else {
            sweep_rect_su2(&lat, U, b, c0, c1, &rng);
            acc += 1.0; tot += 1.0;
        }
        if (sw >= n_therm && ((sw - n_therm) % n_skip == 0)) {
            double ps = 0.0, rs = 0.0;
            total_plaq_rect_su2(&lat, U, &ps, &rs);
            double s1 = 0.0, s2 = 0.0;
            if (act_id == 1) {
                for (int x = 0; x < lat.V; x++)
                for (int a = 0; a < 4; a++)
                for (int c = a + 1; c < 4; c++) {
                    int ypa = lat.up[4*x + a], ypc = lat.up[4*x + c];
                    double tau = su2_mul_dag(su2_mul_dag(su2_mul(U[4*x+a], U[4*ypa+c]), U[4*ypc+a]), U[4*x+c]).a0;
                    double d1, d2;
                    hk_logw_d12(&hk, tau, &d1, &d2);
                    s1 += d1; s2 += d2;
                }
                s1 /= Np; s2 /= Np;
            } else {
                s1 = (c0 * ps + c1 * rs) / Np;
                s2 = 0.0;
            }
            s1_sum += s1;
            s1sq_sum += s1 * s1;
            s2_sum += s2;
            p_sum += ps / Np;
            r_sum += rs / (2.0 * Np);
        }
    }

    double inv = 1.0 / (double)n_meas;
    out_res[0] = s1_sum * inv;
    out_res[1] = s1sq_sum * inv;
    out_res[2] = s2_sum * inv;
    out_res[3] = p_sum * inv;
    out_res[4] = r_sum * inv;
    out_res[5] = acc / fmax(1.0, tot);
    free(U); lat4_free(&lat);
}
