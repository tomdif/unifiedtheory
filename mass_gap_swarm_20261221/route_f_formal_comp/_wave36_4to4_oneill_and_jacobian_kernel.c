/*
 * _wave36_4to4_oneill_and_jacobian_kernel.c
 *
 * Wave 36 12-Core Outside-the-Box Pillar-4 C Kernel (Track Omega-1 & Thm W42-2B):
 *   - Exact L^4 MC config samplers for SU(2), U(1), and ORDERED TRUE O(2) = U(1) rtimes Z_2
 *     (arbitrary L = 2, 3, 4; exact Alice-plaquette & det-line tracking on TRUE O(2)!).
 *   - Exact Luscher RK3 Yang-Mills gradient flow on arbitrary L^4 for SU(2), U(1), AND TRUE O(2)!
 *   - Fast C builders for exact SU(2) Wilson Riemannian Hessian Hess_LC(S_W) on (S^3)^E
 *     AND O(E^2) Levi-Civita contraction M_V[e,i,f,j] (making 4^4 dim_H=2304 blazing fast!).
 *   - Exact horizontal flow Jacobian J_t = P_{H(U_t)} D Phi_t(U_0) P_{H(U_0)} via central FD
 *     in right-trivialized Lie algebra (for both 2^4 dim_H=144 and 3^4 dim_H=729, plus U(1)!).
 *   - Mandatory exact self-test ST1:
 *       * TRUE O(2) arbitrary s in {0,1} twisted coboundary d_s, action, & RK3 gauge covariance (< 1e-13),
 *       * Fast C Hess_LC(S_W) vs central FD on 4^4 (< 1e-5),
 *       * RK3 flow Jacobian J_t gauge invariance of singular values (< 1e-8) & flat-torus exactness
 *         exp(-t * Delta_Q) (< 1e-7)!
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
    uint64_t x = seed ^ 0x36c7e2b9104a8f5dULL;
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

/* ======================= Group Algebra (SU(2), U(1), TRUE O(2)) ======================= */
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
static inline su2_t su2_exp_vec(double v1, double v2, double v3) {
    double th = sqrt(v1*v1 + v2*v2 + v3*v3);
    if (th < 1e-10) {
        double c = 1.0 - 0.5 * th * th + (th * th * th * th) / 24.0;
        double s = 1.0 - (th * th) / 6.0;
        return (su2_t){c, s * v1, s * v2, s * v3};
    }
    double s = sin(th) / th;
    return (su2_t){cos(th), s * v1, s * v2, s * v3};
}
static inline void su2_log_vec(su2_t q, double out[3]) {
    if (q.a0 < 0.0) { q.a0 = -q.a0; q.a1 = -q.a1; q.a2 = -q.a2; q.a3 = -q.a3; }
    double r = sqrt(q.a1*q.a1 + q.a2*q.a2 + q.a3*q.a3);
    double sc = (r < 1e-10) ? (1.0 + (r * r) / 6.0) : (atan2(r, q.a0) / r);
    out[0] = sc * q.a1; out[1] = sc * q.a2; out[2] = sc * q.a3;
}
static inline void su2_ad_rot(su2_t q, double R[3][3]) {
    double w = q.a0, x = q.a1, y = q.a2, z = q.a3;
    R[0][0] = 1.0 - 2.0*(y*y + z*z); R[0][1] = 2.0*(x*y - z*w);       R[0][2] = 2.0*(x*z + y*w);
    R[1][0] = 2.0*(x*y + z*w);       R[1][1] = 1.0 - 2.0*(x*x + z*z); R[1][2] = 2.0*(y*z - x*w);
    R[2][0] = 2.0*(x*z - y*w);       R[2][1] = 2.0*(y*z + x*w);       R[2][2] = 1.0 - 2.0*(x*x + y*y);
}

static inline o2_t o2_mul(o2_t a, o2_t b) {
    return (o2_t){ a.s ^ b.s, wrap_pi((b.s ? -a.th : a.th) + b.th) };
}
static inline o2_t o2_inv(o2_t a) { return (o2_t){ a.s, a.s ? a.th : -a.th }; }
static inline void o2_add_field(double H[4], o2_t W, double coeff) {
    if (W.s == 0) { H[0] += coeff * cos(W.th); H[1] -= coeff * sin(W.th); }
    else          { H[2] += coeff * cos(W.th); H[3] += coeff * sin(W.th); }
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

/* ======================= Isotropic L^4 Torus ======================= */
typedef struct {
    int L, V;
    int *up, *dn, *par, *coords;
} lat4_t;

static inline int l4_idx(int L, int x0, int x1, int x2, int x3) {
    int a0 = (x0 % L + L) % L, a1 = (x1 % L + L) % L;
    int a2 = (x2 % L + L) % L, a3 = (x3 % L + L) % L;
    return (((a0 * L + a1) * L + a2) * L + a3);
}

static void lat4_init(lat4_t *lat, int L) {
    lat->L = L; lat->V = L * L * L * L;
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
}

static void lat4_free(lat4_t *lat) {
    free(lat->up); free(lat->dn); free(lat->par); free(lat->coords);
}

/* ======================= Sweeps & Config Samplers (SU(2), U(1), TRUE O(2)) ======================= */
static inline su2_t su2_staple_sum(const lat4_t *lat, const su2_t *U, int x, int mu) {
    int xpm = lat->up[4*x + mu];
    su2_t H = {0,0,0,0};
    for (int nu = 0; nu < 4; nu++) {
        if (nu == mu) continue;
        int xpn = lat->up[4*x + nu], xmn = lat->dn[4*x + nu], xpmmn = lat->dn[4*xpm + nu];
        su2_t Wf = su2_dag(su2_mul_dag(su2_mul_dag(U[4*xpm + nu], U[4*xpn + mu]), U[4*x + nu]));
        su2_t Wb = su2_dag(su2_mul(su2_mul_dag(su2_dag(U[4*xpmmn + nu]), U[4*xmn + mu]), U[4*xmn + nu]));
        H = su2_add(H, su2_add(Wf, Wb));
    }
    return H;
}

static void sweep_su2_hb(const lat4_t *lat, su2_t *U, double b, rng_t *rng) {
    for (int p = 0; p < 2; p++)
    for (int mu = 0; mu < 4; mu++)
    for (int x = 0; x < lat->V; x++) {
        if (lat->par[x] != p) continue;
        int u = 4 * x + mu;
        su2_t H = su2_staple_sum(lat, U, x, mu);
        double n = su2_norm(H);
        if (n < 1e-14 || b < 1e-12) U[u] = su2_sample_hb(rng, 0.0);
        else U[u] = su2_mul(su2_sample_hb(rng, b * n), su2_scale(H, 1.0 / n));
    }
}

static void sweep_su2_or(const lat4_t *lat, su2_t *U) {
    for (int p = 0; p < 2; p++)
    for (int mu = 0; mu < 4; mu++)
    for (int x = 0; x < lat->V; x++) {
        if (lat->par[x] != p) continue;
        int u = 4 * x + mu;
        su2_t H = su2_staple_sum(lat, U, x, mu);
        double n = su2_norm(H);
        if (n < 1e-14) continue;
        su2_t Hhat = su2_scale(H, 1.0 / n);
        double c = 2.0 * su2_dot(U[u], Hhat);
        U[u] = su2_proj((su2_t){c*Hhat.a0 - U[u].a0, c*Hhat.a1 - U[u].a1, c*Hhat.a2 - U[u].a2, c*Hhat.a3 - U[u].a3});
    }
}

static void sweep_u1_hb(const lat4_t *lat, double *U, double b, rng_t *rng) {
    for (int p = 0; p < 2; p++)
    for (int mu = 0; mu < 4; mu++)
    for (int x = 0; x < lat->V; x++) {
        if (lat->par[x] != p) continue;
        int u = 4 * x + mu, xpm = lat->up[4*x + mu];
        double Hc = 0.0, Hs = 0.0;
        for (int nu = 0; nu < 4; nu++) {
            if (nu == mu) continue;
            int xpn = lat->up[4*x + nu], xmn = lat->dn[4*x + nu], xpmmn = lat->dn[4*xpm + nu];
            double wf = U[4*xpm + nu] - U[4*xpn + mu] - U[4*x + nu];
            double wb = -U[4*xpmmn + nu] - U[4*xmn + mu] + U[4*xmn + nu];
            Hc += cos(-wf) + cos(-wb); Hs += sin(-wf) + sin(-wb);
        }
        double kap = b * sqrt(Hc*Hc + Hs*Hs);
        double ang = (kap > 1e-14) ? atan2(Hs, Hc) : 0.0;
        U[u] = wrap_pi(ang + sample_vonmises(rng, kap));
    }
}

static void sweep_o2_hb(const lat4_t *lat, o2_t *U, double b, rng_t *rng) {
    for (int p = 0; p < 2; p++)
    for (int mu = 0; mu < 4; mu++)
    for (int x = 0; x < lat->V; x++) {
        if (lat->par[x] != p) continue;
        int u = 4 * x + mu, xpm = lat->up[4*x + mu];
        double H[4] = {0,0,0,0};
        for (int nu = 0; nu < 4; nu++) {
            if (nu == mu) continue;
            int xpn = lat->up[4*x + nu], xmn = lat->dn[4*x + nu], xpmmn = lat->dn[4*xpm + nu];
            o2_t Wf = o2_mul(o2_mul(U[4*xpm + nu], o2_inv(U[4*xpn + mu])), o2_inv(U[4*x + nu]));
            o2_t Wb = o2_mul(o2_mul(o2_inv(U[4*xpmmn + nu]), o2_inv(U[4*xmn + mu])), U[4*xmn + nu]);
            o2_add_field(H, Wf, b);
            o2_add_field(H, Wb, b);
        }
        U[u] = o2_sample_from_vec(rng, H);
    }
}

void sample_Lto4_three_groups(
    int group_id, int L, double b,
    int n_therm, int n_configs, int n_skip, uint64_t seed,
    double *out_U, double *out_diag /* [3] */
) {
    lat4_t lat; lat4_init(&lat, L);
    rng_t rng; rng_init(&rng, seed);
    int E = 4 * lat.V, total = n_therm + n_configs * n_skip, cfg = 0;
    double pl_sum = 0.0, triv_sum = 0.0, alice_sum = 0.0;

    if (group_id == 0) {
        su2_t *U = (su2_t *)malloc((size_t)E * sizeof(su2_t));
        for (int u = 0; u < E; u++) U[u] = (su2_t){1.0, 0.0, 0.0, 0.0};
        for (int sw = 0; sw < total; sw++) {
            sweep_su2_hb(&lat, U, b, &rng);
            if (b > 0.8) sweep_su2_or(&lat, U);
            if (sw >= n_therm && ((sw - n_therm) % n_skip == 0) && cfg < n_configs) {
                double *dst = out_U + (size_t)cfg * E * 4;
                for (int u = 0; u < E; u++) {
                    dst[4*u+0] = U[u].a0; dst[4*u+1] = U[u].a1;
                    dst[4*u+2] = U[u].a2; dst[4*u+3] = U[u].a3;
                }
                double sp = 0.0;
                for (int x = 0; x < lat.V; x++)
                for (int a = 0; a < 4; a++)
                for (int c = a + 1; c < 4; c++) {
                    int xpa = lat.up[4*x+a], xpc = lat.up[4*x+c];
                    sp += su2_mul_dag(su2_mul_dag(su2_mul(U[4*x+a], U[4*xpa+c]), U[4*xpc+a]), U[4*x+c]).a0;
                }
                pl_sum += sp / (6.0 * (double)lat.V);
                triv_sum += 1.0;
                cfg++;
            }
        }
        free(U);
    } else if (group_id == 1) {
        double *U = (double *)calloc((size_t)E, sizeof(double));
        for (int sw = 0; sw < total; sw++) {
            sweep_u1_hb(&lat, U, b, &rng);
            if (sw >= n_therm && ((sw - n_therm) % n_skip == 0) && cfg < n_configs) {
                memcpy(out_U + (size_t)cfg * E, U, (size_t)E * sizeof(double));
                double sp = 0.0;
                for (int x = 0; x < lat.V; x++)
                for (int a = 0; a < 4; a++)
                for (int c = a + 1; c < 4; c++) {
                    int xpa = lat.up[4*x+a], xpc = lat.up[4*x+c];
                    sp += cos(U[4*x+a] + U[4*xpa+c] - U[4*xpc+a] - U[4*x+c]);
                }
                pl_sum += sp / (6.0 * (double)lat.V);
                triv_sum += 1.0;
                cfg++;
            }
        }
        free(U);
    } else {
        /* Ordered TRUE O(2) start (s = 0, th = 0) + exact Alice & det-line tracking! */
        o2_t *U = (o2_t *)calloc((size_t)E, sizeof(o2_t));
        for (int sw = 0; sw < total; sw++) {
            sweep_o2_hb(&lat, U, b, &rng);
            if (sw >= n_therm && ((sw - n_therm) % n_skip == 0) && cfg < n_configs) {
                double *dst = out_U + (size_t)cfg * E * 2;
                for (int u = 0; u < E; u++) { dst[2*u+0] = (double)U[u].s; dst[2*u+1] = U[u].th; }
                double sp = 0.0, al = 0.0;
                for (int x = 0; x < lat.V; x++)
                for (int a = 0; a < 4; a++)
                for (int c = a + 1; c < 4; c++) {
                    int xpa = lat.up[4*x+a], xpc = lat.up[4*x+c];
                    o2_t P = o2_mul(o2_mul(o2_mul(U[4*x+a], U[4*xpa+c]), o2_inv(U[4*xpc+a])), o2_inv(U[4*x+c]));
                    if (P.s == 0) sp += cos(P.th); else al += 1.0;
                }
                pl_sum += sp / (6.0 * (double)lat.V);
                alice_sum += al / (6.0 * (double)lat.V);
                /* Check all 4 det-lines */
                int is_triv = 1;
                for (int mu = 0; mu < 4; mu++) {
                    double dsum = 0.0; int cnt = 0;
                    for (int x = 0; x < lat.V; x++) {
                        if (lat.coords[4*x + mu] != 0) continue;
                        int s = 0, cur = x;
                        for (int k = 0; k < L; k++) { s ^= U[4*cur + mu].s; cur = lat.up[4*cur + mu]; }
                        dsum += (s == 0) ? 1.0 : -1.0; cnt++;
                    }
                    if (dsum / (double)cnt <= 0.5) is_triv = 0;
                }
                if (is_triv) triv_sum += 1.0;
                cfg++;
            }
        }
        free(U);
    }
    double inv = 1.0 / (double)n_configs;
    out_diag[0] = pl_sum * inv;
    out_diag[1] = triv_sum * inv;
    out_diag[2] = alice_sum * inv;
    lat4_free(&lat);
}

/* ======================= Exact Luscher RK3 YM Flow (SU(2), U(1), TRUE O(2)) ======================= */
static void compute_su2_wilson_force(const lat4_t *lat, const su2_t *U, double *Z) {
    for (int x = 0; x < lat->V; x++)
    for (int mu = 0; mu < 4; mu++) {
        int u = 4 * x + mu;
        su2_t H = su2_staple_sum(lat, U, x, mu);
        su2_t q = su2_mul(su2_dag(U[u]), H);
        Z[3*u+0] = q.a1; Z[3*u+1] = q.a2; Z[3*u+2] = q.a3;
    }
}

static void ym_flow_su2_rk3_lat(const lat4_t *lat, su2_t *U, double t_total, double dt, double *Z0, double *Z1, double *Z2) {
    if (t_total <= 0.0 || dt <= 0.0) return;
    int E = 4 * lat->V;
    int nsteps = (int)llround(t_total / dt);
    if (nsteps < 1) nsteps = 1;
    double h = t_total / (double)nsteps;
    for (int st = 0; st < nsteps; st++) {
        compute_su2_wilson_force(lat, U, Z0);
        for (int u = 0; u < E; u++) {
            double c = 0.25 * h;
            U[u] = su2_proj(su2_mul(U[u], su2_exp_vec(c*Z0[3*u+0], c*Z0[3*u+1], c*Z0[3*u+2])));
        }
        compute_su2_wilson_force(lat, U, Z1);
        for (int u = 0; u < E; u++) {
            double v0 = (8.0/9.0)*h*Z1[3*u+0] - (17.0/36.0)*h*Z0[3*u+0];
            double v1 = (8.0/9.0)*h*Z1[3*u+1] - (17.0/36.0)*h*Z0[3*u+1];
            double v2 = (8.0/9.0)*h*Z1[3*u+2] - (17.0/36.0)*h*Z0[3*u+2];
            U[u] = su2_proj(su2_mul(U[u], su2_exp_vec(v0, v1, v2)));
        }
        compute_su2_wilson_force(lat, U, Z2);
        for (int u = 0; u < E; u++) {
            double v0 = 0.75*h*Z2[3*u+0] - (8.0/9.0)*h*Z1[3*u+0] + (17.0/36.0)*h*Z0[3*u+0];
            double v1 = 0.75*h*Z2[3*u+1] - (8.0/9.0)*h*Z1[3*u+1] + (17.0/36.0)*h*Z0[3*u+1];
            double v2 = 0.75*h*Z2[3*u+2] - (8.0/9.0)*h*Z1[3*u+2] + (17.0/36.0)*h*Z0[3*u+2];
            U[u] = su2_proj(su2_mul(U[u], su2_exp_vec(v0, v1, v2)));
        }
    }
}

void ym_flow_su2_rk3(int L, double *U_inout, double t_total, double dt) {
    lat4_t lat; lat4_init(&lat, L);
    int E = 4 * lat.V;
    su2_t *U = (su2_t *)malloc((size_t)E * sizeof(su2_t));
    for (int u = 0; u < E; u++) U[u] = (su2_t){U_inout[4*u+0], U_inout[4*u+1], U_inout[4*u+2], U_inout[4*u+3]};
    double *Z0 = (double *)malloc((size_t)3 * E * sizeof(double));
    double *Z1 = (double *)malloc((size_t)3 * E * sizeof(double));
    double *Z2 = (double *)malloc((size_t)3 * E * sizeof(double));
    ym_flow_su2_rk3_lat(&lat, U, t_total, dt, Z0, Z1, Z2);
    for (int u = 0; u < E; u++) {
        U_inout[4*u+0] = U[u].a0; U_inout[4*u+1] = U[u].a1;
        U_inout[4*u+2] = U[u].a2; U_inout[4*u+3] = U[u].a3;
    }
    free(U); free(Z0); free(Z1); free(Z2); lat4_free(&lat);
}

static void compute_u1_wilson_force(const lat4_t *lat, const double *th, double *Z) {
    for (int x = 0; x < lat->V; x++)
    for (int mu = 0; mu < 4; mu++) {
        int u = 4 * x + mu, xpm = lat->up[4*x + mu];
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

void ym_flow_u1_rk3(int L, double *th_inout, double t_total, double dt) {
    if (t_total <= 0.0 || dt <= 0.0) return;
    lat4_t lat; lat4_init(&lat, L);
    int E = 4 * lat.V;
    double *Z0 = (double *)malloc((size_t)E * sizeof(double));
    double *Z1 = (double *)malloc((size_t)E * sizeof(double));
    double *Z2 = (double *)malloc((size_t)E * sizeof(double));
    int nsteps = (int)llround(t_total / dt); if (nsteps < 1) nsteps = 1;
    double h = t_total / (double)nsteps;
    for (int st = 0; st < nsteps; st++) {
        compute_u1_wilson_force(&lat, th_inout, Z0);
        for (int u = 0; u < E; u++) th_inout[u] += 0.25 * h * Z0[u];
        compute_u1_wilson_force(&lat, th_inout, Z1);
        for (int u = 0; u < E; u++) th_inout[u] += (8.0/9.0)*h*Z1[u] - (17.0/36.0)*h*Z0[u];
        compute_u1_wilson_force(&lat, th_inout, Z2);
        for (int u = 0; u < E; u++) th_inout[u] += 0.75*h*Z2[u] - (8.0/9.0)*h*Z1[u] + (17.0/36.0)*h*Z0[u];
    }
    free(Z0); free(Z1); free(Z2); lat4_free(&lat);
}

/* Exact continuous-angle Wilson gradient force for TRUE O(2) with arbitrary fixed s_e in {0,1}:
 * S_W = sum_{P: P.s == 0} (1 - cos(P.th)).
 * For each link e=(x,mu) and each of 6 plaquettes P = U_e * W (where W = Wf or Wb),
 * if (U_e.s ^ W.s) == 0 then P.th = (W.s ? -th_e : th_e) + W.th, so d/d(th_e)[cos(P.th)] = -(W.s ? -1 : 1)*sin(P.th),
 * hence -dS_W/d(th_e) = sum_{W: W.s == s_e} (s_e ? +1 : -1) * sin(P.th)! */
static void compute_o2_wilson_force(const lat4_t *lat, const int *s_arr, const double *th, double *Z) {
    for (int x = 0; x < lat->V; x++)
    for (int mu = 0; mu < 4; mu++) {
        int u = 4 * x + mu, xpm = lat->up[4*x + mu];
        o2_t ue = {s_arr[u], th[u]};
        double f = 0.0;
        for (int nu = 0; nu < 4; nu++) {
            if (nu == mu) continue;
            int xpn = lat->up[4*x + nu], xmn = lat->dn[4*x + nu], xpmmn = lat->dn[4*xpm + nu];
            o2_t e_pm_n = {s_arr[4*xpm+nu], th[4*xpm+nu]};
            o2_t e_pn_m = {s_arr[4*xpn+mu], th[4*xpn+mu]};
            o2_t e_x_n  = {s_arr[4*x+nu],   th[4*x+nu]};
            o2_t Wf = o2_mul(o2_mul(e_pm_n, o2_inv(e_pn_m)), o2_inv(e_x_n));
            if (Wf.s == ue.s) {
                o2_t Pf = o2_mul(ue, Wf);
                f += (ue.s ? +1.0 : -1.0) * sin(Pf.th);
            }
            o2_t e_pmmn_n = {s_arr[4*xpmmn+nu], th[4*xpmmn+nu]};
            o2_t e_mn_m   = {s_arr[4*xmn+mu],   th[4*xmn+mu]};
            o2_t e_mn_n   = {s_arr[4*xmn+nu],   th[4*xmn+nu]};
            o2_t Wb = o2_mul(o2_mul(o2_inv(e_pmmn_n), o2_inv(e_mn_m)), e_mn_n);
            if (Wb.s == ue.s) {
                o2_t Pb = o2_mul(ue, Wb);
                f += (ue.s ? +1.0 : -1.0) * sin(Pb.th);
            }
        }
        Z[u] = f;
    }
}

void ym_flow_o2_rk3(int L, double *o2_inout /* [2*4*L^4]: (s, th) */, double t_total, double dt) {
    if (t_total <= 0.0 || dt <= 0.0) return;
    lat4_t lat; lat4_init(&lat, L);
    int E = 4 * lat.V;
    int *s_arr = (int *)malloc((size_t)E * sizeof(int));
    double *th = (double *)malloc((size_t)E * sizeof(double));
    for (int u = 0; u < E; u++) { s_arr[u] = (o2_inout[2*u+0] > 0.5) ? 1 : 0; th[u] = o2_inout[2*u+1]; }
    double *Z0 = (double *)malloc((size_t)E * sizeof(double));
    double *Z1 = (double *)malloc((size_t)E * sizeof(double));
    double *Z2 = (double *)malloc((size_t)E * sizeof(double));
    int nsteps = (int)llround(t_total / dt); if (nsteps < 1) nsteps = 1;
    double h = t_total / (double)nsteps;
    for (int st = 0; st < nsteps; st++) {
        compute_o2_wilson_force(&lat, s_arr, th, Z0);
        for (int u = 0; u < E; u++) th[u] += 0.25 * h * Z0[u];
        compute_o2_wilson_force(&lat, s_arr, th, Z1);
        for (int u = 0; u < E; u++) th[u] += (8.0/9.0)*h*Z1[u] - (17.0/36.0)*h*Z0[u];
        compute_o2_wilson_force(&lat, s_arr, th, Z2);
        for (int u = 0; u < E; u++) th[u] += 0.75*h*Z2[u] - (8.0/9.0)*h*Z1[u] + (17.0/36.0)*h*Z0[u];
    }
    for (int u = 0; u < E; u++) o2_inout[2*u+1] = th[u];
    free(s_arr); free(th); free(Z0); free(Z1); free(Z2); lat4_free(&lat);
}

/* ======================= FAST C BUILDERS FOR 4^4 LOTT-O'NEILL (dim_H = 2304!) ======================= */
/* Exact SU(2) Wilson action S_W and Riemannian Hessian H_LC (3E x 3E row-major) on (S^3)^E */
void su2_wilson_hess_c(int L, const double *U_in /* [4*E] */, double *out_S, double *out_H /* [3E * 3E] */) {
    lat4_t lat; lat4_init(&lat, L);
    int E = 4 * lat.V, N = 3 * E;
    memset(out_H, 0, (size_t)N * (size_t)N * sizeof(double));
    su2_t *U = (su2_t *)malloc((size_t)E * sizeof(su2_t));
    double (*AdU)[3][3] = (double (*)[3][3])malloc((size_t)E * sizeof(double[3][3]));
    for (int u = 0; u < E; u++) {
        U[u] = (su2_t){U_in[4*u+0], U_in[4*u+1], U_in[4*u+2], U_in[4*u+3]};
        su2_ad_rot(U[u], AdU[u]);
    }

    double S_tot = 0.0;
    for (int x = 0; x < lat.V; x++)
    for (int a = 0; a < 4; a++)
    for (int c = a + 1; c < 4; c++) {
        int xpa = lat.up[4*x+a], xpc = lat.up[4*x+c];
        int ei[4] = {4*x+a, 4*xpa+c, 4*xpc+a, 4*x+c};
        int sg[4] = {+1, +1, -1, -1};
        su2_t steps[4];
        for (int j = 0; j < 4; j++) steps[j] = (sg[j] == 1) ? U[ei[j]] : su2_dag(U[ei[j]]);
        su2_t Up = su2_mul(su2_mul(su2_mul(steps[0], steps[1]), steps[2]), steps[3]);
        S_tot += 1.0 - Up.a0;

        su2_t R[4];
        R[3] = (su2_t){1.0, 0.0, 0.0, 0.0};
        for (int j = 2; j >= 0; j--) R[j] = su2_mul(steps[j + 1], R[j + 1]);

        double M[4][3][3];
        for (int j = 0; j < 4; j++) {
            double Ri[3][3];
            su2_ad_rot(su2_dag(R[j]), Ri);
            if (sg[j] == 1) {
                memcpy(M[j], Ri, sizeof(Ri));
            } else {
                for (int r = 0; r < 3; r++)
                for (int col = 0; col < 3; col++) {
                    double acc = 0.0;
                    for (int m = 0; m < 3; m++) acc -= Ri[r][m] * AdU[ei[j]][m][col];
                    M[j][r][col] = acc;
                }
            }
        }
        double wp = Up.a0;
        double Svp[3][3] = {
            { 0.0,    Up.a3, -Up.a2},
            {-Up.a3,  0.0,    Up.a1},
            { Up.a2, -Up.a1,  0.0  }
        };
        for (int j = 0; j < 4; j++)
        for (int k = 0; k < 4; k++) {
            double blk[3][3];
            for (int r = 0; r < 3; r++)
            for (int col = 0; col < 3; col++) {
                double acc = 0.0;
                for (int m = 0; m < 3; m++) acc += M[j][m][r] * M[k][m][col];
                blk[r][col] = wp * acc;
            }
            if (j < k) {
                double tmp[3][3];
                for (int r = 0; r < 3; r++)
                for (int col = 0; col < 3; col++) {
                    double acc = 0.0;
                    for (int m = 0; m < 3; m++) acc += Svp[r][m] * M[k][m][col];
                    tmp[r][col] = acc;
                }
                for (int r = 0; r < 3; r++)
                for (int col = 0; col < 3; col++) {
                    double acc = 0.0;
                    for (int m = 0; m < 3; m++) acc += M[j][m][r] * tmp[m][col];
                    blk[r][col] += acc;
                }
            } else if (j > k) {
                double tmp[3][3];
                for (int r = 0; r < 3; r++)
                for (int col = 0; col < 3; col++) {
                    double acc = 0.0;
                    for (int m = 0; m < 3; m++) acc += Svp[r][m] * M[j][m][col];
                    tmp[r][col] = acc;
                }
                for (int r = 0; r < 3; r++)
                for (int col = 0; col < 3; col++) {
                    double acc = 0.0;
                    for (int m = 0; m < 3; m++) acc += M[k][m][r] * tmp[m][col];
                    /* transpose: add (Mk^T Svp Mj)^T_{r, col} = (Mk^T Svp Mj)_{col, r} */
                    blk[col][r] += acc;
                }
            }
            int r0 = 3 * ei[j], c0 = 3 * ei[k];
            for (int r = 0; r < 3; r++)
            for (int col = 0; col < 3; col++)
                out_H[(size_t)(r0 + r) * N + (c0 + col)] += blk[r][col];
        }
    }
    /* Symmetrize */
    for (int i = 0; i < N; i++)
    for (int j = i + 1; j < N; j++) {
        double avg = 0.5 * (out_H[(size_t)i * N + j] + out_H[(size_t)j * N + i]);
        out_H[(size_t)i * N + j] = avg;
        out_H[(size_t)j * N + i] = avg;
    }
    *out_S = S_tot;
    free(U); free(AdU); lat4_free(&lat);
}

/* Exact O(E^2) Levi-Civita contraction M_V[3e+i, 3f+j] = 4 sum eps_ipq eps_jrs PC[3e+p,3f+r] PV[3e+q,3f+s] */
void su2_mv_contraction_c(int E, const double *PC /* [3E*3E] */, const double *PV /* [3E*3E] */, double *out_MV /* [3E*3E] */) {
    int N = 3 * E;
    static const int P1[3] = {1, 2, 0};
    static const int Q1[3] = {2, 0, 1};
    for (int e = 0; e < E; e++) {
        int e3 = 3 * e;
        for (int f = 0; f < E; f++) {
            int f3 = 3 * f;
            for (int i = 0; i < 3; i++) {
                int p = e3 + P1[i], q = e3 + Q1[i];
                const double *PCp = PC + (size_t)p * N + f3;
                const double *PCq = PC + (size_t)q * N + f3;
                const double *PVp = PV + (size_t)p * N + f3;
                const double *PVq = PV + (size_t)q * N + f3;
                double *dst = out_MV + (size_t)(e3 + i) * N + f3;
                for (int j = 0; j < 3; j++) {
                    int r = P1[j], s = Q1[j];
                    dst[j] = 4.0 * (
                        PCp[r] * PVq[s] - PCp[s] * PVq[r]
                      - PCq[r] * PVp[s] + PCq[s] * PVp[r]
                    );
                }
            }
        }
    }
}

/* ======================= EXP B1: EXACT HORIZONTAL FLOW JACOBIAN J_t ======================= */
/* Computes J_t[i, k] = <H_out[:, i], D Phi_t(U0)[H_in[:, k]]> (row-major dim_H x dim_H)
 * where H_in, H_out are (3E x dim_H) row-major orthonormal horizontal bases at U0 and U_t! */
void compute_su2_flow_jacobian_fd(
    int L, const double *U0_in /* [4*E] */,
    const double *H_in /* [3E * dim_H] */, const double *H_out /* [3E * dim_H] */,
    int dim_H, double t_total, double dt, double eps_fd,
    double *out_J /* [dim_H * dim_H] */
) {
    lat4_t lat; lat4_init(&lat, L);
    int E = 4 * lat.V, N = 3 * E;
    su2_t *U0 = (su2_t *)malloc((size_t)E * sizeof(su2_t));
    su2_t *Up = (su2_t *)malloc((size_t)E * sizeof(su2_t));
    su2_t *Um = (su2_t *)malloc((size_t)E * sizeof(su2_t));
    for (int u = 0; u < E; u++) U0[u] = (su2_t){U0_in[4*u+0], U0_in[4*u+1], U0_in[4*u+2], U0_in[4*u+3]};
    double *Z0 = (double *)malloc((size_t)N * sizeof(double));
    double *Z1 = (double *)malloc((size_t)N * sizeof(double));
    double *Z2 = (double *)malloc((size_t)N * sizeof(double));
    double *Yk = (double *)malloc((size_t)N * sizeof(double));
    double inv2e = 1.0 / (2.0 * eps_fd);

    for (int k = 0; k < dim_H; k++) {
        for (int u = 0; u < E; u++) {
            double v0 = eps_fd * H_in[(size_t)(3*u+0) * dim_H + k];
            double v1 = eps_fd * H_in[(size_t)(3*u+1) * dim_H + k];
            double v2 = eps_fd * H_in[(size_t)(3*u+2) * dim_H + k];
            Up[u] = su2_proj(su2_mul(U0[u], su2_exp_vec(+v0, +v1, +v2)));
            Um[u] = su2_proj(su2_mul(U0[u], su2_exp_vec(-v0, -v1, -v2)));
        }
        ym_flow_su2_rk3_lat(&lat, Up, t_total, dt, Z0, Z1, Z2);
        ym_flow_su2_rk3_lat(&lat, Um, t_total, dt, Z0, Z1, Z2);
        for (int u = 0; u < E; u++) {
            su2_t dq = su2_mul(su2_dag(Um[u]), Up[u]);
            double lv[3];
            su2_log_vec(dq, lv);
            Yk[3*u+0] = inv2e * lv[0];
            Yk[3*u+1] = inv2e * lv[1];
            Yk[3*u+2] = inv2e * lv[2];
        }
        /* Project onto H_out: J[i, k] = sum_n H_out[n, i] * Yk[n] */
        for (int i = 0; i < dim_H; i++) out_J[(size_t)i * dim_H + k] = 0.0;
        for (int n = 0; n < N; n++) {
            double yn = Yk[n];
            const double *hrow = H_out + (size_t)n * dim_H;
            for (int i = 0; i < dim_H; i++) out_J[(size_t)i * dim_H + k] += hrow[i] * yn;
        }
    }
    free(U0); free(Up); free(Um); free(Z0); free(Z1); free(Z2); free(Yk);
    lat4_free(&lat);
}

void compute_u1_flow_jacobian_fd(
    int L, const double *th0 /* [E] */,
    const double *H_basis /* [E * dim_H] */, int dim_H,
    double t_total, double dt, double eps_fd,
    double *out_J /* [dim_H * dim_H] */
) {
    lat4_t lat; lat4_init(&lat, L);
    int E = 4 * lat.V;
    double *tp = (double *)malloc((size_t)E * sizeof(double));
    double *tm = (double *)malloc((size_t)E * sizeof(double));
    double *Yk = (double *)malloc((size_t)E * sizeof(double));
    double inv2e = 1.0 / (2.0 * eps_fd);
    for (int k = 0; k < dim_H; k++) {
        for (int u = 0; u < E; u++) {
            double dv = eps_fd * H_basis[(size_t)u * dim_H + k];
            tp[u] = th0[u] + dv; tm[u] = th0[u] - dv;
        }
        ym_flow_u1_rk3(L, tp, t_total, dt);
        ym_flow_u1_rk3(L, tm, t_total, dt);
        for (int u = 0; u < E; u++) Yk[u] = inv2e * (tp[u] - tm[u]);
        for (int i = 0; i < dim_H; i++) out_J[(size_t)i * dim_H + k] = 0.0;
        for (int u = 0; u < E; u++) {
            double yu = Yk[u];
            const double *hrow = H_basis + (size_t)u * dim_H;
            for (int i = 0; i < dim_H; i++) out_J[(size_t)i * dim_H + k] += hrow[i] * yu;
        }
    }
    free(tp); free(tm); free(Yk); lat4_free(&lat);
}

/* ======================= MANDATORY SELF-TEST ST1 (O(2) RK3 GAUGE COVARIANCE) ======================= */
void test_wave36_o2_flow_gcov(uint64_t seed, double *out_errs /* [2] */) {
    lat4_t lat; lat4_init(&lat, 3);
    rng_t rng; rng_init(&rng, seed);
    int E = 4 * lat.V;
    double *a = (double *)malloc((size_t)2 * E * sizeof(double));
    double *b = (double *)malloc((size_t)2 * E * sizeof(double));
    double *al = (double *)malloc((size_t)lat.V * sizeof(double));
    for (int v = 0; v < lat.V; v++) al[v] = (2.0 * rng_u01(&rng) - 1.0) * M_PI;
    /* Random mixed s in {0,1} config! */
    for (int x = 0; x < lat.V; x++)
    for (int mu = 0; mu < 4; mu++) {
        int u = 4 * x + mu, y = lat.up[4*x + mu];
        int s = (rng_u01(&rng) < 0.5) ? 0 : 1;
        double th = (2.0 * rng_u01(&rng) - 1.0) * M_PI;
        a[2*u+0] = (double)s; a[2*u+1] = th;
        /* R(al_x) C^s R(th) R(-al_y) = C^s R((-1)^s al_x + th - al_y) */
        b[2*u+0] = (double)s; b[2*u+1] = th + (s ? -al[x] : al[x]) - al[y];
    }
    /* Check exact force = -dS_W/dth vs FD on random mixed s config! */
    int *s_arr = (int *)malloc((size_t)E * sizeof(int));
    double *th = (double *)malloc((size_t)E * sizeof(double));
    double *Z  = (double *)malloc((size_t)E * sizeof(double));
    for (int u = 0; u < E; u++) { s_arr[u] = (int)a[2*u+0]; th[u] = a[2*u+1]; }
    compute_o2_wilson_force(&lat, s_arr, th, Z);
    double err_fd = 0.0, h = 1e-6;
    for (int u = 0; u < 16; u++) {
        double S1 = 0.0, S2 = 0.0, t0 = th[u];
        for (int pass = 0; pass < 2; pass++) {
            th[u] = t0 + ((pass == 0) ? -h : +h);
            double S = 0.0;
            for (int x = 0; x < lat.V; x++)
            for (int d1 = 0; d1 < 4; d1++)
            for (int d2 = d1 + 1; d2 < 4; d2++) {
                int xp1 = lat.up[4*x+d1], xp2 = lat.up[4*x+d2];
                o2_t e0 = {s_arr[4*x+d1], th[4*x+d1]}, e1 = {s_arr[4*xp1+d2], th[4*xp1+d2]};
                o2_t e2 = {s_arr[4*xp2+d1], th[4*xp2+d1]}, e3 = {s_arr[4*x+d2], th[4*x+d2]};
                o2_t P = o2_mul(o2_mul(o2_mul(e0, e1), o2_inv(e2)), o2_inv(e3));
                if (P.s == 0) S += 1.0 - cos(P.th);
            }
            if (pass == 0) S1 = S; else S2 = S;
        }
        th[u] = t0;
        double e = fabs(-(S2 - S1) / (2.0 * h) - Z[u]);
        if (e > err_fd) err_fd = e;
    }

    ym_flow_o2_rk3(3, a, 0.10, 0.01);
    ym_flow_o2_rk3(3, b, 0.10, 0.01);
    double err_gc = 0.0;
    for (int x = 0; x < lat.V; x++)
    for (int mu = 0; mu < 4; mu++) {
        int u = 4 * x + mu, y = lat.up[4*x + mu];
        int s = (int)a[2*u+0];
        double exp_b = a[2*u+1] + (s ? -al[x] : al[x]) - al[y];
        double d = fabs(wrap_pi(b[2*u+1] - exp_b));
        if (d > err_gc) err_gc = d;
    }
    out_errs[0] = err_fd; out_errs[1] = err_gc;
    free(a); free(b); free(al); free(s_arr); free(th); free(Z); lat4_free(&lat);
}
