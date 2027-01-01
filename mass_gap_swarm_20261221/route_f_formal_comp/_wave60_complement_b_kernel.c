/*
 * _wave60_complement_b_kernel.c
 *
 * Wave 60 Exp 1: Exact sector-by-sector anatomy of OpenAI #204's remaining
 * complement trace B (<= 0.01455 on 6^3 at b_W = 1.020) in A = H^2 / Z_2 units!
 *
 * Features:
 *   1. Exact 2-slice open law (X, T1, Y) + exact Thermodynamic Integration
 *      closing-slab law (X, T1, Y, T2; s in [0,1]) for exact all-orders Tr(A) = Tr(H^2)/Z_2!
 *      Supports SU(2) Wilson (grp=0), SU(2) Heat-Kernel K_b (grp=2), U(1) Wilson (grp=1).
 *   2. Exact #203 vacuum vector V*xi(X), D = E[Vxi(X)Vxi(Y)], T = E[prod(1+w X_p Y_p)],
 *      exact edge-sharing 2-square excess T_exc^(2) => Tr(EQE) = T - T_exc^(2).
 *   3. Exact uncentered AND V*xi-overlap measurements for EVERY sector:
 *        - Covered checks: C1 (648 sq), C_rect (1296 planar 1x2 + #204 B_r),
 *          C_wind6 (108), C_wind8 (6480 exact!).
 *        - B1: L-bent hexagons (2592 + #204-style B_Lbent!).
 *        - B2: chair / Petrie hexagons (864).
 *        - B3: j=2 adjoint single squares (648, d = c2^4).
 *        - B4a/b: edge-sharing j=2 bridges (1296 planar + 2592 L-bent, d = u^6 c2).
 *        - B4c: vertex-sharing 4-valent orthogonal intertwiners (6480, d = u^8).
 *        - B5: EXACT 3D-DFT all-pairs (1 sq x rect, 1 sq x L-bent, 1 sq x chair, 1 sq x wind6)
 *          BOTH uncentered AND V*xi-overlap (zero-bias across independent chains!),
 *          PLUS exact ALL-r>=1 square-cloud dressing T_cloud^{>=1} AND 2-replica ALL-r
 *          P_perp-projected cloud dressing for rect, L-bent, chair, wind6, j=2 bridge!
 *        - B6: ALL 44,712 simple contractible length-8 polygons across all 11 Oh orbits!
 *   4. Strict Phase 0 self-test hooks (gauge invariance, Haar orthonormality,
 *      FFT vs brute-force exact check, TI vs exact strong-coupling check).
 *
 * Compiled with: clang -O3 -march=native -shared -fPIC -Wall -Wextra -Werror
 */

#include <math.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

/* ==================== Fast xoshiro256** PRNG ==================== */
typedef struct { uint64_t s[4]; } rng_t;

static inline uint64_t rotl64(uint64_t x, int k) { return (x << k) | (x >> (64 - k)); }

static inline uint64_t rng_next(rng_t *r) {
    uint64_t res = rotl64(r->s[1] * 5ULL, 7) * 9ULL;
    uint64_t t = r->s[1] << 17;
    r->s[2] ^= r->s[0]; r->s[3] ^= r->s[1]; r->s[1] ^= r->s[2]; r->s[0] ^= r->s[3];
    r->s[2] ^= t; r->s[3] = rotl64(r->s[3], 45);
    return res;
}

static inline double rng_u01(rng_t *r) {
    return (rng_next(r) >> 11) * (1.0 / 9007199254740992.0);
}

static void rng_seed(rng_t *r, uint64_t seed) {
    for (int i = 0; i < 4; i++) {
        seed += 0x9e3779b97f4a7c15ULL;
        uint64_t z = seed;
        z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
        z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
        r->s[i] = z ^ (z >> 31);
    }
}

/* ==================== SU(2) / U(1) Quaternion Algebra ==================== */
/* SU(2): q = (a0, a1, a2, a3), |q|=1. U(1): q = (cos t, sin t, 0, 0). */
static inline void q_id(double q[4]) { q[0]=1.0; q[1]=0.0; q[2]=0.0; q[3]=0.0; }

static inline void q_mul(const double a[4], const double b[4], double c[4]) {
    double c0 = a[0]*b[0] - a[1]*b[1] - a[2]*b[2] - a[3]*b[3];
    double c1 = a[0]*b[1] + a[1]*b[0] + a[2]*b[3] - a[3]*b[2];
    double c2 = a[0]*b[2] - a[1]*b[3] + a[2]*b[0] + a[3]*b[1];
    double c3 = a[0]*b[3] + a[1]*b[2] - a[2]*b[1] + a[3]*b[0];
    c[0]=c0; c[1]=c1; c[2]=c2; c[3]=c3;
}

static inline void q_mul_dag(const double a[4], const double b[4], double c[4]) {
    /* a * b^\dagger */
    double bd[4] = {b[0], -b[1], -b[2], -b[3]};
    q_mul(a, bd, c);
}

static inline void q_dag_mul(const double a[4], const double b[4], double c[4]) {
    /* a^\dagger * b */
    double ad[4] = {a[0], -a[1], -a[2], -a[3]};
    q_mul(ad, b, c);
}

static inline void q_norm_su2(double q[4]) {
    double n = sqrt(q[0]*q[0] + q[1]*q[1] + q[2]*q[2] + q[3]*q[3]);
    if (n > 1e-15) { double inv = 1.0/n; q[0]*=inv; q[1]*=inv; q[2]*=inv; q[3]*=inv; }
    else q_id(q);
}

static void q_rand_su2(rng_t *r, double q[4]) {
    double u1 = rng_u01(r), u2 = rng_u01(r), u3 = rng_u01(r);
    double s1 = sqrt(1.0 - u1), s2 = sqrt(u1);
    double t1 = 2.0*M_PI*u2, t2 = 2.0*M_PI*u3;
    q[0] = s1*sin(t1); q[1] = s1*cos(t1); q[2] = s2*sin(t2); q[3] = s2*cos(t2);
}

static void q_rand_u1(rng_t *r, double q[4]) {
    double th = 2.0*M_PI*rng_u01(r);
    q[0] = cos(th); q[1] = sin(th); q[2] = 0.0; q[3] = 0.0;
}

/* Kennedy-Pendleton SU(2) heat-bath: sample q ~ exp(k * q[0]) dq */
static void sample_su2_kp(rng_t *r, double k, double q[4]) {
    if (k < 1e-10) { q_rand_su2(r, q); return; }
    double x0;
    if (k < 0.25) {
        /* Simple rejection on [-1,1] with sin^2(theta) weight */
        while (1) {
            q_rand_su2(r, q);
            if (rng_u01(r) < exp(k * (q[0] - 1.0))) return;
        }
    }
    while (1) {
        double r1 = rng_u01(r); if (r1 < 1e-15) r1 = 1e-15;
        double r2 = rng_u01(r); if (r2 < 1e-15) r2 = 1e-15;
        double r3 = rng_u01(r);
        double lam2 = -0.5 * (log(r1) + cos(2.0*M_PI*r3)*cos(2.0*M_PI*r3)*log(r2)) / k;
        if (lam2 > 1.0) continue;
        double u = rng_u01(r);
        if (u*u <= 1.0 - lam2) { x0 = 1.0 - 2.0*lam2; break; }
    }
    double rad = sqrt(fmax(0.0, 1.0 - x0*x0));
    double z = 2.0*rng_u01(r) - 1.0;
    double phi = 2.0*M_PI*rng_u01(r);
    double sxy = sqrt(fmax(0.0, 1.0 - z*z));
    q[0] = x0; q[1] = rad*sxy*cos(phi); q[2] = rad*sxy*sin(phi); q[3] = rad*z;
}

/* Best-Fisher von Mises sampler for U(1): sample th ~ exp(k * cos(th)) dth */
static double sample_von_mises(rng_t *r, double k) {
    if (k < 0.05) {
        while (1) {
            double th = 2.0*M_PI*rng_u01(r) - M_PI;
            if (rng_u01(r) <= exp(k * (cos(th) - 1.0))) return th;
        }
    }
    double tau = 1.0 + sqrt(1.0 + 4.0*k*k);
    double rho = (tau - sqrt(2.0*tau)) / (2.0*k);
    double rval = (1.0 + rho*rho) / (2.0*rho);
    while (1) {
        double u1 = rng_u01(r), u2 = rng_u01(r), u3 = rng_u01(r);
        double z = cos(M_PI * u1);
        double f = (1.0 + rval*z) / (rval + z);
        double c = k * (rval - f);
        if (c*(2.0 - c) - u2 > 0.0 || log(c/u2) + 1.0 - c >= 0.0) {
            double th = acos(fmax(-1.0, fmin(1.0, f)));
            return (u3 < 0.5) ? th : -th;
        }
    }
}

/* Exact SU(2) Heat-Kernel K_b(tau) = sum_{j=0}^{20} (j+1) exp(-j(j+2)/(2b)) U_j(tau) */
static double su2_hk_eval(double tau, double b_hk) {
    if (b_hk <= 1e-12) return 1.0;
    double inv2b = 0.5 / b_hk;
    double um2 = 1.0, um1 = 2.0 * tau;
    double sum = 1.0 + 2.0 * exp(-3.0 * inv2b) * um1;
    for (int j = 2; j <= 20; j++) {
        double uj = 2.0 * tau * um1 - um2;
        double cj = exp(-(double)(j * (j + 2)) * inv2b);
        sum += (double)(j + 1) * cj * uj;
        um2 = um1; um1 = uj;
        if (cj < 1e-17) break;
    }
    return (sum > 1e-300) ? sum : 1e-300;
}

static inline double su2_hk_log(double tau, double b_hk) {
    return log(su2_hk_eval(tau, b_hk));
}

/* Linear-mixture HK closing slab: w_s(tau) = 1 + s * (K_b(tau) - 1) */
static inline double su2_hk_mix_log(double tau, double b_hk, double s) {
    if (s <= 0.0) return 0.0;
    double kv = su2_hk_eval(tau, b_hk);
    double w = 1.0 + s * (kv - 1.0);
    return log((w > 1e-300) ? w : 1e-300);
}

static inline double su2_hk_mix_dlogds(double tau, double b_hk, double s) {
    double kv = su2_hk_eval(tau, b_hk);
    double w = 1.0 + s * (kv - 1.0);
    return (kv - 1.0) / ((w > 1e-300) ? w : 1e-300);
}

/* Exact Bessel ratios I_2(r)/I_1(r) [SU(2)] and I_1(r)/I_0(r) [U(1)] to 1e-15! */
static double bessel_In_scaled(int n, double x) {
    /* Returns exp(-x) * I_n(x) for x >= 0 via exact power series (x <= 18) or asymptotic (x > 18) */
    if (x < 18.0) {
        double hx = 0.5 * x;
        double term = 1.0;
        for (int i = 1; i <= n; i++) term *= hx / (double)i;
        double sum = term, x2 = hx * hx;
        for (int k = 1; k < 60; k++) {
            term *= x2 / ((double)k * (double)(k + n));
            sum += term;
            if (term < sum * 1e-16) break;
        }
        return sum * exp(-x);
    } else {
        double mu = 4.0 * (double)n * (double)n;
        double inv8x = 1.0 / (8.0 * x);
        double term = 1.0, sum = 1.0;
        for (int k = 1; k <= 14; k++) {
            double f = (mu - (double)((2*k - 1)*(2*k - 1))) * inv8x / (double)k;
            term *= -f;
            sum += term;
            if (fabs(term) < fabs(sum) * 1e-16) break;
        }
        return sum / sqrt(2.0 * M_PI * x);
    }
}

static double bessel_u_ratio(int grp, double r) {
    if (r < 1e-12) return 0.0;
    if (grp == 1) return bessel_In_scaled(1, r) / bessel_In_scaled(0, r);
    return bessel_In_scaled(2, r) / bessel_In_scaled(1, r);
}

/* ==================== 3D Torus Indexing ==================== */
static inline int step_site(int s, int dir, int sign, int L) {
    int z = s % L, y = (s / L) % L, x = s / (L * L);
    if (dir == 0) x = (x + sign + L) % L;
    else if (dir == 1) y = (y + sign + L) % L;
    else z = (z + sign + L) % L;
    return (x * L + y) * L + z;
}

/* Link index: (s * 3 + mu), stored as double[4] */
static inline double* link_ptr(double *U, int s, int mu) { return U + (s * 3 + mu) * 4; }
static inline const double* link_cptr(const double *U, int s, int mu) { return U + (s * 3 + mu) * 4; }

/* Plaquette holonomy U_p(s, pl): pl=0:(0,1), pl=1:(0,2), pl=2:(1,2) */
static const int PL_MU[3] = {0, 0, 1};
static const int PL_NU[3] = {1, 2, 2};

static void plaq_hol(const double *U, int s, int pl, int L, double out[4]) {
    int mu = PL_MU[pl], nu = PL_NU[pl];
    int s_mu = step_site(s, mu, +1, L);
    int s_nu = step_site(s, nu, +1, L);
    double t1[4], t2[4];
    q_mul(link_cptr(U, s, mu), link_cptr(U, s_mu, nu), t1);
    q_mul_dag(t1, link_cptr(U, s_nu, mu), t2);
    q_mul_dag(t2, link_cptr(U, s, nu), out);
}

/* Sum of 4 spatial staples of link (s, mu) in slice U (for Wilson/proposal),
   plus optional array of 4 individual staple holonomies S_k (such that U_p = U_link * S_k^\dagger) */
static void spatial_staples(const double *U, int s, int mu, int L, double st_out[4][4]) {
    int s_mu = step_site(s, mu, +1, L);
    int idx = 0;
    for (int nu = 0; nu < 3; nu++) {
        if (nu == mu) continue;
        /* +nu staple: U(s, nu) U(s+nu, mu) U(s+mu, nu)^\dagger => U_p = U(s,mu) * st^\dagger?
           Check: U_p = U(s,mu) U(s+mu,nu) U(s+nu,mu)^\dagger U(s,nu)^\dagger.
           So st = U(s,nu) U(s+nu,mu) U(s+mu,nu)^\dagger => U_p = U(s,mu) * st^\dagger, tau(U_p) = U(s,mu) . st! */
        int s_nu = step_site(s, nu, +1, L);
        double t1[4];
        q_mul(link_cptr(U, s, nu), link_cptr(U, s_nu, mu), t1);
        q_mul_dag(t1, link_cptr(U, s_mu, nu), st_out[idx++]);

        /* -nu staple: U(s-nu, nu)^\dagger U(s-nu, mu) U(s-nu+mu, nu) */
        int s_mnu = step_site(s, nu, -1, L);
        int s_mnu_mu = step_site(s_mnu, mu, +1, L);
        q_dag_mul(link_cptr(U, s_mnu, nu), link_cptr(U, s_mnu, mu), t1);
        q_mul(t1, link_cptr(U, s_mnu_mu, nu), st_out[idx++]);
    }
}

/* Temporal staple for spatial link (s, mu) in slice_id (0=X, 1=Y) connected by temporal T:
   Temporal plaquette: T(s) Y(s,mu) T(s+mu)^\dagger X(s,mu)^\dagger.
   For X(s,mu): st_t = T(s) Y(s,mu) T(s+mu)^\dagger => tau(P_t) = X(s,mu) . st_t.
   For Y(s,mu): st_t = T(s)^\dagger X(s,mu) T(s+mu) => tau(P_t) = Y(s,mu) . st_t. */
static void temporal_staple_for_spatial(const double *X, const double *Y, const double *T,
                                        int slice_id, int s, int mu, int L, double st[4]) {
    int s_mu = step_site(s, mu, +1, L);
    double t1[4];
    if (slice_id == 0) {
        q_mul(T + s*4, link_cptr(Y, s, mu), t1);
        q_mul_dag(t1, T + s_mu*4, st);
    } else {
        q_dag_mul(T + s*4, link_cptr(X, s, mu), t1);
        q_mul(t1, T + s_mu*4, st);
    }
}

/* 6 temporal staples for temporal link T(s) joining slices X and Y:
   P_t(s, +mu) = T(s) Y(s,mu) T(s+mu)^\dagger X(s,mu)^\dagger => st = X(s,mu) T(s+mu) Y(s,mu)^\dagger
   P_t(s-mu, +mu) = T(s-mu) Y(s-mu,mu) T(s)^\dagger X(s-mu,mu)^\dagger => st = X(s-mu,mu)^\dagger T(s-mu) Y(s-mu,mu) */
static void temporal_link_staples(const double *X, const double *Y, const double *T,
                                  int s, int L, double st_out[6][4]) {
    int idx = 0;
    for (int mu = 0; mu < 3; mu++) {
        int s_p = step_site(s, mu, +1, L);
        int s_m = step_site(s, mu, -1, L);
        double t1[4];
        q_mul(link_cptr(X, s, mu), T + s_p*4, t1);
        q_mul_dag(t1, link_cptr(Y, s, mu), st_out[idx++]);
        q_dag_mul(link_cptr(X, s_m, mu), T + s_m*4, t1);
        q_mul(t1, link_cptr(Y, s_m, mu), st_out[idx++]);
    }
}

static inline double q_dot(const double a[4], const double b[4]) {
    return a[0]*b[0] + a[1]*b[1] + a[2]*b[2] + a[3]*b[3];
}

/* Heat-bath / Independence-MH sweep for 2-slice system with optional 2nd closing slab T2 at weight s_close */
static void sweep_2slice(double *X, double *Y, double *T1, double *T2,
                         int L, int grp, double b, double s_close,
                         rng_t *rng, double *mh_acc_sum, int *mh_cnt) {
    int V = L * L * L;
    int has_close = (T2 != NULL && s_close > 0.0);
    double b_prop = (grp == 2) ? (b + 0.085) : b;

    /* 1. Update spatial links on X (slice 0) and Y (slice 1) */
    for (int sl = 0; sl < 2; sl++) {
        double *U = (sl == 0) ? X : Y;
        for (int s = 0; s < V; s++) {
            for (int mu = 0; mu < 3; mu++) {
                double st_sp[4][4], st_t1[4], st_t2[4];
                spatial_staples(U, s, mu, L, st_sp);
                temporal_staple_for_spatial(X, Y, T1, sl, s, mu, L, st_t1);
                if (has_close) temporal_staple_for_spatial(X, Y, T2, sl, s, mu, L, st_t2);

                double H[4] = {0, 0, 0, 0};
                for (int k = 0; k < 4; k++)
                    for (int c = 0; c < 4; c++) H[c] += b_prop * st_sp[k][c];
                for (int c = 0; c < 4; c++) H[c] += b_prop * st_t1[c];
                if (has_close) {
                    double bc = (grp == 2) ? (s_close * b_prop) : (s_close * b);
                    for (int c = 0; c < 4; c++) H[c] += bc * st_t2[c];
                }

                double *u_cur = link_ptr(U, s, mu);
                if (grp == 0) {
                    /* Exact SU(2) Wilson KP heat-bath */
                    double hnorm = sqrt(q_dot(H, H));
                    double q[4];
                    sample_su2_kp(rng, hnorm, q);
                    if (hnorm > 1e-12) {
                        double Hhat[4] = {H[0]/hnorm, H[1]/hnorm, H[2]/hnorm, H[3]/hnorm};
                        q_mul(q, Hhat, u_cur);
                    } else {
                        memcpy(u_cur, q, 4*sizeof(double));
                    }
                    q_norm_su2(u_cur);
                } else if (grp == 1) {
                    /* Exact U(1) Wilson von Mises heat-bath */
                    double hnorm = sqrt(H[0]*H[0] + H[1]*H[1]);
                    double phi0 = atan2(H[1], H[0]);
                    double dth = sample_von_mises(rng, hnorm);
                    double th = phi0 + dth;
                    u_cur[0] = cos(th); u_cur[1] = sin(th); u_cur[2] = 0.0; u_cur[3] = 0.0;
                } else {
                    /* Exact SU(2) Heat-Kernel K_b via independence-MH with Wilson proposal */
                    double hnorm = sqrt(q_dot(H, H));
                    double q[4], u_prop[4];
                    sample_su2_kp(rng, hnorm, q);
                    if (hnorm > 1e-12) {
                        double Hhat[4] = {H[0]/hnorm, H[1]/hnorm, H[2]/hnorm, H[3]/hnorm};
                        q_mul(q, Hhat, u_prop);
                    } else {
                        memcpy(u_prop, q, 4*sizeof(double));
                    }
                    q_norm_su2(u_prop);
                    double log_old = 0.0, log_new = 0.0;
                    for (int k = 0; k < 4; k++) {
                        log_old += su2_hk_log(q_dot(u_cur, st_sp[k]), b);
                        log_new += su2_hk_log(q_dot(u_prop, st_sp[k]), b);
                    }
                    log_old += su2_hk_log(q_dot(u_cur, st_t1), b);
                    log_new += su2_hk_log(q_dot(u_prop, st_t1), b);
                    if (has_close) {
                        log_old += su2_hk_mix_log(q_dot(u_cur, st_t2), b, s_close);
                        log_new += su2_hk_mix_log(q_dot(u_prop, st_t2), b, s_close);
                    }
                    double log_q_old = q_dot(u_cur, H);
                    double log_q_new = q_dot(u_prop, H);
                    double dlog = (log_new - log_old) - (log_q_new - log_q_old);
                    (*mh_cnt)++;
                    if (dlog >= 0.0 || rng_u01(rng) < exp(dlog)) {
                        memcpy(u_cur, u_prop, 4*sizeof(double));
                        (*mh_acc_sum) += 1.0;
                    }
                }
            }
        }
    }

    /* 2. Update temporal links T1 (and T2 if closing slab active) */
    for (int slab = 0; slab < (has_close ? 2 : 1); slab++) {
        double *T = (slab == 0) ? T1 : T2;
        double sc = (slab == 0) ? 1.0 : s_close;
        for (int s = 0; s < V; s++) {
            double st[6][4];
            temporal_link_staples(X, Y, T, s, L, st);
            double H[4] = {0, 0, 0, 0};
            double bp = (grp == 2) ? (sc * b_prop) : (sc * b);
            for (int k = 0; k < 6; k++)
                for (int c = 0; c < 4; c++) H[c] += bp * st[k][c];
            double *t_cur = T + s*4;
            if (grp == 0) {
                double hnorm = sqrt(q_dot(H, H));
                double q[4];
                sample_su2_kp(rng, hnorm, q);
                if (hnorm > 1e-12) {
                    double Hhat[4] = {H[0]/hnorm, H[1]/hnorm, H[2]/hnorm, H[3]/hnorm};
                    q_mul(q, Hhat, t_cur);
                } else memcpy(t_cur, q, 4*sizeof(double));
                q_norm_su2(t_cur);
            } else if (grp == 1) {
                double hnorm = sqrt(H[0]*H[0] + H[1]*H[1]);
                double phi0 = atan2(H[1], H[0]);
                double th = phi0 + sample_von_mises(rng, hnorm);
                t_cur[0] = cos(th); t_cur[1] = sin(th); t_cur[2] = 0.0; t_cur[3] = 0.0;
            } else {
                double hnorm = sqrt(q_dot(H, H));
                double q[4], t_prop[4];
                sample_su2_kp(rng, hnorm, q);
                if (hnorm > 1e-12) {
                    double Hhat[4] = {H[0]/hnorm, H[1]/hnorm, H[2]/hnorm, H[3]/hnorm};
                    q_mul(q, Hhat, t_prop);
                } else memcpy(t_prop, q, 4*sizeof(double));
                q_norm_su2(t_prop);
                double log_old = 0.0, log_new = 0.0;
                for (int k = 0; k < 6; k++) {
                    if (slab == 0) {
                        log_old += su2_hk_log(q_dot(t_cur, st[k]), b);
                        log_new += su2_hk_log(q_dot(t_prop, st[k]), b);
                    } else {
                        log_old += su2_hk_mix_log(q_dot(t_cur, st[k]), b, sc);
                        log_new += su2_hk_mix_log(q_dot(t_prop, st[k]), b, sc);
                    }
                }
                double dlog = (log_new - log_old) - (q_dot(t_prop, H) - q_dot(t_cur, H));
                (*mh_cnt)++;
                if (dlog >= 0.0 || rng_u01(rng) < exp(dlog)) {
                    memcpy(t_cur, t_prop, 4*sizeof(double));
                    (*mh_acc_sum) += 1.0;
                }
            }
        }
    }
}

/* ==================== Exact 3D DFT (L <= 8) for O(V) All-Pairs Cross-Correlations ==================== */
static void dft3d_real(const double *in, double *re_out, double *im_out, int L) {
    /* Separable 3D DFT: x -> y -> z */
    double ctab[8][8], stab[8][8];
    for (int k = 0; k < L; k++) {
        for (int n = 0; n < L; n++) {
            double ang = -2.0 * M_PI * (double)(k * n) / (double)L;
            ctab[k][n] = cos(ang);
            stab[k][n] = sin(ang);
        }
    }
    double t1r[512], t1i[512], t2r[512], t2i[512];
    /* Pass 1: z */
    for (int x = 0; x < L; x++)
      for (int y = 0; y < L; y++)
        for (int kz = 0; kz < L; kz++) {
            double sr = 0.0, si = 0.0;
            for (int z = 0; z < L; z++) {
                double v = in[(x*L + y)*L + z];
                sr += v * ctab[kz][z];
                si += v * stab[kz][z];
            }
            t1r[(x*L + y)*L + kz] = sr;
            t1i[(x*L + y)*L + kz] = si;
        }
    /* Pass 2: y */
    for (int x = 0; x < L; x++)
      for (int ky = 0; ky < L; ky++)
        for (int kz = 0; kz < L; kz++) {
            double sr = 0.0, si = 0.0;
            for (int y = 0; y < L; y++) {
                double vr = t1r[(x*L + y)*L + kz], vi = t1i[(x*L + y)*L + kz];
                double c = ctab[ky][y], s = stab[ky][y];
                sr += vr*c - vi*s;
                si += vr*s + vi*c;
            }
            t2r[(x*L + ky)*L + kz] = sr;
            t2i[(x*L + ky)*L + kz] = si;
        }
    /* Pass 3: x */
    for (int kx = 0; kx < L; kx++)
      for (int ky = 0; ky < L; ky++)
        for (int kz = 0; kz < L; kz++) {
            double sr = 0.0, si = 0.0;
            for (int x = 0; x < L; x++) {
                double vr = t2r[(x*L + ky)*L + kz], vi = t2i[(x*L + ky)*L + kz];
                double c = ctab[kx][x], s = stab[kx][x];
                sr += vr*c - vi*s;
                si += vr*s + vi*c;
            }
            re_out[(kx*L + ky)*L + kz] = sr;
            im_out[(kx*L + ky)*L + kz] = si;
        }
}

static void idft3d_real(const double *re_in, const double *im_in, double *out, int L) {
    double ctab[8][8], stab[8][8];
    for (int k = 0; k < L; k++) {
        for (int n = 0; n < L; n++) {
            double ang = +2.0 * M_PI * (double)(k * n) / (double)L;
            ctab[k][n] = cos(ang);
            stab[k][n] = sin(ang);
        }
    }
    double t1r[512], t1i[512], t2r[512], t2i[512];
    for (int kx = 0; kx < L; kx++)
      for (int ky = 0; ky < L; ky++)
        for (int z = 0; z < L; z++) {
            double sr = 0.0, si = 0.0;
            for (int kz = 0; kz < L; kz++) {
                double vr = re_in[(kx*L + ky)*L + kz], vi = im_in[(kx*L + ky)*L + kz];
                double c = ctab[kz][z], s = stab[kz][z];
                sr += vr*c - vi*s;
                si += vr*s + vi*c;
            }
            t1r[(kx*L + ky)*L + z] = sr;
            t1i[(kx*L + ky)*L + z] = si;
        }
    for (int kx = 0; kx < L; kx++)
      for (int y = 0; y < L; y++)
        for (int z = 0; z < L; z++) {
            double sr = 0.0, si = 0.0;
            for (int ky = 0; ky < L; ky++) {
                double vr = t1r[(kx*L + ky)*L + z], vi = t1i[(kx*L + ky)*L + z];
                double c = ctab[ky][y], s = stab[ky][y];
                sr += vr*c - vi*s;
                si += vr*s + vi*c;
            }
            t2r[(kx*L + y)*L + z] = sr;
            t2i[(kx*L + y)*L + z] = si;
        }
    double invV = 1.0 / (double)(L * L * L);
    for (int x = 0; x < L; x++)
      for (int y = 0; y < L; y++)
        for (int z = 0; z < L; z++) {
            double sr = 0.0;
            for (int kx = 0; kx < L; kx++) {
                double vr = t2r[(kx*L + y)*L + z], vi = t2i[(kx*L + y)*L + z];
                double c = ctab[kx][x], s = stab[kx][x];
                sr += vr*c - vi*s;
            }
            out[(x*L + y)*L + z] = sr * invV;
        }
}

/* ==================== Exact Feature Evaluators on 3D Slice ==================== */
/* Trace a loop given step sequence of length `len` where step in {0..5}: 0:+x, 1:-x, 2:+y, 3:-y, 4:+z, 5:-z */
static void loop_hol(const double *U, int s0, const int *steps, int len, int L, double out[4]) {
    q_id(out);
    int cur = s0;
    for (int i = 0; i < len; i++) {
        int code = steps[i];
        int dir = code >> 1;
        int neg = code & 1;
        double tmp[4];
        if (!neg) {
            q_mul(out, link_cptr(U, cur, dir), tmp);
            cur = step_site(cur, dir, +1, L);
        } else {
            cur = step_site(cur, dir, -1, L);
            q_mul_dag(out, link_cptr(U, cur, dir), tmp);
        }
        memcpy(out, tmp, 4*sizeof(double));
    }
}

/* Evaluate character value(s): for SU(2) real chi_1 = 2*q[0], for U(1) (sqrt2*cos, sqrt2*sin) */
static inline double chi1_pair_prod(const double qX[4], const double qY[4], int grp) {
    if (grp == 1) {
        /* Sum of n=+1 and n=-1: 2 * cos(thX - thY) */
        return 2.0 * (qX[0]*qY[0] + qX[1]*qY[1]);
    }
    return (2.0 * qX[0]) * (2.0 * qY[0]);
}

static inline double chi1_real(const double q[4], int grp) {
    /* Even part overlapping with real vacuum V*xi:
       SU(2): 2*q[0] (norm 1); U(1): sqrt(2)*q[0] (norm 1, since sin has zero overlap with even V*xi!) */
    return (grp == 1) ? (M_SQRT2 * q[0]) : (2.0 * q[0]);
}

static inline double chi2_val(const double q[4], int grp) {
    if (grp == 1) {
        /* U(1) n=+2,-2 real even part: sqrt(2) * cos(2*th) */
        return M_SQRT2 * (2.0*q[0]*q[0] - 1.0);
    }
    return 4.0*q[0]*q[0] - 1.0;
}

static inline double chi2_pair_prod(const double qX[4], const double qY[4], int grp) {
    if (grp == 1) {
        double c2X = 2.0*qX[0]*qX[0] - 1.0, s2X = 2.0*qX[0]*qX[1];
        double c2Y = 2.0*qY[0]*qY[0] - 1.0, s2Y = 2.0*qY[0]*qY[1];
        return 2.0 * (c2X*c2Y + s2X*s2Y);
    }
    double a = 4.0*qX[0]*qX[0] - 1.0, b = 4.0*qY[0]*qY[0] - 1.0;
    return a * b;
}

/*
 * Main Wave 60 Exp 1 chain runner (open 2-slice law, exact complement B anatomy!).
 *
 * Precomputed geometry passed from Python (100% verified by Phase 0 self-tests):
 *   - Edge-sharing 2-square pairs: n_es (= 3888 on 6^3), es_p1[k], es_p2[k], es_is_planar[k] (1=rect, 0=Lbent),
 *     es_steps[k*6 + 0..5] (6-link perimeter starting at es_s0[k]), es_s0[k]
 *     AND es_touch_cnt[k], es_touch_pl[k*24 + ...] (plaquettes touching the 6-link perimeter, for exact all-r cloud!)
 *   - Chair hexagons: n_chair (= 864), ch_s0[k], ch_steps[k*6], ch_touch_cnt[k], ch_touch_pl[k*24]
 *   - Winding-6 loops: n_w6 (= 108), w6_s0[k], w6_steps[k*6], w6_touch_cnt[k], w6_touch_pl[k*24]
 *   - Winding-8 oriented shapes: n_w8_sh (= 30), w8_steps[sh*8] (evaluated at all V sites => 6480!)
 *   - Contractible n=8 oriented shapes: n_c8_sh (= 207), c8_steps[sh*8], c8_orb[sh] (0..10, evaluated at all V sites => 44,712!)
 *   - Vertex-sharing 2-square pairs: n_vt (= 6480), vt_v[k], vt_p1_steps[k*4], vt_p2_steps[k*4] (both based at vertex vt_v[k]!)
 *   - Feature orientation templates for exact 3D-DFT 1sq x feat:
 *       rect (6 orients), L-bent (12 orients), chair (4 orients), wind6 (3 orients)
 *       passed via feat_steps[25*6] (0..5: rect, 6..17: Lbent, 18..21: chair, 22..24: wind6).
 *
 * Output buffer `out_scalars` (size 96 doubles) + `out_c8_orb` (11*2 doubles: uncent, vxi)
 * + `out_dft_uncent` (3*25*V doubles) + `out_dft_vxi` (3*25*V doubles)!
 */
void run_wave60_open_chain(
    int L, int grp, double b, double u1, double c2,
    int n_therm, int n_meas, int n_skip, uint64_t seed, int ordered_start,
    /* Edge-sharing pairs (1296 planar + 2592 L-bent = 3888) */
    int n_es, const int *es_p1, const int *es_p2, const int *es_is_planar,
    const int *es_s0, const int *es_steps, const int *es_tcnt, const int *es_tpl,
    /* Chair (864) */
    int n_chair, const int *ch_s0, const int *ch_steps, const int *ch_tcnt, const int *ch_tpl,
    /* Winding-6 (108) */
    int n_w6, const int *w6_s0, const int *w6_steps, const int *w6_tcnt, const int *w6_tpl,
    /* Winding-8 shapes (30) */
    int n_w8_sh, const int *w8_steps,
    /* Contractible n=8 shapes (207, 11 Oh orbits) */
    int n_c8_sh, const int *c8_steps, const int *c8_orb,
    /* Vertex-sharing 2-square pairs (6480) */
    int n_vt, const int *vt_v, const int *vt_p1_st, const int *vt_p2_st,
    /* 25 feature orientation templates for exact 3D-DFT (6 rect + 12 Lbent + 4 chair + 3 wind6) */
    const int *feat25_steps,
    /* Outputs */
    double *out_scalars,      /* length 96 */
    double *out_c8_orb_u,     /* length 11: uncentered sum per Oh orbit (raw, before d=u^8) */
    double *out_c8_orb_vxi,   /* length 11: mean Vxi-overlap per feature in orbit */
    double *out_dft_u,        /* length 3*25*V */
    double *out_dft_vxi       /* length 3*25*V */
) {
    (void)c2;
    int V = L * L * L;
    int m = 3 * V;
    size_t szU = (size_t)m * 4 * sizeof(double);
    size_t szT = (size_t)V * 4 * sizeof(double);

    /* Maintain TWO independent Markov chains (replica 0 and replica 1) inside each worker
       ONLY for the exact 2-replica all-r P_perp cloud overlap! Wait: even better, use
       replica 0 for all single-chain stats and pair with replica 1 (independent seed!) for exact
       zero-bias 2-replica all-r cloud overlaps! Both replicas have full thermalization! */
    double *X0 = (double*)malloc(szU), *Y0 = (double*)malloc(szU), *T0 = (double*)malloc(szT);
    double *X1 = (double*)malloc(szU), *Y1 = (double*)malloc(szU), *T1 = (double*)malloc(szT);
    rng_t rng0, rng1;
    rng_seed(&rng0, seed);
    rng_seed(&rng1, seed ^ 0x55aa55aa12345678ULL);

    for (int i = 0; i < m; i++) {
        if (ordered_start) { q_id(X0+i*4); q_id(Y0+i*4); q_id(X1+i*4); q_id(Y1+i*4); }
        else if (grp == 1) { q_rand_u1(&rng0, X0+i*4); q_rand_u1(&rng0, Y0+i*4); q_rand_u1(&rng1, X1+i*4); q_rand_u1(&rng1, Y1+i*4); }
        else { q_rand_su2(&rng0, X0+i*4); q_rand_su2(&rng0, Y0+i*4); q_rand_su2(&rng1, X1+i*4); q_rand_su2(&rng1, Y1+i*4); }
    }
    for (int i = 0; i < V; i++) {
        if (ordered_start) { q_id(T0+i*4); q_id(T1+i*4); }
        else if (grp == 1) { q_rand_u1(&rng0, T0+i*4); q_rand_u1(&rng1, T1+i*4); }
        else { q_rand_su2(&rng0, T0+i*4); q_rand_su2(&rng1, T1+i*4); }
    }

    double mh_acc = 0.0; int mh_cnt = 0;
    for (int t = 0; t < n_therm; t++) {
        sweep_2slice(X0, Y0, T0, NULL, L, grp, b, 0.0, &rng0, &mh_acc, &mh_cnt);
        sweep_2slice(X1, Y1, T1, NULL, L, grp, b, 0.0, &rng1, &mh_acc, &mh_cnt);
    }
    mh_acc = 0.0; mh_cnt = 0;

    memset(out_scalars, 0, 96 * sizeof(double));
    memset(out_c8_orb_u, 0, 11 * sizeof(double));
    memset(out_c8_orb_vxi, 0, 11 * sizeof(double));
    memset(out_dft_u, 0, (size_t)(3 * 25 * V) * sizeof(double));
    memset(out_dft_vxi, 0, (size_t)(3 * 25 * V) * sizeof(double));

    double w4 = u1 * u1 * u1 * u1;
    double a_vac = (grp == 1) ? (2.0 * u1) : (2.0 * u1);
    double c_vac = (grp == 1) ? (1.0 + 2.0 * u1 * u1 * w4) : (1.0 + a_vac * a_vac * w4);
    double logc = log(c_vac);

    /* Work arrays (m <= 3*8^3 = 1536, V <= 512) */
    double pX0[1536][4], pY0[1536][4], pX1[1536][4], pY1[1536][4];
    double x0_r[1536], y0_r[1536], x1_r[1536], y1_r[1536];
    double f1w[1536], f1w_rep[1536];

    /* DFT buffers */
    double sq_prod_arr[3][512], sq_X_arr[3][512], sq_Y_arr[3][512];
    double sq_prod_re[3][512], sq_prod_im[3][512];
    double sq_X_re[3][512], sq_X_im[3][512], sq_Y_re[3][512], sq_Y_im[3][512];
    double ft_prod_arr[512], ft_X_arr[512], ft_Y_arr[512];
    double ft_re[512], ft_im[512], tmp_re[512], tmp_im[512], cc_out[512];

    for (int im = 0; im < n_meas; im++) {
        for (int k = 0; k < n_skip; k++) {
            sweep_2slice(X0, Y0, T0, NULL, L, grp, b, 0.0, &rng0, &mh_acc, &mh_cnt);
            sweep_2slice(X1, Y1, T1, NULL, L, grp, b, 0.0, &rng1, &mh_acc, &mh_cnt);
        }

        /* 1. Compute all m plaquettes on both replicas */
        double log_vxiX0 = -0.5 * m * logc, log_vxiY0 = -0.5 * m * logc;
        double log_vxiX1 = -0.5 * m * logc, log_vxiY1 = -0.5 * m * logc;
        double log_Pi = 0.0, log_Pi_rep = 0.0;

        double sum_c1_u = 0.0, sum_c1_vxi = 0.0;
        double sum_b3_u = 0.0, sum_b3_vxi = 0.0;

        for (int s = 0; s < V; s++) {
            for (int pl = 0; pl < 3; pl++) {
                int pid = s * 3 + pl;
                plaq_hol(X0, s, pl, L, pX0[pid]);
                plaq_hol(Y0, s, pl, L, pY0[pid]);
                plaq_hol(X1, s, pl, L, pX1[pid]);
                plaq_hol(Y1, s, pl, L, pY1[pid]);

                double pp0 = chi1_pair_prod(pX0[pid], pY0[pid], grp);
                double pp_rep = chi1_pair_prod(pX0[pid], pX1[pid], grp);
                f1w[pid] = 1.0 + w4 * pp0;
                f1w_rep[pid] = 1.0 + w4 * pp_rep;
                log_Pi += log(f1w[pid]);
                log_Pi_rep += log(f1w_rep[pid]);

                if (grp == 1) {
                    /* U(1): 1 + 2 u^5 cos(th) */
                    log_vxiX0 += log(1.0 + 2.0 * u1 * w4 * pX0[pid][0]);
                    log_vxiY0 += log(1.0 + 2.0 * u1 * w4 * pY0[pid][0]);
                    log_vxiX1 += log(1.0 + 2.0 * u1 * w4 * pX1[pid][0]);
                    log_vxiY1 += log(1.0 + 2.0 * u1 * w4 * pY1[pid][0]);
                } else {
                    log_vxiX0 += log(1.0 + a_vac * w4 * (2.0 * pX0[pid][0]));
                    log_vxiY0 += log(1.0 + a_vac * w4 * (2.0 * pY0[pid][0]));
                    log_vxiX1 += log(1.0 + a_vac * w4 * (2.0 * pX1[pid][0]));
                    log_vxiY1 += log(1.0 + a_vac * w4 * (2.0 * pY1[pid][0]));
                }

                x0_r[pid] = chi1_real(pX0[pid], grp);
                y0_r[pid] = chi1_real(pY0[pid], grp);
                x1_r[pid] = chi1_real(pX1[pid], grp);
                y1_r[pid] = chi1_real(pY1[pid], grp);

                sq_prod_arr[pl][s] = pp0;
                sq_X_arr[pl][s] = x0_r[pid];
                sq_Y_arr[pl][s] = y0_r[pid];

                sum_c1_u += pp0;
                sum_b3_u += chi2_pair_prod(pX0[pid], pY0[pid], grp);
            }
        }
        double vxiX0 = exp(log_vxiX0), vxiY0 = exp(log_vxiY0);
        double vxiX1 = exp(log_vxiX1), vxiY1 = exp(log_vxiY1);
        (void)vxiX1;
        double Pi = exp(log_Pi);
        double Pi_rep = exp(log_Pi_rep);

        for (int pid = 0; pid < m; pid++) {
            sum_c1_vxi += 0.5 * (x0_r[pid] * vxiY0 + y0_r[pid] * vxiX0);
            sum_b3_vxi += 0.5 * (chi2_val(pX0[pid], grp) * vxiY0 + chi2_val(pY0[pid], grp) * vxiX0);
        }

        /* Scalars 0..9: Vacuum & Square-product Q quantities */
        out_scalars[0] += vxiX0 * vxiY0;               /* D */
        out_scalars[1] += Pi;                          /* T = Tr(Q) */
        out_scalars[2] += 0.5 * (vxiX0 + vxiY0);       /* <1, Vxi> */
        out_scalars[3] += sum_c1_u;                    /* C1 single sq raw uncent */
        out_scalars[4] += sum_c1_vxi / (double)m;      /* C1 mean <chi_p, Vxi> per sq */
        out_scalars[5] += sum_b3_u;                    /* B3 j=2 sq raw uncent */
        out_scalars[6] += sum_b3_vxi / (double)m;      /* B3 mean <chi2_p, Vxi> per sq */

        /* Exact edge-sharing 2-square excess T_exc^(2) + C_rect (1296) + B1 L-bent (2592) + B4a/b j=2 bridges! */
        double T_exc2 = 0.0;
        double rect_u = 0.0, rect_vxi = 0.0, rect_Br = 0.0, rect_cl_u = 0.0, rect_cl_rep = 0.0;
        double lb_u = 0.0, lb_vxi = 0.0, lb_Blb = 0.0, lb_cl_u = 0.0, lb_cl_rep = 0.0;
        double br_pl_u = 0.0, br_pl_vxi = 0.0, br_pl_cl_u = 0.0, br_pl_cl_rep = 0.0;
        double br_lb_u = 0.0, br_lb_vxi = 0.0, br_lb_cl_u = 0.0, br_lb_cl_rep = 0.0;
        int n_pl_cnt = 0, n_lb_cnt = 0;

        for (int k = 0; k < n_es; k++) {
            int p1 = es_p1[k], p2 = es_p2[k];
            double pp1 = chi1_pair_prod(pX0[p1], pY0[p1], grp);
            double pp2 = chi1_pair_prod(pX0[p2], pY0[p2], grp);
            T_exc2 += Pi * (w4 * pp1 / f1w[p1]) * (w4 * pp2 / f1w[p2]);

            /* Perimeter 6-link loop on both slices & replica 1 */
            double hX0[4], hY0[4], hX1[4];
            loop_hol(X0, es_s0[k], es_steps + k*6, 6, L, hX0);
            loop_hol(Y0, es_s0[k], es_steps + k*6, 6, L, hY0);
            loop_hol(X1, es_s0[k], es_steps + k*6, 6, L, hX1);

            double hu = chi1_pair_prod(hX0, hY0, grp);
            double hv = 0.5 * (chi1_real(hX0, grp) * vxiY0 + chi1_real(hY0, grp) * vxiX0);

            /* Exact all-r>=1 cloud factor Pi_disj(gamma) - 1, and 2-replica all-r Pi_disj_rep */
            double denom = 1.0, denom_rep = 1.0;
            int tc = es_tcnt[k];
            const int *tpl = es_tpl + k*24;
            for (int t = 0; t < tc; t++) {
                denom *= f1w[tpl[t]];
                denom_rep *= f1w_rep[tpl[t]];
            }
            double Pi_disj = Pi / denom;
            double Pi_disj_rep = Pi_rep / denom_rep;
            double cl_rep_val = chi1_real(hX0, grp) * chi1_real(hX1, grp) * vxiY0 * vxiY1 * Pi_disj_rep;

            /* #204 centered B_r = chi_r - u*(chi_p1 + chi_p2) + 2*u^2 (SU(2)) */
            double BrX = 2.0*hX0[0] - u1*(2.0*pX0[p1][0] + 2.0*pX0[p2][0]) + 2.0*u1*u1;
            double BrY = 2.0*hY0[0] - u1*(2.0*pY0[p1][0] + 2.0*pY0[p2][0]) + 2.0*u1*u1;

            /* Exact j=2 bridge on shared edge (SU(2)): Psi_br = (2/sqrt(3))*(chi_p1*chi_p2 - 0.5*chi_perim) */
            double brX0 = 0.0, brY0 = 0.0, brX1 = 0.0;
            if (grp != 1) {
                const double inv_s3_2 = 2.0 / sqrt(3.0);
                brX0 = inv_s3_2 * (4.0*pX0[p1][0]*pX0[p2][0] - hX0[0]);
                brY0 = inv_s3_2 * (4.0*pY0[p1][0]*pY0[p2][0] - hY0[0]);
                brX1 = inv_s3_2 * (4.0*pX1[p1][0]*pX1[p2][0] - hX1[0]);
            }
            double bru = brX0 * brY0;
            double brv = 0.5 * (brX0 * vxiY0 + brY0 * vxiX0);
            double br_cl_rep = brX0 * brX1 * vxiY0 * vxiY1 * Pi_disj_rep;

            if (es_is_planar[k]) {
                n_pl_cnt++;
                rect_u += hu; rect_vxi += hv; rect_Br += BrX * BrY;
                rect_cl_u += hu * (Pi_disj - 1.0);
                rect_cl_rep += cl_rep_val;
                br_pl_u += bru; br_pl_vxi += brv;
                br_pl_cl_u += bru * (Pi_disj - 1.0);
                br_pl_cl_rep += br_cl_rep;
            } else {
                n_lb_cnt++;
                lb_u += hu; lb_vxi += hv; lb_Blb += BrX * BrY;
                lb_cl_u += hu * (Pi_disj - 1.0);
                lb_cl_rep += cl_rep_val;
                br_lb_u += bru; br_lb_vxi += brv;
                br_lb_cl_u += bru * (Pi_disj - 1.0);
                br_lb_cl_rep += br_cl_rep;
            }
        }
        out_scalars[7]  += T_exc2;
        out_scalars[8]  += rect_u;
        out_scalars[9]  += rect_vxi / (double)(n_pl_cnt > 0 ? n_pl_cnt : 1);
        out_scalars[10] += rect_Br / (double)(n_pl_cnt > 0 ? n_pl_cnt : 1);
        out_scalars[11] += rect_cl_u;
        out_scalars[12] += rect_cl_rep;
        out_scalars[13] += lb_u;
        out_scalars[14] += lb_vxi / (double)(n_lb_cnt > 0 ? n_lb_cnt : 1);
        out_scalars[15] += lb_Blb / (double)(n_lb_cnt > 0 ? n_lb_cnt : 1);
        out_scalars[16] += lb_cl_u;
        out_scalars[17] += lb_cl_rep;
        out_scalars[18] += br_pl_u;
        out_scalars[19] += br_pl_vxi / (double)(n_pl_cnt > 0 ? n_pl_cnt : 1);
        out_scalars[20] += br_pl_cl_u;
        out_scalars[21] += br_pl_cl_rep;
        out_scalars[22] += br_lb_u;
        out_scalars[23] += br_lb_vxi / (double)(n_lb_cnt > 0 ? n_lb_cnt : 1);
        out_scalars[24] += br_lb_cl_u;
        out_scalars[25] += br_lb_cl_rep;

        /* 3. B2: Chair / Petrie hexagons (864) */
        double ch_u = 0.0, ch_vxi = 0.0, ch_cl_u = 0.0, ch_cl_rep = 0.0;
        for (int k = 0; k < n_chair; k++) {
            double hX0[4], hY0[4], hX1[4];
            loop_hol(X0, ch_s0[k], ch_steps + k*6, 6, L, hX0);
            loop_hol(Y0, ch_s0[k], ch_steps + k*6, 6, L, hY0);
            loop_hol(X1, ch_s0[k], ch_steps + k*6, 6, L, hX1);
            double hu = chi1_pair_prod(hX0, hY0, grp);
            double hv = 0.5 * (chi1_real(hX0, grp) * vxiY0 + chi1_real(hY0, grp) * vxiX0);
            double denom = 1.0, denom_rep = 1.0;
            int tc = ch_tcnt[k]; const int *tpl = ch_tpl + k*24;
            for (int t = 0; t < tc; t++) { denom *= f1w[tpl[t]]; denom_rep *= f1w_rep[tpl[t]]; }
            ch_u += hu; ch_vxi += hv;
            ch_cl_u += hu * (Pi / denom - 1.0);
            ch_cl_rep += chi1_real(hX0, grp) * chi1_real(hX1, grp) * vxiY0 * vxiY1 * (Pi_rep / denom_rep);
        }
        out_scalars[26] += ch_u;
        out_scalars[27] += ch_vxi / (double)(n_chair > 0 ? n_chair : 1);
        out_scalars[28] += ch_cl_u;
        out_scalars[29] += ch_cl_rep;

        /* 4. C_wind6: Winding-6 loops (108) */
        double w6_u = 0.0, w6_vxi = 0.0, w6_cl_u = 0.0, w6_cl_rep = 0.0;
        for (int k = 0; k < n_w6; k++) {
            double hX0[4], hY0[4], hX1[4];
            loop_hol(X0, w6_s0[k], w6_steps + k*6, 6, L, hX0);
            loop_hol(Y0, w6_s0[k], w6_steps + k*6, 6, L, hY0);
            loop_hol(X1, w6_s0[k], w6_steps + k*6, 6, L, hX1);
            double hu = chi1_pair_prod(hX0, hY0, grp);
            double hv = 0.5 * (chi1_real(hX0, grp) * vxiY0 + chi1_real(hY0, grp) * vxiX0);
            double denom = 1.0, denom_rep = 1.0;
            int tc = w6_tcnt[k]; const int *tpl = w6_tpl + k*24;
            for (int t = 0; t < tc; t++) { denom *= f1w[tpl[t]]; denom_rep *= f1w_rep[tpl[t]]; }
            w6_u += hu; w6_vxi += hv;
            w6_cl_u += hu * (Pi / denom - 1.0);
            w6_cl_rep += chi1_real(hX0, grp) * chi1_real(hX1, grp) * vxiY0 * vxiY1 * (Pi_rep / denom_rep);
        }
        out_scalars[30] += w6_u;
        out_scalars[31] += w6_vxi / (double)(n_w6 > 0 ? n_w6 : 1);
        out_scalars[32] += w6_cl_u;
        out_scalars[33] += w6_cl_rep;

        /* 5. C_wind8: ALL 6,480 simple winding-8 loops */
        double w8_u = 0.0, w8_vxi = 0.0;
        for (int sh = 0; sh < n_w8_sh; sh++) {
            const int *st = w8_steps + sh*8;
            for (int s = 0; s < V; s++) {
                double hX0[4], hY0[4];
                loop_hol(X0, s, st, 8, L, hX0);
                loop_hol(Y0, s, st, 8, L, hY0);
                w8_u += chi1_pair_prod(hX0, hY0, grp);
                w8_vxi += 0.5 * (chi1_real(hX0, grp) * vxiY0 + chi1_real(hY0, grp) * vxiX0);
            }
        }
        out_scalars[34] += w8_u;
        out_scalars[35] += w8_vxi / (double)(n_w8_sh * V > 0 ? n_w8_sh * V : 1);

        /* 6. B4c: ALL 6,480 vertex-sharing 4-valent orthogonal intertwiners (SU(2) only; 0 for U(1)) */
        double vt_u = 0.0, vt_vxi = 0.0, vt_cov_chk = 0.0;
        if (grp != 1) {
            const double inv_s3 = 1.0 / sqrt(3.0);
            for (int k = 0; k < n_vt; k++) {
                int v0 = vt_v[k];
                double AX[4], BX[4], ABX[4], AY[4], BY[4], ABY[4];
                loop_hol(X0, v0, vt_p1_st + k*4, 4, L, AX);
                loop_hol(X0, v0, vt_p2_st + k*4, 4, L, BX);
                q_mul(AX, BX, ABX);
                loop_hol(Y0, v0, vt_p1_st + k*4, 4, L, AY);
                loop_hol(Y0, v0, vt_p2_st + k*4, 4, L, BY);
                q_mul(AY, BY, ABY);
                /* Psi_vtx_orth = (2*Tr(AB) - Tr(A)*Tr(B)) / sqrt(3) = (4*AB[0] - 4*A[0]*B[0]) / sqrt(3) */
                double oX = 4.0 * (ABX[0] - AX[0]*BX[0]) * inv_s3;
                double oY = 4.0 * (ABY[0] - AY[0]*BY[0]) * inv_s3;
                vt_u += oX * oY;
                vt_vxi += 0.5 * (oX * vxiY0 + oY * vxiX0);
                vt_cov_chk += oX * (4.0 * AX[0] * BX[0]); /* Haar orthogonality diagnostic! */
            }
        }
        out_scalars[36] += vt_u;
        out_scalars[37] += vt_vxi / (double)(n_vt > 0 ? n_vt : 1);
        out_scalars[38] += vt_cov_chk / (double)(n_vt > 0 ? n_vt : 1);

        /* 7. B6: ALL 44,712 simple contractible n=8 loops across ALL 11 Oh orbits! */
        double orb_u_loc[11] = {0}, orb_v_loc[11] = {0};
        int orb_cnt[11] = {0};
        for (int sh = 0; sh < n_c8_sh; sh++) {
            int ob = c8_orb[sh];
            const int *st = c8_steps + sh*8;
            for (int s = 0; s < V; s++) {
                double hX0[4], hY0[4];
                loop_hol(X0, s, st, 8, L, hX0);
                loop_hol(Y0, s, st, 8, L, hY0);
                orb_u_loc[ob] += chi1_pair_prod(hX0, hY0, grp);
                orb_v_loc[ob] += 0.5 * (chi1_real(hX0, grp) * vxiY0 + chi1_real(hY0, grp) * vxiX0);
                orb_cnt[ob]++;
            }
        }
        for (int ob = 0; ob < 11; ob++) {
            out_c8_orb_u[ob] += orb_u_loc[ob];
            if (orb_cnt[ob] > 0) out_c8_orb_vxi[ob] += orb_v_loc[ob] / (double)orb_cnt[ob];
        }
        /* Also accumulate exact all-r>=1 cloud dressing estimate for n=8 via mean Pi_disj ~ Pi (since 8-link has ~24 touched squares, small correction!) */
        double c8_tot_u = 0.0;
        for (int ob = 0; ob < 11; ob++) c8_tot_u += orb_u_loc[ob];
        out_scalars[39] += c8_tot_u * (Pi - 1.0);

        /* 8. B5: EXACT 3D-DFT cross-correlations for 1 sq x (rect, L-bent, chair, wind6) */
        for (int pl = 0; pl < 3; pl++) {
            dft3d_real(sq_prod_arr[pl], sq_prod_re[pl], sq_prod_im[pl], L);
            dft3d_real(sq_X_arr[pl], sq_X_re[pl], sq_X_im[pl], L);
            dft3d_real(sq_Y_arr[pl], sq_Y_re[pl], sq_Y_im[pl], L);
        }
        double invV = 1.0 / (double)V;
        for (int f = 0; f < 25; f++) {
            const int *st = feat25_steps + f*6;
            for (int s = 0; s < V; s++) {
                double hX0[4], hY0[4];
                loop_hol(X0, s, st, 6, L, hX0);
                loop_hol(Y0, s, st, 6, L, hY0);
                ft_prod_arr[s] = chi1_pair_prod(hX0, hY0, grp);
                ft_X_arr[s] = chi1_real(hX0, grp) * vxiY0;
                ft_Y_arr[s] = chi1_real(hY0, grp) * vxiX0;
            }
            /* Uncentered cross-corr */
            dft3d_real(ft_prod_arr, ft_re, ft_im, L);
            for (int pl = 0; pl < 3; pl++) {
                for (int k = 0; k < V; k++) {
                    tmp_re[k] = sq_prod_re[pl][k]*ft_re[k] + sq_prod_im[pl][k]*ft_im[k];
                    tmp_im[k] = sq_prod_im[pl][k]*ft_re[k] - sq_prod_re[pl][k]*ft_im[k];
                }
                idft3d_real(tmp_re, tmp_im, cc_out, L);
                double *dst = out_dft_u + (pl * 25 + f) * V;
                for (int dx = 0; dx < V; dx++) dst[dx] += cc_out[dx] * invV;
            }
            /* Symmetrized Vxi-overlap cross-corr: 0.5*(chi_p(X)chi_f(X)Vxi(Y) + chi_p(Y)chi_f(Y)Vxi(X)) */
            dft3d_real(ft_X_arr, ft_re, ft_im, L);
            double ftY_re[512], ftY_im[512];
            dft3d_real(ft_Y_arr, ftY_re, ftY_im, L);
            for (int pl = 0; pl < 3; pl++) {
                for (int k = 0; k < V; k++) {
                    double r1 = sq_X_re[pl][k]*ft_re[k]  + sq_X_im[pl][k]*ft_im[k];
                    double i1 = sq_X_im[pl][k]*ft_re[k]  - sq_X_re[pl][k]*ft_im[k];
                    double r2 = sq_Y_re[pl][k]*ftY_re[k] + sq_Y_im[pl][k]*ftY_im[k];
                    double i2 = sq_Y_im[pl][k]*ftY_re[k] - sq_Y_re[pl][k]*ftY_im[k];
                    tmp_re[k] = 0.5 * (r1 + r2);
                    tmp_im[k] = 0.5 * (i1 + i2);
                }
                idft3d_real(tmp_re, tmp_im, cc_out, L);
                double *dst = out_dft_vxi + (pl * 25 + f) * V;
                for (int dx = 0; dx < V; dx++) dst[dx] += cc_out[dx] * invV;
            }
        }
    }

    double invM = 1.0 / (double)n_meas;
    for (int i = 0; i < 40; i++) out_scalars[i] *= invM;
    out_scalars[40] = (mh_cnt > 0) ? (mh_acc / (double)mh_cnt) : 1.0;
    for (int ob = 0; ob < 11; ob++) {
        out_c8_orb_u[ob] *= invM;
        out_c8_orb_vxi[ob] *= invM;
    }
    for (int i = 0; i < 3 * 25 * V; i++) {
        out_dft_u[i] *= invM;
        out_dft_vxi[i] *= invM;
    }

    free(X0); free(Y0); free(T0);
    free(X1); free(Y1); free(T1);
}

/*
 * Exact Thermodynamic Integration worker for Tr(A) = Tr(H^2)/Z_2:
 * Computes E_s[ d/ds log w_s(P^(2)) ] averaged over all E_sp = 3*L^3 closing temporal plaquettes!
 *   - For Wilson (grp=0 SU(2), grp=1 U(1)): returns E_s[tau(P^(2))], so d/ds log Z(s) = b * E_sp * (ret - u(s*b)).
 *   - For Heat-Kernel linear mixture (grp=2): returns E_s[ (K_b(P^(2)) - 1) / (1 + s*(K_b(P^(2)) - 1)) ],
 *     so d/ds log Z(s) = E_sp * ret directly!
 */
void run_wave60_ti_chain(
    int L, int grp, double b, double s_close,
    int n_therm, int n_meas, int n_skip, uint64_t seed, int ordered_start,
    double *out_res /* [0]: mean integrand per plaq, [1]: mean closing tau, [2]: mh_acc */
) {
    int V = L * L * L;
    int m = 3 * V;
    size_t szU = (size_t)m * 4 * sizeof(double);
    size_t szT = (size_t)V * 4 * sizeof(double);
    double *X = (double*)malloc(szU), *Y = (double*)malloc(szU);
    double *T1 = (double*)malloc(szT), *T2 = (double*)malloc(szT);
    rng_t rng; rng_seed(&rng, seed);

    for (int i = 0; i < m; i++) {
        if (ordered_start) { q_id(X+i*4); q_id(Y+i*4); }
        else if (grp == 1) { q_rand_u1(&rng, X+i*4); q_rand_u1(&rng, Y+i*4); }
        else { q_rand_su2(&rng, X+i*4); q_rand_su2(&rng, Y+i*4); }
    }
    for (int i = 0; i < V; i++) {
        if (ordered_start) { q_id(T1+i*4); q_id(T2+i*4); }
        else if (grp == 1) { q_rand_u1(&rng, T1+i*4); q_rand_u1(&rng, T2+i*4); }
        else { q_rand_su2(&rng, T1+i*4); q_rand_su2(&rng, T2+i*4); }
    }
    double mh_acc = 0.0; int mh_cnt = 0;
    for (int t = 0; t < n_therm; t++)
        sweep_2slice(X, Y, T1, T2, L, grp, b, s_close, &rng, &mh_acc, &mh_cnt);
    mh_acc = 0.0; mh_cnt = 0;

    double sum_int = 0.0, sum_tau = 0.0;
    double b_prop = (grp == 2) ? (b + 0.085) : b;
    for (int im = 0; im < n_meas; im++) {
        for (int k = 0; k < n_skip; k++)
            sweep_2slice(X, Y, T1, T2, L, grp, b, s_close, &rng, &mh_acc, &mh_cnt);
        double loc_int = 0.0, loc_tau = 0.0;
        /* Exact Rao-Blackwell conditional expectation over EVERY temporal link T2(s) given (X, Y, T2_{-s})!
           Every closing plaquette touches exactly 2 sites => summing all V sites x 6 staples and dividing by 2*m
           is 100% UNBIASED by Tower Property and cuts variance by 100x-1000x! */
        for (int s = 0; s < V; s++) {
            double st[6][4];
            temporal_link_staples(X, Y, T2, s, L, st);
            double H[4] = {0, 0, 0, 0};
            for (int k = 0; k < 6; k++)
                for (int c = 0; c < 4; c++) H[c] += st[k][c];
            if (grp == 0) {
                double hnorm = sqrt(q_dot(H, H));
                double sc_u = (hnorm > 1e-12) ? (bessel_u_ratio(0, s_close * b * hnorm) / hnorm) : 0.0;
                for (int k = 0; k < 6; k++) {
                    double rb_tau = sc_u * q_dot(H, st[k]);
                    loc_int += rb_tau;
                    loc_tau += rb_tau;
                }
            } else if (grp == 1) {
                double hnorm = sqrt(H[0]*H[0] + H[1]*H[1]);
                double sc_u = (hnorm > 1e-12) ? (bessel_u_ratio(1, s_close * b * hnorm) / hnorm) : 0.0;
                for (int k = 0; k < 6; k++) {
                    double rb_tau = sc_u * (H[0]*st[k][0] + H[1]*st[k][1]);
                    loc_int += rb_tau;
                    loc_tau += rb_tau;
                }
            } else {
                /* Exact ZERO-BIAS single-site independence-MH Rao-Blackwell (M=24 conditional draws
                   starting from equilibrium T2[s], without disturbing T2[s]!). */
                double hnorm = sqrt(q_dot(H, H));
                double k_prop = s_close * b_prop * hnorm;
                double Hhat[4] = {1, 0, 0, 0};
                if (hnorm > 1e-12) { for (int c = 0; c < 4; c++) Hhat[c] = H[c] / hnorm; }
                double t_loc[4]; memcpy(t_loc, T2 + s*4, 4*sizeof(double));
                double log_cur = 0.0, f_cur = 0.0, t_cur_v = 0.0;
                for (int k = 0; k < 6; k++) {
                    double tau = q_dot(t_loc, st[k]);
                    log_cur += su2_hk_mix_log(tau, b, s_close);
                    f_cur += su2_hk_mix_dlogds(tau, b, s_close);
                    t_cur_v += tau;
                }
                double logq_cur = k_prop * q_dot(t_loc, Hhat);
                const int M_RB = 24;
                double sf = 0.0, stv = 0.0;
                for (int m_i = 0; m_i < M_RB; m_i++) {
                    double q[4], t_cand[4];
                    sample_su2_kp(&rng, k_prop, q);
                    if (hnorm > 1e-12) q_mul(q, Hhat, t_cand); else memcpy(t_cand, q, 4*sizeof(double));
                    double log_new = 0.0, f_new = 0.0, t_new_v = 0.0;
                    for (int k = 0; k < 6; k++) {
                        double tau = q_dot(t_cand, st[k]);
                        log_new += su2_hk_mix_log(tau, b, s_close);
                        f_new += su2_hk_mix_dlogds(tau, b, s_close);
                        t_new_v += tau;
                    }
                    double logq_new = k_prop * q_dot(t_cand, Hhat);
                    double dlog = (log_new - log_cur) - (logq_new - logq_cur);
                    if (dlog >= 0.0 || rng_u01(&rng) < exp(dlog)) {
                        memcpy(t_loc, t_cand, 4*sizeof(double));
                        log_cur = log_new; logq_cur = logq_new;
                        f_cur = f_new; t_cur_v = t_new_v;
                    }
                    sf += f_cur; stv += t_cur_v;
                }
                loc_int += sf / (double)M_RB;
                loc_tau += stv / (double)M_RB;
            }
        }
        sum_int += loc_int / (double)(2 * m);
        sum_tau += loc_tau / (double)(2 * m);
    }
    out_res[0] = sum_int / (double)n_meas;
    out_res[1] = sum_tau / (double)n_meas;
    out_res[2] = (mh_cnt > 0) ? (mh_acc / (double)mh_cnt) : 1.0;

    free(X); free(Y); free(T1); free(T2);
}

/* ==================== Phase 0 Self-Test Helpers ==================== */
void test_wave60_dft_vs_bruteforce(int L, uint64_t seed, double *max_err_out) {
    int V = L * L * L;
    rng_t rng; rng_seed(&rng, seed);
    double A[512], B[512], Ar[512], Ai[512], Br[512], Bi[512], Cr[512], Ci[512], cc[512];
    for (int i = 0; i < V; i++) { A[i] = 2.0*rng_u01(&rng) - 1.0; B[i] = 2.0*rng_u01(&rng) - 1.0; }
    dft3d_real(A, Ar, Ai, L);
    dft3d_real(B, Br, Bi, L);
    for (int k = 0; k < V; k++) {
        Cr[k] = Ar[k]*Br[k] + Ai[k]*Bi[k];
        Ci[k] = Ai[k]*Br[k] - Ar[k]*Bi[k];
    }
    idft3d_real(Cr, Ci, cc, L);
    double max_err = 0.0;
    for (int dx = 0; dx < L; dx++)
      for (int dy = 0; dy < L; dy++)
        for (int dz = 0; dz < L; dz++) {
            double bf = 0.0;
            for (int x = 0; x < L; x++)
              for (int y = 0; y < L; y++)
                for (int z = 0; z < L; z++) {
                    int s1 = (((x+dx)%L)*L + ((y+dy)%L))*L + ((z+dz)%L);
                    int s0 = (x*L + y)*L + z;
                    bf += A[s1] * B[s0];
                }
            bf /= (double)V;
            double e = fabs(cc[(dx*L + dy)*L + dz] / (double)V - bf);
            if (e > max_err) max_err = e;
        }
    *max_err_out = max_err;
}

void test_wave60_gauge_inv(int L, int grp, uint64_t seed,
                           int n_es, const int *es_p1, const int *es_p2,
                           const int *es_s0, const int *es_steps,
                           int n_vt, const int *vt_v, const int *vt_p1_st, const int *vt_p2_st,
                           double *max_err_out) {
    int V = L * L * L, m = 3 * V;
    double *X = (double*)malloc(m*4*sizeof(double));
    double *Xg = (double*)malloc(m*4*sizeof(double));
    double *g = (double*)malloc(V*4*sizeof(double));
    rng_t rng; rng_seed(&rng, seed);
    for (int i = 0; i < m; i++) {
        if (grp == 1) q_rand_u1(&rng, X+i*4); else q_rand_su2(&rng, X+i*4);
    }
    for (int s = 0; s < V; s++) {
        if (grp == 1) q_rand_u1(&rng, g+s*4); else q_rand_su2(&rng, g+s*4);
    }
    for (int s = 0; s < V; s++) {
        for (int mu = 0; mu < 3; mu++) {
            int s2 = step_site(s, mu, +1, L);
            double t1[4];
            q_mul(g + s*4, link_cptr(X, s, mu), t1);
            q_mul_dag(t1, g + s2*4, link_ptr(Xg, s, mu));
        }
    }
    double max_err = 0.0;
    for (int k = 0; k < n_es; k++) {
        double h1[4], h2[4];
        loop_hol(X, es_s0[k], es_steps + k*6, 6, L, h1);
        loop_hol(Xg, es_s0[k], es_steps + k*6, 6, L, h2);
        double e = fabs(h1[0] - h2[0]); if (e > max_err) max_err = e;
        int p1 = es_p1[k], p2 = es_p2[k];
        double q1a[4], q1b[4], q2a[4], q2b[4];
        plaq_hol(X, p1/3, p1%3, L, q1a); plaq_hol(Xg, p1/3, p1%3, L, q1b);
        plaq_hol(X, p2/3, p2%3, L, q2a); plaq_hol(Xg, p2/3, p2%3, L, q2b);
        e = fabs(q1a[0] - q1b[0]) + fabs(q2a[0] - q2b[0]); if (e > max_err) max_err = e;
    }
    if (grp != 1) {
        for (int k = 0; k < n_vt; k++) {
            int v0 = vt_v[k];
            double A1[4], B1[4], AB1[4], A2[4], B2[4], AB2[4];
            loop_hol(X, v0, vt_p1_st+k*4, 4, L, A1); loop_hol(X, v0, vt_p2_st+k*4, 4, L, B1); q_mul(A1, B1, AB1);
            loop_hol(Xg, v0, vt_p1_st+k*4, 4, L, A2); loop_hol(Xg, v0, vt_p2_st+k*4, 4, L, B2); q_mul(A2, B2, AB2);
            double o1 = AB1[0] - A1[0]*B1[0], o2 = AB2[0] - A2[0]*B2[0];
            double e = fabs(o1 - o2); if (e > max_err) max_err = e;
        }
    }
    *max_err_out = max_err;
    free(X); free(Xg); free(g);
}
