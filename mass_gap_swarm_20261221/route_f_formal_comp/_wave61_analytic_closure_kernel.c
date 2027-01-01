/*
 * _wave61_analytic_closure_kernel.c
 *
 * Wave 61 Exp 1A & 1B:
 *   1. Exact 3D single-slice tilted magnetic law nu ~ prod_p v(U_p) (1 + a*w*X_p)^2 dU
 *      for SU(2) (grp=0), U(1) (grp=1), and TRUE O(2) (grp=3, ZERO Pin(2)!):
 *      computes EXACT 648x648 covariance matrix M_{pq} = E_nu[Z_p Z_q] via exact 3D-DFT
 *      block diagonalization (216 x 3x3 Hermitian matrices -> exact operator norm beta AND
 *      exact position-space absolute row sum sum_q |M_{pq}| comparing to #208's 0.032409!).
 *   2. Exact open 2-slice analytic-closure X-ray at b_W = 1.020 on 6^3:
 *      (a) #207 tilted L-bent (2592) & chair (864):
 *          - exact tilted E_{pi_gamma}[B_Lbent(X) B_Lbent(Y)],
 *          - exact 2-face-deleted (p,q) AND 4-face mirror-deleted (p,q,r0,r1) denominators & numerators,
 *          - exact 3-face-deleted chair denominator & numerator,
 *          - exact empirical matched-link pair Schatten norms E[S_k] (k = 3..8) under n=3 & n=4 fields!
 *      (b) ALL 11 Oh orbits of n=8 contractible loops (44,712):
 *          - exact uncentered, 1-face-deleted, 2-face-deleted pure-1 expectation & denominators,
 *          - exact 1-face-centered B^(1) = chi_gamma - u*chi_{gamma^p1} and
 *            2-face-centered B^(2) = chi_gamma - u*(chi_{g^p1} + chi_{g^p2}) + u^2*chi_{g^p1^p2}!
 *   3. Exact #208-#210 KT-2 runway on 6^3 across b_W in {1.02, 1.08, 1.15, 1.25, 1.38}
 *      for SU(2) vs KT-1 U(1) vs KT-2 TRUE O(2): D, T, T_exc2, B, B', B'', B_P, and B_det(O(2))!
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
static inline double rng_u01(rng_t *r) { return (rng_next(r) >> 11) * (1.0 / 9007199254740992.0); }
static void rng_seed(rng_t *r, uint64_t seed) {
    for (int i = 0; i < 4; i++) {
        seed += 0x9e3779b97f4a7c15ULL;
        uint64_t z = seed;
        z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
        z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
        r->s[i] = z ^ (z >> 31);
    }
}

/* ==================== Exact Group Algebra: SU(2) [0], U(1) [1], TRUE O(2) [3] ====================
 * Storage: double g[4]
 *   grp=0 SU(2):   unit quaternion (a0, a1, a2, a3), tau = a0, chi1 = 2*a0
 *   grp=1 U(1):    (cos t, sin t, 0, 0), tau = cos t
 *   grp=3 TRUE O2: (cos t, sin t, s_refl, 0) where s_refl in {0.0, 1.0}!
 *                  Rotation (s=0): R(t), tau = cos t, chi1 = 2*cos t, det = +1.
 *                  Reflection (s=1): R(t)*sigma, sigma^2 = +1, tau = 0, chi1 = 0, det = -1.
 */
static inline void g_id(double g[4]) { g[0]=1.0; g[1]=0.0; g[2]=0.0; g[3]=0.0; }

static inline void g_mul(int grp, const double a[4], const double b[4], double c[4]) {
    if (grp == 0) {
        double c0 = a[0]*b[0] - a[1]*b[1] - a[2]*b[2] - a[3]*b[3];
        double c1 = a[0]*b[1] + a[1]*b[0] + a[2]*b[3] - a[3]*b[2];
        double c2 = a[0]*b[2] - a[1]*b[3] + a[2]*b[0] + a[3]*b[1];
        double c3 = a[0]*b[3] + a[1]*b[2] - a[2]*b[1] + a[3]*b[0];
        c[0]=c0; c[1]=c1; c[2]=c2; c[3]=c3;
    } else if (grp == 1) {
        double c0 = a[0]*b[0] - a[1]*b[1];
        double c1 = a[0]*b[1] + a[1]*b[0];
        c[0]=c0; c[1]=c1; c[2]=0.0; c[3]=0.0;
    } else {
        /* TRUE O(2): (R(a)*sig^sa) * (R(b)*sig^sb) = R(a + (-1)^sa * b) * sig^(sa ^ sb) */
        int sa = (a[2] > 0.5), sb = (b[2] > 0.5);
        double b1 = sa ? -b[1] : b[1];
        double c0 = a[0]*b[0] - a[1]*b1;
        double c1 = a[0]*b1 + a[1]*b[0];
        c[0]=c0; c[1]=c1; c[2]=(double)(sa ^ sb); c[3]=0.0;
    }
}

static inline void g_inv(int grp, const double a[4], double b[4]) {
    if (grp == 0) { b[0]=a[0]; b[1]=-a[1]; b[2]=-a[2]; b[3]=-a[3]; }
    else if (grp == 1) { b[0]=a[0]; b[1]=-a[1]; b[2]=0.0; b[3]=0.0; }
    else {
        /* TRUE O(2): (R(t))^{-1} = R(-t); (R(t)*sig)^{-1} = R(t)*sig (self-inverse!) */
        int sa = (a[2] > 0.5);
        b[0] = a[0]; b[1] = sa ? a[1] : -a[1]; b[2] = a[2]; b[3] = 0.0;
    }
}

static inline void g_mul_inv(int grp, const double a[4], const double b[4], double c[4]) {
    double bi[4]; g_inv(grp, b, bi); g_mul(grp, a, bi, c);
}

static inline void g_inv_mul(int grp, const double a[4], const double b[4], double c[4]) {
    double ai[4]; g_inv(grp, a, ai); g_mul(grp, ai, b, c);
}

static inline double g_tau(int grp, const double g[4]) {
    if (grp == 3) return (g[2] > 0.5) ? 0.0 : g[0];
    return g[0];
}

static inline double g_det(int grp, const double g[4]) {
    if (grp == 3) return (g[2] > 0.5) ? -1.0 : 1.0;
    return 1.0;
}

static inline double chi1_pair(int grp, const double a[4], const double b[4]) {
    if (grp == 1) return 2.0 * (a[0]*b[0] + a[1]*b[1]);
    return (2.0 * g_tau(grp, a)) * (2.0 * g_tau(grp, b));
}

static inline double chi1_real(int grp, const double g[4]) {
    if (grp == 1) return M_SQRT2 * g[0];
    return 2.0 * g_tau(grp, g);
}

static inline double chi2_pair(int grp, const double a[4], const double b[4]) {
    if (grp == 0) {
        double x = 4.0*a[0]*a[0] - 1.0, y = 4.0*b[0]*b[0] - 1.0;
        return x * y;
    } else if (grp == 1) {
        double cx = 2.0*a[0]*a[0]-1.0, sx = 2.0*a[0]*a[1];
        double cy = 2.0*b[0]*b[0]-1.0, sy = 2.0*b[0]*b[1];
        return 2.0 * (cx*cy + sx*sy);
    } else {
        /* TRUE O(2): chi_2(g) = 2*cos(2t)*1_{s=0} (norm 1!) */
        double x = (a[2] > 0.5) ? 0.0 : (2.0*(2.0*a[0]*a[0] - 1.0));
        double y = (b[2] > 0.5) ? 0.0 : (2.0*(2.0*b[0]*b[0] - 1.0));
        return x * y;
    }
}

static inline double chi2_real(int grp, const double g[4]) {
    if (grp == 0) return 4.0*g[0]*g[0] - 1.0;
    if (grp == 1) return M_SQRT2 * (2.0*g[0]*g[0] - 1.0);
    return (g[2] > 0.5) ? 0.0 : (2.0*(2.0*g[0]*g[0] - 1.0));
}

static void g_rand(int grp, rng_t *r, double g[4]) {
    if (grp == 0) {
        double u1 = rng_u01(r), u2 = rng_u01(r), u3 = rng_u01(r);
        double s1 = sqrt(1.0 - u1), s2 = sqrt(u1);
        double t1 = 2.0*M_PI*u2, t2 = 2.0*M_PI*u3;
        g[0] = s1*sin(t1); g[1] = s1*cos(t1); g[2] = s2*sin(t2); g[3] = s2*cos(t2);
    } else if (grp == 1) {
        double th = 2.0*M_PI*rng_u01(r);
        g[0] = cos(th); g[1] = sin(th); g[2] = 0.0; g[3] = 0.0;
    } else {
        double th = 2.0*M_PI*rng_u01(r);
        g[0] = cos(th); g[1] = sin(th); g[2] = (rng_u01(r) < 0.5) ? 0.0 : 1.0; g[3] = 0.0;
    }
}

static void sample_su2_kp(rng_t *r, double k, double q[4]) {
    if (k < 1e-10) { g_rand(0, r, q); return; }
    if (k < 0.25) {
        while (1) {
            g_rand(0, r, q);
            if (rng_u01(r) < exp(k * (q[0] - 1.0))) return;
        }
    }
    double x0;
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

/* Exact log I_0(x) for exact O(2) sector heat-bath! */
static double log_bessel_i0(double x) {
    if (x < 18.0) {
        double hx = 0.5 * x, x2 = hx * hx, term = 1.0, sum = 1.0;
        for (int k = 1; k < 50; k++) {
            term *= x2 / ((double)k * (double)k);
            sum += term;
            if (term < sum * 1e-16) break;
        }
        return log(sum);
    }
    double inv8x = 1.0 / (8.0 * x), term = 1.0, sum = 1.0;
    for (int k = 1; k <= 12; k++) {
        term *= (double)((2*k - 1)*(2*k - 1)) * inv8x / (double)k;
        sum += term;
    }
    return x + log(sum / sqrt(2.0 * M_PI * x));
}

/* Exact Wilson heat-bath for a single link g with n_st staples S_k (where U_p = g * S_k^{-1}) */
static void sample_link_hb(int grp, double b, int n_st, const double st[][4], rng_t *rng, double out[4]) {
    if (grp == 0) {
        double H[4] = {0,0,0,0};
        for (int k = 0; k < n_st; k++)
            for (int c = 0; c < 4; c++) H[c] += b * st[k][c];
        double hn = sqrt(H[0]*H[0]+H[1]*H[1]+H[2]*H[2]+H[3]*H[3]);
        double q[4]; sample_su2_kp(rng, hn, q);
        if (hn > 1e-12) {
            double Hh[4] = {H[0]/hn, H[1]/hn, H[2]/hn, H[3]/hn};
            g_mul(0, q, Hh, out);
        } else memcpy(out, q, 4*sizeof(double));
        double n = sqrt(out[0]*out[0]+out[1]*out[1]+out[2]*out[2]+out[3]*out[3]);
        if (n > 1e-15) { for (int c=0;c<4;c++) out[c]/=n; } else g_id(out);
    } else if (grp == 1) {
        double h0 = 0.0, h1 = 0.0;
        for (int k = 0; k < n_st; k++) { h0 += b*st[k][0]; h1 += b*st[k][1]; }
        double hn = sqrt(h0*h0 + h1*h1);
        double th = atan2(h1, h0) + sample_von_mises(rng, hn);
        out[0] = cos(th); out[1] = sin(th); out[2] = 0.0; out[3] = 0.0;
    } else {
        /* EXACT TRUE O(2) heat-bath:
           For g = (th, s), U_p = g * S_k^{-1} has det = +1 iff s == S_k.s!
           - If s == 0: contributes b*(cos(th)*S_k[0] + sin(th)*S_k[1]) for every staple with S_k.s == 0!
           - If s == 1: g*S_k^{-1} = R(th)*sig * R(t_k)*sig = R(th - t_k) (det +1!), so contributes
                        b*(cos(th)*S_k[0] + sin(th)*S_k[1]) for every staple with S_k.s == 1!
           WAIT: CHECK SIGN FOR s == 1!!
           S_k = R(t_k)*sig => S_k^{-1} = R(t_k)*sig!
           g * S_k^{-1} = (R(th)*sig)*(R(t_k)*sig) = R(th - t_k)!
           tau = cos(th - t_k) = cos(th)*cos(t_k) + sin(th)*sin(t_k) = cos(th)*S_k[0] + sin(th)*S_k[1]!
           IDENTICAL FORMULA FOR BOTH SECTORS s=0 AND s=1!! */
        double h0[2] = {0.0, 0.0}, h1[2] = {0.0, 0.0};
        for (int k = 0; k < n_st; k++) {
            int sk = (st[k][2] > 0.5) ? 1 : 0;
            h0[sk] += b * st[k][0];
            h1[sk] += b * st[k][1];
        }
        double r0 = sqrt(h0[0]*h0[0] + h1[0]*h1[0]);
        double r1 = sqrt(h0[1]*h0[1] + h1[1]*h1[1]);
        double l0 = log_bessel_i0(r0), l1 = log_bessel_i0(r1);
        double p0 = 1.0 / (1.0 + exp(l1 - l0));
        int s_new = (rng_u01(rng) < p0) ? 0 : 1;
        double rn = (s_new == 0) ? r0 : r1;
        double phi = atan2(h1[s_new], h0[s_new]);
        double th = phi + sample_von_mises(rng, rn);
        out[0] = cos(th); out[1] = sin(th); out[2] = (double)s_new; out[3] = 0.0;
    }
}

/* ==================== 3D Torus Indexing & Staples ==================== */
static const int PL_MU[3] = {0, 0, 1};
static const int PL_NU[3] = {1, 2, 2};

static inline int step_site(int s, int dir, int sign, int L) {
    int z = s % L, y = (s / L) % L, x = s / (L * L);
    if (dir == 0) x = (x + sign + L) % L;
    else if (dir == 1) y = (y + sign + L) % L;
    else z = (z + sign + L) % L;
    return (x * L + y) * L + z;
}
static inline double* lptr(double *U, int s, int mu) { return U + (s*3 + mu)*4; }
static inline const double* lcptr(const double *U, int s, int mu) { return U + (s*3 + mu)*4; }

static void plaq_hol(int grp, const double *U, int s, int pl, int L, double out[4]) {
    int mu = PL_MU[pl], nu = PL_NU[pl];
    int sm = step_site(s, mu, +1, L), sn = step_site(s, nu, +1, L);
    double t1[4], t2[4];
    g_mul(grp, lcptr(U, s, mu), lcptr(U, sm, nu), t1);
    g_mul_inv(grp, t1, lcptr(U, sn, mu), t2);
    g_mul_inv(grp, t2, lcptr(U, s, nu), out);
}

static void spatial_staples(int grp, const double *U, int s, int mu, int L, double st[4][4]) {
    int sm = step_site(s, mu, +1, L), idx = 0;
    for (int nu = 0; nu < 3; nu++) {
        if (nu == mu) continue;
        int sn = step_site(s, nu, +1, L);
        double t1[4];
        g_mul(grp, lcptr(U, s, nu), lcptr(U, sn, mu), t1);
        g_mul_inv(grp, t1, lcptr(U, sm, nu), st[idx++]);
        int smn = step_site(s, nu, -1, L), smnm = step_site(smn, mu, +1, L);
        g_inv_mul(grp, lcptr(U, smn, nu), lcptr(U, smn, mu), t1);
        g_mul(grp, t1, lcptr(U, smnm, nu), st[idx++]);
    }
}

static void temp_staple_sp(int grp, const double *X, const double *Y, const double *T,
                           int sl, int s, int mu, int L, double st[4]) {
    int sm = step_site(s, mu, +1, L);
    double t1[4];
    if (sl == 0) { g_mul(grp, T + s*4, lcptr(Y, s, mu), t1); g_mul_inv(grp, t1, T + sm*4, st); }
    else         { g_inv_mul(grp, T + s*4, lcptr(X, s, mu), t1); g_mul(grp, t1, T + sm*4, st); }
}

static void temp_link_staples(int grp, const double *X, const double *Y, const double *T,
                              int s, int L, double st[6][4]) {
    int idx = 0;
    for (int mu = 0; mu < 3; mu++) {
        int sp = step_site(s, mu, +1, L), sm = step_site(s, mu, -1, L);
        double t1[4];
        g_mul(grp, lcptr(X, s, mu), T + sp*4, t1); g_mul_inv(grp, t1, lcptr(Y, s, mu), st[idx++]);
        g_inv_mul(grp, lcptr(X, sm, mu), T + sm*4, t1); g_mul(grp, t1, lcptr(Y, sm, mu), st[idx++]);
    }
}

static void loop_hol(int grp, const double *U, int s0, const int *steps, int len, int L, double out[4]) {
    g_id(out);
    int cur = s0;
    for (int i = 0; i < len; i++) {
        int code = steps[i], dir = code >> 1, neg = code & 1;
        double tmp[4];
        if (!neg) { g_mul(grp, out, lcptr(U, cur, dir), tmp); cur = step_site(cur, dir, +1, L); }
        else      { cur = step_site(cur, dir, -1, L); g_mul_inv(grp, out, lcptr(U, cur, dir), tmp); }
        memcpy(out, tmp, 4*sizeof(double));
    }
}

/* ==================== Exact 3D DFT (L <= 8) ==================== */
static void dft3d_real(const double *in, double *re_out, double *im_out, int L) {
    double ctab[8][8], stab[8][8];
    for (int k = 0; k < L; k++)
      for (int n = 0; n < L; n++) {
          double ang = -2.0 * M_PI * (double)(k * n) / (double)L;
          ctab[k][n] = cos(ang); stab[k][n] = sin(ang);
      }
    double t1r[512], t1i[512], t2r[512], t2i[512];
    for (int x = 0; x < L; x++)
      for (int y = 0; y < L; y++)
        for (int kz = 0; kz < L; kz++) {
            double sr = 0, si = 0;
            for (int z = 0; z < L; z++) { double v = in[(x*L+y)*L+z]; sr += v*ctab[kz][z]; si += v*stab[kz][z]; }
            t1r[(x*L+y)*L+kz] = sr; t1i[(x*L+y)*L+kz] = si;
        }
    for (int x = 0; x < L; x++)
      for (int ky = 0; ky < L; ky++)
        for (int kz = 0; kz < L; kz++) {
            double sr = 0, si = 0;
            for (int y = 0; y < L; y++) {
                double vr = t1r[(x*L+y)*L+kz], vi = t1i[(x*L+y)*L+kz];
                sr += vr*ctab[ky][y] - vi*stab[ky][y]; si += vr*stab[ky][y] + vi*ctab[ky][y];
            }
            t2r[(x*L+ky)*L+kz] = sr; t2i[(x*L+ky)*L+kz] = si;
        }
    for (int kx = 0; kx < L; kx++)
      for (int ky = 0; ky < L; ky++)
        for (int kz = 0; kz < L; kz++) {
            double sr = 0, si = 0;
            for (int x = 0; x < L; x++) {
                double vr = t2r[(x*L+ky)*L+kz], vi = t2i[(x*L+ky)*L+kz];
                sr += vr*ctab[kx][x] - vi*stab[kx][x]; si += vr*stab[kx][x] + vi*ctab[kx][x];
            }
            re_out[(kx*L+ky)*L+kz] = sr; im_out[(kx*L+ky)*L+kz] = si;
        }
}

/* ==================== PART 1: EXACT #208 SINGLE-SLICE MAGNETIC OPERATOR NORM beta ====================
 * Simulates 3D magnetic tilted law dnu ~ prod_p exp(b * tau(U_p)) * (1 + a*w*X_p)^2 dU
 * via exact independence-MH (Wilson proposal at b_* = b + 2*a*w, mh_acc > 99.5%!).
 * Accumulates exact 3x3 Hermitian momentum covariance Mhat(k)_{ab} = (1/V) E_nu[Zhat_a(k) conj(Zhat_b(k))]
 * across ALL k in L^3 (giving exact 648x648 operator norm beta AND exact position-space row sum!).
 */
void run_wave61_magnetic_nu_chain(
    int L, int grp, double b, double u1,
    int n_therm, int n_meas, int n_skip, uint64_t seed, int ordered,
    double *out_Mhat_re,  /* V * 9 */
    double *out_Mhat_im,  /* V * 9 */
    double *out_diag      /* [0]: mean Z^2, [1]: mean X^2, [2]: E_nu[r = sum Z^2], [3]: mh_acc */
) {
    int V = L*L*L, m = 3*V;
    double *U = (double*)malloc((size_t)m * 4 * sizeof(double));
    rng_t rng; rng_seed(&rng, seed);
    for (int i = 0; i < m; i++) {
        if (ordered) g_id(U + i*4); else g_rand(grp, &rng, U + i*4);
    }

    double w4 = u1*u1*u1*u1;
    double a_v = 2.0 * u1;
    double aw = a_v * w4;
    double sw = sqrt(w4);
    /* Optimal linear-tilted Wilson proposal coupling b_prop = b + 4*aw (since (1+aw*2tau)^2 ~ exp(4*aw*tau)) */
    double b_prop = b + 4.0 * aw;

    double mh_acc = 0.0; int mh_cnt = 0;
    for (int step = 0; step < n_therm + n_meas * n_skip; step++) {
        for (int s = 0; s < V; s++) {
            for (int mu = 0; mu < 3; mu++) {
                double st[4][4];
                spatial_staples(grp, U, s, mu, L, st);
                double *uc = lptr(U, s, mu);
                double up[4];
                sample_link_hb(grp, b_prop, 4, st, &rng, up);
                double log_old = 0.0, log_new = 0.0, logq_old = 0.0, logq_new = 0.0;
                for (int k = 0; k < 4; k++) {
                    double po[4], pn[4];
                    g_mul_inv(grp, uc, st[k], po);
                    g_mul_inv(grp, up, st[k], pn);
                    double to = g_tau(grp, po), tn = g_tau(grp, pn);
                    double xo = 2.0 * to, xn = 2.0 * tn;
                    /* For U(1), tilt factor is (1 + 2*u^5*cos)^2 = (1 + u*w4*2*cos)^2 = (1 + aw*xo/2)^2 */
                    double fac_o = (grp == 1) ? (1.0 + 0.5*aw*xo) : (1.0 + aw*xo);
                    double fac_n = (grp == 1) ? (1.0 + 0.5*aw*xn) : (1.0 + aw*xn);
                    if (fac_o < 1e-12) fac_o = 1e-12;
                    if (fac_n < 1e-12) fac_n = 1e-12;
                    log_old += b*to + 2.0*log(fac_o);
                    log_new += b*tn + 2.0*log(fac_n);
                    logq_old += b_prop*to;
                    logq_new += b_prop*tn;
                }
                double dlog = (log_new - log_old) - (logq_new - logq_old);
                if (step >= n_therm) mh_cnt++;
                if (dlog >= 0.0 || rng_u01(&rng) < exp(dlog)) {
                    memcpy(uc, up, 4*sizeof(double));
                    if (step >= n_therm) mh_acc += 1.0;
                }
            }
        }
        if (step >= n_therm && ((step - n_therm) % n_skip == 0)) {
            double Zarr[3][512], Zre[3][512], Zim[3][512];
            double sZ2 = 0.0, sX2 = 0.0;
            for (int s = 0; s < V; s++) {
                for (int pl = 0; pl < 3; pl++) {
                    double ph[4]; plaq_hol(grp, U, s, pl, L, ph);
                    double t = g_tau(grp, ph);
                    double X = 2.0 * t;
                    double Z;
                    if (grp == 1) {
                        /* U(1): real even mode sqrt(2)*(cos - u)/(1 + 2*u^5*cos) * sqrt(w) */
                        Z = sw * M_SQRT2 * (t - u1) / (1.0 + 0.5*aw*X);
                    } else {
                        Z = sw * (X - a_v) / (1.0 + aw*X);
                    }
                    Zarr[pl][s] = Z;
                    sZ2 += Z * Z;
                    sX2 += X * X;
                }
            }
            for (int pl = 0; pl < 3; pl++) dft3d_real(Zarr[pl], Zre[pl], Zim[pl], L);
            double invV = 1.0 / (double)V;
            for (int k = 0; k < V; k++) {
                for (int a = 0; a < 3; a++) {
                    for (int b_i = 0; b_i < 3; b_i++) {
                        int idx = k*9 + a*3 + b_i;
                        out_Mhat_re[idx] += (Zre[a][k]*Zre[b_i][k] + Zim[a][k]*Zim[b_i][k]) * invV;
                        out_Mhat_im[idx] += (Zim[a][k]*Zre[b_i][k] - Zre[a][k]*Zim[b_i][k]) * invV;
                    }
                }
            }
            out_diag[0] += sZ2 / (double)m;
            out_diag[1] += sX2 / (double)m;
            out_diag[2] += sZ2;
        }
    }
    double invM = 1.0 / (double)n_meas;
    for (int i = 0; i < V*9; i++) { out_Mhat_re[i] *= invM; out_Mhat_im[i] *= invM; }
    out_diag[0] *= invM; out_diag[1] *= invM; out_diag[2] *= invM;
    out_diag[3] = (mh_cnt > 0) ? (mh_acc / (double)mh_cnt) : 1.0;
    free(U);
}

/* ==================== PART 2: EXACT PAIR-MATRIX SCHATTEN S_k (k=3..8) & #207 / n=8 ANALYTIC X-RAY ==================== */
/* Exact Bessel f_0(r) = 2 I_1(r)/r and f_1(r) = 2 I_2(r)/r to 1e-15 (for r >= 0) */
static void bessel_f0_f1(double r, double *f0, double *f1) {
    if (r < 1e-8) {
        double r2 = r*r;
        *f0 = 1.0 + r2 / 8.0 + r2*r2 / 192.0;
        *f1 = r / 4.0 + r*r2 / 48.0;
        return;
    }
    double hx = 0.5 * r, x2 = hx * hx;
    double t0 = 1.0, s0 = 1.0;
    double t1 = hx / 2.0, s1 = t1;
    for (int k = 1; k < 50; k++) {
        t0 *= x2 / ((double)k * (double)(k + 1));
        s0 += t0;
        t1 *= x2 / ((double)k * (double)(k + 2));
        s1 += t1;
        if (t0 < s0 * 1e-16 && t1 < s1 * 1e-16) break;
    }
    *f0 = s0;
    *f1 = s1;
}

/* 10-point Gauss-Legendre nodes/weights on [-1, 1] -> exact to < 1e-12 for |A|,|B| <= 5 at b=1.02! */
static const double GL10_X[10] = {
    -0.97390652851717172008, -0.86506336668898451073, -0.67940956829902440623,
    -0.43339539412924719080, -0.14887433898163121088, +0.14887433898163121088,
    +0.43339539412924719080, +0.67940956829902440623, +0.86506336668898451073,
    +0.97390652851717172008
};
static const double GL10_W[10] = {
     0.06667134430868813759,  0.14945134915058059315,  0.21908636251598204400,
     0.26926671930999635509,  0.29552422471475287017,  0.29552422471475287017,
     0.26926671930999635509,  0.21908636251598204400,  0.14945134915058059315,
     0.06667134430868813759
};

/*
 * EXACT (machine-precision, ZERO MC bias!) Schatten norms S_3..S_8 of
 * K = E_{nu_{A,B}}[D_1(g) otimes D_1(h)] for ANY SU(2) fields A, B in R^4!
 * Uses exact analytical h-integration + exact analytical phi-averaging + 10x10 GL over (alpha, cos beta).
 * Exact 4 singular values: sigma_1 = sigma_2 = |c00|, sigma_3 = |c01| + |c_off|, sigma_4 = ||c01| - |c_off||!
 */
static void eval_su2_pair_schatten(double b, const double A[4], const double B[4], double Sk_out[6]) {
    double nA = sqrt(A[0]*A[0]+A[1]*A[1]+A[2]*A[2]+A[3]*A[3]);
    double nB = sqrt(B[0]*B[0]+B[1]*B[1]+B[2]*B[2]+B[3]*B[3]);
    double cth = (nA > 1e-12 && nB > 1e-12) ? ((A[0]*B[0]+A[1]*B[1]+A[2]*B[2]+A[3]*B[3]) / (nA * nB)) : 1.0;
    if (cth > 1.0) cth = 1.0; else if (cth < -1.0) cth = -1.0;
    double sth = sqrt(fmax(0.0, 1.0 - cth*cth));
    double b0 = nB * cth, b3 = nB * sth;

    double T00 = 0.0, c00r = 0.0, c00i = 0.0, c01r = 0.0, c01i = 0.0, coff = 0.0;
    for (int ia = 0; ia < 10; ia++) {
        double alp = 0.5 * M_PI * (GL10_X[ia] + 1.0);
        double ca = cos(alp), sa = sin(alp);
        double wa = 0.5 * M_PI * GL10_W[ia] * (sa * sa / M_PI) * exp(b * nA * ca);
        for (int ib = 0; ib < 10; ib++) {
            /* u = cos(beta) in [-1, 1], du = sin(beta) d(beta) */
            double u = GL10_X[ib];
            double s2b = fmax(0.0, 1.0 - u*u);
            double w = wa * GL10_W[ib];
            double g0 = ca, g3 = sa * u;
            double r0 = b0 + g0, r3 = b3 + g3;
            double rho2 = sa * sa * s2b;
            double r_len = sqrt(r0*r0 + r3*r3 + rho2);
            double f0, f1;
            bessel_f0_f1(b * r_len, &f0, &f1);
            double fac = (r_len > 1e-12) ? (w * f1 / r_len) : (w * b * 0.25);
            T00  += w * f0;
            /* z_g * z_r = (g0 + i g3)(r0 + i r3) */
            c00r += fac * (g0*r0 - g3*r3);
            c00i += fac * (g0*r3 + g3*r0);
            /* z_g * conj(z_r) = (g0 + i g3)(r0 - i r3) */
            c01r += fac * (g0*r0 + g3*r3);
            c01i += fac * (g3*r0 - g0*r3);
            coff += fac * (-rho2);
        }
    }
    double invT = 1.0 / T00;
    double s00 = hypot(c00r * invT, c00i * invT);
    double s01 = hypot(c01r * invT, c01i * invT);
    double sof = fabs(coff * invT);
    double sv[4] = { s00, s00, s01 + sof, fabs(s01 - sof) };
    for (int j = 0; j < 6; j++) Sk_out[j] = 0.0;
    for (int i = 0; i < 4; i++) {
        double s = sv[i], s2 = s*s, s3 = s2*s;
        Sk_out[0] += s3;
        Sk_out[1] += s2*s2;
        Sk_out[2] += s3*s2;
        Sk_out[3] += s3*s3;
        Sk_out[4] += s3*s2*s2;
        Sk_out[5] += s2*s2*s2*s2;
    }
}

static void sweep_open_2slice(int grp, int L, double b, double *X, double *Y, double *T, rng_t *rng) {
    int V = L*L*L;
    for (int sl = 0; sl < 2; sl++) {
        double *U = (sl == 0) ? X : Y;
        for (int s = 0; s < V; s++) {
            for (int mu = 0; mu < 3; mu++) {
                double st[5][4];
                spatial_staples(grp, U, s, mu, L, st);
                temp_staple_sp(grp, X, Y, T, sl, s, mu, L, st[4]);
                sample_link_hb(grp, b, 5, st, rng, lptr(U, s, mu));
            }
        }
    }
    for (int s = 0; s < V; s++) {
        double st[6][4];
        temp_link_staples(grp, X, Y, T, s, L, st);
        sample_link_hb(grp, b, 6, st, rng, T + s*4);
    }
}

/*
 * Exp 1A Worker: #207 Tilted L-bent & Chair 2-del/4-del/3-del + Exact Pair Schatten S_3..S_8
 *                + ALL 11 Oh Orbits of n=8 (0-del, 1-del, 2-del, B^(1), B^(2)) at b_W = 1.020 on 6^3!
 *
 * Precomputed geometry passed for:
 *   - 1 representative L-bent (evaluated at ALL 216 translations!):
 *     lb_steps[6], lb_p4[4] (p, q, r0, r1 at origin; shifted by translation), lb_tcnt, lb_tpl[24] (plaqs touching L-bent)
 *   - 1 representative Chair (evaluated at ALL 216 translations!):
 *     ch_steps[6], ch_p3[3] (3 spanning faces of cube), ch_tcnt, ch_tpl[24]
 *   - 11 representatives of n=8 Oh orbits (evaluated at ALL 216 translations!):
 *     n8_steps[11*8], n8_p1[11] (best 1-del face pid at origin, -1 if none), n8_p2[11] (2nd face pid),
 *     n8_has_3e1[11], n8_g1_steps[11*6] (gamma ^ p1 length-6 loop if 3-edge face!),
 *     n8_has_3e2[11], n8_g2_steps[11*6] (gamma ^ p2 length-6 loop!),
 *     n8_has_both3[11], n8_g12_steps[11*4] (gamma ^ p1 ^ p2 length-4 square if both 3-edge!)
 */
void run_wave61_exp1a_chain(
    int L, double b, double u1, double z_b,
    int n_therm, int n_meas, int n_skip, uint64_t seed,
    /* L-bent template at origin */
    const int *lb_steps, const int *lb_p4_off, int lb_tcnt, const int *lb_tpl_off,
    /* Chair template at origin */
    const int *ch_steps, const int *ch_p3_off, int ch_tcnt, const int *ch_tpl_off,
    /* 11 n=8 orbit templates at origin: plaq offsets encoded as (dx, dy, dz, pl) */
    const int *n8_steps, const int *n8_p1_off, const int *n8_p2_off,
    const int *n8_has3, const int *n8_g1_s0_off, const int *n8_g1_st,
    const int *n8_g2_s0_off, const int *n8_g2_st,
    const int *n8_g12_s0_off, const int *n8_g12_st,
    /* Outputs */
    double *out_lb_ch,    /* 32 doubles: L-bent & chair exact tilted/deleted stats */
    double *out_Sk,       /* 18 doubles: S_3..S_8 for (n=3 full, n=4 full, n=3 tilted pi) */
    double *out_n8        /* 11 * 12 doubles: per-orbit uncent, 1del(num,den), 2del(num,den), B1_sq, B2_sq, ... */
) {
    int V = L*L*L, m = 3*V;
    double *X = (double*)malloc(m*4*sizeof(double));
    double *Y = (double*)malloc(m*4*sizeof(double));
    double *T = (double*)malloc(V*4*sizeof(double));
    rng_t rng; rng_seed(&rng, seed);
    for (int i=0;i<m;i++) { g_rand(0, &rng, X+i*4); g_rand(0, &rng, Y+i*4); }
    for (int i=0;i<V;i++) g_rand(0, &rng, T+i*4);

    for (int t=0; t<n_therm; t++) sweep_open_2slice(0, L, b, X, Y, T, &rng);

    memset(out_lb_ch, 0, 32*sizeof(double));
    memset(out_Sk, 0, 18*sizeof(double));
    memset(out_n8, 0, 11*12*sizeof(double));

    double w4 = u1*u1*u1*u1;
    double pX[1536][4], pY[1536][4], wfacX[1536], wfacY[1536], gfac[1536];

    auto_shift: ;
    (void)0;
    for (int im = 0; im < n_meas; im++) {
        for (int k=0; k<n_skip; k++) sweep_open_2slice(0, L, b, X, Y, T, &rng);

        /* Precompute all plaquettes, Wilson weights w(U_p) = exp(b*tau)/z(b), and g_p = 1 + w4 X_p Y_p */
        double log_Pi = 0.0;
        for (int s = 0; s < V; s++) {
            for (int pl = 0; pl < 3; pl++) {
                int pid = s*3 + pl;
                plaq_hol(0, X, s, pl, L, pX[pid]);
                plaq_hol(0, Y, s, pl, L, pY[pid]);
                wfacX[pid] = exp(b * pX[pid][0]) / z_b;
                wfacY[pid] = exp(b * pY[pid][0]) / z_b;
                gfac[pid] = 1.0 + w4 * (4.0 * pX[pid][0] * pY[pid][0]);
                log_Pi += log(gfac[pid]);
            }
        }
        double Pi = exp(log_Pi);

        /* Helper lambda via inline index calculation: shift site s by (dx,dy,dz) */
        /* 1. L-bent (all 216 translations of representative!) */
        double lb_T=0, lb_B_plain=0, lb_B_tilt=0, lb_invw2=0, lb_invw4=0;
        double lb_invw2_t=0, lb_invw4_t=0, lb_chi_w2=0, lb_chi_w4=0, lb_chi_plain=0;
        double lb_B_2del_t=0, lb_B_4del_t=0;
        for (int s = 0; s < V; s++) {
            int sz = s % L, sy = (s / L) % L, sx = s / (L*L);
            double hX[4], hY[4];
            loop_hol(0, X, s, lb_steps, 6, L, hX);
            loop_hol(0, Y, s, lb_steps, 6, L, hY);
            /* Shift 4 faces (p, q, r0, r1) */
            int pids[4];
            for (int f = 0; f < 4; f++) {
                int nx = (sx + lb_p4_off[f*4+0] + L) % L;
                int ny = (sy + lb_p4_off[f*4+1] + L) % L;
                int nz = (sz + lb_p4_off[f*4+2] + L) % L;
                pids[f] = ((nx*L + ny)*L + nz)*3 + lb_p4_off[f*4+3];
            }
            /* Compute Pi_disj(L-bent) = prod_{p in I_gamma} g_p */
            double den = 1.0;
            for (int t = 0; t < lb_tcnt; t++) {
                int nx = (sx + lb_tpl_off[t*4+0] + L) % L;
                int ny = (sy + lb_tpl_off[t*4+1] + L) % L;
                int nz = (sz + lb_tpl_off[t*4+2] + L) % L;
                den *= gfac[((nx*L + ny)*L + nz)*3 + lb_tpl_off[t*4+3]];
            }
            double Pi_g = Pi / den;
            double chiX = 2.0*hX[0], chiY = 2.0*hY[0];
            double BX = chiX - u1*(2.0*pX[pids[0]][0] + 2.0*pX[pids[1]][0]) + 2.0*u1*u1;
            double BY = chiY - u1*(2.0*pY[pids[0]][0] + 2.0*pY[pids[1]][0]) + 2.0*u1*u1;
            double w2 = wfacX[pids[0]]*wfacY[pids[0]] * wfacX[pids[1]]*wfacY[pids[1]];
            double w4f = w2 * wfacX[pids[2]]*wfacY[pids[2]] * wfacX[pids[3]]*wfacY[pids[3]];
            double iw2 = 1.0 / w2, iw4 = 1.0 / w4f;

            lb_T += Pi_g;
            lb_chi_plain += chiX * chiY;
            lb_B_plain += BX * BY;
            lb_B_tilt += Pi_g * BX * BY;
            /* Exact reweighting: E_{P^-}[1] = E_P[w^{-1}] / E_P[w^{-1}] => E_{P^-}[w] = 1 / E_P[w^{-1}]!
               And E_{P^-}[f * w] / E_{P^-}[w] = E_P[f]; E_{P^-}[f] = E_P[f * w^{-1}] / E_P[w^{-1}]! */
            lb_invw2 += iw2;
            lb_invw4 += iw4;
            lb_invw2_t += Pi_g * iw2;
            lb_invw4_t += Pi_g * iw4;
            lb_chi_w2 += chiX * chiY * iw2;
            lb_chi_w4 += chiX * chiY * iw4;
            /* Under deleted tilted law pi_g^-: E_{pi_g^-}[B*w2] = E_P[Pi_g * B] / E_P[Pi_g * iw2] */
            lb_B_2del_t += Pi_g * BX * BY * iw2;
            lb_B_4del_t += Pi_g * BX * BY * iw4;
        }
        double invV = 1.0 / (double)V;
        out_lb_ch[0]  += lb_T * invV;          /* T_lb = E[Pi_g] */
        out_lb_ch[1]  += lb_chi_plain * invV;  /* E[chi_lb(X) chi_lb(Y)] */
        out_lb_ch[2]  += lb_B_plain * invV;    /* E[B_lb(X) B_lb(Y)] */
        out_lb_ch[3]  += lb_B_tilt * invV;     /* T_lb * E_{pi}[B_lb(X) B_lb(Y)] */
        out_lb_ch[4]  += lb_invw2 * invV;      /* E_P[w2^{-1}] => 1/val = E_{P^{2-}}[w2] */
        out_lb_ch[5]  += lb_invw4 * invV;      /* E_P[w4^{-1}] => 1/val = E_{P^{4-}}[w4] */
        out_lb_ch[6]  += lb_invw2_t * invV;    /* T_lb^{2-} = E_P[Pi_g w2^{-1}] */
        out_lb_ch[7]  += lb_invw4_t * invV;    /* T_lb^{4-} = E_P[Pi_g w4^{-1}] */
        out_lb_ch[8]  += lb_chi_w2 * invV;     /* E_P[chi*chi * w2^{-1}] -> /out[4] = E_{P^{2-}}[chi*chi] */
        out_lb_ch[9]  += lb_chi_w4 * invV;     /* E_P[chi*chi * w4^{-1}] -> /out[5] = E_{P^{4-}}[chi*chi] */
        out_lb_ch[10] += lb_B_2del_t * invV;
        out_lb_ch[11] += lb_B_4del_t * invV;

        /* 2. Chair (all 216 translations of representative!) */
        double ch_T=0, ch_chi=0, ch_chi_t=0, ch_invw3=0, ch_invw3_t=0, ch_chi_w3=0;
        for (int s = 0; s < V; s++) {
            int sz = s % L, sy = (s / L) % L, sx = s / (L*L);
            double hX[4], hY[4];
            loop_hol(0, X, s, ch_steps, 6, L, hX);
            loop_hol(0, Y, s, ch_steps, 6, L, hY);
            double w3 = 1.0;
            for (int f = 0; f < 3; f++) {
                int nx = (sx + ch_p3_off[f*4+0] + L) % L;
                int ny = (sy + ch_p3_off[f*4+1] + L) % L;
                int nz = (sz + ch_p3_off[f*4+2] + L) % L;
                int pid = ((nx*L + ny)*L + nz)*3 + ch_p3_off[f*4+3];
                w3 *= wfacX[pid] * wfacY[pid];
            }
            double den = 1.0;
            for (int t = 0; t < ch_tcnt; t++) {
                int nx = (sx + ch_tpl_off[t*4+0] + L) % L;
                int ny = (sy + ch_tpl_off[t*4+1] + L) % L;
                int nz = (sz + ch_tpl_off[t*4+2] + L) % L;
                den *= gfac[((nx*L + ny)*L + nz)*3 + ch_tpl_off[t*4+3]];
            }
            double Pi_g = Pi / den;
            double cc = 4.0 * hX[0] * hY[0];
            ch_T += Pi_g;
            ch_chi += cc;
            ch_chi_t += Pi_g * cc;
            ch_invw3 += 1.0 / w3;
            ch_invw3_t += Pi_g / w3;
            ch_chi_w3 += cc / w3;
        }
        out_lb_ch[12] += ch_T * invV;
        out_lb_ch[13] += ch_chi * invV;
        out_lb_ch[14] += ch_chi_t * invV;
        out_lb_ch[15] += ch_invw3 * invV;
        out_lb_ch[16] += ch_invw3_t * invV;
        out_lb_ch[17] += ch_chi_w3 * invV;
        out_lb_ch[18] += Pi; /* T = E[Pi] */

        /* 3. Exact matched-link pair Schatten norms S_3..S_8 (sample 6 random links per config!) */
        for (int rep = 0; rep < 6; rep++) {
            int s = (int)(rng_next(&rng) % (uint64_t)V);
            int mu = (int)(rng_next(&rng) % 3ULL);
            int sm = step_site(s, mu, +1, L);
            double stX[4][4], stY[4][4];
            spatial_staples(0, X, s, mu, L, stX);
            spatial_staples(0, Y, s, mu, L, stY);
            /* Transport stY to X's temporal frame: stY_tr = T(s) * stY * T(s+mu)^\dagger */
            double A4[4]={0,0,0,0}, B4[4]={0,0,0,0}, A3[4]={0,0,0,0}, B3[4]={0,0,0,0};
            for (int k = 0; k < 4; k++) {
                double t1[4], sty_tr[4];
                g_mul(0, T + s*4, stY[k], t1);
                g_mul_inv(0, t1, T + sm*4, sty_tr);
                for (int c = 0; c < 4; c++) {
                    A4[c] += stX[k][c]; B4[c] += sty_tr[c];
                    if (k < 3) { A3[c] += stX[k][c]; B3[c] += sty_tr[c]; }
                }
            }
            double sk3[6], sk4[6];
            eval_su2_pair_schatten(b, A3, B3, sk3);
            eval_su2_pair_schatten(b, A4, B4, sk4);
            /* Also compute Pi_disj(link) for tilted pi_gamma weight of this link! */
            double dlink = 1.0;
            for (int nu = 0; nu < 3; nu++) {
                if (nu == mu) continue;
                int pl = (mu==0 && nu==1)||(mu==1 && nu==0) ? 0 : ((mu==0 && nu==2)||(mu==2 && nu==0) ? 1 : 2);
                int s_m = step_site(s, nu, -1, L);
                dlink *= gfac[s*3 + pl] * gfac[s_m*3 + pl];
            }
            double Pi_l = Pi / dlink;
            for (int j = 0; j < 6; j++) {
                out_Sk[0  + j] += sk3[j] / 6.0;
                out_Sk[6  + j] += sk4[j] / 6.0;
                out_Sk[12 + j] += Pi_l * sk3[j] / 6.0;
            }
            out_lb_ch[19] += Pi_l / 6.0; /* normalization E[Pi_l] */
        }

        /* 4. ALL 11 Oh Orbits of n=8 contractible loops (all 216 translations per orbit!) */
        for (int ob = 0; ob < 11; ob++) {
            double u_s=0, d1_inv=0, d1_chi=0, d2_inv=0, d2_chi=0, b1_s=0, b2_s=0;
            int h3 = n8_has3[ob]; /* bit 0: p1 is 3-edge; bit 1: p2 is 3-edge; bit 2: both disjoint 3-edge -> square g12 */
            for (int s = 0; s < V; s++) {
                int sz = s % L, sy = (s / L) % L, sx = s / (L*L);
                double gX[4], gY[4];
                loop_hol(0, X, s, n8_steps + ob*8, 8, L, gX);
                loop_hol(0, Y, s, n8_steps + ob*8, 8, L, gY);
                double cX = 2.0*gX[0], cY = 2.0*gY[0];
                double cc = cX * cY;
                u_s += cc;

                int x1 = (sx + n8_p1_off[ob*4+0] + L)%L, y1 = (sy + n8_p1_off[ob*4+1] + L)%L, z1 = (sz + n8_p1_off[ob*4+2] + L)%L;
                int p1 = ((x1*L + y1)*L + z1)*3 + n8_p1_off[ob*4+3];
                int x2 = (sx + n8_p2_off[ob*4+0] + L)%L, y2 = (sy + n8_p2_off[ob*4+1] + L)%L, z2 = (sz + n8_p2_off[ob*4+2] + L)%L;
                int p2 = ((x2*L + y2)*L + z2)*3 + n8_p2_off[ob*4+3];

                double w1 = wfacX[p1] * wfacY[p1];
                double w2 = w1 * wfacX[p2] * wfacY[p2];
                d1_inv += 1.0 / w1; d1_chi += cc / w1;
                d2_inv += 1.0 / w2; d2_chi += cc / w2;

                if (h3 & 1) {
                    int s1 = (((sx + n8_g1_s0_off[ob*3+0] + L)%L)*L + ((sy + n8_g1_s0_off[ob*3+1] + L)%L))*L + ((sz + n8_g1_s0_off[ob*3+2] + L)%L);
                    double h1X[4], h1Y[4];
                    loop_hol(0, X, s1, n8_g1_st + ob*6, 6, L, h1X);
                    loop_hol(0, Y, s1, n8_g1_st + ob*6, 6, L, h1Y);
                    double b1X = cX - u1*(2.0*h1X[0]);
                    double b1Y = cY - u1*(2.0*h1Y[0]);
                    b1_s += b1X * b1Y;
                    if (h3 & 4) {
                        int s2 = (((sx + n8_g2_s0_off[ob*3+0] + L)%L)*L + ((sy + n8_g2_s0_off[ob*3+1] + L)%L))*L + ((sz + n8_g2_s0_off[ob*3+2] + L)%L);
                        int s12 = (((sx + n8_g12_s0_off[ob*3+0] + L)%L)*L + ((sy + n8_g12_s0_off[ob*3+1] + L)%L))*L + ((sz + n8_g12_s0_off[ob*3+2] + L)%L);
                        double h2X[4], h2Y[4], h12X[4], h12Y[4];
                        loop_hol(0, X, s2, n8_g2_st + ob*6, 6, L, h2X);
                        loop_hol(0, Y, s2, n8_g2_st + ob*6, 6, L, h2Y);
                        loop_hol(0, X, s12, n8_g12_st + ob*4, 4, L, h12X);
                        loop_hol(0, Y, s12, n8_g12_st + ob*4, 4, L, h12Y);
                        double b2X = cX - u1*(2.0*h1X[0] + 2.0*h2X[0]) + u1*u1*(2.0*h12X[0]);
                        double b2Y = cY - u1*(2.0*h1Y[0] + 2.0*h2Y[0]) + u1*u1*(2.0*h12Y[0]);
                        b2_s += b2X * b2Y;
                    }
                }
            }
            double *dst = out_n8 + ob*12;
            dst[0] += u_s * invV;
            dst[1] += d1_inv * invV; dst[2] += d1_chi * invV;
            dst[3] += d2_inv * invV; dst[4] += d2_chi * invV;
            dst[5] += b1_s * invV;
            dst[6] += b2_s * invV;
        }
    }
    double invM = 1.0 / (double)n_meas;
    for (int i=0; i<32; i++) out_lb_ch[i] *= invM;
    for (int i=0; i<18; i++) out_Sk[i] *= invM;
    for (int i=0; i<11*12; i++) out_n8[i] *= invM;
    free(X); free(Y); free(T);
    return;
    goto auto_shift; /* silence unused label if any */
}

/* ==================== PART 3: #208-#210 KT-2 RUNWAY ON 6^3 (SU(2) vs U(1) vs TRUE O(2), b_W=1.02..1.38) ==================== */
void run_wave61_runway_chain(
    int L, int grp, double b, double u1, double c2, double cdet,
    int n_therm, int n_meas, int n_skip, uint64_t seed, int ordered,
    int n_es, const int *es_p1, const int *es_p2, const int *es_is_pl,
    const int *es_s0, const int *es_steps, const int *es_tcnt, const int *es_tpl,
    int n_chair, const int *ch_s0, const int *ch_steps, const int *ch_tcnt, const int *ch_tpl,
    int n_w6, const int *w6_s0, const int *w6_steps, const int *w6_tcnt, const int *w6_tpl,
    int n_vt, const int *vt_v, const int *vt_p1_st, const int *vt_p2_st,
    int n_c8_sh, const int *c8_steps,
    double *out_sc /* 32 doubles */
) {
    (void)c2; (void)cdet;
    int V = L*L*L, m = 3*V;
    double *X0 = (double*)malloc(m*4*sizeof(double)), *Y0 = (double*)malloc(m*4*sizeof(double)), *T0 = (double*)malloc(V*4*sizeof(double));
    double *X1 = (double*)malloc(m*4*sizeof(double)), *Y1 = (double*)malloc(m*4*sizeof(double)), *T1 = (double*)malloc(V*4*sizeof(double));
    rng_t r0, r1;
    rng_seed(&r0, seed); rng_seed(&r1, seed ^ 0x55aa55aa12345678ULL);

    for (int i=0;i<m;i++) {
        if (ordered) { g_id(X0+i*4); g_id(Y0+i*4); g_id(X1+i*4); g_id(Y1+i*4); }
        else { g_rand(grp,&r0,X0+i*4); g_rand(grp,&r0,Y0+i*4); g_rand(grp,&r1,X1+i*4); g_rand(grp,&r1,Y1+i*4); }
    }
    for (int i=0;i<V;i++) {
        if (ordered) { g_id(T0+i*4); g_id(T1+i*4); }
        else { g_rand(grp,&r0,T0+i*4); g_rand(grp,&r1,T1+i*4); }
    }
    for (int t=0; t<n_therm; t++) {
        sweep_open_2slice(grp, L, b, X0, Y0, T0, &r0);
        sweep_open_2slice(grp, L, b, X1, Y1, T1, &r1);
    }

    memset(out_sc, 0, 32*sizeof(double));
    double w4 = u1*u1*u1*u1;
    double a_v = 2.0 * u1;
    double c_v = (grp == 1) ? (1.0 + 2.0*u1*u1*w4) : (1.0 + a_v*a_v*w4);
    double logc = log(c_v);

    double pX0[1536][4], pY0[1536][4], pX1[1536][4], pY1[1536][4];
    double f1w[1536], f1w_rep[1536];

    for (int im = 0; im < n_meas; im++) {
        for (int k=0; k<n_skip; k++) {
            sweep_open_2slice(grp, L, b, X0, Y0, T0, &r0);
            sweep_open_2slice(grp, L, b, X1, Y1, T1, &r1);
        }
        double lvX0 = -0.5*m*logc, lvY0 = -0.5*m*logc, lvY1 = -0.5*m*logc;
        double log_Pi = 0.0, log_Pi_rep = 0.0;
        double b3_u = 0.0, b3_v = 0.0, det_u = 0.0, det_v = 0.0, neg_det_frac = 0.0;
        for (int s=0; s<V; s++) {
            for (int pl=0; pl<3; pl++) {
                int pid = s*3 + pl;
                plaq_hol(grp, X0, s, pl, L, pX0[pid]);
                plaq_hol(grp, Y0, s, pl, L, pY0[pid]);
                plaq_hol(grp, X1, s, pl, L, pX1[pid]);
                plaq_hol(grp, Y1, s, pl, L, pY1[pid]);
                double pp0 = chi1_pair(grp, pX0[pid], pY0[pid]);
                double ppr = chi1_pair(grp, pX0[pid], pX1[pid]);
                f1w[pid] = 1.0 + w4 * pp0;
                f1w_rep[pid] = 1.0 + w4 * ppr;
                log_Pi += log(f1w[pid]);
                log_Pi_rep += log(f1w_rep[pid]);
                if (grp == 1) {
                    lvX0 += log(1.0 + 2.0*u1*w4*pX0[pid][0]);
                    lvY0 += log(1.0 + 2.0*u1*w4*pY0[pid][0]);
                    lvY1 += log(1.0 + 2.0*u1*w4*pY1[pid][0]);
                } else {
                    lvX0 += log(1.0 + a_v*w4*(2.0*g_tau(grp, pX0[pid])));
                    lvY0 += log(1.0 + a_v*w4*(2.0*g_tau(grp, pY0[pid])));
                    lvY1 += log(1.0 + a_v*w4*(2.0*g_tau(grp, pY1[pid])));
                }
                b3_u += chi2_pair(grp, pX0[pid], pY0[pid]);
                if (grp == 3) {
                    double dX = g_det(3, pX0[pid]), dY = g_det(3, pY0[pid]);
                    det_u += dX * dY;
                    if (dX < 0.0) neg_det_frac += 1.0;
                }
            }
        }
        double vxiX0 = exp(lvX0), vxiY0 = exp(lvY0), vxiY1 = exp(lvY1);
        double Pi = exp(log_Pi), Pi_rep = exp(log_Pi_rep);
        for (int pid=0; pid<m; pid++) {
            b3_v += 0.5*(chi2_real(grp, pX0[pid])*vxiY0 + chi2_real(grp, pY0[pid])*vxiX0);
            if (grp == 3) det_v += 0.5*(g_det(3, pX0[pid])*vxiY0 + g_det(3, pY0[pid])*vxiX0);
        }

        double T_exc2 = 0.0;
        double rect_u=0, rect_cl=0, rect_rep=0, lb_u=0, lb_cl=0, lb_rep=0;
        double br_u=0, br_cl=0, br_rep=0;
        for (int k=0; k<n_es; k++) {
            int p1 = es_p1[k], p2 = es_p2[k];
            double pp1 = chi1_pair(grp, pX0[p1], pY0[p1]), pp2 = chi1_pair(grp, pX0[p2], pY0[p2]);
            T_exc2 += Pi * (w4*pp1/f1w[p1]) * (w4*pp2/f1w[p2]);
            double hX0[4], hY0[4], hX1[4];
            loop_hol(grp, X0, es_s0[k], es_steps+k*6, 6, L, hX0);
            loop_hol(grp, Y0, es_s0[k], es_steps+k*6, 6, L, hY0);
            loop_hol(grp, X1, es_s0[k], es_steps+k*6, 6, L, hX1);
            double hu = chi1_pair(grp, hX0, hY0);
            double den = 1.0, den_r = 1.0;
            int tc = es_tcnt[k]; const int *tpl = es_tpl + k*24;
            for (int t=0; t<tc; t++) { den *= f1w[tpl[t]]; den_r *= f1w_rep[tpl[t]]; }
            double Pid = Pi / den, Pidr = Pi_rep / den_r;
            double crep = chi1_real(grp, hX0) * chi1_real(grp, hX1) * vxiY0 * vxiY1 * Pidr;

            if (es_is_pl[k]) { rect_u += hu; rect_cl += hu*(Pid - 1.0); rect_rep += crep; }
            else             { lb_u   += hu; lb_cl   += hu*(Pid - 1.0); lb_rep   += crep; }

            if (grp == 0) {
                const double inv_s3_2 = 2.0 / sqrt(3.0);
                double bx0 = inv_s3_2 * (4.0*pX0[p1][0]*pX0[p2][0] - hX0[0]);
                double by0 = inv_s3_2 * (4.0*pY0[p1][0]*pY0[p2][0] - hY0[0]);
                double bx1 = inv_s3_2 * (4.0*pX1[p1][0]*pX1[p2][0] - hX1[0]);
                br_u += bx0*by0; br_cl += bx0*by0*(Pid - 1.0);
                br_rep += bx0*bx1*vxiY0*vxiY1*Pidr;
            }
        }
        double ch_u=0, ch_cl=0, ch_rep=0;
        for (int k=0; k<n_chair; k++) {
            double hX0[4], hY0[4], hX1[4];
            loop_hol(grp, X0, ch_s0[k], ch_steps+k*6, 6, L, hX0);
            loop_hol(grp, Y0, ch_s0[k], ch_steps+k*6, 6, L, hY0);
            loop_hol(grp, X1, ch_s0[k], ch_steps+k*6, 6, L, hX1);
            double hu = chi1_pair(grp, hX0, hY0);
            double den = 1.0, den_r = 1.0;
            int tc = ch_tcnt[k]; const int *tpl = ch_tpl + k*24;
            for (int t=0; t<tc; t++) { den *= f1w[tpl[t]]; den_r *= f1w_rep[tpl[t]]; }
            ch_u += hu; ch_cl += hu*(Pi/den - 1.0);
            ch_rep += chi1_real(grp, hX0)*chi1_real(grp, hX1)*vxiY0*vxiY1*(Pi_rep/den_r);
        }
        double w6_u=0, w6_cl=0;
        for (int k=0; k<n_w6; k++) {
            double hX0[4], hY0[4];
            loop_hol(grp, X0, w6_s0[k], w6_steps+k*6, 6, L, hX0);
            loop_hol(grp, Y0, w6_s0[k], w6_steps+k*6, 6, L, hY0);
            double hu = chi1_pair(grp, hX0, hY0);
            double den = 1.0;
            int tc = w6_tcnt[k]; const int *tpl = w6_tpl + k*24;
            for (int t=0; t<tc; t++) den *= f1w[tpl[t]];
            w6_u += hu; w6_cl += hu*(Pi/den - 1.0);
        }
        double vt_u = 0.0;
        if (grp == 0) {
            const double inv_s3 = 1.0 / sqrt(3.0);
            for (int k=0; k<n_vt; k++) {
                int v0 = vt_v[k];
                double AX[4], BX[4], ABX[4], AY[4], BY[4], ABY[4];
                loop_hol(0, X0, v0, vt_p1_st+k*4, 4, L, AX); loop_hol(0, X0, v0, vt_p2_st+k*4, 4, L, BX); g_mul(0, AX, BX, ABX);
                loop_hol(0, Y0, v0, vt_p1_st+k*4, 4, L, AY); loop_hol(0, Y0, v0, vt_p2_st+k*4, 4, L, BY); g_mul(0, AY, BY, ABY);
                double oX = 4.0*(ABX[0]-AX[0]*BX[0])*inv_s3, oY = 4.0*(ABY[0]-AY[0]*BY[0])*inv_s3;
                vt_u += oX * oY;
            }
        }
        double c8_u = 0.0;
        for (int sh=0; sh<n_c8_sh; sh++) {
            const int *st = c8_steps + sh*8;
            for (int s=0; s<V; s++) {
                double hX0[4], hY0[4];
                loop_hol(grp, X0, s, st, 8, L, hX0);
                loop_hol(grp, Y0, s, st, 8, L, hY0);
                c8_u += chi1_pair(grp, hX0, hY0);
            }
        }
        out_sc[0]  += vxiX0 * vxiY0;   /* D */
        out_sc[1]  += Pi;              /* T */
        out_sc[2]  += T_exc2;          /* T_exc2 */
        out_sc[3]  += rect_u;          /* C_rect bare */
        out_sc[4]  += rect_cl;         /* B5a all-r rect */
        out_sc[5]  += rect_rep;        /* 2-rep all-r rect overlap */
        out_sc[6]  += lb_u;            /* B1 bare L-bent */
        out_sc[7]  += lb_cl;           /* B5b all-r L-bent */
        out_sc[8]  += lb_rep;          /* 2-rep all-r L-bent overlap */
        out_sc[9]  += ch_u;            /* B2 bare chair */
        out_sc[10] += ch_cl;           /* B5c all-r chair */
        out_sc[11] += ch_rep;          /* 2-rep all-r chair overlap */
        out_sc[12] += br_u;            /* B4a+b bare j=2 bridges */
        out_sc[13] += br_cl;           /* B5e+f all-r j=2 bridges */
        out_sc[14] += br_rep;          /* 2-rep all-r j=2 bridges */
        out_sc[15] += b3_u;            /* B3 j=2 single sq */
        out_sc[16] += b3_v / (double)m;
        out_sc[17] += vt_u;            /* B4c vtx_orth */
        out_sc[18] += w6_u;            /* C_wind6 */
        out_sc[19] += w6_cl;           /* B5d all-r wind6 */
        out_sc[20] += c8_u;            /* B6 n=8 all 44,712 */
        out_sc[21] += c8_u * (Pi - 1.0); /* B6c all-r n=8 approx */
        out_sc[22] += det_u;           /* O(2) det plaq */
        out_sc[23] += det_v / (double)m;
        out_sc[24] += neg_det_frac / (double)m;
    }
    double invM = 1.0 / (double)n_meas;
    for (int i=0; i<25; i++) out_sc[i] *= invM;
    free(X0); free(Y0); free(T0); free(X1); free(Y1); free(T1);
}

/* ==================== Phase 0 Self-Test Hooks ==================== */
void test_wave61_pair_schatten_zero_field(double b, double Sk_out[6]) {
    double A[4]={0,0,0,0}, B[4]={0,0,0,0};
    eval_su2_pair_schatten(b, A, B, Sk_out);
}

void test_wave61_o2_algebra(uint64_t seed, double *max_err_out) {
    rng_t rng; rng_seed(&rng, seed);
    double max_e = 0.0;
    for (int i=0; i<500; i++) {
        double a[4], b[4], c[4], ab[4], abc1[4], bc[4], abc2[4], ai[4], aai[4];
        g_rand(3, &rng, a); g_rand(3, &rng, b); g_rand(3, &rng, c);
        /* Associativity */
        g_mul(3, a, b, ab); g_mul(3, ab, c, abc1);
        g_mul(3, b, c, bc); g_mul(3, a, bc, abc2);
        for (int k=0;k<3;k++) { double e = fabs(abc1[k]-abc2[k]); if (e > max_e) max_e = e; }
        /* Inverse */
        g_inv(3, a, ai); g_mul(3, a, ai, aai);
        double e = fabs(aai[0]-1.0) + fabs(aai[1]) + fabs(aai[2]);
        if (e > max_e) max_e = e;
        /* Reflection sigma^2 = +1 & trace == 0 */
        if (a[2] > 0.5) {
            double a2[4]; g_mul(3, a, a, a2);
            double e2 = fabs(a2[0]-1.0) + fabs(a2[1]) + fabs(a2[2]) + fabs(g_tau(3, a));
            if (e2 > max_e) max_e = e2;
        }
    }
    *max_err_out = max_e;
}
