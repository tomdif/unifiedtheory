/*
 * _wave45_seam_poisson_kernel.c
 *
 * Wave 45 Part 2 — Exp A: Direct 4D Numerical Test of OpenAI #100
 * (WILSON_SEAM_POISSON.md) Local Trial-Function Variational Functional I(h)
 * under BOTH Single-Link Heat-Bath (J = 3) AND Weighted Scalar Diffusion (J = 3b)
 * across 4D SU(2), KT-1 U(1), and KT-2 TRUE O(2) = U(1) rtimes Z_2.
 *
 * High-speed unified 4-component linearity architecture:
 *   - For each link ep and each neighbor e in plaq_nb[ep] U loop_only[ep],
 *     extracts exact linear maps K_e(U'_{ep}) = K_base + dK * U'_{ep} and
 *     B_e[al](U'_{ep}) = B_base[al] + dB[al] * U'_{ep} ONCE using ONLY shared
 *     incidences, then evaluates BOTH Diffusion u_diff AND Heat-Bath u_hb with
 *     ZERO extra loop traversals and 1e-10 3-piece Chebyshev u2(r).
 *
 * Strictly inside mass_gap_swarm_20261221/route_f_formal_comp/.
 * Compile: cc -O3 -march=native -shared -fPIC -Wall -Wextra -Werror \
 *          -o _wave45_seam_poisson_kernel.so _wave45_seam_poisson_kernel.c -lm
 */

#include <math.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

#define N_BASIS 8
#define MAX_DEP_LINKS 160
#define MAX_PLAQ_NB 18

/* =========================================================================
 * RNG: xoshiro256**
 * ========================================================================= */
typedef struct { uint64_t s[4]; } rng_t;

static inline uint64_t rotl64(uint64_t x, int k) {
    return (x << k) | (x >> (64 - k));
}

static inline uint64_t splitmix64(uint64_t *x) {
    uint64_t z = (*x += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

static void rng_seed(rng_t *r, uint64_t seed) {
    uint64_t x = seed;
    for (int i = 0; i < 4; i++) r->s[i] = splitmix64(&x);
}

static inline uint64_t rng_u64(rng_t *r) {
    uint64_t res = rotl64(r->s[1] * 5ULL, 7) * 9ULL;
    uint64_t t = r->s[1] << 17;
    r->s[2] ^= r->s[0];
    r->s[3] ^= r->s[1];
    r->s[1] ^= r->s[2];
    r->s[0] ^= r->s[3];
    r->s[2] ^= t;
    r->s[3] = rotl64(r->s[3], 45);
    return res;
}

static inline double rng_u01(rng_t *r) {
    return (rng_u64(r) >> 11) * (1.0 / 9007199254740992.0);
}

static inline double rng_u01_open(rng_t *r) {
    double u = rng_u01(r);
    return (u < 1e-16) ? 1e-16 : ((u > 1.0 - 1e-16) ? (1.0 - 1e-16) : u);
}

/* =========================================================================
 * High-precision Bessel functions + 1e-10 fast Chebyshev u2(r)/r
 * ========================================================================= */
static void bessel_i012_scaled(double x, double *i0s, double *i1s, double *i2s) {
    if (x < 0.0) x = -x;
    if (x < 15.0) {
        double half = 0.5 * x;
        double h2 = half * half;
        double t0 = 1.0, s0 = 1.0;
        double t1 = half, s1 = half;
        double t2 = 0.5 * h2, s2 = 0.5 * h2;
        for (int k = 1; k <= 60; k++) {
            double dk = (double)k;
            t0 *= h2 / (dk * dk);
            t1 *= h2 / (dk * (dk + 1.0));
            t2 *= h2 / (dk * (dk + 2.0));
            s0 += t0;
            s1 += t1;
            s2 += t2;
            if (t0 < 1e-17 * s0 && t1 < 1e-17 * (s1 + 1e-30) && t2 < 1e-17 * (s2 + 1e-30))
                break;
        }
        double emx = exp(-x);
        *i0s = s0 * emx;
        *i1s = s1 * emx;
        *i2s = s2 * emx;
    } else {
        double inv = 1.0 / (8.0 * x);
        double pref = 1.0 / sqrt(2.0 * M_PI * x);
        double nus[3] = {0.0, 1.0, 2.0};
        double vals[3];
        for (int j = 0; j < 3; j++) {
            double mu = 4.0 * nus[j] * nus[j];
            double term = 1.0, sum = 1.0;
            for (int k = 1; k <= 20; k++) {
                double odd = (double)(2 * k - 1);
                double next = term * (-(mu - odd * odd) * inv / (double)k);
                if (fabs(next) > fabs(term) && k > 4) break;
                term = next;
                sum += term;
                if (fabs(term) < 1e-17 * fabs(sum)) break;
            }
            vals[j] = pref * sum;
        }
        *i0s = vals[0];
        *i1s = vals[1];
        *i2s = vals[2];
    }
}

static inline double bessel_u0(double r) {
    if (r < 1e-6) {
        double r2 = r * r;
        return 0.5 * r * (1.0 - r2 / 8.0 + r2 * r2 / 48.0);
    }
    double i0, i1, i2;
    bessel_i012_scaled(r, &i0, &i1, &i2);
    return i1 / i0;
}

/* Fast 3-piece Chebyshev for u2(r)/r (max err <= 1e-10 over all r >= 0, zero exp!) */
static const double U2_C1[15] = {
     2.00372668116203440e-01, -4.15383701256084731e-02,  6.66659334316673565e-03,
    -1.16645016075528417e-03,  2.09505411748083133e-04, -3.79710256220249344e-05,
     6.90469934971359329e-06, -1.25711737539285328e-06,  2.28987453713566720e-07,
    -4.17182369832382068e-08,  7.60099241881029286e-09, -1.38492351487687381e-09,
     2.52331401941980638e-10, -4.59271864693332590e-11,  8.09972709346148845e-12
};
static const double U2_C2[13] = {
     7.76132523553054954e-01,  9.41511343683750085e-02, -1.92984231444614691e-02,
     3.79989288204618135e-03, -7.01957427250628229e-04,  1.16784296168004020e-04,
    -1.60318139258655889e-05,  1.31666589477898188e-06,  1.46318427597369180e-07,
    -1.01491387854120793e-07,  2.94028290157738582e-08, -6.16064019693001594e-09,
     9.68669848879921639e-10
};
static const double U2_C3[11] = {
     9.26539551223040547e-01, -7.29232240774603524e-02,  5.52449149087406478e-04,
     1.58381423596130232e-05,  6.50073262490938944e-07,  3.96068842242501609e-08,
     3.64089765934536019e-09,  4.81151184452140231e-10,  7.63776928637891298e-11,
     9.92838005580244923e-12, -1.87979478133538276e-13
};

static inline double eval_cheb(const double *c, int n, double x) {
    double b1 = 0.0, b2 = 0.0, x2 = 2.0 * x;
    for (int j = n - 1; j >= 1; j--) {
        double b0 = x2 * b1 - b2 + c[j];
        b2 = b1; b1 = b0;
    }
    return x * b1 - b2 + c[0];
}

/* Returns u2(r)/r cleanly even at r=0 (value = 0.25) */
static inline double bessel_u2_over_r_fast(double r2) {
    if (r2 <= 16.0) {
        return eval_cheb(U2_C1, 15, r2 * 0.125 - 1.0);
    }
    double r = sqrt(r2);
    if (r <= 10.0) {
        return eval_cheb(U2_C2, 13, (r - 7.0) * (1.0 / 3.0)) / r;
    }
    return eval_cheb(U2_C3, 11, 20.0 / r - 1.0) / r;
}

static inline double bessel_u2(double r) {
    return r * bessel_u2_over_r_fast(r * r);
}

/* =========================================================================
 * Unified 4-component group algebra G4
 * ========================================================================= */
typedef struct { double w, x, y, z; } G4;

static inline G4 g_zero(void) { G4 r = {0.0, 0.0, 0.0, 0.0}; return r; }
static inline G4 g_id(void)   { G4 r = {1.0, 0.0, 0.0, 0.0}; return r; }

static inline G4 g_add(G4 a, G4 b) {
    G4 r = {a.w + b.w, a.x + b.x, a.y + b.y, a.z + b.z};
    return r;
}

static inline G4 g_sub(G4 a, G4 b) {
    G4 r = {a.w - b.w, a.x - b.x, a.y - b.y, a.z - b.z};
    return r;
}

static inline G4 g_scale(double c, G4 a) {
    G4 r = {c * a.w, c * a.x, c * a.y, c * a.z};
    return r;
}

static inline double g_dot(G4 a, G4 b) {
    return a.w * b.w + a.x * b.x + a.y * b.y + a.z * b.z;
}

static inline G4 g_conj(int grp, G4 a) {
    if (grp == 0) {
        G4 r = {a.w, -a.x, -a.y, -a.z};
        return r;
    } else if (grp == 1) {
        G4 r = {a.w, -a.x, 0.0, 0.0};
        return r;
    } else {
        G4 r = {a.w, -a.x, a.y, a.z};
        return r;
    }
}

static inline G4 g_mul(int grp, G4 a, G4 b) {
    if (grp == 0) {
        G4 r = {
            a.w * b.w - a.x * b.x - a.y * b.y - a.z * b.z,
            a.w * b.x + a.x * b.w + a.y * b.z - a.z * b.y,
            a.w * b.y - a.x * b.z + a.y * b.w + a.z * b.x,
            a.w * b.z + a.x * b.y - a.y * b.x + a.z * b.w
        };
        return r;
    } else if (grp == 1) {
        G4 r = {a.w * b.w - a.x * b.x, a.x * b.w + a.w * b.x, 0.0, 0.0};
        return r;
    } else {
        G4 r = {
            (a.w * b.w - a.x * b.x) + (a.y * b.y + a.z * b.z),
            (a.x * b.w + a.w * b.x) + (a.y * b.z - a.z * b.y),
            (a.w * b.y + a.x * b.z) + (a.y * b.w - a.z * b.x),
            (a.w * b.z - a.x * b.y) + (a.z * b.w + a.y * b.x)
        };
        return r;
    }
}

static inline G4 g_dir(int grp, G4 a, int dir) {
    return (dir > 0) ? a : g_conj(grp, a);
}

static inline G4 g_cond_mean(int grp, G4 K) {
    if (grp == 0) {
        double r2 = K.w * K.w + K.x * K.x + K.y * K.y + K.z * K.z;
        double f = bessel_u2_over_r_fast(r2);
        return g_scale(f, K);
    } else if (grp == 1) {
        double r = hypot(K.w, K.x);
        if (r < 1e-14) return g_zero();
        double f = bessel_u0(r) / r;
        G4 res = {f * K.w, f * K.x, 0.0, 0.0};
        return res;
    } else {
        double r0 = hypot(K.w, K.x);
        double r1 = hypot(K.y, K.z);
        double i0_0, i1_0, i2_0, i0_1, i1_1, i2_1;
        bessel_i012_scaled(r0, &i0_0, &i1_0, &i2_0);
        bessel_i012_scaled(r1, &i0_1, &i1_1, &i2_1);
        double rm = (r0 > r1) ? r0 : r1;
        double z0 = i0_0 * exp(r0 - rm);
        double z1 = i0_1 * exp(r1 - rm);
        double p0 = z0 / (z0 + z1);
        double p1 = 1.0 - p0;
        double f0 = (r0 > 1e-14) ? (p0 * (i1_0 / i0_0) / r0) : 0.0;
        double f1 = (r1 > 1e-14) ? (p1 * (i1_1 / i0_1) / r1) : 0.0;
        G4 res = {f0 * K.w, f0 * K.x, f1 * K.y, f1 * K.z};
        return res;
    }
}

static inline void g_tangent_basis(int grp, G4 U, G4 E[3], int *d_out) {
    if (grp == 0) {
        *d_out = 3;
        E[0] = (G4){-U.x,  U.w, -U.z,  U.y};
        E[1] = (G4){-U.y,  U.z,  U.w, -U.x};
        E[2] = (G4){-U.z, -U.y,  U.x,  U.w};
    } else if (grp == 1) {
        *d_out = 1;
        E[0] = (G4){-U.x, U.w, 0.0, 0.0};
    } else {
        *d_out = 1;
        E[0] = (G4){-U.x, U.w, -U.z, U.y};
    }
}

static inline G4 g_perturb(int grp, G4 U, int a, double eps) {
    double c = cos(eps), s = sin(eps);
    if (grp == 0) {
        G4 g = {c, (a == 0) ? s : 0.0, (a == 1) ? s : 0.0, (a == 2) ? s : 0.0};
        return g_mul(0, g, U);
    } else if (grp == 1) {
        G4 res = {c * U.w - s * U.x, s * U.w + c * U.x, 0.0, 0.0};
        return res;
    } else {
        G4 res = {
            c * U.w - s * U.x, s * U.w + c * U.x,
            c * U.y - s * U.z, s * U.y + c * U.z
        };
        return res;
    }
}

/* =========================================================================
 * Exact Single-Link Heat-Bath Samplers + Over-Relaxation
 * ========================================================================= */
static G4 su2_sample_haar(rng_t *rng) {
    double u1, u2, s1, u3, u4, s2;
    do { u1 = 2.0 * rng_u01(rng) - 1.0; u2 = 2.0 * rng_u01(rng) - 1.0; s1 = u1*u1 + u2*u2; } while (s1 >= 1.0 || s1 == 0.0);
    do { u3 = 2.0 * rng_u01(rng) - 1.0; u4 = 2.0 * rng_u01(rng) - 1.0; s2 = u3*u3 + u4*u4; } while (s2 >= 1.0 || s2 == 0.0);
    double fac = sqrt((1.0 - s1) / s2);
    G4 q = {u1, u2, u3 * fac, u4 * fac};
    return q;
}

static G4 su2_sample_hb(rng_t *rng, G4 K) {
    double r = sqrt(K.w * K.w + K.x * K.x + K.y * K.y + K.z * K.z);
    if (r < 1e-12) return su2_sample_haar(rng);
    G4 Khat = g_scale(1.0 / r, K);
    double x0;
    if (r >= 0.8) {
        double lambda;
        for (;;) {
            double r1 = rng_u01_open(rng);
            double r2 = rng_u01_open(rng);
            double r3 = rng_u01_open(rng);
            double r4 = rng_u01(rng);
            double c2 = cos(2.0 * M_PI * r2);
            lambda = -(log(r1) + c2 * c2 * log(r3)) / (2.0 * r);
            if (lambda > 1.0) continue;
            if (r4 * r4 <= 1.0 - lambda) break;
        }
        x0 = 1.0 - 2.0 * lambda;
    } else {
        double em2r = exp(-2.0 * r);
        for (;;) {
            double u1 = rng_u01(rng);
            double u2 = rng_u01(rng);
            double z = 1.0 - u1 * (1.0 - em2r);
            x0 = 1.0 + log(z) / r;
            if (x0 < -1.0) x0 = -1.0;
            if (x0 > 1.0) x0 = 1.0;
            if (u2 * u2 <= 1.0 - x0 * x0) break;
        }
    }
    double rad = sqrt(fmax(0.0, 1.0 - x0 * x0));
    double phi = 2.0 * M_PI * rng_u01(rng);
    double costh = 2.0 * rng_u01(rng) - 1.0;
    double sinth = sqrt(fmax(0.0, 1.0 - costh * costh));
    G4 V = {x0, rad * sinth * cos(phi), rad * sinth * sin(phi), rad * costh};
    G4 U = g_mul(0, V, Khat);
    double n = sqrt(g_dot(U, U));
    return g_scale(1.0 / n, U);
}

static double sample_vonmises(rng_t *rng, double kappa) {
    if (kappa < 1e-8) return 2.0 * M_PI * rng_u01(rng) - M_PI;
    double tau = 1.0 + sqrt(1.0 + 4.0 * kappa * kappa);
    double rho = (tau - sqrt(2.0 * tau)) / (2.0 * kappa);
    double r = (1.0 + rho * rho) / (2.0 * rho);
    for (;;) {
        double u1 = rng_u01(rng);
        double u2 = rng_u01_open(rng);
        double u3 = rng_u01(rng);
        double z = cos(M_PI * u1);
        double f = (1.0 + r * z) / (r + z);
        double c = kappa * (r - f);
        if (c * (2.0 - c) - u2 > 0.0 || log(c / u2) + 1.0 - c >= 0.0) {
            if (f > 1.0) f = 1.0;
            if (f < -1.0) f = -1.0;
            double th = acos(f);
            return (u3 > 0.5) ? th : -th;
        }
    }
}

static G4 g_sample_hb(int grp, rng_t *rng, G4 K) {
    if (grp == 0) {
        return su2_sample_hb(rng, K);
    } else if (grp == 1) {
        double r = hypot(K.w, K.x);
        double phi = (r > 1e-14) ? atan2(K.x, K.w) : 0.0;
        double th = phi + sample_vonmises(rng, r);
        G4 res = {cos(th), sin(th), 0.0, 0.0};
        return res;
    } else {
        double r0 = hypot(K.w, K.x);
        double r1 = hypot(K.y, K.z);
        double i0_0, i1_0, i2_0, i0_1, i1_1, i2_1;
        bessel_i012_scaled(r0, &i0_0, &i1_0, &i2_0);
        bessel_i012_scaled(r1, &i0_1, &i1_1, &i2_1);
        double rm = (r0 > r1) ? r0 : r1;
        double z0 = i0_0 * exp(r0 - rm);
        double z1 = i0_1 * exp(r1 - rm);
        double p0 = z0 / (z0 + z1);
        if (rng_u01(rng) < p0) {
            double phi = (r0 > 1e-14) ? atan2(K.x, K.w) : 0.0;
            double th = phi + sample_vonmises(rng, r0);
            G4 res = {cos(th), sin(th), 0.0, 0.0};
            return res;
        } else {
            double phi = (r1 > 1e-14) ? atan2(K.z, K.y) : 0.0;
            double th = phi + sample_vonmises(rng, r1);
            G4 res = {0.0, 0.0, cos(th), sin(th)};
            return res;
        }
    }
}

static G4 g_overrelax(int grp, G4 U, G4 K) {
    if (grp == 0) {
        double r2 = g_dot(K, K);
        if (r2 < 1e-24) return U;
        double c = 2.0 * g_dot(U, K) / r2;
        G4 R = g_sub(g_scale(c, K), U);
        double n = sqrt(g_dot(R, R));
        return g_scale(1.0 / n, R);
    } else if (grp == 1) {
        double r2 = K.w * K.w + K.x * K.x;
        if (r2 < 1e-24) return U;
        double c = 2.0 * (U.w * K.w + U.x * K.x) / r2;
        G4 R = {c * K.w - U.w, c * K.x - U.x, 0.0, 0.0};
        double n = hypot(R.w, R.x);
        R.w /= n; R.x /= n;
        return R;
    } else {
        if (U.w * U.w + U.x * U.x > 0.5) {
            double r2 = K.w * K.w + K.x * K.x;
            if (r2 < 1e-24) return U;
            double c = 2.0 * (U.w * K.w + U.x * K.x) / r2;
            G4 R = {c * K.w - U.w, c * K.x - U.x, 0.0, 0.0};
            double n = hypot(R.w, R.x);
            R.w /= n; R.x /= n;
            return R;
        } else {
            double r2 = K.y * K.y + K.z * K.z;
            if (r2 < 1e-24) return U;
            double c = 2.0 * (U.y * K.y + U.z * K.z) / r2;
            G4 R = {0.0, 0.0, c * K.y - U.y, c * K.z - U.z};
            double n = hypot(R.y, R.z);
            R.y /= n; R.z /= n;
            return R;
        }
    }
}

/* =========================================================================
 * Quadrature Constants for Deterministic Exact P_{e'} g_alpha^HB
 * 10-pt GL on theta (3e-5) x 14-pt degree-5 Lebedev S^2 = 140 nodes
 * ========================================================================= */
static const double GL10_X[10] = {
    -9.73906528517171720e-01, -8.65063366688984511e-01, -6.79409568299024406e-01,
    -4.33395394129247191e-01, -1.48874338981631211e-01,  1.48874338981631211e-01,
     4.33395394129247191e-01,  6.79409568299024406e-01,  8.65063366688984511e-01,
     9.73906528517171720e-01
};
static const double GL10_W[10] = {
     6.66713443086881376e-02,  1.49451349150580593e-01,  2.19086362515982044e-01,
     2.69266719309996355e-01,  2.95524224714752870e-01,  2.95524224714752870e-01,
     2.69266719309996355e-01,  2.19086362515982044e-01,  1.49451349150580593e-01,
     6.66713443086881376e-02
};

static const double S2_N[14][3] = {
    { 1.0,  0.0,  0.0}, {-1.0,  0.0,  0.0},
    { 0.0,  1.0,  0.0}, { 0.0, -1.0,  0.0},
    { 0.0,  0.0,  1.0}, { 0.0,  0.0, -1.0},
    { 0.57735026918962576,  0.57735026918962576,  0.57735026918962576},
    { 0.57735026918962576,  0.57735026918962576, -0.57735026918962576},
    { 0.57735026918962576, -0.57735026918962576,  0.57735026918962576},
    { 0.57735026918962576, -0.57735026918962576, -0.57735026918962576},
    {-0.57735026918962576,  0.57735026918962576,  0.57735026918962576},
    {-0.57735026918962576,  0.57735026918962576, -0.57735026918962576},
    {-0.57735026918962576, -0.57735026918962576,  0.57735026918962576},
    {-0.57735026918962576, -0.57735026918962576, -0.57735026918962576}
};
static const double S2_W[14] = {
    1.0/15.0, 1.0/15.0, 1.0/15.0, 1.0/15.0, 1.0/15.0, 1.0/15.0,
    3.0/40.0, 3.0/40.0, 3.0/40.0, 3.0/40.0, 3.0/40.0, 3.0/40.0, 3.0/40.0, 3.0/40.0
};

/* =========================================================================
 * Lattice & Basis-Loop Topology
 * ========================================================================= */
typedef struct {
    int alpha;
    int len;
    int e[6];
    int dir[6];
} Loop;

typedef struct {
    int e[4];
    int dir[4];
    int is_seam;
} Plaq;

typedef struct {
    int id;
    int pos;
} Inc;

typedef struct {
    int Nt, Ls, Lh, V3, V4, E4;
    int n_plaqs;
    Plaq *plaqs;
    Inc *link_plaqs;

    int n_loops;
    Loop *loops;
    int *link_loop_off;
    Inc *link_loops;

    int *plaq_nb_off;
    int *plaq_nb;
    int *loop_only_off;
    int *loop_only;
    int *dep_off;
    int *dep;
    int *link_active;

    int *pnb_shared_plaq;
    int *pnb_shared_plaq_pos;
    int *pnb_sloop_off;
    Inc *pnb_sloops;

    int *lo_sloop_off;
    Inc *lo_sloops;
} Lattice;

static inline int site_idx(int Nt, int Ls, int t, int x, int y, int z) {
    t = (t % Nt + Nt) % Nt;
    x = (x % Ls + Ls) % Ls;
    y = (y % Ls + Ls) % Ls;
    z = (z % Ls + Ls) % Ls;
    return ((t * Ls + x) * Ls + y) * Ls + z;
}

static inline int link_step(int Nt, int Ls, int t, int x, int y, int z, int mu, int sgn,
                            int *nt, int *nx, int *ny, int *nz, int *dir_out) {
    int c[4] = {t, x, y, z};
    int L[4] = {Nt, Ls, Ls, Ls};
    int e;
    if (sgn > 0) {
        int s = site_idx(Nt, Ls, c[0], c[1], c[2], c[3]);
        e = 4 * s + mu;
        *dir_out = +1;
        c[mu] = (c[mu] + 1) % L[mu];
    } else {
        c[mu] = (c[mu] - 1 + L[mu]) % L[mu];
        int s = site_idx(Nt, Ls, c[0], c[1], c[2], c[3]);
        e = 4 * s + mu;
        *dir_out = -1;
    }
    *nt = c[0]; *nx = c[1]; *ny = c[2]; *nz = c[3];
    return e;
}

static void add_loop_steps(Loop *arr, int *cnt, int Nt, int Ls, int alpha,
                           int t0, int x0, int y0, int z0,
                           int len, const int *mus, const int *sgns) {
    Loop lp;
    lp.alpha = alpha;
    lp.len = len;
    int t = (t0 % Nt + Nt) % Nt, x = (x0 % Ls + Ls) % Ls, y = (y0 % Ls + Ls) % Ls, z = (z0 % Ls + Ls) % Ls;
    int st = t, sx = x, sy = y, sz = z;
    for (int i = 0; i < len; i++)
        lp.e[i] = link_step(Nt, Ls, t, x, y, z, mus[i], sgns[i], &t, &x, &y, &z, &lp.dir[i]);
    if (t != st || x != sx || y != sy || z != sz) abort();
    for (int i = 0; i < len; i++)
        for (int j = i + 1; j < len; j++)
            if (lp.e[i] == lp.e[j]) abort();
    arr[(*cnt)++] = lp;
}

static Lattice *lattice_create(int Nt, int Ls) {
    Lattice *lat = (Lattice *)calloc(1, sizeof(Lattice));
    lat->Nt = Nt; lat->Ls = Ls; lat->Lh = Nt / 2;
    lat->V3 = Ls * Ls * Ls;
    lat->V4 = Nt * lat->V3;
    lat->E4 = 4 * lat->V4;

    lat->n_plaqs = 6 * lat->V4;
    lat->plaqs = (Plaq *)calloc((size_t)lat->n_plaqs, sizeof(Plaq));
    lat->link_plaqs = (Inc *)calloc((size_t)lat->E4 * 6, sizeof(Inc));
    int *lp_cnt = (int *)calloc((size_t)lat->E4, sizeof(int));

    int pid = 0;
    for (int t = 0; t < Nt; t++)
    for (int x = 0; x < Ls; x++)
    for (int y = 0; y < Ls; y++)
    for (int z = 0; z < Ls; z++) {
        for (int mu = 0; mu < 4; mu++)
        for (int nu = mu + 1; nu < 4; nu++) {
            Plaq *p = &lat->plaqs[pid];
            int ct = t, cx = x, cy = y, cz = z;
            int mus[4] = {mu, nu, mu, nu};
            int sgns[4] = {+1, +1, -1, -1};
            for (int k = 0; k < 4; k++) {
                p->e[k] = link_step(Nt, Ls, ct, cx, cy, cz, mus[k], sgns[k], &ct, &cx, &cy, &cz, &p->dir[k]);
                int e = p->e[k];
                int c = lp_cnt[e]++;
                lat->link_plaqs[6 * e + c].id = pid;
                lat->link_plaqs[6 * e + c].pos = k;
            }
            p->is_seam = (mu == 0 && (t == lat->Lh - 1 || t == Nt - 1)) ? 1 : 0;
            pid++;
        }
    }
    free(lp_cnt);

    int max_loops = 200 * lat->V3;
    lat->loops = (Loop *)calloc((size_t)max_loops, sizeof(Loop));
    int nl = 0;
    int seam_ts[2] = {lat->Lh - 1, Nt - 1};
    int adj_sp_ts[4] = {0, lat->Lh - 1, lat->Lh, Nt - 1};
    int bulk1_tp_ts[4] = {0, lat->Lh - 2, lat->Lh, Nt - 2};
    int rect2_ts[4] = {lat->Lh - 2, lat->Lh - 1, Nt - 2, Nt - 1};

    for (int x = 0; x < Ls; x++)
    for (int y = 0; y < Ls; y++)
    for (int z = 0; z < Ls; z++) {
        for (int si = 0; si < 2; si++) {
            int t = seam_ts[si];
            for (int j = 1; j <= 3; j++) {
                int mus[4] = {0, j, 0, j}, sgns[4] = {+1, +1, -1, -1};
                add_loop_steps(lat->loops, &nl, Nt, Ls, 0, t, x, y, z, 4, mus, sgns);
            }
        }
        for (int ti = 0; ti < 4; ti++) {
            int t = adj_sp_ts[ti];
            for (int j = 1; j <= 3; j++)
            for (int k = j + 1; k <= 3; k++) {
                int mus[4] = {j, k, j, k}, sgns[4] = {+1, +1, -1, -1};
                add_loop_steps(lat->loops, &nl, Nt, Ls, 1, t, x, y, z, 4, mus, sgns);
            }
        }
        for (int ti = 0; ti < 4; ti++) {
            int t = bulk1_tp_ts[ti];
            for (int j = 1; j <= 3; j++) {
                int mus[4] = {0, j, 0, j}, sgns[4] = {+1, +1, -1, -1};
                add_loop_steps(lat->loops, &nl, Nt, Ls, 2, t, x, y, z, 4, mus, sgns);
            }
        }
        for (int si = 0; si < 2; si++) {
            int t = seam_ts[si];
            for (int j = 1; j <= 3; j++) {
                int mus[6] = {0, j, j, 0, j, j}, sgns[6] = {+1, +1, +1, -1, -1, -1};
                add_loop_steps(lat->loops, &nl, Nt, Ls, 3, t, x, y, z, 6, mus, sgns);
            }
        }
        for (int ti = 0; ti < 4; ti++) {
            int t = rect2_ts[ti];
            for (int j = 1; j <= 3; j++) {
                int mus[6] = {0, 0, j, 0, 0, j}, sgns[6] = {+1, +1, +1, -1, -1, -1};
                add_loop_steps(lat->loops, &nl, Nt, Ls, 4, t, x, y, z, 6, mus, sgns);
            }
        }
        for (int t = 0; t < Nt; t++) {
            if (t == 0 || t == lat->Lh - 1 || t == lat->Lh || t == Nt - 1) continue;
            for (int j = 1; j <= 3; j++)
            for (int k = j + 1; k <= 3; k++) {
                int mus[4] = {j, k, j, k}, sgns[4] = {+1, +1, -1, -1};
                add_loop_steps(lat->loops, &nl, Nt, Ls, 5, t, x, y, z, 4, mus, sgns);
            }
        }
        for (int si = 0; si < 2; si++) {
            int t = seam_ts[si];
            for (int j = 1; j <= 3; j++)
            for (int k = 1; k <= 3; k++) {
                if (k == j) continue;
                for (int ksgn = -1; ksgn <= 1; ksgn += 2) {
                    int mus_top[6]  = {0, k, j, k, 0, j}, sgns_top[6] = {+1, ksgn, +1, -ksgn, -1, -1};
                    add_loop_steps(lat->loops, &nl, Nt, Ls, 6, t, x, y, z, 6, mus_top, sgns_top);
                    int mus_bot[6]  = {0, j, 0, k, j, k}, sgns_bot[6] = {+1, +1, -1, ksgn, -1, -ksgn};
                    add_loop_steps(lat->loops, &nl, Nt, Ls, 6, t, x, y, z, 6, mus_bot, sgns_bot);
                }
            }
        }
        for (int ti = 0; ti < 4; ti++) {
            int t = adj_sp_ts[ti];
            for (int j = 1; j <= 3; j++)
            for (int k = 1; k <= 3; k++) {
                if (k == j) continue;
                int mus[6] = {j, k, k, j, k, k}, sgns[6] = {+1, +1, +1, -1, -1, -1};
                add_loop_steps(lat->loops, &nl, Nt, Ls, 7, t, x, y, z, 6, mus, sgns);
            }
        }
    }
    lat->n_loops = nl;

    int *ll_cnt = (int *)calloc((size_t)lat->E4, sizeof(int));
    for (int i = 0; i < nl; i++)
        for (int k = 0; k < lat->loops[i].len; k++)
            ll_cnt[lat->loops[i].e[k]]++;

    lat->link_loop_off = (int *)calloc((size_t)(lat->E4 + 1), sizeof(int));
    lat->link_active = (int *)calloc((size_t)lat->E4, sizeof(int));
    for (int e = 0; e < lat->E4; e++) {
        lat->link_loop_off[e + 1] = lat->link_loop_off[e] + ll_cnt[e];
        lat->link_active[e] = (ll_cnt[e] > 0) ? 1 : 0;
        ll_cnt[e] = 0;
    }
    lat->link_loops = (Inc *)calloc((size_t)lat->link_loop_off[lat->E4], sizeof(Inc));
    for (int i = 0; i < nl; i++) {
        for (int k = 0; k < lat->loops[i].len; k++) {
            int e = lat->loops[i].e[k];
            int idx = lat->link_loop_off[e] + ll_cnt[e]++;
            lat->link_loops[idx].id = i;
            lat->link_loops[idx].pos = k;
        }
    }
    free(ll_cnt);

    lat->plaq_nb_off   = (int *)calloc((size_t)(lat->E4 + 1), sizeof(int));
    lat->loop_only_off = (int *)calloc((size_t)(lat->E4 + 1), sizeof(int));
    lat->dep_off       = (int *)calloc((size_t)(lat->E4 + 1), sizeof(int));

    int *mark = (int *)calloc((size_t)lat->E4, sizeof(int));
    int *pnb_buf = (int *)malloc((size_t)lat->E4 * MAX_PLAQ_NB * sizeof(int));
    int *pnb_pid = (int *)malloc((size_t)lat->E4 * MAX_PLAQ_NB * sizeof(int));
    int *pnb_ppos = (int *)malloc((size_t)lat->E4 * MAX_PLAQ_NB * sizeof(int));
    int *lo_buf  = (int *)malloc((size_t)lat->E4 * MAX_DEP_LINKS * sizeof(int));
    int *dep_buf = (int *)malloc((size_t)lat->E4 * MAX_DEP_LINKS * sizeof(int));
    int tot_pnb = 0, tot_lo = 0, tot_dep = 0;

    for (int ep = 0; ep < lat->E4; ep++) {
        int local_pnb[32], local_pid[32], local_ppos[32], npnb = 0;
        int local_lo[256], nlo = 0;

        for (int ip = 0; ip < 6; ip++) {
            int pl = lat->link_plaqs[6 * ep + ip].id;
            const Plaq *p = &lat->plaqs[pl];
            for (int k = 0; k < 4; k++) {
                int e = p->e[k];
                if (e == ep || !lat->link_active[e]) continue;
                if (mark[e] == 0) {
                    mark[e] = 1;
                    local_pnb[npnb] = e;
                    local_pid[npnb] = pl;
                    local_ppos[npnb] = k;
                    npnb++;
                }
            }
        }
        for (int il = lat->link_loop_off[ep]; il < lat->link_loop_off[ep + 1]; il++) {
            int lid = lat->link_loops[il].id;
            const Loop *lp = &lat->loops[lid];
            for (int k = 0; k < lp->len; k++) {
                int e = lp->e[k];
                if (e == ep || !lat->link_active[e]) continue;
                if (mark[e] == 0) {
                    mark[e] = 2;
                    local_lo[nlo++] = e;
                }
            }
        }
        for (int i = 0; i < npnb; i++) mark[local_pnb[i]] = 0;
        for (int i = 0; i < nlo; i++) mark[local_lo[i]] = 0;

        lat->plaq_nb_off[ep] = tot_pnb;
        for (int i = 0; i < npnb; i++) {
            pnb_buf[tot_pnb] = local_pnb[i];
            pnb_pid[tot_pnb] = local_pid[i];
            pnb_ppos[tot_pnb] = local_ppos[i];
            tot_pnb++;
        }
        lat->loop_only_off[ep] = tot_lo;
        for (int i = 0; i < nlo; i++) lo_buf[tot_lo++] = local_lo[i];

        lat->dep_off[ep] = tot_dep;
        if (lat->link_active[ep]) dep_buf[tot_dep++] = ep;
        for (int i = 0; i < npnb; i++) dep_buf[tot_dep++] = local_pnb[i];
        for (int i = 0; i < nlo; i++) dep_buf[tot_dep++] = local_lo[i];
    }
    lat->plaq_nb_off[lat->E4]   = tot_pnb;
    lat->loop_only_off[lat->E4] = tot_lo;
    lat->dep_off[lat->E4]       = tot_dep;

    lat->plaq_nb = (int *)malloc((size_t)(tot_pnb > 0 ? tot_pnb : 1) * sizeof(int));
    lat->pnb_shared_plaq = (int *)malloc((size_t)(tot_pnb > 0 ? tot_pnb : 1) * sizeof(int));
    lat->pnb_shared_plaq_pos = (int *)malloc((size_t)(tot_pnb > 0 ? tot_pnb : 1) * sizeof(int));
    if (tot_pnb > 0) {
        memcpy(lat->plaq_nb, pnb_buf, (size_t)tot_pnb * sizeof(int));
        memcpy(lat->pnb_shared_plaq, pnb_pid, (size_t)tot_pnb * sizeof(int));
        memcpy(lat->pnb_shared_plaq_pos, pnb_ppos, (size_t)tot_pnb * sizeof(int));
    }
    lat->loop_only = (int *)malloc((size_t)(tot_lo > 0 ? tot_lo : 1) * sizeof(int));
    if (tot_lo > 0) memcpy(lat->loop_only, lo_buf, (size_t)tot_lo * sizeof(int));
    lat->dep = (int *)malloc((size_t)(tot_dep > 0 ? tot_dep : 1) * sizeof(int));
    if (tot_dep > 0) memcpy(lat->dep, dep_buf, (size_t)tot_dep * sizeof(int));
    free(mark); free(pnb_buf); free(pnb_pid); free(pnb_ppos); free(lo_buf); free(dep_buf);

    /* Shared loops for plaq_nb */
    lat->pnb_sloop_off = (int *)calloc((size_t)(tot_pnb + 1), sizeof(int));
    int cap_sl = tot_pnb * 8 + 16;
    lat->pnb_sloops = (Inc *)malloc((size_t)cap_sl * sizeof(Inc));
    int tot_sl = 0;
    for (int ep = 0; ep < lat->E4; ep++) {
        for (int idx = lat->plaq_nb_off[ep]; idx < lat->plaq_nb_off[ep + 1]; idx++) {
            int e = lat->plaq_nb[idx];
            lat->pnb_sloop_off[idx] = tot_sl;
            for (int il = lat->link_loop_off[e]; il < lat->link_loop_off[e + 1]; il++) {
                int lid = lat->link_loops[il].id;
                const Loop *lp = &lat->loops[lid];
                int has_ep = 0;
                for (int k = 0; k < lp->len; k++) if (lp->e[k] == ep) { has_ep = 1; break; }
                if (has_ep) {
                    if (tot_sl >= cap_sl) {
                        cap_sl *= 2;
                        lat->pnb_sloops = (Inc *)realloc(lat->pnb_sloops, (size_t)cap_sl * sizeof(Inc));
                    }
                    lat->pnb_sloops[tot_sl++] = lat->link_loops[il];
                }
            }
        }
    }
    lat->pnb_sloop_off[tot_pnb] = tot_sl;

    /* Shared loops for loop_only */
    lat->lo_sloop_off = (int *)calloc((size_t)(tot_lo + 1), sizeof(int));
    int cap_lsl = tot_lo * 4 + 16;
    lat->lo_sloops = (Inc *)malloc((size_t)cap_lsl * sizeof(Inc));
    int tot_lsl = 0;
    for (int ep = 0; ep < lat->E4; ep++) {
        for (int idx = lat->loop_only_off[ep]; idx < lat->loop_only_off[ep + 1]; idx++) {
            int e = lat->loop_only[idx];
            lat->lo_sloop_off[idx] = tot_lsl;
            for (int il = lat->link_loop_off[e]; il < lat->link_loop_off[e + 1]; il++) {
                int lid = lat->link_loops[il].id;
                const Loop *lp = &lat->loops[lid];
                int has_ep = 0;
                for (int k = 0; k < lp->len; k++) if (lp->e[k] == ep) { has_ep = 1; break; }
                if (has_ep) {
                    if (tot_lsl >= cap_lsl) {
                        cap_lsl *= 2;
                        lat->lo_sloops = (Inc *)realloc(lat->lo_sloops, (size_t)cap_lsl * sizeof(Inc));
                    }
                    lat->lo_sloops[tot_lsl++] = lat->link_loops[il];
                }
            }
        }
    }
    lat->lo_sloop_off[tot_lo] = tot_lsl;
    return lat;
}

static void lattice_free(Lattice *lat) {
    if (!lat) return;
    free(lat->plaqs); free(lat->link_plaqs);
    free(lat->loops); free(lat->link_loop_off); free(lat->link_loops);
    free(lat->plaq_nb_off); free(lat->plaq_nb);
    free(lat->loop_only_off); free(lat->loop_only);
    free(lat->dep_off); free(lat->dep); free(lat->link_active);
    free(lat->pnb_shared_plaq); free(lat->pnb_shared_plaq_pos);
    free(lat->pnb_sloop_off); free(lat->pnb_sloops);
    free(lat->lo_sloop_off); free(lat->lo_sloops);
    free(lat);
}

/* =========================================================================
 * Staple Helpers
 * ========================================================================= */
static inline G4 plaq_staple_K(const Lattice *lat, int grp, const G4 *U, int pid, int pos) {
    const Plaq *p = &lat->plaqs[pid];
    G4 W = g_id();
    for (int step = 1; step < 4; step++) {
        int k = (pos + step) & 3;
        W = g_mul(grp, W, g_dir(grp, U[p->e[k]], p->dir[k]));
    }
    return (p->dir[pos] > 0) ? g_conj(grp, W) : W;
}

static inline G4 loop_staple_K(const Lattice *lat, int grp, const G4 *U, int lid, int pos) {
    const Loop *lp = &lat->loops[lid];
    G4 W = g_id();
    int len = lp->len;
    for (int step = 1; step < len; step++) {
        int k = pos + step;
        if (k >= len) k -= len;
        W = g_mul(grp, W, g_dir(grp, U[lp->e[k]], lp->dir[k]));
    }
    return (lp->dir[pos] > 0) ? g_conj(grp, W) : W;
}

static inline G4 action_staple(const Lattice *lat, int grp, const G4 *U, int e, double b, double s) {
    G4 K = g_zero();
    for (int ip = 0; ip < 6; ip++) {
        int pid = lat->link_plaqs[6 * e + ip].id;
        int pos = lat->link_plaqs[6 * e + ip].pos;
        double w = lat->plaqs[pid].is_seam ? (s * b) : b;
        if (w == 0.0) continue;
        K = g_add(K, g_scale(w, plaq_staple_K(lat, grp, U, pid, pos)));
    }
    return K;
}

static inline void basis_staples(const Lattice *lat, int grp, const G4 *U, int e, G4 B[N_BASIS]) {
    for (int a = 0; a < N_BASIS; a++) B[a] = g_zero();
    for (int il = lat->link_loop_off[e]; il < lat->link_loop_off[e + 1]; il++) {
        int lid = lat->link_loops[il].id;
        int pos = lat->link_loops[il].pos;
        int alpha = lat->loops[lid].alpha;
        B[alpha] = g_add(B[alpha], loop_staple_K(lat, grp, U, lid, pos));
    }
}

static inline void eval_link_T_diff_full(const Lattice *lat, int grp, const G4 *U, int e,
                                         double b, double s, double out[N_BASIS]) {
    G4 K = action_staple(lat, grp, U, e, b, s);
    G4 B[N_BASIS];
    basis_staples(lat, grp, U, e, B);
    G4 E[3]; int d;
    g_tangent_basis(grp, U[e], E, &d);
    double gF[3];
    for (int a = 0; a < d; a++) gF[a] = g_dot(E[a], K);
    double dd = (double)d;
    for (int al = 0; al < N_BASIS; al++) {
        double c = g_dot(U[e], B[al]);
        double dr = 0.0;
        for (int a = 0; a < d; a++) dr += gF[a] * g_dot(E[a], B[al]);
        out[al] = dd * c - dr;
    }
}

/* =========================================================================
 * Blazing-Fast Unified Evaluation of BOTH Diffusion & Heat-Bath (h, g, u, E)
 * ========================================================================= */
static void evaluate_config(
    const Lattice *lat, int grp, G4 *U, double b, double s,
    double h_out[N_BASIS],
    double g_diff_out[N_BASIS], double u_diff_out[N_BASIS],
    double E_diff_out[N_BASIS * N_BASIS], double E_Yg_diff_out[N_BASIS],
    double g_hb_out[N_BASIS], double u_hb_out[N_BASIS],
    double E_hb_out[N_BASIS * N_BASIS], double E_Yg_hb_out[N_BASIS])
{
    const int E4 = lat->E4;
    const int d_grp = (grp == 0) ? 3 : 1;
    const int n_comp = (grp == 1) ? 2 : 4;
    const double dd_grp = (double)d_grp;

    G4 *K_all    = (G4 *)malloc((size_t)E4 * sizeof(G4));
    G4 *Ubar_all = (G4 *)malloc((size_t)E4 * sizeof(G4));
    G4 *B_all    = (G4 *)malloc((size_t)E4 * N_BASIS * sizeof(G4));
    G4 *Etan_all = (G4 *)malloc((size_t)E4 * 3 * sizeof(G4));
    double *Tdiff_all = (double *)calloc((size_t)E4 * N_BASIS, sizeof(double));
    double *Qhb_all   = (double *)calloc((size_t)E4 * N_BASIS, sizeof(double));
    double *gF_all    = (double *)calloc((size_t)E4 * 3, sizeof(double));
    double *gY_all    = (double *)calloc((size_t)E4 * 3, sizeof(double));

    memset(h_out, 0, sizeof(double) * N_BASIS);
    memset(g_diff_out, 0, sizeof(double) * N_BASIS);
    memset(u_diff_out, 0, sizeof(double) * N_BASIS);
    memset(E_diff_out, 0, sizeof(double) * N_BASIS * N_BASIS);
    memset(E_Yg_diff_out, 0, sizeof(double) * N_BASIS);
    memset(g_hb_out, 0, sizeof(double) * N_BASIS);
    memset(u_hb_out, 0, sizeof(double) * N_BASIS);
    memset(E_hb_out, 0, sizeof(double) * N_BASIS * N_BASIS);
    memset(E_Yg_hb_out, 0, sizeof(double) * N_BASIS);

    /* 1. Compute h_out */
    for (int i = 0; i < lat->n_loops; i++) {
        const Loop *lp = &lat->loops[i];
        G4 W = g_id();
        for (int k = 0; k < lp->len; k++)
            W = g_mul(grp, W, g_dir(grp, U[lp->e[k]], lp->dir[k]));
        h_out[lp->alpha] += W.w;
    }

    /* 2. Single pass over links: K_all, Ubar_all, B_all, Etan_all, g_diff, E_diff, g_hb, E_hb */
    for (int e = 0; e < E4; e++) {
        K_all[e] = action_staple(lat, grp, U, e, b, s);
        Ubar_all[e] = g_cond_mean(grp, K_all[e]);
        G4 *Be = &B_all[e * N_BASIS];
        basis_staples(lat, grp, U, e, Be);

        G4 E[3]; int d;
        g_tangent_basis(grp, U[e], E, &d);
        for (int a = 0; a < d; a++) {
            Etan_all[3 * e + a] = E[a];
            gF_all[3 * e + a] = g_dot(E[a], K_all[e]);
        }
        if (!lat->link_active[e]) continue;

        double gh[N_BASIS][3];
        G4 dU = g_sub(U[e], Ubar_all[e]);
        for (int al = 0; al < N_BASIS; al++) {
            double c = g_dot(U[e], Be[al]);
            double dr = 0.0;
            for (int a = 0; a < d; a++) {
                double gha = g_dot(E[a], Be[al]);
                gh[al][a] = gha;
                dr += gF_all[3 * e + a] * gha;
            }
            double td = dd_grp * c - dr;
            Tdiff_all[e * N_BASIS + al] = td;
            g_diff_out[al] += td;

            double qh = g_dot(dU, Be[al]);
            Qhb_all[e * N_BASIS + al] = qh;
            g_hb_out[al] += qh;
        }
        for (int a = 0; a < d; a++) gY_all[3 * e + a] = b * gh[0][a];

        for (int i = 0; i < N_BASIS; i++) {
            for (int j = i; j < N_BASIS; j++) {
                double ed = 0.0;
                for (int a = 0; a < d; a++) ed += gh[i][a] * gh[j][a];
                E_diff_out[i * N_BASIS + j] += ed;
                E_hb_out[i * N_BASIS + j]   += Qhb_all[e * N_BASIS + i] * Qhb_all[e * N_BASIS + j];
            }
        }
    }
    for (int i = 0; i < N_BASIS; i++)
        for (int j = 0; j < i; j++) {
            E_diff_out[i * N_BASIS + j] = E_diff_out[j * N_BASIS + i];
            E_hb_out[i * N_BASIS + j]   = E_hb_out[j * N_BASIS + i];
        }

    /* 3. Unified link-ep pass computing BOTH u_diff and u_hb using exact linear maps */
    const G4 basis4[4] = {
        {1.0, 0.0, 0.0, 0.0}, {0.0, 1.0, 0.0, 0.0},
        {0.0, 0.0, 1.0, 0.0}, {0.0, 0.0, 0.0, 1.0}
    };
    const double eps = 1e-4;
    const double inv2e = 1.0 / (2.0 * eps);
    const double inve2 = 1.0 / (eps * eps);

    G4 q_nodes[140];
    double q_weights[140];

    for (int ep = 0; ep < E4; ep++) {
        int p0 = lat->plaq_nb_off[ep], p1 = lat->plaq_nb_off[ep + 1];
        int l0 = lat->loop_only_off[ep], l1 = lat->loop_only_off[ep + 1];
        int is_act = lat->link_active[ep];
        if (!is_act && p0 == p1 && l0 == l1) continue;

        G4 U_orig = U[ep];
        /* Precompute perturbed U[ep] for Diffusion FD */
        G4 Up_pert[3], Um_pert[3];
        for (int a = 0; a < d_grp; a++) {
            Up_pert[a] = g_perturb(grp, U_orig, a, +eps);
            Um_pert[a] = g_perturb(grp, U_orig, a, -eps);
        }

        double base_td[N_BASIS];
        double fp_td[3][N_BASIS], fm_td[3][N_BASIS];
        double qep_g[N_BASIS];
        for (int al = 0; al < N_BASIS; al++) {
            base_td[al] = is_act ? Tdiff_all[ep * N_BASIS + al] : 0.0;
            qep_g[al]   = is_act ? Qhb_all[ep * N_BASIS + al] : 0.0;
            for (int a = 0; a < d_grp; a++) { fp_td[a][al] = 0.0; fm_td[a][al] = 0.0; }
        }

        /* 3a. Contribution of e == ep to Diffusion (K and B constant in U[ep]!) */
        if (is_act) {
            const G4 Kep = K_all[ep];
            const G4 *Bep = &B_all[ep * N_BASIS];
            for (int a = 0; a < d_grp; a++) {
                G4 Ep_t[3], Em_t[3]; int d;
                g_tangent_basis(grp, Up_pert[a], Ep_t, &d);
                g_tangent_basis(grp, Um_pert[a], Em_t, &d);
                double gFp[3], gFm[3];
                for (int k = 0; k < d; k++) {
                    gFp[k] = g_dot(Ep_t[k], Kep);
                    gFm[k] = g_dot(Em_t[k], Kep);
                }
                for (int al = 0; al < N_BASIS; al++) {
                    double cp = g_dot(Up_pert[a], Bep[al]);
                    double cm = g_dot(Um_pert[a], Bep[al]);
                    double drp = 0.0, drm = 0.0;
                    for (int k = 0; k < d; k++) {
                        drp += gFp[k] * g_dot(Ep_t[k], Bep[al]);
                        drm += gFm[k] * g_dot(Em_t[k], Bep[al]);
                    }
                    fp_td[a][al] += dd_grp * cp - drp;
                    fm_td[a][al] += dd_grp * cm - drm;
                }
            }
        }

        /* 3b. Contribution of e in loop_only[ep]: K_e constant, B_e affine in U[ep]! */
        for (int ilo = l0; ilo < l1; ilo++) {
            int e = lat->loop_only[ilo];
            int sl0 = lat->lo_sloop_off[ilo], sl1 = lat->lo_sloop_off[ilo + 1];

            G4 B_base[N_BASIS], dB[N_BASIS][4];
            int has_dB[N_BASIS];
            for (int al = 0; al < N_BASIS; al++) {
                B_base[al] = B_all[e * N_BASIS + al];
                has_dB[al] = 0;
                for (int c = 0; c < 4; c++) dB[al][c] = g_zero();
                base_td[al] += Tdiff_all[e * N_BASIS + al];
            }
            for (int isl = sl0; isl < sl1; isl++) {
                int lid = lat->lo_sloops[isl].id, pos = lat->lo_sloops[isl].pos;
                int al = lat->loops[lid].alpha;
                has_dB[al] = 1;
                B_base[al] = g_sub(B_base[al], loop_staple_K(lat, grp, U, lid, pos));
            }
            for (int c = 0; c < n_comp; c++) {
                U[ep] = basis4[c];
                for (int isl = sl0; isl < sl1; isl++) {
                    int lid = lat->lo_sloops[isl].id, pos = lat->lo_sloops[isl].pos;
                    int al = lat->loops[lid].alpha;
                    dB[al][c] = g_add(dB[al][c], loop_staple_K(lat, grp, U, lid, pos));
                }
            }
            U[ep] = U_orig;

            /* Exact 0-node Heat-Bath P_{ep}[Q_e h] via U[ep] -> Ubar_all[ep] */
            G4 Ue = U[e];
            G4 dUe_hb = g_sub(Ue, Ubar_all[e]);
            G4 ubar_ep = Ubar_all[ep];
            double qbar[4] = {ubar_ep.w, ubar_ep.x, ubar_ep.y, ubar_ep.z};

            /* Precompute fixed diffusion vector W_diff_e = dd_grp * U_e - sum_k gF_e[k] * Etan_e[k] */
            G4 W_diff_e = g_scale(dd_grp, Ue);
            for (int k = 0; k < d_grp; k++)
                W_diff_e = g_sub(W_diff_e, g_scale(gF_all[3 * e + k], Etan_all[3 * e + k]));

            for (int al = 0; al < N_BASIS; al++) {
                if (!has_dB[al]) {
                    for (int a = 0; a < d_grp; a++) {
                        fp_td[a][al] += Tdiff_all[e * N_BASIS + al];
                        fm_td[a][al] += Tdiff_all[e * N_BASIS + al];
                    }
                    continue;
                }
                G4 Bbar = B_base[al];
                for (int c = 0; c < n_comp; c++) {
                    Bbar.w += qbar[c] * dB[al][c].w;
                    Bbar.x += qbar[c] * dB[al][c].x;
                    Bbar.y += qbar[c] * dB[al][c].y;
                    Bbar.z += qbar[c] * dB[al][c].z;
                }
                qep_g[al] += Qhb_all[e * N_BASIS + al] - g_dot(dUe_hb, Bbar);

                /* Diffusion FD: T_diff[e][al](U'_{ep}) = W_diff_e . B_e(U'_{ep}) */
                double b0 = g_dot(W_diff_e, B_base[al]);
                double db_dot[4];
                for (int c = 0; c < n_comp; c++) db_dot[c] = g_dot(W_diff_e, dB[al][c]);
                for (int a = 0; a < d_grp; a++) {
                    double qp[4] = {Up_pert[a].w, Up_pert[a].x, Up_pert[a].y, Up_pert[a].z};
                    double qm[4] = {Um_pert[a].w, Um_pert[a].x, Um_pert[a].y, Um_pert[a].z};
                    double vp = b0, vm = b0;
                    for (int c = 0; c < n_comp; c++) {
                        vp += qp[c] * db_dot[c];
                        vm += qm[c] * db_dot[c];
                    }
                    fp_td[a][al] += vp;
                    fm_td[a][al] += vm;
                }
            }
        }

        /* 3c. Contribution of e in plaq_nb[ep]: build conditional quadrature once for ep */
        if (p0 < p1) {
            int n_quad = 0;
            G4 Kep = K_all[ep];
            if (grp == 0) {
                double r = sqrt(g_dot(Kep, Kep));
                G4 Khat = (r > 1e-14) ? g_scale(1.0 / r, Kep) : g_id();
                double th_max = (r <= 1.0) ? M_PI : fmin(M_PI, 6.5 / sqrt(r));
                double wsum = 0.0, w_th[10], c_th[10], s_th[10];
                for (int it = 0; it < 10; it++) {
                    double th = 0.5 * th_max * (GL10_X[it] + 1.0);
                    double st = sin(th), ct = cos(th);
                    c_th[it] = ct; s_th[it] = st;
                    double w = 0.5 * th_max * GL10_W[it] * exp(r * (ct - 1.0)) * (st * st);
                    w_th[it] = w;
                    wsum += w;
                }
                double inv_ws = 1.0 / wsum;
                for (int it = 0; it < 10; it++) {
                    double wt = w_th[it] * inv_ws, ct = c_th[it], st = s_th[it];
                    for (int is = 0; is < 14; is++) {
                        G4 V = {ct, st * S2_N[is][0], st * S2_N[is][1], st * S2_N[is][2]};
                        q_nodes[n_quad] = g_mul(0, V, Khat);
                        q_weights[n_quad] = wt * S2_W[is];
                        n_quad++;
                    }
                }
            } else if (grp == 1) {
                double r = hypot(Kep.w, Kep.x);
                double phi = (r > 1e-14) ? atan2(Kep.x, Kep.w) : 0.0;
                double wsum = 0.0;
                for (int k = 0; k < 32; k++) {
                    double dth = 2.0 * M_PI * ((double)k + 0.5) / 32.0;
                    double th = phi + dth;
                    q_nodes[k] = (G4){cos(th), sin(th), 0.0, 0.0};
                    double w = exp(r * (cos(dth) - 1.0));
                    q_weights[k] = w; wsum += w;
                }
                double inv_ws = 1.0 / wsum;
                for (int k = 0; k < 32; k++) q_weights[k] *= inv_ws;
                n_quad = 32;
            } else {
                double r0 = hypot(Kep.w, Kep.x), r1 = hypot(Kep.y, Kep.z);
                double phi0 = (r0 > 1e-14) ? atan2(Kep.x, Kep.w) : 0.0;
                double phi1 = (r1 > 1e-14) ? atan2(Kep.z, Kep.y) : 0.0;
                double i0_0, i1_0, i2_0, i0_1, i1_1, i2_1;
                bessel_i012_scaled(r0, &i0_0, &i1_0, &i2_0);
                bessel_i012_scaled(r1, &i0_1, &i1_1, &i2_1);
                double rm = (r0 > r1) ? r0 : r1;
                double z0 = i0_0 * exp(r0 - rm), z1 = i0_1 * exp(r1 - rm);
                double p0_s = z0 / (z0 + z1), p1_s = 1.0 - p0_s;
                double ws0 = 0.0, ws1 = 0.0;
                for (int k = 0; k < 32; k++) {
                    double dth = 2.0 * M_PI * ((double)k + 0.5) / 32.0;
                    double th0 = phi0 + dth;
                    q_nodes[k] = (G4){cos(th0), sin(th0), 0.0, 0.0};
                    double w0 = exp(r0 * (cos(dth) - 1.0));
                    q_weights[k] = w0; ws0 += w0;
                    double th1 = phi1 + dth;
                    q_nodes[32 + k] = (G4){0.0, 0.0, cos(th1), sin(th1)};
                    double w1 = exp(r1 * (cos(dth) - 1.0));
                    q_weights[32 + k] = w1; ws1 += w1;
                }
                double f0 = p0_s / ws0, f1 = p1_s / ws1;
                for (int k = 0; k < 32; k++) {
                    q_weights[k] *= f0; q_weights[32 + k] *= f1;
                }
                n_quad = 64;
            }

            for (int ip = p0; ip < p1; ip++) {
                int e = lat->plaq_nb[ip];
                int spid = lat->pnb_shared_plaq[ip];
                int sppos = lat->pnb_shared_plaq_pos[ip];
                double wp = lat->plaqs[spid].is_seam ? (s * b) : b;

                G4 K_cur_p = (wp != 0.0) ? g_scale(wp, plaq_staple_K(lat, grp, U, spid, sppos)) : g_zero();
                G4 K_base = g_sub(K_all[e], K_cur_p);
                G4 dK[4];
                if (wp != 0.0) {
                    for (int c = 0; c < n_comp; c++) {
                        U[ep] = basis4[c];
                        dK[c] = g_scale(wp, plaq_staple_K(lat, grp, U, spid, sppos));
                    }
                } else {
                    for (int c = 0; c < 4; c++) dK[c] = g_zero();
                }
                U[ep] = U_orig;

                G4 B_base[N_BASIS], dB[N_BASIS][4];
                int has_dB[N_BASIS];
                for (int al = 0; al < N_BASIS; al++) {
                    B_base[al] = B_all[e * N_BASIS + al];
                    has_dB[al] = 0;
                    for (int c = 0; c < 4; c++) dB[al][c] = g_zero();
                    base_td[al] += Tdiff_all[e * N_BASIS + al];
                }
                int sl0 = lat->pnb_sloop_off[ip], sl1 = lat->pnb_sloop_off[ip + 1];
                for (int isl = sl0; isl < sl1; isl++) {
                    int lid = lat->pnb_sloops[isl].id, pos = lat->pnb_sloops[isl].pos;
                    int al = lat->loops[lid].alpha;
                    has_dB[al] = 1;
                    B_base[al] = g_sub(B_base[al], loop_staple_K(lat, grp, U, lid, pos));
                }
                if (sl0 < sl1) {
                    for (int c = 0; c < n_comp; c++) {
                        U[ep] = basis4[c];
                        for (int isl = sl0; isl < sl1; isl++) {
                            int lid = lat->pnb_sloops[isl].id, pos = lat->pnb_sloops[isl].pos;
                            int al = lat->loops[lid].alpha;
                            dB[al][c] = g_add(dB[al][c], loop_staple_K(lat, grp, U, lid, pos));
                        }
                    }
                    U[ep] = U_orig;
                }

                /* Diffusion FD for (ep, e) using exact (K_base, dK, B_base, dB) — ZERO loop traversals! */
                G4 Ue = U[e];
                const G4 *Ee = &Etan_all[3 * e];
                for (int a = 0; a < d_grp; a++) {
                    double qp[4] = {Up_pert[a].w, Up_pert[a].x, Up_pert[a].y, Up_pert[a].z};
                    double qm[4] = {Um_pert[a].w, Um_pert[a].x, Um_pert[a].y, Um_pert[a].z};
                    G4 Kp = K_base, Km = K_base;
                    if (wp != 0.0) {
                        for (int c = 0; c < n_comp; c++) {
                            Kp.w += qp[c] * dK[c].w; Kp.x += qp[c] * dK[c].x;
                            Kp.y += qp[c] * dK[c].y; Kp.z += qp[c] * dK[c].z;
                            Km.w += qm[c] * dK[c].w; Km.x += qm[c] * dK[c].x;
                            Km.y += qm[c] * dK[c].y; Km.z += qm[c] * dK[c].z;
                        }
                    }
                    G4 Wp = g_scale(dd_grp, Ue), Wm = g_scale(dd_grp, Ue);
                    for (int k = 0; k < d_grp; k++) {
                        Wp = g_sub(Wp, g_scale(g_dot(Ee[k], Kp), Ee[k]));
                        Wm = g_sub(Wm, g_scale(g_dot(Ee[k], Km), Ee[k]));
                    }
                    for (int al = 0; al < N_BASIS; al++) {
                        G4 Bp = B_base[al], Bm = B_base[al];
                        if (has_dB[al]) {
                            for (int c = 0; c < n_comp; c++) {
                                Bp.w += qp[c] * dB[al][c].w; Bp.x += qp[c] * dB[al][c].x;
                                Bp.y += qp[c] * dB[al][c].y; Bp.z += qp[c] * dB[al][c].z;
                                Bm.w += qm[c] * dB[al][c].w; Bm.x += qm[c] * dB[al][c].x;
                                Bm.y += qm[c] * dB[al][c].y; Bm.z += qm[c] * dB[al][c].z;
                            }
                        }
                        fp_td[a][al] += g_dot(Wp, Bp);
                        fm_td[a][al] += g_dot(Wm, Bm);
                    }
                }

                /* Heat-Bath quadrature for (ep, e) */
                double P_q[N_BASIS];
                for (int al = 0; al < N_BASIS; al++) P_q[al] = 0.0;

                if (wp == 0.0) {
                    G4 dUe = g_sub(Ue, Ubar_all[e]);
                    G4 ubar_ep = Ubar_all[ep];
                    double qc[4] = {ubar_ep.w, ubar_ep.x, ubar_ep.y, ubar_ep.z};
                    for (int al = 0; al < N_BASIS; al++) {
                        G4 Bq = B_base[al];
                        if (has_dB[al]) {
                            for (int c = 0; c < n_comp; c++)
                                Bq = g_add(Bq, g_scale(qc[c], dB[al][c]));
                        }
                        P_q[al] = g_dot(dUe, Bq);
                    }
                } else {
                    for (int q = 0; q < n_quad; q++) {
                        G4 uq = q_nodes[q];
                        double wq = q_weights[q];
                        double qc[4] = {uq.w, uq.x, uq.y, uq.z};
                        G4 Kq = K_base;
                        for (int c = 0; c < n_comp; c++) {
                            Kq.w += qc[c] * dK[c].w; Kq.x += qc[c] * dK[c].x;
                            Kq.y += qc[c] * dK[c].y; Kq.z += qc[c] * dK[c].z;
                        }
                        G4 Ubar_q = g_cond_mean(grp, Kq);
                        G4 dUe = g_sub(Ue, Ubar_q);
                        for (int al = 0; al < N_BASIS; al++) {
                            G4 Bq = B_base[al];
                            if (has_dB[al]) {
                                for (int c = 0; c < n_comp; c++) {
                                    Bq.w += qc[c] * dB[al][c].w; Bq.x += qc[c] * dB[al][c].x;
                                    Bq.y += qc[c] * dB[al][c].y; Bq.z += qc[c] * dB[al][c].z;
                                }
                            }
                            P_q[al] += wq * g_dot(dUe, Bq);
                        }
                    }
                }
                for (int al = 0; al < N_BASIS; al++)
                    qep_g[al] += Qhb_all[e * N_BASIS + al] - P_q[al];
            }
        }

        /* Accumulate Diffusion u_diff and E_Yg_diff for link ep */
        for (int a = 0; a < d_grp; a++) {
            double gFa = gF_all[3 * ep + a];
            double gYa = gY_all[3 * ep + a];
            for (int al = 0; al < N_BASIS; al++) {
                double dg  = (fp_td[a][al] - fm_td[a][al]) * inv2e;
                double d2g = (fp_td[a][al] - 2.0 * base_td[al] + fm_td[a][al]) * inve2;
                u_diff_out[al]    += -d2g - gFa * dg;
                E_Yg_diff_out[al] += gYa * dg;
            }
        }
        /* Accumulate Heat-Bath u_hb and E_Yg_hb for link ep */
        double qep_Y = is_act ? (b * Qhb_all[ep * N_BASIS + 0]) : 0.0;
        for (int al = 0; al < N_BASIS; al++) {
            u_hb_out[al]    += qep_g[al];
            E_Yg_hb_out[al] += qep_Y * qep_g[al];
        }
    }

    free(K_all); free(Ubar_all); free(B_all); free(Etan_all);
    free(Tdiff_all); free(Qhb_all); free(gF_all); free(gY_all);
}

/* =========================================================================
 * Sweeps & Gauge Transformation
 * ========================================================================= */
static void do_hb_sweep(const Lattice *lat, int grp, G4 *U, double b, double s, rng_t *rng) {
    for (int e = 0; e < lat->E4; e++) {
        G4 K = action_staple(lat, grp, U, e, b, s);
        U[e] = g_sample_hb(grp, rng, K);
    }
}

static void do_or_sweep(const Lattice *lat, int grp, G4 *U, double b, double s) {
    for (int e = 0; e < lat->E4; e++) {
        G4 K = action_staple(lat, grp, U, e, b, s);
        U[e] = g_overrelax(grp, U[e], K);
    }
}

static void apply_random_gauge(const Lattice *lat, int grp, G4 *U, rng_t *rng) {
    G4 *G = (G4 *)malloc((size_t)lat->V4 * sizeof(G4));
    for (int i = 0; i < lat->V4; i++) {
        if (grp == 0) {
            G[i] = su2_sample_haar(rng);
        } else if (grp == 1) {
            double th = 2.0 * M_PI * rng_u01(rng);
            G[i] = (G4){cos(th), sin(th), 0.0, 0.0};
        } else {
            double th = 2.0 * M_PI * rng_u01(rng);
            if (rng_u01(rng) < 0.5) G[i] = (G4){cos(th), sin(th), 0.0, 0.0};
            else                    G[i] = (G4){0.0, 0.0, cos(th), sin(th)};
        }
    }
    int Nt = lat->Nt, Ls = lat->Ls;
    for (int t = 0; t < Nt; t++)
    for (int x = 0; x < Ls; x++)
    for (int y = 0; y < Ls; y++)
    for (int z = 0; z < Ls; z++) {
        int s0 = site_idx(Nt, Ls, t, x, y, z);
        for (int mu = 0; mu < 4; mu++) {
            int nt = t, nx = x, ny = y, nz = z;
            if (mu == 0) nt = (t + 1) % Nt;
            else if (mu == 1) nx = (x + 1) % Ls;
            else if (mu == 2) ny = (y + 1) % Ls;
            else nz = (z + 1) % Ls;
            int s1 = site_idx(Nt, Ls, nt, nx, ny, nz);
            int e = 4 * s0 + mu;
            U[e] = g_mul(grp, g_mul(grp, G[s0], U[e]), g_conj(grp, G[s1]));
        }
    }
    free(G);
}

/* =========================================================================
 * Exported C API
 * ========================================================================= */
void run_seam_poisson_chain(
    int Nt, int Ls, int grp, double b, double s,
    int n_therm, int n_meas, int n_skip, int n_or,
    uint64_t seed, double *out_buf, double *aux_out)
{
    Lattice *lat = lattice_create(Nt, Ls);
    G4 *U = (G4 *)malloc((size_t)lat->E4 * sizeof(G4));
    rng_t rng;
    rng_seed(&rng, seed);

    for (int e = 0; e < lat->E4; e++) U[e] = g_id();
    for (int it = 0; it < n_therm; it++) {
        do_hb_sweep(lat, grp, U, b, s, &rng);
        for (int io = 0; io < n_or; io++) do_or_sweep(lat, grp, U, b, s);
    }

    double sum_bulk = 0.0, sum_seam = 0.0, sum_alice = 0.0, sum_s1 = 0.0;
    for (int im = 0; im < n_meas; im++) {
        for (int sk = 0; sk < n_skip; sk++) {
            do_hb_sweep(lat, grp, U, b, s, &rng);
            for (int io = 0; io < n_or; io++) do_or_sweep(lat, grp, U, b, s);
        }
        double *row = out_buf + (size_t)im * 184;
        evaluate_config(lat, grp, U, b, s,
                        row + 0, row + 8, row + 16, row + 24, row + 88,
                        row + 96, row + 104, row + 112, row + 176);

        int n_bulk = 0, n_seam = 0, n_alice = 0;
        double pb = 0.0, ps = 0.0;
        for (int pid = 0; pid < lat->n_plaqs; pid++) {
            const Plaq *p = &lat->plaqs[pid];
            G4 W = g_id();
            for (int k = 0; k < 4; k++)
                W = g_mul(grp, W, g_dir(grp, U[p->e[k]], p->dir[k]));
            if (p->is_seam) { ps += W.w; n_seam++; }
            else            { pb += W.w; n_bulk++; }
            if (grp == 2 && (W.y * W.y + W.z * W.z > 0.5)) n_alice++;
        }
        int n_s1 = 0;
        if (grp == 2) {
            for (int e = 0; e < lat->E4; e++)
                if (U[e].y * U[e].y + U[e].z * U[e].z > 0.5) n_s1++;
        }
        sum_bulk  += pb / (double)n_bulk;
        sum_seam  += ps / (double)n_seam;
        sum_alice += (double)n_alice / (double)lat->n_plaqs;
        sum_s1    += (double)n_s1 / (double)lat->E4;
    }

    aux_out[0] = sum_bulk  / (double)n_meas;
    aux_out[1] = sum_seam  / (double)n_meas;
    aux_out[2] = sum_alice / (double)n_meas;
    aux_out[3] = sum_s1    / (double)n_meas;

    free(U);
    lattice_free(lat);
}

void run_selftest_st1(
    int Nt, int Ls, int grp, double b, double s,
    int n_therm, int n_mc_draws, uint64_t seed,
    double *row0, double *row1, double *u_diff_bf, double *u_hb_mc)
{
    Lattice *lat = lattice_create(Nt, Ls);
    G4 *U = (G4 *)malloc((size_t)lat->E4 * sizeof(G4));
    rng_t rng;
    rng_seed(&rng, seed);

    for (int e = 0; e < lat->E4; e++) U[e] = g_id();
    for (int it = 0; it < n_therm; it++) {
        do_hb_sweep(lat, grp, U, b, s, &rng);
        do_or_sweep(lat, grp, U, b, s);
    }

    evaluate_config(lat, grp, U, b, s,
                    row0 + 0, row0 + 8, row0 + 16, row0 + 24, row0 + 88,
                    row0 + 96, row0 + 104, row0 + 112, row0 + 176);

    const double eps = 2e-4;
    int d_grp = (grp == 0) ? 3 : 1;
    for (int al = 0; al < N_BASIS; al++) u_diff_bf[al] = 0.0;
    double g0[N_BASIS];
    for (int al = 0; al < N_BASIS; al++) g0[al] = row0[8 + al];
    for (int ep = 0; ep < lat->E4; ep++) {
        G4 K = action_staple(lat, grp, U, ep, b, s);
        G4 E[3]; int d;
        g_tangent_basis(grp, U[ep], E, &d);
        G4 U_orig = U[ep];
        for (int a = 0; a < d_grp; a++) {
            double gFa = g_dot(E[a], K);
            double gp[N_BASIS] = {0}, gm[N_BASIS] = {0}, tmp[N_BASIS];
            U[ep] = g_perturb(grp, U_orig, a, +eps);
            for (int e = 0; e < lat->E4; e++) if (lat->link_active[e]) {
                eval_link_T_diff_full(lat, grp, U, e, b, s, tmp);
                for (int al = 0; al < N_BASIS; al++) gp[al] += tmp[al];
            }
            U[ep] = g_perturb(grp, U_orig, a, -eps);
            for (int e = 0; e < lat->E4; e++) if (lat->link_active[e]) {
                eval_link_T_diff_full(lat, grp, U, e, b, s, tmp);
                for (int al = 0; al < N_BASIS; al++) gm[al] += tmp[al];
            }
            for (int al = 0; al < N_BASIS; al++) {
                double dg  = (gp[al] - gm[al]) / (2.0 * eps);
                double d2g = (gp[al] - 2.0 * g0[al] + gm[al]) / (eps * eps);
                u_diff_bf[al] += -d2g - gFa * dg;
            }
        }
        U[ep] = U_orig;
    }

    for (int al = 0; al < N_BASIS; al++) u_hb_mc[al] = 0.0;
    if (n_mc_draws > 0) {
        for (int ep = 0; ep < lat->E4; ep++) {
            int d0 = lat->dep_off[ep], d1 = lat->dep_off[ep + 1];
            if (d0 == d1) continue;
            G4 Kep = action_staple(lat, grp, U, ep, b, s);
            G4 U_orig = U[ep];
            double cur[N_BASIS] = {0}, avg[N_BASIS] = {0};
            for (int id = d0; id < d1; id++) {
                int e = lat->dep[id];
                G4 Ke = action_staple(lat, grp, U, e, b, s);
                G4 Ube = g_cond_mean(grp, Ke);
                G4 Be[N_BASIS];
                basis_staples(lat, grp, U, e, Be);
                G4 dUe = g_sub(U[e], Ube);
                for (int al = 0; al < N_BASIS; al++) cur[al] += g_dot(dUe, Be[al]);
            }
            for (int dr = 0; dr < n_mc_draws; dr++) {
                U[ep] = g_sample_hb(grp, &rng, Kep);
                for (int id = d0; id < d1; id++) {
                    int e = lat->dep[id];
                    G4 Ke = action_staple(lat, grp, U, e, b, s);
                    G4 Ube = g_cond_mean(grp, Ke);
                    G4 Be[N_BASIS];
                    basis_staples(lat, grp, U, e, Be);
                    G4 dUe = g_sub(U[e], Ube);
                    for (int al = 0; al < N_BASIS; al++) avg[al] += g_dot(dUe, Be[al]);
                }
            }
            U[ep] = U_orig;
            for (int al = 0; al < N_BASIS; al++)
                u_hb_mc[al] += cur[al] - avg[al] / (double)n_mc_draws;
        }
    }

    apply_random_gauge(lat, grp, U, &rng);
    evaluate_config(lat, grp, U, b, s,
                    row1 + 0, row1 + 8, row1 + 16, row1 + 24, row1 + 88,
                    row1 + 96, row1 + 104, row1 + 112, row1 + 176);

    free(U);
    lattice_free(lat);
}

void test_bessel_ratios(int n, const double *xs, double *u0_out, double *u2_out) {
    for (int i = 0; i < n; i++) {
        u0_out[i] = bessel_u0(xs[i]);
        u2_out[i] = bessel_u2(xs[i]);
    }
}
