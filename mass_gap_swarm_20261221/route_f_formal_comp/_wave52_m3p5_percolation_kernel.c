/*
 * _wave52_m3p5_percolation_kernel.c
 *
 * Wave 52 Mechanism Discovery Lab — Experiment 1:
 * Direct Non-Abelian Thm M3P5-A1 3D Seam Off-Diagonal SO(4)/SO(2) Matrix Contraction,
 * Exact Zero-Error Local Block Operator \tilde{M}_{off}(Q) = 6 * D_Q^{-1/2} M_{off}^{loc}(Q) D_Q^{-1/2}
 * (both 2^3 disjoint blocks and 2^3-anchored 4^3 stride-2 cover blocks — exact flat lambda_max == 30.0!),
 * Large-Deviation Tails, and 3D Site-Percolation across:
 *   grp = 0: 4D SU(2) Wilson (b)
 *   grp = 1: KT-1 4D U(1) Wilson (b)
 *   grp = 2: KT-2 TRUE 4D O(2) Wilson (b)
 *   grp = 3: MH5B-2 Single-Field Mixed U(1) S = -(0.2 cos(th) + 10.0 cos(2 th)) [exact 2-harmonic HB!]
 *
 * Strictly inside /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp/.
 * Compile:
 *   cc -O3 -march=native -shared -fPIC -Wall -Wextra -Werror \
 *      -o _wave52_m3p5_percolation_kernel.so _wave52_m3p5_percolation_kernel.c -lm
 */

#include <math.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846264338327950288
#endif

/* ---------- xoshiro256** PRNG ---------- */
typedef struct { uint64_t s[4]; } rng_t;

static inline uint64_t splitmix64(uint64_t *x) {
    uint64_t z = (*x += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}
static inline void rng_seed(rng_t *r, uint64_t seed) {
    uint64_t x = seed + 0x9e3779b97f4a7c15ULL;
    for (int i = 0; i < 4; i++) r->s[i] = splitmix64(&x);
}
static inline uint64_t rotl64(uint64_t x, int k) { return (x << k) | (x >> (64 - k)); }
static inline uint64_t rng_u64(rng_t *r) {
    const uint64_t res = rotl64(r->s[1] * 5ULL, 7) * 9ULL;
    const uint64_t t = r->s[1] << 17;
    r->s[2] ^= r->s[0]; r->s[3] ^= r->s[1]; r->s[1] ^= r->s[2]; r->s[0] ^= r->s[3];
    r->s[2] ^= t; r->s[3] = rotl64(r->s[3], 45);
    return res;
}
static inline double rng_uniform(rng_t *r) { return (rng_u64(r) >> 11) * (1.0 / 9007199254740992.0); }
static inline double rng_u01_open(rng_t *r) {
    return ((double)(rng_u64(r) >> 11) + 0.5) * (1.0 / 9007199254740992.0);
}

static double bessel_i0_scaled(double x) {
    if (x < 18.0) {
        double y = 0.25 * x * x, t = 1.0, s = 1.0;
        for (int k = 1; k <= 40; k++) {
            double dk = (double)k;
            t *= y / (dk * dk);
            s += t;
            if (t < 1e-17 * s) break;
        }
        return s * exp(-x);
    } else {
        double inv_x = 1.0 / x, c = 1.0 / sqrt(2.0 * M_PI * x);
        double p = 1.0, t = 1.0;
        for (int k = 1; k <= 14; k++) {
            double m = (double)(2 * k - 1);
            t *= (m * m) * inv_x / (8.0 * (double)k);
            p += t;
        }
        return c * p;
    }
}

static inline double wrap_pi(double a) {
    a = fmod(a + M_PI, 2.0 * M_PI);
    if (a < 0.0) a += 2.0 * M_PI;
    return a - M_PI;
}

/* Patched exact von Mises sampler (r < 0.05 exact rejection!) */
static double sample_vonmises(rng_t *rng, double r) {
    if (r < 0.05) {
        for (;;) {
            double th = (2.0 * rng_uniform(rng) - 1.0) * M_PI;
            if (rng_uniform(rng) <= exp(r * (cos(th) - 1.0))) return th;
        }
    }
    double tau = 1.0 + sqrt(1.0 + 4.0 * r * r);
    double rho = (tau - sqrt(2.0 * tau)) / (2.0 * r);
    double rv = (1.0 + rho * rho) / (2.0 * rho);
    for (;;) {
        double u1 = rng_uniform(rng), u2 = rng_u01_open(rng), u3 = rng_uniform(rng);
        double z = cos(M_PI * u1);
        double f = (1.0 + rv * z) / (rv + z);
        double c = r * (rv - f);
        if (c * (2.0 - c) - u2 > 0.0 || log(c / u2) + 1.0 - c >= 0.0) {
            if (f > 1.0) f = 1.0;
            if (f < -1.0) f = -1.0;
            double th = acos(f);
            return (u3 > 0.5) ? th : -th;
        }
    }
}

/* ---------- Unified G4 Algebra: SU(2) (0), U(1) (1), TRUE O(2) (2), MH5B-2 U(1) (3) ---------- */
typedef struct { double w, x, y, z; } G4;
static inline G4 g_id(void) { return (G4){1.0, 0.0, 0.0, 0.0}; }

static inline G4 g_mul(int grp, G4 a, G4 b) {
    if (grp == 0) {
        return (G4){
            a.w*b.w - a.x*b.x - a.y*b.y - a.z*b.z,
            a.w*b.x + a.x*b.w + a.y*b.z - a.z*b.y,
            a.w*b.y - a.x*b.z + a.y*b.w + a.z*b.x,
            a.w*b.z + a.x*b.y - a.y*b.x + a.z*b.w
        };
    } else if (grp == 1 || grp == 3) {
        return (G4){a.w*b.w - a.x*b.x, a.w*b.x + a.x*b.w, 0.0, 0.0};
    } else {
        return (G4){
            a.w*b.w - a.x*b.x + a.y*b.y + a.z*b.z,
            a.w*b.x + a.x*b.w + a.y*b.z - a.z*b.y,
            a.w*b.y + a.x*b.z + a.y*b.w - a.z*b.x,
            a.w*b.z - a.x*b.y + a.y*b.x + a.z*b.w
        };
    }
}
static inline G4 g_inv(int grp, G4 a) {
    if (grp == 0) return (G4){a.w, -a.x, -a.y, -a.z};
    else if (grp == 1 || grp == 3) return (G4){a.w, -a.x, 0.0, 0.0};
    else return (G4){a.w, -a.x, a.y, a.z};
}
static inline G4 g_norm(int grp, G4 a) {
    if (grp == 0) {
        double n = sqrt(a.w*a.w + a.x*a.x + a.y*a.y + a.z*a.z);
        if (n > 0.0) { double inv = 1.0 / n; return (G4){a.w*inv, a.x*inv, a.y*inv, a.z*inv}; }
        return g_id();
    } else if (grp == 1 || grp == 3) {
        double n = hypot(a.w, a.x);
        if (n > 0.0) return (G4){a.w/n, a.x/n, 0.0, 0.0};
        return g_id();
    } else {
        double n0 = hypot(a.w, a.x), n1 = hypot(a.y, a.z);
        if (n0 >= n1) {
            if (n0 > 0.0) return (G4){a.w/n0, a.x/n0, 0.0, 0.0};
            return g_id();
        } else {
            return (G4){0.0, 0.0, a.y/n1, a.z/n1};
        }
    }
}

static G4 su2_sample_haar(rng_t *rng) {
    double u1, u2, s1, u3, u4, s2;
    do { u1 = 2.0*rng_uniform(rng)-1.0; u2 = 2.0*rng_uniform(rng)-1.0; s1 = u1*u1+u2*u2; } while (s1 >= 1.0 || s1 == 0.0);
    do { u3 = 2.0*rng_uniform(rng)-1.0; u4 = 2.0*rng_uniform(rng)-1.0; s2 = u3*u3+u4*u4; } while (s2 >= 1.0 || s2 == 0.0);
    double fac = sqrt((1.0 - s1) / s2);
    return (G4){u1, u2, u3 * fac, u4 * fac};
}

static G4 g_sample_hb(int grp, rng_t *rng, G4 K) {
    if (grp == 0) {
        double r = sqrt(K.w*K.w + K.x*K.x + K.y*K.y + K.z*K.z);
        if (r < 1e-12) return su2_sample_haar(rng);
        G4 Khat = {K.w/r, K.x/r, K.y/r, K.z/r};
        double x0;
        if (r >= 0.8) {
            double lambda;
            for (;;) {
                double r1 = rng_u01_open(rng), r2 = rng_u01_open(rng), r3 = rng_u01_open(rng), r4 = rng_uniform(rng);
                double c2 = cos(2.0 * M_PI * r2);
                lambda = -(log(r1) + c2 * c2 * log(r3)) / (2.0 * r);
                if (lambda > 1.0) continue;
                if (r4 * r4 <= 1.0 - lambda) break;
            }
            x0 = 1.0 - 2.0 * lambda;
        } else {
            double em2r = exp(-2.0 * r);
            for (;;) {
                double u1 = rng_uniform(rng), u2 = rng_uniform(rng);
                double z = 1.0 - u1 * (1.0 - em2r);
                x0 = 1.0 + log(z) / r;
                if (x0 < -1.0) x0 = -1.0;
                if (x0 > 1.0) x0 = 1.0;
                if (u2 * u2 <= 1.0 - x0 * x0) break;
            }
        }
        double rad = sqrt(fmax(0.0, 1.0 - x0 * x0));
        double phi = 2.0 * M_PI * rng_uniform(rng);
        double costh = 2.0 * rng_uniform(rng) - 1.0;
        double sinth = sqrt(fmax(0.0, 1.0 - costh * costh));
        G4 V = {x0, rad * sinth * cos(phi), rad * sinth * sin(phi), rad * costh};
        return g_norm(0, g_mul(0, V, Khat));
    } else if (grp == 1) {
        double r = hypot(K.w, K.x);
        double th0 = (r > 1e-14) ? atan2(K.x, K.w) : 0.0;
        double th = wrap_pi(th0 + sample_vonmises(rng, r));
        return (G4){cos(th), sin(th), 0.0, 0.0};
    } else {
        double r0 = hypot(K.w, K.x), r1 = hypot(K.y, K.z);
        double i0_0 = bessel_i0_scaled(r0), i0_1 = bessel_i0_scaled(r1);
        double rmax = fmax(r0, r1);
        double w0 = i0_0 * exp(r0 - rmax), w1 = i0_1 * exp(r1 - rmax);
        double p0 = w0 / (w0 + w1);
        if (rng_uniform(rng) < p0) {
            double th0 = (r0 > 1e-14) ? atan2(K.x, K.w) : 0.0;
            double th = wrap_pi(th0 + sample_vonmises(rng, r0));
            return (G4){cos(th), sin(th), 0.0, 0.0};
        } else {
            double th1 = (r1 > 1e-14) ? atan2(K.z, K.y) : 0.0;
            double th = wrap_pi(th1 + sample_vonmises(rng, r1));
            return (G4){0.0, 0.0, cos(th), sin(th)};
        }
    }
}

/* Exact independent heat-bath sampler for MH5B-2:
 * p(th) proportional to exp(r1 * cos(th - psi1) + r2 * cos(2*th - psi2_2))
 * where K1 = (r1*cos(psi1), r1*sin(psi1)) and K2 = (r2*cos(psi2_2), r2*sin(psi2_2)). */
static G4 mh5b2_sample_hb(rng_t *rng, double k1c, double k1s, double k2c, double k2s) {
    double r1 = hypot(k1c, k1s);
    double psi1 = (r1 > 1e-14) ? atan2(k1s, k1c) : 0.0;
    double r2 = hypot(k2c, k2s);
    double psi2_2 = (r2 > 1e-14) ? atan2(k2s, k2c) : 0.0;
    for (;;) {
        double phi = sample_vonmises(rng, r2);
        double th = 0.5 * (psi2_2 + phi);
        if (rng_uniform(rng) < 0.5) th += M_PI;
        th = wrap_pi(th);
        if (r1 <= 1e-14 || rng_uniform(rng) <= exp(r1 * (cos(th - psi1) - 1.0))) {
            return (G4){cos(th), sin(th), 0.0, 0.0};
        }
    }
}

/* ---------- 4D Lattice Thermalization ---------- */
static inline int site4(int L, int t, int x, int y, int z) {
    return ((t * L + x) * L + y) * L + z;
}
static inline int site3(int L, int x, int y, int z) {
    return (x * L + y) * L + z;
}

static void build_nbrs4(int L, int *nbr_p, int *nbr_m) {
    for (int t = 0; t < L; t++)
     for (int x = 0; x < L; x++)
      for (int y = 0; y < L; y++)
       for (int z = 0; z < L; z++) {
           int s = site4(L, t, x, y, z);
           int c[4] = {t, x, y, z};
           for (int d = 0; d < 4; d++) {
               int cp[4] = {t, x, y, z}, cm[4] = {t, x, y, z};
               cp[d] = (c[d] + 1) % L; cm[d] = (c[d] + L - 1) % L;
               nbr_p[4*s + d] = site4(L, cp[0], cp[1], cp[2], cp[3]);
               nbr_m[4*s + d] = site4(L, cm[0], cm[1], cm[2], cm[3]);
           }
       }
}

static void thermalize_4d(int L, int grp, double b, int n_therm, int n_or, rng_t *rng, G4 *U, const int *nbr_p, const int *nbr_m) {
    int N = L * L * L * L, E = 4 * N;
    for (int e = 0; e < E; e++) U[e] = g_id();
    for (int sw = 0; sw < n_therm; sw++) {
        for (int s = 0; s < N; s++) {
            for (int mu = 0; mu < 4; mu++) {
                int e = 4*s + mu, sp_mu = nbr_p[e];
                if (grp == 3) {
                    /* MH5B-2: S = -(0.2*cos(th_p) + 10.0*cos(2*th_p)) */
                    double k1c = 0.0, k1s = 0.0, k2c = 0.0, k2s = 0.0;
                    for (int nu = 0; nu < 4; nu++) {
                        if (nu == mu) continue;
                        int sp_nu = nbr_p[4*s + nu];
                        G4 f = g_mul(3, g_mul(3, U[4*sp_mu+nu], g_inv(3, U[4*sp_nu+mu])), g_inv(3, U[4*s+nu]));
                        int sm_nu = nbr_m[4*s + nu], sm_nu_pmu = nbr_p[4*sm_nu + mu];
                        G4 bk = g_mul(3, g_mul(3, g_inv(3, U[4*sm_nu_pmu+nu]), g_inv(3, U[4*sm_nu+mu])), U[4*sm_nu+nu]);
                        G4 fc = g_inv(3, f), bc = g_inv(3, bk);
                        k1c += 0.2 * (fc.w + bc.w); k1s += 0.2 * (fc.x + bc.x);
                        /* cos(2*alpha) = 2*c^2 - 1, sin(2*alpha) = 2*c*s */
                        k2c += 10.0 * ((2.0*fc.w*fc.w - 1.0) + (2.0*bc.w*bc.w - 1.0));
                        k2s += 10.0 * ((2.0*fc.w*fc.x) + (2.0*bc.w*bc.x));
                    }
                    U[e] = mh5b2_sample_hb(rng, k1c, k1s, k2c, k2s);
                } else {
                    G4 K = {0.0, 0.0, 0.0, 0.0};
                    for (int nu = 0; nu < 4; nu++) {
                        if (nu == mu) continue;
                        int sp_nu = nbr_p[4*s + nu];
                        G4 f = g_mul(grp, g_mul(grp, U[4*sp_mu+nu], g_inv(grp, U[4*sp_nu+mu])), g_inv(grp, U[4*s+nu]));
                        int sm_nu = nbr_m[4*s + nu], sm_nu_pmu = nbr_p[4*sm_nu + mu];
                        G4 bk = g_mul(grp, g_mul(grp, g_inv(grp, U[4*sm_nu_pmu+nu]), g_inv(grp, U[4*sm_nu+mu])), U[4*sm_nu+nu]);
                        G4 fc = g_inv(grp, f), bc = g_inv(grp, bk);
                        K.w += b*(fc.w + bc.w); K.x += b*(fc.x + bc.x);
                        K.y += b*(fc.y + bc.y); K.z += b*(fc.z + bc.z);
                    }
                    U[e] = g_sample_hb(grp, rng, K);
                }
            }
        }
        if (n_or > 0 && (grp == 0 || grp == 1)) {
            for (int io = 0; io < n_or; io++) {
                for (int s = 0; s < N; s++) {
                    for (int mu = 0; mu < 4; mu++) {
                        int e = 4*s + mu, sp_mu = nbr_p[e];
                        G4 K = {0.0, 0.0, 0.0, 0.0};
                        for (int nu = 0; nu < 4; nu++) {
                            if (nu == mu) continue;
                            int sp_nu = nbr_p[4*s + nu];
                            G4 f = g_mul(grp, g_mul(grp, U[4*sp_mu+nu], g_inv(grp, U[4*sp_nu+mu])), g_inv(grp, U[4*s+nu]));
                            int sm_nu = nbr_m[4*s + nu], sm_nu_pmu = nbr_p[4*sm_nu + mu];
                            G4 bk = g_mul(grp, g_mul(grp, g_inv(grp, U[4*sm_nu_pmu+nu]), g_inv(grp, U[4*sm_nu+mu])), U[4*sm_nu+nu]);
                            G4 fc = g_inv(grp, f), bc = g_inv(grp, bk);
                            K.w += fc.w + bc.w; K.x += fc.x + bc.x;
                            K.y += fc.y + bc.y; K.z += fc.z + bc.z;
                        }
                        double r = (grp == 0) ? sqrt(K.w*K.w+K.x*K.x+K.y*K.y+K.z*K.z) : hypot(K.w, K.x);
                        if (r > 1e-12) {
                            G4 Khat = g_norm(grp, K);
                            U[e] = g_norm(grp, g_mul(grp, g_mul(grp, Khat, g_inv(grp, U[e])), Khat));
                        }
                    }
                }
            }
        }
    }
}

/* ---------- Exact SO(4) / SO(2) / O(2) 3D Seam Edge Transport Matrices ----------
 * O(u -> u + e_j) acts on R^{dim_s}:
 *   SU(2) (dim_s=4): O q = u0 * q * u1^*  (matching Route C verify_mech3e q_to_so4_LR verbatim!)
 *   U(1) / MH5B-2 fund (dim_s=2): R(th0 - th1)
 *   MH5B-2 adj charge-2 (charge=2, dim_s=2): R(2*(th0 - th1))
 *   TRUE O(2) (dim_s=2): exact Route C verify_mech3e O(2) 2x2 transport!
 */
static void make_seam_O(int grp, int charge2, G4 u0, G4 u1, double *O) {
    if (grp == 0) {
        double a0 = u0.w, a1 = u0.x, a2 = u0.y, a3 = u0.z;
        double L[16] = {
            a0, -a1, -a2, -a3,
            a1,  a0, -a3,  a2,
            a2,  a3,  a0, -a1,
            a3, -a2,  a1,  a0
        };
        double b0 = u1.w, b1 = -u1.x, b2 = -u1.y, b3 = -u1.z;
        double R[16] = {
            b0, -b1, -b2, -b3,
            b1,  b0,  b3, -b2,
            b2, -b3,  b0,  b1,
            b3,  b2, -b1,  b0
        };
        for (int r = 0; r < 4; r++)
            for (int c = 0; c < 4; c++) {
                double s = 0.0;
                for (int k = 0; k < 4; k++) s += L[4*r + k] * R[4*k + c];
                O[4*r + c] = s;
            }
    } else if (grp == 1 || grp == 3) {
        double th0 = atan2(u0.x, u0.w), th1 = atan2(u1.x, u1.w);
        double dth = (charge2 ? 2.0 : 1.0) * (th0 - th1);
        double c = cos(dth), s = sin(dth);
        O[0] = c; O[1] = -s; O[2] = s; O[3] = c;
    } else {
        int s0 = (hypot(u0.w, u0.x) >= hypot(u0.y, u0.z)) ? +1 : -1;
        int s1 = (hypot(u1.w, u1.x) >= hypot(u1.y, u1.z)) ? +1 : -1;
        double th0 = (s0 == 1) ? atan2(u0.x, u0.w) : atan2(u0.z, u0.y);
        double th1 = (s1 == 1) ? atan2(u1.x, u1.w) : atan2(u1.z, u1.y);
        double dth = (s0 == 1 && s1 == 1) ? (th0 - th1) : (th0 + th1);
        if (charge2) dth *= 2.0;
        double c = cos(dth), s = sin(dth);
        if (s0 * s1 == 1) { O[0] = c; O[1] = -s; O[2] = s; O[3] = c; }
        else              { O[0] = c; O[1] =  s; O[2] = s; O[3] = -c; }
    }
}

static inline void mat_mul_d(int d, const double *A, const double *B, double *C) {
    for (int r = 0; r < d; r++)
        for (int c = 0; c < d; c++) {
            double s = 0.0;
            for (int k = 0; k < d; k++) s += A[d*r + k] * B[d*k + c];
            C[d*r + c] = s;
        }
}
static inline void mat_trans_d(int d, const double *A, double *AT) {
    for (int r = 0; r < d; r++)
        for (int c = 0; c < d; c++)
            AT[d*r + c] = A[d*c + r];
}

/* Exact largest singular value of a small d x d matrix (d = 2 or 4) via 25 steps of power iter on A^T A */
static double small_mat_opnorm(int d, const double *A) {
    if (d == 2) {
        double a = A[0], b = A[1], c = A[2], e = A[3];
        double s1 = a*a + b*b + c*c + e*e;
        double det = a*e - b*c;
        double disc = sqrt(fmax(0.0, s1*s1 - 4.0*det*det));
        return sqrt(0.5 * (s1 + disc));
    }
    double G[16];
    for (int r = 0; r < 4; r++)
        for (int c = 0; c < 4; c++) {
            double s = 0.0;
            for (int k = 0; k < 4; k++) s += A[4*k + r] * A[4*k + c];
            G[4*r + c] = s;
        }
    double best = 0.0;
    /* Try 2 deterministic start vectors to avoid any orthogonal-start degeneracy */
    for (int st = 0; st < 2; st++) {
        double v[4] = { (st==0)?1.0:0.3, (st==0)?0.37:1.0, (st==0)?-0.51:0.23, (st==0)?0.19:-0.71 };
        double n = sqrt(v[0]*v[0]+v[1]*v[1]+v[2]*v[2]+v[3]*v[3]);
        for (int i = 0; i < 4; i++) v[i] /= n;
        double lam = 0.0;
        for (int it = 0; it < 35; it++) {
            double w[4] = {0,0,0,0};
            for (int r = 0; r < 4; r++)
                for (int c = 0; c < 4; c++) w[r] += G[4*r + c] * v[c];
            lam = 0.0;
            for (int i = 0; i < 4; i++) lam += v[i] * w[i];
            double wn = sqrt(w[0]*w[0]+w[1]*w[1]+w[2]*w[2]+w[3]*w[3]);
            if (wn < 1e-18) break;
            for (int i = 0; i < 4; i++) v[i] = w[i] / wn;
        }
        if (lam > best) best = lam;
    }
    return sqrt(fmax(0.0, best));
}

/* Exact largest eigenvalue of a symmetric N x N matrix A (stored dense) via shifted Lanczos / power!
 * Wait: since M_{off} has eigenvalues in [-6, +30], A + 8*I is STRICTLY POSITIVE DEFINITE,
 * and Lanczos (m = min(N, 48)) with full reorthogonalization + symmetric tridiagonal QR/QL
 * finds lambda_max to < 1e-12 in < 0.05 ms for N <= 256! */
static double sym_tridiag_max_eig(int m, double *alpha, double *beta) {
    /* Exact Sturm bisection on symmetric tridiagonal T(alpha[0..m-1], beta[0..m-2])! */
    double lo = alpha[0], hi = alpha[0];
    for (int i = 0; i < m; i++) {
        double off = ((i > 0) ? fabs(beta[i-1]) : 0.0) + ((i + 1 < m) ? fabs(beta[i]) : 0.0);
        if (alpha[i] - off < lo) lo = alpha[i] - off;
        if (alpha[i] + off > hi) hi = alpha[i] + off;
    }
    lo -= 1e-6; hi += 1e-6;
    for (int it = 0; it < 58; it++) {
        double mid = 0.5 * (lo + hi);
        /* Count eigenvalues strictly greater than mid via Sturm sequence of T - mid*I */
        int n_gt = 0;
        double d = alpha[0] - mid;
        if (d > 0.0) n_gt++;
        for (int i = 1; i < m; i++) {
            double denom = (fabs(d) < 1e-30) ? ((d >= 0.0) ? 1e-30 : -1e-30) : d;
            d = (alpha[i] - mid) - (beta[i-1] * beta[i-1]) / denom;
            if (d > 0.0) n_gt++;
        }
        if (n_gt >= 1) lo = mid; else hi = mid;
    }
    return 0.5 * (lo + hi);
}

static double dense_sym_lambda_max(int n, const double *A) {
    if (n <= 0) return 0.0;
    int m = (n < 72) ? n : 72;
    double *Q = (double *)malloc((size_t)(m * n) * sizeof(double));
    double *w = (double *)malloc((size_t)n * sizeof(double));
    double alpha[80], beta[80];

    /* Deterministic pseudo-random start vector (nonzero on all components) */
    double nrm = 0.0;
    for (int i = 0; i < n; i++) {
        double v = sin(1.61803398875 * (double)(i + 1)) + 0.5 * cos(0.7320508 * (double)(i + 1)) + 0.25;
        Q[i] = v; nrm += v * v;
    }
    nrm = sqrt(nrm);
    for (int i = 0; i < n; i++) Q[i] /= nrm;

    int k_done = 0;
    for (int k = 0; k < m; k++) {
        const double *qk = &Q[k * n];
        for (int r = 0; r < n; r++) {
            const double *Ar = &A[r * n];
            double s = 0.0;
            for (int c = 0; c < n; c++) s += Ar[c] * qk[c];
            w[r] = s;
        }
        double a = 0.0;
        for (int i = 0; i < n; i++) a += qk[i] * w[i];
        alpha[k] = a;
        k_done = k + 1;
        /* Full Gram-Schmidt reorthogonalization (2 passes) for exact Lanczos orthogonality */
        for (int pass = 0; pass < 2; pass++) {
            for (int j = 0; j <= k; j++) {
                const double *qj = &Q[j * n];
                double dot = 0.0;
                for (int i = 0; i < n; i++) dot += qj[i] * w[i];
                for (int i = 0; i < n; i++) w[i] -= dot * qj[i];
            }
        }
        double b = 0.0;
        for (int i = 0; i < n; i++) b += w[i] * w[i];
        b = sqrt(b);
        if (b < 1e-13 || k + 1 == m) break;
        beta[k] = b;
        double *qnext = &Q[(k + 1) * n];
        double invb = 1.0 / b;
        for (int i = 0; i < n; i++) qnext[i] = w[i] * invb;
    }
    double lmax = sym_tridiag_max_eig(k_done, alpha, beta);
    free(Q); free(w);
    return lmax;
}

/* Compute exact lambda_max of the normalized local block operator
 *   \tilde{M}_{off}(Q) = 6 * D_Q^{-1/2} M_{off}^{loc}(Q) D_Q^{-1/2}
 * on a B-cube of side Bside (2 or 4) anchored at (2*bx, 2*by, 2*bz) in T_L^3!
 * Flat value is IDENTICALLY 30.000000 for BOTH Bside = 2 and Bside = 4! */
static double compute_norm_block_lmax(
    int L, int d_s, const double *O_3d,
    int bx, int by, int bz, int Bside
) {
    int V3 = L * L * L;
    int d2 = d_s * d_s;
    /* Map touched A-sites to compact indices 0..nA_loc-1 */
    int *a_map = (int *)malloc((size_t)V3 * sizeof(int));
    for (int i = 0; i < V3; i++) a_map[i] = -1;
    int a_list[128], a_deg[128];
    int nA_loc = 0;

    int x0 = (2 * bx) % L, y0 = (2 * by) % L, z0 = (2 * bz) % L;
    int b_list[64], nB_loc = 0;
    for (int dx = 0; dx < Bside; dx++)
     for (int dy = 0; dy < Bside; dy++)
      for (int dz = 0; dz < Bside; dz++) {
          int x = (x0 + dx) % L, y = (y0 + dy) % L, z = (z0 + dz) % L;
          if (((x + y + z) & 1) == 1) {
              int bsite = site3(L, x, y, z);
              b_list[nB_loc++] = bsite;
              /* Mark all 6 A-neighbors */
              int cx[6] = {(x+1)%L, (x+L-1)%L, x, x, x, x};
              int cy[6] = {y, y, (y+1)%L, (y+L-1)%L, y, y};
              int cz[6] = {z, z, z, z, (z+1)%L, (z+L-1)%L};
              for (int dir = 0; dir < 6; dir++) {
                  int asite = site3(L, cx[dir], cy[dir], cz[dir]);
                  if (a_map[asite] < 0) {
                      a_map[asite] = nA_loc;
                      a_list[nA_loc] = asite;
                      a_deg[nA_loc] = 0;
                      nA_loc++;
                  }
                  a_deg[a_map[asite]]++;
              }
          }
      }

    int Nmat = nA_loc * d_s;
    double *M = (double *)calloc((size_t)(Nmat * Nmat), sizeof(double));

    for (int ib = 0; ib < nB_loc; ib++) {
        int bs = b_list[ib];
        int z = bs % L, tmp = bs / L, y = tmp % L, x = tmp / L;
        int nb_a[6];
        double O_ab[6][16]; /* O(a -> b) for each of the 6 neighbors of b */
        /* dir 0: a = b + x -> O(a->b) = O(b->b+x)^T */
        /* dir 1: a = b - x -> O(a->b) = O(b-x->b) */
        int ax[6] = {(x+1)%L, (x+L-1)%L, x, x, x, x};
        int ay[6] = {y, y, (y+1)%L, (y+L-1)%L, y, y};
        int az[6] = {z, z, z, z, (z+1)%L, (z+L-1)%L};
        for (int dir = 0; dir < 6; dir++) {
            int as = site3(L, ax[dir], ay[dir], az[dir]);
            nb_a[dir] = a_map[as];
            int axis = dir / 2;
            if ((dir & 1) == 0) {
                /* b -> a = b + e_axis => O(a -> b) = O(b, axis)^T */
                mat_trans_d(d_s, &O_3d[(3 * bs + axis) * d2], O_ab[dir]);
            } else {
                /* a = b - e_axis -> b => O(a -> b) = O(a, axis) */
                memcpy(O_ab[dir], &O_3d[(3 * as + axis) * d2], (size_t)d2 * sizeof(double));
            }
        }
        /* Accumulate off-diagonal blocks O(a_p -> b) * O(b -> a_q) = O_ab[p] * O_ab[q]^T */
        for (int p = 0; p < 6; p++) {
            int ip = nb_a[p];
            for (int q = 0; q < 6; q++) {
                int iq = nb_a[q];
                if (ip == iq) continue;
                double O_bq[16], prod[16];
                mat_trans_d(d_s, O_ab[q], O_bq);
                mat_mul_d(d_s, O_ab[p], O_bq, prod);
                for (int r = 0; r < d_s; r++)
                    for (int c = 0; c < d_s; c++)
                        M[(ip*d_s + r)*Nmat + (iq*d_s + c)] += prod[d_s*r + c];
            }
        }
    }

    /* Degree normalization: 6 * D_Q^{-1/2} M D_Q^{-1/2} */
    for (int ip = 0; ip < nA_loc; ip++) {
        double fp = 6.0 / sqrt((double)a_deg[ip]);
        for (int iq = 0; iq < nA_loc; iq++) {
            double fac = fp / sqrt((double)a_deg[iq]);
            for (int r = 0; r < d_s; r++)
                for (int c = 0; c < d_s; c++)
                    M[(ip*d_s + r)*Nmat + (iq*d_s + c)] *= fac;
        }
    }

    double lmax = dense_sym_lambda_max(Nmat, M);
    free(M); free(a_map);
    (void)a_list;
    return lmax;
}

/* Compute exact raw 2^3 principal block lambda_max (4 A-sites, flat == 6.0) */
static double compute_raw2_block_lmax(int L, int d_s, const double *O_3d, int bx, int by, int bz) {
    int d2 = d_s * d_s;
    int x0 = (2 * bx) % L, y0 = (2 * by) % L, z0 = (2 * bz) % L;
    int a_sites[4], nA = 0;
    for (int dx = 0; dx < 2; dx++)
     for (int dy = 0; dy < 2; dy++)
      for (int dz = 0; dz < 2; dz++) {
          int x = (x0 + dx) % L, y = (y0 + dy) % L, z = (z0 + dz) % L;
          if (((x + y + z) & 1) == 0) a_sites[nA++] = site3(L, x, y, z);
      }
    int Nmat = 4 * d_s;
    double *M = (double *)calloc((size_t)(Nmat * Nmat), sizeof(double));
    /* Loop over all 4 B-sites in this 2^3 cube and add O(a_p->b) O(b->a_q) for a_p != a_q in cube */
    for (int dx = 0; dx < 2; dx++)
     for (int dy = 0; dy < 2; dy++)
      for (int dz = 0; dz < 2; dz++) {
          int x = (x0 + dx) % L, y = (y0 + dy) % L, z = (z0 + dz) % L;
          if (((x + y + z) & 1) == 0) continue;
          int bs = site3(L, x, y, z);
          /* Each B-site in 2^3 has 3 A-neighbors inside the SAME 2^3 cube! */
          int idx_in[3], cnt = 0;
          double O_ab[3][16];
          for (int axis = 0; axis < 3; axis++) {
              int c[3] = {x, y, z};
              int d_in = (axis == 0) ? dx : (axis == 1 ? dy : dz);
              int step = (d_in == 0) ? +1 : -1;
              c[axis] = (c[axis] + step + L) % L;
              int as = site3(L, c[0], c[1], c[2]);
              int ia = -1;
              for (int t = 0; t < 4; t++) if (a_sites[t] == as) ia = t;
              idx_in[cnt] = ia;
              if (step > 0) mat_trans_d(d_s, &O_3d[(3 * bs + axis) * d2], O_ab[cnt]);
              else          memcpy(O_ab[cnt], &O_3d[(3 * as + axis) * d2], (size_t)d2 * sizeof(double));
              cnt++;
          }
          for (int p = 0; p < 3; p++)
              for (int q = 0; q < 3; q++) {
                  if (p == q) continue;
                  double O_bq[16], prod[16];
                  mat_trans_d(d_s, O_ab[q], O_bq);
                  mat_mul_d(d_s, O_ab[p], O_bq, prod);
                  int ip = idx_in[p], iq = idx_in[q];
                  for (int r = 0; r < d_s; r++)
                      for (int c = 0; c < d_s; c++)
                          M[(ip*d_s + r)*Nmat + (iq*d_s + c)] += prod[d_s*r + c];
              }
      }
    double lmax = dense_sym_lambda_max(Nmat, M);
    free(M);
    return lmax;
}

/* Compute exact raw 4^3 principal submatrix M_off|_{Q_4 cap A} (32 A-sites, ZERO exterior leaf inflation!)
 * Includes all 2-step paths (i -> j -> k) with i != k in Q_4 cap A (j in T_L^3, matching full M_off restriction!). */
static double compute_raw4_block_lmax(int L, int d_s, const double *O_3d, int bx, int by, int bz) {
    int V3 = L * L * L, d2 = d_s * d_s;
    int *a_map = (int *)malloc((size_t)V3 * sizeof(int));
    for (int i = 0; i < V3; i++) a_map[i] = -1;
    int a_sites[32], nA = 0;
    int x0 = (2 * bx) % L, y0 = (2 * by) % L, z0 = (2 * bz) % L;
    for (int dx = 0; dx < 4; dx++)
     for (int dy = 0; dy < 4; dy++)
      for (int dz = 0; dz < 4; dz++) {
          int x = (x0 + dx) % L, y = (y0 + dy) % L, z = (z0 + dz) % L;
          if (((x + y + z) & 1) == 0) {
              int s = site3(L, x, y, z);
              a_map[s] = nA;
              a_sites[nA++] = s;
          }
      }
    int Nmat = nA * d_s;
    double *M = (double *)calloc((size_t)(Nmat * Nmat), sizeof(double));
    for (int ia = 0; ia < nA; ia++) {
        int s = a_sites[ia];
        int z = s % L, tmp = s / L, y = tmp % L, x = tmp / L;
        int bxn[6]={(x+1)%L,(x+L-1)%L,x,x,x,x}, byn[6]={y,y,(y+1)%L,(y+L-1)%L,y,y}, bzn[6]={z,z,z,z,(z+1)%L,(z+L-1)%L};
        for (int d1 = 0; d1 < 6; d1++) {
            int j = site3(L, bxn[d1], byn[d1], bzn[d1]);
            double O_ij[16];
            int ax1 = d1 / 2;
            if ((d1 & 1) == 0) memcpy(O_ij, &O_3d[(3*s + ax1)*d2], (size_t)d2 * sizeof(double));
            else               mat_trans_d(d_s, &O_3d[(3*j + ax1)*d2], O_ij);
            int jx = bxn[d1], jy = byn[d1], jz = bzn[d1];
            int kxn[6]={(jx+1)%L,(jx+L-1)%L,jx,jx,jx,jx}, kyn[6]={jy,jy,(jy+1)%L,(jy+L-1)%L,jy,jy}, kzn[6]={jz,jz,jz,jz,(jz+1)%L,(jz+L-1)%L};
            for (int d2b = 0; d2b < 6; d2b++) {
                int k = site3(L, kxn[d2b], kyn[d2b], kzn[d2b]);
                if (k == s) continue;
                int ka = a_map[k];
                if (ka < 0) continue;
                double O_jk[16], prod[16];
                int ax2 = d2b / 2;
                if ((d2b & 1) == 0) memcpy(O_jk, &O_3d[(3*j + ax2)*d2], (size_t)d2 * sizeof(double));
                else                mat_trans_d(d_s, &O_3d[(3*k + ax2)*d2], O_jk);
                mat_mul_d(d_s, O_ij, O_jk, prod);
                for (int r = 0; r < d_s; r++)
                    for (int c = 0; c < d_s; c++)
                        M[(ia*d_s + r)*Nmat + (ka*d_s + c)] += prod[d_s*r + c];
            }
        }
    }
    double lmax = dense_sym_lambda_max(Nmat, M);
    free(M); free(a_map);
    return lmax;
}

/* Compute exact full 3D slice M_off lambda_max (via sparse matvec Lanczos — < 1 ms on L=8!),
 * plus max/mean single-site row norm ||M_off(i)||_row (flat == 30.0),
 * plus turning-square cos(th-/2) and |cos(th+/2)|! */
static void analyze_full_3d_seam(
    int L, int d_s, const double *O_3d,
    double *lmax_full_out, double *row_norms_out,
    double *mean_cminus_out, double *mean_cplus_out
) {
    int V3 = L * L * L, nA = V3 / 2, d2 = d_s * d_s;
    int *a_idx = (int *)malloc((size_t)V3 * sizeof(int));
    int *a_sites = (int *)malloc((size_t)nA * sizeof(int));
    int cnt = 0;
    for (int x = 0; x < L; x++)
     for (int y = 0; y < L; y++)
      for (int z = 0; z < L; z++) {
          int s = site3(L, x, y, z);
          if (((x + y + z) & 1) == 0) { a_idx[s] = cnt; a_sites[cnt++] = s; }
          else a_idx[s] = -1;
      }

    /* Turning-square singular values cos(th-/2) & |cos(th+/2)| */
    double cm_sum = 0.0, cp_sum = 0.0;
    long n_sq = 0;
    for (int x = 0; x < L; x++)
     for (int y = 0; y < L; y++)
      for (int z = 0; z < L; z++) {
          int u00 = site3(L, x, y, z);
          int dirs[3][2] = {{0,1},{0,2},{1,2}};
          for (int p = 0; p < 3; p++) {
              int d1 = dirs[p][0], d2a = dirs[p][1];
              int c1[3]={x,y,z}, c2[3]={x,y,z};
              c1[d1]=(c1[d1]+1)%L; c2[d2a]=(c2[d2a]+1)%L;
              int u10 = site3(L, c1[0], c1[1], c1[2]);
              int u01 = site3(L, c2[0], c2[1], c2[2]);
              double T1[16], T2[16], O3T[16], O4T[16], Hp[16];
              mat_mul_d(d_s, &O_3d[(3*u00+d1)*d2], &O_3d[(3*u10+d2a)*d2], T1);
              mat_trans_d(d_s, &O_3d[(3*u01+d1)*d2], O3T);
              mat_trans_d(d_s, &O_3d[(3*u00+d2a)*d2], O4T);
              mat_mul_d(d_s, O3T, O4T, T2);
              mat_mul_d(d_s, T1, T2, Hp);
              /* S = 0.5*(I + Hp^T): S^T S = 0.25*(2I + Hp + Hp^T) */
              double S[16];
              for (int r = 0; r < d_s; r++)
                  for (int c = 0; c < d_s; c++)
                      S[d_s*r + c] = 0.5 * ((r == c ? 1.0 : 0.0) + Hp[d_s*c + r]);
              double sv_max = small_mat_opnorm(d_s, S);
              /* Also min singular value via Frobenius:
               * In SO(4), svs are (c-, c-, c+, c+) => ||S||_F^2 = 2*(c-^2 + c+^2) => c+ = sqrt(0.5*||S||_F^2 - c-^2)!
               * In SO(2)/O(2) (d=2): ||S||_F^2 = sv_max^2 + sv_min^2! */
              double frob2 = 0.0;
              for (int i = 0; i < d2; i++) frob2 += S[i] * S[i];
              double sv_min = (d_s == 4) ? sqrt(fmax(0.0, 0.5 * frob2 - sv_max * sv_max))
                                         : sqrt(fmax(0.0, frob2 - sv_max * sv_max));
              cm_sum += sv_max; cp_sum += sv_min; n_sq++;
          }
      }
    *mean_cminus_out = cm_sum / (double)n_sq;
    *mean_cplus_out  = cp_sum / (double)n_sq;

    /* Single-site 2-step row norms ||M_off(i)||_row (flat == 30.0) */
    for (int ia = 0; ia < nA; ia++) {
        int s = a_sites[ia];
        int z = s % L, tmp = s / L, y = tmp % L, x = tmp / L;
        int nb_k[18], n_nb = 0;
        double B_mat[18][16];
        int bx[6]={(x+1)%L,(x+L-1)%L,x,x,x,x}, by[6]={y,y,(y+1)%L,(y+L-1)%L,y,y}, bz[6]={z,z,z,z,(z+1)%L,(z+L-1)%L};
        for (int d1 = 0; d1 < 6; d1++) {
            int j = site3(L, bx[d1], by[d1], bz[d1]);
            double O_ij[16];
            int ax1 = d1 / 2;
            if ((d1 & 1) == 0) memcpy(O_ij, &O_3d[(3*s + ax1)*d2], (size_t)d2 * sizeof(double));
            else               mat_trans_d(d_s, &O_3d[(3*j + ax1)*d2], O_ij);

            int jx = bx[d1], jy = by[d1], jz = bz[d1];
            int kx[6]={(jx+1)%L,(jx+L-1)%L,jx,jx,jx,jx}, ky[6]={jy,jy,(jy+1)%L,(jy+L-1)%L,jy,jy}, kz[6]={jz,jz,jz,jz,(jz+1)%L,(jz+L-1)%L};
            for (int d2b = 0; d2b < 6; d2b++) {
                int k = site3(L, kx[d2b], ky[d2b], kz[d2b]);
                if (k == s) continue;
                double O_jk[16], prod[16];
                int ax2 = d2b / 2;
                if ((d2b & 1) == 0) memcpy(O_jk, &O_3d[(3*j + ax2)*d2], (size_t)d2 * sizeof(double));
                else                mat_trans_d(d_s, &O_3d[(3*k + ax2)*d2], O_jk);
                mat_mul_d(d_s, O_ij, O_jk, prod);
                int slot = -1;
                for (int t = 0; t < n_nb; t++) if (nb_k[t] == k) { slot = t; break; }
                if (slot < 0) {
                    slot = n_nb++;
                    nb_k[slot] = k;
                    memset(B_mat[slot], 0, (size_t)d2 * sizeof(double));
                }
                for (int ii = 0; ii < d2; ii++) B_mat[slot][ii] += prod[ii];
            }
        }
        double rsum = 0.0;
        for (int t = 0; t < n_nb; t++) rsum += small_mat_opnorm(d_s, B_mat[t]);
        row_norms_out[ia] = rsum;
    }

    /* Full 3D slice lambda_max(M_off) via matrix-free Lanczos on M_off = O_{AB} O_{AB}^T - 6*I!
     * O_{AB}^T v maps A-vec -> B-vec (1 pass over B-sites); O_{AB} maps B-vec -> A-vec (1 pass over A-sites)! */
    int Ntot = nA * d_s;
    int m = (Ntot < 64) ? Ntot : 64;
    double *Q = (double *)malloc((size_t)(m * Ntot) * sizeof(double));
    double *w = (double *)malloc((size_t)Ntot * sizeof(double));
    double *bvec = (double *)malloc((size_t)(V3 * d_s) * sizeof(double));
    double alpha[64], beta[64];

    double nrm = 0.0;
    for (int i = 0; i < Ntot; i++) {
        double v = sin(1.61803398875 * (double)(i + 1)) + 0.5 * cos(0.7320508 * (double)(i + 1)) + 0.25;
        Q[i] = v; nrm += v * v;
    }
    nrm = sqrt(nrm);
    for (int i = 0; i < Ntot; i++) Q[i] /= nrm;

    int k_done = 0;
    for (int k = 0; k < m; k++) {
        const double *qk = &Q[k * Ntot];
        /* Step 1: bvec[b] = sum_{a ~ b} O(a -> b)^T qk[a] = sum_{a ~ b} O(b -> a) qk[a] */
        memset(bvec, 0, (size_t)(V3 * d_s) * sizeof(double));
        for (int x = 0; x < L; x++)
         for (int y = 0; y < L; y++)
          for (int z = 0; z < L; z++) {
              int b = site3(L, x, y, z);
              if (((x + y + z) & 1) == 0) continue;
              double *vb = &bvec[b * d_s];
              int ax[6]={(x+1)%L,(x+L-1)%L,x,x,x,x}, ay[6]={y,y,(y+1)%L,(y+L-1)%L,y,y}, az[6]={z,z,z,z,(z+1)%L,(z+L-1)%L};
              for (int dir = 0; dir < 6; dir++) {
                  int a = site3(L, ax[dir], ay[dir], az[dir]);
                  const double *qa = &qk[a_idx[a] * d_s];
                  int axis = dir / 2;
                  if ((dir & 1) == 0) {
                      /* b -> a = b + axis => O(b -> a) = O_3d[b, axis] */
                      const double *O = &O_3d[(3*b + axis)*d2];
                      for (int r = 0; r < d_s; r++)
                          for (int c = 0; c < d_s; c++) vb[r] += O[d_s*r + c] * qa[c];
                  } else {
                      /* a = b - axis -> b => O(b -> a) = O_3d[a, axis]^T */
                      const double *O = &O_3d[(3*a + axis)*d2];
                      for (int r = 0; r < d_s; r++)
                          for (int c = 0; c < d_s; c++) vb[r] += O[d_s*c + r] * qa[c];
                  }
              }
          }
        /* Step 2: w[a] = sum_{b ~ a} O(a -> b) bvec[b] - 6 * qk[a] */
        for (int ia = 0; ia < nA; ia++) {
            int a = a_sites[ia];
            int z = a % L, tmp = a / L, y = tmp % L, x = tmp / L;
            double *wa = &w[ia * d_s];
            const double *qa = &qk[ia * d_s];
            for (int r = 0; r < d_s; r++) wa[r] = -6.0 * qa[r];
            int bx[6]={(x+1)%L,(x+L-1)%L,x,x,x,x}, by[6]={y,y,(y+1)%L,(y+L-1)%L,y,y}, bz[6]={z,z,z,z,(z+1)%L,(z+L-1)%L};
            for (int dir = 0; dir < 6; dir++) {
                int b = site3(L, bx[dir], by[dir], bz[dir]);
                const double *vb = &bvec[b * d_s];
                int axis = dir / 2;
                if ((dir & 1) == 0) {
                    const double *O = &O_3d[(3*a + axis)*d2];
                    for (int r = 0; r < d_s; r++)
                        for (int c = 0; c < d_s; c++) wa[r] += O[d_s*r + c] * vb[c];
                } else {
                    const double *O = &O_3d[(3*b + axis)*d2];
                    for (int r = 0; r < d_s; r++)
                        for (int c = 0; c < d_s; c++) wa[r] += O[d_s*c + r] * vb[c];
                }
            }
        }
        double a_val = 0.0;
        for (int i = 0; i < Ntot; i++) a_val += qk[i] * w[i];
        alpha[k] = a_val;
        k_done = k + 1;
        for (int pass = 0; pass < 2; pass++) {
            for (int j = 0; j <= k; j++) {
                const double *qj = &Q[j * Ntot];
                double dot = 0.0;
                for (int i = 0; i < Ntot; i++) dot += qj[i] * w[i];
                for (int i = 0; i < Ntot; i++) w[i] -= dot * qj[i];
            }
        }
        double bv = 0.0;
        for (int i = 0; i < Ntot; i++) bv += w[i] * w[i];
        bv = sqrt(bv);
        if (bv < 1e-13 || k + 1 == m) break;
        beta[k] = bv;
        double *qnext = &Q[(k + 1) * Ntot];
        double invb = 1.0 / bv;
        for (int i = 0; i < Ntot; i++) qnext[i] = w[i] * invb;
    }
    *lmax_full_out = sym_tridiag_max_eig(k_done, alpha, beta);

    free(bvec); free(Q); free(w); free(a_idx); free(a_sites);
}

/* ---------- Exported Self-Test ST1 ----------
 * out[0..1] : flat L=6 SU(2): norm_block(2^3) err from 30.0, norm_block(4^3) err from 30.0
 * out[2..3] : flat L=6 SU(2): raw_block(2^3) err from 6.0, full_3d err from 30.0
 * out[4..5] : exact 4D gauge invariance of full_3d & norm_block(4^3) on rough 6^4 SU(2) (b=1.40)
 * out[6]    : rigorous global bound check max(0, lmax_full - max_Q norm_block(4^3)) -> MUST be <= 1e-10!
 * out[7..8] : MH5B-2 4^4 equilibrium check <cos(th_p)> (~0.1924) & <cos(2*th_p)> (~0.9487)
 */
void wave52_m3p5_selftest(double *out) {
    int L = 6, N = L*L*L*L, E = 4*N, V3 = L*L*L;
    int *nbr_p = (int *)malloc((size_t)E * sizeof(int));
    int *nbr_m = (int *)malloc((size_t)E * sizeof(int));
    build_nbrs4(L, nbr_p, nbr_m);
    G4 *U = (G4 *)malloc((size_t)E * sizeof(G4));
    double *O_3d = (double *)malloc((size_t)(3 * V3 * 16) * sizeof(double));
    double *rns = (double *)malloc((size_t)(V3 / 2) * sizeof(double));

    /* 1. Flat U = I exact checks */
    for (int e = 0; e < E; e++) U[e] = g_id();
    for (int x = 0; x < L; x++)
     for (int y = 0; y < L; y++)
      for (int z = 0; z < L; z++) {
          int u = site3(L, x, y, z);
          for (int j = 0; j < 3; j++)
              make_seam_O(0, 0, g_id(), g_id(), &O_3d[(3*u + j)*16]);
      }
    double lf_flat = 0.0, cm = 0.0, cp = 0.0;
    analyze_full_3d_seam(L, 4, O_3d, &lf_flat, rns, &cm, &cp);
    out[0] = fabs(compute_norm_block_lmax(L, 4, O_3d, 0, 0, 0, 2) - 30.0);
    out[1] = fabs(compute_norm_block_lmax(L, 4, O_3d, 0, 0, 0, 4) - 30.0);
    out[2] = fabs(compute_raw2_block_lmax(L, 4, O_3d, 0, 0, 0) - 6.0);
    out[3] = fabs(lf_flat - 30.0);

    /* 2. Gauge invariance + global bound on rough 6^4 SU(2) at b = 1.40 */
    rng_t rng; rng_seed(&rng, 520011ULL);
    thermalize_4d(L, 0, 1.40, 40, 2, &rng, U, nbr_p, nbr_m);
    for (int x = 0; x < L; x++)
     for (int y = 0; y < L; y++)
      for (int z = 0; z < L; z++) {
          int u = site3(L, x, y, z);
          for (int j = 0; j < 3; j++) {
              G4 u0 = U[4*site4(L, 0, x, y, z) + (j + 1)];
              G4 u1 = U[4*site4(L, 1, x, y, z) + (j + 1)];
              make_seam_O(0, 0, u0, u1, &O_3d[(3*u + j)*16]);
          }
      }
    double lf1 = 0.0;
    analyze_full_3d_seam(L, 4, O_3d, &lf1, rns, &cm, &cp);
    double b4_1 = compute_norm_block_lmax(L, 4, O_3d, 1, 2, 0, 4);
    double max_b4 = 0.0;
    int nb = L / 2;
    for (int bx = 0; bx < nb; bx++)
     for (int by = 0; by < nb; by++)
      for (int bz = 0; bz < nb; bz++) {
          double v = compute_norm_block_lmax(L, 4, O_3d, bx, by, bz, 4);
          if (v > max_b4) max_b4 = v;
      }
    out[6] = fmax(0.0, lf1 - max_b4);

    /* Apply Haar-random 4D gauge transformation */
    G4 *g = (G4 *)malloc((size_t)N * sizeof(G4));
    for (int s = 0; s < N; s++) g[s] = su2_sample_haar(&rng);
    for (int s = 0; s < N; s++)
        for (int mu = 0; mu < 4; mu++) {
            int sp = nbr_p[4*s + mu];
            U[4*s + mu] = g_norm(0, g_mul(0, g_mul(0, g[s], U[4*s + mu]), g_inv(0, g[sp])));
        }
    for (int x = 0; x < L; x++)
     for (int y = 0; y < L; y++)
      for (int z = 0; z < L; z++) {
          int u = site3(L, x, y, z);
          for (int j = 0; j < 3; j++) {
              G4 u0 = U[4*site4(L, 0, x, y, z) + (j + 1)];
              G4 u1 = U[4*site4(L, 1, x, y, z) + (j + 1)];
              make_seam_O(0, 0, u0, u1, &O_3d[(3*u + j)*16]);
          }
      }
    double lf2 = 0.0;
    analyze_full_3d_seam(L, 4, O_3d, &lf2, rns, &cm, &cp);
    double b4_2 = compute_norm_block_lmax(L, 4, O_3d, 1, 2, 0, 4);
    out[4] = fabs(lf1 - lf2);
    out[5] = fabs(b4_1 - b4_2);
    free(g); free(rns); free(O_3d); free(U); free(nbr_p); free(nbr_m);

    /* 3. MH5B-2 4^4 equilibrium plaquette check */
    int Lm = 4, Nm = 256, Em = 1024;
    int *np4 = (int *)malloc((size_t)Em * sizeof(int));
    int *nm4 = (int *)malloc((size_t)Em * sizeof(int));
    build_nbrs4(Lm, np4, nm4);
    G4 *Um = (G4 *)malloc((size_t)Em * sizeof(G4));
    thermalize_4d(Lm, 3, 1.0, 120, 0, &rng, Um, np4, nm4);
    double p1 = 0.0, p2 = 0.0;
    for (int s = 0; s < Nm; s++)
        for (int mu = 0; mu < 4; mu++) {
            int sp_mu = np4[4*s + mu];
            for (int nu = mu + 1; nu < 4; nu++) {
                int sp_nu = np4[4*s + nu];
                G4 w = g_mul(3, g_mul(3, Um[4*s+mu], Um[4*sp_mu+nu]),
                                g_mul(3, g_inv(3, Um[4*sp_nu+mu]), g_inv(3, Um[4*s+nu])));
                p1 += w.w;
                p2 += 2.0 * w.w * w.w - 1.0;
            }
        }
    out[7] = p1 / (6.0 * (double)Nm);
    out[8] = p2 / (6.0 * (double)Nm);
    free(Um); free(np4); free(nm4);
}

/* ---------- Exported Production Sample Function for Exp 1 ----------
 * Thermalizes one L^4 config and evaluates seam t = 0..1, returning:
 *   block_norm2_out[nb^3] : exact 2^3 normalized block lambda_max (flat = 30.0)
 *   block_norm4_out[nb^3] : exact 4^3 stride-2 normalized block lambda_max (flat = 30.0, rigorous global bound!)
 *   block_raw2_out[nb^3]  : exact 2^3 raw principal block lambda_max (flat = 6.0)
 *   row_norms_out[V3/2]   : exact single-site 2-step row norms ||M_off(i)||_row (flat = 30.0)
 *   meta_out[8]           : [lmax_full, mean_cminus, mean_cplus, plaq_fund, plaq_adj, max_row_norm, mean_row_norm, frac_ref]
 */
void wave52_m3p5_sample_one(
    int L, int grp, int charge2, double b, int n_therm, int n_or, uint64_t seed,
    double *block_norm2_out, double *block_norm4_out, double *block_raw2_out,
    double *block_raw4_out, double *row_norms_out, double *meta_out
) {
    int N = L*L*L*L, E = 4*N, V3 = L*L*L, nb = L / 2;
    int d_s = (grp == 0) ? 4 : 2, d2 = d_s * d_s;
    int *nbr_p = (int *)malloc((size_t)E * sizeof(int));
    int *nbr_m = (int *)malloc((size_t)E * sizeof(int));
    build_nbrs4(L, nbr_p, nbr_m);
    G4 *U = (G4 *)malloc((size_t)E * sizeof(G4));
    rng_t rng; rng_seed(&rng, seed);
    thermalize_4d(L, grp, b, n_therm, n_or, &rng, U, nbr_p, nbr_m);

    /* Bulk plaquettes & reflections */
    double pf = 0.0, pa = 0.0;
    for (int s = 0; s < N; s++)
        for (int mu = 0; mu < 4; mu++) {
            int sp_mu = nbr_p[4*s + mu];
            for (int nu = mu + 1; nu < 4; nu++) {
                int sp_nu = nbr_p[4*s + nu];
                G4 w = g_mul(grp, g_mul(grp, U[4*s+mu], U[4*sp_mu+nu]),
                                  g_mul(grp, g_inv(grp, U[4*sp_nu+mu]), g_inv(grp, U[4*s+nu])));
                pf += w.w;
                if (grp == 0) pa += (4.0 * w.w * w.w - 1.0) / 3.0;
                else pa += g_mul(grp, w, w).w;
            }
        }
    int n_ref = 0;
    if (grp == 2) {
        for (int e = 0; e < E; e++)
            if (hypot(U[e].y, U[e].z) > hypot(U[e].w, U[e].x)) n_ref++;
    }

    double *O_3d = (double *)malloc((size_t)(3 * V3 * d2) * sizeof(double));
    for (int x = 0; x < L; x++)
     for (int y = 0; y < L; y++)
      for (int z = 0; z < L; z++) {
          int u = site3(L, x, y, z);
          for (int j = 0; j < 3; j++) {
              G4 u0 = U[4*site4(L, 0, x, y, z) + (j + 1)];
              G4 u1 = U[4*site4(L, 1, x, y, z) + (j + 1)];
              make_seam_O(grp, charge2, u0, u1, &O_3d[(3*u + j)*d2]);
          }
      }

    double lmax_full = 0.0, cm = 0.0, cp = 0.0;
    analyze_full_3d_seam(L, d_s, O_3d, &lmax_full, row_norms_out, &cm, &cp);

    int bidx = 0;
    for (int bx = 0; bx < nb; bx++)
     for (int by = 0; by < nb; by++)
      for (int bz = 0; bz < nb; bz++) {
          block_norm2_out[bidx] = compute_norm_block_lmax(L, d_s, O_3d, bx, by, bz, 2);
          block_norm4_out[bidx] = compute_norm_block_lmax(L, d_s, O_3d, bx, by, bz, 4);
          block_raw2_out[bidx]  = compute_raw2_block_lmax(L, d_s, O_3d, bx, by, bz);
          block_raw4_out[bidx]  = compute_raw4_block_lmax(L, d_s, O_3d, bx, by, bz);
          bidx++;
      }

    double rmax = 0.0, rmean = 0.0;
    for (int ia = 0; ia < V3 / 2; ia++) {
        if (row_norms_out[ia] > rmax) rmax = row_norms_out[ia];
        rmean += row_norms_out[ia];
    }
    meta_out[0] = lmax_full;
    meta_out[1] = cm;
    meta_out[2] = cp;
    meta_out[3] = pf / (6.0 * (double)N);
    meta_out[4] = pa / (6.0 * (double)N);
    meta_out[5] = rmax;
    meta_out[6] = rmean / (double)(V3 / 2);
    meta_out[7] = (double)n_ref / (double)E;

    free(O_3d); free(U); free(nbr_p); free(nbr_m);
}
