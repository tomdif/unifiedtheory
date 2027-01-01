/*
 * _wave53_5cube_seed_kernel.c
 *
 * Wave 53 Mechanism Discovery Lab — Experiment 1:
 *   Direct Exact 2-Slice Open 5^3 Finite-Seed Benchmark of OpenAI #176 §4 Eq. (7):
 *     ||C_2||_{HS}^2 / t_2^2 <= 0.00267929
 *   under d\nu_2(X_1, X_2) \propto D(X_1, X_2) d\mu_{3D}^{(b)}(X_1) d\mu_{3D}^{(b)}(X_2)
 *   on a periodic 5^3 spatial torus (125 sites, 375 edges, 375 plaquettes, 750 1x2 rects,
 *   75 straight length-5 spatial winding loops), with exact temporal gauge q_x == I
 *   (verified in ST1 against explicit Haar-integrated temporal links Q!).
 *
 * Unified 4-model support:
 *   grp = 0: 4D SU(2)
 *   grp = 1: KT-1 4D compact U(1)
 *   grp = 2: KT-2 TRUE 4D O(2) (patched sample_vonmises(r < 0.05))
 *   grp = 3: MH5B-2 (S = -sum (0.2 cos th + 10.0 cos 2th), exact 2-harmonic HB rejection)
 *
 * Uses exact separable 3D 5-point DFT for exact translation-averaged covariances across
 * all 125 displacements Delta in (Z/5Z)^3, plus exact stratified 2-plaquette edge-disjoint
 * pair measurement for vacuum-cloud dressing & 2-particle convergence verification.
 *
 * Strictly inside /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp/.
 * Compile:
 *   cc -O3 -march=native -shared -fPIC -Wall -Wextra -Werror \
 *      -o _wave53_5cube_seed_kernel.so _wave53_5cube_seed_kernel.c -lm
 */

#include <math.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846264338327950288
#endif

#define L3 5
#define NS 125
#define NE 375
#define NCH 24
/* Channel layout per site x in 5^3 (ALL exact Haar-orthonormal E_Haar[Psi^2] = 1):
 *  0..2  : pl_fund (xy, xz, yz): SU(2)=2w, U(1)/MH5B2=sqrt(2)w, O(2)=2w
 *  3..5  : pl_adj  (xy, xz, yz): SU(2)=4w^2-1, U(1)/MH5B2=sqrt(2)(2w^2-1), O(2)=2(w^2-x^2)
 *  6..8  : pl_sin1 (xy, xz, yz): U(1)/MH5B2=sqrt(2)x, O(2)=det (-1)^s, SU(2)=0
 *  9..11 : pl_sin2 (xy, xz, yz): U(1)/MH5B2=sqrt(2)(2wx), SU(2)/O(2)=0
 * 12..17 : rect_fund (6 orientations: xy21,xy12, xz21,xz12, yz21,yz12):
 *          SU(2)=2w, U(1)/MH5B2=sqrt(2)w, O(2)=2w
 * 18..23 : rect_extra (6 orientations):
 *          U(1)=sqrt(2)x (sin1), O(2)=det (-1)^s, MH5B2=sqrt(2)(2w^2-1) (cos2), SU(2)=0
 * Note: For MH5B-2 we also accumulate rect_sin2 separately in 6 extra channels -> NCH_TOT = 30!
 */
#define NCH_TOT 30
#define NP5_CH 5
/* P5 winding channels (per axis mu=0,1,2, 25 transverse sites):
 *  0: fund  (SU(2)=2w, U(1)/MH5B2=sqrt(2)w, O(2)=2w)
 *  1: adj   (SU(2)=4w^2-1, U(1)/MH5B2=sqrt(2)(2w^2-1), O(2)=2(w^2-x^2))
 *  2: sin1/det (U(1)/MH5B2=sqrt(2)x, O(2)=(-1)^s, SU(2)=0)
 *  3: sin2  (U(1)/MH5B2=sqrt(2)(2wx), SU(2)/O(2)=0)
 *  4: unused/reserved
 */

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

/* ---------- Unified G4 Algebra ---------- */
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

static G4 g_sample_haar(int grp, rng_t *rng) {
    if (grp == 0) return su2_sample_haar(rng);
    else if (grp == 1 || grp == 3) {
        double th = 2.0 * M_PI * rng_uniform(rng);
        return (G4){cos(th), sin(th), 0.0, 0.0};
    } else {
        double th = 2.0 * M_PI * rng_uniform(rng);
        if (rng_uniform(rng) < 0.5) return (G4){cos(th), sin(th), 0.0, 0.0};
        else return (G4){0.0, 0.0, cos(th), sin(th)};
    }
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
    } else if (grp == 1 || grp == 3) {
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

static G4 mh5b2_sample_hb(rng_t *rng, double k1c, double k1s, double k2c, double k2s) {
    double r1 = hypot(k1c, k1s), psi1 = (r1 > 1e-14) ? atan2(k1s, k1c) : 0.0;
    double r2 = hypot(k2c, k2s), psi2_2 = (r2 > 1e-14) ? atan2(k2s, k2c) : 0.0;
    for (;;) {
        double phi = sample_vonmises(rng, r2);
        double th = 0.5 * (psi2_2 + phi);
        if (rng_uniform(rng) < 0.5) th += M_PI;
        th = wrap_pi(th);
        if (r1 <= 1e-14 || rng_uniform(rng) <= exp(r1 * (cos(th - psi1) - 1.0)))
            return (G4){cos(th), sin(th), 0.0, 0.0};
    }
}

/* ---------- 5^3 Indexing Helpers ---------- */
static inline int s3_idx(int x, int y, int z) {
    return (x * L3 + y) * L3 + z;
}
static inline int p5(int a) { int r = a % L3; return (r < 0) ? r + L3 : r; }

static int nbr_p3[NS][3], nbr_m3[NS][3];
static int geom_ready = 0;

static void init_geom5(void) {
    if (geom_ready) return;
    for (int x = 0; x < L3; x++)
     for (int y = 0; y < L3; y++)
      for (int z = 0; z < L3; z++) {
          int s = s3_idx(x, y, z);
          int c[3] = {x, y, z};
          for (int d = 0; d < 3; d++) {
              int cp[3] = {x, y, z}, cm[3] = {x, y, z};
              cp[d] = (c[d] + 1) % L3;
              cm[d] = (c[d] + L3 - 1) % L3;
              nbr_p3[s][d] = s3_idx(cp[0], cp[1], cp[2]);
              nbr_m3[s][d] = s3_idx(cm[0], cm[1], cm[2]);
          }
      }
    geom_ready = 1;
}

/* Spatial 3D staple sum for link (s, mu) in slice U[NE] */
static inline G4 spatial_staple(int grp, const G4 *U, int s, int mu) {
    G4 K = {0, 0, 0, 0};
    int sp = nbr_p3[s][mu];
    for (int nu = 0; nu < 3; nu++) {
        if (nu == mu) continue;
        /* Forward staple: U_nu(s) * U_mu(s+nu) * U_nu(s+mu)^{-1} */
        int snu = nbr_p3[s][nu];
        G4 sf = g_mul(grp, g_mul(grp, U[3*s + nu], U[3*snu + mu]), g_inv(grp, U[3*sp + nu]));
        K.w += sf.w; K.x += sf.x; K.y += sf.y; K.z += sf.z;
        /* Backward staple: U_nu(s-nu)^{-1} * U_mu(s-nu) * U_nu(s+mu-nu) */
        int sm = nbr_m3[s][nu];
        int spm = nbr_m3[sp][nu];
        G4 sb = g_mul(grp, g_mul(grp, g_inv(grp, U[3*sm + nu]), U[3*sm + mu]), U[3*spm + nu]);
        K.w += sb.w; K.x += sb.x; K.y += sb.y; K.z += sb.z;
    }
    return K;
}

/* One full heat-bath + overrelaxation sweep of the 2-slice open 5^3 measure:
 *   S = -b_mag * sum_{p} Re U_p(X1) - b_mag * sum_{p} Re U_p(X2)
 *       -b_elec * sum_{e} Re(X1_e * X2_e^{-1})
 * If grp == 3 (MH5B-2): uses b1 = 0.2, b2 = 10.0 on spatial (scaled by b_mag>0?1:0) & electric (scaled by b_elec>0?1:0).
 */
static void sweep_2slice(int grp, rng_t *rng, G4 *U1, G4 *U2, double b_mag, double b_elec, int do_or) {
    for (int sl = 0; sl < 2; sl++) {
        G4 *U = (sl == 0) ? U1 : U2;
        const G4 *O = (sl == 0) ? U2 : U1;
        for (int s = 0; s < NS; s++) {
            for (int mu = 0; mu < 3; mu++) {
                int idx = 3*s + mu;
                if (grp == 3) {
                    double k1c = 0.0, k1s = 0.0, k2c = 0.0, k2s = 0.0;
                    double bm1 = (b_mag > 0.0) ? 0.2 * b_mag : 0.0;
                    double bm2 = (b_mag > 0.0) ? 10.0 * b_mag : 0.0;
                    double be1 = (b_elec > 0.0) ? 0.2 * b_elec : 0.0;
                    double be2 = (b_elec > 0.0) ? 10.0 * b_elec : 0.0;
                    if (b_mag > 0.0) {
                        int sp = nbr_p3[s][mu];
                        for (int nu = 0; nu < 3; nu++) {
                            if (nu == mu) continue;
                            int snu = nbr_p3[s][nu];
                            G4 sf = g_mul(3, g_mul(3, U[3*s + nu], U[3*snu + mu]), g_inv(3, U[3*sp + nu]));
                            double c1 = sf.w, s1 = sf.x;
                            k1c += bm1 * c1; k1s += bm1 * s1;
                            k2c += bm2 * (c1*c1 - s1*s1); k2s += bm2 * (2.0*c1*s1);
                            int sm = nbr_m3[s][nu], spm = nbr_m3[sp][nu];
                            G4 sb = g_mul(3, g_mul(3, g_inv(3, U[3*sm + nu]), U[3*sm + mu]), U[3*spm + nu]);
                            c1 = sb.w; s1 = sb.x;
                            k1c += bm1 * c1; k1s += bm1 * s1;
                            k2c += bm2 * (c1*c1 - s1*s1); k2s += bm2 * (2.0*c1*s1);
                        }
                    }
                    if (b_elec > 0.0) {
                        G4 oe = O[idx];
                        double c1 = oe.w, s1 = oe.x;
                        k1c += be1 * c1; k1s += be1 * s1;
                        k2c += be2 * (c1*c1 - s1*s1); k2s += be2 * (2.0*c1*s1);
                    }
                    U[idx] = mh5b2_sample_hb(rng, k1c, k1s, k2c, k2s);
                } else {
                    G4 K = {0, 0, 0, 0};
                    if (b_mag > 0.0) {
                        G4 S = spatial_staple(grp, U, s, mu);
                        K.w += b_mag * S.w; K.x += b_mag * S.x;
                        K.y += b_mag * S.y; K.z += b_mag * S.z;
                    }
                    if (b_elec > 0.0) {
                        G4 oe = O[idx];
                        K.w += b_elec * oe.w; K.x += b_elec * oe.x;
                        K.y += b_elec * oe.y; K.z += b_elec * oe.z;
                    }
                    if (do_or && (grp == 0 || grp == 1)) {
                        double r = (grp == 0) ? sqrt(K.w*K.w + K.x*K.x + K.y*K.y + K.z*K.z) : hypot(K.w, K.x);
                        if (r > 1e-12) {
                            G4 Khat = {K.w/r, K.x/r, K.y/r, K.z/r};
                            U[idx] = g_norm(grp, g_mul(grp, g_mul(grp, Khat, g_inv(grp, U[idx])), Khat));
                        }
                    } else {
                        U[idx] = g_sample_hb(grp, rng, K);
                    }
                }
            }
        }
    }
}

/* Explicit unfixed-Q sweep for ST1 gauge-fixing equivalence check! */
static void sweep_2slice_with_Q(int grp, rng_t *rng, G4 *U1, G4 *U2, G4 *Q, double b_mag, double b_elec) {
    /* Update U1, U2 with temporal links Q */
    for (int sl = 0; sl < 2; sl++) {
        G4 *U = (sl == 0) ? U1 : U2;
        const G4 *O = (sl == 0) ? U2 : U1;
        for (int s = 0; s < NS; s++) {
            for (int mu = 0; mu < 3; mu++) {
                int sp = nbr_p3[s][mu];
                int idx = 3*s + mu;
                G4 K = {0, 0, 0, 0};
                if (b_mag > 0.0) {
                    G4 S = spatial_staple(grp, U, s, mu);
                    K.w += b_mag * S.w; K.x += b_mag * S.x;
                    K.y += b_mag * S.y; K.z += b_mag * S.z;
                }
                /* Electric plaquette: Re(U1_e * Q_{sp} * U2_e^{-1} * Q_s^{-1})
                 * For U1_e: Re(U1_e * (Q_s * U2_e * Q_{sp}^{-1})^{-1}) -> staple = Q_s * U2_e * Q_{sp}^{-1}
                 * For U2_e: Re(U2_e * (Q_s^{-1} * U1_e * Q_{sp})^{-1}) -> staple = Q_s^{-1} * U1_e * Q_{sp}
                 */
                if (b_elec > 0.0) {
                    G4 es;
                    if (sl == 0) es = g_mul(grp, g_mul(grp, Q[s], O[idx]), g_inv(grp, Q[sp]));
                    else         es = g_mul(grp, g_mul(grp, g_inv(grp, Q[s]), O[idx]), Q[sp]);
                    K.w += b_elec * es.w; K.x += b_elec * es.x;
                    K.y += b_elec * es.y; K.z += b_elec * es.z;
                }
                U[idx] = g_sample_hb(grp, rng, K);
            }
        }
    }
    /* Update Q_s: touched by 6 electric plaquettes (3 forward mu, 3 backward mu):
     * Forward (s -> sp): Re(U1_e * Q_{sp} * U2_e^{-1} * Q_s^{-1}) = Re(Q_s * (U2_e * Q_{sp}^{-1} * U1_e^{-1})^{-1})
     *   wait: Re(A * Q_s^{-1}) = Re(Q_s * A^{-1}) -> K gets A = U1_e * Q_{sp} * U2_e^{-1}!
     * Backward (sm -> s): Re(U1_{sm,mu} * Q_s * U2_{sm,mu}^{-1} * Q_{sm}^{-1}) = Re(Q_s * (U2_{sm}^{-1} * Q_{sm}^{-1} * U1_{sm}))
     *   so K gets (U2_{sm}^{-1} * Q_{sm}^{-1} * U1_{sm})^{-1} = U1_{sm}^{-1} * Q_{sm} * U2_{sm}!
     */
    for (int s = 0; s < NS; s++) {
        G4 K = {0, 0, 0, 0};
        for (int mu = 0; mu < 3; mu++) {
            int sp = nbr_p3[s][mu];
            G4 sf = g_mul(grp, g_mul(grp, U1[3*s + mu], Q[sp]), g_inv(grp, U2[3*s + mu]));
            int sm = nbr_m3[s][mu];
            G4 sb = g_mul(grp, g_mul(grp, g_inv(grp, U1[3*sm + mu]), Q[sm]), U2[3*sm + mu]);
            K.w += b_elec * (sf.w + sb.w);
            K.x += b_elec * (sf.x + sb.x);
            K.y += b_elec * (sf.y + sb.y);
            K.z += b_elec * (sf.z + sb.z);
        }
        Q[s] = g_sample_hb(grp, rng, K);
    }
}

/* ---------- Exact 3D 5-Point DFT ---------- */
static double dft5_c[5][5], dft5_s[5][5];
static int dft_ready = 0;
static void init_dft5(void) {
    if (dft_ready) return;
    for (int k = 0; k < 5; k++)
        for (int n = 0; n < 5; n++) {
            double ang = -2.0 * M_PI * (double)(k * n) / 5.0;
            dft5_c[k][n] = cos(ang);
            dft5_s[k][n] = sin(ang);
        }
    dft_ready = 1;
}

/* Forward 3D 5-point DFT of real array in[125] -> (out_r[125], out_i[125]):
 *   out(kx,ky,kz) = sum_{x,y,z} exp(-2pi i (kx*x + ky*y + kz*z)/5) * in(x,y,z)
 */
static void dft3d_real(const double *in, double *out_r, double *out_i) {
    double t1r[NS], t1i[NS], t2r[NS], t2i[NS];
    /* Pass 1: along z */
    for (int x = 0; x < 5; x++)
     for (int y = 0; y < 5; y++) {
         int base = (x * 5 + y) * 5;
         for (int kz = 0; kz < 5; kz++) {
             double sr = 0.0, si = 0.0;
             for (int z = 0; z < 5; z++) {
                 double v = in[base + z];
                 sr += dft5_c[kz][z] * v;
                 si += dft5_s[kz][z] * v;
             }
             t1r[base + kz] = sr;
             t1i[base + kz] = si;
         }
     }
    /* Pass 2: along y */
    for (int x = 0; x < 5; x++)
     for (int kz = 0; kz < 5; kz++) {
         for (int ky = 0; ky < 5; ky++) {
             double sr = 0.0, si = 0.0;
             for (int y = 0; y < 5; y++) {
                 int idx = (x * 5 + y) * 5 + kz;
                 double cr = dft5_c[ky][y], ci = dft5_s[ky][y];
                 sr += cr * t1r[idx] - ci * t1i[idx];
                 si += cr * t1i[idx] + ci * t1r[idx];
             }
             int oidx = (x * 5 + ky) * 5 + kz;
             t2r[oidx] = sr;
             t2i[oidx] = si;
         }
     }
    /* Pass 3: along x */
    for (int ky = 0; ky < 5; ky++)
     for (int kz = 0; kz < 5; kz++) {
         for (int kx = 0; kx < 5; kx++) {
             double sr = 0.0, si = 0.0;
             for (int x = 0; x < 5; x++) {
                 int idx = (x * 5 + ky) * 5 + kz;
                 double cr = dft5_c[kx][x], ci = dft5_s[kx][x];
                 sr += cr * t2r[idx] - ci * t2i[idx];
                 si += cr * t2i[idx] + ci * t2r[idx];
             }
             int oidx = (kx * 5 + ky) * 5 + kz;
             out_r[oidx] = sr;
             out_i[oidx] = si;
         }
     }
}

/* Inverse 3D 5-point DFT of complex (in_r[125], in_i[125]) -> real out[125] (divided by 125^2):
 *   out(dx,dy,dz) = (1/125^2) * Re sum_{k} exp(+2pi i k.d / 5) * in(k)
 * Note: exp(+i ang) has (c, -s).
 */
static void idft3d_to_real(const double *in_r, const double *in_i, double *out) {
    double t1r[NS], t1i[NS], t2r[NS], t2i[NS];
    for (int kx = 0; kx < 5; kx++)
     for (int ky = 0; ky < 5; ky++) {
         int base = (kx * 5 + ky) * 5;
         for (int dz = 0; dz < 5; dz++) {
             double sr = 0.0, si = 0.0;
             for (int kz = 0; kz < 5; kz++) {
                 double cr = dft5_c[kz][dz], ci = -dft5_s[kz][dz];
                 sr += cr * in_r[base + kz] - ci * in_i[base + kz];
                 si += cr * in_i[base + kz] + ci * in_r[base + kz];
             }
             t1r[base + dz] = sr;
             t1i[base + dz] = si;
         }
     }
    for (int kx = 0; kx < 5; kx++)
     for (int dz = 0; dz < 5; dz++) {
         for (int dy = 0; dy < 5; dy++) {
             double sr = 0.0, si = 0.0;
             for (int ky = 0; ky < 5; ky++) {
                 int idx = (kx * 5 + ky) * 5 + dz;
                 double cr = dft5_c[ky][dy], ci = -dft5_s[ky][dy];
                 sr += cr * t1r[idx] - ci * t1i[idx];
                 si += cr * t1i[idx] + ci * t1r[idx];
             }
             int oidx = (kx * 5 + dy) * 5 + dz;
             t2r[oidx] = sr;
             t2i[oidx] = si;
         }
     }
    const double inv_n2 = 1.0 / (double)(NS * NS);
    for (int dy = 0; dy < 5; dy++)
     for (int dz = 0; dz < 5; dz++) {
         for (int dx = 0; dx < 5; dx++) {
             double sr = 0.0;
             for (int kx = 0; kx < 5; kx++) {
                 int idx = (kx * 5 + dy) * 5 + dz;
                 double cr = dft5_c[kx][dx], ci = -dft5_s[kx][dx];
                 sr += cr * t2r[idx] - ci * t2i[idx];
             }
             out[(dx * 5 + dy) * 5 + dz] = sr * inv_n2;
         }
     }
}

/* Compute all 30 local Haar-orthonormal channels on one 5^3 slice U -> F[NCH_TOT][NS]
 * plus P5 winding loops -> P5[3][NP5_CH][25].
 */
static void compute_slice_obs(int grp, const G4 *U, double F[NCH_TOT][NS], double P5[3][NP5_CH][25]) {
    const double SQRT2 = 1.41421356237309504880;
    static const int pl_a[3] = {0, 0, 1};
    static const int pl_b[3] = {1, 2, 2};
    static const int rc_long[6]  = {0, 1, 0, 2, 1, 2};
    static const int rc_short[6] = {1, 0, 2, 0, 2, 1};

    for (int s = 0; s < NS; s++) {
        /* 3 elementary plaquettes */
        for (int p = 0; p < 3; p++) {
            int a = pl_a[p], b = pl_b[p];
            int sa = nbr_p3[s][a], sb = nbr_p3[s][b];
            G4 W = g_mul(grp, g_mul(grp, U[3*s + a], U[3*sa + b]),
                         g_mul(grp, g_inv(grp, U[3*sb + a]), g_inv(grp, U[3*s + b])));
            if (grp == 0) {
                F[p][s]     = 2.0 * W.w;
                F[3 + p][s] = 4.0 * W.w * W.w - 1.0;
                F[6 + p][s] = 0.0;
                F[9 + p][s] = 0.0;
            } else if (grp == 1 || grp == 3) {
                F[p][s]     = SQRT2 * W.w;
                F[3 + p][s] = SQRT2 * (2.0 * W.w * W.w - 1.0);
                F[6 + p][s] = SQRT2 * W.x;
                F[9 + p][s] = SQRT2 * (2.0 * W.w * W.x);
            } else {
                F[p][s]     = 2.0 * W.w;
                F[3 + p][s] = 2.0 * (W.w * W.w - W.x * W.x);
                F[6 + p][s] = (W.w * W.w + W.x * W.x) - (W.y * W.y + W.z * W.z);
                F[9 + p][s] = 0.0;
            }
        }
        /* 6 elementary 1x2 rectangles */
        for (int r = 0; r < 6; r++) {
            int lg = rc_long[r], sh = rc_short[r];
            int s1 = nbr_p3[s][lg];
            int s2 = nbr_p3[s1][lg];
            int ssh = nbr_p3[s][sh];
            int s1sh = nbr_p3[s1][sh];
            /* Path: s ->(lg) s1 ->(lg) s2 ->(sh) s2+sh ->(-lg) s1+sh ->(-lg) s+sh ->(-sh) s */
            G4 top = g_mul(grp, U[3*s + lg], U[3*s1 + lg]);
            G4 right = U[3*s2 + sh];
            G4 bot_inv = g_mul(grp, g_inv(grp, U[3*s1sh + lg]), g_inv(grp, U[3*ssh + lg]));
            G4 W = g_mul(grp, g_mul(grp, top, right), g_mul(grp, bot_inv, g_inv(grp, U[3*s + sh])));
            if (grp == 0) {
                F[12 + r][s] = 2.0 * W.w;
                F[18 + r][s] = 0.0;
                F[24 + r][s] = 0.0;
            } else if (grp == 1) {
                F[12 + r][s] = SQRT2 * W.w;
                F[18 + r][s] = SQRT2 * W.x; /* sin1 */
                F[24 + r][s] = 0.0;
            } else if (grp == 2) {
                F[12 + r][s] = 2.0 * W.w;
                F[18 + r][s] = (W.w * W.w + W.x * W.x) - (W.y * W.y + W.z * W.z); /* det */
                F[24 + r][s] = 0.0;
            } else {
                F[12 + r][s] = SQRT2 * W.w;
                F[18 + r][s] = SQRT2 * (2.0 * W.w * W.w - 1.0); /* cos2 */
                F[24 + r][s] = SQRT2 * (2.0 * W.w * W.x);       /* sin2 */
            }
        }
    }

    /* 75 straight length-5 spatial winding loops P5 */
    for (int mu = 0; mu < 3; mu++) {
        int d1 = (mu == 0) ? 1 : 0;
        int d2 = (mu == 2) ? 1 : 2;
        for (int i1 = 0; i1 < 5; i1++) {
            for (int i2 = 0; i2 < 5; i2++) {
                int c[3] = {0, 0, 0};
                c[d1] = i1; c[d2] = i2;
                G4 W = g_id();
                for (int k = 0; k < 5; k++) {
                    c[mu] = k;
                    int s = s3_idx(c[0], c[1], c[2]);
                    W = g_mul(grp, W, U[3*s + mu]);
                }
                int t_idx = i1 * 5 + i2;
                if (grp == 0) {
                    P5[mu][0][t_idx] = 2.0 * W.w;
                    P5[mu][1][t_idx] = 4.0 * W.w * W.w - 1.0;
                    P5[mu][2][t_idx] = 0.0;
                    P5[mu][3][t_idx] = 0.0;
                    P5[mu][4][t_idx] = 0.0;
                } else if (grp == 1 || grp == 3) {
                    P5[mu][0][t_idx] = SQRT2 * W.w;
                    P5[mu][1][t_idx] = SQRT2 * (2.0 * W.w * W.w - 1.0);
                    P5[mu][2][t_idx] = SQRT2 * W.x;
                    P5[mu][3][t_idx] = SQRT2 * (2.0 * W.w * W.x);
                    P5[mu][4][t_idx] = 0.0;
                } else {
                    P5[mu][0][t_idx] = 2.0 * W.w;
                    P5[mu][1][t_idx] = 2.0 * (W.w * W.w - W.x * W.x);
                    P5[mu][2][t_idx] = (W.w * W.w + W.x * W.x) - (W.y * W.y + W.z * W.z);
                    P5[mu][3][t_idx] = 0.0;
                    P5[mu][4][t_idx] = 0.0;
                }
            }
        }
    }
}

/* ---------- Run One Independent Chain of Exact 2-Slice 5^3 MC ----------
 * Outputs:
 *   means_out[NCH_TOT]: exact sample mean E_2[Psi_ch(X_1)] (symmetrized over X_1 and X_2)
 *   cov_loc_out[NCH_TOT * NCH_TOT * NS]: exact translation-averaged
 *       C_{a,b}(Delta) = (1/125) sum_x (F1[a][x] - m1[a]) * (F2[b][x+Delta] - m2[b])
 *       (symmetrized X_1 <-> X_2!)
 *   cov_p5_out[3 * NP5_CH * NP5_CH * 25]: exact transverse-translation-averaged
 *       C^{P5}_{mu,a,b}(dt1, dt2)
 *   pair2_out[n_pairs * 4]: for each edge-disjoint pair offset (dx,dy,dz,pl2) relative to (0,0,0; pl0=0),
 *       [0]: E_2[F1[0][x]*F1[pl2][x+d]] (symmetrized X1, X2)
 *       [1]: Cov_2(F1[0][x]*F1[pl2][x+d], F2[0][x]*F2[pl2][x+d])
 *       [2]: Cov_2(F1[0][x], F2[0][x])
 *       [3]: Cov_2(F1[0][x], F2[pl2][x+d])
 */
void run_5cube_2slice_chain(
    int grp, double b_mag, double b_elec,
    int n_therm, int n_meas, int n_skip, uint64_t seed,
    int n_pairs, const int *pair_offsets, /* n_pairs * 4: dx, dy, dz, pl2 */
    double *means_out,
    double *cov_loc_out,
    double *cov_p5_out,
    double *pair2_out
) {
    init_geom5();
    init_dft5();
    rng_t rng;
    rng_seed(&rng, seed);

    G4 U1[NE], U2[NE];
    for (int i = 0; i < NE; i++) {
        U1[i] = g_sample_haar(grp, &rng);
        U2[i] = g_sample_haar(grp, &rng);
    }

    for (int t = 0; t < n_therm; t++) {
        sweep_2slice(grp, &rng, U1, U2, b_mag, b_elec, 0);
        if (grp == 0 || grp == 1) sweep_2slice(grp, &rng, U1, U2, b_mag, b_elec, 1);
    }

    double sum_m1[NCH_TOT], sum_m2[NCH_TOT];
    memset(sum_m1, 0, sizeof(sum_m1));
    memset(sum_m2, 0, sizeof(sum_m2));

    double *acc_kr = (double *)calloc((size_t)NCH_TOT * NCH_TOT * NS, sizeof(double));
    double *acc_ki = (double *)calloc((size_t)NCH_TOT * NCH_TOT * NS, sizeof(double));

    double sum_p5_1[3][NP5_CH], sum_p5_2[3][NP5_CH];
    memset(sum_p5_1, 0, sizeof(sum_p5_1));
    memset(sum_p5_2, 0, sizeof(sum_p5_2));
    double acc_p5[3][NP5_CH][NP5_CH][25];
    memset(acc_p5, 0, sizeof(acc_p5));

    double *p2_m1 = (double *)calloc((size_t)n_pairs, sizeof(double));
    double *p2_m2 = (double *)calloc((size_t)n_pairs, sizeof(double));
    double *p2_c12 = (double *)calloc((size_t)n_pairs, sizeof(double));
    double *p2_s11 = (double *)calloc((size_t)n_pairs, sizeof(double));
    double *p2_s12 = (double *)calloc((size_t)n_pairs, sizeof(double));

    /* Precompute shifted site indices for 2-plaquette pairs */
    int *p2_shift = (int *)malloc((size_t)n_pairs * NS * sizeof(int));
    for (int j = 0; j < n_pairs; j++) {
        int dx = pair_offsets[4*j + 0], dy = pair_offsets[4*j + 1], dz = pair_offsets[4*j + 2];
        for (int x = 0; x < 5; x++)
         for (int y = 0; y < 5; y++)
          for (int z = 0; z < 5; z++) {
              int s = s3_idx(x, y, z);
              p2_shift[j * NS + s] = s3_idx(p5(x + dx), p5(y + dy), p5(z + dz));
          }
    }

    double F1[NCH_TOT][NS], F2[NCH_TOT][NS];
    double P5_1[3][NP5_CH][25], P5_2[3][NP5_CH][25];
    double K1r[NCH_TOT][NS], K1i[NCH_TOT][NS], K2r[NCH_TOT][NS], K2i[NCH_TOT][NS];

    /* Determine active channels to skip zero channels cleanly */
    int active[NCH_TOT];
    for (int c = 0; c < NCH_TOT; c++) active[c] = 0;
    if (grp == 0) {
        for (int c = 0; c < 6; c++) active[c] = 1;
        for (int c = 12; c < 18; c++) active[c] = 1;
    } else if (grp == 1) {
        for (int c = 0; c < 24; c++) active[c] = 1;
    } else if (grp == 2) {
        for (int c = 0; c < 9; c++) active[c] = 1;
        for (int c = 12; c < 24; c++) active[c] = 1;
    } else {
        for (int c = 0; c < 30; c++) active[c] = 1;
    }

    int act_list[NCH_TOT], n_act = 0;
    for (int c = 0; c < NCH_TOT; c++) if (active[c]) act_list[n_act++] = c;

    for (int m = 0; m < n_meas; m++) {
        for (int sk = 0; sk < n_skip; sk++) {
            sweep_2slice(grp, &rng, U1, U2, b_mag, b_elec, 0);
            if (grp == 0 || grp == 1) sweep_2slice(grp, &rng, U1, U2, b_mag, b_elec, 1);
        }
        compute_slice_obs(grp, U1, F1, P5_1);
        compute_slice_obs(grp, U2, F2, P5_2);

        for (int ia = 0; ia < n_act; ia++) {
            int c = act_list[ia];
            dft3d_real(F1[c], K1r[c], K1i[c]);
            dft3d_real(F2[c], K2r[c], K2i[c]);
            sum_m1[c] += K1r[c][0] / (double)NS;
            sum_m2[c] += K2r[c][0] / (double)NS;
        }
        /* Accumulate K1[a](k)^* * K2[b](k) for active pairs */
        for (int ia = 0; ia < n_act; ia++) {
            int a = act_list[ia];
            const double *ar = K1r[a], *ai = K1i[a];
            for (int ib = 0; ib < n_act; ib++) {
                int b = act_list[ib];
                const double *br = K2r[b], *bi = K2i[b];
                size_t base = ((size_t)a * NCH_TOT + (size_t)b) * NS;
                double *or_p = acc_kr + base;
                double *oi_p = acc_ki + base;
                for (int k = 0; k < NS; k++) {
                    or_p[k] += ar[k] * br[k] + ai[k] * bi[k];
                    oi_p[k] += ar[k] * bi[k] - ai[k] * br[k];
                }
            }
        }
        /* P5 transverse correlation */
        for (int mu = 0; mu < 3; mu++) {
            for (int a = 0; a < 4; a++) {
                double s1 = 0.0, s2 = 0.0;
                for (int t = 0; t < 25; t++) { s1 += P5_1[mu][a][t]; s2 += P5_2[mu][a][t]; }
                sum_p5_1[mu][a] += s1 / 25.0;
                sum_p5_2[mu][a] += s2 / 25.0;
            }
            for (int a = 0; a < 4; a++) {
                for (int b = 0; b < 4; b++) {
                    for (int i1 = 0; i1 < 5; i1++)
                     for (int i2 = 0; i2 < 5; i2++) {
                         double v1 = P5_1[mu][a][i1*5 + i2];
                         for (int d1 = 0; d1 < 5; d1++)
                          for (int d2 = 0; d2 < 5; d2++) {
                              int j1 = (i1 + d1) % 5, j2 = (i2 + d2) % 5;
                              acc_p5[mu][a][b][d1*5 + d2] += v1 * P5_2[mu][b][j1*5 + j2];
                          }
                     }
                }
            }
        }
        /* Stratified 2-plaquette edge-disjoint pairs (using channel 0 & pl2 = pair_offsets[4*j+3]) */
        for (int j = 0; j < n_pairs; j++) {
            int pl2 = pair_offsets[4*j + 3];
            const int *sh = p2_shift + j * NS;
            double m1 = 0.0, m2 = 0.0, c12 = 0.0, s11 = 0.0, s12 = 0.0;
            for (int s = 0; s < NS; s++) {
                int s2 = sh[s];
                double a1 = F1[0][s], b1 = F1[pl2][s2];
                double a2 = F2[0][s], b2 = F2[pl2][s2];
                double prod1 = a1 * b1;
                double prod2 = a2 * b2;
                m1 += prod1;
                m2 += prod2;
                c12 += prod1 * prod2;
                s11 += a1 * a2;
                s12 += a1 * b2;
            }
            p2_m1[j] += m1 / (double)NS;
            p2_m2[j] += m2 / (double)NS;
            p2_c12[j] += c12 / (double)NS;
            p2_s11[j] += s11 / (double)NS;
            p2_s12[j] += s12 / (double)NS;
        }
    }

    double inv_m = 1.0 / (double)n_meas;
    for (int c = 0; c < NCH_TOT; c++) {
        sum_m1[c] *= inv_m;
        sum_m2[c] *= inv_m;
        means_out[c] = 0.5 * (sum_m1[c] + sum_m2[c]);
    }

    memset(cov_loc_out, 0, (size_t)NCH_TOT * NCH_TOT * NS * sizeof(double));
    double tmp_real[NS];
    for (int ia = 0; ia < n_act; ia++) {
        int a = act_list[ia];
        for (int ib = 0; ib < n_act; ib++) {
            int b = act_list[ib];
            size_t base = ((size_t)a * NCH_TOT + (size_t)b) * NS;
            double kr[NS], ki[NS];
            for (int k = 0; k < NS; k++) {
                kr[k] = acc_kr[base + k] * inv_m;
                ki[k] = acc_ki[base + k] * inv_m;
            }
            idft3d_to_real(kr, ki, tmp_real);
            double sub = sum_m1[a] * sum_m2[b];
            double *dst = cov_loc_out + base;
            for (int d = 0; d < NS; d++) dst[d] = tmp_real[d] - sub;
        }
    }

    memset(cov_p5_out, 0, (size_t)3 * NP5_CH * NP5_CH * 25 * sizeof(double));
    double inv_m25 = inv_m / 25.0;
    for (int mu = 0; mu < 3; mu++) {
        for (int a = 0; a < 4; a++) {
            sum_p5_1[mu][a] *= inv_m;
            sum_p5_2[mu][a] *= inv_m;
        }
        for (int a = 0; a < 4; a++)
         for (int b = 0; b < 4; b++) {
             double sub = sum_p5_1[mu][a] * sum_p5_2[mu][b];
             size_t base = (((size_t)mu * NP5_CH + (size_t)a) * NP5_CH + (size_t)b) * 25;
             for (int d = 0; d < 25; d++) {
                 cov_p5_out[base + d] = acc_p5[mu][a][b][d] * inv_m25 - sub;
             }
         }
    }

    for (int j = 0; j < n_pairs; j++) {
        int pl2 = pair_offsets[4*j + 3];
        double em1 = p2_m1[j] * inv_m, em2 = p2_m2[j] * inv_m;
        pair2_out[4*j + 0] = 0.5 * (em1 + em2);
        pair2_out[4*j + 1] = p2_c12[j] * inv_m - em1 * em2;
        pair2_out[4*j + 2] = p2_s11[j] * inv_m - sum_m1[0] * sum_m2[0];
        pair2_out[4*j + 3] = p2_s12[j] * inv_m - sum_m1[0] * sum_m2[pl2];
    }

    free(acc_kr); free(acc_ki);
    free(p2_m1); free(p2_m2); free(p2_c12); free(p2_s11); free(p2_s12); free(p2_shift);
}

/* ---------- ST1 Self-Test: DFT Exactness + Gauge Fixing Q==I Equivalence ---------- */
void selftest_5cube_dft_and_gauge(double *out) {
    init_geom5();
    init_dft5();
    rng_t rng;
    rng_seed(&rng, 530001ULL);

    /* 1. Verify 3D 5-point DFT cross-correlation vs brute-force O(NS^2) sum */
    double f1[NS], f2[NS], k1r[NS], k1i[NS], k2r[NS], k2i[NS], cr[NS], ci[NS], res_dft[NS];
    for (int s = 0; s < NS; s++) {
        f1[s] = 2.0 * rng_uniform(&rng) - 1.0;
        f2[s] = 2.0 * rng_uniform(&rng) - 1.0;
    }
    dft3d_real(f1, k1r, k1i);
    dft3d_real(f2, k2r, k2i);
    for (int k = 0; k < NS; k++) {
        cr[k] = k1r[k] * k2r[k] + k1i[k] * k2i[k];
        ci[k] = k1r[k] * k2i[k] - k1i[k] * k2r[k];
    }
    idft3d_to_real(cr, ci, res_dft);
    double max_dft_err = 0.0;
    for (int dx = 0; dx < 5; dx++)
     for (int dy = 0; dy < 5; dy++)
      for (int dz = 0; dz < 5; dz++) {
          double bf = 0.0;
          for (int x = 0; x < 5; x++)
           for (int y = 0; y < 5; y++)
            for (int z = 0; z < 5; z++) {
                int s1 = s3_idx(x, y, z);
                int s2 = s3_idx((x + dx)%5, (y + dy)%5, (z + dz)%5);
                bf += f1[s1] * f2[s2];
            }
          bf /= (double)NS;
          double err = fabs(bf - res_dft[s3_idx(dx, dy, dz)]);
          if (err > max_dft_err) max_dft_err = err;
      }
    out[0] = max_dft_err;

    /* 2. Verify unfixed-Q vs fixed Q==I on SU(2) at b=1.05: compare E_2[chi_p] & Cov_2(chi_p(1), chi_p(2)) */
    G4 U1a[NE], U2a[NE], U1b[NE], U2b[NE], Q[NS];
    for (int i = 0; i < NE; i++) {
        U1a[i] = g_id(); U2a[i] = g_id();
        U1b[i] = g_id(); U2b[i] = g_id();
    }
    for (int s = 0; s < NS; s++) Q[s] = g_id();
    for (int t = 0; t < 200; t++) {
        sweep_2slice(0, &rng, U1a, U2a, 1.05, 1.05, 0);
        sweep_2slice_with_Q(0, &rng, U1b, U2b, Q, 1.05, 1.05);
    }
    double ma1=0, ma2=0, ca=0, mb1=0, mb2=0, cb=0;
    double F1[NCH_TOT][NS], F2[NCH_TOT][NS], P5_1[3][NP5_CH][25], P5_2[3][NP5_CH][25];
    int n_m = 600;
    for (int m = 0; m < n_m; m++) {
        sweep_2slice(0, &rng, U1a, U2a, 1.05, 1.05, 0);
        sweep_2slice_with_Q(0, &rng, U1b, U2b, Q, 1.05, 1.05);
        compute_slice_obs(0, U1a, F1, P5_1);
        compute_slice_obs(0, U2a, F2, P5_2);
        for (int p = 0; p < 3; p++)
            for (int s = 0; s < NS; s++) {
                ma1 += F1[p][s]; ma2 += F2[p][s]; ca += F1[p][s]*F2[p][s];
            }
        compute_slice_obs(0, U1b, F1, P5_1);
        compute_slice_obs(0, U2b, F2, P5_2);
        for (int p = 0; p < 3; p++)
            for (int s = 0; s < NS; s++) {
                mb1 += F1[p][s]; mb2 += F2[p][s]; cb += F1[p][s]*F2[p][s];
            }
    }
    double denom = (double)n_m * 3.0 * (double)NS;
    ma1 /= denom; ma2 /= denom; ca = ca / denom - ma1 * ma2;
    mb1 /= denom; mb2 /= denom; cb = cb / denom - mb1 * mb2;
    out[1] = ma1; out[2] = mb1; out[3] = ca; out[4] = cb;
}
