/*
 * _wave54_5cube_full_shells_kernel.c
 *
 * Wave 54 Mechanism Discovery Lab — Experiment 1:
 *   Complete Higher-Shell Open 5^3 Finite-Seed Audit for OpenAI #176 §4 Eqs. (6)-(7):
 *     - Supports BOTH m = 2 (2-slice: X_1, X_2) AND m = 3 (3-slice: X_1, X_2, X_3)!
 *     - Complete mutually Haar-orthonormal spin-network loop basis on 5^3:
 *         * Length 4 (1x1 plaquettes): fund (3), adj (3), spin-3/2 j=3 (3)
 *         * Length 6 (ALL 2,750 simple 6-link loops on 5^3!):
 *             - Planar 1x2 rectangles (6/site = 750)
 *             - Bent L-loops (12/site = 1,500; 2 orthogonal plaquettes sharing an edge)
 *             - Twisted/Chair loops (4/site = 500; Petrie 6-cycles of unit 3-cubes)
 *         * Length 8 (2x2 planar loops): 3/site = 375
 *         * Length 5 (P_5 straight spatial winding loops): 75 loops (fund, adj, sin/det)
 *         * Plus C-odd sin partners for U(1)/MH5B-2 and det partners for TRUE O(2)!
 *     - Exact separable 3D 5-point DFT for zero-approximation translation-averaged
 *       covariances Cov_m(Psi_a(0; X_1), Psi_b(Delta; X_m)) across all 125 Delta in (Z/5Z)^3!
 *
 * Strictly inside /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp/.
 * Compile:
 *   cc -O3 -march=native -shared -fPIC -Wall -Wextra -Werror \
 *      -o _wave54_5cube_full_shells_kernel.so _wave54_5cube_full_shells_kernel.c -lm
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

/* Exact unified channel layout (NCH_TOT = 68 per site, ALL exact E_Haar[Psi^2] = 1):
 *   0..2   : pl_fund   (3) : SU2=2w, U1/MH=sqrt2*w, O2=2w
 *   3..5   : pl_adj    (3) : SU2=4w^2-1, U1/MH=sqrt2*(2w^2-1), O2=2(w^2-x^2)
 *   6..8   : pl_j3     (3) : SU2=8w^3-4w, U1/MH=sqrt2*(4w^3-3w), O2=2(4w^3-3w) [on s=0!]
 *   9..14  : rect12    (6) : fund (1x2 planar)
 *  15..26  : lbent     (12): fund (6-link L-bent)
 *  27..30  : chair     (4) : fund (6-link chair)
 *  31..33  : sq22      (3) : fund (8-link 2x2 planar)
 *  --- Extra channels for U(1)/O(2)/MH5B-2 ---
 *  34..36  : pl_ex1    (3) : U1/MH=sin1, O2=det
 *  37..39  : pl_ex2    (3) : U1/MH=sin2, O2=0
 *  40..42  : pl_ex3    (3) : U1/MH=sin3, O2=0
 *  43..48  : rect12_ex (6) : U1=sin1, O2=det, MH=cos2
 *  49..60  : lbent_ex  (12): U1=sin1, O2=det, MH=cos2
 *  61..64  : chair_ex  (4) : U1=sin1, O2=det, MH=cos2
 *  65..67  : sq22_ex   (3) : U1=sin1, O2=det, MH=cos2
 *  --- For MH5B-2 charge-2 sin2 partners on length-6/8 we also compute a 2nd pass or
 *      include 25 extra slots -> NCH_TOT = 93! Still tiny & blazing fast because only active
 *      channels are transformed/multiplied! ---
 */
#define NCH_TOT 93
/* 68..73: MH rect12 sin2 (6); 74..85: MH lbent sin2 (12); 86..89: MH chair sin2 (4); 90..92: MH sq22 sin2 (3) */
#define NP5_CH 5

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

/* ---------- 5^3 Geometry & Exact 3D 5-Point DFT ---------- */
static inline int s3_idx(int x, int y, int z) { return (x * L3 + y) * L3 + z; }
static int nbr_p3[NS][3], nbr_m3[NS][3];
static double dft5_c[5][5], dft5_s[5][5];
static int geom_ready = 0;

static void init_geom5(void) {
    if (geom_ready) return;
    for (int x = 0; x < L3; x++)
     for (int y = 0; y < L3; y++)
      for (int z = 0; z < L3; z++) {
          int s = s3_idx(x, y, z);
          int c[3] = {x, y, z};
          for (int d = 0; d < 3; d++) {
              int cp[3] = {x,y,z}, cm[3] = {x,y,z};
              cp[d] = (c[d] + 1) % L3;
              cm[d] = (c[d] + L3 - 1) % L3;
              nbr_p3[s][d] = s3_idx(cp[0], cp[1], cp[2]);
              nbr_m3[s][d] = s3_idx(cm[0], cm[1], cm[2]);
          }
      }
    for (int k = 0; k < 5; k++)
        for (int n = 0; n < 5; n++) {
            double ang = -2.0 * M_PI * (double)(k * n) / 5.0;
            dft5_c[k][n] = cos(ang);
            dft5_s[k][n] = sin(ang);
        }
    geom_ready = 1;
}

static inline G4 spatial_staple(int grp, const G4 *U, int s, int mu) {
    G4 K = {0, 0, 0, 0};
    int sp = nbr_p3[s][mu];
    for (int nu = 0; nu < 3; nu++) {
        if (nu == mu) continue;
        int snu = nbr_p3[s][nu];
        G4 sf = g_mul(grp, g_mul(grp, U[3*s + nu], U[3*snu + mu]), g_inv(grp, U[3*sp + nu]));
        K.w += sf.w; K.x += sf.x; K.y += sf.y; K.z += sf.z;
        int sm = nbr_m3[s][nu], spm = nbr_m3[sp][nu];
        G4 sb = g_mul(grp, g_mul(grp, g_inv(grp, U[3*sm + nu]), U[3*sm + mu]), U[3*spm + nu]);
        K.w += sb.w; K.x += sb.x; K.y += sb.y; K.z += sb.z;
    }
    return K;
}

/* Sweep exact m_slices-slice open 5^3 measure (m_slices in {2, 3, 4}):
 *   S = -b_mag * sum_{sl=0}^{m-1} sum_p Re U_p(X_sl) - b_elec * sum_{sl=0}^{m-2} sum_e Re(X_{sl,e} X_{sl+1,e}^{-1})
 */
static void sweep_mslice(int grp, rng_t *rng, int m_slices, G4 *U_all, double b_mag, double b_elec, int do_or) {
    for (int sl = 0; sl < m_slices; sl++) {
        G4 *U = U_all + sl * NE;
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
                        if (sl > 0) {
                            G4 oe = U_all[(sl - 1) * NE + idx];
                            double c1 = oe.w, s1 = oe.x;
                            k1c += be1 * c1; k1s += be1 * s1;
                            k2c += be2 * (c1*c1 - s1*s1); k2s += be2 * (2.0*c1*s1);
                        }
                        if (sl + 1 < m_slices) {
                            G4 oe = U_all[(sl + 1) * NE + idx];
                            double c1 = oe.w, s1 = oe.x;
                            k1c += be1 * c1; k1s += be1 * s1;
                            k2c += be2 * (c1*c1 - s1*s1); k2s += be2 * (2.0*c1*s1);
                        }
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
                        if (sl > 0) {
                            G4 oe = U_all[(sl - 1) * NE + idx];
                            K.w += b_elec * oe.w; K.x += b_elec * oe.x;
                            K.y += b_elec * oe.y; K.z += b_elec * oe.z;
                        }
                        if (sl + 1 < m_slices) {
                            G4 oe = U_all[(sl + 1) * NE + idx];
                            K.w += b_elec * oe.w; K.x += b_elec * oe.x;
                            K.y += b_elec * oe.y; K.z += b_elec * oe.z;
                        }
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

/* Exact 3D 5-point DFT / IDFT */
static void dft3d_real(const double *in, double *out_r, double *out_i) {
    double t1r[NS], t1i[NS], t2r[NS], t2i[NS];
    for (int x = 0; x < 5; x++)
     for (int y = 0; y < 5; y++) {
         int base = (x * 5 + y) * 5;
         for (int kz = 0; kz < 5; kz++) {
             double sr = 0.0, si = 0.0;
             for (int z = 0; z < 5; z++) { double v = in[base + z]; sr += dft5_c[kz][z]*v; si += dft5_s[kz][z]*v; }
             t1r[base + kz] = sr; t1i[base + kz] = si;
         }
     }
    for (int x = 0; x < 5; x++)
     for (int kz = 0; kz < 5; kz++)
      for (int ky = 0; ky < 5; ky++) {
          double sr = 0.0, si = 0.0;
          for (int y = 0; y < 5; y++) {
              int idx = (x * 5 + y) * 5 + kz;
              double cr = dft5_c[ky][y], ci = dft5_s[ky][y];
              sr += cr * t1r[idx] - ci * t1i[idx]; si += cr * t1i[idx] + ci * t1r[idx];
          }
          int oidx = (x * 5 + ky) * 5 + kz;
          t2r[oidx] = sr; t2i[oidx] = si;
      }
    for (int ky = 0; ky < 5; ky++)
     for (int kz = 0; kz < 5; kz++)
      for (int kx = 0; kx < 5; kx++) {
          double sr = 0.0, si = 0.0;
          for (int x = 0; x < 5; x++) {
              int idx = (x * 5 + ky) * 5 + kz;
              double cr = dft5_c[kx][x], ci = dft5_s[kx][x];
              sr += cr * t2r[idx] - ci * t2i[idx]; si += cr * t2i[idx] + ci * t2r[idx];
          }
          int oidx = (kx * 5 + ky) * 5 + kz;
          out_r[oidx] = sr; out_i[oidx] = si;
      }
}

static void idft3d_to_real(const double *in_r, const double *in_i, double *out) {
    double t1r[NS], t1i[NS], t2r[NS], t2i[NS];
    for (int kx = 0; kx < 5; kx++)
     for (int ky = 0; ky < 5; ky++) {
         int base = (kx * 5 + ky) * 5;
         for (int dz = 0; dz < 5; dz++) {
             double sr = 0.0, si = 0.0;
             for (int kz = 0; kz < 5; kz++) {
                 double cr = dft5_c[kz][dz], ci = -dft5_s[kz][dz];
                 sr += cr * in_r[base + kz] - ci * in_i[base + kz]; si += cr * in_i[base + kz] + ci * in_r[base + kz];
             }
             t1r[base + dz] = sr; t1i[base + dz] = si;
         }
     }
    for (int kx = 0; kx < 5; kx++)
     for (int dz = 0; dz < 5; dz++)
      for (int dy = 0; dy < 5; dy++) {
          double sr = 0.0, si = 0.0;
          for (int ky = 0; ky < 5; ky++) {
              int idx = (kx * 5 + ky) * 5 + dz;
              double cr = dft5_c[ky][dy], ci = -dft5_s[ky][dy];
              sr += cr * t1r[idx] - ci * t1i[idx]; si += cr * t1i[idx] + ci * t1r[idx];
          }
          int oidx = (kx * 5 + dy) * 5 + dz;
          t2r[oidx] = sr; t2i[oidx] = si;
      }
    const double inv_n2 = 1.0 / (double)(NS * NS);
    for (int dy = 0; dy < 5; dy++)
     for (int dz = 0; dz < 5; dz++)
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

/* Helper: step along signed direction (+1 or -1 along d in {0,1,2}) */
static inline G4 eval_loop_3d(int grp, const G4 *U, int s0, int len, const int *dirs, const int *sgns) {
    G4 acc = g_id();
    int cur = s0;
    for (int k = 0; k < len; k++) {
        int d = dirs[k];
        if (sgns[k] > 0) {
            acc = g_mul(grp, acc, U[3*cur + d]);
            cur = nbr_p3[cur][d];
        } else {
            cur = nbr_m3[cur][d];
            acc = g_mul(grp, acc, g_inv(grp, U[3*cur + d]));
        }
    }
    return acc;
}

static inline void fill_loop_channels(int grp, G4 W, double *f_main, double *f_ex1, double *f_mh_sin2) {
    const double SQRT2 = 1.41421356237309504880;
    if (grp == 0) {
        *f_main = 2.0 * W.w;
        *f_ex1 = 0.0;
        if (f_mh_sin2) *f_mh_sin2 = 0.0;
    } else if (grp == 1) {
        *f_main = SQRT2 * W.w;
        *f_ex1  = SQRT2 * W.x; /* sin1 */
        if (f_mh_sin2) *f_mh_sin2 = 0.0;
    } else if (grp == 2) {
        *f_main = 2.0 * W.w;
        *f_ex1  = (W.w * W.w + W.x * W.x) - (W.y * W.y + W.z * W.z); /* det */
        if (f_mh_sin2) *f_mh_sin2 = 0.0;
    } else {
        *f_main = SQRT2 * W.w;
        *f_ex1  = SQRT2 * (2.0 * W.w * W.w - 1.0); /* cos2 */
        if (f_mh_sin2) *f_mh_sin2 = SQRT2 * (2.0 * W.w * W.x); /* sin2 */
    }
}

/* Exact 4 Petrie chair loops of the unit 3-cube [s, s+1]^3:
 *   Each omits one antipodal pair of corners:
 *   c=0 omits (0,0,0)&(1,1,1): start at (1,0,0), walk +y,+z,-x,+y? Wait:
 *     (1,0,0) ->(+y) (1,1,0) ->(-x) (0,1,0) ->(+z) (0,1,1) ->(-y) (0,0,1) ->(+x) (1,0,1) ->(-z) (1,0,0)!
 *   c=1 omits (1,0,0)&(0,1,1): start at (0,0,0), walk +y,+x,+z,-y,-x,-z:
 *     Wait: (0,0,0)->+y(0,1,0)->+x(1,1,0)->+z(1,1,1)->-y(1,0,1)->-x(0,0,1)->-z(0,0,0)! (touches neither (1,0,0) nor (0,1,1)!)
 *   c=2 omits (0,1,0)&(1,0,1): start at (0,0,0), walk +x,+y,+z,-x,-y,-z:
 *     (0,0,0)->+x(1,0,0)->+y(1,1,0)->+z(1,1,1)->-x(0,1,1)->-y(0,0,1)->-z(0,0,0)!
 *   c=3 omits (0,0,1)&(1,1,0): start at (0,0,0), walk +x,+z,+y,-x,-z,-y:
 *     (0,0,0)->+x(1,0,0)->+z(1,0,1)->+y(1,1,1)->-x(0,1,1)->-z(0,1,0)->-y(0,0,0)!
 *   Check: ALL FOUR stay strictly inside [0,1]^3, have length 6, and omit the 4 distinct antipodal pairs!
 */
static void compute_all_loops_5cube(int grp, const G4 *U, double F[NCH_TOT][NS], double P5[3][NP5_CH][25]) {
    const double SQRT2 = 1.41421356237309504880;
    static const int pl_a[3] = {0, 0, 1};
    static const int pl_b[3] = {1, 2, 2};
    static const int rc_lg[6] = {0, 1, 0, 2, 1, 2};
    static const int rc_sh[6] = {1, 0, 2, 0, 2, 1};
    static const int ch_dirs[4][6] = {
        {1, 0, 2, 1, 0, 2}, /* from s+x: +y, -x, +z, -y, +x, -z */
        {1, 0, 2, 1, 0, 2}, /* from s  : +y, +x, +z, -y, -x, -z */
        {0, 1, 2, 0, 1, 2}, /* from s  : +x, +y, +z, -x, -y, -z */
        {0, 2, 1, 0, 2, 1}  /* from s  : +x, +z, +y, -x, -z, -y */
    };
    static const int ch_sgns[4][6] = {
        {+1, -1, +1, -1, +1, -1},
        {+1, +1, +1, -1, -1, -1},
        {+1, +1, +1, -1, -1, -1},
        {+1, +1, +1, -1, -1, -1}
    };

    for (int s = 0; s < NS; s++) {
        /* 1. Elementary 1x1 plaquettes (3): fund, adj, j=3, plus ex1/ex2/ex3 */
        for (int p = 0; p < 3; p++) {
            int d[4] = {pl_a[p], pl_b[p], pl_a[p], pl_b[p]};
            int sg[4] = {+1, +1, -1, -1};
            G4 W = eval_loop_3d(grp, U, s, 4, d, sg);
            if (grp == 0) {
                F[p][s]      = 2.0 * W.w;
                F[3 + p][s]  = 4.0 * W.w * W.w - 1.0;
                F[6 + p][s]  = 8.0 * W.w * W.w * W.w - 4.0 * W.w;
                F[34 + p][s] = 0.0; F[37 + p][s] = 0.0; F[40 + p][s] = 0.0;
            } else if (grp == 1 || grp == 3) {
                double c1 = W.w, s1 = W.x;
                double c2 = 2.0*c1*c1 - 1.0, s2 = 2.0*c1*s1;
                double c3 = 4.0*c1*c1*c1 - 3.0*c1, s3 = 3.0*s1 - 4.0*s1*s1*s1;
                F[p][s]      = SQRT2 * c1;
                F[3 + p][s]  = SQRT2 * c2;
                F[6 + p][s]  = SQRT2 * c3;
                F[34 + p][s] = SQRT2 * s1;
                F[37 + p][s] = SQRT2 * s2;
                F[40 + p][s] = SQRT2 * s3;
            } else {
                /* TRUE O(2): on s=0, (w,x)=(cos,sin), w^2+x^2=1; on s=1, w=x=0 so all 2cos(q th)*1_{s=0} = 0! */
                double r0sq = W.w * W.w + W.x * W.x;
                F[p][s]      = 2.0 * W.w;
                F[3 + p][s]  = 2.0 * (W.w * W.w - W.x * W.x);
                F[6 + p][s]  = 2.0 * (4.0 * W.w * W.w * W.w - 3.0 * r0sq * W.w);
                F[34 + p][s] = r0sq - (W.y * W.y + W.z * W.z); /* det */
                F[37 + p][s] = 0.0; F[40 + p][s] = 0.0;
            }
        }

        /* 2. Planar 1x2 rectangles (6) */
        for (int r = 0; r < 6; r++) {
            int lg = rc_lg[r], sh = rc_sh[r];
            int d[6] = {lg, lg, sh, lg, lg, sh};
            int sg[6] = {+1, +1, +1, -1, -1, -1};
            G4 W = eval_loop_3d(grp, U, s, 6, d, sg);
            fill_loop_channels(grp, W, &F[9 + r][s], &F[43 + r][s], &F[68 + r][s]);
        }

        /* 3. Bent L-loops (12): hinge mu in {0,1,2}, (o1, o2) orthogonal, (s1, s2) in {+1,-1}^2
         *    Start at s, walk +s1*o1, +mu, -s1*o1, +s2*o2, -mu, -s2*o2!
         */
        int lb_idx = 0;
        for (int mu = 0; mu < 3; mu++) {
            int o1 = (mu == 0) ? 1 : 0;
            int o2 = (mu == 2) ? 1 : 2;
            for (int s1 = +1; s1 >= -1; s1 -= 2) {
                for (int s2 = +1; s2 >= -1; s2 -= 2) {
                    int d[6] = {o1, mu, o1, o2, mu, o2};
                    int sg[6] = {s1, +1, -s1, s2, -1, -s2};
                    G4 W = eval_loop_3d(grp, U, s, 6, d, sg);
                    fill_loop_channels(grp, W, &F[15 + lb_idx][s], &F[49 + lb_idx][s], &F[74 + lb_idx][s]);
                    lb_idx++;
                }
            }
        }

        /* 4. Twisted/Chair 6-link loops (4) */
        for (int c = 0; c < 4; c++) {
            int start = (c == 0) ? nbr_p3[s][0] : s;
            G4 W = eval_loop_3d(grp, U, start, 6, ch_dirs[c], ch_sgns[c]);
            fill_loop_channels(grp, W, &F[27 + c][s], &F[61 + c][s], &F[86 + c][s]);
        }

        /* 5. Planar 2x2 loops (3) */
        for (int p = 0; p < 3; p++) {
            int a = pl_a[p], b = pl_b[p];
            int d[8] = {a, a, b, b, a, a, b, b};
            int sg[8] = {+1, +1, +1, +1, -1, -1, -1, -1};
            G4 W = eval_loop_3d(grp, U, s, 8, d, sg);
            fill_loop_channels(grp, W, &F[31 + p][s], &F[65 + p][s], &F[90 + p][s]);
        }
    }

    /* 6. Length-5 spatial winding loops P_5 (75) */
    for (int mu = 0; mu < 3; mu++) {
        int d1 = (mu == 0) ? 1 : 0;
        int d2 = (mu == 2) ? 1 : 2;
        for (int i1 = 0; i1 < 5; i1++)
         for (int i2 = 0; i2 < 5; i2++) {
             int c[3] = {0, 0, 0};
             c[d1] = i1; c[d2] = i2;
             G4 W = g_id();
             for (int k = 0; k < 5; k++) { c[mu] = k; W = g_mul(grp, W, U[3*s3_idx(c[0], c[1], c[2]) + mu]); }
             int ti = i1 * 5 + i2;
             if (grp == 0) {
                 P5[mu][0][ti] = 2.0 * W.w;
                 P5[mu][1][ti] = 4.0 * W.w * W.w - 1.0;
                 P5[mu][2][ti] = 0.0; P5[mu][3][ti] = 0.0; P5[mu][4][ti] = 0.0;
             } else if (grp == 1 || grp == 3) {
                 P5[mu][0][ti] = SQRT2 * W.w;
                 P5[mu][1][ti] = SQRT2 * (2.0 * W.w * W.w - 1.0);
                 P5[mu][2][ti] = SQRT2 * W.x;
                 P5[mu][3][ti] = SQRT2 * (2.0 * W.w * W.x);
                 P5[mu][4][ti] = 0.0;
             } else {
                 P5[mu][0][ti] = 2.0 * W.w;
                 P5[mu][1][ti] = 2.0 * (W.w * W.w - W.x * W.x);
                 P5[mu][2][ti] = (W.w * W.w + W.x * W.x) - (W.y * W.y + W.z * W.z);
                 P5[mu][3][ti] = 0.0; P5[mu][4][ti] = 0.0;
             }
         }
    }
}

/* ---------- Run One Independent Chain of Open m-Slice 5^3 MC (m in {2, 3, 4}) ----------
 * Measures Cov_m(Psi_a(X_1), Psi_b(X_m)) across ALL active channels of NCH_TOT = 93!
 */
void run_5cube_mslice_full_chain(
    int grp, int m_slices, double b_mag, double b_elec, int cold_start,
    int n_therm, int n_meas, int n_skip, uint64_t seed,
    double *means_out,   /* NCH_TOT */
    double *cov_loc_out, /* NCH_TOT * NCH_TOT * NS */
    double *cov_p5_out   /* 3 * NP5_CH * NP5_CH * 25 */
) {
    init_geom5();
    rng_t rng;
    rng_seed(&rng, seed);

    G4 *U_all = (G4 *)malloc((size_t)m_slices * NE * sizeof(G4));
    for (int i = 0; i < m_slices * NE; i++)
        U_all[i] = cold_start ? g_id() : g_sample_haar(grp, &rng);

    for (int t = 0; t < n_therm; t++) {
        sweep_mslice(grp, &rng, m_slices, U_all, b_mag, b_elec, 0);
        if (grp == 0 || grp == 1) sweep_mslice(grp, &rng, m_slices, U_all, b_mag, b_elec, 1);
    }

    int active[NCH_TOT];
    memset(active, 0, sizeof(active));
    for (int c = 0; c < 34; c++) active[c] = 1;
    if (grp == 1) {
        for (int c = 34; c < 68; c++) active[c] = 1;
    } else if (grp == 2) {
        for (int c = 34; c < 37; c++) active[c] = 1;
        for (int c = 43; c < 68; c++) active[c] = 1;
    } else if (grp == 3) {
        for (int c = 34; c < 93; c++) active[c] = 1;
    }
    int act_list[NCH_TOT], n_act = 0;
    for (int c = 0; c < NCH_TOT; c++) if (active[c]) act_list[n_act++] = c;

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

    double F1[NCH_TOT][NS], F2[NCH_TOT][NS];
    double P5_1[3][NP5_CH][25], P5_2[3][NP5_CH][25];
    double K1r[NCH_TOT][NS], K1i[NCH_TOT][NS], K2r[NCH_TOT][NS], K2i[NCH_TOT][NS];

    const G4 *U_first = U_all;
    const G4 *U_last  = U_all + (m_slices - 1) * NE;

    for (int m = 0; m < n_meas; m++) {
        for (int sk = 0; sk < n_skip; sk++) {
            sweep_mslice(grp, &rng, m_slices, U_all, b_mag, b_elec, 0);
            if (grp == 0 || grp == 1) sweep_mslice(grp, &rng, m_slices, U_all, b_mag, b_elec, 1);
        }
        compute_all_loops_5cube(grp, U_first, F1, P5_1);
        compute_all_loops_5cube(grp, U_last,  F2, P5_2);

        for (int ia = 0; ia < n_act; ia++) {
            int c = act_list[ia];
            dft3d_real(F1[c], K1r[c], K1i[c]);
            dft3d_real(F2[c], K2r[c], K2i[c]);
            sum_m1[c] += K1r[c][0] / (double)NS;
            sum_m2[c] += K2r[c][0] / (double)NS;
        }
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
        for (int mu = 0; mu < 3; mu++) {
            for (int a = 0; a < 4; a++) {
                double s1 = 0.0, s2 = 0.0;
                for (int t = 0; t < 25; t++) { s1 += P5_1[mu][a][t]; s2 += P5_2[mu][a][t]; }
                sum_p5_1[mu][a] += s1 / 25.0;
                sum_p5_2[mu][a] += s2 / 25.0;
            }
            for (int a = 0; a < 4; a++)
             for (int b = 0; b < 4; b++)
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

    double inv_m = 1.0 / (double)n_meas;
    for (int c = 0; c < NCH_TOT; c++) {
        sum_m1[c] *= inv_m; sum_m2[c] *= inv_m;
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
            for (int k = 0; k < NS; k++) { kr[k] = acc_kr[base + k] * inv_m; ki[k] = acc_ki[base + k] * inv_m; }
            idft3d_to_real(kr, ki, tmp_real);
            double sub = sum_m1[a] * sum_m2[b];
            double *dst = cov_loc_out + base;
            for (int d = 0; d < NS; d++) dst[d] = tmp_real[d] - sub;
        }
    }
    memset(cov_p5_out, 0, (size_t)3 * NP5_CH * NP5_CH * 25 * sizeof(double));
    double inv_m25 = inv_m / 25.0;
    for (int mu = 0; mu < 3; mu++) {
        for (int a = 0; a < 4; a++) { sum_p5_1[mu][a] *= inv_m; sum_p5_2[mu][a] *= inv_m; }
        for (int a = 0; a < 4; a++)
         for (int b = 0; b < 4; b++) {
             double sub = sum_p5_1[mu][a] * sum_p5_2[mu][b];
             size_t base = (((size_t)mu * NP5_CH + (size_t)a) * NP5_CH + (size_t)b) * 25;
             for (int d = 0; d < 25; d++) cov_p5_out[base + d] = acc_p5[mu][a][b][d] * inv_m25 - sub;
         }
    }
    free(acc_kr); free(acc_ki); free(U_all);
}

/* ---------- ST1 Self-Test: Gauge Invariance of ALL 93 Loop Channels Across All 4 Groups ---------- */
void selftest_full_loops_gauge_inv(double *out /* 4: max gauge err per grp 0..3 */) {
    init_geom5();
    rng_t rng; rng_seed(&rng, 540001ULL);
    G4 U[NE], Ug[NE], g[NS];
    double F1[NCH_TOT][NS], F2[NCH_TOT][NS], P1[3][NP5_CH][25], P2[3][NP5_CH][25];
    for (int grp = 0; grp < 4; grp++) {
        for (int i = 0; i < NE; i++) U[i] = g_sample_haar(grp, &rng);
        for (int s = 0; s < NS; s++) g[s] = g_sample_haar(grp, &rng);
        for (int s = 0; s < NS; s++)
            for (int mu = 0; mu < 3; mu++)
                Ug[3*s + mu] = g_mul(grp, g_mul(grp, g[s], U[3*s + mu]), g_inv(grp, g[nbr_p3[s][mu]]));
        compute_all_loops_5cube(grp, U, F1, P1);
        compute_all_loops_5cube(grp, Ug, F2, P2);
        double merr = 0.0;
        for (int c = 0; c < NCH_TOT; c++)
            for (int s = 0; s < NS; s++) {
                double e = fabs(F1[c][s] - F2[c][s]);
                if (e > merr) merr = e;
            }
        for (int mu = 0; mu < 3; mu++)
            for (int a = 0; a < 4; a++)
                for (int t = 0; t < 25; t++) {
                    double e = fabs(P1[mu][a][t] - P2[mu][a][t]);
                    if (e > merr) merr = e;
                }
        out[grp] = merr;
    }
}
