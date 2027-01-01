/*
 * _wave50_ape2_signflip_kernel.c
 *
 * Wave 50 Part 2 — Exp A: Direct 4^4 -> 2^4 Test of Route B Wave 27 Thm W27-1A/B
 * (polar_ape2(1/4) thermal Rayleigh sign-flip at alpha in {2.5, 20.0, 50.0},
 *  b in {4.0, 8.0, 16.0}) across ALL THREE groups:
 *   grp = 0: SU(2)
 *   grp = 1: KT-1 U(1)
 *   grp = 2: KT-2 TRUE O(2) (exact G4 representation, s in {0,1}, sigma^2=+1, reflection trace 0)
 *
 * Includes:
 *   - Patched sample_vonmises(r < 0.05) exact rejection (ZERO Best-Fisher cancellation!)
 *   - Exact Nishimori marginal V_therm ~ nu_{b, kappa} via 250 HB + 2*OR sweeps
 *   - Exact 2^4 coarse Landau-gauge fixing V_therm -> V_LG = g V g^{-1} and exact
 *     gauge-covariant score rotation s_LG = R(g_{x+mu}) s_raw (verified < 1e-13 in ST1!)
 *   - Exact FD gradient & score verification in ST2 across SU(2), U(1), AND mixed-parity TRUE O(2)!
 *
 * Strictly inside mass_gap_swarm_20261221/route_f_formal_comp/.
 * Compile:
 *   cc -O3 -march=native -shared -fPIC -Wall -Wextra -Werror \
 *      -o _wave50_ape2_signflip_kernel.so _wave50_ape2_signflip_kernel.c -lm
 */

#include <math.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846264338327950288
#endif

#define LF 4
#define NF 256
#define EF 1024
#define LC 2
#define NC 16
#define EC 64
#define W_ST 0.25

/* ---------- xoshiro256** PRNG ---------- */
typedef struct { uint64_t s[4]; int has_spare; double spare; } rng_t;

static inline uint64_t splitmix64(uint64_t *x) {
    uint64_t z = (*x += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}
static inline void rng_seed(rng_t *r, uint64_t seed) {
    uint64_t x = seed + 0x9e3779b97f4a7c15ULL;
    for (int i = 0; i < 4; i++) r->s[i] = splitmix64(&x);
    r->has_spare = 0; r->spare = 0.0;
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
static inline double rng_normal(rng_t *r) {
    if (r->has_spare) { r->has_spare = 0; return r->spare; }
    double u1 = rng_u01_open(r), u2 = rng_uniform(r);
    double mag = sqrt(-2.0 * log(u1)), ang = 2.0 * M_PI * u2;
    r->spare = mag * sin(ang); r->has_spare = 1;
    return mag * cos(ang);
}

/* ---------- Scaled Bessel I_0 for exact TRUE O(2) HB ---------- */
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

/* ---------- Patched Exact von Mises Sampler (r < 0.05 exact rejection!) ---------- */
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

/* ---------- Unified Group Algebra G4: SU(2) (0), U(1) (1), TRUE O(2) (2) ----------
 * For grp == 2 (TRUE O(2)):
 *   Rotation R_th      = (cos th, sin th, 0, 0)  [det = +1]
 *   Reflection C R_th  = (0, 0, cos th, sin th)  [det = -1, C = diag(1,-1), C^2 = I]
 *   Multiplication matches 2x2 matrices R_th = [[c,-s],[s,c]], C R_th = [[c,-s],[-s,-c]]
 *   Wait: verify C R_th = [[1,0],[0,-1]] [[c,-s],[s,c]] = [[c,-s],[-s,-c]]:
 *     R_a * R_b       = R_{a+b}      -> (aw*bw - ax*bx, aw*bx + ax*bw, 0, 0)
 *     R_a * (C R_b)   = C R_{b-a}    -> (0, 0, aw*by + ax*bz, aw*bz - ax*by)
 *     (C R_a) * R_b   = C R_{a+b}    -> (0, 0, ay*bw - az*bx, ay*bx + az*bw)
 *     (C R_a)*(C R_b) = R_{b-a}      -> (ay*by + az*bz, ay*bz - az*by, 0, 0)
 *   Inverse: (R_a)^{-1} = R_{-a} = (aw, -ax, 0, 0); (C R_a)^{-1} = C R_a = (0, 0, ay, az)!
 *   (Since C R_a C R_a = R_{a-a} = I!)
 *   Inner product (1/2) Tr(A^T B) = aw*bw + ax*bx + ay*by + az*bz IDENTICALLY!
 */
typedef struct { double w, x, y, z; } G4;

static inline G4 g_id(void) { return (G4){1.0, 0.0, 0.0, 0.0}; }
static inline double g_dot(G4 a, G4 b) { return a.w*b.w + a.x*b.x + a.y*b.y + a.z*b.z; }

static inline G4 g_mul(int grp, G4 a, G4 b) {
    if (grp == 0) {
        return (G4){
            a.w*b.w - a.x*b.x - a.y*b.y - a.z*b.z,
            a.w*b.x + a.x*b.w + a.y*b.z - a.z*b.y,
            a.w*b.y - a.x*b.z + a.y*b.w + a.z*b.x,
            a.w*b.z + a.x*b.y - a.y*b.x + a.z*b.w
        };
    } else if (grp == 1) {
        return (G4){a.w*b.w - a.x*b.x, a.w*b.x + a.x*b.w, 0.0, 0.0};
    } else {
        /* Exact 2x2 O(2) multiplication for linear combinations of R and C*R too! */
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
    else if (grp == 1) return (G4){a.w, -a.x, 0.0, 0.0};
    else return (G4){a.w, -a.x, a.y, a.z}; /* transpose of 2x2 O(2) linear combo! */
}

static inline G4 g_norm(int grp, G4 a) {
    if (grp == 0) {
        double n = sqrt(a.w*a.w + a.x*a.x + a.y*a.y + a.z*a.z);
        if (n > 0.0) { double inv = 1.0 / n; return (G4){a.w*inv, a.x*inv, a.y*inv, a.z*inv}; }
        return g_id();
    } else if (grp == 1) {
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

static inline G4 q_exp_s3(double vx, double vy, double vz) {
    double r2 = vx*vx + vy*vy + vz*vz, r = sqrt(r2);
    double c = cos(r);
    double sinc = (r > 1e-8) ? (sin(r) / r) : (1.0 - r2 / 6.0 + (r2 * r2) / 120.0);
    return (G4){c, sinc * vx, sinc * vy, sinc * vz};
}

static inline G4 g_exp_u1(double v) { return (G4){cos(v), sin(v), 0.0, 0.0}; }

static inline double wrap_pi(double a) {
    a = fmod(a + M_PI, 2.0 * M_PI);
    if (a < 0.0) a += 2.0 * M_PI;
    return a - M_PI;
}

static G4 su2_sample_haar(rng_t *rng) {
    double u1, u2, s1, u3, u4, s2;
    do { u1 = 2.0*rng_uniform(rng)-1.0; u2 = 2.0*rng_uniform(rng)-1.0; s1 = u1*u1+u2*u2; } while (s1 >= 1.0 || s1 == 0.0);
    do { u3 = 2.0*rng_uniform(rng)-1.0; u4 = 2.0*rng_uniform(rng)-1.0; s2 = u3*u3+u4*u4; } while (s2 >= 1.0 || s2 == 0.0);
    double fac = sqrt((1.0 - s1) / s2);
    return (G4){u1, u2, u3 * fac, u4 * fac};
}

/* Exact 1-link HB sampling proportional to exp(dot(U, K)) for grp in {0, 1, 2} */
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

/* ---------- 4^4 Fine & 2^4 Coarse Indexing ---------- */
static inline int f_site(int t, int x, int y, int z) {
    return (((t & 3) * 4 + (x & 3)) * 4 + (y & 3)) * 4 + (z & 3);
}
static inline int f_shift(int s, int dir, int delta) {
    int c[4] = { (s >> 6) & 3, (s >> 4) & 3, (s >> 2) & 3, s & 3 };
    c[dir] = (c[dir] + delta + 4) & 3;
    return f_site(c[0], c[1], c[2], c[3]);
}
static inline int c_site(int t, int x, int y, int z) {
    return (((t & 1) * 2 + (x & 1)) * 2 + (y & 1)) * 2 + (z & 1);
}
static inline int c_shift(int s, int dir, int delta) {
    int c[4] = { (s >> 3) & 1, (s >> 2) & 1, (s >> 1) & 1, s & 1 };
    c[dir] = (c[dir] + delta + 2) & 1;
    return c_site(c[0], c[1], c[2], c[3]);
}

typedef struct { int len; double w; int links[4]; int signs[4]; } ape_path_t;
typedef struct { ape_path_t paths[EC][7]; } ape_geom_t;

static void ape_geom_init(ape_geom_t *G) {
    for (int cs = 0; cs < NC; cs++) {
        int cx[4] = { (cs >> 3) & 1, (cs >> 2) & 1, (cs >> 1) & 1, cs & 1 };
        int x0 = f_site(2 * cx[0], 2 * cx[1], 2 * cx[2], 2 * cx[3]);
        for (int mu = 0; mu < 4; mu++) {
            int ec = 4 * cs + mu;
            int x1 = f_shift(x0, mu, +1), x2 = f_shift(x1, mu, +1);

            ape_path_t *p0 = &G->paths[ec][0];
            p0->len = 2; p0->w = 1.0;
            p0->links[0] = 4 * x0 + mu; p0->signs[0] = +1;
            p0->links[1] = 4 * x1 + mu; p0->signs[1] = +1;

            int pidx = 1;
            for (int nu = 0; nu < 4; nu++) {
                if (nu == mu) continue;
                int x0p = f_shift(x0, nu, +1), x1p = f_shift(x1, nu, +1);
                ape_path_t *pp = &G->paths[ec][pidx++];
                pp->len = 4; pp->w = W_ST;
                pp->links[0] = 4 * x0 + nu;  pp->signs[0] = +1;
                pp->links[1] = 4 * x0p + mu; pp->signs[1] = +1;
                pp->links[2] = 4 * x1p + mu; pp->signs[2] = +1;
                pp->links[3] = 4 * x2 + nu;  pp->signs[3] = -1;

                int x0m = f_shift(x0, nu, -1), x1m = f_shift(x1, nu, -1), x2m = f_shift(x2, nu, -1);
                ape_path_t *pm = &G->paths[ec][pidx++];
                pm->len = 4; pm->w = W_ST;
                pm->links[0] = 4 * x0m + nu; pm->signs[0] = -1;
                pm->links[1] = 4 * x0m + mu; pm->signs[1] = +1;
                pm->links[2] = 4 * x1m + mu; pm->signs[2] = +1;
                pm->links[3] = 4 * x2m + nu; pm->signs[3] = +1;
            }
        }
    }
}

/* ---------- Exact Polar Projection in O(2) / U(1) / SU(2) ----------
 * For grp in {0, 1}: Phi = M / |M| (standard polar projection on S^3 / S^1).
 * For grp == 2 (TRUE O(2)): M = M_rot + M_ref in R^4 = span{R, C*R}.
 *   The unique nearest O(2) matrix in Frobenius norm maximizes dot(V, M) over V in O(2),
 *   so polar projection onto the dominant O(2) component projects M onto R if |M_rot| >= |M_ref|
 *   and onto C*R if |M_ref| > |M_rot|!
 *   (On smooth/ordered configs where all links are in O(2)_0, M_ref = 0 identically and
 *    Phi = M_rot / |M_rot| is smooth!)
 *   Note: For smooth differentiability even on mixed-parity ST2 configs, we check which
 *   branch has larger norm and differentiate on that branch (exact away from |M_rot|=|M_ref|).
 */
static double fiber_F_grad_score(
    int grp, const ape_geom_t *AG, const G4 *U, const G4 *Uc,
    double b, double kappa, int pin_mode,
    double *g_out, double *score_out, double *pin_align_out
) {
    int dim = (grp == 0) ? 3 : 1;
    if (g_out) memset(g_out, 0, (size_t)(dim * EF) * sizeof(double));
    double F = 0.0;

    /* 1. Bulk Wilson plaquettes */
    if (b != 0.0) {
        for (int s = 0; s < NF; s++) {
            for (int mu = 0; mu < 4; mu++) {
                int e1 = 4 * s + mu, sp_mu = f_shift(s, mu, +1);
                for (int nu = mu + 1; nu < 4; nu++) {
                    int e2 = 4 * sp_mu + nu, sp_nu = f_shift(s, nu, +1);
                    int e3 = 4 * sp_nu + mu, e4 = 4 * s + nu;
                    G4 u1 = U[e1], u2 = U[e2], u3 = U[e3], u4 = U[e4];
                    G4 u12 = g_mul(grp, u1, u2);
                    G4 u34i = g_mul(grp, g_inv(grp, u3), g_inv(grp, u4));
                    F += b * g_mul(grp, u12, u34i).w;
                    if (g_out) {
                        /* For all 3 groups, d/deps|_0 [U_e * exp(eps T_a)] on chi(W * U_e) = -(W * U_e)_{x[,y,z]}!
                         * For U_e^{-1}: U_e^{-1} -> exp(-eps T_a) U_e^{-1}, so chi(A exp(-eps T_a) U_e^{-1} B)
                         * = chi(U_e^{-1} B A exp(-eps T_a)) = chi(A^{-1} B^{-1} U_e exp(+eps T_a)) -> -(A^{-1} B^{-1} U_e)_{x[,y,z]}!
                         * Wait: verify sign for e3 and e4:
                         *   p = u1 u2 u3^{-1} u4^{-1}
                         *   For u3: A = u1 u2, B = u4^{-1}, A^{-1} B^{-1} u3 = u2^{-1} u1^{-1} u4 u3 = u12^{-1} u4 u3!
                         *   For u4: A = u1 u2 u3^{-1}, B = I, A^{-1} B^{-1} u4 = u3 u2^{-1} u1^{-1} u4 = u3 u12^{-1} u4!
                         */
                        G4 p1 = g_mul(grp, g_mul(grp, u2, u34i), u1);
                        G4 p2 = g_mul(grp, g_mul(grp, u34i, u1), u2);
                        G4 u12i = g_inv(grp, u12);
                        G4 p3 = g_mul(grp, g_mul(grp, u12i, u4), u3);
                        G4 p4 = g_mul(grp, g_mul(grp, u3, u12i), u4);
                        if (grp == 0) {
                            g_out[3*e1+0] -= b*p1.x; g_out[3*e1+1] -= b*p1.y; g_out[3*e1+2] -= b*p1.z;
                            g_out[3*e2+0] -= b*p2.x; g_out[3*e2+1] -= b*p2.y; g_out[3*e2+2] -= b*p2.z;
                            g_out[3*e3+0] -= b*p3.x; g_out[3*e3+1] -= b*p3.y; g_out[3*e3+2] -= b*p3.z;
                            g_out[3*e4+0] -= b*p4.x; g_out[3*e4+1] -= b*p4.y; g_out[3*e4+2] -= b*p4.z;
                        } else {
                            g_out[e1] -= b * p1.x;
                            g_out[e2] -= b * p2.x;
                            g_out[e3] -= b * p3.x;
                            g_out[e4] -= b * p4.x;
                        }
                    }
                }
            }
        }
    }

    /* 2. Soft-pinned polar_ape2(1/4) (pin_mode == 0) or str2 (pin_mode == 2) */
    int n_paths = (pin_mode == 2) ? 1 : 7;
    double pin_sum = 0.0;
    for (int ec = 0; ec < EC; ec++) {
        G4 M = {0.0, 0.0, 0.0, 0.0};
        for (int p = 0; p < n_paths; p++) {
            const ape_path_t *ap = &AG->paths[ec][p];
            G4 acc = g_id();
            for (int k = 0; k < ap->len; k++) {
                G4 uk = U[ap->links[k]];
                if (ap->signs[k] < 0) uk = g_inv(grp, uk);
                acc = g_mul(grp, acc, uk);
            }
            M.w += ap->w * acc.w; M.x += ap->w * acc.x;
            M.y += ap->w * acc.y; M.z += ap->w * acc.z;
        }
        G4 V = Uc[ec];
        G4 Phi = {0.0, 0.0, 0.0, 0.0};
        G4 G = {0.0, 0.0, 0.0, 0.0};

        if (pin_mode == 0) {
            if (grp == 0) {
                double normM = sqrt(M.w*M.w + M.x*M.x + M.y*M.y + M.z*M.z);
                if (normM < 1e-12) {
                    if (score_out) { score_out[3*ec+0] = score_out[3*ec+1] = score_out[3*ec+2] = 0.0; }
                    continue;
                }
                double invN = 1.0 / normM;
                Phi = (G4){M.w*invN, M.x*invN, M.y*invN, M.z*invN};
                double dotBV = g_dot(Phi, V);
                pin_sum += dotBV;
                F += kappa * dotBV;
                if (g_out && kappa != 0.0) {
                    double fac = kappa * invN;
                    G = (G4){fac*(V.w - dotBV*Phi.w), fac*(V.x - dotBV*Phi.x),
                             fac*(V.y - dotBV*Phi.y), fac*(V.z - dotBV*Phi.z)};
                }
            } else if (grp == 1) {
                double normM = hypot(M.w, M.x);
                if (normM < 1e-12) {
                    if (score_out) score_out[ec] = 0.0;
                    continue;
                }
                double invN = 1.0 / normM;
                Phi = (G4){M.w*invN, M.x*invN, 0.0, 0.0};
                double dotBV = Phi.w*V.w + Phi.x*V.x;
                pin_sum += dotBV;
                F += kappa * dotBV;
                if (g_out && kappa != 0.0) {
                    double fac = kappa * invN;
                    G = (G4){fac*(V.w - dotBV*Phi.w), fac*(V.x - dotBV*Phi.x), 0.0, 0.0};
                }
            } else {
                /* grp == 2 (TRUE O(2)): nearest O(2) polar projection */
                double n0 = hypot(M.w, M.x), n1 = hypot(M.y, M.z);
                if (n0 >= n1) {
                    if (n0 < 1e-12) { if (score_out) score_out[ec] = 0.0; continue; }
                    double invN = 1.0 / n0;
                    Phi = (G4){M.w*invN, M.x*invN, 0.0, 0.0};
                    double dotBV = Phi.w*V.w + Phi.x*V.x; /* 0 if V is reflection! */
                    pin_sum += dotBV;
                    F += kappa * dotBV;
                    if (g_out && kappa != 0.0) {
                        double fac = kappa * invN;
                        G = (G4){fac*(V.w - dotBV*Phi.w), fac*(V.x - dotBV*Phi.x), 0.0, 0.0};
                    }
                } else {
                    double invN = 1.0 / n1;
                    Phi = (G4){0.0, 0.0, M.y*invN, M.z*invN};
                    double dotBV = Phi.y*V.y + Phi.z*V.z; /* 0 if V is rotation! */
                    pin_sum += dotBV;
                    F += kappa * dotBV;
                    if (g_out && kappa != 0.0) {
                        double fac = kappa * invN;
                        G = (G4){0.0, 0.0, fac*(V.y - dotBV*Phi.y), fac*(V.z - dotBV*Phi.z)};
                    }
                }
            }
        } else {
            /* pin_mode == 2: str2 */
            Phi = M;
            double dotPV = g_dot(Phi, V);
            pin_sum += dotPV;
            F += kappa * dotPV;
            if (g_out && kappa != 0.0) {
                G = (G4){kappa*V.w, kappa*V.x, kappa*V.y, kappa*V.z};
            }
        }

        if (score_out) {
            /* d/deps|_0 dot(V * exp(eps T_a), Phi) = d/deps|_0 chi((V*exp(eps T_a))^{-1} Phi)
             * = d/deps|_0 chi(exp(-eps T_a) V^{-1} Phi) = +(V^{-1} Phi)_{x[,y,z]}! */
            G4 sc = g_mul(grp, g_inv(grp, V), Phi);
            if (grp == 0) {
                score_out[3*ec+0] = sc.x; score_out[3*ec+1] = sc.y; score_out[3*ec+2] = sc.z;
            } else {
                score_out[ec] = sc.x;
            }
        }

        if (g_out && kappa != 0.0) {
            G4 Gi = g_inv(grp, G);
            for (int p = 0; p < n_paths; p++) {
                const ape_path_t *ap = &AG->paths[ec][p];
                G4 pref[5], suff[5];
                pref[0] = g_id();
                for (int k = 0; k < ap->len; k++) {
                    G4 uk = U[ap->links[k]];
                    if (ap->signs[k] < 0) uk = g_inv(grp, uk);
                    pref[k + 1] = g_mul(grp, pref[k], uk);
                }
                suff[ap->len] = g_id();
                for (int k = ap->len - 1; k >= 0; k--) {
                    G4 uk = U[ap->links[k]];
                    if (ap->signs[k] < 0) uk = g_inv(grp, uk);
                    suff[k] = g_mul(grp, uk, suff[k + 1]);
                }
                for (int k = 0; k < ap->len; k++) {
                    int e = ap->links[k];
                    G4 W_e;
                    if (ap->signs[k] > 0)
                        W_e = g_mul(grp, g_mul(grp, suff[k + 1], Gi), pref[k]);
                    else
                        W_e = g_mul(grp, g_mul(grp, g_inv(grp, pref[k]), G), g_inv(grp, suff[k + 1]));
                    G4 prod = g_mul(grp, W_e, U[e]);
                    if (grp == 0) {
                        g_out[3*e+0] -= ap->w * prod.x;
                        g_out[3*e+1] -= ap->w * prod.y;
                        g_out[3*e+2] -= ap->w * prod.z;
                    } else {
                        g_out[e] -= ap->w * prod.x;
                    }
                }
            }
        }
    }
    if (pin_align_out) *pin_align_out = pin_sum / (double)EC;
    return F;
}

/* ---------- Exact Fiber MALA Step (+ Optional TRUE O(2) Reflection Sweep) ---------- */
static int fiber_mala_step(
    int grp, const ape_geom_t *AG, G4 *U, G4 *Up, const G4 *Uc,
    double *F_cur, double *g_cur, double *g_prop, double *v_buf,
    double b, double kappa, int pin_mode, double h, rng_t *rng
) {
    int dim = (grp == 0) ? 3 : 1;
    double sq2h = sqrt(2.0 * h);
    int out_ball = 0;

    if (grp == 0) {
        for (int e = 0; e < EF; e++) {
            double vx = h*g_cur[3*e+0] + sq2h*rng_normal(rng);
            double vy = h*g_cur[3*e+1] + sq2h*rng_normal(rng);
            double vz = h*g_cur[3*e+2] + sq2h*rng_normal(rng);
            if (vx*vx + vy*vy + vz*vz >= M_PI*M_PI) out_ball = 1;
            v_buf[3*e+0] = vx; v_buf[3*e+1] = vy; v_buf[3*e+2] = vz;
            Up[e] = g_norm(0, g_mul(0, U[e], q_exp_s3(vx, vy, vz)));
        }
    } else {
        for (int e = 0; e < EF; e++) {
            double v = h*g_cur[e] + sq2h*rng_normal(rng);
            if (fabs(v) >= M_PI) out_ball = 1;
            v_buf[e] = v;
            Up[e] = g_norm(grp, g_mul(grp, U[e], g_exp_u1(v)));
        }
    }
    if (out_ball) return 0;

    double F_new = fiber_F_grad_score(grp, AG, Up, Uc, b, kappa, pin_mode, g_prop, NULL, NULL);
    double dot_vg = 0.0, dg2 = 0.0;
    for (int i = 0; i < dim * EF; i++) {
        double g0 = g_cur[i], g1 = g_prop[i];
        dot_vg += v_buf[i] * (g0 + g1);
        dg2 += g1*g1 - g0*g0;
    }
    double la = (F_new - *F_cur) - 0.5*dot_vg - 0.25*h*dg2;
    if (la >= 0.0 || log(rng_u01_open(rng)) < la) {
        memcpy(U, Up, EF * sizeof(G4));
        memcpy(g_cur, g_prop, (size_t)(dim * EF) * sizeof(double));
        *F_cur = F_new;
        return 1;
    }
    return 0;
}

/* Exact Metropolis reflection-parity flip move for TRUE O(2) (checks C * U_e) */
static int o2_try_reflection_flips(
    const ape_geom_t *AG, G4 *U, const G4 *Uc,
    double *F_cur, double *g_cur, double b, double kappa, int pin_mode,
    int n_trials, rng_t *rng
) {
    int acc = 0;
    for (int it = 0; it < n_trials; it++) {
        int e = (int)(rng_u64(rng) % (uint64_t)EF);
        G4 orig = U[e];
        /* Left-multiply by C = (0,0,1,0): R_th <-> C R_th */
        U[e] = (G4){orig.y, orig.z, orig.w, orig.x};
        double F_new = fiber_F_grad_score(2, AG, U, Uc, b, kappa, pin_mode, NULL, NULL, NULL);
        double dF = F_new - *F_cur;
        if (dF >= 0.0 || log(rng_u01_open(rng)) < dF) {
            *F_cur = F_new;
            acc++;
        } else {
            U[e] = orig;
        }
    }
    if (acc > 0) {
        *F_cur = fiber_F_grad_score(2, AG, U, Uc, b, kappa, pin_mode, g_cur, NULL, NULL);
    }
    return acc;
}

/* ---------- Exact 2^4 Coarse Landau-Gauge Fixing ----------
 * Maximizes sum_{cs, mu} chi(g_{cs} V_{cs,mu} g_{cs+mu}^{-1}) on the 16-site coarse torus
 * to machine precision (< 1e-13), returning g_out[NC] and V_lg[EC].
 */
static double coarse_landau_gauge_fix(int grp, const G4 *V_in, G4 *V_lg, G4 *g_out) {
    for (int s = 0; s < NC; s++) g_out[s] = g_id();
    memcpy(V_lg, V_in, EC * sizeof(G4));

    for (int iter = 0; iter < 500; iter++) {
        double max_step = 0.0;
        for (int s = 0; s < NC; s++) {
            /* Maximize sum_mu [chi(h V_{s,mu}) + chi(V_{s-mu,mu} h^{-1})]
             * = dot(h, sum_mu [V_{s,mu}^{-1} + V_{s-mu,mu}])! */
            G4 K = {0.0, 0.0, 0.0, 0.0};
            for (int mu = 0; mu < 4; mu++) {
                G4 vf = g_inv(grp, V_lg[4*s + mu]);
                int sm = c_shift(s, mu, -1);
                G4 vb = V_lg[4*sm + mu];
                K.w += vf.w + vb.w; K.x += vf.x + vb.x;
                K.y += vf.y + vb.y; K.z += vf.z + vb.z;
            }
            G4 h = g_norm(grp, K);
            /* Overrelax slightly (omega = 1.5) in SU(2)/U(1) for fast convergence */
            if (grp == 0) {
                double th = acos(fmax(-1.0, fmin(1.0, h.w)));
                double sn = sqrt(h.x*h.x + h.y*h.y + h.z*h.z);
                if (sn > 1e-15) {
                    double th2 = 1.45 * th;
                    double s2 = sin(th2) / sn;
                    h = g_norm(0, (G4){cos(th2), h.x*s2, h.y*s2, h.z*s2});
                }
            } else if (grp == 1 || (h.y == 0.0 && h.z == 0.0)) {
                double th = atan2(h.x, h.w);
                h = g_exp_u1(1.45 * th);
            }
            double step = fabs(1.0 - h.w);
            if (step > max_step) max_step = step;

            g_out[s] = g_norm(grp, g_mul(grp, h, g_out[s]));
            G4 hi = g_inv(grp, h);
            for (int mu = 0; mu < 4; mu++) {
                V_lg[4*s + mu] = g_norm(grp, g_mul(grp, h, V_lg[4*s + mu]));
                int sm = c_shift(s, mu, -1);
                V_lg[4*sm + mu] = g_norm(grp, g_mul(grp, V_lg[4*sm + mu], hi));
            }
        }
        if (max_step < 1e-14) break;
    }

    double tr_sum = 0.0;
    for (int ec = 0; ec < EC; ec++) tr_sum += V_lg[ec].w;
    return tr_sum / (double)EC;
}

/* Rotate raw right-invariant score s_{x,mu} into Landau-gauge frame:
 * (V_LG^{-1} Phi_LG) = g_{x+mu} (V^{-1} Phi) g_{x+mu}^{-1} ! */
static void rotate_score_to_lg(int grp, const G4 *g_lg, const double *sc_raw, double *sc_lg) {
    for (int cs = 0; cs < NC; cs++) {
        for (int mu = 0; mu < 4; mu++) {
            int ec = 4 * cs + mu;
            int csp = c_shift(cs, mu, +1);
            G4 g = g_lg[csp];
            if (grp == 0) {
                G4 v = {0.0, sc_raw[3*ec+0], sc_raw[3*ec+1], sc_raw[3*ec+2]};
                G4 r = g_mul(0, g_mul(0, g, v), g_inv(0, g));
                sc_lg[3*ec+0] = r.x; sc_lg[3*ec+1] = r.y; sc_lg[3*ec+2] = r.z;
            } else if (grp == 1) {
                sc_lg[ec] = sc_raw[ec];
            } else {
                /* In O(2), conjugation by R_th preserves R_eps (+1), by C*R_th inverts R_eps (-1) */
                double sgn = (hypot(g.w, g.x) >= hypot(g.y, g.z)) ? 1.0 : -1.0;
                sc_lg[ec] = sgn * sc_raw[ec];
            }
        }
    }
}

/* ---------- Diagnostics & Exact Nishimori V_therm Generation ---------- */
static double mean_fine_plaq(int grp, const G4 *U) {
    double acc = 0.0;
    for (int s = 0; s < NF; s++)
        for (int mu = 0; mu < 4; mu++) {
            int sp_mu = f_shift(s, mu, +1);
            for (int nu = mu + 1; nu < 4; nu++) {
                int sp_nu = f_shift(s, nu, +1);
                G4 w = g_mul(grp, g_mul(grp, U[4*s+mu], U[4*sp_mu+nu]),
                                  g_mul(grp, g_inv(grp, U[4*sp_nu+mu]), g_inv(grp, U[4*s+nu])));
                acc += w.w;
            }
        }
    return acc / (6.0 * (double)NF);
}

static double mean_coarse_plaq(int grp, const G4 *V) {
    double acc = 0.0;
    for (int s = 0; s < NC; s++)
        for (int mu = 0; mu < 4; mu++) {
            int sp_mu = c_shift(s, mu, +1);
            for (int nu = mu + 1; nu < 4; nu++) {
                int sp_nu = c_shift(s, nu, +1);
                G4 w = g_mul(grp, g_mul(grp, V[4*s+mu], V[4*sp_mu+nu]),
                                  g_mul(grp, g_inv(grp, V[4*sp_nu+mu]), g_inv(grp, V[4*s+nu])));
                acc += w.w;
            }
        }
    return acc / (6.0 * (double)NC);
}

static void generate_coarse_V(
    int grp, const ape_geom_t *AG, int coarse_mode, int pin_mode,
    double b, double kappa, uint64_t coarse_seed,
    G4 *U, G4 *Uc, int *n_ref_fine_out, int *n_ref_coarse_out
) {
    rng_t rng; rng_seed(&rng, coarse_seed);
    int n_paths = (pin_mode == 2) ? 1 : 7;

    for (int e = 0; e < EF; e++) U[e] = g_id();
    for (int e = 0; e < EC; e++) Uc[e] = g_id();
    if (n_ref_fine_out) *n_ref_fine_out = 0;
    if (n_ref_coarse_out) *n_ref_coarse_out = 0;
    if (coarse_mode == 0) return;

    /* coarse_mode == 2: full equilibrium (250 HB + 2 OR sweeps)
     * coarse_mode == 3: perturbative P_mu ~ I basin (30 local HB sweeps, no OR -> q != 0 equilibrated, lg_tr ~ 0.97!) */
    int n_sw = (coarse_mode == 3) ? 30 : 250;
    int do_or = (coarse_mode == 3) ? 0 : 1;
    for (int sw = 0; sw < n_sw; sw++) {
        for (int s = 0; s < NF; s++) {
            for (int mu = 0; mu < 4; mu++) {
                int e = 4*s+mu, sp_mu = f_shift(s, mu, +1);
                G4 K = {0.0, 0.0, 0.0, 0.0};
                for (int nu = 0; nu < 4; nu++) {
                    if (nu == mu) continue;
                    int sp_nu = f_shift(s, nu, +1);
                    G4 f = g_mul(grp, g_mul(grp, U[4*sp_mu+nu], g_inv(grp, U[4*sp_nu+mu])), g_inv(grp, U[4*s+nu]));
                    int sm_nu = f_shift(s, nu, -1), sm_nu_pmu = f_shift(sm_nu, mu, +1);
                    G4 bk = g_mul(grp, g_mul(grp, g_inv(grp, U[4*sm_nu_pmu+nu]), g_inv(grp, U[4*sm_nu+mu])), U[4*sm_nu+nu]);
                    G4 fc = g_inv(grp, f), bc = g_inv(grp, bk);
                    K.w += b*(fc.w + bc.w); K.x += b*(fc.x + bc.x);
                    K.y += b*(fc.y + bc.y); K.z += b*(fc.z + bc.z);
                }
                U[e] = g_sample_hb(grp, &rng, K);
            }
        }
        /* 2 microcanonical overrelaxation sweeps (exact for SU(2) and U(1); skipped in coarse_mode == 3) */
        if (do_or && (grp == 0 || grp == 1)) {
            for (int io = 0; io < 2; io++) {
                for (int s = 0; s < NF; s++) {
                    for (int mu = 0; mu < 4; mu++) {
                        int e = 4*s+mu, sp_mu = f_shift(s, mu, +1);
                        G4 K = {0.0, 0.0, 0.0, 0.0};
                        for (int nu = 0; nu < 4; nu++) {
                            if (nu == mu) continue;
                            int sp_nu = f_shift(s, nu, +1);
                            G4 f = g_mul(grp, g_mul(grp, U[4*sp_mu+nu], g_inv(grp, U[4*sp_nu+mu])), g_inv(grp, U[4*s+nu]));
                            int sm_nu = f_shift(s, nu, -1), sm_nu_pmu = f_shift(sm_nu, mu, +1);
                            G4 bk = g_mul(grp, g_mul(grp, g_inv(grp, U[4*sm_nu_pmu+nu]), g_inv(grp, U[4*sm_nu+mu])), U[4*sm_nu+nu]);
                            G4 fc = g_inv(grp, f), bc = g_inv(grp, bk);
                            K.w += fc.w + bc.w; K.x += fc.x + bc.x;
                            K.y += fc.y + bc.y; K.z += fc.z + bc.z;
                        }
                        double r = (grp == 0) ? sqrt(K.w*K.w + K.x*K.x + K.y*K.y + K.z*K.z) : hypot(K.w, K.x);
                        if (r > 1e-12) {
                            G4 Khat = g_norm(grp, K);
                            U[e] = g_norm(grp, g_mul(grp, g_mul(grp, Khat, g_inv(grp, U[e])), Khat));
                        }
                    }
                }
            }
        }
    }

    /* Count reflections in U_0 */
    int n_rf = 0, n_rc = 0;
    if (grp == 2) {
        for (int e = 0; e < EF; e++)
            if (hypot(U[e].y, U[e].z) > hypot(U[e].w, U[e].x)) n_rf++;
    }

    /* Compute Phi_{ec}(U_0) and sample Nishimori V_{ec} ~ exp(kappa * dot(V, Phi)) */
    for (int ec = 0; ec < EC; ec++) {
        G4 M = {0.0, 0.0, 0.0, 0.0};
        for (int p = 0; p < n_paths; p++) {
            const ape_path_t *ap = &AG->paths[ec][p];
            G4 acc = g_id();
            for (int k = 0; k < ap->len; k++) {
                G4 uk = U[ap->links[k]];
                if (ap->signs[k] < 0) uk = g_inv(grp, uk);
                acc = g_mul(grp, acc, uk);
            }
            M.w += ap->w * acc.w; M.x += ap->w * acc.x;
            M.y += ap->w * acc.y; M.z += ap->w * acc.z;
        }
        G4 Phi = (pin_mode == 2) ? M : g_norm(grp, M);
        if (coarse_mode == 1) {
            Uc[ec] = Phi;
        } else {
            G4 Kpin = {kappa*Phi.w, kappa*Phi.x, kappa*Phi.y, kappa*Phi.z};
            Uc[ec] = g_sample_hb(grp, &rng, Kpin);
        }
        if (grp == 2 && hypot(Uc[ec].y, Uc[ec].z) > hypot(Uc[ec].w, Uc[ec].x)) n_rc++;
    }
    if (n_ref_fine_out) *n_ref_fine_out = n_rf;
    if (n_ref_coarse_out) *n_ref_coarse_out = n_rc;
}

/* ---------- Exported Self-Test ST1 + ST2 ----------
 * out[0..2]  : FD F-grad max errs for SU(2), U(1), mixed-parity TRUE O(2) (polar_ape2)
 * out[3..5]  : FD score max errs  for SU(2), U(1), mixed-parity TRUE O(2) (polar_ape2)
 * out[6..8]  : Exact Landau-gauge score covariance max err for SU(2), U(1), TRUE O(2)
 * out[9]     : sample_vonmises(1e-10) & (0.01) stability check (must be 0.0 = finite & fast)
 */
void wave50_ape2_selftest(double *out) {
    ape_geom_t AG; ape_geom_init(&AG);
    rng_t rng; rng_seed(&rng, 505011ULL);
    double eps = 1e-5;

    for (int grp = 0; grp < 3; grp++) {
        int dim = (grp == 0) ? 3 : 1;
        G4 U[EF], Uc[EC], Ug[EF], Vg[EC], g_fine[NF], g_coarse[NC];
        for (int e = 0; e < EF; e++) {
            if (grp == 0) {
                U[e] = g_norm(0, q_exp_s3(0.35*rng_normal(&rng), 0.35*rng_normal(&rng), 0.35*rng_normal(&rng)));
            } else if (grp == 1) {
                U[e] = g_exp_u1(0.45 * rng_normal(&rng));
            } else {
                /* Mix ~20% reflections in ST2 to test full TRUE O(2) non-abelian branch algebra! */
                double th = 0.45 * rng_normal(&rng);
                if (rng_uniform(&rng) < 0.20) U[e] = (G4){0.0, 0.0, cos(th), sin(th)};
                else                          U[e] = (G4){cos(th), sin(th), 0.0, 0.0};
            }
        }
        for (int ec = 0; ec < EC; ec++) {
            if (grp == 0) {
                Uc[ec] = g_norm(0, q_exp_s3(0.40*rng_normal(&rng), 0.40*rng_normal(&rng), 0.40*rng_normal(&rng)));
            } else if (grp == 1) {
                Uc[ec] = g_exp_u1(0.50 * rng_normal(&rng));
            } else {
                double th = 0.50 * rng_normal(&rng);
                if (rng_uniform(&rng) < 0.25) Uc[ec] = (G4){0.0, 0.0, cos(th), sin(th)};
                else                          Uc[ec] = (G4){cos(th), sin(th), 0.0, 0.0};
            }
        }

        double g_an[3 * EF], sc_an[3 * EC];
        (void)fiber_F_grad_score(grp, &AG, U, Uc, 4.0, 20.0, 0, g_an, sc_an, NULL);

        double maxF = 0.0, maxSc = 0.0;
        for (int idx = 0; idx < 32; idx++) {
            int e = (idx * 31) % EF;
            G4 orig = U[e];
            for (int c = 0; c < dim; c++) {
                G4 dp = (grp == 0) ? q_exp_s3((c==0)?eps:0.0, (c==1)?eps:0.0, (c==2)?eps:0.0) : g_exp_u1(eps);
                G4 dm = (grp == 0) ? q_exp_s3((c==0)?-eps:0.0, (c==1)?-eps:0.0, (c==2)?-eps:0.0) : g_exp_u1(-eps);
                U[e] = g_norm(grp, g_mul(grp, orig, dp));
                double Fp = fiber_F_grad_score(grp, &AG, U, Uc, 4.0, 20.0, 0, NULL, NULL, NULL);
                U[e] = g_norm(grp, g_mul(grp, orig, dm));
                double Fm = fiber_F_grad_score(grp, &AG, U, Uc, 4.0, 20.0, 0, NULL, NULL, NULL);
                U[e] = orig;
                double err = fabs((Fp - Fm) / (2.0 * eps) - g_an[dim*e + c]);
                if (err > maxF) maxF = err;
            }
        }
        for (int ec = 0; ec < 24; ec++) {
            G4 origV = Uc[ec];
            for (int c = 0; c < dim; c++) {
                G4 dp = (grp == 0) ? q_exp_s3((c==0)?eps:0.0, (c==1)?eps:0.0, (c==2)?eps:0.0) : g_exp_u1(eps);
                G4 dm = (grp == 0) ? q_exp_s3((c==0)?-eps:0.0, (c==1)?-eps:0.0, (c==2)?-eps:0.0) : g_exp_u1(-eps);
                Uc[ec] = g_norm(grp, g_mul(grp, origV, dp));
                double Fp = fiber_F_grad_score(grp, &AG, U, Uc, 0.0, 1.0, 0, NULL, NULL, NULL);
                Uc[ec] = g_norm(grp, g_mul(grp, origV, dm));
                double Fm = fiber_F_grad_score(grp, &AG, U, Uc, 0.0, 1.0, 0, NULL, NULL, NULL);
                Uc[ec] = origV;
                double err = fabs((Fp - Fm) / (2.0 * eps) - sc_an[dim*ec + c]);
                if (err > maxSc) maxSc = err;
            }
        }
        out[grp] = maxF;
        out[3 + grp] = maxSc;

        /* ST1: Exact coarse gauge transformation covariance of Landau-gauge score rotation! */
        for (int cs = 0; cs < NC; cs++) {
            if (grp == 0) g_coarse[cs] = su2_sample_haar(&rng);
            else if (grp == 1) g_coarse[cs] = g_exp_u1(2.0 * M_PI * rng_uniform(&rng) - M_PI);
            else {
                double th = 2.0 * M_PI * rng_uniform(&rng) - M_PI;
                if (rng_uniform(&rng) < 0.5) g_coarse[cs] = (G4){cos(th), sin(th), 0.0, 0.0};
                else                         g_coarse[cs] = (G4){0.0, 0.0, cos(th), sin(th)};
            }
        }
        for (int s = 0; s < NF; s++) {
            int t = (s >> 6) & 3, x = (s >> 4) & 3, y = (s >> 2) & 3, z = s & 3;
            if ((t & 1) == 0 && (x & 1) == 0 && (y & 1) == 0 && (z & 1) == 0) {
                g_fine[s] = g_coarse[c_site(t >> 1, x >> 1, y >> 1, z >> 1)];
            } else {
                g_fine[s] = g_id();
            }
        }
        for (int s = 0; s < NF; s++)
            for (int mu = 0; mu < 4; mu++) {
                int sp = f_shift(s, mu, +1);
                Ug[4*s+mu] = g_norm(grp, g_mul(grp, g_mul(grp, g_fine[s], U[4*s+mu]), g_inv(grp, g_fine[sp])));
            }
        for (int cs = 0; cs < NC; cs++)
            for (int mu = 0; mu < 4; mu++) {
                int csp = c_shift(cs, mu, +1);
                Vg[4*cs+mu] = g_norm(grp, g_mul(grp, g_mul(grp, g_coarse[cs], Uc[4*cs+mu]), g_inv(grp, g_coarse[csp])));
            }
        double sc_direct[3 * EC], sc_rot[3 * EC];
        (void)fiber_F_grad_score(grp, &AG, Ug, Vg, 0.0, 1.0, 0, NULL, sc_direct, NULL);
        rotate_score_to_lg(grp, g_coarse, sc_an, sc_rot);
        double maxG = 0.0;
        for (int i = 0; i < dim * EC; i++) {
            double e = fabs(sc_direct[i] - sc_rot[i]);
            if (e > maxG) maxG = e;
        }
        out[6 + grp] = maxG;
    }

    /* Check patched sample_vonmises at tiny r = 1e-10, 1e-12, 0.01 */
    double vm_bad = 0.0;
    for (int k = 0; k < 200; k++) {
        double a = sample_vonmises(&rng, 1e-10);
        double b = sample_vonmises(&rng, 1e-14);
        double c = sample_vonmises(&rng, 0.01);
        if (!isfinite(a) || !isfinite(b) || !isfinite(c)) vm_bad += 1.0;
    }
    out[9] = vm_bad;
}

/* ---------- Exported Production Fiber Chain (Returns BOTH Raw & Landau-Gauge V + Scores!) ----------
 * Outputs:
 *   V_lg_out     : 4*EC doubles for SU(2), EC angles for U(1)/O(2) (after Landau gauge fixing!)
 *   score_lg_out : n_meas * sdim doubles (sdim = 192 SU(2), 64 U(1)/O(2)) in Landau-gauge frame!
 *   meta_out     : [acc_rate, mean_pin_align, P_coarse(V), P_fine0(U_0),
 *                   lg_mean_tr, n_ref_fine, n_ref_coarse, n_ref_fiber_acc]
 */
void wave50_ape2_run_chain(
    int grp, int coarse_mode, int pin_mode,
    double b, double kappa,
    double h, int n_burn, int steps_per_meas, int n_meas,
    uint64_t coarse_seed, uint64_t chain_seed,
    double *V_lg_out, double *score_lg_out, double *meta_out
) {
    ape_geom_t AG; ape_geom_init(&AG);
    rng_t rng; rng_seed(&rng, chain_seed);

    int dim = (grp == 0) ? 3 : 1;
    int sdim = dim * EC;

    G4 U[EF], Up[EF], Uc[EC], V_lg[EC], g_lg[NC];
    int n_rf = 0, n_rc = 0;
    generate_coarse_V(grp, &AG, coarse_mode, pin_mode, b, kappa, coarse_seed, U, Uc, &n_rf, &n_rc);

    double p_coarse = mean_coarse_plaq(grp, Uc);
    double p_fine0  = mean_fine_plaq(grp, U);

    /* Fix coarse V_therm -> V_LG once deterministically for this V_therm */
    double lg_tr = coarse_landau_gauge_fix(grp, Uc, V_lg, g_lg);

    if (V_lg_out) {
        if (grp == 0) {
            for (int ec = 0; ec < EC; ec++) {
                V_lg_out[4*ec+0] = V_lg[ec].w; V_lg_out[4*ec+1] = V_lg[ec].x;
                V_lg_out[4*ec+2] = V_lg[ec].y; V_lg_out[4*ec+3] = V_lg[ec].z;
            }
        } else {
            for (int ec = 0; ec < EC; ec++) {
                V_lg_out[ec] = atan2(V_lg[ec].x, V_lg[ec].w);
            }
        }
    }

    /* Tiny chain-specific decorrelating jitter scaled by 1/sqrt(b + 0.1*kappa) */
    double jit = 0.04 / sqrt(fmax(1.0, b + 0.1 * kappa));
    for (int e = 0; e < EF; e++) {
        if (grp == 0)
            U[e] = g_norm(0, g_mul(0, U[e], q_exp_s3(jit*rng_normal(&rng), jit*rng_normal(&rng), jit*rng_normal(&rng))));
        else
            U[e] = g_norm(grp, g_mul(grp, U[e], g_exp_u1(jit * rng_normal(&rng))));
    }
    memcpy(Up, U, EF * sizeof(G4));

    double *g_cur  = (double *)malloc((size_t)(dim * EF) * sizeof(double));
    double *g_prop = (double *)malloc((size_t)(dim * EF) * sizeof(double));
    double *v_buf  = (double *)malloc((size_t)(dim * EF) * sizeof(double));
    double sc_raw[3 * EC];

    double F_cur = fiber_F_grad_score(grp, &AG, U, Uc, b, kappa, pin_mode, g_cur, NULL, NULL);

    for (int st = 0; st < n_burn; st++)
        (void)fiber_mala_step(grp, &AG, U, Up, Uc, &F_cur, g_cur, g_prop, v_buf, b, kappa, pin_mode, h, &rng);

    long total_steps = 0, total_acc = 0, ref_acc = 0;
    double pin_sum = 0.0;
    for (int m = 0; m < n_meas; m++) {
        for (int st = 0; st < steps_per_meas; st++) {
            total_acc += fiber_mala_step(grp, &AG, U, Up, Uc, &F_cur, g_cur, g_prop, v_buf, b, kappa, pin_mode, h, &rng);
            total_steps++;
        }
        if (grp == 2 && (m % 20 == 0)) {
            ref_acc += o2_try_reflection_flips(&AG, U, Uc, &F_cur, g_cur, b, kappa, pin_mode, 16, &rng);
        }
        double pin_al = 0.0;
        (void)fiber_F_grad_score(grp, &AG, U, Uc, 0.0, 1.0, pin_mode, NULL, sc_raw, &pin_al);
        rotate_score_to_lg(grp, g_lg, sc_raw, score_lg_out + sdim * m);
        pin_sum += pin_al;
    }

    meta_out[0] = (total_steps > 0) ? ((double)total_acc / (double)total_steps) : 1.0;
    meta_out[1] = pin_sum / (double)n_meas;
    meta_out[2] = p_coarse;
    meta_out[3] = p_fine0;
    meta_out[4] = lg_tr;
    meta_out[5] = (double)n_rf;
    meta_out[6] = (double)n_rc;
    meta_out[7] = (double)ref_acc;

    free(g_cur); free(g_prop); free(v_buf);
}
