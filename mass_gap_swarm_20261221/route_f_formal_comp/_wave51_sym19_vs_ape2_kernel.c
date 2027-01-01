/*
 * _wave51_sym19_vs_ape2_kernel.c
 *
 * Wave 51 Mechanism Hunt #6 — Experiment 3:
 * High-b (b = 16, 32) Asymptotic-Scaling Check comparing:
 *   - pin_mode = 0: polar_ape2(1/4)            [7 paths: 1 straight + 6 one-step staples, w=0.25]
 *   - pin_mode = 3: polar_sym19(0.10, 0.15, 0) [31 paths: 1 straight + 6 staples w1=0.10 +
 *                                               24 two-plane L-staples w2/2=0.075, matching
 *                                               Route B Wave 28 verify_wave28.py bit-for-bit!]
 * Supports arbitrary even fine size LF (e.g., 4^4 -> 2^4 and 6^4 -> 3^4!) across:
 *   grp = 0: SU(2),  grp = 1: KT-1 U(1),  grp = 2: KT-2 TRUE O(2) (exact G4 + patched von Mises!)
 *
 * Strictly inside /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp/.
 * Compile:
 *   cc -O3 -march=native -shared -fPIC -Wall -Wextra -Werror \
 *      -o _wave51_sym19_vs_ape2_kernel.so _wave51_sym19_vs_ape2_kernel.c -lm
 */

#include <math.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846264338327950288
#endif

#define MAX_PATHS 31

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
    else return (G4){a.w, -a.x, a.y, a.z};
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

/* ---------- Dynamic Fine/Coarse Lattice & General Path Blocking Geometry ---------- */
typedef struct { int len; double w; int links[6]; int signs[6]; } path_t;

typedef struct {
    int LF, NF, EF;
    int LC, NC, EC;
    int n_paths;
    int *f_nbr_p, *f_nbr_m;  /* EF */
    int *c_nbr_p, *c_nbr_m;  /* EC */
    path_t *paths;           /* EC * MAX_PATHS */
} geom_t;

static inline int idx4(int L, int t, int x, int y, int z) {
    return ((t * L + x) * L + y) * L + z;
}

static void add_step_path(const geom_t *G, path_t *out, int x0, double w, int len, const int *dirs, const int *sgs) {
    out->len = len;
    out->w = w;
    int cur = x0;
    for (int k = 0; k < len; k++) {
        int d = dirs[k], sg = sgs[k];
        if (sg > 0) {
            out->links[k] = 4 * cur + d;
            out->signs[k] = +1;
            cur = G->f_nbr_p[4 * cur + d];
        } else {
            cur = G->f_nbr_m[4 * cur + d];
            out->links[k] = 4 * cur + d;
            out->signs[k] = -1;
        }
    }
}

static void geom_init(geom_t *G, int LF, int pin_mode) {
    G->LF = LF; G->NF = LF * LF * LF * LF; G->EF = 4 * G->NF;
    G->LC = LF / 2; G->NC = G->LC * G->LC * G->LC * G->LC; G->EC = 4 * G->NC;
    G->f_nbr_p = (int *)malloc((size_t)G->EF * sizeof(int));
    G->f_nbr_m = (int *)malloc((size_t)G->EF * sizeof(int));
    G->c_nbr_p = (int *)malloc((size_t)G->EC * sizeof(int));
    G->c_nbr_m = (int *)malloc((size_t)G->EC * sizeof(int));
    G->paths   = (path_t *)calloc((size_t)(G->EC * MAX_PATHS), sizeof(path_t));

    for (int t = 0; t < LF; t++)
     for (int x = 0; x < LF; x++)
      for (int y = 0; y < LF; y++)
       for (int z = 0; z < LF; z++) {
           int s = idx4(LF, t, x, y, z);
           int c[4] = {t, x, y, z};
           for (int d = 0; d < 4; d++) {
               int cp[4] = {t, x, y, z}, cm[4] = {t, x, y, z};
               cp[d] = (c[d] + 1) % LF; cm[d] = (c[d] + LF - 1) % LF;
               G->f_nbr_p[4*s + d] = idx4(LF, cp[0], cp[1], cp[2], cp[3]);
               G->f_nbr_m[4*s + d] = idx4(LF, cm[0], cm[1], cm[2], cm[3]);
           }
       }
    int LC = G->LC;
    for (int t = 0; t < LC; t++)
     for (int x = 0; x < LC; x++)
      for (int y = 0; y < LC; y++)
       for (int z = 0; z < LC; z++) {
           int s = idx4(LC, t, x, y, z);
           int c[4] = {t, x, y, z};
           for (int d = 0; d < 4; d++) {
               int cp[4] = {t, x, y, z}, cm[4] = {t, x, y, z};
               cp[d] = (c[d] + 1) % LC; cm[d] = (c[d] + LC - 1) % LC;
               G->c_nbr_p[4*s + d] = idx4(LC, cp[0], cp[1], cp[2], cp[3]);
               G->c_nbr_m[4*s + d] = idx4(LC, cm[0], cm[1], cm[2], cm[3]);
           }
       }

    /* pin_mode == 0: polar_ape2(0.25) -> 7 paths
     * pin_mode == 3: polar_sym19(w1=0.10, w2=0.15, w3=0) -> 31 paths (Route B W28 champion!) */
    G->n_paths = (pin_mode == 3) ? 31 : 7;
    double w1 = (pin_mode == 3) ? 0.10 : 0.25;
    double w2 = (pin_mode == 3) ? 0.15 : 0.0;

    for (int t = 0; t < LC; t++)
     for (int x = 0; x < LC; x++)
      for (int y = 0; y < LC; y++)
       for (int z = 0; z < LC; z++) {
           int cs = idx4(LC, t, x, y, z);
           int x0 = idx4(LF, 2*t, 2*x, 2*y, 2*z);
           for (int mu = 0; mu < 4; mu++) {
               int ec = 4 * cs + mu;
               path_t *plist = &G->paths[ec * MAX_PATHS];
               int pidx = 0;
               int trans[3], nt = 0;
               for (int nu = 0; nu < 4; nu++) if (nu != mu) trans[nt++] = nu;

               /* Path 0: straight (mu,+1),(mu,+1) weight 1.0 */
               int d0[2] = {mu, mu}, s0[2] = {+1, +1};
               add_step_path(G, &plist[pidx++], x0, 1.0, 2, d0, s0);

               /* Paths 1..6: 1-step staples weight w1 */
               for (int i = 0; i < 3; i++) {
                   int nu = trans[i];
                   for (int sg = +1; sg >= -1; sg -= 2) {
                       int dd[4] = {nu, mu, mu, nu}, ss[4] = {sg, +1, +1, -sg};
                       add_step_path(G, &plist[pidx++], x0, w1, 4, dd, ss);
                   }
               }

               /* Paths 7..30: 24 two-plane L-staples weight w2/2.0 (matching verify_wave28.py!) */
               if (pin_mode == 3) {
                   for (int i = 0; i < 3; i++) {
                       for (int j = i + 1; j < 3; j++) {
                           int n1 = trans[i], n2 = trans[j];
                           for (int s1 = +1; s1 >= -1; s1 -= 2) {
                               for (int s2 = +1; s2 >= -1; s2 -= 2) {
                                   int da[6] = {n1, n2, mu, mu, n2, n1};
                                   int sa[6] = {s1, s2, +1, +1, -s2, -s1};
                                   add_step_path(G, &plist[pidx++], x0, 0.5 * w2, 6, da, sa);

                                   int db[6] = {n2, n1, mu, mu, n1, n2};
                                   int sb[6] = {s2, s1, +1, +1, -s1, -s2};
                                   add_step_path(G, &plist[pidx++], x0, 0.5 * w2, 6, db, sb);
                               }
                           }
                       }
                   }
               }
           }
       }
}

static void geom_free(geom_t *G) {
    free(G->f_nbr_p); free(G->f_nbr_m);
    free(G->c_nbr_p); free(G->c_nbr_m);
    free(G->paths);
}

/* ---------- Fiber Action F, Gradient, and Score (Exact for polar_ape2 & polar_sym19!) ---------- */
static double fiber_F_grad_score(
    int grp, const geom_t *AG, const G4 *U, const G4 *Uc,
    double b, double kappa,
    double *g_out, double *score_out, double *pin_align_out
) {
    int dim = (grp == 0) ? 3 : 1;
    int NF = AG->NF, EF = AG->EF, EC = AG->EC, n_paths = AG->n_paths;
    if (g_out) memset(g_out, 0, (size_t)(dim * EF) * sizeof(double));
    double F = 0.0;

    if (b != 0.0) {
        for (int s = 0; s < NF; s++) {
            for (int mu = 0; mu < 4; mu++) {
                int e1 = 4 * s + mu, sp_mu = AG->f_nbr_p[e1];
                for (int nu = mu + 1; nu < 4; nu++) {
                    int e2 = 4 * sp_mu + nu, sp_nu = AG->f_nbr_p[4 * s + nu];
                    int e3 = 4 * sp_nu + mu, e4 = 4 * s + nu;
                    G4 u1 = U[e1], u2 = U[e2], u3 = U[e3], u4 = U[e4];
                    G4 u12 = g_mul(grp, u1, u2);
                    G4 u34i = g_mul(grp, g_inv(grp, u3), g_inv(grp, u4));
                    F += b * g_mul(grp, u12, u34i).w;
                    if (g_out) {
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
                            g_out[e1] -= b * p1.x; g_out[e2] -= b * p2.x;
                            g_out[e3] -= b * p3.x; g_out[e4] -= b * p4.x;
                        }
                    }
                }
            }
        }
    }

    double pin_sum = 0.0;
    for (int ec = 0; ec < EC; ec++) {
        const path_t *plist = &AG->paths[ec * MAX_PATHS];
        G4 M = {0.0, 0.0, 0.0, 0.0};
        for (int p = 0; p < n_paths; p++) {
            const path_t *ap = &plist[p];
            G4 acc = g_id();
            for (int k = 0; k < ap->len; k++) {
                G4 uk = U[ap->links[k]];
                if (ap->signs[k] < 0) uk = g_inv(grp, uk);
                acc = g_mul(grp, acc, uk);
            }
            M.w += ap->w * acc.w; M.x += ap->w * acc.x;
            M.y += ap->w * acc.y; M.z += ap->w * acc.z;
        }
        G4 V = Uc[ec], Phi = {0,0,0,0}, G = {0,0,0,0};
        if (grp == 0) {
            double normM = sqrt(M.w*M.w + M.x*M.x + M.y*M.y + M.z*M.z);
            if (normM < 1e-12) {
                if (score_out) score_out[3*ec+0] = score_out[3*ec+1] = score_out[3*ec+2] = 0.0;
                continue;
            }
            double invN = 1.0 / normM;
            Phi = (G4){M.w*invN, M.x*invN, M.y*invN, M.z*invN};
            double dotBV = g_dot(Phi, V);
            pin_sum += dotBV; F += kappa * dotBV;
            if (g_out && kappa != 0.0) {
                double fac = kappa * invN;
                G = (G4){fac*(V.w - dotBV*Phi.w), fac*(V.x - dotBV*Phi.x),
                         fac*(V.y - dotBV*Phi.y), fac*(V.z - dotBV*Phi.z)};
            }
        } else if (grp == 1) {
            double normM = hypot(M.w, M.x);
            if (normM < 1e-12) { if (score_out) score_out[ec] = 0.0; continue; }
            double invN = 1.0 / normM;
            Phi = (G4){M.w*invN, M.x*invN, 0.0, 0.0};
            double dotBV = Phi.w*V.w + Phi.x*V.x;
            pin_sum += dotBV; F += kappa * dotBV;
            if (g_out && kappa != 0.0) {
                double fac = kappa * invN;
                G = (G4){fac*(V.w - dotBV*Phi.w), fac*(V.x - dotBV*Phi.x), 0.0, 0.0};
            }
        } else {
            double n0 = hypot(M.w, M.x), n1 = hypot(M.y, M.z);
            if (n0 >= n1) {
                if (n0 < 1e-12) { if (score_out) score_out[ec] = 0.0; continue; }
                double invN = 1.0 / n0;
                Phi = (G4){M.w*invN, M.x*invN, 0.0, 0.0};
                double dotBV = Phi.w*V.w + Phi.x*V.x;
                pin_sum += dotBV; F += kappa * dotBV;
                if (g_out && kappa != 0.0) {
                    double fac = kappa * invN;
                    G = (G4){fac*(V.w - dotBV*Phi.w), fac*(V.x - dotBV*Phi.x), 0.0, 0.0};
                }
            } else {
                double invN = 1.0 / n1;
                Phi = (G4){0.0, 0.0, M.y*invN, M.z*invN};
                double dotBV = Phi.y*V.y + Phi.z*V.z;
                pin_sum += dotBV; F += kappa * dotBV;
                if (g_out && kappa != 0.0) {
                    double fac = kappa * invN;
                    G = (G4){0.0, 0.0, fac*(V.y - dotBV*Phi.y), fac*(V.z - dotBV*Phi.z)};
                }
            }
        }

        if (score_out) {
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
                const path_t *ap = &plist[p];
                G4 pref[7], suff[7];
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

static int fiber_mala_step(
    int grp, const geom_t *AG, G4 *U, G4 *Up, const G4 *Uc,
    double *F_cur, double *g_cur, double *g_prop, double *v_buf,
    double b, double kappa, double h, rng_t *rng
) {
    int dim = (grp == 0) ? 3 : 1, EF = AG->EF;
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

    double F_new = fiber_F_grad_score(grp, AG, Up, Uc, b, kappa, g_prop, NULL, NULL);
    double dot_vg = 0.0, dg2 = 0.0;
    for (int i = 0; i < dim * EF; i++) {
        double g0 = g_cur[i], g1 = g_prop[i];
        dot_vg += v_buf[i] * (g0 + g1);
        dg2 += g1*g1 - g0*g0;
    }
    double la = (F_new - *F_cur) - 0.5*dot_vg - 0.25*h*dg2;
    if (la >= 0.0 || log(rng_u01_open(rng)) < la) {
        memcpy(U, Up, (size_t)EF * sizeof(G4));
        memcpy(g_cur, g_prop, (size_t)(dim * EF) * sizeof(double));
        *F_cur = F_new;
        return 1;
    }
    return 0;
}

static int o2_try_reflection_flips(
    const geom_t *AG, G4 *U, const G4 *Uc,
    double *F_cur, double *g_cur, double b, double kappa,
    int n_trials, rng_t *rng
) {
    int acc = 0, EF = AG->EF;
    for (int it = 0; it < n_trials; it++) {
        int e = (int)(rng_u64(rng) % (uint64_t)EF);
        G4 orig = U[e];
        U[e] = (G4){orig.y, orig.z, orig.w, orig.x};
        double F_new = fiber_F_grad_score(2, AG, U, Uc, b, kappa, NULL, NULL, NULL);
        double dF = F_new - *F_cur;
        if (dF >= 0.0 || log(rng_u01_open(rng)) < dF) { *F_cur = F_new; acc++; }
        else { U[e] = orig; }
    }
    if (acc > 0) *F_cur = fiber_F_grad_score(2, AG, U, Uc, b, kappa, g_cur, NULL, NULL);
    return acc;
}

static double coarse_landau_gauge_fix(int grp, const geom_t *AG, const G4 *V_in, G4 *V_lg, G4 *g_out) {
    int NC = AG->NC, EC = AG->EC;
    for (int s = 0; s < NC; s++) g_out[s] = g_id();
    memcpy(V_lg, V_in, (size_t)EC * sizeof(G4));

    for (int iter = 0; iter < 500; iter++) {
        double max_step = 0.0;
        for (int s = 0; s < NC; s++) {
            G4 K = {0.0, 0.0, 0.0, 0.0};
            for (int mu = 0; mu < 4; mu++) {
                G4 vf = g_inv(grp, V_lg[4*s + mu]);
                int sm = AG->c_nbr_m[4*s + mu];
                G4 vb = V_lg[4*sm + mu];
                K.w += vf.w + vb.w; K.x += vf.x + vb.x;
                K.y += vf.y + vb.y; K.z += vf.z + vb.z;
            }
            G4 h = g_norm(grp, K);
            if (grp == 0) {
                double th = acos(fmax(-1.0, fmin(1.0, h.w)));
                double sn = sqrt(h.x*h.x + h.y*h.y + h.z*h.z);
                if (sn > 1e-15) {
                    double th2 = 1.45 * th, s2 = sin(th2) / sn;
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
                int sm = AG->c_nbr_m[4*s + mu];
                V_lg[4*sm + mu] = g_norm(grp, g_mul(grp, V_lg[4*sm + mu], hi));
            }
        }
        if (max_step < 1e-14) break;
    }
    double tr_sum = 0.0;
    for (int ec = 0; ec < EC; ec++) tr_sum += V_lg[ec].w;
    return tr_sum / (double)EC;
}

static void rotate_score_to_lg(int grp, const geom_t *AG, const G4 *g_lg, const double *sc_raw, double *sc_lg) {
    int NC = AG->NC;
    for (int cs = 0; cs < NC; cs++) {
        for (int mu = 0; mu < 4; mu++) {
            int ec = 4 * cs + mu, csp = AG->c_nbr_p[ec];
            G4 g = g_lg[csp];
            if (grp == 0) {
                G4 v = {0.0, sc_raw[3*ec+0], sc_raw[3*ec+1], sc_raw[3*ec+2]};
                G4 r = g_mul(0, g_mul(0, g, v), g_inv(0, g));
                sc_lg[3*ec+0] = r.x; sc_lg[3*ec+1] = r.y; sc_lg[3*ec+2] = r.z;
            } else if (grp == 1) {
                sc_lg[ec] = sc_raw[ec];
            } else {
                double sgn = (hypot(g.w, g.x) >= hypot(g.y, g.z)) ? 1.0 : -1.0;
                sc_lg[ec] = sgn * sc_raw[ec];
            }
        }
    }
}

static double mean_coarse_plaq(int grp, const geom_t *AG, const G4 *V) {
    double acc = 0.0;
    for (int s = 0; s < AG->NC; s++)
        for (int mu = 0; mu < 4; mu++) {
            int sp_mu = AG->c_nbr_p[4*s + mu];
            for (int nu = mu + 1; nu < 4; nu++) {
                int sp_nu = AG->c_nbr_p[4*s + nu];
                G4 w = g_mul(grp, g_mul(grp, V[4*s+mu], V[4*sp_mu+nu]),
                                  g_mul(grp, g_inv(grp, V[4*sp_nu+mu]), g_inv(grp, V[4*s+nu])));
                acc += w.w;
            }
        }
    return acc / (6.0 * (double)AG->NC);
}

static void generate_coarse_V(
    int grp, const geom_t *AG, int coarse_mode,
    double b, double kappa, uint64_t coarse_seed,
    G4 *U, G4 *Uc, int *n_ref_fine_out, int *n_ref_coarse_out
) {
    rng_t rng; rng_seed(&rng, coarse_seed);
    int NF = AG->NF, EF = AG->EF, EC = AG->EC, n_paths = AG->n_paths;
    for (int e = 0; e < EF; e++) U[e] = g_id();
    for (int e = 0; e < EC; e++) Uc[e] = g_id();
    if (n_ref_fine_out) *n_ref_fine_out = 0;
    if (n_ref_coarse_out) *n_ref_coarse_out = 0;
    if (coarse_mode == 0) return; /* A0_EXACT_FLAT: exact V = I! */

    int n_sw = (coarse_mode == 3) ? 30 : 250;
    int do_or = (coarse_mode == 3) ? 0 : 1;
    for (int sw = 0; sw < n_sw; sw++) {
        for (int s = 0; s < NF; s++) {
            for (int mu = 0; mu < 4; mu++) {
                int e = 4*s + mu, sp_mu = AG->f_nbr_p[e];
                G4 K = {0.0, 0.0, 0.0, 0.0};
                for (int nu = 0; nu < 4; nu++) {
                    if (nu == mu) continue;
                    int sp_nu = AG->f_nbr_p[4*s + nu];
                    G4 f = g_mul(grp, g_mul(grp, U[4*sp_mu+nu], g_inv(grp, U[4*sp_nu+mu])), g_inv(grp, U[4*s+nu]));
                    int sm_nu = AG->f_nbr_m[4*s + nu], sm_nu_pmu = AG->f_nbr_p[4*sm_nu + mu];
                    G4 bk = g_mul(grp, g_mul(grp, g_inv(grp, U[4*sm_nu_pmu+nu]), g_inv(grp, U[4*sm_nu+mu])), U[4*sm_nu+nu]);
                    G4 fc = g_inv(grp, f), bc = g_inv(grp, bk);
                    K.w += b*(fc.w + bc.w); K.x += b*(fc.x + bc.x);
                    K.y += b*(fc.y + bc.y); K.z += b*(fc.z + bc.z);
                }
                U[e] = g_sample_hb(grp, &rng, K);
            }
        }
        if (do_or && (grp == 0 || grp == 1)) {
            for (int io = 0; io < 2; io++) {
                for (int s = 0; s < NF; s++) {
                    for (int mu = 0; mu < 4; mu++) {
                        int e = 4*s + mu, sp_mu = AG->f_nbr_p[e];
                        G4 K = {0.0, 0.0, 0.0, 0.0};
                        for (int nu = 0; nu < 4; nu++) {
                            if (nu == mu) continue;
                            int sp_nu = AG->f_nbr_p[4*s + nu];
                            G4 f = g_mul(grp, g_mul(grp, U[4*sp_mu+nu], g_inv(grp, U[4*sp_nu+mu])), g_inv(grp, U[4*s+nu]));
                            int sm_nu = AG->f_nbr_m[4*s + nu], sm_nu_pmu = AG->f_nbr_p[4*sm_nu + mu];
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

    int n_rf = 0, n_rc = 0;
    if (grp == 2) {
        for (int e = 0; e < EF; e++)
            if (hypot(U[e].y, U[e].z) > hypot(U[e].w, U[e].x)) n_rf++;
    }
    for (int ec = 0; ec < EC; ec++) {
        const path_t *plist = &AG->paths[ec * MAX_PATHS];
        G4 M = {0.0, 0.0, 0.0, 0.0};
        for (int p = 0; p < n_paths; p++) {
            const path_t *ap = &plist[p];
            G4 acc = g_id();
            for (int k = 0; k < ap->len; k++) {
                G4 uk = U[ap->links[k]];
                if (ap->signs[k] < 0) uk = g_inv(grp, uk);
                acc = g_mul(grp, acc, uk);
            }
            M.w += ap->w * acc.w; M.x += ap->w * acc.x;
            M.y += ap->w * acc.y; M.z += ap->w * acc.z;
        }
        G4 Phi = g_norm(grp, M);
        G4 Kpin = {kappa*Phi.w, kappa*Phi.x, kappa*Phi.y, kappa*Phi.z};
        Uc[ec] = g_sample_hb(grp, &rng, Kpin);
        if (grp == 2 && hypot(Uc[ec].y, Uc[ec].z) > hypot(Uc[ec].w, Uc[ec].x)) n_rc++;
    }
    if (n_ref_fine_out) *n_ref_fine_out = n_rf;
    if (n_ref_coarse_out) *n_ref_coarse_out = n_rc;
}

/* ---------- Exported Self-Test ST3 (polar_sym19(0.10, 0.15, 0) on LF=4 & LF=6!) ----------
 * out[0..2] : FD F-grad max errs (SU(2), U(1), mixed-parity TRUE O(2)) for polar_sym19 on 4^4->2^4
 * out[3..5] : FD score max errs  (SU(2), U(1), mixed-parity TRUE O(2)) for polar_sym19 on 4^4->2^4
 * out[6..8] : exact Landau-gauge score covariance max err (SU(2), U(1), TRUE O(2)) on 4^4->2^4
 * out[9]    : SU(2) polar_sym19 FD F-grad max err on 6^4->3^4
 * out[10]   : SU(2) polar_sym19 LG score cov max err on 6^4->3^4
 */
void wave51_sym19_selftest(double *out) {
    rng_t rng; rng_seed(&rng, 510033ULL);
    double eps = 1e-5;

    for (int test_case = 0; test_case < 4; test_case++) {
        int LF = (test_case < 3) ? 4 : 6;
        int grp = (test_case < 3) ? test_case : 0;
        geom_t AG; geom_init(&AG, LF, 3); /* polar_sym19(0.10, 0.15, 0) */
        int dim = (grp == 0) ? 3 : 1;
        int NF = AG.NF, EF = AG.EF, NC = AG.NC, EC = AG.EC;

        G4 *U  = (G4 *)malloc((size_t)EF * sizeof(G4));
        G4 *Uc = (G4 *)malloc((size_t)EC * sizeof(G4));
        G4 *Ug = (G4 *)malloc((size_t)EF * sizeof(G4));
        G4 *Vg = (G4 *)malloc((size_t)EC * sizeof(G4));
        G4 *gf = (G4 *)malloc((size_t)NF * sizeof(G4));
        G4 *gc = (G4 *)malloc((size_t)NC * sizeof(G4));

        for (int e = 0; e < EF; e++) {
            if (grp == 0) U[e] = g_norm(0, q_exp_s3(0.30*rng_normal(&rng), 0.30*rng_normal(&rng), 0.30*rng_normal(&rng)));
            else if (grp == 1) U[e] = g_exp_u1(0.40 * rng_normal(&rng));
            else {
                double th = 0.40 * rng_normal(&rng);
                U[e] = (rng_uniform(&rng) < 0.20) ? (G4){0,0,cos(th),sin(th)} : (G4){cos(th),sin(th),0,0};
            }
        }
        for (int ec = 0; ec < EC; ec++) {
            if (grp == 0) Uc[ec] = g_norm(0, q_exp_s3(0.35*rng_normal(&rng), 0.35*rng_normal(&rng), 0.35*rng_normal(&rng)));
            else if (grp == 1) Uc[ec] = g_exp_u1(0.45 * rng_normal(&rng));
            else {
                double th = 0.45 * rng_normal(&rng);
                Uc[ec] = (rng_uniform(&rng) < 0.25) ? (G4){0,0,cos(th),sin(th)} : (G4){cos(th),sin(th),0,0};
            }
        }

        double *g_an = (double *)malloc((size_t)(dim * EF) * sizeof(double));
        double *sc_an = (double *)malloc((size_t)(dim * EC) * sizeof(double));
        (void)fiber_F_grad_score(grp, &AG, U, Uc, 4.0, 19.0, g_an, sc_an, NULL);

        double maxF = 0.0, maxSc = 0.0;
        for (int idx = 0; idx < 24; idx++) {
            int e = (idx * 37) % EF;
            G4 orig = U[e];
            for (int c = 0; c < dim; c++) {
                G4 dp = (grp == 0) ? q_exp_s3((c==0)?eps:0, (c==1)?eps:0, (c==2)?eps:0) : g_exp_u1(eps);
                G4 dm = (grp == 0) ? q_exp_s3((c==0)?-eps:0, (c==1)?-eps:0, (c==2)?-eps:0) : g_exp_u1(-eps);
                U[e] = g_norm(grp, g_mul(grp, orig, dp));
                double Fp = fiber_F_grad_score(grp, &AG, U, Uc, 4.0, 19.0, NULL, NULL, NULL);
                U[e] = g_norm(grp, g_mul(grp, orig, dm));
                double Fm = fiber_F_grad_score(grp, &AG, U, Uc, 4.0, 19.0, NULL, NULL, NULL);
                U[e] = orig;
                double err = fabs((Fp - Fm) / (2.0 * eps) - g_an[dim*e + c]);
                if (err > maxF) maxF = err;
            }
        }
        if (test_case < 3) {
            for (int ec = 0; ec < 16; ec++) {
                G4 origV = Uc[ec];
                for (int c = 0; c < dim; c++) {
                    G4 dp = (grp == 0) ? q_exp_s3((c==0)?eps:0, (c==1)?eps:0, (c==2)?eps:0) : g_exp_u1(eps);
                    G4 dm = (grp == 0) ? q_exp_s3((c==0)?-eps:0, (c==1)?-eps:0, (c==2)?-eps:0) : g_exp_u1(-eps);
                    Uc[ec] = g_norm(grp, g_mul(grp, origV, dp));
                    double Fp = fiber_F_grad_score(grp, &AG, U, Uc, 0.0, 1.0, NULL, NULL, NULL);
                    Uc[ec] = g_norm(grp, g_mul(grp, origV, dm));
                    double Fm = fiber_F_grad_score(grp, &AG, U, Uc, 0.0, 1.0, NULL, NULL, NULL);
                    Uc[ec] = origV;
                    double err = fabs((Fp - Fm) / (2.0 * eps) - sc_an[dim*ec + c]);
                    if (err > maxSc) maxSc = err;
                }
            }
        }

        for (int cs = 0; cs < NC; cs++) {
            if (grp == 0) gc[cs] = su2_sample_haar(&rng);
            else if (grp == 1) gc[cs] = g_exp_u1(2.0 * M_PI * rng_uniform(&rng) - M_PI);
            else {
                double th = 2.0 * M_PI * rng_uniform(&rng) - M_PI;
                gc[cs] = (rng_uniform(&rng) < 0.5) ? (G4){0,0,cos(th),sin(th)} : (G4){cos(th),sin(th),0,0};
            }
        }
        for (int t = 0; t < LF; t++)
         for (int x = 0; x < LF; x++)
          for (int y = 0; y < LF; y++)
           for (int z = 0; z < LF; z++) {
               int s = idx4(LF, t, x, y, z);
               if ((t&1)==0 && (x&1)==0 && (y&1)==0 && (z&1)==0)
                   gf[s] = gc[idx4(AG.LC, t>>1, x>>1, y>>1, z>>1)];
               else gf[s] = g_id();
           }
        for (int s = 0; s < NF; s++)
            for (int mu = 0; mu < 4; mu++) {
                int sp = AG.f_nbr_p[4*s + mu];
                Ug[4*s+mu] = g_norm(grp, g_mul(grp, g_mul(grp, gf[s], U[4*s+mu]), g_inv(grp, gf[sp])));
            }
        for (int cs = 0; cs < NC; cs++)
            for (int mu = 0; mu < 4; mu++) {
                int csp = AG.c_nbr_p[4*cs + mu];
                Vg[4*cs+mu] = g_norm(grp, g_mul(grp, g_mul(grp, gc[cs], Uc[4*cs+mu]), g_inv(grp, gc[csp])));
            }
        double *sc_dir = (double *)malloc((size_t)(dim * EC) * sizeof(double));
        double *sc_rot = (double *)malloc((size_t)(dim * EC) * sizeof(double));
        (void)fiber_F_grad_score(grp, &AG, Ug, Vg, 0.0, 1.0, NULL, sc_dir, NULL);
        rotate_score_to_lg(grp, &AG, gc, sc_an, sc_rot);
        double maxG = 0.0;
        for (int i = 0; i < dim * EC; i++) {
            double e = fabs(sc_dir[i] - sc_rot[i]);
            if (e > maxG) maxG = e;
        }
        if (test_case < 3) {
            out[grp] = maxF; out[3 + grp] = maxSc; out[6 + grp] = maxG;
        } else {
            out[9] = maxF; out[10] = maxG;
        }

        free(sc_dir); free(sc_rot); free(g_an); free(sc_an);
        free(U); free(Uc); free(Ug); free(Vg); free(gf); free(gc);
        geom_free(&AG);
    }
}

/* ---------- Exported Production Fiber Chain (Supports LF = 4 or 6, pin_mode = 0 or 3!) ---------- */
void wave51_sym19_run_chain(
    int LF, int grp, int coarse_mode, int pin_mode,
    double b, double kappa,
    double h, int n_burn, int steps_per_meas, int n_meas,
    uint64_t coarse_seed, uint64_t chain_seed,
    double *V_lg_out, double *score_lg_out, double *meta_out
) {
    geom_t AG; geom_init(&AG, LF, pin_mode);
    rng_t rng; rng_seed(&rng, chain_seed);
    int dim = (grp == 0) ? 3 : 1;
    int EF = AG.EF, NC = AG.NC, EC = AG.EC;
    int sdim = dim * EC;

    G4 *U    = (G4 *)malloc((size_t)EF * sizeof(G4));
    G4 *Up   = (G4 *)malloc((size_t)EF * sizeof(G4));
    G4 *Uc   = (G4 *)malloc((size_t)EC * sizeof(G4));
    G4 *V_lg = (G4 *)malloc((size_t)EC * sizeof(G4));
    G4 *g_lg = (G4 *)malloc((size_t)NC * sizeof(G4));

    int n_rf = 0, n_rc = 0;
    generate_coarse_V(grp, &AG, coarse_mode, b, kappa, coarse_seed, U, Uc, &n_rf, &n_rc);
    double p_coarse = mean_coarse_plaq(grp, &AG, Uc);
    double lg_tr = coarse_landau_gauge_fix(grp, &AG, Uc, V_lg, g_lg);

    if (V_lg_out) {
        if (grp == 0) {
            for (int ec = 0; ec < EC; ec++) {
                V_lg_out[4*ec+0] = V_lg[ec].w; V_lg_out[4*ec+1] = V_lg[ec].x;
                V_lg_out[4*ec+2] = V_lg[ec].y; V_lg_out[4*ec+3] = V_lg[ec].z;
            }
        } else {
            for (int ec = 0; ec < EC; ec++) V_lg_out[ec] = atan2(V_lg[ec].x, V_lg[ec].w);
        }
    }

    double jit = 0.04 / sqrt(fmax(1.0, b + 0.1 * kappa));
    for (int e = 0; e < EF; e++) {
        if (grp == 0) U[e] = g_norm(0, g_mul(0, U[e], q_exp_s3(jit*rng_normal(&rng), jit*rng_normal(&rng), jit*rng_normal(&rng))));
        else U[e] = g_norm(grp, g_mul(grp, U[e], g_exp_u1(jit * rng_normal(&rng))));
    }
    memcpy(Up, U, (size_t)EF * sizeof(G4));

    double *g_cur  = (double *)malloc((size_t)(dim * EF) * sizeof(double));
    double *g_prop = (double *)malloc((size_t)(dim * EF) * sizeof(double));
    double *v_buf  = (double *)malloc((size_t)(dim * EF) * sizeof(double));
    double *sc_raw = (double *)malloc((size_t)sdim * sizeof(double));

    double F_cur = fiber_F_grad_score(grp, &AG, U, Uc, b, kappa, g_cur, NULL, NULL);
    for (int st = 0; st < n_burn; st++)
        (void)fiber_mala_step(grp, &AG, U, Up, Uc, &F_cur, g_cur, g_prop, v_buf, b, kappa, h, &rng);

    long total_steps = 0, total_acc = 0, ref_acc = 0;
    double pin_sum = 0.0;
    for (int m = 0; m < n_meas; m++) {
        for (int st = 0; st < steps_per_meas; st++) {
            total_acc += fiber_mala_step(grp, &AG, U, Up, Uc, &F_cur, g_cur, g_prop, v_buf, b, kappa, h, &rng);
            total_steps++;
        }
        if (grp == 2 && (m % 20 == 0))
            ref_acc += o2_try_reflection_flips(&AG, U, Uc, &F_cur, g_cur, b, kappa, 16, &rng);
        double pin_al = 0.0;
        (void)fiber_F_grad_score(grp, &AG, U, Uc, 0.0, 1.0, NULL, sc_raw, &pin_al);
        rotate_score_to_lg(grp, &AG, g_lg, sc_raw, score_lg_out + sdim * m);
        pin_sum += pin_al;
    }

    meta_out[0] = (total_steps > 0) ? ((double)total_acc / (double)total_steps) : 1.0;
    meta_out[1] = pin_sum / (double)n_meas;
    meta_out[2] = p_coarse;
    meta_out[3] = lg_tr;
    meta_out[4] = (double)n_rf;
    meta_out[5] = (double)n_rc;
    meta_out[6] = (double)ref_acc;

    free(sc_raw); free(g_cur); free(g_prop); free(v_buf);
    free(U); free(Up); free(Uc); free(V_lg); free(g_lg);
    geom_free(&AG);
}
