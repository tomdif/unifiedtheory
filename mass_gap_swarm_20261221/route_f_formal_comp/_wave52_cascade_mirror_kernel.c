/*
 * _wave52_cascade_mirror_kernel.c
 *
 * Wave 52 Mechanism Discovery Lab — Experiments 2 & 3:
 *   Exp 2A: Multi-Scale #174 WILSON_PIN_CASCADE RG Flow (8^4 -> 4^4 -> 2^4, j = 0 -> 1 -> 2)
 *           for str2 (1 path), polar_ape2(1/4) (7 paths), polar_sym19(0.10,0.15,0) (31 paths),
 *           both deterministic B_i and noisy pin alpha = 20, tracking <P_fund^(j)>, <P_adj^(j)>,
 *           and exact 4D & 3D adjoint covariant Laplacian CSR matrices at EVERY level j = 0, 1, 2!
 *   Exp 2B + Exp 3: Unified Ls^3 x Lt (6^3 x 12) trajectory engine measuring:
 *           - Fine 2-tick neutral 0++ spatial-plaquette-sum (fund & adj) + Polyakov effective mass
 *           - Fine 3D middle-slice connected plaquette-plaquette correlator G_3D(r) (r = 0..Ls/2)
 *           - Coarse (3^3 x 6) slice operators for str2, ape2, sym19 (noisy alpha=20) + det ape2
 *   Exp 2C: Direct Finite-Box #172 WILSON_MIRROR_LOOPS D_n measurement on 4^3 x 7 & 4^3 x 12
 *           (local fundamental loops, local neutral adj/charge-2 loops, and all-sector Polyakov)!
 *
 * Unified 4-model support: SU(2) (0), KT-1 U(1) (1), KT-2 TRUE O(2) (2), MH5B-2 (3).
 *
 * Strictly inside /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp/.
 * Compile:
 *   cc -O3 -march=native -shared -fPIC -Wall -Wextra -Werror \
 *      -o _wave52_cascade_mirror_kernel.so _wave52_cascade_mirror_kernel.c -lm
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
static inline double chi_adj(int grp, G4 w) {
    if (grp == 0) return (4.0 * w.w * w.w - 1.0) / 3.0;
    else return g_mul(grp, w, w).w;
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

/* ---------- General Lt x Ls^3 Lattice Indexing & Sweeps ---------- */
typedef struct {
    int Lt, Ls, N, E;
    int *nbr_p; /* 4*N */
    int *nbr_m; /* 4*N */
} box_t;

static inline int box_site(int Ls, int t, int x, int y, int z) {
    return ((t * Ls + x) * Ls + y) * Ls + z;
}

static void box_init(box_t *B, int Lt, int Ls) {
    B->Lt = Lt; B->Ls = Ls; B->N = Lt * Ls * Ls * Ls; B->E = 4 * B->N;
    B->nbr_p = (int *)malloc((size_t)B->E * sizeof(int));
    B->nbr_m = (int *)malloc((size_t)B->E * sizeof(int));
    int dims[4] = {Lt, Ls, Ls, Ls};
    for (int t = 0; t < Lt; t++)
     for (int x = 0; x < Ls; x++)
      for (int y = 0; y < Ls; y++)
       for (int z = 0; z < Ls; z++) {
           int s = box_site(Ls, t, x, y, z);
           int c[4] = {t, x, y, z};
           for (int d = 0; d < 4; d++) {
               int cp[4]={t,x,y,z}, cm[4]={t,x,y,z};
               cp[d] = (c[d] + 1) % dims[d];
               cm[d] = (c[d] + dims[d] - 1) % dims[d];
               B->nbr_p[4*s + d] = box_site(Ls, cp[0], cp[1], cp[2], cp[3]);
               B->nbr_m[4*s + d] = box_site(Ls, cm[0], cm[1], cm[2], cm[3]);
           }
       }
}
static void box_free(box_t *B) { free(B->nbr_p); free(B->nbr_m); }

static void box_sweep(const box_t *B, int grp, double b, int n_or, rng_t *rng, G4 *U) {
    int N = B->N;
    for (int s = 0; s < N; s++) {
        for (int mu = 0; mu < 4; mu++) {
            int e = 4*s + mu, sp_mu = B->nbr_p[e];
            if (grp == 3) {
                double k1c = 0.0, k1s = 0.0, k2c = 0.0, k2s = 0.0;
                for (int nu = 0; nu < 4; nu++) {
                    if (nu == mu) continue;
                    int sp_nu = B->nbr_p[4*s + nu];
                    G4 f = g_mul(3, g_mul(3, U[4*sp_mu+nu], g_inv(3, U[4*sp_nu+mu])), g_inv(3, U[4*s+nu]));
                    int sm_nu = B->nbr_m[4*s + nu], sm_nu_pmu = B->nbr_p[4*sm_nu + mu];
                    G4 bk = g_mul(3, g_mul(3, g_inv(3, U[4*sm_nu_pmu+nu]), g_inv(3, U[4*sm_nu+mu])), U[4*sm_nu+nu]);
                    G4 fc = g_inv(3, f), bc = g_inv(3, bk);
                    k1c += 0.2 * (fc.w + bc.w); k1s += 0.2 * (fc.x + bc.x);
                    k2c += 10.0 * ((2.0*fc.w*fc.w - 1.0) + (2.0*bc.w*bc.w - 1.0));
                    k2s += 10.0 * ((2.0*fc.w*fc.x) + (2.0*bc.w*bc.x));
                }
                U[e] = mh5b2_sample_hb(rng, k1c, k1s, k2c, k2s);
            } else {
                G4 K = {0.0, 0.0, 0.0, 0.0};
                for (int nu = 0; nu < 4; nu++) {
                    if (nu == mu) continue;
                    int sp_nu = B->nbr_p[4*s + nu];
                    G4 f = g_mul(grp, g_mul(grp, U[4*sp_mu+nu], g_inv(grp, U[4*sp_nu+mu])), g_inv(grp, U[4*s+nu]));
                    int sm_nu = B->nbr_m[4*s + nu], sm_nu_pmu = B->nbr_p[4*sm_nu + mu];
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
                    int e = 4*s + mu, sp_mu = B->nbr_p[e];
                    G4 K = {0.0, 0.0, 0.0, 0.0};
                    for (int nu = 0; nu < 4; nu++) {
                        if (nu == mu) continue;
                        int sp_nu = B->nbr_p[4*s + nu];
                        G4 f = g_mul(grp, g_mul(grp, U[4*sp_mu+nu], g_inv(grp, U[4*sp_nu+mu])), g_inv(grp, U[4*s+nu]));
                        int sm_nu = B->nbr_m[4*s + nu], sm_nu_pmu = B->nbr_p[4*sm_nu + mu];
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

/* ---------- General Dyadic Blocking Step: Lt x Ls^3 -> (Lt/2) x (Ls/2)^3 ----------
 * map_kind:
 *   0: str2                  (1 straight path)
 *   1: polar_ape2(1/4)       (1 straight + 6 one-step staples w1=0.25)
 *   2: polar_sym19(0.10,0.15,0) (1 straight + 6 staples w1=0.10 + 24 two-plane L-staples w2/2=0.075)
 * kappa_pin:
 *   <= 0.0: deterministic polar projection V = B(U)
 *   >  0.0: exact noisy #174 pin draw V ~ exp(kappa_pin * chi(V^{-1} B(U)))
 */
static G4 eval_path_step(const box_t *B, int grp, const G4 *U, int x0, int len, const int *dirs, const int *sgs) {
    G4 acc = g_id();
    int cur = x0;
    for (int k = 0; k < len; k++) {
        int d = dirs[k], sg = sgs[k];
        if (sg > 0) {
            acc = g_mul(grp, acc, U[4*cur + d]);
            cur = B->nbr_p[4*cur + d];
        } else {
            cur = B->nbr_m[4*cur + d];
            acc = g_mul(grp, acc, g_inv(grp, U[4*cur + d]));
        }
    }
    return acc;
}

static void block_one_step(
    const box_t *Bf, int grp, int map_kind, double kappa_pin,
    const G4 *Uf, G4 *Vc, rng_t *rng
) {
    int Ltc = Bf->Lt / 2, Lsc = Bf->Ls / 2;
    double w1 = (map_kind == 2) ? 0.10 : ((map_kind == 1) ? 0.25 : 0.0);
    double w2 = (map_kind == 2) ? 0.15 : 0.0;

    for (int t = 0; t < Ltc; t++)
     for (int x = 0; x < Lsc; x++)
      for (int y = 0; y < Lsc; y++)
       for (int z = 0; z < Lsc; z++) {
           int cs = box_site(Lsc, t, x, y, z);
           int x0 = box_site(Bf->Ls, 2*t, 2*x, 2*y, 2*z);
           for (int mu = 0; mu < 4; mu++) {
               int trans[3], nt = 0;
               for (int nu = 0; nu < 4; nu++) if (nu != mu) trans[nt++] = nu;
               int d0[2] = {mu, mu}, s0[2] = {+1, +1};
               G4 M = eval_path_step(Bf, grp, Uf, x0, 2, d0, s0);
               G4 straight = M;

               if (map_kind >= 1) {
                   for (int i = 0; i < 3; i++) {
                       int nu = trans[i];
                       for (int sg = +1; sg >= -1; sg -= 2) {
                           int dd[4] = {nu, mu, mu, nu}, ss[4] = {sg, +1, +1, -sg};
                           G4 p = eval_path_step(Bf, grp, Uf, x0, 4, dd, ss);
                           M.w += w1*p.w; M.x += w1*p.x; M.y += w1*p.y; M.z += w1*p.z;
                       }
                   }
               }
               if (map_kind == 2) {
                   for (int i = 0; i < 3; i++)
                       for (int j = i + 1; j < 3; j++) {
                           int n1 = trans[i], n2 = trans[j];
                           for (int s1 = +1; s1 >= -1; s1 -= 2)
                               for (int s2 = +1; s2 >= -1; s2 -= 2) {
                                   int da[6] = {n1, n2, mu, mu, n2, n1}, sa[6] = {s1, s2, +1, +1, -s2, -s1};
                                   G4 pa = eval_path_step(Bf, grp, Uf, x0, 6, da, sa);
                                   int db[6] = {n2, n1, mu, mu, n1, n2}, sb[6] = {s2, s1, +1, +1, -s1, -s2};
                                   G4 pb = eval_path_step(Bf, grp, Uf, x0, 6, db, sb);
                                   M.w += 0.5*w2*(pa.w+pb.w); M.x += 0.5*w2*(pa.x+pb.x);
                                   M.y += 0.5*w2*(pa.y+pb.y); M.z += 0.5*w2*(pa.z+pb.z);
                               }
                       }
               }
               /* Polar projection (with #174 fallback to straight value at exact zero) */
               double nrm = (grp == 0) ? sqrt(M.w*M.w+M.x*M.x+M.y*M.y+M.z*M.z)
                                       : ((grp == 2) ? fmax(hypot(M.w, M.x), hypot(M.y, M.z)) : hypot(M.w, M.x));
               G4 Bval = (nrm > 1e-12) ? g_norm(grp, M) : straight;
               if (kappa_pin > 0.0) {
                   G4 Kpin = {kappa_pin*Bval.w, kappa_pin*Bval.x, kappa_pin*Bval.y, kappa_pin*Bval.z};
                   Vc[4*cs + mu] = g_sample_hb(grp, rng, Kpin);
               } else {
                   Vc[4*cs + mu] = Bval;
               }
           }
       }
}

/* ---------- Adjoint Covariant Laplacian CSR Builder (Exact for L >= 2!) ---------- */
static inline void su2_adj_rot(G4 u, double R[9]) {
    double w = u.w, x = u.x, y = u.y, z = u.z;
    R[0] = w*w + x*x - y*y - z*z; R[1] = 2.0*(x*y - w*z);       R[2] = 2.0*(x*z + w*y);
    R[3] = 2.0*(x*y + w*z);       R[4] = w*w - x*x + y*y - z*z; R[5] = 2.0*(y*z - w*x);
    R[6] = 2.0*(x*z - w*y);       R[7] = 2.0*(y*z + w*x);       R[8] = w*w - x*x - y*y + z*z;
}

static int build_adj_lap_csr_box(
    const box_t *B, int grp, int dim_space, const G4 *U,
    double *data_out, int32_t *indices_out, int32_t *indptr_out
) {
    int Ns = (dim_space == 4) ? B->N : (B->Ls * B->Ls * B->Ls);
    int mu0 = (dim_space == 4) ? 0 : 1;
    double diag_val = 2.0 * (double)dim_space;
    int ptr = 0;

    if (grp == 0) {
        for (int s = 0; s < Ns; s++) {
            double Rp[4][9], RmT[4][9];
            int np[4], nm[4];
            for (int mu = mu0; mu < 4; mu++) {
                np[mu] = B->nbr_p[4*s + mu];
                nm[mu] = B->nbr_m[4*s + mu];
                su2_adj_rot(U[4*s + mu], Rp[mu]);
                double Rm[9];
                su2_adj_rot(U[4*nm[mu] + mu], Rm);
                for (int r = 0; r < 3; r++)
                    for (int c = 0; c < 3; c++) RmT[mu][3*r + c] = Rm[3*c + r];
            }
            for (int a = 0; a < 3; a++) {
                int row = 3*s + a;
                indptr_out[row] = ptr;
                indices_out[ptr] = row; data_out[ptr] = diag_val; ptr++;
                for (int mu = mu0; mu < 4; mu++) {
                    for (int c = 0; c < 3; c++) { indices_out[ptr] = 3*np[mu] + c; data_out[ptr] = -Rp[mu][3*a + c]; ptr++; }
                    for (int c = 0; c < 3; c++) { indices_out[ptr] = 3*nm[mu] + c; data_out[ptr] = -RmT[mu][3*a + c]; ptr++; }
                }
            }
        }
        indptr_out[3 * Ns] = ptr;
    } else {
        for (int s = 0; s < Ns; s++) {
            indptr_out[s] = ptr;
            indices_out[ptr] = s; data_out[ptr] = diag_val; ptr++;
            for (int mu = mu0; mu < 4; mu++) {
                int np = B->nbr_p[4*s + mu], nm = B->nbr_m[4*s + mu];
                double sp = 1.0, sm = 1.0;
                if (grp == 2) {
                    G4 up = U[4*s + mu], um = U[4*nm + mu];
                    sp = (hypot(up.w, up.x) >= hypot(up.y, up.z)) ? 1.0 : -1.0;
                    sm = (hypot(um.w, um.x) >= hypot(um.y, um.z)) ? 1.0 : -1.0;
                }
                indices_out[ptr] = np; data_out[ptr] = -sp; ptr++;
                indices_out[ptr] = nm; data_out[ptr] = -sm; ptr++;
            }
        }
        indptr_out[Ns] = ptr;
    }
    return ptr;
}

static void box_plaquettes(const box_t *B, int grp, const G4 *U, double *pf_out, double *pa_out) {
    double pf = 0.0, pa = 0.0;
    for (int s = 0; s < B->N; s++)
        for (int mu = 0; mu < 4; mu++) {
            int sp_mu = B->nbr_p[4*s + mu];
            for (int nu = mu + 1; nu < 4; nu++) {
                int sp_nu = B->nbr_p[4*s + nu];
                G4 w = g_mul(grp, g_mul(grp, U[4*s+mu], U[4*sp_mu+nu]),
                                  g_mul(grp, g_inv(grp, U[4*sp_nu+mu]), g_inv(grp, U[4*s+nu])));
                pf += w.w;
                pa += chi_adj(grp, w);
            }
        }
    *pf_out = pf / (6.0 * (double)B->N);
    *pa_out = pa / (6.0 * (double)B->N);
}

/* ---------- Exported Exp 2A: Single Thermalized 8^4 Config -> 2-Step Cascade (j=0,1,2) ----------
 * map_kind in {0: str2, 1: ape2(1/4), 2: sym19(0.10,0.15,0)}, kappa_pin <= 0 (det) or > 0 (noisy pin).
 * Exports CSR matrices for 4D & 3D -Delta_U^{adj} at j=0 (8^4), j=1 (4^4), j=2 (2^4),
 * plus plaq_out[6] = [pf0, pa0, pf1, pa1, pf2, pa2].
 */
void wave52_cascade_8_4_2_sample(
    int grp, int map_kind, double b, double kappa_pin,
    int n_therm, int n_or, uint64_t seed,
    double *plaq_out,
    double *d4_0, int32_t *i4_0, int32_t *p4_0, int32_t *n4_0,
    double *d3_0, int32_t *i3_0, int32_t *p3_0, int32_t *n3_0,
    double *d4_1, int32_t *i4_1, int32_t *p4_1, int32_t *n4_1,
    double *d3_1, int32_t *i3_1, int32_t *p3_1, int32_t *n3_1,
    double *d4_2, int32_t *i4_2, int32_t *p4_2, int32_t *n4_2,
    double *d3_2, int32_t *i3_2, int32_t *p3_2, int32_t *n3_2
) {
    box_t B0, B1, B2;
    box_init(&B0, 8, 8); box_init(&B1, 4, 4); box_init(&B2, 2, 2);
    G4 *U0 = (G4 *)malloc((size_t)B0.E * sizeof(G4));
    G4 *U1 = (G4 *)malloc((size_t)B1.E * sizeof(G4));
    G4 *U2 = (G4 *)malloc((size_t)B2.E * sizeof(G4));
    for (int e = 0; e < B0.E; e++) U0[e] = g_id();

    rng_t rng; rng_seed(&rng, seed);
    for (int sw = 0; sw < n_therm; sw++) box_sweep(&B0, grp, b, n_or, &rng, U0);

    block_one_step(&B0, grp, map_kind, kappa_pin, U0, U1, &rng);
    block_one_step(&B1, grp, map_kind, kappa_pin, U1, U2, &rng);

    box_plaquettes(&B0, grp, U0, &plaq_out[0], &plaq_out[1]);
    box_plaquettes(&B1, grp, U1, &plaq_out[2], &plaq_out[3]);
    box_plaquettes(&B2, grp, U2, &plaq_out[4], &plaq_out[5]);

    *n4_0 = build_adj_lap_csr_box(&B0, grp, 4, U0, d4_0, i4_0, p4_0);
    *n3_0 = build_adj_lap_csr_box(&B0, grp, 3, U0, d3_0, i3_0, p3_0);
    *n4_1 = build_adj_lap_csr_box(&B1, grp, 4, U1, d4_1, i4_1, p4_1);
    *n3_1 = build_adj_lap_csr_box(&B1, grp, 3, U1, d3_1, i3_1, p3_1);
    *n4_2 = build_adj_lap_csr_box(&B2, grp, 4, U2, d4_2, i4_2, p4_2);
    *n3_2 = build_adj_lap_csr_box(&B2, grp, 3, U2, d3_2, i3_2, p3_2);

    free(U0); free(U1); free(U2);
    box_free(&B0); box_free(&B1); box_free(&B2);
}

/* ---------- Helper: Measure Spatial-Slice Operators (Plaq fund, Plaq adj, Polyakov fund) ---------- */
static void measure_slice_ops(const box_t *B, int grp, const G4 *U, double *pl_f, double *pl_a, double *poly_f) {
    int Lt = B->Lt, Ls = B->Ls;
    double inv_pl = 1.0 / (3.0 * (double)(Ls * Ls * Ls));
    double inv_po = 1.0 / (3.0 * (double)(Ls * Ls));
    for (int t = 0; t < Lt; t++) {
        double sf = 0.0, sa = 0.0, sp = 0.0;
        for (int x = 0; x < Ls; x++)
         for (int y = 0; y < Ls; y++)
          for (int z = 0; z < Ls; z++) {
              int s = box_site(Ls, t, x, y, z);
              for (int mu = 1; mu < 4; mu++) {
                  int sp_mu = B->nbr_p[4*s + mu];
                  for (int nu = mu + 1; nu < 4; nu++) {
                      int sp_nu = B->nbr_p[4*s + nu];
                      G4 w = g_mul(grp, g_mul(grp, U[4*s+mu], U[4*sp_mu+nu]),
                                        g_mul(grp, g_inv(grp, U[4*sp_nu+mu]), g_inv(grp, U[4*s+nu])));
                      sf += w.w;
                      sa += chi_adj(grp, w);
                  }
              }
          }
        /* Spatial Polyakov loops along axes 1, 2, 3 */
        for (int ax = 1; ax <= 3; ax++) {
            for (int a = 0; a < Ls; a++)
             for (int c = 0; c < Ls; c++) {
                 int cur = (ax == 1) ? box_site(Ls, t, 0, a, c)
                         : (ax == 2) ? box_site(Ls, t, a, 0, c)
                                     : box_site(Ls, t, a, c, 0);
                 G4 acc = g_id();
                 for (int k = 0; k < Ls; k++) {
                     acc = g_mul(grp, acc, U[4*cur + ax]);
                     cur = B->nbr_p[4*cur + ax];
                 }
                 sp += acc.w;
             }
        }
        pl_f[t] = sf * inv_pl;
        pl_a[t] = sa * inv_pl;
        poly_f[t] = sp * inv_po;
    }
}

/* ---------- Exported Exp 2B + Exp 3: Unified 6^3 x 12 Chain Runner ----------
 * Outputs:
 *   fine_ops_out[n_meas, 3, Lt]       : [pl_f(t), pl_a(t), poly_f(t)]
 *   coarse_ops_out[n_meas, 4, 3, Lt/2]: 4 coarse channels:
 *       0: str2 (pin kappa), 1: ape2 (pin kappa), 2: sym19 (pin kappa), 3: ape2 (deterministic!)
 *       each with [pl_f(tc), pl_a(tc), poly_f(tc)]
 *   g3d_out[2 * (Ls/2 + 1)]           : time-averaged 3D spatial plaquette-plaquette raw product
 *       <P(x) P(x + r e_k)> for fund (0..R) and adj (R+1..2R+1), plus <P_f> & <P_a> in meta_out!
 *   meta_out[4]                       : [<P_sp_fund>, <P_sp_adj>, <P_4d_fund>, <P_4d_adj>]
 */
void wave52_slice_and_3d_chain(
    int Lt, int Ls, int grp, double b, double kappa_pin,
    int n_burn, int spm, int n_meas, int n_or, uint64_t seed,
    double *fine_ops_out, double *coarse_ops_out, double *g3d_out, double *meta_out
) {
    box_t Bf, Bc;
    box_init(&Bf, Lt, Ls); box_init(&Bc, Lt / 2, Ls / 2);
    G4 *U = (G4 *)malloc((size_t)Bf.E * sizeof(G4));
    G4 *Vc = (G4 *)malloc((size_t)Bc.E * sizeof(G4));
    for (int e = 0; e < Bf.E; e++) U[e] = g_id();
    rng_t rng; rng_seed(&rng, seed);

    for (int sw = 0; sw < n_burn; sw++) box_sweep(&Bf, grp, b, n_or, &rng, U);

    int Rmax = Ls / 2;
    int Ltc = Lt / 2;
    int V3 = Ls * Ls * Ls;
    double *pf_3d = (double *)malloc((size_t)V3 * sizeof(double));
    double *pa_3d = (double *)malloc((size_t)V3 * sizeof(double));
    double g3f_acc[16], g3a_acc[16];
    memset(g3f_acc, 0, sizeof(g3f_acc));
    memset(g3a_acc, 0, sizeof(g3a_acc));
    double m_spf = 0.0, m_spa = 0.0, m_4df = 0.0, m_4da = 0.0;
    long n_3d_slices = 0;

    int c_kinds[4] = {0, 1, 2, 1};
    double c_kaps[4] = {kappa_pin, kappa_pin, kappa_pin, 0.0};

    for (int m = 0; m < n_meas; m++) {
        for (int sw = 0; sw < spm; sw++) box_sweep(&Bf, grp, b, n_or, &rng, U);

        /* 1. Fine slice operators */
        double *fbase = fine_ops_out + (size_t)m * (3 * Lt);
        measure_slice_ops(&Bf, grp, U, fbase, fbase + Lt, fbase + 2 * Lt);

        /* 2. 3D middle-slice plaquette-plaquette correlator G_3D(r) averaged over all t-slices & 3 axes */
        for (int t = 0; t < Lt; t++) {
            for (int x = 0; x < Ls; x++)
             for (int y = 0; y < Ls; y++)
              for (int z = 0; z < Ls; z++) {
                  int s = box_site(Ls, t, x, y, z);
                  int s3 = (x * Ls + y) * Ls + z;
                  double sf = 0.0, sa = 0.0;
                  for (int mu = 1; mu < 4; mu++) {
                      int sp_mu = Bf.nbr_p[4*s + mu];
                      for (int nu = mu + 1; nu < 4; nu++) {
                          int sp_nu = Bf.nbr_p[4*s + nu];
                          G4 w = g_mul(grp, g_mul(grp, U[4*s+mu], U[4*sp_mu+nu]),
                                            g_mul(grp, g_inv(grp, U[4*sp_nu+mu]), g_inv(grp, U[4*s+nu])));
                          sf += w.w; sa += chi_adj(grp, w);
                      }
                  }
                  pf_3d[s3] = sf / 3.0;
                  pa_3d[s3] = sa / 3.0;
                  m_spf += pf_3d[s3]; m_spa += pa_3d[s3];
              }
            for (int x = 0; x < Ls; x++)
             for (int y = 0; y < Ls; y++)
              for (int z = 0; z < Ls; z++) {
                  int s0 = (x * Ls + y) * Ls + z;
                  double f0 = pf_3d[s0], a0 = pa_3d[s0];
                  for (int r = 0; r <= Rmax; r++) {
                      int sx = (((x + r) % Ls) * Ls + y) * Ls + z;
                      int sy = (x * Ls + ((y + r) % Ls)) * Ls + z;
                      int sz = (x * Ls + y) * Ls + ((z + r) % Ls);
                      g3f_acc[r] += f0 * (pf_3d[sx] + pf_3d[sy] + pf_3d[sz]) / 3.0;
                      g3a_acc[r] += a0 * (pa_3d[sx] + pa_3d[sy] + pa_3d[sz]) / 3.0;
                  }
              }
            n_3d_slices++;
        }

        double p4f = 0.0, p4a = 0.0;
        box_plaquettes(&Bf, grp, U, &p4f, &p4a);
        m_4df += p4f; m_4da += p4a;

        /* 3. Four coarse blocking channels (3^3 x 6) */
        for (int ch = 0; ch < 4; ch++) {
            block_one_step(&Bf, grp, c_kinds[ch], c_kaps[ch], U, Vc, &rng);
            double *cbase = coarse_ops_out + ((size_t)m * 4 + (size_t)ch) * (3 * Ltc);
            measure_slice_ops(&Bc, grp, Vc, cbase, cbase + Ltc, cbase + 2 * Ltc);
        }
    }

    double denom3 = (double)n_3d_slices * (double)V3;
    for (int r = 0; r <= Rmax; r++) {
        g3d_out[r] = g3f_acc[r] / denom3;
        g3d_out[(Rmax + 1) + r] = g3a_acc[r] / denom3;
    }
    meta_out[0] = m_spf / denom3;
    meta_out[1] = m_spa / denom3;
    meta_out[2] = m_4df / (double)n_meas;
    meta_out[3] = m_4da / (double)n_meas;

    free(pf_3d); free(pa_3d); free(U); free(Vc);
    box_free(&Bf); box_free(&Bc);
}

/* ---------- Exported Exp 2C: Exact #172 WILSON_MIRROR_LOOPS D_n Measurement ----------
 * Computes exact Eq. (1) of WILSON_MIRROR_LOOPS.md on Ls^3 x Lt (e.g. 4^3 x 7 for n=1, w=1;
 * 4^3 x 12 for n=1 [m=10, w=1] AND n=2 [m=5, w=1]!) with w = 1, stride d = 1:
 *   R_s^+ = (1 + a0 h0(t0) h0(t0 + 2 + s))/(1+a0) * (1 + a1 h1(t0 + 1) h1(t0 + 1 + s))/(1+a1)
 *   R_s^- = (1 + a0 h0(t0 + 1) h0(t0 + 1 + s))/(1+a0) * (1 + a1 h1(t0) h1(t0 + 2 + s))/(1+a1)
 *   D_n = E[ (R_n^+ + R_n^- - R_{2n}^+ - R_{2n}^-) / 2 ] >= 0!
 * Averages over all Lt time origins, all Ls^3 spatial sites, and all 3 spatial planes (exact variance reduction!).
 * Evaluates 3 loop schedules x 2 weight sets (std a=(1/4,1/8) and high-SNR a=(0.8,0.6)) -> 6 outputs!
 *   sched 0: local fundamental (h0 = 1x1 plaq, h1 = 1x2 rect)
 *   sched 1: local neutral adj/charge-2 (h0 = adj 1x1 plaq, h1 = adj 1x2 rect)
 *   sched 2: all-sector (h0 = 1x1 plaq, h1 = Polyakov loop)
 */
void wave52_mirror_loops_chain(
    int Lt, int Ls, int n_sep, int grp, double b,
    int n_burn, int spm, int n_meas, int n_or, uint64_t seed,
    double *Dn_out /* 6 doubles: [std_f, std_adj, std_all, hi_f, hi_adj, hi_all] */
) {
    box_t B; box_init(&B, Lt, Ls);
    G4 *U = (G4 *)malloc((size_t)B.E * sizeof(G4));
    for (int e = 0; e < B.E; e++) U[e] = g_id();
    rng_t rng; rng_seed(&rng, seed);
    for (int sw = 0; sw < n_burn; sw++) box_sweep(&B, grp, b, n_or, &rng, U);

    int V3 = Ls * Ls * Ls;
    int nloc = 3 * V3;
    /* Store h0_f, h1_f, h0_a, h1_a, h1_poly at every (t, loc) */
    double *h0f = (double *)malloc((size_t)(Lt * nloc) * sizeof(double));
    double *h1f = (double *)malloc((size_t)(Lt * nloc) * sizeof(double));
    double *h0a = (double *)malloc((size_t)(Lt * nloc) * sizeof(double));
    double *h1a = (double *)malloc((size_t)(Lt * nloc) * sizeof(double));
    double *h1p = (double *)malloc((size_t)(Lt * nloc) * sizeof(double));

    double acc[6] = {0,0,0,0,0,0};
    double a0_set[2] = {0.25, 0.80}, a1_set[2] = {0.125, 0.60};
    int planes[3][2] = {{1, 2}, {1, 3}, {2, 3}};

    for (int m = 0; m < n_meas; m++) {
        for (int sw = 0; sw < spm; sw++) box_sweep(&B, grp, b, n_or, &rng, U);

        for (int t = 0; t < Lt; t++) {
            for (int x = 0; x < Ls; x++)
             for (int y = 0; y < Ls; y++)
              for (int z = 0; z < Ls; z++) {
                  int s = box_site(Ls, t, x, y, z);
                  int s3 = (x * Ls + y) * Ls + z;
                  for (int p = 0; p < 3; p++) {
                      int mu = planes[p][0], nu = planes[p][1];
                      int sp_mu = B.nbr_p[4*s + mu], sp_nu = B.nbr_p[4*s + nu];
                      /* 1x1 plaquette */
                      G4 w11 = g_mul(grp, g_mul(grp, U[4*s+mu], U[4*sp_mu+nu]),
                                          g_mul(grp, g_inv(grp, U[4*sp_nu+mu]), g_inv(grp, U[4*s+nu])));
                      /* 1x2 rectangle: 2 steps in mu, 1 in nu */
                      int sp_2mu = B.nbr_p[4*sp_mu + mu], sp_mu_nu = B.nbr_p[4*sp_nu + mu];
                      G4 top = g_mul(grp, U[4*s+mu], U[4*sp_mu+mu]);
                      G4 bot = g_mul(grp, g_inv(grp, U[4*sp_mu_nu+mu]), g_inv(grp, U[4*sp_nu+mu]));
                      G4 w12 = g_mul(grp, g_mul(grp, top, U[4*sp_2mu+nu]), g_mul(grp, bot, g_inv(grp, U[4*s+nu])));
                      /* Polyakov loop along mu starting at s */
                      int cur = s; G4 pol = g_id();
                      for (int k = 0; k < Ls; k++) { pol = g_mul(grp, pol, U[4*cur + mu]); cur = B.nbr_p[4*cur + mu]; }

                      int idx = (t * nloc) + (3 * s3 + p);
                      h0f[idx] = w11.w;
                      h1f[idx] = w12.w;
                      h0a[idx] = chi_adj(grp, w11);
                      h1a[idx] = chi_adj(grp, w12);
                      h1p[idx] = pol.w;
                  }
              }
        }

        /* Evaluate exact Eq. (1) averaged over all Lt time origins and all nloc = 3*V3 spatial positions */
        double s_loc[6] = {0,0,0,0,0,0};
        for (int t0 = 0; t0 < Lt; t0++) {
            int t_p1  = (t0 + 1) % Lt;
            int t_n1  = (t0 + 1 + n_sep) % Lt;
            int t_n2  = (t0 + 2 + n_sep) % Lt;
            int t_2n1 = (t0 + 1 + 2 * n_sep) % Lt;
            int t_2n2 = (t0 + 2 + 2 * n_sep) % Lt;
            const double *H0[3] = {h0f, h0a, h0f};
            const double *H1[3] = {h1f, h1a, h1p};
            for (int sc = 0; sc < 3; sc++) {
                const double *g0 = H0[sc], *g1 = H1[sc];
                const double *g0_0 = g0 + t0*nloc,   *g0_1 = g0 + t_p1*nloc;
                const double *g0_n1 = g0 + t_n1*nloc, *g0_n2 = g0 + t_n2*nloc;
                const double *g0_2n1 = g0 + t_2n1*nloc, *g0_2n2 = g0 + t_2n2*nloc;
                const double *g1_0 = g1 + t0*nloc,   *g1_1 = g1 + t_p1*nloc;
                const double *g1_n1 = g1 + t_n1*nloc, *g1_n2 = g1 + t_n2*nloc;
                const double *g1_2n1 = g1 + t_2n1*nloc, *g1_2n2 = g1 + t_2n2*nloc;
                double sum_std = 0.0, sum_hi = 0.0;
                for (int loc = 0; loc < nloc; loc++) {
                    double p0_np = g0_0[loc] * g0_n2[loc],  p1_np = g1_1[loc] * g1_n1[loc];
                    double p0_nm = g0_1[loc] * g0_n1[loc],  p1_nm = g1_0[loc] * g1_n2[loc];
                    double p0_2p = g0_0[loc] * g0_2n2[loc], p1_2p = g1_1[loc] * g1_2n1[loc];
                    double p0_2m = g0_1[loc] * g0_2n1[loc], p1_2m = g1_0[loc] * g1_2n2[loc];
                    for (int ws = 0; ws < 2; ws++) {
                        double a0 = a0_set[ws], a1 = a1_set[ws];
                        double invd = 1.0 / ((1.0 + a0) * (1.0 + a1));
                        double Rp_n  = (1.0 + a0*p0_np) * (1.0 + a1*p1_np) * invd;
                        double Rm_n  = (1.0 + a0*p0_nm) * (1.0 + a1*p1_nm) * invd;
                        double Rp_2n = (1.0 + a0*p0_2p) * (1.0 + a1*p1_2p) * invd;
                        double Rm_2n = (1.0 + a0*p0_2m) * (1.0 + a1*p1_2m) * invd;
                        double val = 0.5 * (Rp_n + Rm_n - Rp_2n - Rm_2n);
                        if (ws == 0) sum_std += val; else sum_hi += val;
                    }
                }
                s_loc[sc]     += sum_std;
                s_loc[3 + sc] += sum_hi;
            }
        }
        double norm = 1.0 / ((double)Lt * (double)nloc);
        for (int k = 0; k < 6; k++) acc[k] += s_loc[k] * norm;
    }
    for (int k = 0; k < 6; k++) Dn_out[k] = acc[k] / (double)n_meas;

    free(h0f); free(h1f); free(h0a); free(h1a); free(h1p);
    free(U); box_free(&B);
}

/* ---------- Exported Self-Test ST2 (Exact Blocking Gauge-Covariance + Mirror-Loop Flat=0) ----------
 * out[0..2] : Exact gauge-covariance max |plaq(B(U^g)) - plaq(B(U))| for str2, ape2, sym19 on 4^4 SU(2)
 * out[3]    : Exact flat U=I D_n == 0 check on 4^3 x 7!
 */
void wave52_cascade_selftest(double *out) {
    box_t B4, B2; box_init(&B4, 4, 4); box_init(&B2, 2, 2);
    G4 *U = (G4 *)malloc((size_t)B4.E * sizeof(G4));
    G4 *Ug = (G4 *)malloc((size_t)B4.E * sizeof(G4));
    G4 *g = (G4 *)malloc((size_t)B4.N * sizeof(G4));
    G4 *V1 = (G4 *)malloc((size_t)B2.E * sizeof(G4));
    G4 *V2 = (G4 *)malloc((size_t)B2.E * sizeof(G4));
    rng_t rng; rng_seed(&rng, 520022ULL);
    for (int e = 0; e < B4.E; e++) U[e] = su2_sample_haar(&rng);
    for (int s = 0; s < B4.N; s++) g[s] = su2_sample_haar(&rng);
    for (int s = 0; s < B4.N; s++)
        for (int mu = 0; mu < 4; mu++) {
            int sp = B4.nbr_p[4*s + mu];
            Ug[4*s + mu] = g_norm(0, g_mul(0, g_mul(0, g[s], U[4*s + mu]), g_inv(0, g[sp])));
        }
    for (int mk = 0; mk < 3; mk++) {
        block_one_step(&B4, 0, mk, 0.0, U, V1, &rng);
        block_one_step(&B4, 0, mk, 0.0, Ug, V2, &rng);
        double pf1, pa1, pf2, pa2;
        box_plaquettes(&B2, 0, V1, &pf1, &pa1);
        box_plaquettes(&B2, 0, V2, &pf2, &pa2);
        out[mk] = fabs(pf1 - pf2) + fabs(pa1 - pa2);
    }
    /* On flat U = I, every h = 1 so R_s = 1 and D_n == 0 identically! */
    double Dn_flat[6];
    wave52_mirror_loops_chain(7, 4, 1, 0, 1e6, 0, 0, 1, 0, 123, Dn_flat);
    double mx = 0.0;
    for (int k = 0; k < 6; k++) if (fabs(Dn_flat[k]) > mx) mx = fabs(Dn_flat[k]);
    out[3] = mx;

    free(U); free(Ug); free(g); free(V1); free(V2);
    box_free(&B4); box_free(&B2);
}
