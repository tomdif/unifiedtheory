/*
 * _wave53_af_photon_circle_kernel.c
 *
 * Wave 53 Mechanism Discovery Lab — Experiments 2A, 2B, & 3:
 *   Exp 2A: Weak-Coupling Asymptotic-Freedom Running in #174 polar_ape2(1/4) (det, pin20, pin5b)
 *           on 8^4 -> 4^4 -> 2^4 at b = 3.00, 4.00, 6.00 (SU(2) vs KT-1 U(1) vs KT-2 TRUE O(2)),
 *           plus exact 4D 8^4 reference plaquette calibration curve & exact 4D/3D adjoint
 *           covariant Laplacian CSR builder.
 *   Exp 2B: Clean Neutral-Photon Control Test on 6^3 x 12 (b = 1.50, 2.00, 2.30 + MH5B-2):
 *           p_min = (2pi/6, 0, 0) transverse C-odd q=1 & q=2 local magnetic plaquettes,
 *           p_min C-even fund & adj plaquettes, p=0 2++ tensor, p=0 0++ fund,
 *           fundamental spatial Polyakov loop, AND NEUTRAL charge-2/adjoint spatial Polyakov loop!
 *   Exp 3:  Non-Perturbative Map of #180-#181 Short-Circle Transition (m = 2, 3, 4, 5 on m x 6^3
 *           across b = 1.50..3.00): <|W|>, <W^2>, <W^4> (Binder U_4 & chi_W), exact #180 Eq. (2)
 *           Weiss potential <V_m(theta_x)>, <sin^2(theta_x)>, spatial & temporal plaquettes.
 *
 * Strictly inside /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp/.
 * Compile:
 *   cc -O3 -march=native -shared -fPIC -Wall -Wextra -Werror \
 *      -o _wave53_af_photon_circle_kernel.so _wave53_af_photon_circle_kernel.c -lm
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

/* ---------- General Lt x Ls^3 Box ---------- */
typedef struct {
    int Lt, Ls, N, E;
    int *nbr_p;
    int *nbr_m;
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
               int cp[4] = {t,x,y,z}, cm[4] = {t,x,y,z};
               cp[d] = (c[d] + 1) % dims[d];
               cm[d] = (c[d] + dims[d] - 1) % dims[d];
               B->nbr_p[4*s + d] = box_site(Ls, cp[0], cp[1], cp[2], cp[3]);
               B->nbr_m[4*s + d] = box_site(Ls, cm[0], cm[1], cm[2], cm[3]);
           }
       }
}
static void box_free(box_t *B) { free(B->nbr_p); free(B->nbr_m); }

static void box_sweep(const box_t *B, int grp, double b, G4 *U, rng_t *rng, int do_or) {
    for (int s = 0; s < B->N; s++) {
        for (int mu = 0; mu < 4; mu++) {
            int sp = B->nbr_p[4*s + mu];
            int idx = 4*s + mu;
            if (grp == 3) {
                double k1c = 0.0, k1s = 0.0, k2c = 0.0, k2s = 0.0;
                for (int nu = 0; nu < 4; nu++) {
                    if (nu == mu) continue;
                    int snu = B->nbr_p[4*s + nu];
                    G4 sf = g_mul(3, g_mul(3, U[4*s + nu], U[4*snu + mu]), g_inv(3, U[4*sp + nu]));
                    double c1 = sf.w, s1 = sf.x;
                    k1c += 0.2 * c1; k1s += 0.2 * s1;
                    k2c += 10.0 * (c1*c1 - s1*s1); k2s += 10.0 * (2.0*c1*s1);
                    int sm = B->nbr_m[4*s + nu], spm = B->nbr_m[4*sp + nu];
                    G4 sb = g_mul(3, g_mul(3, g_inv(3, U[4*sm + nu]), U[4*sm + mu]), U[4*spm + nu]);
                    c1 = sb.w; s1 = sb.x;
                    k1c += 0.2 * c1; k1s += 0.2 * s1;
                    k2c += 10.0 * (c1*c1 - s1*s1); k2s += 10.0 * (2.0*c1*s1);
                }
                U[idx] = mh5b2_sample_hb(rng, k1c, k1s, k2c, k2s);
            } else {
                G4 K = {0, 0, 0, 0};
                for (int nu = 0; nu < 4; nu++) {
                    if (nu == mu) continue;
                    int snu = B->nbr_p[4*s + nu];
                    G4 sf = g_mul(grp, g_mul(grp, U[4*s + nu], U[4*snu + mu]), g_inv(grp, U[4*sp + nu]));
                    int sm = B->nbr_m[4*s + nu], spm = B->nbr_m[4*sp + nu];
                    G4 sb = g_mul(grp, g_mul(grp, g_inv(grp, U[4*sm + nu]), U[4*sm + mu]), U[4*spm + nu]);
                    K.w += sf.w + sb.w; K.x += sf.x + sb.x; K.y += sf.y + sb.y; K.z += sf.z + sb.z;
                }
                if (do_or && (grp == 0 || grp == 1)) {
                    double r = (grp == 0) ? sqrt(K.w*K.w + K.x*K.x + K.y*K.y + K.z*K.z) : hypot(K.w, K.x);
                    if (r > 1e-12) {
                        G4 Khat = {K.w/r, K.x/r, K.y/r, K.z/r};
                        U[idx] = g_norm(grp, g_mul(grp, g_mul(grp, Khat, g_inv(grp, U[idx])), Khat));
                    }
                } else {
                    K.w *= b; K.x *= b; K.y *= b; K.z *= b;
                    U[idx] = g_sample_hb(grp, rng, K);
                }
            }
        }
    }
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

/* ---------- Exp 2A Helper 1: High-Precision 4D Plaquette Calibration Curve ---------- */
void measure_4d_plaq_chain(
    int grp, int L, double b,
    int n_therm, int n_meas, int n_skip, int n_or, uint64_t seed,
    double *out /* [pf_mean, pf_se, pa_mean, pa_se] */
) {
    box_t B; box_init(&B, L, L);
    rng_t rng; rng_seed(&rng, seed);
    G4 *U = (G4 *)malloc((size_t)B.E * sizeof(G4));
    for (int i = 0; i < B.E; i++) U[i] = g_id(); /* ordered start at weak coupling */
    for (int t = 0; t < n_therm; t++) {
        box_sweep(&B, grp, b, U, &rng, 0);
        if (grp == 0 || grp == 1) for (int r = 0; r < n_or; r++) box_sweep(&B, grp, b, U, &rng, 1);
    }
    double spf = 0.0, spf2 = 0.0, spa = 0.0, spa2 = 0.0;
    for (int m = 0; m < n_meas; m++) {
        for (int sk = 0; sk < n_skip; sk++) {
            box_sweep(&B, grp, b, U, &rng, 0);
            if (grp == 0 || grp == 1) for (int r = 0; r < n_or; r++) box_sweep(&B, grp, b, U, &rng, 1);
        }
        double pf, pa;
        box_plaquettes(&B, grp, U, &pf, &pa);
        spf += pf; spf2 += pf * pf;
        spa += pa; spa2 += pa * pa;
    }
    double inv = 1.0 / (double)n_meas;
    double mpf = spf * inv, mpa = spa * inv;
    out[0] = mpf;
    out[1] = sqrt(fmax(0.0, (spf2 * inv - mpf * mpf) / (double)(n_meas > 1 ? n_meas - 1 : 1)));
    out[2] = mpa;
    out[3] = sqrt(fmax(0.0, (spa2 * inv - mpa * mpa) / (double)(n_meas > 1 ? n_meas - 1 : 1)));
    free(U); box_free(&B);
}

/* ---------- Exp 2A Helper 2: Persistent 8^4 Cascade Chain + ape2(1/4) Blocking + CSR ---------- */
static inline G4 eval_path_step(const box_t *B, int grp, const G4 *U, int x0, int len, const int *dirs, const int *sgns) {
    G4 acc = g_id();
    int cur = x0;
    for (int k = 0; k < len; k++) {
        int d = dirs[k];
        if (sgns[k] > 0) {
            acc = g_mul(grp, acc, U[4*cur + d]);
            cur = B->nbr_p[4*cur + d];
        } else {
            cur = B->nbr_m[4*cur + d];
            acc = g_mul(grp, acc, g_inv(grp, U[4*cur + d]));
        }
    }
    return acc;
}

static void block_ape2_step(const box_t *Bf, int grp, double kappa_pin, const G4 *Uf, G4 *Vc, rng_t *rng) {
    int Ltc = Bf->Lt / 2, Lsc = Bf->Ls / 2;
    const double w1 = 0.25;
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
               for (int i = 0; i < 3; i++) {
                   int nu = trans[i];
                   for (int sg = +1; sg >= -1; sg -= 2) {
                       int dd[4] = {nu, mu, mu, nu}, ss[4] = {sg, +1, +1, -sg};
                       G4 p = eval_path_step(Bf, grp, Uf, x0, 4, dd, ss);
                       M.w += w1*p.w; M.x += w1*p.x; M.y += w1*p.y; M.z += w1*p.z;
                   }
               }
               double nrm = (grp == 0) ? sqrt(M.w*M.w + M.x*M.x + M.y*M.y + M.z*M.z)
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

typedef struct {
    int grp;
    double b;
    box_t B8, B4, B2;
    G4 *U8, *U4, *U2;
    rng_t rng;
} cascade8_state_t;

void *cascade8_alloc(int grp, double b, int n_therm, int n_or, uint64_t seed) {
    cascade8_state_t *st = (cascade8_state_t *)malloc(sizeof(cascade8_state_t));
    st->grp = grp; st->b = b;
    box_init(&st->B8, 8, 8);
    box_init(&st->B4, 4, 4);
    box_init(&st->B2, 2, 2);
    st->U8 = (G4 *)malloc((size_t)st->B8.E * sizeof(G4));
    st->U4 = (G4 *)malloc((size_t)st->B4.E * sizeof(G4));
    st->U2 = (G4 *)malloc((size_t)st->B2.E * sizeof(G4));
    rng_seed(&st->rng, seed);
    for (int i = 0; i < st->B8.E; i++) st->U8[i] = g_id();
    for (int t = 0; t < n_therm; t++) {
        box_sweep(&st->B8, grp, b, st->U8, &st->rng, 0);
        if (grp == 0 || grp == 1) for (int r = 0; r < n_or; r++) box_sweep(&st->B8, grp, b, st->U8, &st->rng, 1);
    }
    return (void *)st;
}

void cascade8_free(void *ptr) {
    cascade8_state_t *st = (cascade8_state_t *)ptr;
    free(st->U8); free(st->U4); free(st->U2);
    box_free(&st->B8); box_free(&st->B4); box_free(&st->B2);
    free(st);
}

/* Advance 8^4 chain by n_skip sweeps, then run ape2(1/4) with given kappa_pin (0=det, >0=pin)
 * and export plaq[6] = [pf0, pa0, pf1, pa1, pf2, pa2] + optional CSR matrices (if do_csr != 0).
 */
void cascade8_step_and_measure(
    void *ptr, int n_skip, int n_or, double kappa_pin, int do_csr,
    double *plaq_out,
    double *d4_0, int32_t *i4_0, int32_t *p4_0, int32_t *n4_0,
    double *d3_0, int32_t *i3_0, int32_t *p3_0, int32_t *n3_0,
    double *d4_1, int32_t *i4_1, int32_t *p4_1, int32_t *n4_1,
    double *d3_1, int32_t *i3_1, int32_t *p3_1, int32_t *n3_1,
    double *d4_2, int32_t *i4_2, int32_t *p4_2, int32_t *n4_2,
    double *d3_2, int32_t *i3_2, int32_t *p3_2, int32_t *n3_2
) {
    cascade8_state_t *st = (cascade8_state_t *)ptr;
    for (int sk = 0; sk < n_skip; sk++) {
        box_sweep(&st->B8, st->grp, st->b, st->U8, &st->rng, 0);
        if (st->grp == 0 || st->grp == 1)
            for (int r = 0; r < n_or; r++) box_sweep(&st->B8, st->grp, st->b, st->U8, &st->rng, 1);
    }
    box_plaquettes(&st->B8, st->grp, st->U8, &plaq_out[0], &plaq_out[1]);
    block_ape2_step(&st->B8, st->grp, kappa_pin, st->U8, st->U4, &st->rng);
    box_plaquettes(&st->B4, st->grp, st->U4, &plaq_out[2], &plaq_out[3]);
    block_ape2_step(&st->B4, st->grp, kappa_pin, st->U4, st->U2, &st->rng);
    box_plaquettes(&st->B2, st->grp, st->U2, &plaq_out[4], &plaq_out[5]);

    if (do_csr) {
        *n4_0 = build_adj_lap_csr_box(&st->B8, st->grp, 4, st->U8, d4_0, i4_0, p4_0);
        *n3_0 = build_adj_lap_csr_box(&st->B8, st->grp, 3, st->U8, d3_0, i3_0, p3_0);
        *n4_1 = build_adj_lap_csr_box(&st->B4, st->grp, 4, st->U4, d4_1, i4_1, p4_1);
        *n3_1 = build_adj_lap_csr_box(&st->B4, st->grp, 3, st->U4, d3_1, i3_1, p3_1);
        *n4_2 = build_adj_lap_csr_box(&st->B2, st->grp, 4, st->U2, d4_2, i4_2, p4_2);
        *n3_2 = build_adj_lap_csr_box(&st->B2, st->grp, 3, st->U2, d3_2, i3_2, p3_2);
    }
}

/* ---------- Exp 2B: Clean Neutral-Photon Control Test on 6^3 x 12 ----------
 * 8 channels per time slice t = 0..Lt-1:
 *   0: p_min=(2pi/Ls,0,0) transverse C-odd q=1 photon (U(1)/MH5B2: sin(th_ab);
 *      O(2) ordered-branch diag: sin(th_ab)*1_{s=0}; SU(2): 0-+ 3-plaq commutator at p_min)
 *   1: p_min=(2pi/Ls,0,0) transverse C-odd q=2 photon (U(1)/MH5B2: sin(2th_ab);
 *      O(2) ordered-branch diag: sin(2th_ab)*1_{s=0}; SU(2): 2++ tensor at p_min)
 *   2: p_min=(2pi/Ls,0,0) gauge-invariant C-even fund plaquette (Re U_ab)
 *   3: p_min=(2pi/Ls,0,0) gauge-invariant C-even adj/q=2 plaquette
 *   4: p=0 gauge-invariant 2++ tensor (Re U_xy - Re U_xz)
 *   5: p=0 gauge-invariant fundamental spatial Polyakov loop (3 axes averaged)
 *   6: p=0 gauge-invariant NEUTRAL charge-2 / adjoint spatial Polyakov loop (3 axes averaged!)
 *   7: p=0 gauge-invariant 0++ fundamental spatial plaquette sum
 *
 * Returns connected time-slice correlators corr_out[8 * (Lt/2 + 1)] for dt = 0..Lt/2!
 */
void run_photon_control_chain(
    int grp, int Lt, int Ls, double b,
    int n_therm, int n_meas, int n_skip, int n_or, uint64_t seed,
    double *corr_out /* 8 * (Lt/2 + 1) */,
    double *plaq_out /* 2: pf, pa */
) {
    box_t B; box_init(&B, Lt, Ls);
    rng_t rng; rng_seed(&rng, seed);
    G4 *U = (G4 *)malloc((size_t)B.E * sizeof(G4));
    for (int i = 0; i < B.E; i++) U[i] = g_id();
    for (int t = 0; t < n_therm; t++) {
        box_sweep(&B, grp, b, U, &rng, 0);
        if (grp == 0 || grp == 1) for (int r = 0; r < n_or; r++) box_sweep(&B, grp, b, U, &rng, 1);
    }

    int half_t = Lt / 2 + 1;
    double *acc_c = (double *)calloc((size_t)8 * half_t, sizeof(double));
    double mean_p0[4] = {0, 0, 0, 0}; /* channels 4, 5, 6, 7 (p=0 real scalar sums) */
    double acc_p0_t[4][32]; /* Lt <= 32 */
    memset(acc_p0_t, 0, sizeof(acc_p0_t));

    /* Precompute cos/sin(2pi * coord / Ls) */
    double cph[16], sph[16];
    for (int k = 0; k < Ls; k++) {
        double ang = 2.0 * M_PI * (double)k / (double)Ls;
        cph[k] = cos(ang); sph[k] = sin(ang);
    }

    /* 6 transverse mode pairs (mom_dir, perp_dir) in spatial axes {1,2,3} */
    static const int mom_d[6]  = {1, 1, 2, 2, 3, 3};
    static const int perp_d[6] = {2, 3, 1, 3, 1, 2};
    static const int orth_d[6] = {3, 2, 3, 1, 2, 1};

    double pf_acc = 0.0, pa_acc = 0.0;
    double inv_v3 = 1.0 / (double)(Ls * Ls * Ls);

    /* Per-measurement time series for 4 complex p_min channels (6 modes each) + 4 real p=0 channels */
    double mr[4][6][32], mi[4][6][32];
    double s0[4][32];

    for (int m = 0; m < n_meas; m++) {
        for (int sk = 0; sk < n_skip; sk++) {
            box_sweep(&B, grp, b, U, &rng, 0);
            if (grp == 0 || grp == 1) for (int r = 0; r < n_or; r++) box_sweep(&B, grp, b, U, &rng, 1);
        }
        double pf, pa;
        box_plaquettes(&B, grp, U, &pf, &pa);
        pf_acc += pf; pa_acc += pa;

        memset(mr, 0, sizeof(mr)); memset(mi, 0, sizeof(mi));
        memset(s0, 0, sizeof(s0));

        for (int t = 0; t < Lt; t++) {
            double s_t2pp = 0.0, s_0pp = 0.0;
            for (int x = 0; x < Ls; x++)
             for (int y = 0; y < Ls; y++)
              for (int z = 0; z < Ls; z++) {
                  int s = box_site(Ls, t, x, y, z);
                  int cc[4] = {t, x, y, z};
                  /* Compute the 3 spatial plaquettes at site s: (1,2), (1,3), (2,3) */
                  G4 W12, W13, W23;
                  {
                      int s1 = B.nbr_p[4*s + 1], s2 = B.nbr_p[4*s + 2], s3 = B.nbr_p[4*s + 3];
                      W12 = g_mul(grp, g_mul(grp, U[4*s+1], U[4*s1+2]), g_mul(grp, g_inv(grp, U[4*s2+1]), g_inv(grp, U[4*s+2])));
                      W13 = g_mul(grp, g_mul(grp, U[4*s+1], U[4*s1+3]), g_mul(grp, g_inv(grp, U[4*s3+1]), g_inv(grp, U[4*s+3])));
                      W23 = g_mul(grp, g_mul(grp, U[4*s+2], U[4*s2+3]), g_mul(grp, g_inv(grp, U[4*s3+2]), g_inv(grp, U[4*s+3])));
                  }
                  G4 Wmat[4][4];
                  Wmat[1][2] = W12; Wmat[2][1] = g_inv(grp, W12);
                  Wmat[1][3] = W13; Wmat[3][1] = g_inv(grp, W13);
                  Wmat[2][3] = W23; Wmat[3][2] = g_inv(grp, W23);

                  s_t2pp += (W12.w - W13.w);
                  s_0pp  += (W12.w + W13.w + W23.w) / 3.0;

                  double comm0mp = 0.0;
                  if (grp == 0) {
                      /* Gauge-invariant P-odd 3-plaq commutator: Tr([W12, W23] W13) = 4 (b12 x b23) . b13 */
                      double cx = W12.y * W23.z - W12.z * W23.y;
                      double cy = W12.z * W23.x - W12.x * W23.z;
                      double cz = W12.x * W23.y - W12.y * W23.x;
                      comm0mp = 4.0 * (cx * W13.x + cy * W13.y + cz * W13.z);
                  }

                  for (int md = 0; md < 6; md++) {
                      int a = mom_d[md], bp = perp_d[md], co = orth_d[md];
                      int kcoord = cc[a];
                      double cp = cph[kcoord], sp = sph[kcoord];
                      G4 W = Wmat[a][bp];
                      double v0, v1, v2, v3;
                      if (grp == 0) {
                          v0 = comm0mp;
                          v1 = W.w - Wmat[a][co].w; /* 2++ tensor at p_min */
                          v2 = W.w;
                          v3 = 4.0 * W.w * W.w - 1.0;
                      } else if (grp == 1 || grp == 3) {
                          v0 = W.x;               /* sin(th_ab) */
                          v1 = 2.0 * W.w * W.x;   /* sin(2 th_ab) */
                          v2 = W.w;               /* cos(th_ab) */
                          v3 = 2.0 * W.w * W.w - 1.0; /* cos(2 th_ab) */
                      } else {
                          /* TRUE O(2): W.x = sin(th)*1_{s=0} (ordered-sector diagnostic), W.w = cos(th)*1_{s=0} */
                          v0 = W.x;
                          v1 = 2.0 * W.w * W.x;
                          v2 = W.w;
                          v3 = W.w * W.w - W.x * W.x; /* cos(2 th)*1_{s=0} */
                      }
                      mr[0][md][t] += v0 * cp; mi[0][md][t] += v0 * sp;
                      mr[1][md][t] += v1 * cp; mi[1][md][t] += v1 * sp;
                      mr[2][md][t] += v2 * cp; mi[2][md][t] += v2 * sp;
                      mr[3][md][t] += v3 * cp; mi[3][md][t] += v3 * sp;
                  }
              }

            /* Spatial Polyakov loops along axes 1, 2, 3 on time slice t (fund & neutral adj/q=2) */
            double sp_f = 0.0, sp_a = 0.0;
            for (int mu = 1; mu <= 3; mu++) {
                int d1 = (mu == 1) ? 2 : 1;
                int d2 = (mu == 3) ? 2 : 3;
                for (int i1 = 0; i1 < Ls; i1++)
                 for (int i2 = 0; i2 < Ls; i2++) {
                     int c[4] = {t, 0, 0, 0};
                     c[d1] = i1; c[d2] = i2;
                     G4 W = g_id();
                     for (int k = 0; k < Ls; k++) {
                         c[mu] = k;
                         int s = box_site(Ls, c[0], c[1], c[2], c[3]);
                         W = g_mul(grp, W, U[4*s + mu]);
                     }
                     sp_f += W.w;
                     if (grp == 0) sp_a += (4.0 * W.w * W.w - 1.0) / 3.0;
                     else if (grp == 1 || grp == 3) sp_a += 2.0 * W.w * W.w - 1.0;
                     else sp_a += W.w * W.w - W.x * W.x; /* cos(2th)*1_{s=0}, strictly gauge-inv! */
                 }
            }
            double inv_p = 1.0 / (3.0 * (double)(Ls * Ls));
            s0[0][t] = s_t2pp * inv_v3;
            s0[1][t] = sp_f * inv_p;
            s0[2][t] = sp_a * inv_p;
            s0[3][t] = s_0pp * inv_v3;

            for (int ch = 0; ch < 4; ch++)
                for (int md = 0; md < 6; md++) {
                    mr[ch][md][t] *= inv_v3;
                    mi[ch][md][t] *= inv_v3;
                }
        }

        /* Accumulate time-translation-averaged correlators */
        for (int ch = 0; ch < 4; ch++) {
            for (int dt = 0; dt < half_t; dt++) {
                double sum = 0.0;
                for (int md = 0; md < 6; md++)
                    for (int t = 0; t < Lt; t++) {
                        int t2 = (t + dt) % Lt;
                        sum += mr[ch][md][t] * mr[ch][md][t2] + mi[ch][md][t] * mi[ch][md][t2];
                    }
                acc_c[ch * half_t + dt] += sum / (6.0 * (double)Lt);
            }
        }
        for (int k = 0; k < 4; k++) {
            double mt = 0.0;
            for (int t = 0; t < Lt; t++) mt += s0[k][t];
            mean_p0[k] += mt / (double)Lt;
            for (int dt = 0; dt < half_t; dt++) {
                double sum = 0.0;
                for (int t = 0; t < Lt; t++) sum += s0[k][t] * s0[k][(t + dt) % Lt];
                acc_c[(4 + k) * half_t + dt] += sum / (double)Lt;
            }
        }
    }

    double inv_m = 1.0 / (double)n_meas;
    for (int ch = 0; ch < 4; ch++)
        for (int dt = 0; dt < half_t; dt++)
            corr_out[ch * half_t + dt] = acc_c[ch * half_t + dt] * inv_m; /* p_min modes have exact zero mean! */
    for (int k = 0; k < 4; k++) {
        double mk = mean_p0[k] * inv_m;
        for (int dt = 0; dt < half_t; dt++)
            corr_out[(4 + k) * half_t + dt] = acc_c[(4 + k) * half_t + dt] * inv_m - mk * mk;
    }
    plaq_out[0] = pf_acc * inv_m;
    plaq_out[1] = pa_acc * inv_m;
    free(acc_c); free(U); box_free(&B);
}

/* ---------- Exp 3: Short-Circle Transition on m x Ls^3 (#180-#181) ---------- */
static inline double lookup_Vm(const double *Vm_tab, int n_tab, double theta) {
    if (theta <= 0.0) return Vm_tab[0];
    if (theta >= M_PI) return Vm_tab[n_tab - 1];
    double pos = (theta / M_PI) * (double)(n_tab - 1);
    int idx = (int)pos;
    if (idx >= n_tab - 1) return Vm_tab[n_tab - 1];
    double frac = pos - (double)idx;
    return Vm_tab[idx] * (1.0 - frac) + Vm_tab[idx + 1] * frac;
}

void run_short_circle_chain(
    int grp, int m_t, int Ls, double b, int cold_start,
    int n_therm, int n_meas, int n_skip, int n_or, uint64_t seed,
    const double *Vm_tab, int n_tab,
    double *out /* 12 values */
) {
    box_t B; box_init(&B, m_t, Ls);
    rng_t rng; rng_seed(&rng, seed);
    G4 *U = (G4 *)malloc((size_t)B.E * sizeof(G4));
    for (int i = 0; i < B.E; i++) U[i] = cold_start ? g_id() : g_sample_haar(grp, &rng);

    for (int t = 0; t < n_therm; t++) {
        box_sweep(&B, grp, b, U, &rng, 0);
        if (grp == 0 || grp == 1) for (int r = 0; r < n_or; r++) box_sweep(&B, grp, b, U, &rng, 1);
    }

    int V3 = Ls * Ls * Ls;
    double inv_v3 = 1.0 / (double)V3;
    double acc[12];
    memset(acc, 0, sizeof(acc));

    for (int m = 0; m < n_meas; m++) {
        for (int sk = 0; sk < n_skip; sk++) {
            box_sweep(&B, grp, b, U, &rng, 0);
            if (grp == 0 || grp == 1) for (int r = 0; r < n_or; r++) box_sweep(&B, grp, b, U, &rng, 1);
        }
        double sum_rw = 0.0, sum_iw = 0.0, sum_vm = 0.0, sum_s2 = 0.0, sum_ref = 0.0;
        for (int x = 0; x < Ls; x++)
         for (int y = 0; y < Ls; y++)
          for (int z = 0; z < Ls; z++) {
              G4 W = g_id();
              for (int t = 0; t < m_t; t++) {
                  int s = box_site(Ls, t, x, y, z);
                  W = g_mul(grp, W, U[4*s + 0]);
              }
              double rw = W.w;
              if (rw > 1.0) rw = 1.0;
              if (rw < -1.0) rw = -1.0;
              sum_rw += rw;
              if (grp == 1) sum_iw += W.x;
              double th = acos(rw);
              sum_vm += lookup_Vm(Vm_tab, n_tab, th);
              sum_s2 += 1.0 - rw * rw;
              if (grp == 2 && hypot(W.y, W.z) > hypot(W.w, W.x)) sum_ref += 1.0;
          }
        double wbar = sum_rw * inv_v3;
        double wbar2 = wbar * wbar;
        double wc = (grp == 1) ? hypot(wbar, sum_iw * inv_v3) : fabs(wbar);
        double wc2 = wc * wc;
        acc[0] += fabs(wbar);
        acc[1] += wbar2;
        acc[2] += wbar2 * wbar2;
        acc[3] += wc;
        acc[4] += wc2;
        acc[5] += wc2 * wc2;
        acc[6] += sum_vm * inv_v3;
        acc[7] += sum_s2 * inv_v3;
        acc[10] += sum_ref * inv_v3;
        acc[11] += wbar;

        /* Spatial & temporal plaquettes */
        double ps = 0.0, pt = 0.0;
        for (int s = 0; s < B.N; s++) {
            for (int mu = 0; mu < 4; mu++) {
                int sp_mu = B.nbr_p[4*s + mu];
                for (int nu = mu + 1; nu < 4; nu++) {
                    int sp_nu = B.nbr_p[4*s + nu];
                    G4 w = g_mul(grp, g_mul(grp, U[4*s+mu], U[4*sp_mu+nu]),
                                      g_mul(grp, g_inv(grp, U[4*sp_nu+mu]), g_inv(grp, U[4*s+nu])));
                    if (mu == 0) pt += w.w; else ps += w.w;
                }
            }
        }
        acc[8] += ps / (3.0 * (double)B.N);
        acc[9] += pt / (3.0 * (double)B.N);
    }

    double inv_m = 1.0 / (double)n_meas;
    for (int k = 0; k < 12; k++) out[k] = acc[k] * inv_m;
    free(U); box_free(&B);
}
