/*
 * _wave54_timeplane_o2move_kernel.c
 *
 * Wave 54 Mechanism Discovery Lab — Experiments 2, 3A, & 3B:
 *   Exp 2:  Time-Plane Reflection-Positive Multi-Scale AF Cascade (8^4 -> 4^4 -> 2^4)
 *           for Route B ape2_RP_full (5 spatial / 7 temporal paths, kappa = 3/4, 14/25)
 *           AND OpenAI #187/#188 exact 79-path sym27_plane (kappa = 1/2, 1/4) with
 *           independent (kappa_sp, kappa_tm) soft pins, tracking separate spatial & temporal
 *           plaquettes AND exact 4D/3D adjoint covariant Laplacian gaps at j = 0, 1, 2!
 *   Exp 3A: Exposed-buffer Ls^3 x Lt local MC engine for SU(2)/U(1)/TRUE O(2) (so Python can
 *           interleave OpenAI #186's exact 4D-FFT global orientation-sector Metropolis move
 *           directly on the live link array U!), plus exact #185 transported squared transverse
 *           B_{ij,a}^{(q)} (transverse 6 pairs + longitudinal 3 pairs) & negative-det spatial
 *           winding fraction!
 *   Exp 3B: 6^3 x 12 fine MC + live 79-path sym27_plane coarse word generator (s=12, t=16/3)
 *           exporting per-config fine time-slice observables & coarse 3^3 x 6 features for
 *           exact out-of-sample #189 Eq. (14) thin-layer prediction error measurement!
 *
 * Strictly inside /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp/.
 * Compile:
 *   cc -O3 -march=native -shared -fPIC -Wall -Wextra -Werror \
 *      -o _wave54_timeplane_o2move_kernel.so _wave54_timeplane_o2move_kernel.c -lm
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
static inline double chi_adj(int grp, G4 w) {
    if (grp == 0) return (4.0 * w.w * w.w - 1.0) / 3.0;
    else if (grp == 1) return 2.0 * w.w * w.w - 1.0;
    else return w.w * w.w - w.x * w.x; /* exact normalized O(2) q=2 char: cos(2th)*1_{s=0}! */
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
    else if (grp == 1) {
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

/* Separate spatial & temporal plaquettes: out[4] = [pf_sp, pf_tm, pa_sp, pa_tm] */
static void box_plaquettes_aniso(const box_t *B, int grp, const G4 *U, double out[4]) {
    double pf_sp = 0.0, pf_tm = 0.0, pa_sp = 0.0, pa_tm = 0.0;
    for (int s = 0; s < B->N; s++) {
        for (int mu = 0; mu < 4; mu++) {
            int sp_mu = B->nbr_p[4*s + mu];
            for (int nu = mu + 1; nu < 4; nu++) {
                int sp_nu = B->nbr_p[4*s + nu];
                G4 w = g_mul(grp, g_mul(grp, U[4*s+mu], U[4*sp_mu+nu]),
                                  g_mul(grp, g_inv(grp, U[4*sp_nu+mu]), g_inv(grp, U[4*s+nu])));
                if (mu == 0) { pf_tm += w.w; pa_tm += chi_adj(grp, w); }
                else         { pf_sp += w.w; pa_sp += chi_adj(grp, w); }
            }
        }
    }
    double inv = 1.0 / (3.0 * (double)B->N);
    out[0] = pf_sp * inv;
    out[1] = pf_tm * inv;
    out[2] = pa_sp * inv;
    out[3] = pa_tm * inv;
}

/* ---------- Exact 79-Path Spatial Offset Table for OpenAI #187/#188 sym27_plane ---------- */
typedef struct {
    int len;
    int dirs[3];
    int sgns[3];
    double weight;
} path79_t;

static path79_t SYM79[79];
static int sym79_ready = 0;

static void init_sym79(void) {
    if (sym79_ready) return;
    int idx = 0;
    /* h = 0: 1 path, weight 1/8 */
    SYM79[idx++] = (path79_t){0, {0,0,0}, {0,0,0}, 1.0 / 8.0};
    /* h = 1: 6 paths, weight 1/16 */
    for (int d = 1; d <= 3; d++)
        for (int s = -1; s <= 1; s += 2)
            SYM79[idx++] = (path79_t){1, {d,0,0}, {s,0,0}, 1.0 / 16.0};
    /* h = 2: 24 ordered paths, weight 1/64 */
    for (int d1 = 1; d1 <= 3; d1++)
        for (int d2 = 1; d2 <= 3; d2++) {
            if (d1 == d2) continue;
            for (int s1 = -1; s1 <= 1; s1 += 2)
                for (int s2 = -1; s2 <= 1; s2 += 2)
                    SYM79[idx++] = (path79_t){2, {d1,d2,0}, {s1,s2,0}, 1.0 / 64.0};
        }
    /* h = 3: 48 ordered paths (6 perms x 8 signs), weight 1/384 */
    static const int perms[6][3] = {{1,2,3},{1,3,2},{2,1,3},{2,3,1},{3,1,2},{3,2,1}};
    for (int p = 0; p < 6; p++)
        for (int s1 = -1; s1 <= 1; s1 += 2)
            for (int s2 = -1; s2 <= 1; s2 += 2)
                for (int s3 = -1; s3 <= 1; s3 += 2)
                    SYM79[idx++] = (path79_t){3, {perms[p][0],perms[p][1],perms[p][2]}, {s1,s2,s3}, 1.0 / 384.0};
    sym79_ready = 1;
}

static inline G4 eval_path_step(const box_t *B, int grp, const G4 *U, int x0, int len, const int *dirs, const int *sgns, int *end_site) {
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
    if (end_site) *end_site = cur;
    return acc;
}

/* Time-plane reflection-positive blocking step:
 *   rule_kind == 0: Route B ape2_RP_full (spatial: 1/2 straight + 4 x 1/8 spatial detours;
 *                                         temporal: 2/5 straight + 6 x 1/10 spatial detours)
 *   rule_kind == 1: OpenAI #187/#188 exact 79-path sym27_plane (all 4 directions use exact 79 spatial detours!)
 * Independent soft pins: kappa_sp (for mu=1,2,3) and kappa_tm (for mu=0); <= 0 means deterministic det.
 */
static void block_timeplane_step(
    const box_t *Bf, const box_t *Bc, int grp, int rule_kind,
    double kappa_sp, double kappa_tm, const G4 *Uf, G4 *Vc, rng_t *rng
) {
    init_sym79();
    int Ltc = Bc->Lt, Lsc = Bc->Ls;

    if (rule_kind == 0) {
        /* Route B ape2_RP_full */
        for (int t = 0; t < Ltc; t++)
         for (int x = 0; x < Lsc; x++)
          for (int y = 0; y < Lsc; y++)
           for (int z = 0; z < Lsc; z++) {
               int cs = box_site(Lsc, t, x, y, z);
               int x0 = box_site(Bf->Ls, 2*t, 2*x, 2*y, 2*z);
               for (int mu = 0; mu < 4; mu++) {
                   int d0[2] = {mu, mu}, s0[2] = {+1, +1};
                   G4 straight = eval_path_step(Bf, grp, Uf, x0, 2, d0, s0, NULL);
                   double w0 = (mu == 0) ? 0.4 : 0.5;
                   double w1 = (mu == 0) ? 0.1 : 0.125;
                   G4 M = {w0*straight.w, w0*straight.x, w0*straight.y, w0*straight.z};
                   for (int nu = 1; nu <= 3; nu++) {
                       if (nu == mu) continue;
                       for (int sg = -1; sg <= 1; sg += 2) {
                           int dd[4] = {nu, mu, mu, nu}, ss[4] = {sg, +1, +1, -sg};
                           G4 p = eval_path_step(Bf, grp, Uf, x0, 4, dd, ss, NULL);
                           M.w += w1*p.w; M.x += w1*p.x; M.y += w1*p.y; M.z += w1*p.z;
                       }
                   }
                   double nrm = (grp == 0) ? sqrt(M.w*M.w + M.x*M.x + M.y*M.y + M.z*M.z)
                                           : ((grp == 2) ? fmax(hypot(M.w, M.x), hypot(M.y, M.z)) : hypot(M.w, M.x));
                   G4 Bval = (nrm > 1e-12) ? g_norm(grp, M) : straight;
                   double kp = (mu == 0) ? kappa_tm : kappa_sp;
                   if (kp > 0.0) {
                       G4 Kpin = {kp*Bval.w, kp*Bval.x, kp*Bval.y, kp*Bval.z};
                       Vc[4*cs + mu] = g_sample_hb(grp, rng, Kpin);
                   } else {
                       Vc[4*cs + mu] = Bval;
                   }
               }
           }
    } else {
        /* Exact 79-path sym27_plane: precompute W_out[cs][79] and end_site[cs][79] ONCE per coarse site! */
        G4 *W_out = (G4 *)malloc((size_t)Bc->N * 79 * sizeof(G4));
        int *End_s = (int *)malloc((size_t)Bc->N * 79 * sizeof(int));
        for (int t = 0; t < Ltc; t++)
         for (int x = 0; x < Lsc; x++)
          for (int y = 0; y < Lsc; y++)
           for (int z = 0; z < Lsc; z++) {
               int cs = box_site(Lsc, t, x, y, z);
               int x0 = box_site(Bf->Ls, 2*t, 2*x, 2*y, 2*z);
               for (int r = 0; r < 79; r++) {
                   int es = x0;
                   W_out[cs * 79 + r] = eval_path_step(Bf, grp, Uf, x0, SYM79[r].len, SYM79[r].dirs, SYM79[r].sgns, &es);
                   End_s[cs * 79 + r] = es;
               }
           }
        for (int cs = 0; cs < Bc->N; cs++) {
            for (int mu = 0; mu < 4; mu++) {
                int cs_p = Bc->nbr_p[4*cs + mu];
                G4 M = {0, 0, 0, 0};
                G4 straight = g_id();
                for (int r = 0; r < 79; r++) {
                    int s1 = End_s[cs * 79 + r];
                    int s2 = Bf->nbr_p[4*s1 + mu];
                    G4 mid = g_mul(grp, Uf[4*s1 + mu], Uf[4*s2 + mu]);
                    G4 path = g_mul(grp, g_mul(grp, W_out[cs * 79 + r], mid), g_inv(grp, W_out[cs_p * 79 + r]));
                    if (r == 0) straight = path;
                    double w = SYM79[r].weight;
                    M.w += w*path.w; M.x += w*path.x; M.y += w*path.y; M.z += w*path.z;
                }
                double nrm = (grp == 0) ? sqrt(M.w*M.w + M.x*M.x + M.y*M.y + M.z*M.z)
                                        : ((grp == 2) ? fmax(hypot(M.w, M.x), hypot(M.y, M.z)) : hypot(M.w, M.x));
                G4 Bval = (nrm > 1e-12) ? g_norm(grp, M) : straight;
                double kp = (mu == 0) ? kappa_tm : kappa_sp;
                if (kp > 0.0) {
                    G4 Kpin = {kp*Bval.w, kp*Bval.x, kp*Bval.y, kp*Bval.z};
                    Vc[4*cs + mu] = g_sample_hb(grp, rng, Kpin);
                } else {
                    Vc[4*cs + mu] = Bval;
                }
            }
        }
        free(W_out); free(End_s);
    }
}

/* ---------- Adjoint Covariant Laplacian CSR Builder ---------- */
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
                np[mu] = B->nbr_p[4*s + mu]; nm[mu] = B->nbr_m[4*s + mu];
                su2_adj_rot(U[4*s + mu], Rp[mu]);
                double Rm[9]; su2_adj_rot(U[4*nm[mu] + mu], Rm);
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

/* ---------- Exp 2 Persistent 8^4 -> 4^4 -> 2^4 Cascade ---------- */
typedef struct {
    int grp;
    double b;
    box_t B8, B4, B2;
    G4 *U8, *U4, *U2;
    rng_t rng;
} tp_cascade_t;

void *tpcascade_alloc(int grp, double b, int n_therm, int n_or, uint64_t seed) {
    tp_cascade_t *st = (tp_cascade_t *)malloc(sizeof(tp_cascade_t));
    st->grp = grp; st->b = b;
    box_init(&st->B8, 8, 8); box_init(&st->B4, 4, 4); box_init(&st->B2, 2, 2);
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
void tpcascade_free(void *ptr) {
    tp_cascade_t *st = (tp_cascade_t *)ptr;
    free(st->U8); free(st->U4); free(st->U2);
    box_free(&st->B8); box_free(&st->B4); box_free(&st->B2);
    free(st);
}

/* Advance 8^4 chain & block 8->4->2 with rule_kind in {0: ape2_RP_full, 1: sym27_plane(79)}
 * plaq_out[12]: level 0 [pf_sp, pf_tm, pa_sp, pa_tm], level 1 [...], level 2 [...]
 */
void tpcascade_step(
    void *ptr, int n_skip, int n_or, int rule_kind, double kappa_sp, double kappa_tm, int do_csr,
    double *plaq_out,
    double *d4_0, int32_t *i4_0, int32_t *p4_0, int32_t *n4_0,
    double *d3_0, int32_t *i3_0, int32_t *p3_0, int32_t *n3_0,
    double *d4_1, int32_t *i4_1, int32_t *p4_1, int32_t *n4_1,
    double *d3_1, int32_t *i3_1, int32_t *p3_1, int32_t *n3_1,
    double *d4_2, int32_t *i4_2, int32_t *p4_2, int32_t *n4_2,
    double *d3_2, int32_t *i3_2, int32_t *p3_2, int32_t *n3_2
) {
    tp_cascade_t *st = (tp_cascade_t *)ptr;
    for (int sk = 0; sk < n_skip; sk++) {
        box_sweep(&st->B8, st->grp, st->b, st->U8, &st->rng, 0);
        if (st->grp == 0 || st->grp == 1)
            for (int r = 0; r < n_or; r++) box_sweep(&st->B8, st->grp, st->b, st->U8, &st->rng, 1);
    }
    box_plaquettes_aniso(&st->B8, st->grp, st->U8, &plaq_out[0]);
    block_timeplane_step(&st->B8, &st->B4, st->grp, rule_kind, kappa_sp, kappa_tm, st->U8, st->U4, &st->rng);
    box_plaquettes_aniso(&st->B4, st->grp, st->U4, &plaq_out[4]);
    block_timeplane_step(&st->B4, &st->B2, st->grp, rule_kind, kappa_sp, kappa_tm, st->U4, st->U2, &st->rng);
    box_plaquettes_aniso(&st->B2, st->grp, st->U2, &plaq_out[8]);
    if (do_csr) {
        *n4_0 = build_adj_lap_csr_box(&st->B8, st->grp, 4, st->U8, d4_0, i4_0, p4_0);
        *n3_0 = build_adj_lap_csr_box(&st->B8, st->grp, 3, st->U8, d3_0, i3_0, p3_0);
        *n4_1 = build_adj_lap_csr_box(&st->B4, st->grp, 4, st->U4, d4_1, i4_1, p4_1);
        *n3_1 = build_adj_lap_csr_box(&st->B4, st->grp, 3, st->U4, d3_1, i3_1, p3_1);
        *n4_2 = build_adj_lap_csr_box(&st->B2, st->grp, 4, st->U2, d4_2, i4_2, p4_2);
        *n3_2 = build_adj_lap_csr_box(&st->B2, st->grp, 3, st->U2, d3_2, i3_2, p3_2);
    }
}

/* ---------- Exp 3A: Exposed-Buffer Local Sampler + #185 Transported B_{ij,a}^{(q)} ----------
 * Python owns U_buf[4 * Lt * Ls^3 * 4] (doubles: w,x,y,z per link), so Python can interleave
 * OpenAI #186's exact 4D-FFT global O(2) orientation-sector move directly on U_buf!
 */
void local_sweeps_inplace(int grp, int Lt, int Ls, double b, int n_sweeps, int n_or, uint64_t seed, double *U_buf) {
    box_t B; box_init(&B, Lt, Ls);
    rng_t rng; rng_seed(&rng, seed);
    G4 *U = (G4 *)U_buf;
    for (int sw = 0; sw < n_sweeps; sw++) {
        box_sweep(&B, grp, b, U, &rng, 0);
        if (grp == 0 || grp == 1) for (int r = 0; r < n_or; r++) box_sweep(&B, grp, b, U, &rng, 1);
    }
    box_free(&B);
}

/* Measure OpenAI #185 transported squared transverse & longitudinal B_{ij,a}^{(q)} (q=1)
 * on every time slice t = 0..Lt-1 -> out_tr[Lt], out_lo[Lt], plus stats_out[3]:
 *   [0] = plaq_fund, [1] = neg_det_spatial_winding_frac (O(2)), [2] = neg_det_plaq_frac (O(2)).
 */
void measure_185_B_slices(
    int grp, int Lt, int Ls, const double *U_buf, int q_charge,
    double *out_tr, double *out_lo, double *stats_out
) {
    box_t B; box_init(&B, Lt, Ls);
    const G4 *U = (const G4 *)U_buf;
    int V3 = Ls * Ls * Ls;
    double inv_v3 = 1.0 / (double)V3;
    G4 *H = (G4 *)malloc((size_t)V3 * sizeof(G4));
    double cph[16], sph[16];
    for (int k = 0; k < Ls; k++) {
        double ang = 2.0 * M_PI * (double)k / (double)Ls;
        cph[k] = cos(ang); sph[k] = sin(ang);
    }
    static const int pl_i[3] = {1, 1, 2};
    static const int pl_j[3] = {2, 3, 3};

    for (int t = 0; t < Lt; t++) {
        /* Build coordinate-order spanning tree H_x from root (0,0,0) on time slice t */
        for (int x = 0; x < Ls; x++)
         for (int y = 0; y < Ls; y++)
          for (int z = 0; z < Ls; z++) {
              int idx3 = (x * Ls + y) * Ls + z;
              if (x == 0 && y == 0 && z == 0) {
                  H[idx3] = g_id();
              } else if (z > 0) {
                  int prev3 = (x * Ls + y) * Ls + (z - 1);
                  int sp = box_site(Ls, t, x, y, z - 1);
                  H[idx3] = g_mul(grp, H[prev3], U[4*sp + 3]);
              } else if (y > 0) {
                  int prev3 = (x * Ls + (y - 1)) * Ls;
                  int sp = box_site(Ls, t, x, y - 1, 0);
                  H[idx3] = g_mul(grp, H[prev3], U[4*sp + 2]);
              } else {
                  int prev3 = ((x - 1) * Ls) * Ls;
                  int sp = box_site(Ls, t, x - 1, 0, 0);
                  H[idx3] = g_mul(grp, H[prev3], U[4*sp + 1]);
              }
          }

        /* Accumulate sum_x exp(2pi i x_a / Ls) v_x for each plane p in {0,1,2} and mom axis a in {1,2,3} */
        double sr[3][3][3], si[3][3][3]; /* [plane][mom_axis-1][color 0..2] */
        memset(sr, 0, sizeof(sr)); memset(si, 0, sizeof(si));

        for (int x = 0; x < Ls; x++)
         for (int y = 0; y < Ls; y++)
          for (int z = 0; z < Ls; z++) {
              int idx3 = (x * Ls + y) * Ls + z;
              int s = box_site(Ls, t, x, y, z);
              int cc[3] = {x, y, z};
              G4 Hx = H[idx3];
              double det_H = (grp == 2 && hypot(Hx.y, Hx.z) > hypot(Hx.w, Hx.x)) ? -1.0 : 1.0;

              for (int p = 0; p < 3; p++) {
                  int a1 = pl_i[p], a2 = pl_j[p];
                  int s1 = B.nbr_p[4*s + a1], s2 = B.nbr_p[4*s + a2];
                  G4 P = g_mul(grp, g_mul(grp, U[4*s + a1], U[4*s1 + a2]),
                               g_mul(grp, g_inv(grp, U[4*s2 + a1]), g_inv(grp, U[4*s + a2])));
                  G4 Pq = (q_charge == 2) ? g_mul(grp, P, P) : P;
                  double vx[3] = {0.0, 0.0, 0.0};
                  if (grp == 0) {
                      G4 T = g_mul(0, g_mul(0, Hx, Pq), g_inv(0, Hx));
                      vx[0] = T.x; vx[1] = T.y; vx[2] = T.z;
                  } else if (grp == 1) {
                      vx[0] = Pq.x;
                  } else {
                      /* O(2): s_q(P) = sin(q*th)*1_{s=0} = Pq.x (since on reflections P^2 is rotation by 0 -> sin=0!) */
                      double sq = (q_charge == 2) ? (2.0 * P.w * P.x) : P.x;
                      vx[0] = det_H * sq;
                  }
                  for (int ma = 0; ma < 3; ma++) {
                      double cp = cph[cc[ma]], sp = sph[cc[ma]];
                      int nc = (grp == 0) ? 3 : 1;
                      for (int c = 0; c < nc; c++) {
                          sr[p][ma][c] += vx[c] * cp;
                          si[p][ma][c] += vx[c] * sp;
                      }
                  }
              }
          }

        double tr_sum = 0.0, lo_sum = 0.0;
        for (int p = 0; p < 3; p++) {
            int i_ax = pl_i[p] - 1, j_ax = pl_j[p] - 1;
            for (int ma = 0; ma < 3; ma++) {
                double norm2 = 0.0;
                int nc = (grp == 0) ? 3 : 1;
                for (int c = 0; c < nc; c++) norm2 += sr[p][ma][c]*sr[p][ma][c] + si[p][ma][c]*si[p][ma][c];
                norm2 *= inv_v3;
                if (ma == i_ax || ma == j_ax) tr_sum += norm2;
                else                          lo_sum += norm2;
            }
        }
        out_tr[t] = tr_sum / 6.0;
        out_lo[t] = lo_sum / 3.0;
    }

    /* Plaquette mean & O(2) neg-det spatial windings / neg-det plaquettes */
    double an[4];
    box_plaquettes_aniso(&B, grp, U, an);
    stats_out[0] = 0.5 * (an[0] + an[1]);
    double neg_w = 0.0, tot_w = 0.0, neg_p = 0.0, tot_p = 0.0;
    if (grp == 2) {
        for (int t = 0; t < Lt; t++)
         for (int mu = 1; mu <= 3; mu++) {
             int d1 = (mu == 1) ? 2 : 1, d2 = (mu == 3) ? 2 : 3;
             for (int i1 = 0; i1 < Ls; i1++)
              for (int i2 = 0; i2 < Ls; i2++) {
                  int c[4] = {t, 0, 0, 0}; c[d1] = i1; c[d2] = i2;
                  int parity = 0;
                  for (int k = 0; k < Ls; k++) {
                      c[mu] = k;
                      G4 u = U[4*box_site(Ls, c[0], c[1], c[2], c[3]) + mu];
                      if (hypot(u.y, u.z) > hypot(u.w, u.x)) parity ^= 1;
                  }
                  if (parity) neg_w += 1.0;
                  tot_w += 1.0;
              }
         }
        for (int s = 0; s < B.N; s++)
         for (int mu = 0; mu < 4; mu++) {
             int smu = B.nbr_p[4*s + mu];
             for (int nu = mu + 1; nu < 4; nu++) {
                 int snu = B.nbr_p[4*s + nu];
                 G4 w = g_mul(2, g_mul(2, U[4*s+mu], U[4*smu+nu]),
                                 g_mul(2, g_inv(2, U[4*snu+mu]), g_inv(2, U[4*s+nu])));
                 if (hypot(w.y, w.z) > hypot(w.w, w.x)) neg_p += 1.0;
                 tot_p += 1.0;
             }
         }
    }
    stats_out[1] = (tot_w > 0) ? (neg_w / tot_w) : 0.0;
    stats_out[2] = (tot_p > 0) ? (neg_p / tot_p) : 0.0;
    free(H); box_free(&B);
}

/* ---------- Exp 3B: #189 Eq. (14) Thin-Layer Prediction Dataset Generator (6^3 x 12 -> 3^3 x 6) ----------
 * For each of n_meas configs, records:
 *   fine_out[m * Lt * 3 + t * 3 + {0:0++ pl, 1:poly_f, 2:poly_adj_q2}]
 *   coarse_out[m * (Lt/2) * 5 + tc * 5 + {0:c_pl_sp, 1:c_pl_tm, 2:c_pl_adj_sp, 3:c_poly_f, 4:c_poly_adj_q2}]
 * using exact 79-path sym27_plane with (kappa_sp = s*b, kappa_tm = t*b)!
 */
void run_189_thinlayer_chain(
    int grp, int Lt, int Ls, double b, double s_pin, double t_pin,
    int n_therm, int n_meas, int n_skip, int n_or, uint64_t seed,
    double *fine_out,   /* n_meas * Lt * 3 */
    double *coarse_out  /* n_meas * (Lt/2) * 5 */
) {
    box_t Bf, Bc;
    box_init(&Bf, Lt, Ls);
    box_init(&Bc, Lt / 2, Ls / 2);
    rng_t rng; rng_seed(&rng, seed);
    G4 *Uf = (G4 *)malloc((size_t)Bf.E * sizeof(G4));
    G4 *Vc = (G4 *)malloc((size_t)Bc.E * sizeof(G4));
    for (int i = 0; i < Bf.E; i++) Uf[i] = g_id();
    for (int t = 0; t < n_therm; t++) {
        box_sweep(&Bf, grp, b, Uf, &rng, 0);
        if (grp == 0 || grp == 1) for (int r = 0; r < n_or; r++) box_sweep(&Bf, grp, b, Uf, &rng, 1);
    }

    int Ltc = Lt / 2, Lsc = Ls / 2;
    double inv_v3f = 1.0 / (double)(Ls * Ls * Ls);
    double inv_v3c = 1.0 / (double)(Lsc * Lsc * Lsc);
    double inv_p3f = 1.0 / (3.0 * (double)(Ls * Ls));
    double inv_p3c = 1.0 / (3.0 * (double)(Lsc * Lsc));

    for (int m = 0; m < n_meas; m++) {
        for (int sk = 0; sk < n_skip; sk++) {
            box_sweep(&Bf, grp, b, Uf, &rng, 0);
            if (grp == 0 || grp == 1) for (int r = 0; r < n_or; r++) box_sweep(&Bf, grp, b, Uf, &rng, 1);
        }
        /* Fine slice observables */
        for (int t = 0; t < Lt; t++) {
            double sp = 0.0;
            for (int x = 0; x < Ls; x++)
             for (int y = 0; y < Ls; y++)
              for (int z = 0; z < Ls; z++) {
                  int s = box_site(Ls, t, x, y, z);
                  int s1 = Bf.nbr_p[4*s+1], s2 = Bf.nbr_p[4*s+2], s3 = Bf.nbr_p[4*s+3];
                  G4 w12 = g_mul(grp, g_mul(grp, Uf[4*s+1], Uf[4*s1+2]), g_mul(grp, g_inv(grp, Uf[4*s2+1]), g_inv(grp, Uf[4*s+2])));
                  G4 w13 = g_mul(grp, g_mul(grp, Uf[4*s+1], Uf[4*s1+3]), g_mul(grp, g_inv(grp, Uf[4*s3+1]), g_inv(grp, Uf[4*s+3])));
                  G4 w23 = g_mul(grp, g_mul(grp, Uf[4*s+2], Uf[4*s2+3]), g_mul(grp, g_inv(grp, Uf[4*s3+2]), g_inv(grp, Uf[4*s+3])));
                  sp += (w12.w + w13.w + w23.w) / 3.0;
              }
            double pf = 0.0, pa = 0.0;
            for (int mu = 1; mu <= 3; mu++) {
                int d1 = (mu == 1) ? 2 : 1, d2 = (mu == 3) ? 2 : 3;
                for (int i1 = 0; i1 < Ls; i1++)
                 for (int i2 = 0; i2 < Ls; i2++) {
                     int c[4] = {t, 0, 0, 0}; c[d1] = i1; c[d2] = i2;
                     G4 W = g_id();
                     for (int k = 0; k < Ls; k++) { c[mu] = k; W = g_mul(grp, W, Uf[4*box_site(Ls, c[0], c[1], c[2], c[3]) + mu]); }
                     pf += W.w;
                     pa += chi_adj(grp, W);
                 }
            }
            size_t base = ((size_t)m * Lt + t) * 3;
            fine_out[base + 0] = sp * inv_v3f;
            fine_out[base + 1] = pf * inv_p3f;
            fine_out[base + 2] = pa * inv_p3f;
        }

        /* Exact 79-path sym27_plane coarse word C */
        block_timeplane_step(&Bf, &Bc, grp, 1, s_pin * b, t_pin * b, Uf, Vc, &rng);

        for (int tc = 0; tc < Ltc; tc++) {
            double csp = 0.0, ctm = 0.0, ca = 0.0;
            for (int x = 0; x < Lsc; x++)
             for (int y = 0; y < Lsc; y++)
              for (int z = 0; z < Lsc; z++) {
                  int s = box_site(Lsc, tc, x, y, z);
                  for (int mu = 0; mu < 4; mu++) {
                      int smu = Bc.nbr_p[4*s + mu];
                      for (int nu = mu + 1; nu < 4; nu++) {
                          int snu = Bc.nbr_p[4*s + nu];
                          G4 w = g_mul(grp, g_mul(grp, Vc[4*s+mu], Vc[4*smu+nu]),
                                          g_mul(grp, g_inv(grp, Vc[4*snu+mu]), g_inv(grp, Vc[4*s+nu])));
                          if (mu == 0) ctm += w.w;
                          else { csp += w.w; ca += chi_adj(grp, w); }
                      }
                  }
              }
            double cpf = 0.0, cpa = 0.0;
            for (int mu = 1; mu <= 3; mu++) {
                int d1 = (mu == 1) ? 2 : 1, d2 = (mu == 3) ? 2 : 3;
                for (int i1 = 0; i1 < Lsc; i1++)
                 for (int i2 = 0; i2 < Lsc; i2++) {
                     int c[4] = {tc, 0, 0, 0}; c[d1] = i1; c[d2] = i2;
                     G4 W = g_id();
                     for (int k = 0; k < Lsc; k++) { c[mu] = k; W = g_mul(grp, W, Vc[4*box_site(Lsc, c[0], c[1], c[2], c[3]) + mu]); }
                     cpf += W.w;
                     cpa += chi_adj(grp, W);
                 }
            }
            size_t base = ((size_t)m * Ltc + tc) * 5;
            coarse_out[base + 0] = csp * inv_v3c / 3.0;
            coarse_out[base + 1] = ctm * inv_v3c / 3.0;
            coarse_out[base + 2] = ca * inv_v3c / 3.0;
            coarse_out[base + 3] = cpf * inv_p3c;
            coarse_out[base + 4] = cpa * inv_p3c;
        }
    }
    free(Uf); free(Vc); box_free(&Bf); box_free(&Bc);
}

/* ---------- ST2 Self-Test: Gauge Covariance of ape2_RP_full & 79-path sym27_plane + #185 B Gauge Inv ---------- */
void selftest_timeplane_and_185(double *out /* 6: cov_ape_su2, cov_sym79_su2, cov_sym79_o2, sum_w79_err, B_ginv_su2, B_ginv_o2 */) {
    init_sym79();
    double sw = 0.0;
    for (int r = 0; r < 79; r++) sw += SYM79[r].weight;
    out[3] = fabs(sw - 1.0);

    box_t Bf, Bc;
    box_init(&Bf, 4, 4); box_init(&Bc, 2, 2);
    rng_t rng; rng_seed(&rng, 540002ULL);
    G4 *U = (G4 *)malloc((size_t)Bf.E * sizeof(G4));
    G4 *Ug = (G4 *)malloc((size_t)Bf.E * sizeof(G4));
    G4 *g = (G4 *)malloc((size_t)Bf.N * sizeof(G4));
    G4 *V1 = (G4 *)malloc((size_t)Bc.E * sizeof(G4));
    G4 *V2 = (G4 *)malloc((size_t)Bc.E * sizeof(G4));

    int tests[3][2] = {{0, 0}, {0, 1}, {2, 1}}; /* (grp, rule) */
    for (int ti = 0; ti < 3; ti++) {
        int grp = tests[ti][0], rule = tests[ti][1];
        for (int i = 0; i < Bf.E; i++) U[i] = g_sample_haar(grp, &rng);
        for (int s = 0; s < Bf.N; s++) g[s] = g_sample_haar(grp, &rng);
        for (int s = 0; s < Bf.N; s++)
            for (int mu = 0; mu < 4; mu++)
                Ug[4*s + mu] = g_mul(grp, g_mul(grp, g[s], U[4*s + mu]), g_inv(grp, g[Bf.nbr_p[4*s + mu]]));
        block_timeplane_step(&Bf, &Bc, grp, rule, 0.0, 0.0, U, V1, &rng);
        block_timeplane_step(&Bf, &Bc, grp, rule, 0.0, 0.0, Ug, V2, &rng);
        double merr = 0.0;
        for (int t = 0; t < 2; t++)
         for (int x = 0; x < 2; x++)
          for (int y = 0; y < 2; y++)
           for (int z = 0; z < 2; z++) {
               int cs = box_site(2, t, x, y, z);
               int x0 = box_site(4, 2*t, 2*x, 2*y, 2*z);
               for (int mu = 0; mu < 4; mu++) {
                   int cs_p = Bc.nbr_p[4*cs + mu];
                   int xp = box_site(4, 2*(cs_p/8), 2*((cs_p/4)%2), 2*((cs_p/2)%2), 2*(cs_p%2));
                   G4 exp_v = g_mul(grp, g_mul(grp, g[x0], V1[4*cs + mu]), g_inv(grp, g[xp]));
                   G4 got = V2[4*cs + mu];
                   double e = fabs(exp_v.w - got.w) + fabs(exp_v.x - got.x) + fabs(exp_v.y - got.y) + fabs(exp_v.z - got.z);
                   if (e > merr) merr = e;
               }
           }
        out[ti] = merr;
    }

    /* Check gauge invariance of #185 B_{ij,a}^{(1)} on SU(2) & O(2) */
    double tr1[4], lo1[4], tr2[4], lo2[4], st1[3], st2[3];
    for (int gi = 0; gi < 2; gi++) {
        int grp = (gi == 0) ? 0 : 2;
        for (int i = 0; i < Bf.E; i++) U[i] = g_sample_haar(grp, &rng);
        for (int s = 0; s < Bf.N; s++) g[s] = g_sample_haar(grp, &rng);
        for (int s = 0; s < Bf.N; s++)
            for (int mu = 0; mu < 4; mu++)
                Ug[4*s + mu] = g_mul(grp, g_mul(grp, g[s], U[4*s + mu]), g_inv(grp, g[Bf.nbr_p[4*s + mu]]));
        measure_185_B_slices(grp, 4, 4, (const double *)U, 1, tr1, lo1, st1);
        measure_185_B_slices(grp, 4, 4, (const double *)Ug, 1, tr2, lo2, st2);
        double merr = 0.0;
        for (int t = 0; t < 4; t++) {
            double e = fmax(fabs(tr1[t] - tr2[t]), fabs(lo1[t] - lo2[t]));
            if (e > merr) merr = e;
        }
        out[4 + gi] = merr;
    }

    free(U); free(Ug); free(g); free(V1); free(V2);
    box_free(&Bf); box_free(&Bc);
}
