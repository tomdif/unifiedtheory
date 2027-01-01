/*
 * _wave58_sd_effective_action_kernel.c
 *
 * Wave 58 Mechanism Discovery Lab — Experiment 2:
 *   Exact Batrouni-Katz-Kronfeld-Lepage-Svetitsky-Wilson (1985) Schwinger-Dyson
 *   Effective Action of #188-#189 Time-Plane RP Blocking:
 *     - Route B ape2_RP_full (det AND pin(12*b, (16/3)*b))
 *     - OpenAI #187-#188 exact 79-path sym27_plane (pin(12*b, (16/3)*b))
 *   on 12^4 -> 6^4 (j=1) -> 3^4 (j=2) across b in {2.30, 3.00, 4.00, 6.00}
 *   for 4D SU(2) (grp=0), KT-1 U(1) (grp=1), and KT-2 TRUE O(2) (grp=2, ordered start)!
 *
 *   Accumulates the EXACT 10-operator Schwinger-Dyson Gram matrix G[10][10] and RHS v[10]:
 *     0: 1x1_sp   (spatial fundamental plaquette,   3V loops, 6 per link total)
 *     1: 1x1_tm   (temporal fundamental plaquette,  3V loops)
 *     2: adj_sp   (spatial adjoint/q=2 plaquette,   3V loops)
 *     3: adj_tm   (temporal adjoint/q=2 plaquette,  3V loops)
 *     4: rect_sp  (spatial 1x2 rectangle,           6V loops, 18 per link total)
 *     5: rect_tm  (temporal 1x2 rectangle,          6V loops)
 *     6: Lbent    (6-link L-bent,                  48V loops, 72 per link, tree coeff 16)
 *     7: chair    (6-link Petrie chair,            16V loops, 24 per link, tree coeff 8)
 *     8: sq_2x2   (out-of-basis test: 2x2 square,   6V loops, 12 per link)
 *     9: j3_1x1   (out-of-basis test: j=3/q=3 1x1,  6V loops, 6 per link)
 *
 *   Strictly inside mass_gap_swarm_20261221/route_f_formal_comp/.
 *   Compile:
 *     clang -O3 -march=native -shared -fPIC -Wall -Wextra -Werror \
 *       _wave58_sd_effective_action_kernel.c -lm -o _wave58_sd_effective_action_kernel.so
 */

#include <math.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

/* ---------- xoshiro256** RNG ---------- */
typedef struct { uint64_t s[4]; } rng_t;

static inline uint64_t rotl64(const uint64_t x, int k) { return (x << k) | (x >> (64 - k)); }
static inline uint64_t splitmix64(uint64_t *x) {
    uint64_t z = (*x += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}
static void rng_seed(rng_t *rng, uint64_t seed) {
    uint64_t x = seed;
    for (int i = 0; i < 4; i++) rng->s[i] = splitmix64(&x);
}
static inline uint64_t rng_next(rng_t *rng) {
    const uint64_t res = rotl64(rng->s[1] * 5ULL, 7) * 9ULL;
    const uint64_t t = rng->s[1] << 17;
    rng->s[2] ^= rng->s[0]; rng->s[3] ^= rng->s[1];
    rng->s[1] ^= rng->s[2]; rng->s[0] ^= rng->s[3];
    rng->s[2] ^= t; rng->s[3] = rotl64(rng->s[3], 45);
    return res;
}
static inline double rng_uniform(rng_t *rng) {
    return (double)(rng_next(rng) >> 11) * (1.0 / 9007199254740992.0);
}
static inline double rng_u01_open(rng_t *rng) {
    double u = rng_uniform(rng);
    return (u < 1e-16) ? 1e-16 : u;
}

static double bessel_i0_scaled(double x) {
    if (x < 0.0) x = -x;
    if (x < 12.0) {
        double term = 1.0, sum = 1.0, halfx2 = 0.25 * x * x;
        for (int k = 1; k <= 40; k++) {
            term *= halfx2 / ((double)k * (double)k);
            sum += term;
            if (term < 1e-16 * sum) break;
        }
        return sum * exp(-x);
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

/* Patched sample_vonmises(r < 0.05) — exact rejection fallback! */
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

/* ---------- Unified G4 Algebra (0=SU(2), 1=U(1), 2=TRUE O(2)) ---------- */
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
    else return w.w * w.w - w.x * w.x;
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

/* ---------- 4D Periodic Box ---------- */
typedef struct {
    int L, N, E;
    int *nbr_p;
    int *nbr_m;
} box_t;

static inline int box_site(int L, int t, int x, int y, int z) {
    return ((t * L + x) * L + y) * L + z;
}
static void box_init(box_t *B, int L) {
    B->L = L; B->N = L * L * L * L; B->E = 4 * B->N;
    B->nbr_p = (int *)malloc((size_t)B->E * sizeof(int));
    B->nbr_m = (int *)malloc((size_t)B->E * sizeof(int));
    for (int t = 0; t < L; t++)
     for (int x = 0; x < L; x++)
      for (int y = 0; y < L; y++)
       for (int z = 0; z < L; z++) {
           int s = box_site(L, t, x, y, z);
           int c[4] = {t, x, y, z};
           for (int d = 0; d < 4; d++) {
               int cp[4] = {t,x,y,z}, cm[4] = {t,x,y,z};
               cp[d] = (c[d] + 1) % L;
               cm[d] = (c[d] + L - 1) % L;
               B->nbr_p[4*s + d] = box_site(L, cp[0], cp[1], cp[2], cp[3]);
               B->nbr_m[4*s + d] = box_site(L, cm[0], cm[1], cm[2], cm[3]);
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

/* ---------- Exact 79-Path Spatial Offset Table (#187/#188 sym27_plane) ---------- */
typedef struct { int len; int dirs[3]; int sgns[3]; double weight; } path79_t;
static path79_t SYM79[79];
static int sym79_ready = 0;

static void init_sym79(void) {
    if (sym79_ready) return;
    int idx = 0;
    SYM79[idx++] = (path79_t){0, {0,0,0}, {0,0,0}, 1.0 / 8.0};
    for (int d = 1; d <= 3; d++)
        for (int s = -1; s <= 1; s += 2)
            SYM79[idx++] = (path79_t){1, {d,0,0}, {s,0,0}, 1.0 / 16.0};
    for (int d1 = 1; d1 <= 3; d1++)
        for (int d2 = 1; d2 <= 3; d2++) {
            if (d1 == d2) continue;
            for (int s1 = -1; s1 <= 1; s1 += 2)
                for (int s2 = -1; s2 <= 1; s2 += 2)
                    SYM79[idx++] = (path79_t){2, {d1,d2,0}, {s1,s2,0}, 1.0 / 64.0};
        }
    static const int perms[6][3] = {{1,2,3},{1,3,2},{2,1,3},{2,3,1},{3,1,2},{3,2,1}};
    for (int p = 0; p < 6; p++)
        for (int s1 = -1; s1 <= 1; s1 += 2)
            for (int s2 = -1; s2 <= 1; s2 += 2)
                for (int s3 = -1; s3 <= 1; s3 += 2)
                    SYM79[idx++] = (path79_t){3, {perms[p][0],perms[p][1],perms[p][2]}, {s1,s2,s3}, 1.0 / 384.0};
    sym79_ready = 1;
}

static void block_timeplane_step(
    const box_t *Bf, const box_t *Bc, int grp, int rule_kind,
    double kappa_sp, double kappa_tm, const G4 *Uf, G4 *Vc, rng_t *rng
) {
    init_sym79();
    int Lc = Bc->L;
    if (rule_kind == 0) {
        /* Route B ape2_RP_full */
        for (int t = 0; t < Lc; t++)
         for (int x = 0; x < Lc; x++)
          for (int y = 0; y < Lc; y++)
           for (int z = 0; z < Lc; z++) {
               int cs = box_site(Lc, t, x, y, z);
               int x0 = box_site(Bf->L, 2*t, 2*x, 2*y, 2*z);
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
        /* Exact 79-path sym27_plane */
        G4 *W_out = (G4 *)malloc((size_t)Bc->N * 79 * sizeof(G4));
        int *End_s = (int *)malloc((size_t)Bc->N * 79 * sizeof(int));
        for (int t = 0; t < Lc; t++)
         for (int x = 0; x < Lc; x++)
          for (int y = 0; y < Lc; y++)
           for (int z = 0; z < Lc; z++) {
               int cs = box_site(Lc, t, x, y, z);
               int x0 = box_site(Bf->L, 2*t, 2*x, 2*y, 2*z);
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

/* ---------- Exact 10-Operator Schwinger-Dyson Accumulator ----------
 * For a single closed simple loop P = V_e * W^{-1} starting at link e = (s, mu):
 *   grp == 0 (SU(2), 3 generators I_1,I_2,I_3):
 *     fund: L_c = -p_c,                     Delta = -3 p_0
 *     adj:  s = (4p_0^2-1)/3, L_c = -(8/3)p_0 p_c, Delta = -8 s
 *     j3:   s = 2p_0^3-p_0,   L_c = -(6p_0^2-1)p_c, Delta = -15 s
 *   grp == 1 (U(1)) or grp == 2 (TRUE O(2), 1 continuous generator on det=+1; 0 on det=-1!):
 *     fund: s = p_0,               L_1 = -p_1,                 Delta = -p_0
 *     adj:  s = p_0^2 - p_1^2,     L_1 = -4 p_0 p_1,           Delta = -4 s
 *     j3:   s = p_0(p_0^2-3p_1^2), L_1 = -3 p_1(3p_0^2-p_1^2), Delta = -9 s
 */
static inline void add_fund_loop(int grp, int op, G4 P, double G_e[10][3], double D_e[10]) {
    if (grp == 0) {
        G_e[op][0] -= P.x; G_e[op][1] -= P.y; G_e[op][2] -= P.z;
        D_e[op] -= 3.0 * P.w;
    } else {
        G_e[op][0] -= P.x;
        D_e[op] -= P.w;
    }
}
static inline void add_adj_loop(int grp, int op, G4 P, double G_e[10][3], double D_e[10]) {
    if (grp == 0) {
        double c = (8.0 / 3.0) * P.w;
        G_e[op][0] -= c * P.x; G_e[op][1] -= c * P.y; G_e[op][2] -= c * P.z;
        D_e[op] -= 8.0 * ((4.0 * P.w * P.w - 1.0) / 3.0);
    } else {
        G_e[op][0] -= 4.0 * P.w * P.x;
        D_e[op] -= 4.0 * (P.w * P.w - P.x * P.x);
    }
}
static inline void add_j3_loop(int grp, int op, G4 P, double G_e[10][3], double D_e[10]) {
    if (grp == 0) {
        double c = 6.0 * P.w * P.w - 1.0;
        G_e[op][0] -= c * P.x; G_e[op][1] -= c * P.y; G_e[op][2] -= c * P.z;
        D_e[op] -= 15.0 * (2.0 * P.w * P.w * P.w - P.w);
    } else {
        double w2 = P.w * P.w, x2 = P.x * P.x;
        G_e[op][0] -= 3.0 * P.x * (3.0 * w2 - x2);
        D_e[op] -= 9.0 * P.w * (w2 - 3.0 * x2);
    }
}

/* Accumulate exact 10x10 SD Gram matrix and 10-vector RHS + 5 basic plaq/det observables over all 4*N links!
 *   G_out[100] += (1/E) sum_e G_e[a] . G_e[b]
 *   v_out[10]  += (1/E) sum_e (-D_e[a])
 *   obs_out[5] += [pf_sp, pf_tm, pa_sp, pa_tm, frac_neg_det]
 */
static void accumulate_sd_snapshot(
    const box_t *B, int grp, const G4 *U,
    double G_out[100], double v_out[10], double obs_out[5]
) {
    int dof = (grp == 0) ? 3 : 1;
    double loc_G[10][10], loc_v[10];
    memset(loc_G, 0, sizeof(loc_G));
    memset(loc_v, 0, sizeof(loc_v));

    /* Compute plaquette + neg-det observables cleanly */
    double pf_sp = 0, pf_tm = 0, pa_sp = 0, pa_tm = 0, neg_det = 0;
    for (int s = 0; s < B->N; s++) {
        for (int mu = 0; mu < 4; mu++) {
            int sp_mu = B->nbr_p[4*s + mu];
            for (int nu = mu + 1; nu < 4; nu++) {
                int sp_nu = B->nbr_p[4*s + nu];
                G4 w = g_mul(grp, g_mul(grp, U[4*s+mu], U[4*sp_mu+nu]),
                                  g_mul(grp, g_inv(grp, U[4*sp_nu+mu]), g_inv(grp, U[4*s+nu])));
                if (mu == 0) { pf_tm += w.w; pa_tm += chi_adj(grp, w); }
                else         { pf_sp += w.w; pa_sp += chi_adj(grp, w); }
                if (grp == 2 && (w.y*w.y + w.z*w.z > 0.5)) neg_det += 1.0;
            }
        }
    }
    double inv_3N = 1.0 / (3.0 * (double)B->N);
    obs_out[0] += pf_sp * inv_3N;
    obs_out[1] += pf_tm * inv_3N;
    obs_out[2] += pa_sp * inv_3N;
    obs_out[3] += pa_tm * inv_3N;
    obs_out[4] += neg_det / (6.0 * (double)B->N);

    for (int s = 0; s < B->N; s++) {
        for (int mu = 0; mu < 4; mu++) {
            double G_e[10][3];
            double D_e[10];
            memset(G_e, 0, sizeof(G_e));
            memset(D_e, 0, sizeof(D_e));

            /* 1. 1x1 plaquettes (6), adj (6), j3 (6), 1x2 rectangles (18), 2x2 squares (12) */
            for (int nu = 0; nu < 4; nu++) {
                if (nu == mu) continue;
                int is_tm = (mu == 0 || nu == 0) ? 1 : 0;
                int op_p = is_tm ? 1 : 0;
                int op_a = is_tm ? 3 : 2;
                int op_r = is_tm ? 5 : 4;
                for (int sg = -1; sg <= 1; sg += 2) {
                    /* 1x1 plaquette: (+mu, sg*nu, -mu, -sg*nu) */
                    {
                        int d[4] = {mu, nu, mu, nu}, sn[4] = {+1, sg, -1, -sg};
                        G4 P = eval_path_step(B, grp, U, s, 4, d, sn, NULL);
                        add_fund_loop(grp, op_p, P, G_e, D_e);
                        add_adj_loop(grp, op_a, P, G_e, D_e);
                        add_j3_loop(grp, 9, P, G_e, D_e);
                    }
                    /* 1x2 rectangles (3 per half-plane = 18 total!) */
                    {
                        int d1[6] = {mu, mu, nu, mu, mu, nu}, s1[6] = {+1, +1, sg, -1, -1, -sg};
                        G4 R1 = eval_path_step(B, grp, U, s, 6, d1, s1, NULL);
                        add_fund_loop(grp, op_r, R1, G_e, D_e);

                        int d2[6] = {mu, nu, mu, mu, nu, mu}, s2[6] = {+1, sg, -1, -1, -sg, +1};
                        G4 R2 = eval_path_step(B, grp, U, s, 6, d2, s2, NULL);
                        add_fund_loop(grp, op_r, R2, G_e, D_e);

                        int d3[6] = {mu, nu, nu, mu, nu, nu}, s3[6] = {+1, sg, sg, -1, -sg, -sg};
                        G4 R3 = eval_path_step(B, grp, U, s, 6, d3, s3, NULL);
                        add_fund_loop(grp, op_r, R3, G_e, D_e);
                    }
                    /* 2x2 planar squares (2 per half-plane = 12 total!) */
                    {
                        int d1[8] = {mu, mu, nu, nu, mu, mu, nu, nu}, s1[8] = {+1, +1, sg, sg, -1, -1, -sg, -sg};
                        G4 Q1 = eval_path_step(B, grp, U, s, 8, d1, s1, NULL);
                        add_fund_loop(grp, 8, Q1, G_e, D_e);

                        int d2[8] = {mu, nu, nu, mu, mu, nu, nu, mu}, s2[8] = {+1, sg, sg, -1, -1, -sg, -sg, +1};
                        G4 Q2 = eval_path_step(B, grp, U, s, 8, d2, s2, NULL);
                        add_fund_loop(grp, 8, Q2, G_e, D_e);
                    }
                }
            }

            /* 2. 6-link L-bent (72 per link) & 6-link Petrie chair (24 per link) */
            for (int nu1 = 0; nu1 < 4; nu1++) {
                if (nu1 == mu) continue;
                for (int nu2 = 0; nu2 < 4; nu2++) {
                    if (nu2 == mu || nu2 == nu1) continue;
                    for (int s1 = -1; s1 <= 1; s1 += 2) {
                        for (int s2 = -1; s2 <= 1; s2 += 2) {
                            /* L-bent Case A (e parallel to shared edge): (+mu, s1*nu1, s2*nu2, -mu, -s2*nu2, -s1*nu1) */
                            {
                                int d[6] = {mu, nu1, nu2, mu, nu2, nu1};
                                int sn[6] = {+1, s1, s2, -1, -s2, -s1};
                                G4 P = eval_path_step(B, grp, U, s, 6, d, sn, NULL);
                                add_fund_loop(grp, 6, P, G_e, D_e);
                            }
                            /* L-bent Case B1 (shared edge at s+mu along s1*nu1, wing2 along s2*nu2):
                             * (+mu, s2*nu2, s1*nu1, -s2*nu2, -mu, -s1*nu1) */
                            {
                                int d[6] = {mu, nu2, nu1, nu2, mu, nu1};
                                int sn[6] = {+1, s2, s1, -s2, -1, -s1};
                                G4 P = eval_path_step(B, grp, U, s, 6, d, sn, NULL);
                                add_fund_loop(grp, 6, P, G_e, D_e);
                            }
                            /* L-bent Case B2 (shared edge at s along s1*nu1, wing2 along s2*nu2):
                             * (+mu, s1*nu1, -mu, s2*nu2, -s1*nu1, -s2*nu2) */
                            {
                                int d[6] = {mu, nu1, mu, nu2, nu1, nu2};
                                int sn[6] = {+1, s1, -1, s2, -s1, -s2};
                                G4 P = eval_path_step(B, grp, U, s, 6, d, sn, NULL);
                                add_fund_loop(grp, 6, P, G_e, D_e);
                            }
                            /* 6-link Petrie chair (24 per link!): (+mu, s1*nu1, s2*nu2, -mu, -s1*nu1, -s2*nu2) */
                            {
                                int d[6] = {mu, nu1, nu2, mu, nu1, nu2};
                                int sn[6] = {+1, s1, s2, -1, -s1, -s2};
                                G4 P = eval_path_step(B, grp, U, s, 6, d, sn, NULL);
                                add_fund_loop(grp, 7, P, G_e, D_e);
                            }
                        }
                    }
                }
            }

            /* Accumulate Gram matrix & RHS */
            for (int a = 0; a < 10; a++) {
                loc_v[a] += -D_e[a];
                for (int b = a; b < 10; b++) {
                    double dot = 0.0;
                    for (int c = 0; c < dof; c++) dot += G_e[a][c] * G_e[b][c];
                    loc_G[a][b] += dot;
                }
            }
        }
    }
    double inv_E = 1.0 / (double)B->E;
    for (int a = 0; a < 10; a++) {
        v_out[a] += loc_v[a] * inv_E;
        for (int b = a; b < 10; b++) {
            double val = loc_G[a][b] * inv_E;
            G_out[a * 10 + b] += val;
            if (b != a) G_out[b * 10 + a] += val;
        }
    }
}

/* ---------- Pre-Production Self-Tests for Exp 2 ---------- */

/* Helper: check canonical sorted edge-list uniqueness for ST_SD_GEOM */
static int cmp_int(const void *a, const void *b) {
    int x = *(const int *)a, y = *(const int *)b;
    return (x > y) - (x < y);
}
static int check_path_simple_and_record(const box_t *B, int s0, int len, const int *dirs, const int *sgns,
                                        int target_e, int out_edges[8]) {
    int cur = s0, hit = 0;
    for (int k = 0; k < len; k++) {
        int d = dirs[k], e;
        if (sgns[k] > 0) { e = 4 * cur + d; cur = B->nbr_p[4*cur + d]; }
        else { cur = B->nbr_m[4*cur + d]; e = 4 * cur + d; }
        if (e == target_e) hit++;
        out_edges[k] = e;
    }
    if (cur != s0 || hit != 1) return 0;
    qsort(out_edges, (size_t)len, sizeof(int), cmp_int);
    for (int k = 1; k < len; k++) if (out_edges[k] == out_edges[k - 1]) return 0;
    return 1;
}

/* ST_SD_GEOM: Verify exact simple-loop counts & 100% pairwise edge-set uniqueness at e=(0,0) on L>=3!
 * out5[5] = [n_1x1(6), n_1x2(18), n_Lbent(72), n_chair(24), n_2x2(12)] (negative if ANY failure!)
 */
void st_sd_verify_loop_geometry(int L, int *out5) {
    box_t B; box_init(&B, L);
    int s = 0, mu = 0, target_e = 0;
    int lists[5][80][8];
    int lens[5] = {4, 6, 6, 6, 8};
    int cnt[5] = {0, 0, 0, 0, 0};
    int ok = 1;

    for (int nu = 1; nu < 4; nu++) {
        for (int sg = -1; sg <= 1; sg += 2) {
            int dp[4] = {mu, nu, mu, nu}, sp[4] = {+1, sg, -1, -sg};
            ok &= check_path_simple_and_record(&B, s, 4, dp, sp, target_e, lists[0][cnt[0]++]);

            int dr1[6] = {mu, mu, nu, mu, mu, nu}, sr1[6] = {+1, +1, sg, -1, -1, -sg};
            int dr2[6] = {mu, nu, mu, mu, nu, mu}, sr2[6] = {+1, sg, -1, -1, -sg, +1};
            int dr3[6] = {mu, nu, nu, mu, nu, nu}, sr3[6] = {+1, sg, sg, -1, -sg, -sg};
            ok &= check_path_simple_and_record(&B, s, 6, dr1, sr1, target_e, lists[1][cnt[1]++]);
            ok &= check_path_simple_and_record(&B, s, 6, dr2, sr2, target_e, lists[1][cnt[1]++]);
            ok &= check_path_simple_and_record(&B, s, 6, dr3, sr3, target_e, lists[1][cnt[1]++]);

            int dq1[8] = {mu, mu, nu, nu, mu, mu, nu, nu}, sq1[8] = {+1, +1, sg, sg, -1, -1, -sg, -sg};
            int dq2[8] = {mu, nu, nu, mu, mu, nu, nu, mu}, sq2[8] = {+1, sg, sg, -1, -1, -sg, -sg, +1};
            ok &= check_path_simple_and_record(&B, s, 8, dq1, sq1, target_e, lists[4][cnt[4]++]);
            ok &= check_path_simple_and_record(&B, s, 8, dq2, sq2, target_e, lists[4][cnt[4]++]);
        }
    }
    for (int nu1 = 1; nu1 < 4; nu1++)
     for (int nu2 = 1; nu2 < 4; nu2++) {
         if (nu2 == nu1) continue;
         for (int s1 = -1; s1 <= 1; s1 += 2)
          for (int s2 = -1; s2 <= 1; s2 += 2) {
              int da[6] = {mu, nu1, nu2, mu, nu2, nu1}, sa[6] = {+1, s1, s2, -1, -s2, -s1};
              int db[6] = {mu, nu2, nu1, nu2, mu, nu1}, sb[6] = {+1, s2, s1, -s2, -1, -s1};
              int dc[6] = {mu, nu1, mu, nu2, nu1, nu2}, sc[6] = {+1, s1, -1, s2, -s1, -s2};
              int dh[6] = {mu, nu1, nu2, mu, nu1, nu2}, sh[6] = {+1, s1, s2, -1, -s1, -s2};
              ok &= check_path_simple_and_record(&B, s, 6, da, sa, target_e, lists[2][cnt[2]++]);
              ok &= check_path_simple_and_record(&B, s, 6, db, sb, target_e, lists[2][cnt[2]++]);
              ok &= check_path_simple_and_record(&B, s, 6, dc, sc, target_e, lists[2][cnt[2]++]);
              ok &= check_path_simple_and_record(&B, s, 6, dh, sh, target_e, lists[3][cnt[3]++]);
          }
     }
    /* Check pairwise distinctness inside every class */
    for (int cl = 0; cl < 5; cl++) {
        for (int i = 0; i < cnt[cl]; i++)
            for (int j = i + 1; j < cnt[cl]; j++)
                if (memcmp(lists[cl][i], lists[cl][j], (size_t)lens[cl] * sizeof(int)) == 0) ok = 0;
        out5[cl] = ok ? cnt[cl] : -cnt[cl];
    }
    box_free(&B);
}

/* Evaluate local 5-coupling action around link (s, mu) for synthetic non-Wilson MH self-test! */
static double local_5coupling_action(const box_t *B, int grp, const G4 *U, int s, int mu, const double beta5[5]) {
    double act = 0.0;
    for (int nu = 0; nu < 4; nu++) {
        if (nu == mu) continue;
        for (int sg = -1; sg <= 1; sg += 2) {
            int d[4] = {mu, nu, mu, nu}, sn[4] = {+1, sg, -1, -sg};
            G4 P = eval_path_step(B, grp, U, s, 4, d, sn, NULL);
            act += beta5[0] * P.w + beta5[1] * chi_adj(grp, P);
            if (beta5[2] != 0.0) {
                int d1[6]={mu,mu,nu,mu,mu,nu}, s1[6]={+1,+1,sg,-1,-1,-sg};
                int d2[6]={mu,nu,mu,mu,nu,mu}, s2[6]={+1,sg,-1,-1,-sg,+1};
                int d3[6]={mu,nu,nu,mu,nu,nu}, s3[6]={+1,sg,sg,-1,-sg,-sg};
                act += beta5[2] * (eval_path_step(B, grp, U, s, 6, d1, s1, NULL).w
                                 + eval_path_step(B, grp, U, s, 6, d2, s2, NULL).w
                                 + eval_path_step(B, grp, U, s, 6, d3, s3, NULL).w);
            }
        }
    }
    if (beta5[3] != 0.0 || beta5[4] != 0.0) {
        for (int nu1 = 0; nu1 < 4; nu1++) {
            if (nu1 == mu) continue;
            for (int nu2 = 0; nu2 < 4; nu2++) {
                if (nu2 == mu || nu2 == nu1) continue;
                for (int s1 = -1; s1 <= 1; s1 += 2)
                 for (int s2 = -1; s2 <= 1; s2 += 2) {
                     if (beta5[3] != 0.0) {
                         int da[6]={mu,nu1,nu2,mu,nu2,nu1}, sa[6]={+1,s1,s2,-1,-s2,-s1};
                         int db[6]={mu,nu2,nu1,nu2,mu,nu1}, sb[6]={+1,s2,s1,-s2,-1,-s1};
                         int dc[6]={mu,nu1,mu,nu2,nu1,nu2}, sc[6]={+1,s1,-1,s2,-s1,-s2};
                         act += beta5[3] * (eval_path_step(B, grp, U, s, 6, da, sa, NULL).w
                                          + eval_path_step(B, grp, U, s, 6, db, sb, NULL).w
                                          + eval_path_step(B, grp, U, s, 6, dc, sc, NULL).w);
                     }
                     if (beta5[4] != 0.0) {
                         int dh[6]={mu,nu1,nu2,mu,nu1,nu2}, sh[6]={+1,s1,s2,-1,-s1,-s2};
                         act += beta5[4] * eval_path_step(B, grp, U, s, 6, dh, sh, NULL).w;
                     }
                 }
            }
        }
    }
    return act;
}

/* ST_SD_SYNTH: Run bare Wilson OR synthetic 5-coupling action on L^4 and return SD (G[100], v[10]) */
void run_sd_bare_or_synth(
    int grp, int L, const double beta5[5], int use_mh, uint64_t seed,
    int n_therm, int n_meas, int n_sep,
    double G_out[100], double v_out[10], double obs_out[5]
) {
    box_t B; box_init(&B, L);
    rng_t rng; rng_seed(&rng, seed);
    G4 *U = (G4 *)malloc((size_t)B.E * sizeof(G4));
    for (int e = 0; e < B.E; e++) U[e] = (grp == 2) ? g_id() : g_sample_haar(grp, &rng);

    memset(G_out, 0, 100 * sizeof(double));
    memset(v_out, 0, 10 * sizeof(double));
    memset(obs_out, 0, 5 * sizeof(double));

    for (int sw = 0; sw < n_therm + n_meas * n_sep; sw++) {
        if (!use_mh) {
            box_sweep(&B, grp, beta5[0], U, &rng, 0);
            if (grp == 0 || grp == 1) box_sweep(&B, grp, beta5[0], U, &rng, 1);
        } else {
            /* Local symmetric SU(2) Metropolis for general 5-coupling synthetic action */
            for (int s = 0; s < B.N; s++) {
                for (int mu = 0; mu < 4; mu++) {
                    int idx = 4*s + mu;
                    G4 old_u = U[idx];
                    double s_old = local_5coupling_action(&B, grp, U, s, mu, beta5);
                    for (int hit = 0; hit < 3; hit++) {
                        G4 step = g_sample_hb(grp, &rng, (G4){14.0, 0, 0, 0});
                        G4 cand = g_norm(grp, g_mul(grp, step, old_u));
                        U[idx] = cand;
                        double s_new = local_5coupling_action(&B, grp, U, s, mu, beta5);
                        if (s_new >= s_old || log(rng_u01_open(&rng)) < (s_new - s_old)) {
                            old_u = cand; s_old = s_new;
                        } else {
                            U[idx] = old_u;
                        }
                    }
                }
            }
        }
        if (sw >= n_therm && ((sw - n_therm) % n_sep == 0)) {
            accumulate_sd_snapshot(&B, grp, U, G_out, v_out, obs_out);
        }
    }
    double inv = 1.0 / (double)n_meas;
    for (int i = 0; i < 100; i++) G_out[i] *= inv;
    for (int i = 0; i < 10; i++) v_out[i] *= inv;
    for (int i = 0; i < 5; i++) obs_out[i] *= inv;
    free(U); box_free(&B);
}

/* ---------- Production Chain Runner for Exp 2 (12^4 -> 6^4 -> 3^4, 3 Paired Blocking Rules!) ----------
 * Rules applied to the SAME thermalized 12^4 fine snapshots (paired zero-variance comparison!):
 *   r = 0: ape2_RP_full  det             (kappa_sp = 0,       kappa_tm = 0)
 *   r = 1: ape2_RP_full  pin(12, 16/3)   (kappa_sp = 12*b,    kappa_tm = (16/3)*b)
 *   r = 2: sym27_plane   pin(12, 16/3)   (kappa_sp = 12*b,    kappa_tm = (16/3)*b)
 *
 * Outputs (flat arrays):
 *   G_out[3 * 2 * 100]: indexed by ((r * 2 + lev) * 100 + ...), lev=0 -> j=1 (6^4), lev=1 -> j=2 (3^4)
 *   v_out[3 * 2 * 10]:  indexed by ((r * 2 + lev) * 10 + ...)
 *   obs_out[3 * 2 * 5]: [pf_sp, pf_tm, pa_sp, pa_tm, frac_neg_det] at j=1,2
 *   obs0_out[5]:        fine j=0 (12^4) [pf_sp, pf_tm, pa_sp, pa_tm, frac_neg_det]
 */
void run_wave58_exp2_chain(
    int grp, double b, uint64_t seed,
    int n_therm, int n_meas, int n_sep,
    double *G_out, double *v_out, double *obs_out, double *obs0_out
) {
    box_t B12, B6, B3;
    box_init(&B12, 12); box_init(&B6, 6); box_init(&B3, 3);
    rng_t rng; rng_seed(&rng, seed);

    G4 *U12 = (G4 *)malloc((size_t)B12.E * sizeof(G4));
    G4 *U6  = (G4 *)malloc((size_t)B6.E  * sizeof(G4));
    G4 *U3  = (G4 *)malloc((size_t)B3.E  * sizeof(G4));

    /* Ordered start for U(1) & TRUE O(2) (avoids frozen non-contractible pi_1(U(1))=Z flux tubes on 12^4 at b>=2.30!);
     * random Haar start for SU(2) (simply connected pi_1(SU(2))=0). */
    for (int e = 0; e < B12.E; e++) U12[e] = (grp == 0) ? g_sample_haar(grp, &rng) : g_id();

    for (int sw = 0; sw < n_therm; sw++) {
        box_sweep(&B12, grp, b, U12, &rng, 0);
        if (grp == 0 || grp == 1) {
            box_sweep(&B12, grp, b, U12, &rng, 1);
            box_sweep(&B12, grp, b, U12, &rng, 1);
        }
    }

    memset(G_out, 0, 6 * 100 * sizeof(double));
    memset(v_out, 0, 6 * 10 * sizeof(double));
    memset(obs_out, 0, 6 * 5 * sizeof(double));
    memset(obs0_out, 0, 5 * sizeof(double));

    const int rule_kinds[3] = {0, 0, 1};
    const double kp_sp_arr[3] = {0.0, 12.0 * b, 12.0 * b};
    const double kp_tm_arr[3] = {0.0, (16.0 / 3.0) * b, (16.0 / 3.0) * b};

    for (int im = 0; im < n_meas; im++) {
        for (int sp = 0; sp < n_sep; sp++) {
            box_sweep(&B12, grp, b, U12, &rng, 0);
            if (grp == 0 || grp == 1) {
                box_sweep(&B12, grp, b, U12, &rng, 1);
                box_sweep(&B12, grp, b, U12, &rng, 1);
            }
        }
        /* Fine j=0 plaquettes */
        {
            double pf_sp=0, pf_tm=0, pa_sp=0, pa_tm=0, neg_det=0;
            for (int s = 0; s < B12.N; s++) {
                for (int mu = 0; mu < 4; mu++) {
                    int sp_mu = B12.nbr_p[4*s + mu];
                    for (int nu = mu + 1; nu < 4; nu++) {
                        int sp_nu = B12.nbr_p[4*s + nu];
                        G4 w = g_mul(grp, g_mul(grp, U12[4*s+mu], U12[4*sp_mu+nu]),
                                          g_mul(grp, g_inv(grp, U12[4*sp_nu+mu]), g_inv(grp, U12[4*s+nu])));
                        if (mu == 0) { pf_tm += w.w; pa_tm += chi_adj(grp, w); }
                        else         { pf_sp += w.w; pa_sp += chi_adj(grp, w); }
                        if (grp == 2 && (w.y*w.y + w.z*w.z > 0.5)) neg_det += 1.0;
                    }
                }
            }
            double inv_3N = 1.0 / (3.0 * (double)B12.N);
            obs0_out[0] += pf_sp * inv_3N; obs0_out[1] += pf_tm * inv_3N;
            obs0_out[2] += pa_sp * inv_3N; obs0_out[3] += pa_tm * inv_3N;
            obs0_out[4] += neg_det / (6.0 * (double)B12.N);
        }

        /* Apply all 3 blocking rules to this exact fine configuration */
        for (int r = 0; r < 3; r++) {
            block_timeplane_step(&B12, &B6, grp, rule_kinds[r], kp_sp_arr[r], kp_tm_arr[r], U12, U6, &rng);
            accumulate_sd_snapshot(&B6, grp, U6, G_out + (r * 2 + 0) * 100, v_out + (r * 2 + 0) * 10, obs_out + (r * 2 + 0) * 5);

            block_timeplane_step(&B6, &B3, grp, rule_kinds[r], kp_sp_arr[r], kp_tm_arr[r], U6, U3, &rng);
            accumulate_sd_snapshot(&B3, grp, U3, G_out + (r * 2 + 1) * 100, v_out + (r * 2 + 1) * 10, obs_out + (r * 2 + 1) * 5);
        }
    }

    double inv = 1.0 / (double)n_meas;
    for (int i = 0; i < 600; i++) G_out[i] *= inv;
    for (int i = 0; i < 60; i++)  v_out[i] *= inv;
    for (int i = 0; i < 30; i++)  obs_out[i] *= inv;
    for (int i = 0; i < 5; i++)   obs0_out[i] *= inv;

    free(U12); free(U6); free(U3);
    box_free(&B12); box_free(&B6); box_free(&B3);
}
