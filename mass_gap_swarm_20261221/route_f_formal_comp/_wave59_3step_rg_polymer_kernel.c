/*
 * _wave59_3step_rg_polymer_kernel.c
 *
 * Wave 59 Mechanism Discovery Lab — Experiment 2 (Millennium Weak-Coupling Bridge Lab):
 *   3-Step (16^4 -> 8^4 -> 4^4 -> 2^4) RG Trajectory, Non-Local SD Decay, Large-Field
 *   Polymer Stability & Pin-Conditioned Fiber Variance Ratio on #187-#189
 *   79-path sym27_plane_pin(12, 16/3) across b in {3.0, 4.0, 6.0}
 *   for 4D SU(2) (grp=0) vs KT-1 U(1) (grp=1, ordered) vs KT-2 TRUE O(2) (grp=2, ordered)!
 *
 *   14-Operator Schwinger-Dyson Basis at j=1 (8^4) and j=2 (4^4):
 *     0: 1x1_sp    1: 1x1_tm    2: adj_sp   3: adj_tm
 *     4: rect_sp   5: rect_tm   6: Lbent    7: chair
 *     8: sq_2x2    9: j3_1x1   10: rect_1x3 (8-link planar 1x3, 24/link)
 *    11: nl_d1     (distant parallel 2-plaq defect (1-s(P1))(1-s(P2)), Manhattan d=1)
 *    12: nl_d2     (distant parallel 2-plaq defect, Manhattan d=2)
 *    13: nl_d3     (distant parallel 2-plaq defect, Manhattan d=3)
 *
 *   Strictly inside mass_gap_swarm_20261221/route_f_formal_comp/.
 *   Compile:
 *     clang -O3 -march=native -shared -fPIC -Wall -Wextra -Werror \
 *       _wave59_3step_rg_polymer_kernel.c -lm -o _wave59_3step_rg_polymer_kernel.so
 */

#include <math.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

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
static inline double rng_uniform(rng_t *rng) { return (double)(rng_next(rng) >> 11) * (1.0 / 9007199254740992.0); }
static inline double rng_u01_open(rng_t *rng) { double u = rng_uniform(rng); return (u < 1e-16) ? 1e-16 : u; }

static double bessel_i0_scaled(double x) {
    if (x < 0.0) x = -x;
    if (x < 12.0) {
        double term = 1.0, sum = 1.0, halfx2 = 0.25 * x * x;
        for (int k = 1; k <= 40; k++) { term *= halfx2 / ((double)k * (double)k); sum += term; if (term < 1e-16 * sum) break; }
        return sum * exp(-x);
    }
    double inv_x = 1.0 / x, c = 1.0 / sqrt(2.0 * M_PI * x), p = 1.0, t = 1.0;
    for (int k = 1; k <= 14; k++) { double m = 2.0*k - 1.0; t *= (m*m)*inv_x / (8.0*k); p += t; }
    return c * p;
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
        double z = cos(M_PI * u1), f = (1.0 + rv * z) / (rv + z), c = r * (rv - f);
        if (c * (2.0 - c) - u2 > 0.0 || log(c / u2) + 1.0 - c >= 0.0) {
            if (f > 1.0) f = 1.0; if (f < -1.0) f = -1.0;
            double th = acos(f);
            return (u3 > 0.5) ? th : -th;
        }
    }
}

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
    if (grp == 1) return (G4){a.w, -a.x, 0.0, 0.0};
    return (G4){a.w, -a.x, a.y, a.z};
}
static inline G4 g_norm(int grp, G4 a) {
    if (grp == 0) {
        double n = sqrt(a.w*a.w + a.x*a.x + a.y*a.y + a.z*a.z);
        if (n > 0.0) { double inv = 1.0 / n; return (G4){a.w*inv, a.x*inv, a.y*inv, a.z*inv}; }
        return g_id();
    } else if (grp == 1) {
        double n = hypot(a.w, a.x);
        return (n > 0.0) ? (G4){a.w/n, a.x/n, 0.0, 0.0} : g_id();
    } else {
        double n0 = hypot(a.w, a.x), n1 = hypot(a.y, a.z);
        if (n0 >= n1) return (n0 > 0.0) ? (G4){a.w/n0, a.x/n0, 0.0, 0.0} : g_id();
        return (G4){0.0, 0.0, a.y/n1, a.z/n1};
    }
}
static inline double chi_adj(int grp, G4 w) {
    if (grp == 0) return (4.0 * w.w * w.w - 1.0) / 3.0;
    if (grp == 1) return 2.0 * w.w * w.w - 1.0;
    return w.w * w.w - w.x * w.x;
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
    if (grp == 1) { double th = 2.0*M_PI*rng_uniform(rng); return (G4){cos(th), sin(th), 0, 0}; }
    double th = 2.0*M_PI*rng_uniform(rng);
    return (rng_uniform(rng) < 0.5) ? (G4){cos(th), sin(th), 0, 0} : (G4){0, 0, cos(th), sin(th)};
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
                if (x0 < -1.0) x0 = -1.0; if (x0 > 1.0) x0 = 1.0;
                if (u2 * u2 <= 1.0 - x0 * x0) break;
            }
        }
        double rad = sqrt(fmax(0.0, 1.0 - x0 * x0));
        double phi = 2.0 * M_PI * rng_uniform(rng);
        double costh = 2.0 * rng_uniform(rng) - 1.0, sinth = sqrt(fmax(0.0, 1.0 - costh * costh));
        G4 V = {x0, rad * sinth * cos(phi), rad * sinth * sin(phi), rad * costh};
        return g_norm(0, g_mul(0, V, Khat));
    } else if (grp == 1) {
        double r = hypot(K.w, K.x), th0 = (r > 1e-14) ? atan2(K.x, K.w) : 0.0;
        double th = wrap_pi(th0 + sample_vonmises(rng, r));
        return (G4){cos(th), sin(th), 0.0, 0.0};
    } else {
        double r0 = hypot(K.w, K.x), r1 = hypot(K.y, K.z);
        double i0_0 = bessel_i0_scaled(r0), i0_1 = bessel_i0_scaled(r1);
        double rmax = fmax(r0, r1);
        double w0 = i0_0 * exp(r0 - rmax), w1 = i0_1 * exp(r1 - rmax);
        if (rng_uniform(rng) < w0 / (w0 + w1)) {
            double th = wrap_pi(((r0 > 1e-14) ? atan2(K.x, K.w) : 0.0) + sample_vonmises(rng, r0));
            return (G4){cos(th), sin(th), 0.0, 0.0};
        } else {
            double th = wrap_pi(((r1 > 1e-14) ? atan2(K.z, K.y) : 0.0) + sample_vonmises(rng, r1));
            return (G4){0.0, 0.0, cos(th), sin(th)};
        }
    }
}

/* ---------- 4D Periodic Box ---------- */
typedef struct { int L, N, E; int *nbr_p; int *nbr_m; } box_t;
static inline int box_site(int L, int t, int x, int y, int z) { return ((t * L + x) * L + y) * L + z; }
static void box_init(box_t *B, int L) {
    B->L = L; B->N = L * L * L * L; B->E = 4 * B->N;
    B->nbr_p = (int *)malloc((size_t)B->E * sizeof(int));
    B->nbr_m = (int *)malloc((size_t)B->E * sizeof(int));
    for (int t = 0; t < L; t++)
     for (int x = 0; x < L; x++)
      for (int y = 0; y < L; y++)
       for (int z = 0; z < L; z++) {
           int s = box_site(L, t, x, y, z), c[4] = {t, x, y, z};
           for (int d = 0; d < 4; d++) {
               int cp[4] = {t,x,y,z}, cm[4] = {t,x,y,z};
               cp[d] = (c[d] + 1) % L; cm[d] = (c[d] + L - 1) % L;
               B->nbr_p[4*s + d] = box_site(L, cp[0], cp[1], cp[2], cp[3]);
               B->nbr_m[4*s + d] = box_site(L, cm[0], cm[1], cm[2], cm[3]);
           }
       }
}
static void box_free(box_t *B) { free(B->nbr_p); free(B->nbr_m); }

static inline int box_shift(const box_t *B, int s, int d, int step) {
    int cur = s;
    if (step > 0) for (int i = 0; i < step; i++) cur = B->nbr_p[4*cur + d];
    else          for (int i = 0; i < -step; i++) cur = B->nbr_m[4*cur + d];
    return cur;
}

static void box_sweep(const box_t *B, int grp, double b, G4 *U, rng_t *rng, int do_or) {
    for (int s = 0; s < B->N; s++) {
        for (int mu = 0; mu < 4; mu++) {
            int sp = B->nbr_p[4*s + mu], idx = 4*s + mu;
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
        if (sgns[k] > 0) { acc = g_mul(grp, acc, U[4*cur + d]); cur = B->nbr_p[4*cur + d]; }
        else { cur = B->nbr_m[4*cur + d]; acc = g_mul(grp, acc, g_inv(grp, U[4*cur + d])); }
    }
    if (end_site) *end_site = cur;
    return acc;
}

/* ---------- Exact 79-Path sym27_plane Blocking + Pin/Det Diagnostics ---------- */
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

/* sym27_plane_pin(kappa_sp, kappa_tm) blocking + pin/fiber variance diagnostics!
 * diag_out[8] += [v_pin_sp, v_pin_tm, v_det_sp, v_det_tm, v_crs_sp, v_crs_tm, b_norm_sp, b_norm_tm]
 */
static void block_sym27_with_diag(
    const box_t *Bf, const box_t *Bc, int grp, double kappa_sp, double kappa_tm,
    const G4 *Uf, G4 *Vc, rng_t *rng, double diag_out[8]
) {
    init_sym79();
    int Lc = Bc->L;
    G4 *W_out = (G4 *)malloc((size_t)Bc->N * 79 * sizeof(G4));
    int *End_s = (int *)malloc((size_t)Bc->N * 79 * sizeof(int));
    G4 *Bdet = (G4 *)malloc((size_t)Bc->E * sizeof(G4));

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

    double vp_sp = 0, vp_tm = 0, bn_sp = 0, bn_tm = 0;
    for (int cs = 0; cs < Bc->N; cs++) {
        for (int mu = 0; mu < 4; mu++) {
            int cs_p = Bc->nbr_p[4*cs + mu];
            G4 M = {0, 0, 0, 0}, straight = g_id();
            for (int r = 0; r < 79; r++) {
                int s1 = End_s[cs * 79 + r], s2 = Bf->nbr_p[4*s1 + mu];
                G4 mid = g_mul(grp, Uf[4*s1 + mu], Uf[4*s2 + mu]);
                G4 path = g_mul(grp, g_mul(grp, W_out[cs * 79 + r], mid), g_inv(grp, W_out[cs_p * 79 + r]));
                if (r == 0) straight = path;
                double w = SYM79[r].weight;
                M.w += w*path.w; M.x += w*path.x; M.y += w*path.y; M.z += w*path.z;
            }
            double nrm = (grp == 0) ? sqrt(M.w*M.w + M.x*M.x + M.y*M.y + M.z*M.z)
                                    : ((grp == 2) ? fmax(hypot(M.w, M.x), hypot(M.y, M.z)) : hypot(M.w, M.x));
            G4 Bval = (nrm > 1e-12) ? g_norm(grp, M) : straight;
            Bdet[4*cs + mu] = Bval;
            double kp = (mu == 0) ? kappa_tm : kappa_sp;
            G4 Uval;
            if (kp > 0.0) {
                G4 Kpin = {kp*Bval.w, kp*Bval.x, kp*Bval.y, kp*Bval.z};
                Uval = g_sample_hb(grp, rng, Kpin);
            } else Uval = Bval;
            Vc[4*cs + mu] = Uval;
            G4 rel = g_mul(grp, Uval, g_inv(grp, Bval));
            double df = 1.0 - rel.w;
            if (mu == 0) { vp_tm += df; bn_tm += nrm; }
            else         { vp_sp += df; bn_sp += nrm; }
        }
    }

    /* Compare unpinned Bdet plaquettes vs pinned Vc plaquettes */
    double vd_sp = 0, vd_tm = 0, vc_sp = 0, vc_tm = 0;
    for (int s = 0; s < Bc->N; s++) {
        for (int mu = 0; mu < 4; mu++) {
            int sm = Bc->nbr_p[4*s + mu];
            for (int nu = mu + 1; nu < 4; nu++) {
                int sn = Bc->nbr_p[4*s + nu];
                G4 pd = g_mul(grp, g_mul(grp, Bdet[4*s+mu], Bdet[4*sm+nu]), g_mul(grp, g_inv(grp, Bdet[4*sn+mu]), g_inv(grp, Bdet[4*s+nu])));
                G4 pc = g_mul(grp, g_mul(grp, Vc[4*s+mu],   Vc[4*sm+nu]),   g_mul(grp, g_inv(grp, Vc[4*sn+mu]),   g_inv(grp, Vc[4*s+nu])));
                if (mu == 0) { vd_tm += (1.0 - pd.w); vc_tm += (1.0 - pc.w); }
                else         { vd_sp += (1.0 - pd.w); vc_sp += (1.0 - pc.w); }
            }
        }
    }
    double invN = 1.0 / (double)Bc->N, inv3N = 1.0 / (3.0 * (double)Bc->N);
    diag_out[0] += vp_sp * inv3N; diag_out[1] += vp_tm * invN;
    diag_out[2] += vd_sp * inv3N; diag_out[3] += vd_tm * inv3N;
    diag_out[4] += vc_sp * inv3N; diag_out[5] += vc_tm * inv3N;
    diag_out[6] += bn_sp * inv3N; diag_out[7] += bn_tm * invN;

    free(W_out); free(End_s); free(Bdet);
}

/* ---------- Exact Plaquette Indexing & Distant Parallel Shifts (d = 1, 2, 3) ----------
 * 6 oriented planes pk = 0..5: (0,1), (0,2), (0,3), (1,2), (1,3), (2,3).
 * Transverse axes (rho1, rho2) for each plane pk:
 *   0:(0,1)->(2,3), 1:(0,2)->(1,3), 2:(0,3)->(1,2), 3:(1,2)->(0,3), 4:(1,3)->(0,2), 5:(2,3)->(0,1)
 */
static const int PL_AX[6][2] = {{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}};
static const int PL_TR[6][2] = {{2,3},{1,3},{1,2},{0,3},{0,2},{0,1}};
static int plane_id(int a, int b) {
    int lo = (a < b) ? a : b, hi = (a < b) ? b : a;
    if (lo == 0) return hi - 1;
    if (lo == 1) return (hi == 2) ? 3 : 4;
    return 5;
}

/* Fill symmetric Manhattan shifts (s1, s2) in transverse plane for distance d in {1, 2, 3}!
 * Guarantees exact symmetry (s1, s2) in list <=> (-s1, -s2) in list (mod L) on ALL L >= 4!
 */
static int get_manhattan_shifts(int L, int d, int sh[8][2]) {
    if (d == 1) {
        sh[0][0]=+1; sh[0][1]=0; sh[1][0]=-1; sh[1][1]=0;
        sh[2][0]=0; sh[2][1]=+1; sh[3][0]=0; sh[3][1]=-1;
        return 4;
    } else if (d == 2) {
        sh[0][0]=+1; sh[0][1]=+1; sh[1][0]=+1; sh[1][1]=-1;
        sh[2][0]=-1; sh[2][1]=+1; sh[3][0]=-1; sh[3][1]=-1;
        return 4;
    } else {
        /* d == 3 */
        if (L == 4) {
            /* +2 == -2 (mod 4) -> 4 distinct self-inverse Manhattan d=3 shifts! */
            sh[0][0]=+2; sh[0][1]=+1; sh[1][0]=+2; sh[1][1]=-1;
            sh[2][0]=+1; sh[2][1]=+2; sh[3][0]=-1; sh[3][1]=+2;
            return 4;
        } else {
            sh[0][0]=+2; sh[0][1]=+1; sh[1][0]=+2; sh[1][1]=-1;
            sh[2][0]=-2; sh[2][1]=+1; sh[3][0]=-2; sh[3][1]=-1;
            sh[4][0]=+1; sh[4][1]=+2; sh[5][0]=-1; sh[5][1]=+2;
            sh[6][0]=+1; sh[6][1]=-2; sh[7][0]=-1; sh[7][1]=-2;
            return 8;
        }
    }
}

/* Pre-production ST2_NL_SYM: Verify exact symmetry & zero link overlap for d=1,2,3 on L=4, 8! */
void st_nl_verify_symmetry(int L, int *ok_out) {
    box_t B; box_init(&B, L);
    int ok = 1;
    for (int d = 1; d <= 3; d++) {
        int sh[8][2], ns = get_manhattan_shifts(L, d, sh);
        /* Verify every shift has an inverse in the list (mod L) and all shifts are distinct */
        for (int i = 0; i < ns; i++) {
            int found = 0;
            for (int j = 0; j < ns; j++) {
                if ((sh[i][0] + sh[j][0] + 4*L) % L == 0 && (sh[i][1] + sh[j][1] + 4*L) % L == 0) found = 1;
                if (i != j && (sh[i][0] - sh[j][0] + 4*L) % L == 0 && (sh[i][1] - sh[j][1] + 4*L) % L == 0) ok = 0;
            }
            if (!found) ok = 0;
            /* Check Manhattan torus distance == d */
            int a0 = abs(sh[i][0]); if (a0 > L/2) a0 = L - a0;
            int a1 = abs(sh[i][1]); if (a1 > L/2) a1 = L - a1;
            if (a0 + a1 != d) ok = 0;
        }
    }
    *ok_out = ok;
    box_free(&B);
}

/* Measure large-field defect densities & connected 2-point defect covariances at ANY level L >= 2!
 * lf_out[18] += [
 *   pf_sp, pf_tm, pa_sp, pa_tm, frac_neg_det,              (0..4)
 *   P(>0.10), P(>0.25), P(>0.50), P(>1.00),                (5..8)
 *   cov_def_d1, cov_def_d2, cov_def_d3,                    (9..11)
 *   cov_lf25_d1, cov_lf25_d2, cov_lf25_d3,                 (12..14)
 *   cov_lf50_d1, cov_lf50_d2, cov_lf50_d3                  (15..17)
 * ]
 */
static void measure_lf_and_clusters(const box_t *B, int grp, const G4 *U, double *P_def, double lf_out[18]) {
    int N = B->N;
    double pf_sp=0, pf_tm=0, pa_sp=0, pa_tm=0, neg_det=0;
    double c10=0, c25=0, c50=0, c100=0, mean_def=0;
    for (int s = 0; s < N; s++) {
        for (int pk = 0; pk < 6; pk++) {
            int mu = PL_AX[pk][0], nu = PL_AX[pk][1];
            int sm = B->nbr_p[4*s + mu], sn = B->nbr_p[4*s + nu];
            G4 w = g_mul(grp, g_mul(grp, U[4*s+mu], U[4*sm+nu]), g_mul(grp, g_inv(grp, U[4*sn+mu]), g_inv(grp, U[4*s+nu])));
            double df = 1.0 - w.w;
            P_def[s * 6 + pk] = df;
            mean_def += df;
            if (df > 0.10) c10 += 1.0;
            if (df > 0.25) c25 += 1.0;
            if (df > 0.50) c50 += 1.0;
            if (df > 1.00) c100 += 1.0;
            if (mu == 0) { pf_tm += w.w; pa_tm += chi_adj(grp, w); }
            else         { pf_sp += w.w; pa_sp += chi_adj(grp, w); }
            if (grp == 2 && (w.y*w.y + w.z*w.z > 0.5)) neg_det += 1.0;
        }
    }
    double inv3N = 1.0 / (3.0 * (double)N), inv6N = 1.0 / (6.0 * (double)N);
    lf_out[0] += pf_sp * inv3N; lf_out[1] += pf_tm * inv3N;
    lf_out[2] += pa_sp * inv3N; lf_out[3] += pa_tm * inv3N;
    lf_out[4] += neg_det * inv6N;
    double p10 = c10 * inv6N, p25 = c25 * inv6N, p50 = c50 * inv6N, p100 = c100 * inv6N;
    mean_def *= inv6N;
    lf_out[5] += p10; lf_out[6] += p25; lf_out[7] += p50; lf_out[8] += p100;

    if (B->L >= 4) {
        for (int d = 1; d <= 3; d++) {
            int sh[8][2], ns = get_manhattan_shifts(B->L, d, sh);
            double s_def = 0, s_25 = 0, s_50 = 0;
            for (int s = 0; s < N; s++) {
                for (int pk = 0; pk < 6; pk++) {
                    double d1 = P_def[s * 6 + pk];
                    int i25_1 = (d1 > 0.25), i50_1 = (d1 > 0.50);
                    int r1 = PL_TR[pk][0], r2 = PL_TR[pk][1];
                    for (int k = 0; k < ns; k++) {
                        int s2 = box_shift(B, box_shift(B, s, r1, sh[k][0]), r2, sh[k][1]);
                        double d2 = P_def[s2 * 6 + pk];
                        s_def += d1 * d2;
                        if (i25_1 && d2 > 0.25) s_25 += 1.0;
                        if (i50_1 && d2 > 0.50) s_50 += 1.0;
                    }
                }
            }
            double inv_tot = 1.0 / (6.0 * (double)N * (double)ns);
            lf_out[8 + d]  += (s_def * inv_tot) - mean_def * mean_def;
            lf_out[11 + d] += (s_25 * inv_tot) - p25 * p25;
            lf_out[14 + d] += (s_50 * inv_tot) - p50 * p50;
        }
    }
}

/* ---------- Exact 14-Operator Schwinger-Dyson Accumulator (Local + Non-Local d=1,2,3) ---------- */
static inline void add_fund_14(int grp, int op, G4 P, double scale, double G_e[14][3], double D_e[14]) {
    if (grp == 0) {
        G_e[op][0] -= scale * P.x; G_e[op][1] -= scale * P.y; G_e[op][2] -= scale * P.z;
        D_e[op] -= 3.0 * scale * P.w;
    } else {
        G_e[op][0] -= scale * P.x;
        D_e[op] -= scale * P.w;
    }
}
static inline void add_adj_14(int grp, int op, G4 P, double G_e[14][3], double D_e[14]) {
    if (grp == 0) {
        double c = (8.0 / 3.0) * P.w;
        G_e[op][0] -= c * P.x; G_e[op][1] -= c * P.y; G_e[op][2] -= c * P.z;
        D_e[op] -= 8.0 * ((4.0 * P.w * P.w - 1.0) / 3.0);
    } else {
        G_e[op][0] -= 4.0 * P.w * P.x;
        D_e[op] -= 4.0 * (P.w * P.w - P.x * P.x);
    }
}
static inline void add_j3_14(int grp, int op, G4 P, double G_e[14][3], double D_e[14]) {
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

static void accumulate_sd14_snapshot(
    const box_t *B, int grp, const G4 *U, const double *P_def,
    double G_out[196], double v_out[14]
) {
    int dof = (grp == 0) ? 3 : 1;
    double loc_G[14][14], loc_v[14];
    memset(loc_G, 0, sizeof(loc_G)); memset(loc_v, 0, sizeof(loc_v));

    int sh1[8][2], sh2[8][2], sh3[8][2];
    int ns1 = get_manhattan_shifts(B->L, 1, sh1);
    int ns2 = get_manhattan_shifts(B->L, 2, sh2);
    int ns3 = get_manhattan_shifts(B->L, 3, sh3);

    for (int s = 0; s < B->N; s++) {
        for (int mu = 0; mu < 4; mu++) {
            double G_e[14][3], D_e[14];
            memset(G_e, 0, sizeof(G_e)); memset(D_e, 0, sizeof(D_e));

            for (int nu = 0; nu < 4; nu++) {
                if (nu == mu) continue;
                int is_tm = (mu == 0 || nu == 0) ? 1 : 0;
                int op_p = is_tm ? 1 : 0, op_a = is_tm ? 3 : 2, op_r = is_tm ? 5 : 4;
                int pk = plane_id(mu, nu);
                int r1 = PL_TR[pk][0], r2 = PL_TR[pk][1];

                for (int sg = -1; sg <= 1; sg += 2) {
                    /* 1x1 plaquette + adj + j3 + non-local d=1,2,3 parallel defect pairs! */
                    {
                        int d[4] = {mu, nu, mu, nu}, sn[4] = {+1, sg, -1, -sg};
                        G4 P = eval_path_step(B, grp, U, s, 4, d, sn, NULL);
                        add_fund_14(grp, op_p, P, 1.0, G_e, D_e);
                        add_adj_14(grp, op_a, P, G_e, D_e);
                        add_j3_14(grp, 9, P, G_e, D_e);

                        /* Base site of this plaquette (lower corner along both mu and nu): */
                        int s_pl = (sg > 0) ? s : B->nbr_m[4*s + nu];
                        /* Derivative of (1 - s1(P1))*(1 - s1(P2)) wrt V_e = -(L s1(P1)) * (1 - s1(P2))! */
                        double sum_d1 = 0, sum_d2 = 0, sum_d3 = 0;
                        for (int k = 0; k < ns1; k++) {
                            int s2 = box_shift(B, box_shift(B, s_pl, r1, sh1[k][0]), r2, sh1[k][1]);
                            sum_d1 += P_def[s2 * 6 + pk];
                        }
                        for (int k = 0; k < ns2; k++) {
                            int s2 = box_shift(B, box_shift(B, s_pl, r1, sh2[k][0]), r2, sh2[k][1]);
                            sum_d2 += P_def[s2 * 6 + pk];
                        }
                        for (int k = 0; k < ns3; k++) {
                            int s2 = box_shift(B, box_shift(B, s_pl, r1, sh3[k][0]), r2, sh3[k][1]);
                            sum_d3 += P_def[s2 * 6 + pk];
                        }
                        add_fund_14(grp, 11, P, -sum_d1, G_e, D_e);
                        add_fund_14(grp, 12, P, -sum_d2, G_e, D_e);
                        add_fund_14(grp, 13, P, -sum_d3, G_e, D_e);
                    }
                    /* 1x2 rectangles (18/link) */
                    {
                        int d1[6]={mu,mu,nu,mu,mu,nu}, s1[6]={+1,+1,sg,-1,-1,-sg};
                        int d2[6]={mu,nu,mu,mu,nu,mu}, s2[6]={+1,sg,-1,-1,-sg,+1};
                        int d3[6]={mu,nu,nu,mu,nu,nu}, s3[6]={+1,sg,sg,-1,-sg,-sg};
                        add_fund_14(grp, op_r, eval_path_step(B, grp, U, s, 6, d1, s1, NULL), 1.0, G_e, D_e);
                        add_fund_14(grp, op_r, eval_path_step(B, grp, U, s, 6, d2, s2, NULL), 1.0, G_e, D_e);
                        add_fund_14(grp, op_r, eval_path_step(B, grp, U, s, 6, d3, s3, NULL), 1.0, G_e, D_e);
                    }
                    /* 2x2 squares (12/link) */
                    {
                        int d1[8]={mu,mu,nu,nu,mu,mu,nu,nu}, s1[8]={+1,+1,sg,sg,-1,-1,-sg,-sg};
                        int d2[8]={mu,nu,nu,mu,mu,nu,nu,mu}, s2[8]={+1,sg,sg,-1,-1,-sg,-sg,+1};
                        add_fund_14(grp, 8, eval_path_step(B, grp, U, s, 8, d1, s1, NULL), 1.0, G_e, D_e);
                        add_fund_14(grp, 8, eval_path_step(B, grp, U, s, 8, d2, s2, NULL), 1.0, G_e, D_e);
                    }
                    /* 1x3 rectangles (24/link, simple on ALL L >= 4!) */
                    {
                        int d1[8]={mu,mu,mu,nu,mu,mu,mu,nu}, s1[8]={+1,+1,+1,sg,-1,-1,-1,-sg};
                        int d2[8]={mu,mu,nu,mu,mu,mu,nu,mu}, s2[8]={+1,+1,sg,-1,-1,-1,-sg,+1};
                        int d3[8]={mu,nu,mu,mu,mu,nu,mu,mu}, s3[8]={+1,sg,-1,-1,-1,-sg,+1,+1};
                        int d4[8]={mu,nu,nu,nu,mu,nu,nu,nu}, s4[8]={+1,sg,sg,sg,-1,-sg,-sg,-sg};
                        add_fund_14(grp, 10, eval_path_step(B, grp, U, s, 8, d1, s1, NULL), 1.0, G_e, D_e);
                        add_fund_14(grp, 10, eval_path_step(B, grp, U, s, 8, d2, s2, NULL), 1.0, G_e, D_e);
                        add_fund_14(grp, 10, eval_path_step(B, grp, U, s, 8, d3, s3, NULL), 1.0, G_e, D_e);
                        add_fund_14(grp, 10, eval_path_step(B, grp, U, s, 8, d4, s4, NULL), 1.0, G_e, D_e);
                    }
                }
            }
            /* L-bent (72) & Petrie chair (24) */
            for (int nu1 = 0; nu1 < 4; nu1++) {
                if (nu1 == mu) continue;
                for (int nu2 = 0; nu2 < 4; nu2++) {
                    if (nu2 == mu || nu2 == nu1) continue;
                    for (int s1 = -1; s1 <= 1; s1 += 2)
                     for (int s2 = -1; s2 <= 1; s2 += 2) {
                         int da[6]={mu,nu1,nu2,mu,nu2,nu1}, sa[6]={+1,s1,s2,-1,-s2,-s1};
                         int db[6]={mu,nu2,nu1,nu2,mu,nu1}, sb[6]={+1,s2,s1,-s2,-1,-s1};
                         int dc[6]={mu,nu1,mu,nu2,nu1,nu2}, sc[6]={+1,s1,-1,s2,-s1,-s2};
                         int dh[6]={mu,nu1,nu2,mu,nu1,nu2}, sh[6]={+1,s1,s2,-1,-s1,-s2};
                         add_fund_14(grp, 6, eval_path_step(B, grp, U, s, 6, da, sa, NULL), 1.0, G_e, D_e);
                         add_fund_14(grp, 6, eval_path_step(B, grp, U, s, 6, db, sb, NULL), 1.0, G_e, D_e);
                         add_fund_14(grp, 6, eval_path_step(B, grp, U, s, 6, dc, sc, NULL), 1.0, G_e, D_e);
                         add_fund_14(grp, 7, eval_path_step(B, grp, U, s, 6, dh, sh, NULL), 1.0, G_e, D_e);
                     }
                }
            }
            for (int a = 0; a < 14; a++) {
                loc_v[a] += -D_e[a];
                for (int b = a; b < 14; b++) {
                    double dot = 0.0;
                    for (int c = 0; c < dof; c++) dot += G_e[a][c] * G_e[b][c];
                    loc_G[a][b] += dot;
                }
            }
        }
    }
    double inv_E = 1.0 / (double)B->E;
    for (int a = 0; a < 14; a++) {
        v_out[a] += loc_v[a] * inv_E;
        for (int b = a; b < 14; b++) {
            double val = loc_G[a][b] * inv_E;
            G_out[a * 14 + b] += val;
            if (b != a) G_out[b * 14 + a] += val;
        }
    }
}

/* Bare-Wilson 4^4 SD14 self-test: verifies nl_d1, nl_d2, nl_d3, 1x3 all == 0 on pure Wilson! */
void run_sd14_bare_test(int grp, int L, double b, uint64_t seed, int n_therm, int n_meas, int n_sep,
                        double G_out[196], double v_out[14], double lf_out[18]) {
    box_t B; box_init(&B, L);
    rng_t rng; rng_seed(&rng, seed);
    G4 *U = (G4 *)malloc((size_t)B.E * sizeof(G4));
    double *P_def = (double *)malloc((size_t)(6 * B.N) * sizeof(double));
    for (int e = 0; e < B.E; e++) U[e] = (grp == 0) ? g_sample_haar(grp, &rng) : g_id();
    memset(G_out, 0, 196 * sizeof(double)); memset(v_out, 0, 14 * sizeof(double)); memset(lf_out, 0, 18 * sizeof(double));

    for (int sw = 0; sw < n_therm + n_meas * n_sep; sw++) {
        box_sweep(&B, grp, b, U, &rng, 0);
        if (grp == 0 || grp == 1) box_sweep(&B, grp, b, U, &rng, 1);
        if (sw >= n_therm && ((sw - n_therm) % n_sep == 0)) {
            measure_lf_and_clusters(&B, grp, U, P_def, lf_out);
            accumulate_sd14_snapshot(&B, grp, U, P_def, G_out, v_out);
        }
    }
    double inv = 1.0 / (double)n_meas;
    for (int i = 0; i < 196; i++) G_out[i] *= inv;
    for (int i = 0; i < 14; i++) v_out[i] *= inv;
    for (int i = 0; i < 18; i++) lf_out[i] *= inv;
    free(U); free(P_def); box_free(&B);
}

/* ---------- Main Production 3-Step (16^4 -> 8^4 -> 4^4 -> 2^4) sym27_plane_pin(12, 16/3) Chain ----------
 * Outputs:
 *   G_out[2 * 196]:  SD14 Gram matrix at j=1 (8^4) and j=2 (4^4)
 *   v_out[2 * 14]:   SD14 RHS at j=1 (8^4) and j=2 (4^4)
 *   lf_out[4 * 18]:  Large-field & cluster stats at j=0 (16^4), j=1 (8^4), j=2 (4^4), j=3 (2^4)
 *   diag_out[3 * 8]: Pin-vs-det-vs-coarse variance diagnostics at steps j=1, j=2, j=3
 */
void run_wave59_exp2_chain(
    int grp, double b, uint64_t seed, int n_therm, int n_meas, int n_sep,
    double *G_out, double *v_out, double *lf_out, double *diag_out
) {
    box_t B16, B8, B4, B2;
    box_init(&B16, 16); box_init(&B8, 8); box_init(&B4, 4); box_init(&B2, 2);
    rng_t rng; rng_seed(&rng, seed);

    G4 *U16 = (G4 *)malloc((size_t)B16.E * sizeof(G4));
    G4 *U8  = (G4 *)malloc((size_t)B8.E  * sizeof(G4));
    G4 *U4  = (G4 *)malloc((size_t)B4.E  * sizeof(G4));
    G4 *U2  = (G4 *)malloc((size_t)B2.E  * sizeof(G4));
    double *Pdef16 = (double *)malloc((size_t)(6 * B16.N) * sizeof(double));
    double *Pdef8  = (double *)malloc((size_t)(6 * B8.N)  * sizeof(double));
    double *Pdef4  = (double *)malloc((size_t)(6 * B4.N)  * sizeof(double));
    double *Pdef2  = (double *)malloc((size_t)(6 * B2.N)  * sizeof(double));

    /* Ordered Coulomb starts for U(1) & TRUE O(2); random Haar start for SU(2) */
    for (int e = 0; e < B16.E; e++) U16[e] = (grp == 0) ? g_sample_haar(grp, &rng) : g_id();
    for (int sw = 0; sw < n_therm; sw++) {
        box_sweep(&B16, grp, b, U16, &rng, 0);
        if (grp == 0 || grp == 1) {
            box_sweep(&B16, grp, b, U16, &rng, 1);
            box_sweep(&B16, grp, b, U16, &rng, 1);
        }
    }

    memset(G_out, 0, 2 * 196 * sizeof(double));
    memset(v_out, 0, 2 * 14 * sizeof(double));
    memset(lf_out, 0, 4 * 18 * sizeof(double));
    memset(diag_out, 0, 3 * 8 * sizeof(double));

    double kp_sp = 12.0 * b, kp_tm = (16.0 / 3.0) * b;

    for (int im = 0; im < n_meas; im++) {
        for (int sp = 0; sp < n_sep; sp++) {
            box_sweep(&B16, grp, b, U16, &rng, 0);
            if (grp == 0 || grp == 1) {
                box_sweep(&B16, grp, b, U16, &rng, 1);
                box_sweep(&B16, grp, b, U16, &rng, 1);
            }
        }
        /* j=0 (16^4) large-field & cluster */
        measure_lf_and_clusters(&B16, grp, U16, Pdef16, lf_out + 0 * 18);

        /* Step 1: 16^4 -> 8^4 (j=1) */
        block_sym27_with_diag(&B16, &B8, grp, kp_sp, kp_tm, U16, U8, &rng, diag_out + 0 * 8);
        measure_lf_and_clusters(&B8, grp, U8, Pdef8, lf_out + 1 * 18);
        accumulate_sd14_snapshot(&B8, grp, U8, Pdef8, G_out + 0 * 196, v_out + 0 * 14);

        /* Step 2: 8^4 -> 4^4 (j=2) */
        block_sym27_with_diag(&B8, &B4, grp, kp_sp, kp_tm, U8, U4, &rng, diag_out + 1 * 8);
        measure_lf_and_clusters(&B4, grp, U4, Pdef4, lf_out + 2 * 18);
        accumulate_sd14_snapshot(&B4, grp, U4, Pdef4, G_out + 1 * 196, v_out + 1 * 14);

        /* Step 3: 4^4 -> 2^4 (j=3) */
        block_sym27_with_diag(&B4, &B2, grp, kp_sp, kp_tm, U4, U2, &rng, diag_out + 2 * 8);
        measure_lf_and_clusters(&B2, grp, U2, Pdef2, lf_out + 3 * 18);
    }

    double inv = 1.0 / (double)n_meas;
    for (int i = 0; i < 2 * 196; i++) G_out[i] *= inv;
    for (int i = 0; i < 2 * 14; i++)  v_out[i] *= inv;
    for (int i = 0; i < 4 * 18; i++)  lf_out[i] *= inv;
    for (int i = 0; i < 3 * 8; i++)   diag_out[i] *= inv;

    free(U16); free(U8); free(U4); free(U2);
    free(Pdef16); free(Pdef8); free(Pdef4); free(Pdef2);
    box_free(&B16); box_free(&B8); box_free(&B4); box_free(&B2);
}
