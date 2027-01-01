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
__attribute__((unused)) static inline double chi_adj(int grp, G4 w) {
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

/* Exact complete torus Manhattan-distance shifts in the 2D transverse plane for ANY L >= 4, d in 1..4 */
static int get_manhattan_shifts_full(int L, int d, int sh[16][2]) {
    int ns = 0;
    int half = L / 2;
    for (int a = -(half - 1); a <= half; a++) {
        int da = abs(a);
        for (int b = -(half - 1); b <= half; b++) {
            int db = abs(b);
            if (da + db == d) {
                sh[ns][0] = a;
                sh[ns][1] = b;
                ns++;
            }
        }
    }
    return ns;
}

void st60_nl_verify_symmetry(int L, int *ok_out, int counts_out[4]) {
    int ok = 1;
    for (int d = 1; d <= 4; d++) {
        int sh[16][2], ns = get_manhattan_shifts_full(L, d, sh);
        counts_out[d - 1] = ns;
        if (ns == 0) ok = 0;
        for (int i = 0; i < ns; i++) {
            int found = 0;
            for (int j = 0; j < ns; j++) {
                if ((sh[i][0] + sh[j][0] + 4*L) % L == 0 && (sh[i][1] + sh[j][1] + 4*L) % L == 0) found = 1;
                if (i != j && (sh[i][0] - sh[j][0] + 4*L) % L == 0 && (sh[i][1] - sh[j][1] + 4*L) % L == 0) ok = 0;
            }
            if (!found) ok = 0;
        }
    }
    *ok_out = ok;
}

/*
 * Per-plane connected 2-plaquette covariances (ZERO anisotropy floor!):
 * cov_out[16] += [
 *   pf_sp, pf_tm, var_sp, var_tm,                   (0..3)
 *   cov_sp_d1..d4,                                  (4..7)
 *   cov_tm_d1..d4,                                  (8..11)
 *   cov_pooled_raw_d1..d4                           (12..15)  <-- for direct Wave 59 comparison!
 * ]
 */
static void measure_per_plane_cov(const box_t *B, int grp, const G4 *U, double *P_tau, double cov_out[16]) {
    int N = B->N;
    double sum_sp = 0.0, sum_tm = 0.0, sum2_sp = 0.0, sum2_tm = 0.0;
    for (int s = 0; s < N; s++) {
        for (int pk = 0; pk < 6; pk++) {
            int mu = PL_AX[pk][0], nu = PL_AX[pk][1];
            int sm = B->nbr_p[4*s + mu], sn = B->nbr_p[4*s + nu];
            G4 w = g_mul(grp, g_mul(grp, U[4*s+mu], U[4*sm+nu]),
                              g_mul(grp, g_inv(grp, U[4*sn+mu]), g_inv(grp, U[4*s+nu])));
            double t = w.w;
            P_tau[s * 6 + pk] = t;
            if (mu == 0) { sum_tm += t; sum2_tm += t * t; }
            else         { sum_sp += t; sum2_sp += t * t; }
        }
    }
    double inv3N = 1.0 / (3.0 * (double)N);
    double m_sp = sum_sp * inv3N, m_tm = sum_tm * inv3N;
    double m_all = 0.5 * (m_sp + m_tm);
    cov_out[0] += m_sp;
    cov_out[1] += m_tm;
    cov_out[2] += sum2_sp * inv3N - m_sp * m_sp;
    cov_out[3] += sum2_tm * inv3N - m_tm * m_tm;

    for (int d = 1; d <= 4; d++) {
        int sh[16][2], ns = get_manhattan_shifts_full(B->L, d, sh);
        double s_sp = 0.0, s_tm = 0.0, s_raw = 0.0;
        for (int s = 0; s < N; s++) {
            for (int pk = 0; pk < 6; pk++) {
                int is_tm = (PL_AX[pk][0] == 0);
                double t1 = P_tau[s * 6 + pk];
                double c1 = t1 - (is_tm ? m_tm : m_sp);
                int r1 = PL_TR[pk][0], r2 = PL_TR[pk][1];
                for (int k = 0; k < ns; k++) {
                    int s2 = box_shift(B, box_shift(B, s, r1, sh[k][0]), r2, sh[k][1]);
                    double t2 = P_tau[s2 * 6 + pk];
                    double c2 = t2 - (is_tm ? m_tm : m_sp);
                    if (is_tm) s_tm += c1 * c2;
                    else       s_sp += c1 * c2;
                    s_raw += (t1 - m_all) * (t2 - m_all);
                }
            }
        }
        double inv_p = 1.0 / (3.0 * (double)N * (double)ns);
        cov_out[3 + d]  += s_sp * inv_p;
        cov_out[7 + d]  += s_tm * inv_p;
        cov_out[11 + d] += s_raw * (0.5 * inv_p);
    }
}

/*
 * Exact 19-Operator Schwinger-Dyson Accumulator:
 *   0..1:   1x1_sp, 1x1_tm
 *   2..3:   adj_sp, adj_tm
 *   4..5:   rect_sp, rect_tm
 *   6:      Lbent (all)
 *   7:      chair (Petrie)
 *   8:      2x2
 *   9:      j3
 *   10:     1x3
 *   11..14: nl_raw(d=1..4)  [uncentered defect (1 - tau_2) per neighbor: reproduces Wave 59 anisotropy proxy!]
 *   15..18: nl_cent(d=1..4) [PLANE-CENTERED orthogonalized (tau_2 - tau_bar_plane) per neighbor: ZERO anisotropy proxy!]
 */
static inline void add_fund_19(int grp, int op, G4 P, double scale, double G_e[19][3], double D_e[19]) {
    if (grp == 0) {
        G_e[op][0] -= scale * P.x; G_e[op][1] -= scale * P.y; G_e[op][2] -= scale * P.z;
        D_e[op] -= 3.0 * scale * P.w;
    } else {
        G_e[op][0] -= scale * P.x;
        D_e[op] -= scale * P.w;
    }
}
static inline void add_adj_19(int grp, int op, G4 P, double G_e[19][3], double D_e[19]) {
    if (grp == 0) {
        double c = (8.0 / 3.0) * P.w;
        G_e[op][0] -= c * P.x; G_e[op][1] -= c * P.y; G_e[op][2] -= c * P.z;
        D_e[op] -= 8.0 * ((4.0 * P.w * P.w - 1.0) / 3.0);
    } else {
        G_e[op][0] -= 4.0 * P.w * P.x;
        D_e[op] -= 4.0 * (P.w * P.w - P.x * P.x);
    }
}
static inline void add_j3_19(int grp, int op, G4 P, double G_e[19][3], double D_e[19]) {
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

static void accumulate_sd19_snapshot(
    const box_t *B, int grp, const G4 *U, const double *P_tau,
    double tau_bar_sp, double tau_bar_tm,
    double G_out[361], double v_out[19]
) {
    int dof = (grp == 0) ? 3 : 1;
    double loc_G[19][19], loc_v[19];
    memset(loc_G, 0, sizeof(loc_G)); memset(loc_v, 0, sizeof(loc_v));

    int sh[4][16][2], ns[4];
    for (int d = 1; d <= 4; d++) ns[d - 1] = get_manhattan_shifts_full(B->L, d, sh[d - 1]);

    for (int s = 0; s < B->N; s++) {
        for (int mu = 0; mu < 4; mu++) {
            double G_e[19][3], D_e[19];
            memset(G_e, 0, sizeof(G_e)); memset(D_e, 0, sizeof(D_e));

            for (int nu = 0; nu < 4; nu++) {
                if (nu == mu) continue;
                int is_tm = (mu == 0 || nu == 0) ? 1 : 0;
                int op_p = is_tm ? 1 : 0, op_a = is_tm ? 3 : 2, op_r = is_tm ? 5 : 4;
                int pk = plane_id(mu, nu);
                int r1 = PL_TR[pk][0], r2 = PL_TR[pk][1];
                double tbar = is_tm ? tau_bar_tm : tau_bar_sp;

                for (int sg = -1; sg <= 1; sg += 2) {
                    {
                        int d[4] = {mu, nu, mu, nu}, sn[4] = {+1, sg, -1, -sg};
                        G4 P = eval_path_step(B, grp, U, s, 4, d, sn, NULL);
                        add_fund_19(grp, op_p, P, 1.0, G_e, D_e);
                        add_adj_19(grp, op_a, P, G_e, D_e);
                        add_j3_19(grp, 9, P, G_e, D_e);

                        int s_pl = (sg > 0) ? s : B->nbr_m[4*s + nu];
                        for (int dist = 0; dist < 4; dist++) {
                            double sum_raw = 0.0, sum_cent = 0.0;
                            int nsd = ns[dist];
                            for (int k = 0; k < nsd; k++) {
                                int s2 = box_shift(B, box_shift(B, s_pl, r1, sh[dist][k][0]), r2, sh[dist][k][1]);
                                double t2 = P_tau[s2 * 6 + pk];
                                sum_raw  += (1.0 - t2);
                                sum_cent += (t2 - tbar);
                            }
                            /* Exact per-pair normalization (every pair has weight 1, matching 1x1, rect, Lbent!) */
                            add_fund_19(grp, 11 + dist, P, -sum_raw, G_e, D_e);
                            add_fund_19(grp, 15 + dist, P, +sum_cent, G_e, D_e);
                        }
                    }
                    {
                        int d1[6]={mu,mu,nu,mu,mu,nu}, s1[6]={+1,+1,sg,-1,-1,-sg};
                        int d2[6]={mu,nu,mu,mu,nu,mu}, s2[6]={+1,sg,-1,-1,-sg,+1};
                        int d3[6]={mu,nu,nu,mu,nu,nu}, s3[6]={+1,sg,sg,-1,-sg,-sg};
                        add_fund_19(grp, op_r, eval_path_step(B, grp, U, s, 6, d1, s1, NULL), 1.0, G_e, D_e);
                        add_fund_19(grp, op_r, eval_path_step(B, grp, U, s, 6, d2, s2, NULL), 1.0, G_e, D_e);
                        add_fund_19(grp, op_r, eval_path_step(B, grp, U, s, 6, d3, s3, NULL), 1.0, G_e, D_e);
                    }
                    {
                        int d1[8]={mu,mu,nu,nu,mu,mu,nu,nu}, s1[8]={+1,+1,sg,sg,-1,-1,-sg,-sg};
                        int d2[8]={mu,nu,nu,mu,mu,nu,nu,mu}, s2[8]={+1,sg,sg,-1,-1,-sg,-sg,+1};
                        add_fund_19(grp, 8, eval_path_step(B, grp, U, s, 8, d1, s1, NULL), 1.0, G_e, D_e);
                        add_fund_19(grp, 8, eval_path_step(B, grp, U, s, 8, d2, s2, NULL), 1.0, G_e, D_e);
                    }
                    {
                        int d1[8]={mu,mu,mu,nu,mu,mu,mu,nu}, s1[8]={+1,+1,+1,sg,-1,-1,-1,-sg};
                        int d2[8]={mu,mu,nu,mu,mu,mu,nu,mu}, s2[8]={+1,+1,sg,-1,-1,-1,-sg,+1};
                        int d3[8]={mu,nu,mu,mu,mu,nu,mu,mu}, s3[8]={+1,sg,-1,-1,-1,-sg,+1,+1};
                        int d4[8]={mu,nu,nu,nu,mu,nu,nu,nu}, s4[8]={+1,sg,sg,sg,-1,-sg,-sg,-sg};
                        add_fund_19(grp, 10, eval_path_step(B, grp, U, s, 8, d1, s1, NULL), 1.0, G_e, D_e);
                        add_fund_19(grp, 10, eval_path_step(B, grp, U, s, 8, d2, s2, NULL), 1.0, G_e, D_e);
                        add_fund_19(grp, 10, eval_path_step(B, grp, U, s, 8, d3, s3, NULL), 1.0, G_e, D_e);
                        add_fund_19(grp, 10, eval_path_step(B, grp, U, s, 8, d4, s4, NULL), 1.0, G_e, D_e);
                    }
                }
            }
            for (int nu1 = 0; nu1 < 4; nu1++) {
                if (nu1 == mu) continue;
                for (int nu2 = 0; nu2 < 4; nu2++) {
                    if (nu2 == mu || nu2 == nu1) continue;
                    for (int s1 = -1; s1 <= 1; s1 += 2)
                     for (int s2 = -1; s2 <= 1; s2 += 2) {
                         int da[6]={mu,nu1,nu2,mu,nu2,nu1}, sa[6]={+1,s1,s2,-1,-s2,-s1};
                         int db[6]={mu,nu2,nu1,nu2,mu,nu1}, sb[6]={+1,s2,s1,-s2,-1,-s1};
                         int dc[6]={mu,nu1,mu,nu2,nu1,nu2}, sc[6]={+1,s1,-1,s2,-s1,-s2};
                         int dh[6]={mu,nu1,nu2,mu,nu1,nu2}, shh[6]={+1,s1,s2,-1,-s1,-s2};
                         add_fund_19(grp, 6, eval_path_step(B, grp, U, s, 6, da, sa, NULL), 1.0, G_e, D_e);
                         add_fund_19(grp, 6, eval_path_step(B, grp, U, s, 6, db, sb, NULL), 1.0, G_e, D_e);
                         add_fund_19(grp, 6, eval_path_step(B, grp, U, s, 6, dc, sc, NULL), 1.0, G_e, D_e);
                         add_fund_19(grp, 7, eval_path_step(B, grp, U, s, 6, dh, shh, NULL), 1.0, G_e, D_e);
                     }
                }
            }
            for (int a = 0; a < 19; a++) {
                loc_v[a] += -D_e[a];
                for (int b = a; b < 19; b++) {
                    double dot = 0.0;
                    for (int c = 0; c < dof; c++) dot += G_e[a][c] * G_e[b][c];
                    loc_G[a][b] += dot;
                }
            }
        }
    }
    double inv_E = 1.0 / (double)B->E;
    for (int a = 0; a < 19; a++) {
        v_out[a] += loc_v[a] * inv_E;
        for (int b = a; b < 19; b++) {
            double val = loc_G[a][b] * inv_E;
            G_out[a * 19 + b] += val;
            if (b != a) G_out[b * 19 + a] += val;
        }
    }
}

/* Bare Wilson 8^4 SD19 self-test */
void run_sd19_bare_test(int grp, int L, double b, uint64_t seed, int n_therm, int n_meas, int n_sep,
                        double G_out[361], double v_out[19], double cov_out[16]) {
    box_t B; box_init(&B, L);
    rng_t rng; rng_seed(&rng, seed);
    G4 *U = (G4 *)malloc((size_t)B.E * sizeof(G4));
    double *P_tau = (double *)malloc((size_t)(6 * B.N) * sizeof(double));
    for (int e = 0; e < B.E; e++) U[e] = (grp == 0) ? g_sample_haar(grp, &rng) : g_id();
    memset(G_out, 0, 361*sizeof(double)); memset(v_out, 0, 19*sizeof(double)); memset(cov_out, 0, 16*sizeof(double));

    for (int sw = 0; sw < n_therm; sw++) {
        box_sweep(&B, grp, b, U, &rng, 0);
        if (grp == 0 || grp == 1) box_sweep(&B, grp, b, U, &rng, 1);
    }
    /* Quick pass to measure exact tau_bar_sp, tau_bar_tm */
    double pre[16] = {0};
    measure_per_plane_cov(&B, grp, U, P_tau, pre);
    double tbar_sp = pre[0], tbar_tm = pre[1];

    for (int im = 0; im < n_meas; im++) {
        for (int k = 0; k < n_sep; k++) {
            box_sweep(&B, grp, b, U, &rng, 0);
            if (grp == 0 || grp == 1) box_sweep(&B, grp, b, U, &rng, 1);
        }
        measure_per_plane_cov(&B, grp, U, P_tau, cov_out);
        accumulate_sd19_snapshot(&B, grp, U, P_tau, tbar_sp, tbar_tm, G_out, v_out);
    }
    double inv = 1.0 / (double)n_meas;
    for (int i = 0; i < 361; i++) G_out[i] *= inv;
    for (int i = 0; i < 19; i++) v_out[i] *= inv;
    for (int i = 0; i < 16; i++) cov_out[i] *= inv;
    free(U); free(P_tau); box_free(&B);
}


/* ==================== Exact Large-Field Defect Density Helper ==================== */
static void measure_lf_basic(const box_t *B, int grp, const G4 *U, double lf_out[6]) {
    /* [0]: pf_sp, [1]: pf_tm, [2]: P(>0.10), [3]: P(>0.25), [4]: P(>0.50), [5]: P(>1.00) */
    int N = B->N;
    double pf_sp=0, pf_tm=0, c10=0, c25=0, c50=0, c100=0;
    for (int s = 0; s < N; s++) {
        for (int pk = 0; pk < 6; pk++) {
            int mu = PL_AX[pk][0], nu = PL_AX[pk][1];
            int sm = B->nbr_p[4*s + mu], sn = B->nbr_p[4*s + nu];
            G4 w = g_mul(grp, g_mul(grp, U[4*s+mu], U[4*sm+nu]),
                              g_mul(grp, g_inv(grp, U[4*sn+mu]), g_inv(grp, U[4*s+nu])));
            double df = 1.0 - w.w;
            if (mu == 0) pf_tm += w.w; else pf_sp += w.w;
            if (df > 0.10) c10 += 1.0;
            if (df > 0.25) c25 += 1.0;
            if (df > 0.50) c50 += 1.0;
            if (df > 1.00) c100 += 1.0;
        }
    }
    double inv3N = 1.0 / (3.0*(double)N), inv6N = 1.0 / (6.0*(double)N);
    lf_out[0] += pf_sp * inv3N; lf_out[1] += pf_tm * inv3N;
    lf_out[2] += c10 * inv6N;   lf_out[3] += c25 * inv6N;
    lf_out[4] += c50 * inv6N;   lf_out[5] += c100 * inv6N;
}

/* ==================== Exact 8-Coupling Local Effective Action Independence-MH + Multi-Hit Simulator ====================
 * beta8 = [b1x1_sp, b1x1_tm, badj_sp, badj_tm, brect_sp, brect_tm, bLbent, b_d1]
 * Action normalization matches accumulate_sd19_snapshot 1-to-1 (verified by ST2_SD_SELF_RECOVERY!):
 *   - 1x1_sp / 1x1_tm: tau(P)
 *   - adj_sp / adj_tm: SU(2) (4*tau^2 - 1)/3; U(1) (2*tau^2 - 1)
 *   - rect_sp / rect_tm: tau(R) across all 18 1x2 rectangles touching link e
 *   - Lbent: tau(L) across all 72 L-bent hexagons touching link e
 *   - d1: (1/2) * b_d1 * sum_{p} sum_{k=1..4} (tau(P_p) - tbar) * (tau(P_{p+k}) - tbar)
 *     (derivative wrt link e in P_p gives +b_d1 * sum_{k=1..4} (tau(P_{p+k}) - tbar) * nabla_e tau(P_p)!)
 */
static inline double g_dot4(int grp, G4 a, G4 b) {
    (void)grp;
    return a.w*b.w + a.x*b.x + a.y*b.y + a.z*b.z;
}

/* Evaluate tail holonomy R_tail from step 1..len-1 (skipping step 0 which is (mu, +1) from s to s_m),
   then return staple S = R_tail^{-1} so that tau(U_e * R_tail) == g_dot4(grp, U_e, S)! */
static inline G4 eval_staple_tail(const box_t *B, int grp, const G4 *U, int s_m, int tail_len, const int *dirs, const int *sgns) {
    G4 R = eval_path_step(B, grp, U, s_m, tail_len, dirs, sgns, NULL);
    return g_inv(grp, R);
}

static void init_ptau_cache(const box_t *B, int grp, const G4 *U, double *P_tau) {
    for (int s = 0; s < B->N; s++) {
        for (int pk = 0; pk < 6; pk++) {
            int mu = PL_AX[pk][0], nu = PL_AX[pk][1];
            int sm = B->nbr_p[4*s + mu], sn = B->nbr_p[4*s + nu];
            G4 w = g_mul(grp, g_mul(grp, U[4*s+mu], U[4*sm+nu]),
                              g_mul(grp, g_inv(grp, U[4*sn+mu]), g_inv(grp, U[4*s+nu])));
            P_tau[s*6 + pk] = w.w;
        }
    }
}

static void sweep_eff8_action(
    const box_t *B, int grp, const double beta8[8], double tbar_sp, double tbar_tm,
    G4 *U, double *P_tau, rng_t *rng, double *mh_acc_sum, int *mh_cnt
) {
    int sh1[16][2], ns1 = get_manhattan_shifts_full(B->L, 1, sh1);
    int use_d1 = (fabs(beta8[7]) > 1e-12);
    int use_rect = (fabs(beta8[4]) > 1e-12 || fabs(beta8[5]) > 1e-12);
    int use_lb = (fabs(beta8[6]) > 1e-12);

    for (int s = 0; s < B->N; s++) {
        for (int mu = 0; mu < 4; mu++) {
            int sm = B->nbr_p[4*s + mu];
            G4 Sig_lin = {0, 0, 0, 0};
            G4 S_pl[6];
            double b_adj_pl[6];
            int pl_slot[6]; /* s_pl*6 + pk for fast P_tau cache update */
            int n_pl = 0;

            for (int nu = 0; nu < 4; nu++) {
                if (nu == mu) continue;
                int is_tm = (mu == 0 || nu == 0) ? 1 : 0;
                double bp = is_tm ? beta8[1] : beta8[0];
                double ba = is_tm ? beta8[3] : beta8[2];
                double br = is_tm ? beta8[5] : beta8[4];
                double tb = is_tm ? tbar_tm : tbar_sp;
                int pk = plane_id(mu, nu);
                int r1 = PL_TR[pk][0], r2 = PL_TR[pk][1];

                for (int sg = -1; sg <= 1; sg += 2) {
                    /* 1x1 plaquette staple */
                    int dt[3] = {nu, mu, nu}, st[3] = {sg, -1, -sg};
                    G4 Sp = eval_staple_tail(B, grp, U, sm, 3, dt, st);
                    S_pl[n_pl] = Sp;
                    b_adj_pl[n_pl] = ba;
                    int s_pl = (sg > 0) ? s : B->nbr_m[4*s + nu];
                    pl_slot[n_pl] = s_pl * 6 + pk;
                    n_pl++;

                    double w_eff = bp;
                    if (use_d1) {
                        double sd1 = 0.0;
                        for (int k = 0; k < ns1; k++) {
                            int s2 = box_shift(B, box_shift(B, s_pl, r1, sh1[k][0]), r2, sh1[k][1]);
                            sd1 += (P_tau[s2 * 6 + pk] - tb);
                        }
                        w_eff += beta8[7] * sd1;
                    }
                    Sig_lin.w += w_eff * Sp.w; Sig_lin.x += w_eff * Sp.x;
                    Sig_lin.y += w_eff * Sp.y; Sig_lin.z += w_eff * Sp.z;

                    /* 1x2 rectangle staples (3 per (nu, sg) = 18/link, matching accumulate_sd19_snapshot!) */
                    if (use_rect && fabs(br) > 1e-12) {
                        int d1[5]={mu,nu,mu,mu,nu}, s1[5]={+1,sg,-1,-1,-sg};
                        int d2[5]={nu,mu,mu,nu,mu}, s2[5]={sg,-1,-1,-sg,+1};
                        int d3[5]={nu,nu,mu,nu,nu}, s3[5]={sg,sg,-1,-sg,-sg};
                        G4 R1 = eval_staple_tail(B, grp, U, sm, 5, d1, s1);
                        G4 R2 = eval_staple_tail(B, grp, U, sm, 5, d2, s2);
                        G4 R3 = eval_staple_tail(B, grp, U, sm, 5, d3, s3);
                        Sig_lin.w += br*(R1.w+R2.w+R3.w); Sig_lin.x += br*(R1.x+R2.x+R3.x);
                        Sig_lin.y += br*(R1.y+R2.y+R3.y); Sig_lin.z += br*(R1.z+R2.z+R3.z);
                    }
                }
            }

            /* L-bent staples (72/link, matching accumulate_sd19_snapshot 1-to-1!) */
            if (use_lb) {
                double bl = beta8[6];
                for (int nu1 = 0; nu1 < 4; nu1++) {
                    if (nu1 == mu) continue;
                    for (int nu2 = 0; nu2 < 4; nu2++) {
                        if (nu2 == mu || nu2 == nu1) continue;
                        for (int s1 = -1; s1 <= 1; s1 += 2) {
                            for (int s2 = -1; s2 <= 1; s2 += 2) {
                                int da[5]={nu1,nu2,mu,nu2,nu1}, sa[5]={s1,s2,-1,-s2,-s1};
                                int db[5]={nu2,nu1,nu2,mu,nu1}, sb[5]={s2,s1,-s2,-1,-s1};
                                int dc[5]={nu1,mu,nu2,nu1,nu2}, sc[5]={s1,-1,s2,-s1,-s2};
                                G4 La = eval_staple_tail(B, grp, U, sm, 5, da, sa);
                                G4 Lb = eval_staple_tail(B, grp, U, sm, 5, db, sb);
                                G4 Lc = eval_staple_tail(B, grp, U, sm, 5, dc, sc);
                                Sig_lin.w += bl*(La.w+Lb.w+Lc.w); Sig_lin.x += bl*(La.x+Lb.x+Lc.x);
                                Sig_lin.y += bl*(La.y+Lb.y+Lc.y); Sig_lin.z += bl*(La.z+Lb.z+Lc.z);
                            }
                        }
                    }
                }
            }

            /* Linearized adjoint field for optimal independence-MH proposal (depends ONLY on staples!) */
            G4 H_prop = Sig_lin;
            for (int a = 0; a < 6; a++) {
                double tb = (a < 2 && mu == 0) ? tbar_tm : tbar_sp; /* approximate mean tau for proposal only! */
                double lin_a = (grp == 0) ? ((8.0/3.0) * tb * b_adj_pl[a]) : (4.0 * tb * b_adj_pl[a]);
                H_prop.w += lin_a * S_pl[a].w; H_prop.x += lin_a * S_pl[a].x;
                H_prop.y += lin_a * S_pl[a].y; H_prop.z += lin_a * S_pl[a].z;
            }

            /* 3 independence-MH hits using H_prop (exact detailed balance for SU(2), U(1), AND TRUE O(2)!) */
            G4 u_cur = U[4*s + mu];
            double S_cur = g_dot4(grp, u_cur, Sig_lin);
            double Q_cur = g_dot4(grp, u_cur, H_prop);
            double t_cur[6];
            for (int a = 0; a < 6; a++) {
                double t = g_dot4(grp, u_cur, S_pl[a]);
                t_cur[a] = t;
                double ca;
                if (grp == 0) ca = (4.0*t*t - 1.0)/3.0;
                else if (grp == 1) ca = 2.0*t*t - 1.0;
                else ca = chi_adj(2, g_mul(2, u_cur, g_inv(2, S_pl[a])));
                S_cur += b_adj_pl[a] * ca;
            }
            for (int hit = 0; hit < 3; hit++) {
                G4 u_new = g_sample_hb(grp, rng, H_prop);
                double S_new = g_dot4(grp, u_new, Sig_lin);
                double Q_new = g_dot4(grp, u_new, H_prop);
                double t_new[6];
                for (int a = 0; a < 6; a++) {
                    double t = g_dot4(grp, u_new, S_pl[a]);
                    t_new[a] = t;
                    double ca;
                    if (grp == 0) ca = (4.0*t*t - 1.0)/3.0;
                    else if (grp == 1) ca = 2.0*t*t - 1.0;
                    else ca = chi_adj(2, g_mul(2, u_new, g_inv(2, S_pl[a])));
                    S_new += b_adj_pl[a] * ca;
                }
                double dlog = (S_new - S_cur) - (Q_new - Q_cur);
                (*mh_cnt)++;
                if (dlog >= 0.0 || rng_uniform(rng) < exp(dlog)) {
                    u_cur = u_new; S_cur = S_new; Q_cur = Q_new;
                    for (int a = 0; a < 6; a++) t_cur[a] = t_new[a];
                    (*mh_acc_sum) += 1.0;
                }
            }
            U[4*s + mu] = u_cur;
            if (use_d1) {
                for (int a = 0; a < 6; a++) P_tau[pl_slot[a]] = t_cur[a];
            }
        }
    }
}

/* ==================== Self-Test: Synthetic 8-Coupling SD Recovery on L^4 ==================== */
void run_wave62_st2_recovery(
    int grp, int L, const double beta8[8], double tbar_sp, double tbar_tm,
    uint64_t seed, int n_therm, int n_meas, int n_sep,
    double G_out[361], double v_out[19], double *mh_acc_out
) {
    box_t B; box_init(&B, L);
    rng_t rng; rng_seed(&rng, seed);
    G4 *U = (G4*)malloc((size_t)B.E * sizeof(G4));
    double *P_tau = (double*)malloc((size_t)(6 * B.N) * sizeof(double));
    for (int e = 0; e < B.E; e++) U[e] = g_id();
    init_ptau_cache(&B, grp, U, P_tau);

    double mh_a = 0.0; int mh_c = 0;
    for (int sw = 0; sw < n_therm; sw++)
        sweep_eff8_action(&B, grp, beta8, tbar_sp, tbar_tm, U, P_tau, &rng, &mh_a, &mh_c);
    mh_a = 0.0; mh_c = 0;

    memset(G_out, 0, 361*sizeof(double)); memset(v_out, 0, 19*sizeof(double));
    for (int im = 0; im < n_meas; im++) {
        for (int k = 0; k < n_sep; k++)
            sweep_eff8_action(&B, grp, beta8, tbar_sp, tbar_tm, U, P_tau, &rng, &mh_a, &mh_c);
        init_ptau_cache(&B, grp, U, P_tau);
        accumulate_sd19_snapshot(&B, grp, U, P_tau, tbar_sp, tbar_tm, G_out, v_out);
    }
    double inv = 1.0 / (double)n_meas;
    for (int i = 0; i < 361; i++) G_out[i] *= inv;
    for (int i = 0; i < 19; i++) v_out[i] *= inv;
    *mh_acc_out = (mh_c > 0) ? (mh_a / (double)mh_c) : 1.0;
    free(U); free(P_tau); box_free(&B);
}

/* ==================== Exp 2A: Ground-Truth 16^4 -> 8^4 -> 4^4 Chain ==================== */
void run_wave61_exp2_truth_chain(
    int grp, double b, uint64_t seed, int n_therm, int n_meas, int n_sep,
    double tb1_sp, double tb1_tm, double tb2_sp, double tb2_tm,
    double *G_out,     /* 2 * 361: j1 (8^4) and j2 (4^4) */
    double *v_out,     /* 2 * 19 */
    double *lf_out,    /* 2 * 6: j1 and j2 large-field */
    double *diag_out   /* 2 * 8: step1 (16->8) and step2 (8->4) pin/det/crs */
) {
    box_t B16, B8, B4;
    box_init(&B16, 16); box_init(&B8, 8); box_init(&B4, 4);
    rng_t rng; rng_seed(&rng, seed);
    G4 *U16 = (G4*)malloc((size_t)B16.E*sizeof(G4));
    G4 *U8  = (G4*)malloc((size_t)B8.E*sizeof(G4));
    G4 *U4  = (G4*)malloc((size_t)B4.E*sizeof(G4));
    double *P8 = (double*)malloc((size_t)(6*B8.N)*sizeof(double));
    double *P4 = (double*)malloc((size_t)(6*B4.N)*sizeof(double));

    for (int e = 0; e < B16.E; e++) U16[e] = (grp == 0) ? g_sample_haar(grp, &rng) : g_id();
    for (int sw = 0; sw < n_therm; sw++) {
        box_sweep(&B16, grp, b, U16, &rng, 0);
        if (grp == 0 || grp == 1) { box_sweep(&B16, grp, b, U16, &rng, 1); box_sweep(&B16, grp, b, U16, &rng, 1); }
    }
    memset(G_out, 0, 2*361*sizeof(double)); memset(v_out, 0, 2*19*sizeof(double));
    memset(lf_out, 0, 2*6*sizeof(double));  memset(diag_out, 0, 2*8*sizeof(double));
    double kp_sp = 12.0 * b, kp_tm = (16.0 / 3.0) * b;

    for (int im = 0; im < n_meas; im++) {
        for (int k = 0; k < n_sep; k++) {
            box_sweep(&B16, grp, b, U16, &rng, 0);
            if (grp == 0 || grp == 1) { box_sweep(&B16, grp, b, U16, &rng, 1); box_sweep(&B16, grp, b, U16, &rng, 1); }
        }
        block_sym27_with_diag(&B16, &B8, grp, kp_sp, kp_tm, U16, U8, &rng, diag_out + 0);
        init_ptau_cache(&B8, grp, U8, P8);
        measure_lf_basic(&B8, grp, U8, lf_out + 0);
        accumulate_sd19_snapshot(&B8, grp, U8, P8, tb1_sp, tb1_tm, G_out + 0, v_out + 0);

        block_sym27_with_diag(&B8, &B4, grp, kp_sp, kp_tm, U8, U4, &rng, diag_out + 8);
        init_ptau_cache(&B4, grp, U4, P4);
        measure_lf_basic(&B4, grp, U4, lf_out + 6);
        accumulate_sd19_snapshot(&B4, grp, U4, P4, tb2_sp, tb2_tm, G_out + 361, v_out + 19);
    }
    double inv = 1.0 / (double)n_meas;
    for (int i=0;i<2*361;i++) G_out[i]*=inv;
    for (int i=0;i<2*19;i++)  v_out[i]*=inv;
    for (int i=0;i<2*6;i++)   lf_out[i]*=inv;
    for (int i=0;i<2*8;i++)   diag_out[i]*=inv;
    free(U16); free(U8); free(U4); free(P8); free(P4);
    box_free(&B16); box_free(&B8); box_free(&B4);
}

/* ==================== Exp 2B/2C: Independent Local S_eff^(1) (8^4 -> 4^4) Markovian Closure Chain ==================== */
void run_wave61_exp2_local_chain(
    int grp, double b_pin_ref, const double beta8[8],
    double tb1_sp, double tb1_tm, double tb2_sp, double tb2_tm,
    uint64_t seed, int n_therm, int n_meas, int n_sep,
    double *G_out,     /* 2 * 361: j1 (8^4 check) and j2 (4^4 blocked!) */
    double *v_out,     /* 2 * 19 */
    double *lf_out,    /* 2 * 6: j1 and j2 large-field */
    double *diag_out,  /* 8: step2 (8->4) pin/det/crs */
    double *mh_acc_out
) {
    box_t B8, B4;
    box_init(&B8, 8); box_init(&B4, 4);
    rng_t rng; rng_seed(&rng, seed);
    G4 *U8 = (G4*)malloc((size_t)B8.E*sizeof(G4));
    G4 *U4 = (G4*)malloc((size_t)B4.E*sizeof(G4));
    double *P8 = (double*)malloc((size_t)(6*B8.N)*sizeof(double));
    double *P4 = (double*)malloc((size_t)(6*B4.N)*sizeof(double));

    for (int e = 0; e < B8.E; e++) U8[e] = g_id();
    init_ptau_cache(&B8, grp, U8, P8);

    double mh_a = 0.0; int mh_c = 0;
    for (int sw = 0; sw < n_therm; sw++)
        sweep_eff8_action(&B8, grp, beta8, tb1_sp, tb1_tm, U8, P8, &rng, &mh_a, &mh_c);
    mh_a = 0.0; mh_c = 0;

    memset(G_out, 0, 2*361*sizeof(double)); memset(v_out, 0, 2*19*sizeof(double));
    memset(lf_out, 0, 2*6*sizeof(double));  memset(diag_out, 0, 8*sizeof(double));
    double kp_sp = 12.0 * b_pin_ref, kp_tm = (16.0 / 3.0) * b_pin_ref;

    for (int im = 0; im < n_meas; im++) {
        for (int k = 0; k < n_sep; k++)
            sweep_eff8_action(&B8, grp, beta8, tb1_sp, tb1_tm, U8, P8, &rng, &mh_a, &mh_c);
        init_ptau_cache(&B8, grp, U8, P8);
        measure_lf_basic(&B8, grp, U8, lf_out + 0);
        accumulate_sd19_snapshot(&B8, grp, U8, P8, tb1_sp, tb1_tm, G_out + 0, v_out + 0);

        block_sym27_with_diag(&B8, &B4, grp, kp_sp, kp_tm, U8, U4, &rng, diag_out);
        init_ptau_cache(&B4, grp, U4, P4);
        measure_lf_basic(&B4, grp, U4, lf_out + 6);
        accumulate_sd19_snapshot(&B4, grp, U4, P4, tb2_sp, tb2_tm, G_out + 361, v_out + 19);
    }
    double inv = 1.0 / (double)n_meas;
    for (int i=0;i<2*361;i++) G_out[i]*=inv;
    for (int i=0;i<2*19;i++)  v_out[i]*=inv;
    for (int i=0;i<2*6;i++)   lf_out[i]*=inv;
    for (int i=0;i<8;i++)     diag_out[i]*=inv;
    *mh_acc_out = (mh_c > 0) ? (mh_a / (double)mh_c) : 1.0;
    free(U8); free(U4); free(P8); free(P4);
    box_free(&B8); box_free(&B4);
}

/* ==================== Wave 62: Autonomous 1-Step Markovian RG Chain (8^4 -> 4^4) ==================== */
static double measure_neg_det_frac(const box_t *B, int grp, const G4 *U) {
    if (grp != 2) return 0.0;
    int neg = 0;
    for (int e = 0; e < B->E; e++) {
        if (U[e].y*U[e].y + U[e].z*U[e].z > 0.5) neg++;
    }
    return (double)neg / (double)B->E;
}

void run_wave62_rg_step_chain(
    int grp, const double beta8[8],
    double tb_in_sp, double tb_in_tm,
    double kp_sp, double kp_tm,
    int ordered_start, uint64_t seed, int n_therm, int n_meas, int n_sep,
    double *G_out,      /* 2 * 361: [0]=8^4 input, [1]=4^4 blocked output */
    double *v_out,      /* 2 * 19 */
    double *lf_out,     /* 2 * 6 */
    double *diag_out,   /* 8: blocking pin/det/crs */
    double *meta_out    /* 6: [0]=mh_acc, [1]=tb_out_sp, [2]=tb_out_tm, [3]=neg_det_in, [4]=neg_det_out, [5]=is_wilson */
) {
    box_t B8, B4;
    box_init(&B8, 8); box_init(&B4, 4);
    rng_t rng; rng_seed(&rng, seed);
    G4 *U8 = (G4*)malloc((size_t)B8.E*sizeof(G4));
    G4 *U4 = (G4*)malloc((size_t)B4.E*sizeof(G4));
    double *P8 = (double*)malloc((size_t)(6*B8.N)*sizeof(double));
    double *P4 = (double*)malloc((size_t)(6*B4.N)*sizeof(double));

    for (int e = 0; e < B8.E; e++) U8[e] = ordered_start ? g_id() : g_sample_haar(grp, &rng);
    init_ptau_cache(&B8, grp, U8, P8);

    int is_wilson = (fabs(beta8[0] - beta8[1]) < 1e-12);
    for (int i = 2; i < 8; i++) if (fabs(beta8[i]) > 1e-12) is_wilson = 0;

    double mh_a = 0.0; int mh_c = 0;
    for (int sw = 0; sw < n_therm; sw++) {
        if (is_wilson) {
            box_sweep(&B8, grp, beta8[0], U8, &rng, 0);
            if (grp == 0 || grp == 1) { box_sweep(&B8, grp, beta8[0], U8, &rng, 1); box_sweep(&B8, grp, beta8[0], U8, &rng, 1); }
        } else {
            sweep_eff8_action(&B8, grp, beta8, tb_in_sp, tb_in_tm, U8, P8, &rng, &mh_a, &mh_c);
        }
    }
    mh_a = 0.0; mh_c = 0;

    /* 5 quick warmup blocks to auto-measure exact tb_out_sp, tb_out_tm for 4^4 nl_cent(d=1) centering! */
    double pre_lf[6] = {0}, pre_dg[8] = {0};
    for (int w = 0; w < 5; w++) {
        if (is_wilson) {
            box_sweep(&B8, grp, beta8[0], U8, &rng, 0);
        } else {
            sweep_eff8_action(&B8, grp, beta8, tb_in_sp, tb_in_tm, U8, P8, &rng, &mh_a, &mh_c);
        }
        block_sym27_with_diag(&B8, &B4, grp, kp_sp, kp_tm, U8, U4, &rng, pre_dg);
        measure_lf_basic(&B4, grp, U4, pre_lf);
    }
    double tb_out_sp = pre_lf[0] / 5.0, tb_out_tm = pre_lf[1] / 5.0;
    mh_a = 0.0; mh_c = 0;

    memset(G_out, 0, 2*361*sizeof(double)); memset(v_out, 0, 2*19*sizeof(double));
    memset(lf_out, 0, 2*6*sizeof(double));  memset(diag_out, 0, 8*sizeof(double));
    double nd_in = 0.0, nd_out = 0.0;

    for (int im = 0; im < n_meas; im++) {
        for (int k = 0; k < n_sep; k++) {
            if (is_wilson) {
                box_sweep(&B8, grp, beta8[0], U8, &rng, 0);
                if (grp == 0 || grp == 1) { box_sweep(&B8, grp, beta8[0], U8, &rng, 1); box_sweep(&B8, grp, beta8[0], U8, &rng, 1); }
            } else {
                sweep_eff8_action(&B8, grp, beta8, tb_in_sp, tb_in_tm, U8, P8, &rng, &mh_a, &mh_c);
            }
        }
        init_ptau_cache(&B8, grp, U8, P8);
        measure_lf_basic(&B8, grp, U8, lf_out + 0);
        accumulate_sd19_snapshot(&B8, grp, U8, P8, tb_in_sp, tb_in_tm, G_out + 0, v_out + 0);
        nd_in += measure_neg_det_frac(&B8, grp, U8);

        block_sym27_with_diag(&B8, &B4, grp, kp_sp, kp_tm, U8, U4, &rng, diag_out);
        init_ptau_cache(&B4, grp, U4, P4);
        measure_lf_basic(&B4, grp, U4, lf_out + 6);
        accumulate_sd19_snapshot(&B4, grp, U4, P4, tb_out_sp, tb_out_tm, G_out + 361, v_out + 19);
        nd_out += measure_neg_det_frac(&B4, grp, U4);
    }
    double inv = 1.0 / (double)n_meas;
    for (int i=0;i<2*361;i++) G_out[i]*=inv;
    for (int i=0;i<2*19;i++)  v_out[i]*=inv;
    for (int i=0;i<2*6;i++)   lf_out[i]*=inv;
    for (int i=0;i<8;i++)     diag_out[i]*=inv;
    meta_out[0] = (mh_c > 0) ? (mh_a / (double)mh_c) : 1.0;
    meta_out[1] = tb_out_sp;
    meta_out[2] = tb_out_tm;
    meta_out[3] = nd_in * inv;
    meta_out[4] = nd_out * inv;
    meta_out[5] = (double)is_wilson;
    free(U8); free(U4); free(P8); free(P4);
    box_free(&B8); box_free(&B4);
}

/* ==================== Wave 63: Exact Non-Abelian Commutator & 79-Path BCH Spread ==================== */
static inline double comm_hs2_half(int grp, G4 a, G4 b) {
    if (grp == 0) {
        double cx = a.y*b.z - a.z*b.y;
        double cy = a.z*b.x - a.x*b.z;
        double cz = a.x*b.y - a.y*b.x;
        return 4.0 * (cx*cx + cy*cy + cz*cz);
    } else if (grp == 1) {
        return 0.0;
    } else {
        /* Exact 2x2 O(2) matrix commutator 0.5 * ||[Ma, Mb]||_F^2 */
        double a00 = a.w + a.y, a01 = -a.x + a.z, a10 = a.x + a.z, a11 = a.w - a.y;
        double b00 = b.w + b.y, b01 = -b.x + b.z, b10 = b.x + b.z, b11 = b.w - b.y;
        double c00 = (a00*b00 + a01*b10) - (b00*a00 + b01*a10);
        double c01 = (a00*b01 + a01*b11) - (b00*a01 + b01*a11);
        double c10 = (a10*b00 + a11*b10) - (b10*a00 + b11*a10);
        double c11 = (a10*b01 + a11*b11) - (b10*a01 + b11*a11);
        return 0.5 * (c00*c00 + c01*c01 + c10*c10 + c11*c11);
    }
}

void test_wave63_comm79_exact(uint64_t seed, double *max_err_out) {
    init_sym79();
    rng_t rng; rng_seed(&rng, seed);
    G4 P[79];
    for (int r = 0; r < 79; r++) P[r] = g_sample_haar(0, &rng);
    /* O(79) formula */
    double s_v2 = 0.0, Q[3][3] = {{0}};
    for (int r = 0; r < 79; r++) {
        double w = SYM79[r].weight;
        double v[3] = {P[r].x, P[r].y, P[r].z};
        s_v2 += w * (v[0]*v[0] + v[1]*v[1] + v[2]*v[2]);
        for (int i=0;i<3;i++) for (int j=0;j<3;j++) Q[i][j] += w * v[i] * v[j];
    }
    double trQ2 = 0.0;
    for (int i=0;i<3;i++) for (int j=0;j<3;j++) trQ2 += Q[i][j] * Q[j][i];
    double fast_val = 4.0 * (s_v2 * s_v2 - trQ2);
    /* Brute-force 79x79 */
    double brute = 0.0;
    for (int a = 0; a < 79; a++)
        for (int b = 0; b < 79; b++)
            brute += SYM79[a].weight * SYM79[b].weight * comm_hs2_half(0, P[a], P[b]);
    *max_err_out = fabs(fast_val - brute);
}

void run_wave63_commutator_and_bch_chain(
    int grp, const double beta8[8], double tb_in_sp, double tb_in_tm,
    int ordered_start, uint64_t seed, int n_therm, int n_meas, int n_sep,
    double out_obs[16]
    /* [0]=comm_all, [1]=comm_sp_sp, [2]=comm_sp_tm, [3]=comm_coplanar, [4]=comm_perp,
       [5]=bch_spread_sp, [6]=bch_spread_tm, [7]=comm79_sp, [8]=comm79_tm,
       [9]=pf_sp, [10]=pf_tm, [11]=mh_acc */
) {
    init_sym79();
    box_t B8, B4; box_init(&B8, 8); box_init(&B4, 4);
    rng_t rng; rng_seed(&rng, seed);
    G4 *U8 = (G4*)malloc((size_t)B8.E * sizeof(G4));
    double *P8 = (double*)malloc((size_t)(6 * B8.N) * sizeof(double));
    G4 *W_out = (G4*)malloc((size_t)B4.N * 79 * sizeof(G4));
    int *End_s = (int*)malloc((size_t)B4.N * 79 * sizeof(int));

    for (int e = 0; e < B8.E; e++) U8[e] = ordered_start ? g_id() : g_sample_haar(grp, &rng);
    init_ptau_cache(&B8, grp, U8, P8);

    int is_wilson = (fabs(beta8[0] - beta8[1]) < 1e-12);
    for (int i = 2; i < 8; i++) if (fabs(beta8[i]) > 1e-12) is_wilson = 0;

    double mh_a = 0.0; int mh_c = 0;
    for (int sw = 0; sw < n_therm; sw++) {
        if (is_wilson) {
            box_sweep(&B8, grp, beta8[0], U8, &rng, 0);
            if (grp == 0 || grp == 1) { box_sweep(&B8, grp, beta8[0], U8, &rng, 1); box_sweep(&B8, grp, beta8[0], U8, &rng, 1); }
        } else {
            sweep_eff8_action(&B8, grp, beta8, tb_in_sp, tb_in_tm, U8, P8, &rng, &mh_a, &mh_c);
        }
    }
    mh_a = 0.0; mh_c = 0;
    memset(out_obs, 0, 16 * sizeof(double));

    for (int im = 0; im < n_meas; im++) {
        for (int k = 0; k < n_sep; k++) {
            if (is_wilson) {
                box_sweep(&B8, grp, beta8[0], U8, &rng, 0);
                if (grp == 0 || grp == 1) { box_sweep(&B8, grp, beta8[0], U8, &rng, 1); box_sweep(&B8, grp, beta8[0], U8, &rng, 1); }
            } else {
                sweep_eff8_action(&B8, grp, beta8, tb_in_sp, tb_in_tm, U8, P8, &rng, &mh_a, &mh_c);
            }
        }

        /* 1. Adjacent-plaquette commutator density across all links on 8^4 */
        double c_all=0, c_ss=0, c_st=0, c_cop=0, c_perp=0;
        int n_all=0, n_ss=0, n_st=0, n_cop=0, n_perp=0;
        double pf_s=0, pf_t=0;
        for (int s = 0; s < B8.N; s++) {
            for (int mu = 0; mu < 4; mu++) {
                /* 6 plaquettes based at s sharing link (s, mu) */
                G4 pls[6]; int pl_is_tm[6], pl_nu[6]; int cnt = 0;
                for (int nu = 0; nu < 4; nu++) {
                    if (nu == mu) continue;
                    for (int sg = -1; sg <= 1; sg += 2) {
                        int d[4] = {mu, nu, mu, nu}, sn[4] = {+1, sg, -1, -sg};
                        pls[cnt] = eval_path_step(&B8, grp, U8, s, 4, d, sn, NULL);
                        pl_is_tm[cnt] = (mu == 0 || nu == 0) ? 1 : 0;
                        pl_nu[cnt] = nu;
                        if (sg == +1 && mu < nu) {
                            if (pl_is_tm[cnt]) pf_t += pls[cnt].w; else pf_s += pls[cnt].w;
                        }
                        cnt++;
                    }
                }
                for (int i = 0; i < 6; i++) {
                    for (int j = i + 1; j < 6; j++) {
                        double cv = comm_hs2_half(grp, pls[i], pls[j]);
                        c_all += cv; n_all++;
                        if (!pl_is_tm[i] && !pl_is_tm[j]) { c_ss += cv; n_ss++; }
                        else { c_st += cv; n_st++; }
                        if (pl_nu[i] == pl_nu[j]) { c_cop += cv; n_cop++; }
                        else { c_perp += cv; n_perp++; }
                    }
                }
            }
        }
        out_obs[0] += c_all / (double)n_all;
        out_obs[1] += c_ss  / (double)n_ss;
        out_obs[2] += c_st  / (double)n_st;
        out_obs[3] += c_cop / (double)n_cop;
        out_obs[4] += c_perp/ (double)n_perp;
        out_obs[9]  += pf_s / (3.0 * (double)B8.N);
        out_obs[10] += pf_t / (3.0 * (double)B8.N);

        /* 2. Exact 79-path sym27_plane BCH holonomy spread & pure non-Abelian commutator spread */
        for (int t=0; t<4; t++) for (int x=0; x<4; x++) for (int y=0; y<4; y++) for (int z=0; z<4; z++) {
            int cs = box_site(4, t, x, y, z);
            int x0 = box_site(8, 2*t, 2*x, 2*y, 2*z);
            for (int r = 0; r < 79; r++) {
                int es = x0;
                W_out[cs*79 + r] = eval_path_step(&B8, grp, U8, x0, SYM79[r].len, SYM79[r].dirs, SYM79[r].sgns, &es);
                End_s[cs*79 + r] = es;
            }
        }
        double bch_sp=0, bch_tm=0, c79_sp=0, c79_tm=0;
        for (int cs = 0; cs < B4.N; cs++) {
            for (int mu = 0; mu < 4; mu++) {
                int cs_p = B4.nbr_p[4*cs + mu];
                G4 M = {0,0,0,0}, P_arr[79];
                double s_v2 = 0.0, Q[3][3] = {{0}};
                for (int r = 0; r < 79; r++) {
                    int s1 = End_s[cs*79 + r], s2 = B8.nbr_p[4*s1 + mu];
                    G4 mid = g_mul(grp, U8[4*s1 + mu], U8[4*s2 + mu]);
                    G4 path = g_mul(grp, g_mul(grp, W_out[cs*79 + r], mid), g_inv(grp, W_out[cs_p*79 + r]));
                    P_arr[r] = path;
                    double w = SYM79[r].weight;
                    M.w += w*path.w; M.x += w*path.x; M.y += w*path.y; M.z += w*path.z;
                    if (grp == 0) {
                        double v[3] = {path.x, path.y, path.z};
                        s_v2 += w * (v[0]*v[0] + v[1]*v[1] + v[2]*v[2]);
                        for (int i=0;i<3;i++) for (int j=0;j<3;j++) Q[i][j] += w * v[i] * v[j];
                    }
                }
                double m2 = (grp == 0) ? (M.w*M.w + M.x*M.x + M.y*M.y + M.z*M.z)
                                       : ((grp == 1) ? (M.w*M.w + M.x*M.x) : (M.w*M.w + M.x*M.x + M.y*M.y + M.z*M.z));
                double spr = 1.0 - m2;
                double c79 = 0.0;
                if (grp == 0) {
                    double trQ2 = 0.0;
                    for (int i=0;i<3;i++) for (int j=0;j<3;j++) trQ2 += Q[i][j] * Q[j][i];
                    c79 = 4.0 * (s_v2*s_v2 - trQ2);
                } else if (grp == 2) {
                    /* Nonzero only if any reflection path appears */
                    int has_r = 0;
                    for (int r=0; r<79; r++) if (P_arr[r].y*P_arr[r].y + P_arr[r].z*P_arr[r].z > 0.5) { has_r = 1; break; }
                    if (has_r) {
                        for (int a=0;a<79;a++) for (int b=0;b<79;b++)
                            c79 += SYM79[a].weight * SYM79[b].weight * comm_hs2_half(2, P_arr[a], P_arr[b]);
                    }
                }
                if (mu == 0) { bch_tm += spr; c79_tm += c79; }
                else         { bch_sp += spr; c79_sp += c79; }
            }
        }
        out_obs[5] += bch_sp / (3.0 * (double)B4.N);
        out_obs[6] += bch_tm / (double)B4.N;
        out_obs[7] += c79_sp / (3.0 * (double)B4.N);
        out_obs[8] += c79_tm / (double)B4.N;
    }
    double invM = 1.0 / (double)n_meas;
    for (int i = 0; i < 11; i++) out_obs[i] *= invM;
    out_obs[11] = (mh_c > 0) ? (mh_a / (double)mh_c) : 1.0;
    free(U8); free(P8); free(W_out); free(End_s);
    box_free(&B8); box_free(&B4);
}

/* ==================== Wave 63: Exact Conditional Fiber Spectral Gap (6^4 -> 3^4, sym27_plane_pin) ==================== */
static G4 eval_coarse_B_single(const box_t *Bf, const box_t *Bc, int grp, const G4 *Uf, int cs, int mu) {
    int Lc = Bc->L;
    int cz = cs % Lc, cy = (cs / Lc) % Lc, cx = (cs / (Lc*Lc)) % Lc, ct = cs / (Lc*Lc*Lc);
    int cs_p = Bc->nbr_p[4*cs + mu];
    int pz = cs_p % Lc, py = (cs_p / Lc) % Lc, px = (cs_p / (Lc*Lc)) % Lc, pt = cs_p / (Lc*Lc*Lc);
    int x0 = box_site(Bf->L, 2*ct, 2*cx, 2*cy, 2*cz);
    int xp0 = box_site(Bf->L, 2*pt, 2*px, 2*py, 2*pz);
    G4 M = {0,0,0,0}, straight = g_id();
    for (int r = 0; r < 79; r++) {
        int s1 = x0, sp1 = xp0;
        G4 w1 = eval_path_step(Bf, grp, Uf, x0,  SYM79[r].len, SYM79[r].dirs, SYM79[r].sgns, &s1);
        G4 w2 = eval_path_step(Bf, grp, Uf, xp0, SYM79[r].len, SYM79[r].dirs, SYM79[r].sgns, &sp1);
        int s2 = Bf->nbr_p[4*s1 + mu];
        G4 mid = g_mul(grp, Uf[4*s1 + mu], Uf[4*s2 + mu]);
        G4 path = g_mul(grp, g_mul(grp, w1, mid), g_inv(grp, w2));
        if (r == 0) straight = path;
        double w = SYM79[r].weight;
        M.w += w*path.w; M.x += w*path.x; M.y += w*path.y; M.z += w*path.z;
    }
    double nrm = (grp == 0) ? sqrt(M.w*M.w + M.x*M.x + M.y*M.y + M.z*M.z)
                            : ((grp == 2) ? fmax(hypot(M.w, M.x), hypot(M.y, M.z)) : hypot(M.w, M.x));
    return (nrm > 1e-12) ? g_norm(grp, M) : straight;
}

typedef struct { int *offs; int *clist; } f2c_t;

static void build_f2c_table(const box_t *Bf, const box_t *Bc, f2c_t *tab) {
    init_sym79();
    int Ef = Bf->E, Ec = Bc->E, Lc = Bc->L;
    int *deg = (int*)calloc((size_t)Ef, sizeof(int));
    int *seen = (int*)malloc((size_t)Ef * sizeof(int));
    for (int i = 0; i < Ef; i++) seen[i] = -1;

    /* Pass 1: count distinct coarse edges per fine edge */
    for (int ec = 0; ec < Ec; ec++) {
        int cs = ec / 4, mu = ec % 4;
        int cz = cs % Lc, cy = (cs / Lc) % Lc, cx = (cs / (Lc*Lc)) % Lc, ct = cs / (Lc*Lc*Lc);
        int cs_p = Bc->nbr_p[4*cs + mu];
        int pz = cs_p % Lc, py = (cs_p / Lc) % Lc, px = (cs_p / (Lc*Lc)) % Lc, pt = cs_p / (Lc*Lc*Lc);
        int x0 = box_site(Bf->L, 2*ct, 2*cx, 2*cy, 2*cz);
        int xp0 = box_site(Bf->L, 2*pt, 2*px, 2*py, 2*pz);
        for (int r = 0; r < 79; r++) {
            int cur = x0;
            for (int k = 0; k < SYM79[r].len; k++) {
                int d = SYM79[r].dirs[k], sg = SYM79[r].sgns[k];
                int ef;
                if (sg > 0) { ef = 4*cur + d; cur = Bf->nbr_p[ef]; }
                else        { cur = Bf->nbr_m[4*cur + d]; ef = 4*cur + d; }
                if (seen[ef] != ec) { seen[ef] = ec; deg[ef]++; }
            }
            int e1 = 4*cur + mu; if (seen[e1] != ec) { seen[e1] = ec; deg[e1]++; }
            int s2 = Bf->nbr_p[e1];
            int e2 = 4*s2 + mu; if (seen[e2] != ec) { seen[e2] = ec; deg[e2]++; }
            cur = xp0;
            for (int k = 0; k < SYM79[r].len; k++) {
                int d = SYM79[r].dirs[k], sg = SYM79[r].sgns[k];
                int ef;
                if (sg > 0) { ef = 4*cur + d; cur = Bf->nbr_p[ef]; }
                else        { cur = Bf->nbr_m[4*cur + d]; ef = 4*cur + d; }
                if (seen[ef] != ec) { seen[ef] = ec; deg[ef]++; }
            }
        }
    }
    tab->offs = (int*)malloc((size_t)(Ef + 1) * sizeof(int));
    tab->offs[0] = 0;
    for (int i = 0; i < Ef; i++) tab->offs[i+1] = tab->offs[i] + deg[i];
    tab->clist = (int*)malloc((size_t)tab->offs[Ef] * sizeof(int));
    int *pos = (int*)calloc((size_t)Ef, sizeof(int));
    for (int i = 0; i < Ef; i++) seen[i] = -1;

    /* Pass 2: fill clist */
    for (int ec = 0; ec < Ec; ec++) {
        int cs = ec / 4, mu = ec % 4;
        int cz = cs % Lc, cy = (cs / Lc) % Lc, cx = (cs / (Lc*Lc)) % Lc, ct = cs / (Lc*Lc*Lc);
        int cs_p = Bc->nbr_p[4*cs + mu];
        int pz = cs_p % Lc, py = (cs_p / Lc) % Lc, px = (cs_p / (Lc*Lc)) % Lc, pt = cs_p / (Lc*Lc*Lc);
        int x0 = box_site(Bf->L, 2*ct, 2*cx, 2*cy, 2*cz);
        int xp0 = box_site(Bf->L, 2*pt, 2*px, 2*py, 2*pz);
        for (int r = 0; r < 79; r++) {
            int cur = x0;
            for (int k = 0; k < SYM79[r].len; k++) {
                int d = SYM79[r].dirs[k], sg = SYM79[r].sgns[k];
                int ef;
                if (sg > 0) { ef = 4*cur + d; cur = Bf->nbr_p[ef]; }
                else        { cur = Bf->nbr_m[4*cur + d]; ef = 4*cur + d; }
                if (seen[ef] != ec) { seen[ef] = ec; tab->clist[tab->offs[ef] + pos[ef]++] = ec; }
            }
            int e1 = 4*cur + mu; if (seen[e1] != ec) { seen[e1] = ec; tab->clist[tab->offs[e1] + pos[e1]++] = ec; }
            int s2 = Bf->nbr_p[e1];
            int e2 = 4*s2 + mu; if (seen[e2] != ec) { seen[e2] = ec; tab->clist[tab->offs[e2] + pos[e2]++] = ec; }
            cur = xp0;
            for (int k = 0; k < SYM79[r].len; k++) {
                int d = SYM79[r].dirs[k], sg = SYM79[r].sgns[k];
                int ef;
                if (sg > 0) { ef = 4*cur + d; cur = Bf->nbr_p[ef]; }
                else        { cur = Bf->nbr_m[4*cur + d]; ef = 4*cur + d; }
                if (seen[ef] != ec) { seen[ef] = ec; tab->clist[tab->offs[ef] + pos[ef]++] = ec; }
            }
        }
    }
    free(deg); free(seen); free(pos);
}

static G4 g_propose_rw(int grp, G4 u, double eps, rng_t *rng) {
    if (grp == 0) {
        double a = eps * (2.0*rng_uniform(rng) - 1.0);
        double b = eps * (2.0*rng_uniform(rng) - 1.0);
        double c = eps * (2.0*rng_uniform(rng) - 1.0);
        double nr = sqrt(a*a + b*b + c*c);
        G4 dq = (nr > 1e-14) ? (G4){cos(nr), sin(nr)*a/nr, sin(nr)*b/nr, sin(nr)*c/nr} : g_id();
        return g_norm(0, g_mul(0, dq, u));
    } else if (grp == 1) {
        double dth = eps * (2.0*rng_uniform(rng) - 1.0);
        G4 dq = {cos(dth), sin(dth), 0.0, 0.0};
        return g_norm(1, g_mul(1, dq, u));
    } else {
        double dth = eps * (2.0*rng_uniform(rng) - 1.0);
        G4 dq = {cos(dth), sin(dth), 0.0, 0.0};
        return g_norm(2, g_mul(2, dq, u));
    }
}

/* Exact local action contribution S_*(U) of fine link (s, mu) for 8-coupling action */
static double local_eff8_energy(
    const box_t *B, int grp, const double beta8[8], double tbar_sp, double tbar_tm,
    const G4 *U, const double *P_tau, int s, int mu, const int sh1[16][2], int ns1,
    G4 S_pl[6], double b_adj_pl[6], int pl_slot[6], G4 *Sig_out
) {
    int sm = B->nbr_p[4*s + mu];
    int use_d1 = (fabs(beta8[7]) > 1e-12);
    int use_rect = (fabs(beta8[4]) > 1e-12 || fabs(beta8[5]) > 1e-12);
    int use_lb = (fabs(beta8[6]) > 1e-12);
    G4 Sig = {0,0,0,0};
    int n_pl = 0;
    for (int nu = 0; nu < 4; nu++) {
        if (nu == mu) continue;
        int is_tm = (mu == 0 || nu == 0) ? 1 : 0;
        double bp = is_tm ? beta8[1] : beta8[0];
        double ba = is_tm ? beta8[3] : beta8[2];
        double br = is_tm ? beta8[5] : beta8[4];
        double tb = is_tm ? tbar_tm : tbar_sp;
        int pk = plane_id(mu, nu), r1 = PL_TR[pk][0], r2 = PL_TR[pk][1];
        for (int sg = -1; sg <= 1; sg += 2) {
            int dt[3]={nu,mu,nu}, st[3]={sg,-1,-sg};
            G4 Sp = eval_staple_tail(B, grp, U, sm, 3, dt, st);
            S_pl[n_pl] = Sp; b_adj_pl[n_pl] = ba;
            int s_pl = (sg > 0) ? s : B->nbr_m[4*s + nu];
            pl_slot[n_pl] = s_pl * 6 + pk; n_pl++;
            double w_eff = bp;
            if (use_d1) {
                double sd1 = 0.0;
                for (int k=0; k<ns1; k++) {
                    int s2 = box_shift(B, box_shift(B, s_pl, r1, sh1[k][0]), r2, sh1[k][1]);
                    sd1 += (P_tau[s2 * 6 + pk] - tb);
                }
                w_eff += beta8[7] * sd1;
            }
            Sig.w += w_eff*Sp.w; Sig.x += w_eff*Sp.x; Sig.y += w_eff*Sp.y; Sig.z += w_eff*Sp.z;
            if (use_rect && fabs(br) > 1e-12) {
                int d1[5]={mu,nu,mu,mu,nu}, s1[5]={+1,sg,-1,-1,-sg};
                int d2[5]={nu,mu,mu,nu,mu}, s2[5]={sg,-1,-1,-sg,+1};
                int d3[5]={nu,nu,mu,nu,nu}, s3[5]={sg,sg,-1,-sg,-sg};
                G4 R1 = eval_staple_tail(B, grp, U, sm, 5, d1, s1);
                G4 R2 = eval_staple_tail(B, grp, U, sm, 5, d2, s2);
                G4 R3 = eval_staple_tail(B, grp, U, sm, 5, d3, s3);
                Sig.w += br*(R1.w+R2.w+R3.w); Sig.x += br*(R1.x+R2.x+R3.x);
                Sig.y += br*(R1.y+R2.y+R3.y); Sig.z += br*(R1.z+R2.z+R3.z);
            }
        }
    }
    if (use_lb) {
        double bl = beta8[6];
        for (int nu1=0; nu1<4; nu1++) {
            if (nu1 == mu) continue;
            for (int nu2=0; nu2<4; nu2++) {
                if (nu2 == mu || nu2 == nu1) continue;
                for (int s1=-1; s1<=1; s1+=2) for (int s2=-1; s2<=1; s2+=2) {
                    int da[5]={nu1,nu2,mu,nu2,nu1}, sa[5]={s1,s2,-1,-s2,-s1};
                    int db[5]={nu2,nu1,nu2,mu,nu1}, sb[5]={s2,s1,-s2,-1,-s1};
                    int dc[5]={nu1,mu,nu2,nu1,nu2}, sc[5]={s1,-1,s2,-s1,-s2};
                    G4 La = eval_staple_tail(B, grp, U, sm, 5, da, sa);
                    G4 Lb = eval_staple_tail(B, grp, U, sm, 5, db, sb);
                    G4 Lc = eval_staple_tail(B, grp, U, sm, 5, dc, sc);
                    Sig.w += bl*(La.w+Lb.w+Lc.w); Sig.x += bl*(La.x+Lb.x+Lc.x);
                    Sig.y += bl*(La.y+Lb.y+Lc.y); Sig.z += bl*(La.z+Lb.z+Lc.z);
                }
            }
        }
    }
    *Sig_out = Sig;
    return 0.0;
}

static inline double eval_eff8_at_u(int grp, G4 u, G4 Sig, const G4 S_pl[6], const double b_adj_pl[6]) {
    double S = g_dot4(grp, u, Sig);
    for (int a=0; a<6; a++) {
        if (fabs(b_adj_pl[a]) > 1e-12) {
            double t = g_dot4(grp, u, S_pl[a]);
            double ca = (grp == 0) ? ((4.0*t*t - 1.0)/3.0)
                                   : ((grp == 1) ? (2.0*t*t - 1.0) : chi_adj(2, g_mul(2, u, g_inv(2, S_pl[a]))));
            S += b_adj_pl[a] * ca;
        }
    }
    return S;
}

void test_wave63_fiber_delta_exact(uint64_t seed, double *max_err_out, double *avg_deg_out) {
    box_t B6, B3; box_init(&B6, 6); box_init(&B3, 3);
    f2c_t f2c; build_f2c_table(&B6, &B3, &f2c);
    *avg_deg_out = (double)f2c.offs[B6.E] / (double)B6.E;
    rng_t rng; rng_seed(&rng, seed);
    G4 *U = (G4*)malloc((size_t)B6.E * sizeof(G4));
    G4 *V = (G4*)malloc((size_t)B3.E * sizeof(G4));
    for (int e=0; e<B6.E; e++) U[e] = g_sample_haar(0, &rng);
    for (int e=0; e<B3.E; e++) V[e] = g_sample_haar(0, &rng);
    double kp_sp = 36.0, kp_tm = 16.0;
    double max_e = 0.0;
    for (int trial = 0; trial < 40; trial++) {
        int ef = (int)(rng_next(&rng) % (uint64_t)B6.E);
        G4 u_old = U[ef], u_new = g_sample_haar(0, &rng);
        /* Full brute-force before */
        double S_full_old = 0.0;
        for (int ec=0; ec<B3.E; ec++) {
            double kp = (ec % 4 == 0) ? kp_tm : kp_sp;
            G4 Be = eval_coarse_B_single(&B6, &B3, 0, U, ec/4, ec%4);
            S_full_old += kp * g_dot4(0, V[ec], Be);
        }
        /* Incremental before */
        double S_inc_old = 0.0;
        for (int idx = f2c.offs[ef]; idx < f2c.offs[ef+1]; idx++) {
            int ec = f2c.clist[idx]; double kp = (ec % 4 == 0) ? kp_tm : kp_sp;
            G4 Be = eval_coarse_B_single(&B6, &B3, 0, U, ec/4, ec%4);
            S_inc_old += kp * g_dot4(0, V[ec], Be);
        }
        U[ef] = u_new;
        double S_full_new = 0.0;
        for (int ec=0; ec<B3.E; ec++) {
            double kp = (ec % 4 == 0) ? kp_tm : kp_sp;
            G4 Be = eval_coarse_B_single(&B6, &B3, 0, U, ec/4, ec%4);
            S_full_new += kp * g_dot4(0, V[ec], Be);
        }
        double S_inc_new = 0.0;
        for (int idx = f2c.offs[ef]; idx < f2c.offs[ef+1]; idx++) {
            int ec = f2c.clist[idx]; double kp = (ec % 4 == 0) ? kp_tm : kp_sp;
            G4 Be = eval_coarse_B_single(&B6, &B3, 0, U, ec/4, ec%4);
            S_inc_new += kp * g_dot4(0, V[ec], Be);
        }
        double err = fabs((S_full_new - S_full_old) - (S_inc_new - S_inc_old));
        if (err > max_e) max_e = err;
        U[ef] = u_old;
    }
    *max_err_out = max_e;
    free(U); free(V); free(f2c.offs); free(f2c.clist);
    box_free(&B6); box_free(&B3);
}

static void measure_fiber_snap(const box_t *B6, const box_t *B3, int grp, const G4 *U, const G4 *V, const G4 *Bcur, double out4[4]) {
    double pf_s=0, pf_t=0, kmode=0;
    for (int t=0; t<6; t++) for (int x=0; x<6; x++) {
        double cx = cos(2.0 * M_PI * (double)x / 6.0);
        for (int y=0; y<6; y++) for (int z=0; z<6; z++) {
            int s = box_site(6, t, x, y, z);
            for (int pk=0; pk<6; pk++) {
                int mu = PL_AX[pk][0], nu = PL_AX[pk][1];
                int sm = B6->nbr_p[4*s+mu], sn = B6->nbr_p[4*s+nu];
                G4 w = g_mul(grp, g_mul(grp, U[4*s+mu], U[4*sm+nu]), g_mul(grp, g_inv(grp, U[4*sn+mu]), g_inv(grp, U[4*s+nu])));
                if (mu == 0) pf_t += w.w;
                else { pf_s += w.w; kmode += cx * w.w; }
            }
        }
    }
    double dpin = 0.0;
    for (int ec=0; ec<B3->E; ec++) dpin += (1.0 - g_dot4(grp, V[ec], Bcur[ec]));
    out4[0] = pf_s / (3.0 * (double)B6->N);
    out4[1] = pf_t / (3.0 * (double)B6->N);
    out4[2] = dpin / (double)B3->E;
    out4[3] = kmode / (3.0 * (double)B6->N);
}

void run_wave63_cond_fiber_gap_chain(
    int grp, const double beta8[8], double tb_in_sp, double tb_in_tm,
    double kp_sp, double kp_tm, int ordered_start, uint64_t seed,
    int n_marg_therm, int n_marg_meas, int n_cond_therm, int n_cond_meas,
    double *ts_cond,   /* n_cond_meas * 4: [pf_sp, pf_tm, dpin, kmode] */
    double *out_info   /* 8: [0]=cond_acc, [1]=eps_used, [2]=var_marg_pfsp, [3]=var_marg_kmode,
                          [4]=vpin_vcrs_sp, [5]=mean_dpin */
) {
    box_t B6, B3; box_init(&B6, 6); box_init(&B3, 3);
    f2c_t f2c; build_f2c_table(&B6, &B3, &f2c);
    rng_t rng; rng_seed(&rng, seed);

    G4 *U = (G4*)malloc((size_t)B6.E * sizeof(G4));
    G4 *V = (G4*)malloc((size_t)B3.E * sizeof(G4));
    G4 *Bcur = (G4*)malloc((size_t)B3.E * sizeof(G4));
    G4 *Btmp = (G4*)malloc((size_t)B3.E * sizeof(G4));
    double *P6 = (double*)malloc((size_t)(6 * B6.N) * sizeof(double));
    for (int e=0; e<B6.E; e++) U[e] = ordered_start ? g_id() : g_sample_haar(grp, &rng);
    init_ptau_cache(&B6, grp, U, P6);

    int is_wilson = (fabs(beta8[0] - beta8[1]) < 1e-12);
    for (int i = 2; i < 8; i++) if (fabs(beta8[i]) > 1e-12) is_wilson = 0;

    double dm=0; int dc=0;
    for (int sw=0; sw<n_marg_therm; sw++) {
        if (is_wilson) {
            box_sweep(&B6, grp, beta8[0], U, &rng, 0);
            if (grp == 0 || grp == 1) box_sweep(&B6, grp, beta8[0], U, &rng, 1);
        } else sweep_eff8_action(&B6, grp, beta8, tb_in_sp, tb_in_tm, U, P6, &rng, &dm, &dc);
    }

    /* Measure marginal variance on 6^4 before freezing V */
    double sp_s=0, sp_s2=0, km_s=0, km_s2=0;
    double dg_blk[8] = {0};
    for (int m=0; m<n_marg_meas; m++) {
        if (is_wilson) {
            box_sweep(&B6, grp, beta8[0], U, &rng, 0);
            if (grp == 0 || grp == 1) box_sweep(&B6, grp, beta8[0], U, &rng, 1);
        } else sweep_eff8_action(&B6, grp, beta8, tb_in_sp, tb_in_tm, U, P6, &rng, &dm, &dc);
        double tmp_v[4] = {0};
        /* Only need pf_sp and kmode */
        double pf_s=0, km=0;
        for (int t=0;t<6;t++) for (int x=0;x<6;x++) {
            double cx = cos(2.0*M_PI*(double)x/6.0);
            for (int y=0;y<6;y++) for (int z=0;z<6;z++) {
                int s = box_site(6, t, x, y, z);
                for (int pk=3; pk<6; pk++) { /* spatial planes: (1,2),(1,3),(2,3) -> pk=3,4,5! Wait: check PL_AX */
                    int mu=PL_AX[pk][0], nu=PL_AX[pk][1];
                    int sm=B6.nbr_p[4*s+mu], sn=B6.nbr_p[4*s+nu];
                    G4 w = g_mul(grp, g_mul(grp, U[4*s+mu], U[4*sm+nu]), g_mul(grp, g_inv(grp, U[4*sn+mu]), g_inv(grp, U[4*s+nu])));
                    pf_s += w.w; km += cx * w.w;
                }
            }
        }
        tmp_v[0] = pf_s / (3.0*(double)B6.N); tmp_v[3] = km / (3.0*(double)B6.N);
        sp_s += tmp_v[0]; sp_s2 += tmp_v[0]*tmp_v[0];
        km_s += tmp_v[3]; km_s2 += tmp_v[3]*tmp_v[3];
    }
    double inv_mm = 1.0 / (double)n_marg_meas;
    double var_m_sp = sp_s2*inv_mm - (sp_s*inv_mm)*(sp_s*inv_mm);
    double var_m_km = km_s2*inv_mm - (km_s*inv_mm)*(km_s*inv_mm);

    /* Sample ONE equilibrium coarse configuration V ~ rho_1(U) and FREEZE V! */
    block_sym27_with_diag(&B6, &B3, grp, kp_sp, kp_tm, U, V, &rng, dg_blk);
    for (int ec=0; ec<B3.E; ec++) Bcur[ec] = eval_coarse_B_single(&B6, &B3, grp, U, ec/4, ec%4);
    init_ptau_cache(&B6, grp, U, P6);

    int sh1[16][2], ns1 = get_manhattan_shifts_full(6, 1, sh1);
    int use_d1 = (fabs(beta8[7]) > 1e-12);
    double eps = fmin(1.5, fmax(0.12, 1.2 / sqrt(fmax(beta8[0], 0.3) + 0.1 * kp_sp)));

    double c_acc_s = 0.0; int c_acc_c = 0;
    for (int sw = 0; sw < n_cond_therm + n_cond_meas; sw++) {
        double sw_a = 0.0; int sw_c = 0;
        for (int s = 0; s < B6.N; s++) {
            for (int mu = 0; mu < 4; mu++) {
                int ef = 4*s + mu;
                G4 S_pl[6], Sig; double b_adj_pl[6]; int pl_slot[6];
                local_eff8_energy(&B6, grp, beta8, tb_in_sp, tb_in_tm, U, P6, s, mu, sh1, ns1, S_pl, b_adj_pl, pl_slot, &Sig);
                G4 u_old = U[ef];
                G4 u_new = g_propose_rw(grp, u_old, eps, &rng);
                double dS_act = eval_eff8_at_u(grp, u_new, Sig, S_pl, b_adj_pl) - eval_eff8_at_u(grp, u_old, Sig, S_pl, b_adj_pl);

                /* Exact incremental pin energy change over touched coarse edges ONLY! */
                double dS_pin = 0.0;
                int i0 = f2c.offs[ef], i1 = f2c.offs[ef+1];
                U[ef] = u_new;
                for (int idx = i0; idx < i1; idx++) {
                    int ec = f2c.clist[idx];
                    double kp = (ec % 4 == 0) ? kp_tm : kp_sp;
                    G4 Bn = eval_coarse_B_single(&B6, &B3, grp, U, ec/4, ec%4);
                    Btmp[ec] = Bn;
                    dS_pin += kp * (g_dot4(grp, V[ec], Bn) - g_dot4(grp, V[ec], Bcur[ec]));
                }
                double dlog = dS_act + dS_pin;
                sw_c++;
                if (dlog >= 0.0 || rng_uniform(&rng) < exp(dlog)) {
                    for (int idx = i0; idx < i1; idx++) { int ec = f2c.clist[idx]; Bcur[ec] = Btmp[ec]; }
                    if (use_d1) {
                        for (int a=0; a<6; a++) P6[pl_slot[a]] = g_dot4(grp, u_new, S_pl[a]);
                    }
                    sw_a += 1.0;
                } else {
                    U[ef] = u_old;
                }
            }
        }
        /* Auto-tune step size ONLY during first half of conditional thermalization! */
        if (sw < n_cond_therm / 2) {
            double r = sw_a / (double)sw_c;
            if (r > 0.58) eps = fmin(2.4, eps * 1.15);
            else if (r < 0.42) eps = fmax(0.03, eps * 0.87);
        } else if (sw >= n_cond_therm) {
            c_acc_s += sw_a; c_acc_c += sw_c;
            measure_fiber_snap(&B6, &B3, grp, U, V, Bcur, ts_cond + (sw - n_cond_therm)*4);
        }
    }
    out_info[0] = (c_acc_c > 0) ? (c_acc_s / (double)c_acc_c) : 0.0;
    out_info[1] = eps;
    out_info[2] = var_m_sp;
    out_info[3] = var_m_km;
    out_info[4] = (dg_blk[4] > 1e-12) ? (dg_blk[0] / dg_blk[4]) : 0.0;
    double dp = 0.0;
    for (int t = 0; t < n_cond_meas; t++) dp += ts_cond[t*4 + 2];
    out_info[5] = dp / (double)n_cond_meas;

    free(U); free(V); free(Bcur); free(Btmp); free(P6); free(f2c.offs); free(f2c.clist);
    box_free(&B6); box_free(&B3);
}


/* ============================================================================
 * WAVE 64 EXP 2: VOLUME-INDEPENDENCE, SPECTRAL-GAP LIFT & SPLIT-FIBER eta_var
 * ============================================================================ */

/* Exact 1-step 3D hyperplane APE smearing strictly orthogonal to slice_ax (100% RP & gauge-covariant!) */
static void ape_smear_3d_hyperplane(const box_t *B, int grp, int slice_ax, double alpha, const G4 *U_in, G4 *U_out) {
    memcpy(U_out, U_in, (size_t)B->E * sizeof(G4));
    for (int s = 0; s < B->N; s++) {
        for (int mu = 0; mu < 4; mu++) {
            if (mu == slice_ax) continue;
            int sp = B->nbr_p[4*s + mu];
            G4 sum = {U_in[4*s + mu].w, U_in[4*s + mu].x, U_in[4*s + mu].y, U_in[4*s + mu].z};
            for (int nu = 0; nu < 4; nu++) {
                if (nu == mu || nu == slice_ax) continue;
                int snu = B->nbr_p[4*s + nu];
                G4 sf = g_mul(grp, g_mul(grp, U_in[4*s + nu], U_in[4*snu + mu]), g_inv(grp, U_in[4*sp + nu]));
                int sm = B->nbr_m[4*s + nu], spm = B->nbr_m[4*sp + nu];
                G4 sb = g_mul(grp, g_mul(grp, g_inv(grp, U_in[4*sm + nu]), U_in[4*sm + mu]), U_in[4*spm + nu]);
                sum.w += alpha * (sf.w + sb.w);
                sum.x += alpha * (sf.x + sb.x);
                sum.y += alpha * (sf.y + sb.y);
                sum.z += alpha * (sf.z + sb.z);
            }
            double nrm = (grp == 0) ? sqrt(sum.w*sum.w + sum.x*sum.x + sum.y*sum.y + sum.z*sum.z)
                                    : ((grp == 2) ? fmax(hypot(sum.w, sum.x), hypot(sum.y, sum.z)) : hypot(sum.w, sum.x));
            U_out[4*s + mu] = (nrm > 1e-12) ? g_norm(grp, sum) : U_in[4*s + mu];
        }
    }
}

/* Measure 5 glueball/Polyakov slice-profile channels on arbitrary L^4 box:
 *   ch 0: bare temporal glueball profile O_tm(t), t=0..L-1
 *   ch 1: bare spatial glueball profile O_sp(r) for slice_ax d in {1,2,3} -> accumulated into C_sp(dr)
 *   ch 2: 3D-APE2 (alpha=0.5) temporal glueball profile O_tm_ape(t)
 *   ch 3: 3D-APE2 (alpha=0.5) spatial glueball profile (averaged over d in {1,2,3})
 *   ch 4: temporal Polyakov loop spatial profile P0(r) (averaged over d in {1,2,3})
 * Outputs: for each ch in 0..4:
 *   corr_out[ch*10 + dr] += mean_r O(r)*O((r+dr)%L) for dr=0..L/2 (up to dr=8)
 *   corr_out[ch*10 + 9]  += mean_r O(r)  (for exact connected subtraction!)
 */
static void accum_corr5_box(const box_t *B, int grp, const G4 *U, double corr_out[50]) {
    int L = B->L, half = L / 2;
    double invL3 = 1.0 / (double)(L * L * L);
    double invL  = 1.0 / (double)L;
    G4 *Ua = (G4*)malloc((size_t)B->E * sizeof(G4));
    G4 *Ub = (G4*)malloc((size_t)B->E * sizeof(G4));

    /* --- Channels 0 & 2: Temporal glueball (slice_ax = 0, spatial plaqs (1,2),(1,3),(2,3)) --- */
    double prof0[32] = {0}, prof2[32] = {0};
    for (int t = 0; t < L; t++) {
        double s0 = 0.0;
        for (int x = 0; x < L; x++) for (int y = 0; y < L; y++) for (int z = 0; z < L; z++) {
            int s = box_site(L, t, x, y, z);
            for (int pk = 3; pk < 6; pk++) {
                int mu = PL_AX[pk][0], nu = PL_AX[pk][1];
                int sm = B->nbr_p[4*s + mu], sn = B->nbr_p[4*s + nu];
                G4 w = g_mul(grp, g_mul(grp, U[4*s+mu], U[4*sm+nu]), g_mul(grp, g_inv(grp, U[4*sn+mu]), g_inv(grp, U[4*s+nu])));
                s0 += w.w;
            }
        }
        prof0[t] = s0 * invL3 / 3.0;
    }
    ape_smear_3d_hyperplane(B, grp, 0, 0.5, U, Ua);
    ape_smear_3d_hyperplane(B, grp, 0, 0.5, Ua, Ub);
    for (int t = 0; t < L; t++) {
        double s2 = 0.0;
        for (int x = 0; x < L; x++) for (int y = 0; y < L; y++) for (int z = 0; z < L; z++) {
            int s = box_site(L, t, x, y, z);
            for (int pk = 3; pk < 6; pk++) {
                int mu = PL_AX[pk][0], nu = PL_AX[pk][1];
                int sm = B->nbr_p[4*s + mu], sn = B->nbr_p[4*s + nu];
                G4 w = g_mul(grp, g_mul(grp, Ub[4*s+mu], Ub[4*sm+nu]), g_mul(grp, g_inv(grp, Ub[4*sn+mu]), g_inv(grp, Ub[4*s+nu])));
                s2 += w.w;
            }
        }
        prof2[t] = s2 * invL3 / 3.0;
    }
    double m0 = 0.0, m2 = 0.0;
    for (int t = 0; t < L; t++) { m0 += prof0[t]; m2 += prof2[t]; }
    corr_out[0*10 + 9] += m0 * invL;
    corr_out[2*10 + 9] += m2 * invL;
    for (int dt = 0; dt <= half; dt++) {
        double c0 = 0.0, c2 = 0.0;
        for (int t = 0; t < L; t++) {
            int t2 = (t + dt) % L;
            c0 += prof0[t] * prof0[t2];
            c2 += prof2[t] * prof2[t2];
        }
        corr_out[0*10 + dt] += c0 * invL;
        corr_out[2*10 + dt] += c2 * invL;
    }

    /* --- Channels 1 & 3: Spatial glueball (averaged over slice_ax d in {1,2,3}, pure spatial transverse plaq (j,k)) --- */
    static const int perp_pl[3][2] = {{2,3}, {1,3}, {1,2}}; /* for d=1,2,3 */
    for (int di = 0; di < 3; di++) {
        int d = di + 1;
        int mu = perp_pl[di][0], nu = perp_pl[di][1];
        double prof1[32] = {0}, prof3[32] = {0};
        for (int t = 0; t < L; t++) for (int x = 0; x < L; x++) for (int y = 0; y < L; y++) for (int z = 0; z < L; z++) {
            int s = box_site(L, t, x, y, z);
            int r = (d == 1) ? x : ((d == 2) ? y : z);
            int sm = B->nbr_p[4*s + mu], sn = B->nbr_p[4*s + nu];
            G4 w = g_mul(grp, g_mul(grp, U[4*s+mu], U[4*sm+nu]), g_mul(grp, g_inv(grp, U[4*sn+mu]), g_inv(grp, U[4*s+nu])));
            prof1[r] += w.w * invL3;
        }
        ape_smear_3d_hyperplane(B, grp, d, 0.5, U, Ua);
        ape_smear_3d_hyperplane(B, grp, d, 0.5, Ua, Ub);
        for (int t = 0; t < L; t++) for (int x = 0; x < L; x++) for (int y = 0; y < L; y++) for (int z = 0; z < L; z++) {
            int s = box_site(L, t, x, y, z);
            int r = (d == 1) ? x : ((d == 2) ? y : z);
            int sm = B->nbr_p[4*s + mu], sn = B->nbr_p[4*s + nu];
            G4 w = g_mul(grp, g_mul(grp, Ub[4*s+mu], Ub[4*sm+nu]), g_mul(grp, g_inv(grp, Ub[4*sn+mu]), g_inv(grp, Ub[4*s+nu])));
            prof3[r] += w.w * invL3;
        }
        double m1 = 0.0, m3 = 0.0;
        for (int r = 0; r < L; r++) { m1 += prof1[r]; m3 += prof3[r]; }
        corr_out[1*10 + 9] += (m1 * invL) / 3.0;
        corr_out[3*10 + 9] += (m3 * invL) / 3.0;
        for (int dr = 0; dr <= half; dr++) {
            double c1 = 0.0, c3 = 0.0;
            for (int r = 0; r < L; r++) {
                int r2 = (r + dr) % L;
                c1 += prof1[r] * prof1[r2];
                c3 += prof3[r] * prof3[r2];
            }
            corr_out[1*10 + dr] += (c1 * invL) / 3.0;
            corr_out[3*10 + dr] += (c3 * invL) / 3.0;
        }
    }

    /* --- Channel 4: Temporal Polyakov loop spatial profile (averaged over x, y, z axes) --- */
    double *P0 = (double*)malloc((size_t)(L * L * L) * sizeof(double));
    for (int x = 0; x < L; x++) for (int y = 0; y < L; y++) for (int z = 0; z < L; z++) {
        G4 acc = g_id();
        for (int t = 0; t < L; t++) {
            int s = box_site(L, t, x, y, z);
            acc = g_mul(grp, acc, U[4*s + 0]);
        }
        P0[(x*L + y)*L + z] = acc.w;
    }
    double invL2 = 1.0 / (double)(L * L);
    for (int di = 0; di < 3; di++) {
        double prof4[32] = {0};
        for (int x = 0; x < L; x++) for (int y = 0; y < L; y++) for (int z = 0; z < L; z++) {
            int r = (di == 0) ? x : ((di == 1) ? y : z);
            prof4[r] += P0[(x*L + y)*L + z] * invL2;
        }
        double m4 = 0.0;
        for (int r = 0; r < L; r++) m4 += prof4[r];
        corr_out[4*10 + 9] += (m4 * invL) / 3.0;
        for (int dr = 0; dr <= half; dr++) {
            double c4 = 0.0;
            for (int r = 0; r < L; r++) c4 += prof4[r] * prof4[(r + dr) % L];
            corr_out[4*10 + dr] += (c4 * invL) / 3.0;
        }
    }
    free(P0); free(Ua); free(Ub);
}

/* Phase 0 self-test for Wave 64 EXP 2:
 *   1. Exact local 4D gauge invariance of all 5 correlator channels (incl. 3D-APE2 smearing) on 8^4!
 *   2. Exact incremental f2c pin-action change on 8^4 -> 4^4!
 */
void test_wave64_exp2_ape_and_fiber(uint64_t seed, double *err_gauge_out, double *err_f2c_84_out) {
    box_t B8, B4; box_init(&B8, 8); box_init(&B4, 4);
    rng_t rng; rng_seed(&rng, seed);
    G4 *U = (G4*)malloc((size_t)B8.E * sizeof(G4));
    G4 *Ug = (G4*)malloc((size_t)B8.E * sizeof(G4));
    G4 *Gsite = (G4*)malloc((size_t)B8.N * sizeof(G4));
    for (int e = 0; e < B8.E; e++) U[e] = g_sample_haar(0, &rng);
    for (int s = 0; s < B8.N; s++) Gsite[s] = g_sample_haar(0, &rng);
    for (int s = 0; s < B8.N; s++) {
        for (int mu = 0; mu < 4; mu++) {
            int sp = B8.nbr_p[4*s + mu];
            Ug[4*s + mu] = g_norm(0, g_mul(0, g_mul(0, Gsite[s], U[4*s + mu]), g_inv(0, Gsite[sp])));
        }
    }
    double c1[50] = {0}, c2[50] = {0};
    accum_corr5_box(&B8, 0, U, c1);
    accum_corr5_box(&B8, 0, Ug, c2);
    double eg = 0.0;
    for (int i = 0; i < 50; i++) { double d = fabs(c1[i] - c2[i]); if (d > eg) eg = d; }
    *err_gauge_out = eg;

    /* Exact incremental f2c pin-action change on 8^4 -> 4^4 (20 random fine link flips!) */
    f2c_t f2c; build_f2c_table(&B8, &B4, &f2c);
    G4 *V = (G4*)malloc((size_t)B4.E * sizeof(G4));
    for (int ec = 0; ec < B4.E; ec++) V[ec] = g_sample_haar(0, &rng);
    double kp_sp = 36.0, kp_tm = 16.0, emax = 0.0;
    for (int tr = 0; tr < 20; tr++) {
        int ef = (int)(rng_next(&rng) % (uint64_t)B8.E);
        G4 uo = U[ef], un = g_sample_haar(0, &rng);
        double sf0 = 0.0, si0 = 0.0, sf1 = 0.0, si1 = 0.0;
        for (int ec = 0; ec < B4.E; ec++) {
            double kp = (ec % 4 == 0) ? kp_tm : kp_sp;
            sf0 += kp * g_dot4(0, V[ec], eval_coarse_B_single(&B8, &B4, 0, U, ec/4, ec%4));
        }
        for (int idx = f2c.offs[ef]; idx < f2c.offs[ef+1]; idx++) {
            int ec = f2c.clist[idx]; double kp = (ec % 4 == 0) ? kp_tm : kp_sp;
            si0 += kp * g_dot4(0, V[ec], eval_coarse_B_single(&B8, &B4, 0, U, ec/4, ec%4));
        }
        U[ef] = un;
        for (int ec = 0; ec < B4.E; ec++) {
            double kp = (ec % 4 == 0) ? kp_tm : kp_sp;
            sf1 += kp * g_dot4(0, V[ec], eval_coarse_B_single(&B8, &B4, 0, U, ec/4, ec%4));
        }
        for (int idx = f2c.offs[ef]; idx < f2c.offs[ef+1]; idx++) {
            int ec = f2c.clist[idx]; double kp = (ec % 4 == 0) ? kp_tm : kp_sp;
            si1 += kp * g_dot4(0, V[ec], eval_coarse_B_single(&B8, &B4, 0, U, ec/4, ec%4));
        }
        double e = fabs((sf1 - sf0) - (si1 - si0));
        if (e > emax) emax = e;
        U[ef] = uo;
    }
    *err_f2c_84_out = emax;
    free(U); free(Ug); free(Gsite); free(V); free(f2c.offs); free(f2c.clist);
    box_free(&B8); box_free(&B4);
}

/* ==================== EXP 2A + 2B(corr): ARBITRARY EVEN L -> L/2 VOLUME-INDEPENDENCE & CORRELATORS ==================== */
void run_wave64_volindep_rg_and_corr_chain(
    int L, int grp, const double beta8[8], double tb_in_sp, double tb_in_tm,
    double kp_sp, double kp_tm, int ordered_start, uint64_t seed,
    int n_therm, int n_meas, int n_sep, int do_corr,
    double *G_out,           /* 2 * 361: [fine L^4, coarse (L/2)^4] */
    double *v_out,           /* 2 * 19 */
    double *lf_out,          /* 2 * 6 */
    double *diag_out,        /* 8 */
    double *comm_out,        /* 8: [0]=comm_all, [1]=comm_ss, [2]=comm_st, [3]=bch_sp, [4]=c79_sp */
    double *corr_fine_out,   /* 50 */
    double *corr_coarse_out, /* 50 */
    double *meta_out         /* 8 */
) {
    init_sym79();
    int Lc = L / 2;
    box_t Bf, Bc; box_init(&Bf, L); box_init(&Bc, Lc);
    rng_t rng; rng_seed(&rng, seed);

    G4 *Uf = (G4*)malloc((size_t)Bf.E * sizeof(G4));
    G4 *Uc = (G4*)malloc((size_t)Bc.E * sizeof(G4));
    double *Pf = (double*)malloc((size_t)(6 * Bf.N) * sizeof(double));
    double *Pc = (double*)malloc((size_t)(6 * Bc.N) * sizeof(double));
    G4 *W_out = (G4*)malloc((size_t)(Bc.N * 79) * sizeof(G4));
    int *End_s = (int*)malloc((size_t)(Bc.N * 79) * sizeof(int));

    for (int e = 0; e < Bf.E; e++) Uf[e] = ordered_start ? g_id() : g_sample_haar(grp, &rng);
    init_ptau_cache(&Bf, grp, Uf, Pf);

    int is_wilson = (fabs(beta8[0] - beta8[1]) < 1e-12);
    for (int i = 2; i < 8; i++) if (fabs(beta8[i]) > 1e-12) is_wilson = 0;

    double mh_a = 0.0; int mh_c = 0;
    for (int sw = 0; sw < n_therm; sw++) {
        if (is_wilson) {
            box_sweep(&Bf, grp, beta8[0], Uf, &rng, 0);
            if (grp == 0 || grp == 1) { box_sweep(&Bf, grp, beta8[0], Uf, &rng, 1); box_sweep(&Bf, grp, beta8[0], Uf, &rng, 1); }
        } else {
            sweep_eff8_action(&Bf, grp, beta8, tb_in_sp, tb_in_tm, Uf, Pf, &rng, &mh_a, &mh_c);
        }
    }
    mh_a = 0.0; mh_c = 0;

    /* 4 quick warmup blocks to auto-measure exact tb_out_sp, tb_out_tm for coarse nl_cent(d=1) centering */
    double pre_lf[6] = {0}, pre_dg[8] = {0};
    for (int w = 0; w < 4; w++) {
        if (is_wilson) box_sweep(&Bf, grp, beta8[0], Uf, &rng, 0);
        else sweep_eff8_action(&Bf, grp, beta8, tb_in_sp, tb_in_tm, Uf, Pf, &rng, &mh_a, &mh_c);
        block_sym27_with_diag(&Bf, &Bc, grp, kp_sp, kp_tm, Uf, Uc, &rng, pre_dg);
        measure_lf_basic(&Bc, grp, Uc, pre_lf);
    }
    double tb_out_sp = pre_lf[0] / 4.0, tb_out_tm = pre_lf[1] / 4.0;
    mh_a = 0.0; mh_c = 0;

    memset(G_out, 0, 2*361*sizeof(double)); memset(v_out, 0, 2*19*sizeof(double));
    memset(lf_out, 0, 2*6*sizeof(double));  memset(diag_out, 0, 8*sizeof(double));
    memset(comm_out, 0, 8*sizeof(double));
    memset(corr_fine_out, 0, 50*sizeof(double)); memset(corr_coarse_out, 0, 50*sizeof(double));
    double nd_in = 0.0, nd_out = 0.0;

    for (int im = 0; im < n_meas; im++) {
        for (int k = 0; k < n_sep; k++) {
            if (is_wilson) {
                box_sweep(&Bf, grp, beta8[0], Uf, &rng, 0);
                if (grp == 0 || grp == 1) { box_sweep(&Bf, grp, beta8[0], Uf, &rng, 1); box_sweep(&Bf, grp, beta8[0], Uf, &rng, 1); }
            } else {
                sweep_eff8_action(&Bf, grp, beta8, tb_in_sp, tb_in_tm, Uf, Pf, &rng, &mh_a, &mh_c);
            }
        }
        init_ptau_cache(&Bf, grp, Uf, Pf);
        measure_lf_basic(&Bf, grp, Uf, lf_out + 0);
        accumulate_sd19_snapshot(&Bf, grp, Uf, Pf, tb_in_sp, tb_in_tm, G_out + 0, v_out + 0);
        nd_in += measure_neg_det_frac(&Bf, grp, Uf);

        /* Adjacent-plaquette commutator density (stride 1 for L<=12, stride 2 in t for L=16 -> exact translation invariant!) */
        int t_step = (L >= 16) ? 2 : 1;
        double c_all = 0.0, c_ss = 0.0, c_st = 0.0;
        int n_all = 0, n_ss = 0, n_st = 0;
        for (int t = 0; t < L; t += t_step) for (int x = 0; x < L; x++) for (int y = 0; y < L; y++) for (int z = 0; z < L; z++) {
            int s = box_site(L, t, x, y, z);
            for (int mu = 0; mu < 4; mu++) {
                G4 pls[6]; int is_t[6]; int cnt = 0;
                for (int nu = 0; nu < 4; nu++) {
                    if (nu == mu) continue;
                    for (int sg = -1; sg <= 1; sg += 2) {
                        int d[4] = {mu, nu, mu, nu}, sn[4] = {+1, sg, -1, -sg};
                        pls[cnt] = eval_path_step(&Bf, grp, Uf, s, 4, d, sn, NULL);
                        is_t[cnt] = (mu == 0 || nu == 0) ? 1 : 0;
                        cnt++;
                    }
                }
                for (int i = 0; i < 6; i++) for (int j = i + 1; j < 6; j++) {
                    double cv = comm_hs2_half(grp, pls[i], pls[j]);
                    c_all += cv; n_all++;
                    if (!is_t[i] && !is_t[j]) { c_ss += cv; n_ss++; }
                    else { c_st += cv; n_st++; }
                }
            }
        }
        comm_out[0] += c_all / (double)n_all;
        comm_out[1] += c_ss  / (double)n_ss;
        comm_out[2] += c_st  / (double)n_st;

        /* 79-path BCH_sp & C_79_sp on coarse spatial links */
        for (int t=0; t<Lc; t++) for (int x=0; x<Lc; x++) for (int y=0; y<Lc; y++) for (int z=0; z<Lc; z++) {
            int cs = box_site(Lc, t, x, y, z);
            int x0 = box_site(L, 2*t, 2*x, 2*y, 2*z);
            for (int r = 0; r < 79; r++) {
                int es = x0;
                W_out[cs*79 + r] = eval_path_step(&Bf, grp, Uf, x0, SYM79[r].len, SYM79[r].dirs, SYM79[r].sgns, &es);
                End_s[cs*79 + r] = es;
            }
        }
        double bch_sp = 0.0, c79_sp = 0.0;
        for (int cs = 0; cs < Bc.N; cs++) {
            for (int mu = 1; mu < 4; mu++) {
                int cs_p = Bc.nbr_p[4*cs + mu];
                G4 M = {0,0,0,0}, P_arr[79];
                double s_v2 = 0.0, Q[3][3] = {{0}};
                for (int r = 0; r < 79; r++) {
                    int s1 = End_s[cs*79 + r], s2 = Bf.nbr_p[4*s1 + mu];
                    G4 mid = g_mul(grp, Uf[4*s1 + mu], Uf[4*s2 + mu]);
                    G4 path = g_mul(grp, g_mul(grp, W_out[cs*79 + r], mid), g_inv(grp, W_out[cs_p*79 + r]));
                    P_arr[r] = path;
                    double w = SYM79[r].weight;
                    M.w += w*path.w; M.x += w*path.x; M.y += w*path.y; M.z += w*path.z;
                    if (grp == 0) {
                        double v[3] = {path.x, path.y, path.z};
                        s_v2 += w * (v[0]*v[0] + v[1]*v[1] + v[2]*v[2]);
                        for (int i=0;i<3;i++) for (int j=0;j<3;j++) Q[i][j] += w * v[i] * v[j];
                    }
                }
                double m2 = (grp == 1) ? (M.w*M.w + M.x*M.x) : (M.w*M.w + M.x*M.x + M.y*M.y + M.z*M.z);
                bch_sp += (1.0 - m2);
                double c79 = 0.0;
                if (grp == 0) {
                    double trQ2 = 0.0;
                    for (int i=0;i<3;i++) for (int j=0;j<3;j++) trQ2 += Q[i][j] * Q[j][i];
                    c79 = 4.0 * (s_v2*s_v2 - trQ2);
                } else if (grp == 2) {
                    int has_r = 0;
                    for (int r=0; r<79; r++) if (P_arr[r].y*P_arr[r].y + P_arr[r].z*P_arr[r].z > 0.5) { has_r = 1; break; }
                    if (has_r) {
                        for (int a=0;a<79;a++) for (int b=0;b<79;b++)
                            c79 += SYM79[a].weight * SYM79[b].weight * comm_hs2_half(2, P_arr[a], P_arr[b]);
                    }
                }
                c79_sp += c79;
            }
        }
        comm_out[3] += bch_sp / (3.0 * (double)Bc.N);
        comm_out[4] += c79_sp / (3.0 * (double)Bc.N);

        if (do_corr) accum_corr5_box(&Bf, grp, Uf, corr_fine_out);

        block_sym27_with_diag(&Bf, &Bc, grp, kp_sp, kp_tm, Uf, Uc, &rng, diag_out);
        init_ptau_cache(&Bc, grp, Uc, Pc);
        measure_lf_basic(&Bc, grp, Uc, lf_out + 6);
        accumulate_sd19_snapshot(&Bc, grp, Uc, Pc, tb_out_sp, tb_out_tm, G_out + 361, v_out + 19);
        nd_out += measure_neg_det_frac(&Bc, grp, Uc);
        if (do_corr) accum_corr5_box(&Bc, grp, Uc, corr_coarse_out);
    }

    double inv = 1.0 / (double)n_meas;
    for (int i=0;i<2*361;i++) G_out[i] *= inv;
    for (int i=0;i<2*19;i++)  v_out[i] *= inv;
    for (int i=0;i<2*6;i++)   lf_out[i] *= inv;
    for (int i=0;i<8;i++)     diag_out[i] *= inv;
    for (int i=0;i<8;i++)     comm_out[i] *= inv;
    if (do_corr) {
        for (int i=0;i<50;i++) { corr_fine_out[i] *= inv; corr_coarse_out[i] *= inv; }
    }
    meta_out[0] = (mh_c > 0) ? (mh_a / (double)mh_c) : 1.0;
    meta_out[1] = tb_out_sp;
    meta_out[2] = tb_out_tm;
    meta_out[3] = nd_in * inv;
    meta_out[4] = nd_out * inv;
    free(Uf); free(Uc); free(Pf); free(Pc); free(W_out); free(End_s);
    box_free(&Bf); box_free(&Bc);
}

/* ==================== EXP 2B(eta_var): EXACT UNBIASED SPLIT-FIBER eta_var (L -> L/2) ==================== */
/* Measure 8 observables on a lattice of size L:
 *   0: O_sp      (zero-momentum spatial plaquette)
 *   1: O_tm      (zero-momentum temporal plaquette)
 *   2: O_tot     (0.5*(O_sp + O_tm))
 *   3: O_slice0  (t=0 time-slice spatial glueball)
 *   4: O_k1      (lowest nonzero-momentum cos(2*pi*x/L) spatial glueball)
 *   5: P_t       (mean temporal Polyakov loop)
 *   6: P_s       (mean spatial Polyakov loop)
 *   7: P_t_sq    (site-averaged |P_t(x)|^2, center-invariant!)
 */
static void measure_etavar_8obs(const box_t *B, int grp, const G4 *U, double out8[8]) {
    int L = B->L;
    double pf_sp = 0.0, pf_tm = 0.0, sl0 = 0.0, ok1 = 0.0;
    for (int t = 0; t < L; t++) {
        for (int x = 0; x < L; x++) {
            double cx = cos(2.0 * M_PI * (double)x / (double)L);
            for (int y = 0; y < L; y++) for (int z = 0; z < L; z++) {
                int s = box_site(L, t, x, y, z);
                for (int pk = 0; pk < 6; pk++) {
                    int mu = PL_AX[pk][0], nu = PL_AX[pk][1];
                    int sm = B->nbr_p[4*s + mu], sn = B->nbr_p[4*s + nu];
                    G4 w = g_mul(grp, g_mul(grp, U[4*s+mu], U[4*sm+nu]), g_mul(grp, g_inv(grp, U[4*sn+mu]), g_inv(grp, U[4*s+nu])));
                    if (mu == 0) pf_tm += w.w;
                    else {
                        pf_sp += w.w;
                        ok1 += cx * w.w;
                        if (t == 0) sl0 += w.w;
                    }
                }
            }
        }
    }
    double inv3N = 1.0 / (3.0 * (double)B->N);
    double invL3 = 1.0 / (double)(L * L * L);
    double pt = 0.0, pt2 = 0.0, ps = 0.0;
    for (int x = 0; x < L; x++) for (int y = 0; y < L; y++) for (int z = 0; z < L; z++) {
        G4 acc = g_id();
        for (int t = 0; t < L; t++) acc = g_mul(grp, acc, U[4*box_site(L, t, x, y, z) + 0]);
        pt += acc.w;
        pt2 += acc.w * acc.w;
    }
    for (int d = 1; d <= 3; d++) {
        for (int a = 0; a < L; a++) for (int b = 0; b < L; b++) for (int c = 0; c < L; c++) {
            G4 acc = g_id();
            for (int r = 0; r < L; r++) {
                int s = (d == 1) ? box_site(L, a, r, b, c) : ((d == 2) ? box_site(L, a, b, r, c) : box_site(L, a, b, c, r));
                acc = g_mul(grp, acc, U[4*s + d]);
            }
            ps += acc.w;
        }
    }
    out8[0] = pf_sp * inv3N;
    out8[1] = pf_tm * inv3N;
    out8[2] = 0.5 * (out8[0] + out8[1]);
    out8[3] = sl0 / (3.0 * (double)(L * L * L));
    out8[4] = ok1 * inv3N;
    out8[5] = pt * invL3;
    out8[6] = ps * invL3 / 3.0;
    out8[7] = pt2 * invL3;
}

static double do_one_cond_fiber_sweep(
    const box_t *Bf, const box_t *Bc, const f2c_t *f2c, int grp,
    const double beta8[8], double tb_in_sp, double tb_in_tm,
    double kp_sp, double kp_tm, double eps, int use_d1, const int sh1[16][2], int ns1,
    G4 *U, const G4 *V, G4 *Bcur, G4 *Btmp, double *Pf, rng_t *rng
) {
    double sw_a = 0.0; int sw_c = 0;
    for (int s = 0; s < Bf->N; s++) {
        for (int mu = 0; mu < 4; mu++) {
            int ef = 4*s + mu;
            G4 S_pl[6], Sig; double b_adj_pl[6]; int pl_slot[6];
            local_eff8_energy(Bf, grp, beta8, tb_in_sp, tb_in_tm, U, Pf, s, mu, sh1, ns1, S_pl, b_adj_pl, pl_slot, &Sig);
            G4 u_old = U[ef];
            G4 u_new = g_propose_rw(grp, u_old, eps, rng);
            double dS_act = eval_eff8_at_u(grp, u_new, Sig, S_pl, b_adj_pl) - eval_eff8_at_u(grp, u_old, Sig, S_pl, b_adj_pl);
            double dS_pin = 0.0;
            int i0 = f2c->offs[ef], i1 = f2c->offs[ef+1];
            U[ef] = u_new;
            for (int idx = i0; idx < i1; idx++) {
                int ec = f2c->clist[idx];
                double kp = (ec % 4 == 0) ? kp_tm : kp_sp;
                G4 Bn = eval_coarse_B_single(Bf, Bc, grp, U, ec/4, ec%4);
                Btmp[ec] = Bn;
                dS_pin += kp * (g_dot4(grp, V[ec], Bn) - g_dot4(grp, V[ec], Bcur[ec]));
            }
            double dlog = dS_act + dS_pin;
            sw_c++;
            if (dlog >= 0.0 || rng_uniform(rng) < exp(dlog)) {
                for (int idx = i0; idx < i1; idx++) { int ec = f2c->clist[idx]; Bcur[ec] = Btmp[ec]; }
                if (use_d1) for (int a = 0; a < 6; a++) Pf[pl_slot[a]] = g_dot4(grp, u_new, S_pl[a]);
                sw_a += 1.0;
            } else {
                U[ef] = u_old;
            }
        }
    }
    return sw_a / (double)sw_c;
}

/*
 * Exact Unbiased Split-Fiber eta_var Sampler on L^4 -> (L/2)^4!
 * For each outer equilibrium config i=0..n_outer-1:
 *   - Draw U^(0) from equilibrium marginal pi(U);
 *   - Sample V ~ P(V | U^(0)) (so U^(0) is EXACTLY distributed as P(. | V), ZERO burn-in!);
 *   - Copy U^(0) -> Ufib; run n_fiber_sep reversible fiber sweeps (fixed calibrated eps!) -> U^(1);
 *   - Run another n_fiber_sep reversible fiber sweeps -> U^(2);
 *   - Store 4 x 8 observables: [O(U^(0)), O(U^(1)), O(U^(2)), O_coarse(V)]!
 * Exact unbiased estimator: Cov(O(U^(0)), O(U^(1))) / Var(O(U^(0))) (lag T)
 *                       and Cov(O(U^(0)), O(U^(2))) / Var(O(U^(0))) (lag 2T)!
 */
void run_wave64_split_fiber_etavar_chain(
    int L, int grp, const double beta8[8], double tb_in_sp, double tb_in_tm,
    double kp_sp, double kp_tm, int ordered_start, uint64_t seed,
    int n_therm, int n_outer, int n_outer_sep, int n_fiber_sep,
    double *out_samples, /* n_outer * 32: [4 reps (U0, U1, U2, V) x 8 obs] */
    double *out_meta     /* 4: [0]=fiber_acc, [1]=eps_fixed, [2]=marg_mh_acc */
) {
    init_sym79();
    int Lc = L / 2;
    box_t Bf, Bc; box_init(&Bf, L); box_init(&Bc, Lc);
    f2c_t f2c; build_f2c_table(&Bf, &Bc, &f2c);
    rng_t rng; rng_seed(&rng, seed);

    G4 *U    = (G4*)malloc((size_t)Bf.E * sizeof(G4));
    G4 *Ufib = (G4*)malloc((size_t)Bf.E * sizeof(G4));
    G4 *V    = (G4*)malloc((size_t)Bc.E * sizeof(G4));
    G4 *Bcur = (G4*)malloc((size_t)Bc.E * sizeof(G4));
    G4 *Btmp = (G4*)malloc((size_t)Bc.E * sizeof(G4));
    double *Pf    = (double*)malloc((size_t)(6 * Bf.N) * sizeof(double));
    double *Pffib = (double*)malloc((size_t)(6 * Bf.N) * sizeof(double));

    for (int e = 0; e < Bf.E; e++) U[e] = ordered_start ? g_id() : g_sample_haar(grp, &rng);
    init_ptau_cache(&Bf, grp, U, Pf);

    int is_wilson = (fabs(beta8[0] - beta8[1]) < 1e-12);
    for (int i = 2; i < 8; i++) if (fabs(beta8[i]) > 1e-12) is_wilson = 0;
    int sh1[16][2], ns1 = get_manhattan_shifts_full(L, 1, sh1);
    int use_d1 = (fabs(beta8[7]) > 1e-12);

    double mh_a = 0.0; int mh_c = 0;
    for (int sw = 0; sw < n_therm; sw++) {
        if (is_wilson) {
            box_sweep(&Bf, grp, beta8[0], U, &rng, 0);
            if (grp == 0 || grp == 1) box_sweep(&Bf, grp, beta8[0], U, &rng, 1);
        } else sweep_eff8_action(&Bf, grp, beta8, tb_in_sp, tb_in_tm, U, Pf, &rng, &mh_a, &mh_c);
    }

    /* Pre-calibrate fixed eps on a throwaway copy so production fiber chain is 100% time-homogeneous! */
    double dg_tmp[8] = {0};
    block_sym27_with_diag(&Bf, &Bc, grp, kp_sp, kp_tm, U, V, &rng, dg_tmp);
    memcpy(Ufib, U, (size_t)Bf.E * sizeof(G4));
    init_ptau_cache(&Bf, grp, Ufib, Pffib);
    for (int ec = 0; ec < Bc.E; ec++) Bcur[ec] = eval_coarse_B_single(&Bf, &Bc, grp, Ufib, ec/4, ec%4);
    double eps = fmin(1.6, fmax(0.12, 1.2 / sqrt(fmax(beta8[0], 0.3) + 0.1 * kp_sp)));
    for (int cal = 0; cal < 16; cal++) {
        double r = do_one_cond_fiber_sweep(&Bf, &Bc, &f2c, grp, beta8, tb_in_sp, tb_in_tm,
                                           kp_sp, kp_tm, eps, use_d1, sh1, ns1, Ufib, V, Bcur, Btmp, Pffib, &rng);
        if (r > 0.58) eps = fmin(2.4, eps * 1.18);
        else if (r < 0.42) eps = fmax(0.03, eps * 0.85);
    }

    /* Production outer loop (fixed eps -> exact detailed balance!) */
    mh_a = 0.0; mh_c = 0;
    double fib_acc_sum = 0.0; int fib_acc_cnt = 0;
    for (int io = 0; io < n_outer; io++) {
        for (int k = 0; k < n_outer_sep; k++) {
            if (is_wilson) {
                box_sweep(&Bf, grp, beta8[0], U, &rng, 0);
                if (grp == 0 || grp == 1) box_sweep(&Bf, grp, beta8[0], U, &rng, 1);
            } else sweep_eff8_action(&Bf, grp, beta8, tb_in_sp, tb_in_tm, U, Pf, &rng, &mh_a, &mh_c);
        }
        double *row = out_samples + io * 32;
        /* U^(0) */
        measure_etavar_8obs(&Bf, grp, U, row + 0);
        /* V ~ P(V | U^(0)) */
        block_sym27_with_diag(&Bf, &Bc, grp, kp_sp, kp_tm, U, V, &rng, dg_tmp);
        measure_etavar_8obs(&Bc, grp, V, row + 24);
        /* Copy U^(0) -> Ufib and evolve strictly inside P(. | V) */
        memcpy(Ufib, U, (size_t)Bf.E * sizeof(G4));
        init_ptau_cache(&Bf, grp, Ufib, Pffib);
        for (int ec = 0; ec < Bc.E; ec++) Bcur[ec] = eval_coarse_B_single(&Bf, &Bc, grp, Ufib, ec/4, ec%4);
        for (int t = 0; t < n_fiber_sep; t++) {
            fib_acc_sum += do_one_cond_fiber_sweep(&Bf, &Bc, &f2c, grp, beta8, tb_in_sp, tb_in_tm,
                                                   kp_sp, kp_tm, eps, use_d1, sh1, ns1, Ufib, V, Bcur, Btmp, Pffib, &rng);
            fib_acc_cnt++;
        }
        measure_etavar_8obs(&Bf, grp, Ufib, row + 8);
        for (int t = 0; t < n_fiber_sep; t++) {
            fib_acc_sum += do_one_cond_fiber_sweep(&Bf, &Bc, &f2c, grp, beta8, tb_in_sp, tb_in_tm,
                                                   kp_sp, kp_tm, eps, use_d1, sh1, ns1, Ufib, V, Bcur, Btmp, Pffib, &rng);
            fib_acc_cnt++;
        }
        measure_etavar_8obs(&Bf, grp, Ufib, row + 16);
    }

    out_meta[0] = (fib_acc_cnt > 0) ? (fib_acc_sum / (double)fib_acc_cnt) : 0.0;
    out_meta[1] = eps;
    out_meta[2] = (mh_c > 0) ? (mh_a / (double)mh_c) : 1.0;
    out_meta[3] = 0.0;
    free(U); free(Ufib); free(V); free(Bcur); free(Btmp); free(Pf); free(Pffib);
    free(f2c.offs); free(f2c.clist);
    box_free(&Bf); box_free(&Bc);
}
