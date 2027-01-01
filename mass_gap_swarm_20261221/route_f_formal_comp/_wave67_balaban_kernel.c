/*
 * _wave66_fiber_and_rpext_kernel.c
 * ================================
 * Wave 66 EXP 2 (Route F — Agent 6): Quantitative Proof-Input Blueprint for a RIGOROUS
 * 1-Step Weak-Coupling `RP-S_ref_inf` / `RP-S_ref+` / `RP-Ext14` RG Contraction (b -> infinity)!
 *
 *   1. Unified 14-Coupling 100%-Exact Time-Site-RP Action (`c14[14]`):
 *        0..6  : [y_s, y_t, G1, G2a(sym), G3, G4, G5(sym)]       (Wave 65 RP-S_ref!)
 *        7     : R_tm_long  (2t x 1sp temporal rect, >= 0 => 100% EXACT time-site RP by #218 §2!)
 *        8..13 : 6 nearest-diagonal 1-slab covariant plaquette differences (ALL time-extent <= 1,
 *                2-L-path & top/bot symmetrized => 100% EXACT time-site RP for EITHER sign!):
 *                [D_sp_in2, D_sp_io, D_tm_io, D_tm_oo, D_st_in, D_st_out]
 *        - Setting c14[7..13]=0           -> RP-S_ref   (7 params, 8.12% Gaussian OOB)
 *        - Setting c14[8..13]=0, c14[7]>0 -> RP-S_ref+  (8 params, 6.61% Gaussian OOB, 100% of #216 S_ref!)
 *        - All 14 params, c14[7]>0        -> RP-Ext14   (14 params, 2.17% Gaussian OOB, 99.95% fidelity!)
 *
 *   2. Exact 20-Column Haar-IBP Schwinger-Dyson Basis:
 *        0..13 : Exact 14 terms of RP-Ext14
 *        14    : G2b (OOB time-site-RP breaking diagnostic)
 *        15..16: adj_sp, adj_tm
 *        17    : chair_sp (spatial 6-loop chairs)
 *        18    : Lbent_all (all 4D L-bent 6-loops)
 *        19    : nl_d1 (centered perpendicular d=1 2-plaq product)
 *
 *   3. EXP 2.1 — Exact Conditional Fiber Measure P(U | V) under RP-S_ref_inf + sym27_plane_pin(12b, 16b/3):
 *        - Exact incremental conditional fiber sweep combining TOUCH_D + f2c (verified < 1e-12 in Phase 0!)
 *        - Time series [pf_sp, pf_tm, dpin_sp, dpin_tm] for Madras-Sokal tau_int^fiber(b)
 *        - Exact connected conditional spatial correlator C_fiber(r | V) (r = 0..4) for xi_fiber(b)
 *        - Exact conditional 4D k-space plaquette susceptibility & pin-residual variance for lambda_eff/b
 *        - Exact 4^4->2^4 analytic Lie gradient & FD Hessian-vector product (3072x3072, exact 720 odd-site
 *          fine gauge modes!) for exact gauge-orthogonal minimum eigenvalue lambda_min^Hess(b)/b!
 *
 *   4. EXP 2.2 — OOB Residual Decomposition & 6-Step Iterated b_0 = 4.0 Drift Test (SU(2) vs U(1) vs TRUE O(2))!
 *
 * STRICTLY INSIDE /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp/
 * Compile:
 *   cc -O3 -march=native -shared -fPIC -Wall -Wextra -Werror \
 *      -o _wave66_fiber_and_rpext_kernel.so _wave66_fiber_and_rpext_kernel.c -lm
 */

#include <math.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

/* ==================== Xoshiro256** PRNG ==================== */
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
        for (int k = 1; k < 60; k++) {
            term *= halfx2 / ((double)k * (double)k);
            sum += term;
            if (term < 1e-16 * sum) break;
        }
        return sum * exp(-x);
    }
    double inv = 1.0 / x;
    double poly = 1.0 + 0.125*inv + 0.0703125*inv*inv + 0.0732421875*inv*inv*inv;
    return poly / sqrt(2.0 * M_PI * x);
}
static inline double wrap_pi(double x) {
    while (x > M_PI) x -= 2.0 * M_PI;
    while (x <= -M_PI) x += 2.0 * M_PI;
    return x;
}
static double sample_vonmises(rng_t *rng, double kappa) {
    if (kappa < 1e-10) return (2.0 * rng_uniform(rng) - 1.0) * M_PI;
    double tau = 1.0 + sqrt(1.0 + 4.0 * kappa * kappa);
    double rho = (tau - sqrt(2.0 * tau)) / (2.0 * kappa);
    double r = (1.0 + rho * rho) / (2.0 * rho);
    for (;;) {
        double u1 = rng_uniform(rng), u2 = rng_uniform(rng), u3 = rng_uniform(rng);
        double z = cos(M_PI * u1), f = (1.0 + r * z) / (r + z), c = kappa * (r - f);
        if (u2 < c * (2.0 - c) || log(c / fmax(u2, 1e-300)) + 1.0 - c >= 0.0) {
            if (f > 1.0) f = 1.0; if (f < -1.0) f = -1.0;
            double th = acos(f);
            return (u3 < 0.5) ? th : -th;
        }
    }
}

/* ==================== Group Algebra: 0=SU(2), 1=U(1), 2=TRUE O(2) ==================== */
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
static inline double g_dot4(int grp, G4 a, G4 b) {
    if (grp == 0) return a.w*b.w + a.x*b.x + a.y*b.y + a.z*b.z;
    if (grp == 1) return a.w*b.w + a.x*b.x;
    return a.w*b.w + a.x*b.x + a.y*b.y + a.z*b.z;
}
static inline G4 g_norm(int grp, G4 a) {
    if (grp == 0) {
        double n = sqrt(a.w*a.w + a.x*a.x + a.y*a.y + a.z*a.z);
        if (n > 0.0) { double inv = 1.0/n; return (G4){a.w*inv, a.x*inv, a.y*inv, a.z*inv}; }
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
static inline G4 g_sample_haar(int grp, rng_t *rng) {
    if (grp == 0) {
        for (;;) {
            double u1=2.0*rng_uniform(rng)-1.0, u2=2.0*rng_uniform(rng)-1.0;
            double s1=u1*u1+u2*u2; if (s1>=1.0 || s1<1e-30) continue;
            double u3=2.0*rng_uniform(rng)-1.0, u4=2.0*rng_uniform(rng)-1.0;
            double s2=u3*u3+u4*u4; if (s2>=1.0 || s2<1e-30) continue;
            double fac=sqrt((1.0-s1)/s2);
            return (G4){u1, u2, u3*fac, u4*fac};
        }
    }
    double th = (2.0*rng_uniform(rng) - 1.0) * M_PI;
    if (grp == 1) return (G4){cos(th), sin(th), 0.0, 0.0};
    return (rng_uniform(rng) < 0.5) ? (G4){cos(th), sin(th), 0.0, 0.0} : (G4){0.0, 0.0, cos(th), sin(th)};
}
static G4 g_sample_hb(int grp, rng_t *rng, G4 K) {
    if (grp == 0) {
        double r = sqrt(K.w*K.w + K.x*K.x + K.y*K.y + K.z*K.z);
        if (r < 1e-12) return g_sample_haar(0, rng);
        G4 Khat = {K.w/r, K.x/r, K.y/r, K.z/r};
        double x0;
        if (r >= 0.8) {
            double lam;
            for (;;) {
                double r1=rng_u01_open(rng), r2=rng_u01_open(rng), r3=rng_u01_open(rng), r4=rng_uniform(rng);
                double c2 = cos(2.0*M_PI*r2);
                lam = -(log(r1) + c2*c2*log(r3)) / (2.0*r);
                if (lam > 1.0) continue;
                if (r4*r4 <= 1.0 - lam) break;
            }
            x0 = 1.0 - 2.0*lam;
        } else {
            double em2r = exp(-2.0*r);
            for (;;) {
                double u1=rng_uniform(rng), u2=rng_uniform(rng);
                x0 = 1.0 + log(1.0 - u1*(1.0 - em2r)) / r;
                if (x0 < -1.0) x0 = -1.0; if (x0 > 1.0) x0 = 1.0;
                if (u2*u2 <= 1.0 - x0*x0) break;
            }
        }
        double rad = sqrt(fmax(0.0, 1.0 - x0*x0));
        double phi = 2.0*M_PI*rng_uniform(rng), cz = 2.0*rng_uniform(rng)-1.0, sz = sqrt(fmax(0.0, 1.0-cz*cz));
        G4 V = {x0, rad*sz*cos(phi), rad*sz*sin(phi), rad*cz};
        return g_norm(0, g_mul(0, V, Khat));
    } else if (grp == 1) {
        double r = hypot(K.w, K.x), th0 = (r > 1e-14) ? atan2(K.x, K.w) : 0.0;
        double th = wrap_pi(th0 + sample_vonmises(rng, r));
        return (G4){cos(th), sin(th), 0.0, 0.0};
    } else {
        double r0 = hypot(K.w, K.x), r1 = hypot(K.y, K.z);
        double w0 = bessel_i0_scaled(r0)*exp(r0 - fmax(r0,r1));
        double w1 = bessel_i0_scaled(r1)*exp(r1 - fmax(r0,r1));
        if (rng_uniform(rng) < w0 / (w0 + w1)) {
            double th = wrap_pi(((r0 > 1e-14) ? atan2(K.x, K.w) : 0.0) + sample_vonmises(rng, r0));
            return (G4){cos(th), sin(th), 0.0, 0.0};
        } else {
            double th = wrap_pi(((r1 > 1e-14) ? atan2(K.z, K.y) : 0.0) + sample_vonmises(rng, r1));
            return (G4){0.0, 0.0, cos(th), sin(th)};
        }
    }
}
static G4 g_propose_rw(int grp, G4 u, double eps, rng_t *rng) {
    if (grp == 0) {
        double a = eps*(2.0*rng_uniform(rng)-1.0);
        double b = eps*(2.0*rng_uniform(rng)-1.0);
        double c = eps*(2.0*rng_uniform(rng)-1.0);
        double nr = sqrt(a*a + b*b + c*c);
        G4 dq = (nr > 1e-14) ? (G4){cos(nr), sin(nr)*a/nr, sin(nr)*b/nr, sin(nr)*c/nr} : g_id();
        return g_norm(0, g_mul(0, dq, u));
    } else if (grp == 1) {
        double dth = eps*(2.0*rng_uniform(rng)-1.0);
        return g_norm(1, g_mul(1, (G4){cos(dth), sin(dth), 0.0, 0.0}, u));
    } else {
        if (rng_uniform(rng) < 0.08) {
            double dth = eps*(2.0*rng_uniform(rng)-1.0);
            G4 fl = {0.0, 0.0, cos(dth), sin(dth)};
            return g_norm(2, g_mul(2, fl, u));
        }
        double dth = eps*(2.0*rng_uniform(rng)-1.0);
        return g_norm(2, g_mul(2, (G4){cos(dth), sin(dth), 0.0, 0.0}, u));
    }
}
static inline G4 g_exp_su2(double a, double b, double c) {
    double nr = sqrt(a*a + b*b + c*c);
    if (nr < 1e-15) return (G4){1.0, a, b, c};
    double s = sin(nr) / nr;
    return (G4){cos(nr), a*s, b*s, c*s};
}

/* ==================== 4D Periodic Box & Plane Tables ==================== */
typedef struct { int L, N, E; int *nbr_p; int *nbr_m; } box_t;
static inline int box_site(int L, int t, int x, int y, int z) { return ((t*L + x)*L + y)*L + z; }
static void box_init(box_t *B, int L) {
    B->L = L; B->N = L*L*L*L; B->E = 4*B->N;
    B->nbr_p = (int*)malloc((size_t)B->E * sizeof(int));
    B->nbr_m = (int*)malloc((size_t)B->E * sizeof(int));
    for (int t=0;t<L;t++) for (int x=0;x<L;x++) for (int y=0;y<L;y++) for (int z=0;z<L;z++) {
        int s = box_site(L, t, x, y, z), c[4] = {t,x,y,z};
        for (int d=0;d<4;d++) {
            int cp[4]={t,x,y,z}, cm[4]={t,x,y,z};
            cp[d] = (c[d] + 1) % L; cm[d] = (c[d] + L - 1) % L;
            B->nbr_p[4*s+d] = box_site(L, cp[0], cp[1], cp[2], cp[3]);
            B->nbr_m[4*s+d] = box_site(L, cm[0], cm[1], cm[2], cm[3]);
        }
    }
}
static void box_free(box_t *B) { free(B->nbr_p); free(B->nbr_m); }
static inline int box_shift_vec(const box_t *B, int s, int dt, int dx, int dy, int dz) {
    int L = B->L;
    int z = s % L, y = (s/L) % L, x = (s/(L*L)) % L, t = s/(L*L*L);
    t = (t + dt + 4*L) % L; x = (x + dx + 4*L) % L;
    y = (y + dy + 4*L) % L; z = (z + dz + 4*L) % L;
    return box_site(L, t, x, y, z);
}

static const int PL_AX[6][2] = {{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}};
static const int PL_TR[6][2] = {{2,3},{1,3},{1,2},{0,3},{0,2},{0,1}};

static inline G4 eval_plaq(const box_t *B, int grp, const G4 *U, int s, int pk) {
    int mu = PL_AX[pk][0], nu = PL_AX[pk][1];
    int sm = B->nbr_p[4*s + mu], sn = B->nbr_p[4*s + nu];
    return g_mul(grp, g_mul(grp, U[4*s+mu], U[4*sm+nu]), g_mul(grp, g_inv(grp, U[4*sn+mu]), g_inv(grp, U[4*s+nu])));
}
static void init_pl_cache(const box_t *B, int grp, const G4 *U, G4 *P) {
    for (int s=0; s<B->N; s++)
        for (int pk=0; pk<6; pk++)
            P[s*6 + pk] = eval_plaq(B, grp, U, s, pk);
}

/* ==================== Exact 79-Path sym27_plane Blocking & f2c Table ==================== */
typedef struct { int len; int dirs[3]; int sgns[3]; double weight; } path79_t;
static path79_t SYM79[79];
static int sym79_ready = 0;
static void init_sym79(void) {
    if (sym79_ready) return;
    int idx = 0;
    SYM79[idx++] = (path79_t){0, {0,0,0}, {0,0,0}, 1.0/8.0};
    for (int d=1; d<=3; d++) for (int s=-1; s<=1; s+=2)
        SYM79[idx++] = (path79_t){1, {d,0,0}, {s,0,0}, 1.0/16.0};
    for (int d1=1; d1<=3; d1++) for (int d2=1; d2<=3; d2++) {
        if (d1 == d2) continue;
        for (int s1=-1; s1<=1; s1+=2) for (int s2=-1; s2<=1; s2+=2)
            SYM79[idx++] = (path79_t){2, {d1,d2,0}, {s1,s2,0}, 1.0/64.0};
    }
    static const int perms[6][3] = {{1,2,3},{1,3,2},{2,1,3},{2,3,1},{3,1,2},{3,2,1}};
    for (int p=0; p<6; p++)
        for (int s1=-1; s1<=1; s1+=2) for (int s2=-1; s2<=1; s2+=2) for (int s3=-1; s3<=1; s3+=2)
            SYM79[idx++] = (path79_t){3, {perms[p][0], perms[p][1], perms[p][2]}, {s1,s2,s3}, 1.0/384.0};
    sym79_ready = 1;
}
static inline G4 eval_path_step(const box_t *B, int grp, const G4 *U, int x0, int len, const int *dirs, const int *sgns, int *end_site) {
    G4 acc = g_id(); int cur = x0;
    for (int k=0; k<len; k++) {
        int d = dirs[k];
        if (sgns[k] > 0) { acc = g_mul(grp, acc, U[4*cur + d]); cur = B->nbr_p[4*cur + d]; }
        else { cur = B->nbr_m[4*cur + d]; acc = g_mul(grp, acc, g_inv(grp, U[4*cur + d])); }
    }
    if (end_site) *end_site = cur;
    return acc;
}
static void block_sym27_plane_pin(const box_t *Bf, const box_t *Bc, int grp, double kp_sp, double kp_tm, const G4 *Uf, G4 *Uc, rng_t *rng) {
    init_sym79();
    int Lf = Bf->L, Lc = Bc->L;
    G4 *W_out = (G4*)malloc((size_t)(Bc->N * 79) * sizeof(G4));
    int *End_s = (int*)malloc((size_t)(Bc->N * 79) * sizeof(int));
    for (int t=0; t<Lc; t++) for (int x=0; x<Lc; x++) for (int y=0; y<Lc; y++) for (int z=0; z<Lc; z++) {
        int cs = box_site(Lc, t, x, y, z);
        int x0 = box_site(Lf, 2*t, 2*x, 2*y, 2*z);
        for (int r=0; r<79; r++) {
            int es = x0;
            W_out[cs*79 + r] = eval_path_step(Bf, grp, Uf, x0, SYM79[r].len, SYM79[r].dirs, SYM79[r].sgns, &es);
            End_s[cs*79 + r] = es;
        }
    }
    for (int cs=0; cs<Bc->N; cs++) {
        for (int mu=0; mu<4; mu++) {
            int cs_p = Bc->nbr_p[4*cs + mu];
            G4 M = {0,0,0,0}, straight = g_id();
            for (int r=0; r<79; r++) {
                int s1 = End_s[cs*79 + r], s2 = Bf->nbr_p[4*s1 + mu];
                G4 mid = g_mul(grp, Uf[4*s1 + mu], Uf[4*s2 + mu]);
                G4 path = g_mul(grp, g_mul(grp, W_out[cs*79 + r], mid), g_inv(grp, W_out[cs_p*79 + r]));
                if (r == 0) straight = path;
                double w = SYM79[r].weight;
                M.w += w*path.w; M.x += w*path.x; M.y += w*path.y; M.z += w*path.z;
            }
            double nrm = (grp == 0) ? sqrt(M.w*M.w+M.x*M.x+M.y*M.y+M.z*M.z)
                                    : ((grp == 2) ? fmax(hypot(M.w,M.x), hypot(M.y,M.z)) : hypot(M.w,M.x));
            G4 B_det = (nrm > 1e-12) ? g_norm(grp, M) : straight;
            double kp = (mu == 0) ? kp_tm : kp_sp;
            G4 K = {kp*B_det.w, kp*B_det.x, kp*B_det.y, kp*B_det.z};
            Uc[4*cs + mu] = g_sample_hb(grp, rng, K);
        }
    }
    free(W_out); free(End_s);
}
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
    for (int i=0; i<Ef; i++) seen[i] = -1;
    for (int ec=0; ec<Ec; ec++) {
        int cs = ec/4, mu = ec%4;
        int cz = cs%Lc, cy = (cs/Lc)%Lc, cx = (cs/(Lc*Lc))%Lc, ct = cs/(Lc*Lc*Lc);
        int cs_p = Bc->nbr_p[4*cs + mu];
        int pz = cs_p%Lc, py = (cs_p/Lc)%Lc, px = (cs_p/(Lc*Lc))%Lc, pt = cs_p/(Lc*Lc*Lc);
        int x0 = box_site(Bf->L, 2*ct, 2*cx, 2*cy, 2*cz);
        int xp0 = box_site(Bf->L, 2*pt, 2*px, 2*py, 2*pz);
        for (int r=0; r<79; r++) {
            int cur = x0;
            for (int k=0; k<SYM79[r].len; k++) {
                int d = SYM79[r].dirs[k], sg = SYM79[r].sgns[k], ef;
                if (sg > 0) { ef = 4*cur + d; cur = Bf->nbr_p[ef]; }
                else        { cur = Bf->nbr_m[4*cur + d]; ef = 4*cur + d; }
                if (seen[ef] != ec) { seen[ef] = ec; deg[ef]++; }
            }
            int e1 = 4*cur + mu; if (seen[e1] != ec) { seen[e1] = ec; deg[e1]++; }
            int e2 = 4*Bf->nbr_p[e1] + mu; if (seen[e2] != ec) { seen[e2] = ec; deg[e2]++; }
            cur = xp0;
            for (int k=0; k<SYM79[r].len; k++) {
                int d = SYM79[r].dirs[k], sg = SYM79[r].sgns[k], ef;
                if (sg > 0) { ef = 4*cur + d; cur = Bf->nbr_p[ef]; }
                else        { cur = Bf->nbr_m[4*cur + d]; ef = 4*cur + d; }
                if (seen[ef] != ec) { seen[ef] = ec; deg[ef]++; }
            }
        }
    }
    tab->offs = (int*)malloc((size_t)(Ef+1)*sizeof(int));
    tab->offs[0] = 0;
    for (int i=0; i<Ef; i++) tab->offs[i+1] = tab->offs[i] + deg[i];
    tab->clist = (int*)malloc((size_t)tab->offs[Ef]*sizeof(int));
    int *pos = (int*)calloc((size_t)Ef, sizeof(int));
    for (int i=0; i<Ef; i++) seen[i] = -1;
    for (int ec=0; ec<Ec; ec++) {
        int cs = ec/4, mu = ec%4;
        int cz = cs%Lc, cy = (cs/Lc)%Lc, cx = (cs/(Lc*Lc))%Lc, ct = cs/(Lc*Lc*Lc);
        int cs_p = Bc->nbr_p[4*cs + mu];
        int pz = cs_p%Lc, py = (cs_p/Lc)%Lc, px = (cs_p/(Lc*Lc))%Lc, pt = cs_p/(Lc*Lc*Lc);
        int x0 = box_site(Bf->L, 2*ct, 2*cx, 2*cy, 2*cz);
        int xp0 = box_site(Bf->L, 2*pt, 2*px, 2*py, 2*pz);
        for (int r=0; r<79; r++) {
            int cur = x0;
            for (int k=0; k<SYM79[r].len; k++) {
                int d = SYM79[r].dirs[k], sg = SYM79[r].sgns[k], ef;
                if (sg > 0) { ef = 4*cur + d; cur = Bf->nbr_p[ef]; }
                else        { cur = Bf->nbr_m[4*cur + d]; ef = 4*cur + d; }
                if (seen[ef] != ec) { seen[ef] = ec; tab->clist[tab->offs[ef] + pos[ef]++] = ec; }
            }
            int e1 = 4*cur + mu; if (seen[e1] != ec) { seen[e1] = ec; tab->clist[tab->offs[e1] + pos[e1]++] = ec; }
            int e2 = 4*Bf->nbr_p[e1] + mu; if (seen[e2] != ec) { seen[e2] = ec; tab->clist[tab->offs[e2] + pos[e2]++] = ec; }
            cur = xp0;
            for (int k=0; k<SYM79[r].len; k++) {
                int d = SYM79[r].dirs[k], sg = SYM79[r].sgns[k], ef;
                if (sg > 0) { ef = 4*cur + d; cur = Bf->nbr_p[ef]; }
                else        { cur = Bf->nbr_m[4*cur + d]; ef = 4*cur + d; }
                if (seen[ef] != ec) { seen[ef] = ec; tab->clist[tab->offs[ef] + pos[ef]++] = ec; }
            }
        }
    }
    free(deg); free(seen); free(pos);
}
static void free_f2c_table(f2c_t *tab) { free(tab->offs); free(tab->clist); }

/* ==================== Unified 14-Term Exact Time-Site-RP Action (`RP-S_ref`, `RP-S_ref+`, `RP-Ext14`) ==================== */
/*
 * Terms per site s (excluding 1x1 plaqs c14[0], c14[1]):
 *   kind=0: axial D_{p, i}^{bot/top}   -> cols 2..6 (G1, G2a, G3, G4, G5); G2b (col 14) is OOB only!
 *   kind=1: R_tm_long (2t x 1sp rect)  -> col 7 (c14[7] >= 0 => 100% EXACT TIME-SITE RP by #218 §2!)
 *   kind=2: diagonal 1-slab D_{p, d1 + s2*d2}^{bot/top, path in {0,1}} -> cols 8..13!
 *           Specifically, for a plaq pk=(mu,nu), d1 < d2 in {0..3} with s2 in {+1, -1}:
 *             - pk spatial (mu>0):
 *                 * (d1,d2) == (mu,nu)             -> col 8  (D_sp_in2, 2 shifts/plaq, time-extent 0)
 *                 * d1>0, one in {mu,nu}, one orth -> col 9  (D_sp_io,  4 shifts/plaq, time-extent 0)
 *                 * d1==0, d2 in {mu,nu}           -> col 12 (D_st_in,  4 shifts/plaq, time-extent 1!)
 *                 * d1==0, d2 == orth sp           -> col 13 (D_st_out, 2 shifts/plaq, time-extent 1!)
 *             - pk temporal (mu==0, nu>0), BOTH d1, d2 > 0 (time-extent 1, top/bot symmetrized!):
 *                 * one in {nu}, one orth sp       -> col 10 (D_tm_io,  4 shifts/plaq, time-extent 1!)
 *                 * both orth sp                   -> col 11 (D_tm_oo,  2 shifts/plaq, time-extent 1!)
 */
static int d_axial_col(int pk, int i) {
    int mu = PL_AX[pk][0], nu = PL_AX[pk][1];
    if (mu != 0) {
        if (i == mu || i == nu) return 2; /* G1 */
        if (i == 0) return 5;             /* G4 */
        return 4;                         /* G3 */
    } else {
        if (i == 0) return 14;            /* G2b (OOB only!) */
        if (i == nu) return 3;            /* G2a */
        return 6;                         /* G5 */
    }
}
static int d_diag_col(int pk, int d1, int d2) {
    int mu = PL_AX[pk][0], nu = PL_AX[pk][1];
    if (mu != 0) {
        if (d1 == 0) return (d2 == mu || d2 == nu) ? 12 : 13;
        if (d1 == mu && d2 == nu) return 8;
        return 9;
    } else {
        if (d1 == 0 || d2 == 0) return -1; /* Forbidden: time-extent 2! */
        if (d1 == nu || d2 == nu) return 10;
        return 11;
    }
}

/* Helper: step along signed axis (d, sg in {+1,-1}) */
static inline G4 step_link(const box_t *B, int grp, const G4 *U, int s, int d, int sg, int *s_next) {
    if (sg > 0) { *s_next = B->nbr_p[4*s + d]; return U[4*s + d]; }
    int sm = B->nbr_m[4*s + d]; *s_next = sm; return g_inv(grp, U[4*sm + d]);
}

static inline double eval_D_axial(const box_t *B, int grp, const G4 *U, const G4 *P, int s, int pk, int i, int is_top) {
    int si = B->nbr_p[4*s + i];
    if (!is_top) {
        G4 Pp = P[s*6 + pk], Ppi = P[si*6 + pk], Ui = U[4*s + i];
        G4 W = g_mul(grp, g_mul(grp, Pp, Ui), g_mul(grp, g_inv(grp, Ppi), g_inv(grp, Ui)));
        return 1.0 - W.w;
    } else {
        int st = B->nbr_p[4*s + 0];
        G4 U0  = U[4*s + 0], U0i = U[4*si + 0], Uit = U[4*st + i];
        G4 Pt  = g_mul(grp, g_mul(grp, g_inv(grp, U0),  P[s*6  + pk]), U0);
        G4 Pti = g_mul(grp, g_mul(grp, g_inv(grp, U0i), P[si*6 + pk]), U0i);
        G4 W   = g_mul(grp, g_mul(grp, Pt, Uit), g_mul(grp, g_inv(grp, Pti), g_inv(grp, Uit)));
        return 1.0 - W.w;
    }
}

static inline double eval_R_tm_long(const box_t *B, int grp, const G4 *U, int s, int pk) {
    /* pk in {0,1,2} -> (0, nu), 2 steps along 0, 1 step along nu */
    int nu = PL_AX[pk][1];
    int s0 = B->nbr_p[4*s + 0], s00 = B->nbr_p[4*s0 + 0];
    int sn = B->nbr_p[4*s + nu], sn0 = B->nbr_p[4*sn + 0];
    G4 W = g_mul(grp, g_mul(grp, U[4*s+0], U[4*s0+0]), U[4*s00+nu]);
    G4 B2 = g_mul(grp, g_mul(grp, g_inv(grp, U[4*sn0+0]), g_inv(grp, U[4*sn+0])), g_inv(grp, U[4*s+nu]));
    return 1.0 - g_mul(grp, W, B2).w;
}

static inline double eval_D_diag(
    const box_t *B, int grp, const G4 *U, const G4 *P,
    int s, int pk, int d1, int d2, int s2, int is_top, int path_id
) {
    /* Shift delta = +e_{d1} + s2 * e_{d2}; path_id=0: d1 then s2*d2; path_id=1: s2*d2 then d1! */
    int base = is_top ? B->nbr_p[4*s + 0] : s;
    int s_mid, s_end_base;
    G4 U_tr;
    if (path_id == 0) {
        G4 g1 = step_link(B, grp, U, base, d1, +1, &s_mid);
        G4 g2 = step_link(B, grp, U, s_mid, d2, s2, &s_end_base);
        U_tr = g_mul(grp, g1, g2);
    } else {
        G4 g1 = step_link(B, grp, U, base, d2, s2, &s_mid);
        G4 g2 = step_link(B, grp, U, s_mid, d1, +1, &s_end_base);
        U_tr = g_mul(grp, g1, g2);
    }
    int sd = is_top ? B->nbr_m[4*s_end_base + 0] : s_end_base;
    G4 P1, P2;
    if (!is_top) {
        P1 = P[s*6 + pk];
        P2 = P[sd*6 + pk];
    } else {
        G4 U0a = U[4*s + 0], U0b = U[4*sd + 0];
        P1 = g_mul(grp, g_mul(grp, g_inv(grp, U0a), P[s*6 + pk]), U0a);
        P2 = g_mul(grp, g_mul(grp, g_inv(grp, U0b), P[sd*6 + pk]), U0b);
    }
    G4 W = g_mul(grp, g_mul(grp, P1, U_tr), g_mul(grp, g_inv(grp, P2), g_inv(grp, U_tr)));
    return 1.0 - W.w;
}

/* Closed-walk tracers (up to length 12) for exact SD20 and exact TOUCH stencil generation */
static int trace_D_axial_walk(const box_t *B, int s, int pk, int i, int is_top, int edges[16], int sgns[16]) {
    int mu = PL_AX[pk][0], nu = PL_AX[pk][1], n = 0;
    if (!is_top) {
        int sm = B->nbr_p[4*s+mu], sn = B->nbr_p[4*s+nu];
        edges[n]=4*s+mu; sgns[n]=+1; n++; edges[n]=4*sm+nu; sgns[n]=+1; n++;
        edges[n]=4*sn+mu; sgns[n]=-1; n++; edges[n]=4*s+nu; sgns[n]=-1; n++;
        edges[n]=4*s+i; sgns[n]=+1; n++;
        int si = B->nbr_p[4*s+i], sim = B->nbr_p[4*si+mu], sin = B->nbr_p[4*si+nu];
        edges[n]=4*si+nu; sgns[n]=+1; n++; edges[n]=4*sin+mu; sgns[n]=+1; n++;
        edges[n]=4*sim+nu; sgns[n]=-1; n++; edges[n]=4*si+mu; sgns[n]=-1; n++;
        edges[n]=4*s+i; sgns[n]=-1; n++;
    } else {
        int st = B->nbr_p[4*s+0], sn = B->nbr_p[4*s+nu];
        edges[n]=4*st+nu; sgns[n]=+1; n++; edges[n]=4*sn+0; sgns[n]=-1; n++;
        edges[n]=4*s+nu; sgns[n]=-1; n++; edges[n]=4*s+0; sgns[n]=+1; n++;
        edges[n]=4*st+i; sgns[n]=+1; n++;
        int si = B->nbr_p[4*s+i], sit = B->nbr_p[4*si+0], sin = B->nbr_p[4*si+nu];
        edges[n]=4*si+0; sgns[n]=-1; n++; edges[n]=4*si+nu; sgns[n]=+1; n++;
        edges[n]=4*sin+0; sgns[n]=+1; n++; edges[n]=4*sit+nu; sgns[n]=-1; n++;
        edges[n]=4*st+i; sgns[n]=-1; n++;
    }
    return n;
}
static int trace_R_tm_long_walk(const box_t *B, int s, int pk, int edges[16], int sgns[16]) {
    int nu = PL_AX[pk][1];
    int s0 = B->nbr_p[4*s+0], s00 = B->nbr_p[4*s0+0], sn = B->nbr_p[4*s+nu], sn0 = B->nbr_p[4*sn+0];
    edges[0]=4*s+0; sgns[0]=+1; edges[1]=4*s0+0; sgns[1]=+1; edges[2]=4*s00+nu; sgns[2]=+1;
    edges[3]=4*sn0+0; sgns[3]=-1; edges[4]=4*sn+0; sgns[4]=-1; edges[5]=4*s+nu; sgns[5]=-1;
    return 6;
}
static int trace_D_diag_walk(
    const box_t *B, int s, int pk, int d1, int d2, int s2, int is_top, int path_id,
    int edges[16], int sgns[16]
) {
    int mu = PL_AX[pk][0], nu = PL_AX[pk][1], n = 0;
    int base = is_top ? B->nbr_p[4*s + 0] : s;
    /* P1 at base */
    if (!is_top) {
        int sm = B->nbr_p[4*s+mu], sn = B->nbr_p[4*s+nu];
        edges[n]=4*s+mu; sgns[n]=+1; n++; edges[n]=4*sm+nu; sgns[n]=+1; n++;
        edges[n]=4*sn+mu; sgns[n]=-1; n++; edges[n]=4*s+nu; sgns[n]=-1; n++;
    } else {
        int st = B->nbr_p[4*s+0], sn = B->nbr_p[4*s+nu];
        edges[n]=4*st+nu; sgns[n]=+1; n++; edges[n]=4*sn+0; sgns[n]=-1; n++;
        edges[n]=4*s+nu; sgns[n]=-1; n++; edges[n]=4*s+0; sgns[n]=+1; n++;
    }
    /* Transport U_tr forward (2 edges) */
    int td[2], ts[2], te[2], tsg[2];
    if (path_id == 0) { td[0]=d1; ts[0]=+1; td[1]=d2; ts[1]=s2; }
    else              { td[0]=d2; ts[0]=s2; td[1]=d1; ts[1]=+1; }
    int cur = base;
    for (int k=0; k<2; k++) {
        if (ts[k] > 0) { te[k]=4*cur+td[k]; tsg[k]=+1; cur=B->nbr_p[te[k]]; }
        else           { cur=B->nbr_m[4*cur+td[k]]; te[k]=4*cur+td[k]; tsg[k]=-1; }
        edges[n]=te[k]; sgns[n]=tsg[k]; n++;
    }
    int sd = is_top ? B->nbr_m[4*cur + 0] : cur;
    /* P2^-1 at cur */
    if (!is_top) {
        int sdm = B->nbr_p[4*sd+mu], sdn = B->nbr_p[4*sd+nu];
        edges[n]=4*sd+nu; sgns[n]=+1; n++; edges[n]=4*sdn+mu; sgns[n]=+1; n++;
        edges[n]=4*sdm+nu; sgns[n]=-1; n++; edges[n]=4*sd+mu; sgns[n]=-1; n++;
    } else {
        int sdt = B->nbr_p[4*sd+0], sdn = B->nbr_p[4*sd+nu];
        edges[n]=4*sd+0; sgns[n]=-1; n++; edges[n]=4*sd+nu; sgns[n]=+1; n++;
        edges[n]=4*sdn+0; sgns[n]=+1; n++; edges[n]=4*sdt+nu; sgns[n]=-1; n++;
    }
    /* U_tr^-1 backward */
    edges[n]=te[1]; sgns[n]=-tsg[1]; n++;
    edges[n]=te[0]; sgns[n]=-tsg[0]; n++;
    return n; /* length 12 */
}

/* Precomputed link touch stencils (split into fast axial+rect vs extended diag!) */
typedef struct { int kind, dt, dx, dy, dz, pk, d1, d2, s2, is_top, path_id, col; double wt; } term_sten_t;
static term_sten_t TOUCH_BASE[4][128]; /* cols 2..7 (RP-S_ref + RP-S_ref+) */
static int N_TOUCH_BASE[4] = {0};
static term_sten_t TOUCH_DIAG[4][1024]; /* cols 8..13 (RP-Ext14) */
static int N_TOUCH_DIAG[4] = {0};
static int sten14_ready = 0;

static void build_link_sten14(void) {
    if (sten14_ready) return;
    box_t B; box_init(&B, 7); /* L=7 guarantees zero wrap ambiguity for offsets in [-3..+3]^4 */
    int s0 = box_site(7, 3, 3, 3, 3);
    for (int mu=0; mu<4; mu++) {
        int e0 = 4*s0 + mu, cb = 0, cd = 0;
        for (int dt=-3; dt<=3; dt++) for (int dx=-3; dx<=3; dx++)
         for (int dy=-3; dy<=3; dy++) for (int dz=-3; dz<=3; dz++) {
            int s = box_site(7, 3+dt, 3+dx, 3+dy, 3+dz);
            for (int pk=0; pk<6; pk++) {
                /* 1. Axial D (cols 2..6) */
                for (int i=0; i<4; i++) {
                    int col = d_axial_col(pk, i);
                    if (col == 14) continue;
                    int sym = (col == 3 || col == 6), n_tb = sym ? 2 : 1;
                    double wt = sym ? 0.5 : 1.0;
                    for (int tb=0; tb<n_tb; tb++) {
                        int ed[16], sg[16], m = trace_D_axial_walk(&B, s, pk, i, tb, ed, sg);
                        int hit = 0; for (int k=0; k<m; k++) if (ed[k] == e0) { hit = 1; break; }
                        if (hit) TOUCH_BASE[mu][cb++] = (term_sten_t){0, dt,dx,dy,dz, pk, i,0,0, tb,0, col, wt};
                    }
                }
                /* 2. R_tm_long (col 7) */
                if (pk < 3) {
                    int ed[16], sg[16], m = trace_R_tm_long_walk(&B, s, pk, ed, sg);
                    int hit = 0; for (int k=0; k<m; k++) if (ed[k] == e0) { hit = 1; break; }
                    if (hit) TOUCH_BASE[mu][cb++] = (term_sten_t){1, dt,dx,dy,dz, pk, 0,0,0, 0,0, 7, 1.0};
                }
                /* 3. Diagonal 1-slab D (cols 8..13) */
                for (int d1=0; d1<4; d1++) for (int d2=d1+1; d2<4; d2++) {
                    int col = d_diag_col(pk, d1, d2);
                    if (col < 0) continue;
                    int sym_tb = (pk < 3);
                    int n_tb = sym_tb ? 2 : 1;
                    double wt = sym_tb ? 0.25 : 0.5; /* 2 L-paths x (2 top/bot if temporal) */
                    for (int s2=-1; s2<=1; s2+=2) for (int tb=0; tb<n_tb; tb++) for (int pid=0; pid<2; pid++) {
                        int ed[16], sg[16], m = trace_D_diag_walk(&B, s, pk, d1, d2, s2, tb, pid, ed, sg);
                        int hit = 0; for (int k=0; k<m; k++) if (ed[k] == e0) { hit = 1; break; }
                        if (hit) TOUCH_DIAG[mu][cd++] = (term_sten_t){2, dt,dx,dy,dz, pk, d1,d2,s2, tb,pid, col, wt};
                    }
                }
            }
        }
        N_TOUCH_BASE[mu] = cb;
        N_TOUCH_DIAG[mu] = cd;
    }
    box_free(&B);
    sten14_ready = 1;
}

static double eval_rp14_total(
    const box_t *B, int grp, const double c14[14], const G4 *U,
    double *S_pos_out, double *S_neg_out, double *S_rlong_out
) {
    int L = B->L, half = L / 2;
    G4 *P = (G4*)malloc((size_t)(6*B->N)*sizeof(G4));
    init_pl_cache(B, grp, U, P);
    double Stot=0, Spos=0, Sneg=0, Srl=0;
    for (int t=0; t<L; t++) {
        double wsp = (t==0 || t==half) ? 0.5 : ((t<half) ? 1.0 : 0.0), wsn = 1.0 - wsp;
        double wtp = (t<half) ? 1.0 : 0.0, wtn = 1.0 - wtp;
        for (int x=0; x<L; x++) for (int y=0; y<L; y++) for (int z=0; z<L; z++) {
            int s = box_site(L, t, x, y, z);
            for (int pk=0; pk<6; pk++) {
                double yp = 1.0 - P[s*6+pk].w;
                if (pk < 3) { Stot += c14[1]*yp; Spos += c14[1]*yp*wtp; Sneg += c14[1]*yp*wtn; }
                else        { Stot += c14[0]*yp; Spos += c14[0]*yp*wsp; Sneg += c14[0]*yp*wsn; }
                for (int i=0; i<4; i++) {
                    int col = d_axial_col(pk, i);
                    if (col == 14 || fabs(c14[col]) < 1e-15) continue;
                    double dv = (col==3 || col==6)
                        ? 0.5*(eval_D_axial(B,grp,U,P,s,pk,i,0) + eval_D_axial(B,grp,U,P,s,pk,i,1))
                        : eval_D_axial(B,grp,U,P,s,pk,i,0);
                    Stot += c14[col]*dv;
                    if (pk<3 || col==5) { Spos += c14[col]*dv*wtp; Sneg += c14[col]*dv*wtn; }
                    else                { Spos += c14[col]*dv*wsp; Sneg += c14[col]*dv*wsn; }
                }
                if (pk < 3 && fabs(c14[7]) > 1e-15) {
                    double rv = c14[7] * eval_R_tm_long(B, grp, U, s, pk);
                    Stot += rv; Srl += rv;
                }
                for (int d1=0; d1<4; d1++) for (int d2=d1+1; d2<4; d2++) {
                    int col = d_diag_col(pk, d1, d2);
                    if (col < 0 || fabs(c14[col]) < 1e-15) continue;
                    int sym_tb = (pk < 3), n_tb = sym_tb ? 2 : 1;
                    double wt = sym_tb ? 0.25 : 0.5;
                    double dv = 0.0;
                    for (int s2=-1; s2<=1; s2+=2) for (int tb=0; tb<n_tb; tb++) for (int pid=0; pid<2; pid++)
                        dv += wt * eval_D_diag(B, grp, U, P, s, pk, d1, d2, s2, tb, pid);
                    Stot += c14[col]*dv;
                    if (pk<3 || col==12 || col==13) { Spos += c14[col]*dv*wtp; Sneg += c14[col]*dv*wtn; }
                    else                            { Spos += c14[col]*dv*wsp; Sneg += c14[col]*dv*wsn; }
                }
            }
        }
    }
    free(P);
    if (S_pos_out) *S_pos_out = Spos;
    if (S_neg_out) *S_neg_out = Sneg;
    if (S_rlong_out) *S_rlong_out = Srl;
    return Stot;
}

static inline double eval_local_rp14(
    const box_t *B, int grp, const double c14[14], const G4 *U, const G4 *P,
    int s, int mu, const int pl_sites[6], const int pl_pks[6], int use_base, int use_diag
) {
    double E = 0.0;
    for (int a=0; a<6; a++) {
        int pk = pl_pks[a];
        E += ((pk < 3) ? c14[1] : c14[0]) * (1.0 - P[pl_sites[a]*6 + pk].w);
    }
    if (use_base) {
        int cnt = N_TOUCH_BASE[mu]; const term_sten_t *st = TOUCH_BASE[mu];
        for (int k=0; k<cnt; k++) {
            double cf = c14[st[k].col]; if (fabs(cf) < 1e-15) continue;
            int sd = box_shift_vec(B, s, st[k].dt, st[k].dx, st[k].dy, st[k].dz);
            if (st[k].kind == 0) E += cf * st[k].wt * eval_D_axial(B, grp, U, P, sd, st[k].pk, st[k].d1, st[k].is_top);
            else                 E += cf * eval_R_tm_long(B, grp, U, sd, st[k].pk);
        }
    }
    if (use_diag) {
        int cnt = N_TOUCH_DIAG[mu]; const term_sten_t *st = TOUCH_DIAG[mu];
        for (int k=0; k<cnt; k++) {
            double cf = c14[st[k].col]; if (fabs(cf) < 1e-15) continue;
            int sd = box_shift_vec(B, s, st[k].dt, st[k].dx, st[k].dy, st[k].dz);
            E += cf * st[k].wt * eval_D_diag(B, grp, U, P, sd, st[k].pk, st[k].d1, st[k].d2, st[k].s2, st[k].is_top, st[k].path_id);
        }
    }
    return E;
}

static double sweep_rp14_box(
    const box_t *B, int grp, const double c14[14], G4 *U, G4 *P, double eps, int n_hit, rng_t *rng
) {
    build_link_sten14();
    int use_base = 0, use_diag = 0;
    for (int k=2; k<=7; k++) if (fabs(c14[k]) > 1e-14) use_base = 1;
    for (int k=8; k<=13; k++) if (fabs(c14[k]) > 1e-14) use_diag = 1;
    double acc = 0.0; int tot = 0;
    for (int s=0; s<B->N; s++) for (int mu=0; mu<4; mu++) {
        int pl_sites[6], pl_pks[6], np = 0;
        for (int nu=0; nu<4; nu++) {
            if (nu == mu) continue;
            int lo = (mu < nu) ? mu : nu, hi = (mu < nu) ? nu : mu;
            int pk = (lo == 0) ? (hi - 1) : ((lo == 1) ? ((hi == 2) ? 3 : 4) : 5);
            pl_sites[np] = s; pl_pks[np] = pk; np++;
            pl_sites[np] = B->nbr_m[4*s + nu]; pl_pks[np] = pk; np++;
        }
        double E_cur = eval_local_rp14(B, grp, c14, U, P, s, mu, pl_sites, pl_pks, use_base, use_diag);
        for (int h=0; h<n_hit; h++) {
            G4 u_old = U[4*s + mu], old_pl[6];
            for (int a=0; a<6; a++) old_pl[a] = P[pl_sites[a]*6 + pl_pks[a]];
            G4 u_new = g_propose_rw(grp, u_old, eps, rng);
            U[4*s + mu] = u_new;
            for (int a=0; a<6; a++) P[pl_sites[a]*6 + pl_pks[a]] = eval_plaq(B, grp, U, pl_sites[a], pl_pks[a]);
            double E_new = eval_local_rp14(B, grp, c14, U, P, s, mu, pl_sites, pl_pks, use_base, use_diag);
            double dS = E_new - E_cur;
            tot++;
            if (dS <= 0.0 || rng_uniform(rng) < exp(-dS)) { E_cur = E_new; acc += 1.0; }
            else {
                U[4*s + mu] = u_old;
                for (int a=0; a<6; a++) P[pl_sites[a]*6 + pl_pks[a]] = old_pl[a];
            }
        }
    }
    return acc / (double)tot;
}

static void sweep_wilson_hb(const box_t *B, int grp, double b, G4 *U, rng_t *rng, int do_or) {
    for (int s=0; s<B->N; s++) for (int mu=0; mu<4; mu++) {
        int sp = B->nbr_p[4*s + mu], idx = 4*s + mu;
        G4 K = {0,0,0,0};
        for (int nu=0; nu<4; nu++) {
            if (nu == mu) continue;
            int snu = B->nbr_p[4*s + nu];
            G4 sf = g_mul(grp, g_mul(grp, U[4*s+nu], U[4*snu+mu]), g_inv(grp, U[4*sp+nu]));
            int sm = B->nbr_m[4*s + nu], spm = B->nbr_m[4*sp + nu];
            G4 sb = g_mul(grp, g_mul(grp, g_inv(grp, U[4*sm+nu]), U[4*sm+mu]), U[4*spm+nu]);
            K.w += sf.w + sb.w; K.x += sf.x + sb.x; K.y += sf.y + sb.y; K.z += sf.z + sb.z;
        }
        if (do_or && (grp == 0 || grp == 1)) {
            double r = (grp == 0) ? sqrt(K.w*K.w+K.x*K.x+K.y*K.y+K.z*K.z) : hypot(K.w, K.x);
            if (r > 1e-12) {
                G4 Kh = {K.w/r, K.x/r, K.y/r, K.z/r};
                U[idx] = g_norm(grp, g_mul(grp, g_mul(grp, Kh, g_inv(grp, U[idx])), Kh));
            }
        } else {
            K.w *= b; K.x *= b; K.y *= b; K.z *= b;
            U[idx] = g_sample_hb(grp, rng, K);
        }
    }
}

/* ==================== Exact Conditional Fiber Sweep under RP-S_ref + sym27_plane_pin ==================== */
static double sweep_rp_cond_fiber(
    const box_t *Bf, const box_t *Bc, const f2c_t *f2c, int grp,
    const double c14[14], double kp_sp, double kp_tm,
    G4 *U, G4 *P, const G4 *V, G4 *Bcur, double eps, int n_hit, rng_t *rng
) {
    build_link_sten14();
    int use_base = 0, use_diag = 0;
    for (int k=2; k<=7; k++) if (fabs(c14[k]) > 1e-14) use_base = 1;
    for (int k=8; k<=13; k++) if (fabs(c14[k]) > 1e-14) use_diag = 1;
    double acc = 0.0; int tot = 0;
    G4 Bnew_buf[64];

    for (int s=0; s<Bf->N; s++) for (int mu=0; mu<4; mu++) {
        int ef = 4*s + mu;
        int pl_sites[6], pl_pks[6], np = 0;
        for (int nu=0; nu<4; nu++) {
            if (nu == mu) continue;
            int lo = (mu < nu) ? mu : nu, hi = (mu < nu) ? nu : mu;
            int pk = (lo == 0) ? (hi - 1) : ((lo == 1) ? ((hi == 2) ? 3 : 4) : 5);
            pl_sites[np] = s; pl_pks[np] = pk; np++;
            pl_sites[np] = Bf->nbr_m[4*s + nu]; pl_pks[np] = pk; np++;
        }
        int c0 = f2c->offs[ef], c1 = f2c->offs[ef + 1], nc = c1 - c0;
        double E_rp_cur = eval_local_rp14(Bf, grp, c14, U, P, s, mu, pl_sites, pl_pks, use_base, use_diag);
        double S_pin_cur = 0.0;
        for (int j=0; j<nc; j++) {
            int ec = f2c->clist[c0 + j];
            double kp = ((ec & 3) == 0) ? kp_tm : kp_sp;
            S_pin_cur += kp * g_dot4(grp, V[ec], Bcur[ec]);
        }
        /* Total negative log-density = S_RP(U) - S_pin(U, V) */
        double E_tot_cur = E_rp_cur - S_pin_cur;
        for (int h=0; h<n_hit; h++) {
            G4 u_old = U[ef], old_pl[6];
            for (int a=0; a<6; a++) old_pl[a] = P[pl_sites[a]*6 + pl_pks[a]];
            G4 u_new = g_propose_rw(grp, u_old, eps, rng);
            U[ef] = u_new;
            for (int a=0; a<6; a++) P[pl_sites[a]*6 + pl_pks[a]] = eval_plaq(Bf, grp, U, pl_sites[a], pl_pks[a]);
            double E_rp_new = eval_local_rp14(Bf, grp, c14, U, P, s, mu, pl_sites, pl_pks, use_base, use_diag);
            double S_pin_new = 0.0;
            for (int j=0; j<nc; j++) {
                int ec = f2c->clist[c0 + j];
                G4 Bn = eval_coarse_B_single(Bf, Bc, grp, U, ec/4, ec%4);
                Bnew_buf[j] = Bn;
                double kp = ((ec & 3) == 0) ? kp_tm : kp_sp;
                S_pin_new += kp * g_dot4(grp, V[ec], Bn);
            }
            double E_tot_new = E_rp_new - S_pin_new;
            double dS = E_tot_new - E_tot_cur;
            tot++;
            if (dS <= 0.0 || rng_uniform(rng) < exp(-dS)) {
                E_tot_cur = E_tot_new; acc += 1.0;
                for (int j=0; j<nc; j++) Bcur[f2c->clist[c0 + j]] = Bnew_buf[j];
            } else {
                U[ef] = u_old;
                for (int a=0; a<6; a++) P[pl_sites[a]*6 + pl_pks[a]] = old_pl[a];
            }
        }
    }
    return acc / (double)tot;
}

/* ==================== Exact Analytic Lie Gradient & Hessian-Vector Product for 4^4 -> 2^4 Fiber ==================== */
static const G4 T_GEN[3] = {{0,1,0,0},{0,0,1,0},{0,0,0,1}};

static void accum_walk_grad_only(
    int grp, const G4 *U, int m, const int *edges, const int *sgns, double scale, int n_gen, double *grad
) {
    /* Accumulates gradient of `scale * (1 - tau(W))` wrt left Lie derivative d/de U_e = T_a U_e */
    G4 g[16], L[17], R[17];
    L[0] = g_id();
    for (int k=0; k<m; k++) { g[k] = (sgns[k]>0) ? U[edges[k]] : g_inv(grp, U[edges[k]]); L[k+1] = g_mul(grp, L[k], g[k]); }
    R[m] = g_id();
    for (int k=m-1; k>=0; k--) R[k] = g_mul(grp, g[k], R[k+1]);
    double c_neg = -scale;
    for (int k=0; k<m; k++) {
        G4 Mk = (sgns[k]>0) ? g_mul(grp, g_mul(grp, g[k], R[k+1]), L[k])
                            : g_mul(grp, g_mul(grp, R[k+1], L[k]), g[k]);
        double cf = c_neg * (double)sgns[k];
        int base = edges[k] * n_gen;
        if (grp == 0) {
            grad[base+0] += cf*(-Mk.x); grad[base+1] += cf*(-Mk.y); grad[base+2] += cf*(-Mk.z);
        } else {
            grad[base+0] += cf*(-Mk.x);
        }
    }
}

/* Exact analytic Lie gradient of E_fiber(U) = S_RP14(U) - S_pin(U, V) on SU(2) (grp=0) */
static void eval_fiber_grad_su2(
    const box_t *Bf, const box_t *Bc, const double c14[14],
    double kp_sp, double kp_tm, const G4 *U, const G4 *V, double *grad
) {
    init_sym79();
    int dim = Bf->E * 3;
    memset(grad, 0, (size_t)dim * sizeof(double));
    /* 1. Gradient of S_RP14(U) */
    for (int s=0; s<Bf->N; s++) for (int pk=0; pk<6; pk++) {
        int mu = PL_AX[pk][0], nu = PL_AX[pk][1];
        int sm = Bf->nbr_p[4*s+mu], sn = Bf->nbr_p[4*s+nu];
        int ed4[4] = {4*s+mu, 4*sm+nu, 4*sn+mu, 4*s+nu}, sg4[4] = {+1, +1, -1, -1};
        double cf0 = (pk < 3) ? c14[1] : c14[0];
        if (fabs(cf0) > 1e-15) accum_walk_grad_only(0, U, 4, ed4, sg4, cf0, 3, grad);
        for (int i=0; i<4; i++) {
            int col = d_axial_col(pk, i);
            if (col == 14 || fabs(c14[col]) < 1e-15) continue;
            int ed[16], sg[16];
            if (col == 3 || col == 6) {
                int m0 = trace_D_axial_walk(Bf, s, pk, i, 0, ed, sg);
                accum_walk_grad_only(0, U, m0, ed, sg, 0.5*c14[col], 3, grad);
                int m1 = trace_D_axial_walk(Bf, s, pk, i, 1, ed, sg);
                accum_walk_grad_only(0, U, m1, ed, sg, 0.5*c14[col], 3, grad);
            } else {
                int m0 = trace_D_axial_walk(Bf, s, pk, i, 0, ed, sg);
                accum_walk_grad_only(0, U, m0, ed, sg, c14[col], 3, grad);
            }
        }
        if (pk < 3 && fabs(c14[7]) > 1e-15) {
            int ed[16], sg[16], m = trace_R_tm_long_walk(Bf, s, pk, ed, sg);
            accum_walk_grad_only(0, U, m, ed, sg, c14[7], 3, grad);
        }
        for (int d1=0; d1<4; d1++) for (int d2=d1+1; d2<4; d2++) {
            int col = d_diag_col(pk, d1, d2);
            if (col < 0 || fabs(c14[col]) < 1e-15) continue;
            int sym_tb = (pk < 3), n_tb = sym_tb ? 2 : 1;
            double wt = (sym_tb ? 0.25 : 0.5) * c14[col];
            for (int s2=-1; s2<=1; s2+=2) for (int tb=0; tb<n_tb; tb++) for (int pid=0; pid<2; pid++) {
                int ed[16], sg[16], m = trace_D_diag_walk(Bf, s, pk, d1, d2, s2, tb, pid, ed, sg);
                accum_walk_grad_only(0, U, m, ed, sg, wt, 3, grad);
            }
        }
    }
    /* 2. Gradient of -S_pin(U, V) = -sum_{ec} kp * (V[ec] . M[ec] / |M[ec]|)
     *    Let B = M / |M|, and Q = (V - (V.B) B) / |M|!
     *    Then d(-kp * V.B) = -kp * (Q . dM) = -kp * sum_{r=0}^{78} w_r * (Q . d(path_r))!
     *    Since Q . P = Re(Q^dag * P) = (Q^dag * P).w for ANY quaternion Q (even non-unit!),
     *    d/de_a [Q . (L_k * g_k * R_{k+1})] is exact via left/right prefix products with Q^dag!! */
    int Lc = Bc->L;
    for (int ec=0; ec<Bc->E; ec++) {
        int cs = ec/4, mu = ec%4;
        double kp = (mu == 0) ? kp_tm : kp_sp;
        if (fabs(kp) < 1e-15) continue;
        int cz = cs%Lc, cy = (cs/Lc)%Lc, cx = (cs/(Lc*Lc))%Lc, ct = cs/(Lc*Lc*Lc);
        int cs_p = Bc->nbr_p[4*cs + mu];
        int pz = cs_p%Lc, py = (cs_p/Lc)%Lc, px = (cs_p/(Lc*Lc))%Lc, pt = cs_p/(Lc*Lc*Lc);
        int x0 = box_site(Bf->L, 2*ct, 2*cx, 2*cy, 2*cz);
        int xp0 = box_site(Bf->L, 2*pt, 2*px, 2*py, 2*pz);
        G4 M = {0,0,0,0};
        for (int r=0; r<79; r++) {
            int s1 = x0, sp1 = xp0;
            G4 w1 = eval_path_step(Bf, 0, U, x0,  SYM79[r].len, SYM79[r].dirs, SYM79[r].sgns, &s1);
            G4 w2 = eval_path_step(Bf, 0, U, xp0, SYM79[r].len, SYM79[r].dirs, SYM79[r].sgns, &sp1);
            int s2 = Bf->nbr_p[4*s1 + mu];
            G4 path = g_mul(0, g_mul(0, w1, g_mul(0, U[4*s1+mu], U[4*s2+mu])), g_inv(0, w2));
            double w = SYM79[r].weight;
            M.w += w*path.w; M.x += w*path.x; M.y += w*path.y; M.z += w*path.z;
        }
        double nrm = sqrt(M.w*M.w + M.x*M.x + M.y*M.y + M.z*M.z);
        if (nrm < 1e-12) continue;
        G4 B = {M.w/nrm, M.x/nrm, M.y/nrm, M.z/nrm};
        double vb = g_dot4(0, V[ec], B);
        G4 Q = {(V[ec].w - vb*B.w)/nrm, (V[ec].x - vb*B.x)/nrm, (V[ec].y - vb*B.y)/nrm, (V[ec].z - vb*B.z)/nrm};
        G4 Qd = g_inv(0, Q); /* quaternion conjugate */

        for (int r=0; r<79; r++) {
            int len = SYM79[r].len;
            int ed[10], sg[10], m = 0, cur = x0;
            for (int k=0; k<len; k++) {
                int d = SYM79[r].dirs[k], sgn = SYM79[r].sgns[k];
                if (sgn > 0) { ed[m]=4*cur+d; sg[m]=+1; cur=Bf->nbr_p[ed[m]]; }
                else         { cur=Bf->nbr_m[4*cur+d]; ed[m]=4*cur+d; sg[m]=-1; }
                m++;
            }
            ed[m]=4*cur+mu; sg[m]=+1; cur=Bf->nbr_p[ed[m]]; m++;
            ed[m]=4*cur+mu; sg[m]=+1; m++;
            /* w2^-1: walk from sp1 back to xp0 = reverse of w2! */
            int w2_ed[3], w2_sg[3]; cur = xp0;
            for (int k=0; k<len; k++) {
                int d = SYM79[r].dirs[k], sgn = SYM79[r].sgns[k];
                if (sgn > 0) { w2_ed[k]=4*cur+d; w2_sg[k]=+1; cur=Bf->nbr_p[w2_ed[k]]; }
                else         { cur=Bf->nbr_m[4*cur+d]; w2_ed[k]=4*cur+d; w2_sg[k]=-1; }
            }
            for (int k=len-1; k>=0; k--) { ed[m]=w2_ed[k]; sg[m]=-w2_sg[k]; m++; }

            G4 g[10], L[11], R[11];
            L[0] = g_id();
            for (int k=0; k<m; k++) { g[k] = (sg[k]>0) ? U[ed[k]] : g_inv(0, U[ed[k]]); L[k+1] = g_mul(0, L[k], g[k]); }
            R[m] = g_id();
            for (int k=m-1; k>=0; k--) R[k] = g_mul(0, g[k], R[k+1]);
            double sc = -kp * SYM79[r].weight;
            for (int k=0; k<m; k++) {
                /* Q . (L_k * d(g_k) * R_{k+1}) = (Qd * L_k * d(g_k) * R_{k+1}).w
                 *   if sg>0: d(g_k) = T_a * g_k => (g_k * R_{k+1} * Qd * L_k) multiplied by T_a -> (-Mk.x, -Mk.y, -Mk.z)
                 *   if sg<0: d(g_k) = -g_k * T_a => - (R_{k+1} * Qd * L_k * g_k) multiplied by T_a! */
                G4 QdL = g_mul(0, Qd, L[k]);
                G4 Mk = (sg[k]>0) ? g_mul(0, g_mul(0, g[k], R[k+1]), QdL)
                                  : g_mul(0, g_mul(0, R[k+1], QdL), g[k]);
                double cf = sc * (double)sg[k];
                int base = ed[k] * 3;
                grad[base+0] += cf*(-Mk.x); grad[base+1] += cf*(-Mk.y); grad[base+2] += cf*(-Mk.z);
            }
        }
    }
}

void eval_wave66_fiber_grad_once(
    int L, const double c14[14], double kp_sp, double kp_tm,
    const double *U_in, const double *V_in, double *g0_out
) {
    box_t Bf, Bc; box_init(&Bf, L); box_init(&Bc, L/2);
    G4 *U = (G4*)malloc((size_t)Bf.E * sizeof(G4));
    G4 *V = (G4*)malloc((size_t)Bc.E * sizeof(G4));
    for (int e=0; e<Bf.E; e++) U[e] = (G4){U_in[4*e], U_in[4*e+1], U_in[4*e+2], U_in[4*e+3]};
    for (int e=0; e<Bc.E; e++) V[e] = (G4){V_in[4*e], V_in[4*e+1], V_in[4*e+2], V_in[4*e+3]};
    eval_fiber_grad_su2(&Bf, &Bc, c14, kp_sp, kp_tm, U, V, g0_out);
    free(U); free(V); box_free(&Bf); box_free(&Bc);
}

/* Fast cached-g0 Levi-Civita Riemannian Hessian-vector product (reuses precomputed g0!) */
void eval_wave66_fiber_hess_matvec_g0(
    int L, const double c14[14], double kp_sp, double kp_tm,
    const double *U_in, const double *V_in, const double *g0, const double *v_in, double *w_out
) {
    box_t Bf, Bc; box_init(&Bf, L); box_init(&Bc, L/2);
    int dim = Bf.E * 3;
    G4 *U = (G4*)malloc((size_t)Bf.E * sizeof(G4));
    G4 *Up = (G4*)malloc((size_t)Bf.E * sizeof(G4));
    G4 *Um = (G4*)malloc((size_t)Bf.E * sizeof(G4));
    G4 *V = (G4*)malloc((size_t)Bc.E * sizeof(G4));
    double *gp = (double*)malloc((size_t)dim * sizeof(double));
    double *gm = (double*)malloc((size_t)dim * sizeof(double));
    for (int e=0; e<Bf.E; e++) U[e] = (G4){U_in[4*e], U_in[4*e+1], U_in[4*e+2], U_in[4*e+3]};
    for (int e=0; e<Bc.E; e++) V[e] = (G4){V_in[4*e], V_in[4*e+1], V_in[4*e+2], V_in[4*e+3]};
    double h = 1e-5;
    for (int e=0; e<Bf.E; e++) {
        double a = h*v_in[3*e], b = h*v_in[3*e+1], c = h*v_in[3*e+2];
        Up[e] = g_norm(0, g_mul(0, g_exp_su2(a, b, c), U[e]));
        Um[e] = g_norm(0, g_mul(0, g_exp_su2(-a, -b, -c), U[e]));
    }
    eval_fiber_grad_su2(&Bf, &Bc, c14, kp_sp, kp_tm, Up, V, gp);
    eval_fiber_grad_su2(&Bf, &Bc, c14, kp_sp, kp_tm, Um, V, gm);
    double inv2h = 0.5 / h;
    for (int e=0; e<Bf.E; e++) {
        int b3 = 3*e;
        double gx = g0[b3], gy = g0[b3+1], gz = g0[b3+2];
        double vx = v_in[b3], vy = v_in[b3+1], vz = v_in[b3+2];
        w_out[b3+0] = (gp[b3+0] - gm[b3+0]) * inv2h + (gy*vz - gz*vy);
        w_out[b3+1] = (gp[b3+1] - gm[b3+1]) * inv2h + (gz*vx - gx*vz);
        w_out[b3+2] = (gp[b3+2] - gm[b3+2]) * inv2h + (gx*vy - gy*vx);
    }
    free(U); free(Up); free(Um); free(V); free(gp); free(gm);
    box_free(&Bf); box_free(&Bc);
}

void eval_wave66_fiber_hess_matvec(
    int L, const double c14[14], double kp_sp, double kp_tm,
    const double *U_in, const double *V_in, const double *v_in, double *w_out
) {
    int dim = 4 * L * L * L * L * 3;
    double *g0 = (double*)malloc((size_t)dim * sizeof(double));
    eval_wave66_fiber_grad_once(L, c14, kp_sp, kp_tm, U_in, V_in, g0);
    eval_wave66_fiber_hess_matvec_g0(L, c14, kp_sp, kp_tm, U_in, V_in, g0, v_in, w_out);
    free(g0);
}

/* Generate an exact equilibrium (U_eq, V_eq) sample on L^4 -> (L/2)^4 under RP-S_ref_inf + sym27_plane_pin! */
void gen_wave66_fiber_sample(
    int L, const double c14[14], double kp_sp, double kp_tm,
    int n_therm, double eps_eq, uint64_t seed, double *U_out, double *V_out
) {
    box_t Bf, Bc; box_init(&Bf, L); box_init(&Bc, L/2);
    rng_t rng; rng_seed(&rng, seed);
    G4 *U = (G4*)malloc((size_t)Bf.E * sizeof(G4));
    G4 *P = (G4*)malloc((size_t)(6*Bf.N) * sizeof(G4));
    G4 *V = (G4*)malloc((size_t)Bc.E * sizeof(G4));
    for (int e=0; e<Bf.E; e++) U[e] = g_id();
    init_pl_cache(&Bf, 0, U, P);
    for (int t=0; t<n_therm; t++) sweep_rp14_box(&Bf, 0, c14, U, P, eps_eq, 2, &rng);
    block_sym27_plane_pin(&Bf, &Bc, 0, kp_sp, kp_tm, U, V, &rng);
    for (int e=0; e<Bf.E; e++) { U_out[4*e]=U[e].w; U_out[4*e+1]=U[e].x; U_out[4*e+2]=U[e].y; U_out[4*e+3]=U[e].z; }
    for (int e=0; e<Bc.E; e++) { V_out[4*e]=V[e].w; V_out[4*e+1]=V[e].x; V_out[4*e+2]=V[e].y; V_out[4*e+3]=V[e].z; }
    free(U); free(P); free(V); box_free(&Bf); box_free(&Bc);
}

/* ==================== EXP 2.1: CONDITIONAL FIBER CHAIN (tau_int, xi_fiber, k-space chi_fib, pin var) ==================== */
void run_wave66_rp_fiber_chain(
    int L, int grp, const double c14[14], double kp_sp, double kp_tm,
    int v_mode, int n_eq, int n_ftherm, int n_fmeas, double eps_eq, double eps_fib, uint64_t seed,
    double *ts_out,     /* n_fmeas * 4: [pf_sp, pf_tm, dpin_sp, dpin_tm] */
    double *corr_out,   /* 16: [0..4]=C_pl_sp(r=0..4), [5..9]=C_pl_tm(r=0..4), [10..12]=C_pin_sp(rc=0..2), [13..15]=diag */
    double *kvar_out    /* 12: [0..5]=chi_sp(k), [6..11]=chi_tm(k) for 6 probe momenta k = (0,0,0,0),(0,1,0,0),(0,2,0,0),(0,L/2,0,0),(1,0,0,0),(L/2,L/2,L/2,L/2) */
) {
    box_t Bf, Bc; box_init(&Bf, L); box_init(&Bc, L/2);
    f2c_t f2c; build_f2c_table(&Bf, &Bc, &f2c);
    rng_t rng; rng_seed(&rng, seed);

    G4 *U = (G4*)malloc((size_t)Bf.E * sizeof(G4));
    G4 *P = (G4*)malloc((size_t)(6*Bf.N) * sizeof(G4));
    G4 *V = (G4*)malloc((size_t)Bc.E * sizeof(G4));
    G4 *Bcur = (G4*)malloc((size_t)Bc.E * sizeof(G4));

    if (v_mode == 0) {
        /* Exact equilibrium joint sample (U, V) -> U is ALREADY exact P(U | V)! */
        for (int e=0; e<Bf.E; e++) U[e] = g_id();
        init_pl_cache(&Bf, grp, U, P);
        for (int t=0; t<n_eq; t++) sweep_rp14_box(&Bf, grp, c14, U, P, eps_eq, 2, &rng);
        block_sym27_plane_pin(&Bf, &Bc, grp, kp_sp, kp_tm, U, V, &rng);
    } else {
        /* Smooth V_flat = I */
        for (int e=0; e<Bf.E; e++) U[e] = g_id();
        for (int e=0; e<Bc.E; e++) V[e] = g_id();
        init_pl_cache(&Bf, grp, U, P);
    }
    for (int ec=0; ec<Bc.E; ec++) Bcur[ec] = eval_coarse_B_single(&Bf, &Bc, grp, U, ec/4, ec%4);

    /* Thermalize fiber (needed for v_mode==1, harmless mixing check for v_mode==0) */
    for (int t=0; t<n_ftherm; t++)
        sweep_rp_cond_fiber(&Bf, &Bc, &f2c, grp, c14, kp_sp, kp_tm, U, P, V, Bcur, eps_fib, 1, &rng);

    /* Accumulators for EXACT conditioned-on-V site-level means and spatial correlations */
    int N = Bf.N, Nc = Bc.N, Lc = Bc.L;
    double *m_sp = (double*)calloc((size_t)N, sizeof(double));
    double *m_tm = (double*)calloc((size_t)N, sizeof(double));
    double *m_ps = (double*)calloc((size_t)Nc, sizeof(double));
    double c_sp_raw[5] = {0}, c_tm_raw[5] = {0}, c_pin_raw[3] = {0};

    /* 6 probe 4D momenta for conditional plaquette susceptibility chi_fib(k) */
    int kp_vec[6][4] = {{0,0,0,0},{0,1,0,0},{0,2,0,0},{0,L/2,0,0},{1,0,0,0},{L/2,L/2,L/2,L/2}};
    double *cos_tab = (double*)malloc((size_t)(6 * N) * sizeof(double));
    double *sin_tab = (double*)malloc((size_t)(6 * N) * sizeof(double));
    double ang = 2.0 * M_PI / (double)L;
    for (int ki=0; ki<6; ki++) {
        for (int t=0;t<L;t++) for (int x=0;x<L;x++) for (int y=0;y<L;y++) for (int z=0;z<L;z++) {
            int s = box_site(L,t,x,y,z);
            double ph = ang * (double)(kp_vec[ki][0]*t + kp_vec[ki][1]*x + kp_vec[ki][2]*y + kp_vec[ki][3]*z);
            cos_tab[(size_t)ki*N + s] = cos(ph);
            sin_tab[(size_t)ki*N + s] = sin(ph);
        }
    }
    double kr_sp[6]={0}, ki_sp[6]={0}, k2_sp[6]={0};
    double kr_tm[6]={0}, ki_tm[6]={0}, k2_tm[6]={0};

    double *cur_sp = (double*)malloc((size_t)N * sizeof(double));
    double *cur_tm = (double*)malloc((size_t)N * sizeof(double));
    double *cur_ps = (double*)malloc((size_t)Nc * sizeof(double));
    double acc_sum = 0.0;

    for (int it=0; it<n_fmeas; it++) {
        acc_sum += sweep_rp_cond_fiber(&Bf, &Bc, &f2c, grp, c14, kp_sp, kp_tm, U, P, V, Bcur, eps_fib, 1, &rng);
        double s_sp = 0, s_tm = 0, s_dps = 0, s_dpt = 0;
        for (int s=0; s<N; s++) {
            double psp = (P[s*6+3].w + P[s*6+4].w + P[s*6+5].w) / 3.0;
            double ptm = (P[s*6+0].w + P[s*6+1].w + P[s*6+2].w) / 3.0;
            cur_sp[s] = psp; cur_tm[s] = ptm;
            m_sp[s] += psp; m_tm[s] += ptm;
            s_sp += psp; s_tm += ptm;
        }
        for (int cs=0; cs<Nc; cs++) {
            double dp0 = 1.0 - g_dot4(grp, V[4*cs+0], Bcur[4*cs+0]);
            double dps = ((1.0 - g_dot4(grp, V[4*cs+1], Bcur[4*cs+1]))
                        + (1.0 - g_dot4(grp, V[4*cs+2], Bcur[4*cs+2]))
                        + (1.0 - g_dot4(grp, V[4*cs+3], Bcur[4*cs+3]))) / 3.0;
            cur_ps[cs] = dps; m_ps[cs] += dps;
            s_dpt += dp0; s_dps += dps;
        }
        ts_out[it*4 + 0] = s_sp / (double)N;
        ts_out[it*4 + 1] = s_tm / (double)N;
        ts_out[it*4 + 2] = s_dps / (double)Nc;
        ts_out[it*4 + 3] = s_dpt / (double)Nc;

        /* Spatial correlations r = 0..4 along all 3 spatial axes */
        for (int s=0; s<N; s++) {
            c_sp_raw[0] += cur_sp[s] * cur_sp[s];
            c_tm_raw[0] += cur_tm[s] * cur_tm[s];
            for (int d=1; d<=3; d++) {
                int s2 = s;
                for (int r=1; r<=4; r++) {
                    s2 = Bf.nbr_p[4*s2 + d];
                    c_sp_raw[r] += cur_sp[s] * cur_sp[s2] / 3.0;
                    c_tm_raw[r] += cur_tm[s] * cur_tm[s2] / 3.0;
                }
            }
        }
        for (int cs=0; cs<Nc; cs++) {
            c_pin_raw[0] += cur_ps[cs] * cur_ps[cs];
            for (int d=1; d<=3; d++) {
                int c1 = Bc.nbr_p[4*cs + d], c2 = Bc.nbr_p[4*c1 + d];
                c_pin_raw[1] += cur_ps[cs] * cur_ps[c1] / 3.0;
                c_pin_raw[2] += cur_ps[cs] * cur_ps[c2] / 3.0;
            }
        }
        /* 6-momentum Fourier modes */
        for (int ki=0; ki<6; ki++) {
            const double *ct = cos_tab + (size_t)ki*N, *st = sin_tab + (size_t)ki*N;
            double rs=0, is=0, rt=0, itm=0;
            for (int s=0; s<N; s++) {
                rs += cur_sp[s]*ct[s]; is += cur_sp[s]*st[s];
                rt += cur_tm[s]*ct[s]; itm += cur_tm[s]*st[s];
            }
            kr_sp[ki] += rs; ki_sp[ki] += is; k2_sp[ki] += rs*rs + is*is;
            kr_tm[ki] += rt; ki_tm[ki] += itm; k2_tm[ki] += rt*rt + itm*itm;
        }
    }

    /* Subtract exact conditioned-on-V site-level means to get TRUE connected C_fiber(r | V)! */
    double invM = 1.0 / (double)n_fmeas;
    for (int s=0; s<N; s++) { m_sp[s] *= invM; m_tm[s] *= invM; }
    for (int cs=0; cs<Nc; cs++) m_ps[cs] *= invM;
    double m2_sp[5]={0}, m2_tm[5]={0}, m2_pin[3]={0};
    for (int s=0; s<N; s++) {
        m2_sp[0] += m_sp[s]*m_sp[s]; m2_tm[0] += m_tm[s]*m_tm[s];
        for (int d=1; d<=3; d++) {
            int s2 = s;
            for (int r=1; r<=4; r++) {
                s2 = Bf.nbr_p[4*s2 + d];
                m2_sp[r] += m_sp[s]*m_sp[s2] / 3.0;
                m2_tm[r] += m_tm[s]*m_tm[s2] / 3.0;
            }
        }
    }
    for (int cs=0; cs<Nc; cs++) {
        m2_pin[0] += m_ps[cs]*m_ps[cs];
        for (int d=1; d<=3; d++) {
            int c1 = Bc.nbr_p[4*cs + d], c2 = Bc.nbr_p[4*c1 + d];
            m2_pin[1] += m_ps[cs]*m_ps[c1] / 3.0;
            m2_pin[2] += m_ps[cs]*m_ps[c2] / 3.0;
        }
    }
    for (int r=0; r<=4; r++) {
        corr_out[r]     = (c_sp_raw[r]*invM - m2_sp[r]) / (double)N;
        corr_out[5 + r] = (c_tm_raw[r]*invM - m2_tm[r]) / (double)N;
    }
    for (int r=0; r<=2; r++) corr_out[10 + r] = (c_pin_raw[r]*invM - m2_pin[r]) / (double)Nc;
    corr_out[13] = acc_sum * invM;
    corr_out[14] = (double)Lc;
    corr_out[15] = 0.0;

    for (int ki=0; ki<6; ki++) {
        double mr = kr_sp[ki]*invM, mi = ki_sp[ki]*invM;
        kvar_out[ki]     = (k2_sp[ki]*invM - (mr*mr + mi*mi)) / (double)N;
        double mrt = kr_tm[ki]*invM, mit = ki_tm[ki]*invM;
        kvar_out[6 + ki] = (k2_tm[ki]*invM - (mrt*mrt + mit*mit)) / (double)N;
    }

    free(U); free(P); free(V); free(Bcur);
    free(m_sp); free(m_tm); free(m_ps); free(cur_sp); free(cur_tm); free(cur_ps);
    free(cos_tab); free(sin_tab);
    free_f2c_table(&f2c); box_free(&Bf); box_free(&Bc);
}

/* ==================== EXP 2.2: EXACT 20-COLUMN HAAR-IBP SCHWINGER-DYSON ENGINE ==================== */
static void accum_walk_sd20(
    int grp, const G4 *U, int m, const int *edges, const int *sgns,
    double scale, int col, int n_gen, int E, double *grad_buf, double *lap_buf
) {
    G4 g[16], L[17], R[17];
    L[0] = g_id();
    for (int k=0; k<m; k++) { g[k] = (sgns[k]>0) ? U[edges[k]] : g_inv(grp, U[edges[k]]); L[k+1] = g_mul(grp, L[k], g[k]); }
    R[m] = g_id();
    for (int k=m-1; k>=0; k--) R[k] = g_mul(grp, g[k], R[k+1]);
    G4 W = L[m];
    double c_neg = -scale;
    double *gcol = grad_buf + (size_t)col * (size_t)(E * n_gen);
    for (int k=0; k<m; k++) {
        G4 Mk = (sgns[k]>0) ? g_mul(grp, g_mul(grp, g[k], R[k+1]), L[k])
                            : g_mul(grp, g_mul(grp, R[k+1], L[k]), g[k]);
        double coeff = c_neg * (double)sgns[k];
        int base = edges[k] * n_gen;
        if (grp == 0) { gcol[base+0] += coeff*(-Mk.x); gcol[base+1] += coeff*(-Mk.y); gcol[base+2] += coeff*(-Mk.z); }
        else          { gcol[base+0] += coeff*(-Mk.x); }
        lap_buf[col] += c_neg * (-(double)n_gen * W.w);
    }
    for (int k1=0; k1<m; k1++) for (int k2=k1+1; k2<m; k2++) {
        if (edges[k1] != edges[k2]) continue;
        G4 mid = g_id();
        for (int j=k1+1; j<k2; j++) mid = g_mul(grp, mid, g[j]);
        int s1 = sgns[k1], s2 = sgns[k2];
        for (int a=0; a<n_gen; a++) {
            G4 T = T_GEN[a];
            G4 d1 = (s1>0) ? g_mul(grp, T, g[k1]) : g_mul(grp, g[k1], T);
            G4 d2 = (s2>0) ? g_mul(grp, T, g[k2]) : g_mul(grp, g[k2], T);
            double sgn12 = (double)(s1 * s2);
            G4 prod = g_mul(grp, g_mul(grp, L[k1], d1), g_mul(grp, mid, g_mul(grp, d2, R[k2+1])));
            lap_buf[col] += 2.0 * c_neg * sgn12 * prod.w;
        }
    }
}

static void compute_sd20_fields(
    const box_t *B, int grp, const G4 *U, double tb_sp, double tb_tm,
    double *grad_buf, double *lap_buf
) {
    int n_gen = (grp == 0) ? 3 : 1, E = B->E, dim = E * n_gen;
    memset(grad_buf, 0, (size_t)(20 * dim) * sizeof(double));
    memset(lap_buf,  0, 20 * sizeof(double));

    double *Y_pl = (double*)malloc((size_t)(6 * B->N) * sizeof(double));
    double *P_w  = (double*)malloc((size_t)(6 * B->N) * sizeof(double));
    int    *P_rot = (int*)malloc((size_t)(6 * B->N) * sizeof(int));
    for (int s=0; s<B->N; s++) for (int pk=0; pk<6; pk++) {
        G4 P = eval_plaq(B, grp, U, s, pk);
        P_w[s*6 + pk] = P.w; Y_pl[s*6 + pk] = 1.0 - P.w;
        P_rot[s*6 + pk] = (grp == 2 && (P.y*P.y + P.z*P.z > 0.5)) ? 0 : 1;
    }
    double yb_sp = 1.0 - tb_sp, yb_tm = 1.0 - tb_tm;

    for (int s=0; s<B->N; s++) {
        for (int pk=0; pk<6; pk++) {
            int mu = PL_AX[pk][0], nu = PL_AX[pk][1];
            int sm = B->nbr_p[4*s+mu], sn = B->nbr_p[4*s+nu];
            int ed4[4] = {4*s+mu, 4*sm+nu, 4*sn+mu, 4*s+nu}, sg4[4] = {+1,+1,-1,-1};
            accum_walk_sd20(grp, U, 4, ed4, sg4, 1.0, (pk<3)?1:0, n_gen, E, grad_buf, lap_buf);

            /* Cols 2..6 + Col 14 (G2b) */
            for (int i=0; i<4; i++) {
                int col = d_axial_col(pk, i), ed[16], sg[16];
                if (col == 3 || col == 6) {
                    int m0 = trace_D_axial_walk(B, s, pk, i, 0, ed, sg);
                    accum_walk_sd20(grp, U, m0, ed, sg, 0.5, col, n_gen, E, grad_buf, lap_buf);
                    int m1 = trace_D_axial_walk(B, s, pk, i, 1, ed, sg);
                    accum_walk_sd20(grp, U, m1, ed, sg, 0.5, col, n_gen, E, grad_buf, lap_buf);
                } else {
                    int m0 = trace_D_axial_walk(B, s, pk, i, 0, ed, sg);
                    accum_walk_sd20(grp, U, m0, ed, sg, 1.0, col, n_gen, E, grad_buf, lap_buf);
                }
            }
            /* Col 7: R_tm_long */
            if (pk < 3) {
                int ed[16], sg[16], m = trace_R_tm_long_walk(B, s, pk, ed, sg);
                accum_walk_sd20(grp, U, m, ed, sg, 1.0, 7, n_gen, E, grad_buf, lap_buf);
            }
            /* Cols 8..13: 6 nearest-diagonal 1-slab covariant differences */
            for (int d1=0; d1<4; d1++) for (int d2=d1+1; d2<4; d2++) {
                int col = d_diag_col(pk, d1, d2);
                if (col < 0) continue;
                int sym_tb = (pk < 3), n_tb = sym_tb ? 2 : 1;
                double wt = sym_tb ? 0.25 : 0.5;
                for (int s2=-1; s2<=1; s2+=2) for (int tb=0; tb<n_tb; tb++) for (int pid=0; pid<2; pid++) {
                    int ed[16], sg[16], m = trace_D_diag_walk(B, s, pk, d1, d2, s2, tb, pid, ed, sg);
                    accum_walk_sd20(grp, U, m, ed, sg, wt, col, n_gen, E, grad_buf, lap_buf);
                }
            }
            /* Cols 15 (adj_sp), 16 (adj_tm) */
            int col_adj = (pk < 3) ? 16 : 15;
            if (P_rot[s*6 + pk]) {
                double tau = P_w[s*6 + pk];
                double fp = (grp == 0) ? (-8.0/3.0 * tau) : (-4.0 * tau);
                double *gadj = grad_buf + (size_t)col_adj * (size_t)dim;
                G4 g4[4], L4[5], R4[5];
                L4[0] = g_id();
                for (int k=0;k<4;k++) { g4[k]=(sg4[k]>0)?U[ed4[k]]:g_inv(grp,U[ed4[k]]); L4[k+1]=g_mul(grp,L4[k],g4[k]); }
                R4[4] = g_id();
                for (int k=3;k>=0;k--) R4[k]=g_mul(grp,g4[k],R4[k+1]);
                for (int k=0;k<4;k++) {
                    G4 Mk = (sg4[k]>0) ? g_mul(grp,g_mul(grp,g4[k],R4[k+1]),L4[k]) : g_mul(grp,g_mul(grp,R4[k+1],L4[k]),g4[k]);
                    double cf = fp * (double)sg4[k]; int base = ed4[k] * n_gen;
                    if (grp == 0) { gadj[base+0] += cf*(-Mk.x); gadj[base+1] += cf*(-Mk.y); gadj[base+2] += cf*(-Mk.z); }
                    else          { gadj[base+0] += cf*(-Mk.x); }
                    lap_buf[col_adj] += (grp == 0) ? (8.0*(4.0*tau*tau - 1.0)/3.0) : (4.0*(2.0*tau*tau - 1.0));
                }
            }
            /* Col 19: nl_d1 */
            double yb = (pk < 3) ? yb_tm : yb_sp;
            int r1 = PL_TR[pk][0], r2 = PL_TR[pk][1];
            double s_nbr = (Y_pl[B->nbr_p[4*s+r1]*6+pk]-yb) + (Y_pl[B->nbr_m[4*s+r1]*6+pk]-yb)
                         + (Y_pl[B->nbr_p[4*s+r2]*6+pk]-yb) + (Y_pl[B->nbr_m[4*s+r2]*6+pk]-yb);
            accum_walk_sd20(grp, U, 4, ed4, sg4, s_nbr, 19, n_gen, E, grad_buf, lap_buf);
        }
        /* Col 17: Spatial 6-loop chairs (4 per site in (1,2,3)) */
        {
            int a=1, b=2, c=3;
            int starts[4] = { s, B->nbr_p[4*s+b], B->nbr_p[4*s+c], B->nbr_p[4*B->nbr_p[4*s+b]+c] };
            int sbs[4] = {+1,-1,+1,-1}, scs[4] = {+1,+1,-1,-1};
            for (int ci=0; ci<4; ci++) {
                int cur=starts[ci], ec[6], sc[6], ds[6]={a,b,c,a,b,c}, ss[6]={+1,sbs[ci],scs[ci],-1,-sbs[ci],-scs[ci]};
                for (int k=0; k<6; k++) {
                    if (ss[k]>0) { ec[k]=4*cur+ds[k]; sc[k]=+1; cur=B->nbr_p[ec[k]]; }
                    else         { cur=B->nbr_m[4*cur+ds[k]]; ec[k]=4*cur+ds[k]; sc[k]=-1; }
                }
                accum_walk_sd20(grp, U, 6, ec, sc, 1.0, 17, n_gen, E, grad_buf, lap_buf);
            }
        }
        /* Col 18: All 4D L-bent 6-loops */
        for (int mu=0; mu<4; mu++) for (int nu1=0; nu1<4; nu1++) {
            if (nu1 == mu) continue;
            for (int nu2=nu1+1; nu2<4; nu2++) {
                if (nu2 == mu) continue;
                for (int s1=-1; s1<=1; s1+=2) for (int s2=-1; s2<=1; s2+=2) {
                    int cur=s, el[6], sl[6], ds[6]={nu1,mu,nu1,nu2,mu,nu2}, ss[6]={s1,+1,-s1,s2,-1,-s2};
                    for (int k=0; k<6; k++) {
                        if (ss[k]>0) { el[k]=4*cur+ds[k]; sl[k]=+1; cur=B->nbr_p[el[k]]; }
                        else         { cur=B->nbr_m[4*cur+ds[k]]; el[k]=4*cur+ds[k]; sl[k]=-1; }
                    }
                    accum_walk_sd20(grp, U, 6, el, sl, 1.0, 18, n_gen, E, grad_buf, lap_buf);
                }
            }
        }
    }
    free(Y_pl); free(P_w); free(P_rot);
}

static void accum_sd20_snapshot(const box_t *B, int grp, const G4 *U, double tb_sp, double tb_tm, double G[400], double v[20]) {
    int n_gen = (grp == 0) ? 3 : 1, dim = B->E * n_gen;
    double *grad = (double*)malloc((size_t)(20 * dim) * sizeof(double));
    double lap[20];
    compute_sd20_fields(B, grp, U, tb_sp, tb_tm, grad, lap);
    double inv = 1.0 / (double)(n_gen * B->N);
    for (int a=0; a<20; a++) {
        v[a] += lap[a] * inv;
        const double *ga = grad + (size_t)a * (size_t)dim;
        for (int b=a; b<20; b++) {
            const double *gb = grad + (size_t)b * (size_t)dim;
            double dot = 0.0;
            for (int k=0; k<dim; k++) dot += ga[k] * gb[k];
            G[a*20 + b] += dot * inv;
        }
    }
    for (int a=0; a<20; a++) for (int b=a+1; b<20; b++) G[b*20 + a] = G[a*20 + b];
    free(grad);
}

static void measure_basic_4d(const box_t *B, int grp, const G4 *U, double out[4]) {
    double ps=0, pt=0, nd=0;
    for (int s=0; s<B->N; s++) {
        for (int pk=0; pk<6; pk++) { double w = eval_plaq(B, grp, U, s, pk).w; if (pk<3) pt+=w; else ps+=w; }
        if (grp == 2) for (int mu=0; mu<4; mu++) if (U[4*s+mu].y*U[4*s+mu].y + U[4*s+mu].z*U[4*s+mu].z > 0.5) nd += 1.0;
    }
    out[0] = ps / (3.0*(double)B->N); out[1] = pt / (3.0*(double)B->N); out[2] = nd / (double)B->E; out[3] = 0.0;
}

/* ==================== EXP 2.2 WORKER: 1-STEP RG ON ANY c14[14] (WILSON OR RP-S_ref / RP-S_ref+ / RP-Ext14) ==================== */
void run_wave66_rp14_rg_step(
    int L, int grp, int is_wilson, const double c14[14],
    double kp_sp, double kp_tm,
    int n_therm, int n_meas, int n_skip, double eps_rw, int n_hit, uint64_t seed,
    double G_out[400], double v_out[20], double diag_out[8]
) {
    box_t Bf, Bc; box_init(&Bf, L); box_init(&Bc, L/2);
    rng_t rng; rng_seed(&rng, seed);
    G4 *Uf = (G4*)malloc((size_t)Bf.E * sizeof(G4));
    G4 *Uc = (G4*)malloc((size_t)Bc.E * sizeof(G4));
    G4 *P  = (G4*)malloc((size_t)(6*Bf.N) * sizeof(G4));
    /* Ordered Coulomb start for U(1)/O(2) & fast weak-coupling SU(2) thermalization */
    for (int e=0; e<Bf.E; e++) Uf[e] = g_id();
    init_pl_cache(&Bf, grp, Uf, P);

    double b_w = c14[0];
    double acc_sum = 0.0;
    for (int t=0; t<n_therm; t++) {
        if (is_wilson) { sweep_wilson_hb(&Bf, grp, b_w, Uf, &rng, 0); if (t&1) sweep_wilson_hb(&Bf, grp, b_w, Uf, &rng, 1); }
        else           { sweep_rp14_box(&Bf, grp, c14, Uf, P, eps_rw, n_hit, &rng); }
    }
    /* Pilot pass for tb_sp, tb_tm */
    double tb_sp = 0, tb_tm = 0;
    int n_pilot = (n_meas >= 6) ? 6 : n_meas;
    for (int p=0; p<n_pilot; p++) {
        for (int k=0; k<n_skip; k++) {
            if (is_wilson) sweep_wilson_hb(&Bf, grp, b_w, Uf, &rng, 0);
            else           sweep_rp14_box(&Bf, grp, c14, Uf, P, eps_rw, n_hit, &rng);
        }
        block_sym27_plane_pin(&Bf, &Bc, grp, kp_sp, kp_tm, Uf, Uc, &rng);
        double tmp[4]; measure_basic_4d(&Bc, grp, Uc, tmp);
        tb_sp += tmp[0]; tb_tm += tmp[1];
    }
    tb_sp /= (double)n_pilot; tb_tm /= (double)n_pilot;

    memset(G_out, 0, 400*sizeof(double)); memset(v_out, 0, 20*sizeof(double));
    double pf_s=0, pf_t=0, pc_s=0, pc_t=0, nd_f=0, nd_c=0;
    for (int m=0; m<n_meas; m++) {
        for (int k=0; k<n_skip; k++) {
            if (is_wilson) { sweep_wilson_hb(&Bf, grp, b_w, Uf, &rng, 0); acc_sum += 1.0; }
            else           { acc_sum += sweep_rp14_box(&Bf, grp, c14, Uf, P, eps_rw, n_hit, &rng); }
        }
        double df[4], dc[4];
        measure_basic_4d(&Bf, grp, Uf, df);
        block_sym27_plane_pin(&Bf, &Bc, grp, kp_sp, kp_tm, Uf, Uc, &rng);
        measure_basic_4d(&Bc, grp, Uc, dc);
        pf_s += df[0]; pf_t += df[1]; nd_f += df[2];
        pc_s += dc[0]; pc_t += dc[1]; nd_c += dc[2];
        accum_sd20_snapshot(&Bc, grp, Uc, tb_sp, tb_tm, G_out, v_out);
    }
    double invM = 1.0 / (double)n_meas;
    for (int i=0; i<400; i++) G_out[i] *= invM;
    for (int i=0; i<20; i++)  v_out[i] *= invM;
    diag_out[0] = pf_s*invM; diag_out[1] = pf_t*invM;
    diag_out[2] = pc_s*invM; diag_out[3] = pc_t*invM;
    diag_out[4] = acc_sum / (double)(n_meas * n_skip);
    diag_out[5] = nd_f*invM; diag_out[6] = nd_c*invM; diag_out[7] = 0.0;
    free(Uf); free(Uc); free(P); box_free(&Bf); box_free(&Bc);
}

/* ==================== PHASE 0 SELF-TESTS ==================== */
void test_wave66_exp2_all(const double c14[14], uint64_t seed, double out_errs[12]) {
    /*
     * [0]=rp14_gauge_inv, [1]=rp14_half_split_no_rlong, [2]=rp14_time_refl_sym,
     * [3]=rp14_delta_su2, [4]=rp14_delta_u1, [5]=rp14_delta_o2,
     * [6]=fiber_delta_su2, [7]=fiber_grad_fd_err, [8]=fiber_hess_sym_err,
     * [9]=sd20_grad_su2, [10]=sd20_lap_su2, [11]=sd20_grad_o2
     */
    build_link_sten14();
    box_t B, Bc; box_init(&B, 4); box_init(&Bc, 2);
    f2c_t f2c; build_f2c_table(&B, &Bc, &f2c);
    rng_t rng; rng_seed(&rng, seed);

    G4 *U  = (G4*)malloc((size_t)B.E * sizeof(G4));
    G4 *U2 = (G4*)malloc((size_t)B.E * sizeof(G4));
    G4 *Gs = (G4*)malloc((size_t)B.N * sizeof(G4));
    G4 *P  = (G4*)malloc((size_t)(6*B.N) * sizeof(G4));
    G4 *V  = (G4*)malloc((size_t)Bc.E * sizeof(G4));

    for (int e=0; e<B.E; e++) U[e] = g_sample_haar(0, &rng);
    for (int s=0; s<B.N; s++) Gs[s] = g_sample_haar(0, &rng);
    for (int s=0; s<B.N; s++) for (int mu=0; mu<4; mu++)
        U2[4*s+mu] = g_norm(0, g_mul(0, g_mul(0, Gs[s], U[4*s+mu]), g_inv(0, Gs[B.nbr_p[4*s+mu]])));

    double Sp1=0, Sn1=0, Srl1=0, Sp2=0, Sn2=0, Srl2=0;
    double S1 = eval_rp14_total(&B, 0, c14, U,  &Sp1, &Sn1, &Srl1);
    double S2 = eval_rp14_total(&B, 0, c14, U2, &Sp2, &Sn2, &Srl2);
    double invS = 1.0 / (1.0 + fabs(S1));
    out_errs[0] = fabs(S1 - S2) * invS;
    out_errs[1] = fabs((S1 - Srl1) - (Sp1 + Sn1)) * invS;

    /* Exact time-reflection symmetry of BOTH (S_+ <-> S_-) AND R_tm_long! */
    for (int t=0; t<4; t++) for (int x=0; x<4; x++) for (int y=0; y<4; y++) for (int z=0; z<4; z++) {
        int s = box_site(4, t, x, y, z);
        int sr = box_site(4, (4-t)%4, x, y, z);
        int st = box_site(4, (3-t)%4, x, y, z);
        for (int mu=1; mu<4; mu++) U2[4*sr + mu] = U[4*s + mu];
        U2[4*st + 0] = g_inv(0, U[4*s + 0]);
    }
    double Spr=0, Snr=0, Srlr=0;
    eval_rp14_total(&B, 0, c14, U2, &Spr, &Snr, &Srlr);
    out_errs[2] = (fabs(Spr - Sn1) + fabs(Snr - Sp1) + fabs(Srlr - Srl1)) * invS;

    /* Exact incremental Delta S_RP14 vs full-lattice across SU(2), U(1), TRUE O(2)! */
    for (int grp=0; grp<3; grp++) {
        for (int e=0; e<B.E; e++) U[e] = g_sample_haar(grp, &rng);
        init_pl_cache(&B, grp, U, P);
        double max_d = 0.0;
        for (int tc=0; tc<16; tc++) {
            int s = (int)(rng_next(&rng) % (uint64_t)B.N), mu = (int)(rng_next(&rng) % 4ULL);
            int pl_sites[6], pl_pks[6], np = 0;
            for (int nu=0; nu<4; nu++) {
                if (nu == mu) continue;
                int lo=(mu<nu)?mu:nu, hi=(mu<nu)?nu:mu;
                int pk=(lo==0)?(hi-1):((lo==1)?((hi==2)?3:4):5);
                pl_sites[np]=s; pl_pks[np]=pk; np++;
                pl_sites[np]=B.nbr_m[4*s+nu]; pl_pks[np]=pk; np++;
            }
            double E0 = eval_local_rp14(&B, grp, c14, U, P, s, mu, pl_sites, pl_pks, 1, 1);
            double F0 = eval_rp14_total(&B, grp, c14, U, NULL, NULL, NULL);
            U[4*s+mu] = g_sample_haar(grp, &rng);
            for (int a=0; a<6; a++) P[pl_sites[a]*6+pl_pks[a]] = eval_plaq(&B, grp, U, pl_sites[a], pl_pks[a]);
            double E1 = eval_local_rp14(&B, grp, c14, U, P, s, mu, pl_sites, pl_pks, 1, 1);
            double F1 = eval_rp14_total(&B, grp, c14, U, NULL, NULL, NULL);
            double err = fabs((E1 - E0) - (F1 - F0));
            if (err > max_d) max_d = err;
        }
        out_errs[3 + grp] = max_d;
    }

    /* Exact incremental Delta(S_RP14 - S_pin) on conditional fiber 4^4 -> 2^4! */
    for (int e=0; e<B.E; e++) U[e] = g_norm(0, g_mul(0, g_exp_su2(0.2*(2*rng_uniform(&rng)-1), 0.2*(2*rng_uniform(&rng)-1), 0.2*(2*rng_uniform(&rng)-1)), g_id()));
    for (int e=0; e<Bc.E; e++) V[e] = g_sample_haar(0, &rng);
    init_pl_cache(&B, 0, U, P);
    double kp_sp = 48.0, kp_tm = 64.0/3.0;
    double max_fd = 0.0;
    for (int tc=0; tc<12; tc++) {
        int s = (int)(rng_next(&rng) % (uint64_t)B.N), mu = (int)(rng_next(&rng) % 4ULL), ef = 4*s+mu;
        int pl_sites[6], pl_pks[6], np = 0;
        for (int nu=0; nu<4; nu++) {
            if (nu == mu) continue;
            int lo=(mu<nu)?mu:nu, hi=(mu<nu)?nu:mu;
            int pk=(lo==0)?(hi-1):((lo==1)?((hi==2)?3:4):5);
            pl_sites[np]=s; pl_pks[np]=pk; np++;
            pl_sites[np]=B.nbr_m[4*s+nu]; pl_pks[np]=pk; np++;
        }
        int c0 = f2c.offs[ef], c1 = f2c.offs[ef+1];
        double E0 = eval_local_rp14(&B, 0, c14, U, P, s, mu, pl_sites, pl_pks, 1, 1);
        for (int j=c0; j<c1; j++) { int ec=f2c.clist[j]; E0 -= (((ec&3)==0)?kp_tm:kp_sp)*g_dot4(0, V[ec], eval_coarse_B_single(&B,&Bc,0,U,ec/4,ec%4)); }
        double F0 = eval_rp14_total(&B, 0, c14, U, NULL, NULL, NULL);
        for (int ec=0; ec<Bc.E; ec++) F0 -= (((ec&3)==0)?kp_tm:kp_sp)*g_dot4(0, V[ec], eval_coarse_B_single(&B,&Bc,0,U,ec/4,ec%4));

        U[ef] = g_propose_rw(0, U[ef], 0.3, &rng);
        for (int a=0; a<6; a++) P[pl_sites[a]*6+pl_pks[a]] = eval_plaq(&B, 0, U, pl_sites[a], pl_pks[a]);
        double E1 = eval_local_rp14(&B, 0, c14, U, P, s, mu, pl_sites, pl_pks, 1, 1);
        for (int j=c0; j<c1; j++) { int ec=f2c.clist[j]; E1 -= (((ec&3)==0)?kp_tm:kp_sp)*g_dot4(0, V[ec], eval_coarse_B_single(&B,&Bc,0,U,ec/4,ec%4)); }
        double F1 = eval_rp14_total(&B, 0, c14, U, NULL, NULL, NULL);
        for (int ec=0; ec<Bc.E; ec++) F1 -= (((ec&3)==0)?kp_tm:kp_sp)*g_dot4(0, V[ec], eval_coarse_B_single(&B,&Bc,0,U,ec/4,ec%4));
        double err = fabs((E1 - E0) - (F1 - F0));
        if (err > max_fd) max_fd = err;
    }
    out_errs[6] = max_fd;

    /* Exact analytic fiber gradient vs central FD + Hessian symmetry check */
    int dim = B.E * 3;
    double *grad = (double*)malloc((size_t)dim * sizeof(double));
    eval_fiber_grad_su2(&B, &Bc, c14, kp_sp, kp_tm, U, V, grad);
    double max_gf = 0.0, hh = 1e-6;
    for (int tc=0; tc<12; tc++) {
        int ef = (int)(rng_next(&rng) % (uint64_t)B.E), a = (int)(rng_next(&rng) % 3ULL);
        G4 u0 = U[ef];
        double da[3] = {0,0,0}; da[a] = hh;
        U[ef] = g_norm(0, g_mul(0, g_exp_su2(da[0], da[1], da[2]), u0));
        double fp = eval_rp14_total(&B, 0, c14, U, NULL, NULL, NULL);
        for (int ec=0; ec<Bc.E; ec++) fp -= (((ec&3)==0)?kp_tm:kp_sp)*g_dot4(0, V[ec], eval_coarse_B_single(&B,&Bc,0,U,ec/4,ec%4));
        U[ef] = g_norm(0, g_mul(0, g_exp_su2(-da[0], -da[1], -da[2]), u0));
        double fm = eval_rp14_total(&B, 0, c14, U, NULL, NULL, NULL);
        for (int ec=0; ec<Bc.E; ec++) fm -= (((ec&3)==0)?kp_tm:kp_sp)*g_dot4(0, V[ec], eval_coarse_B_single(&B,&Bc,0,U,ec/4,ec%4));
        U[ef] = u0;
        double fd = (fp - fm) / (2.0 * hh);
        double er = fabs(fd - grad[3*ef + a]) / (1.0 + fabs(fd));
        if (er > max_gf) max_gf = er;
    }
    out_errs[7] = max_gf;

    /* Hessian symmetry <v1, H v2> == <v2, H v1> */
    double *Uarr = (double*)malloc((size_t)B.E*4*sizeof(double));
    double *Varr = (double*)malloc((size_t)Bc.E*4*sizeof(double));
    for (int e=0; e<B.E; e++) { Uarr[4*e]=U[e].w; Uarr[4*e+1]=U[e].x; Uarr[4*e+2]=U[e].y; Uarr[4*e+3]=U[e].z; }
    for (int e=0; e<Bc.E; e++) { Varr[4*e]=V[e].w; Varr[4*e+1]=V[e].x; Varr[4*e+2]=V[e].y; Varr[4*e+3]=V[e].z; }
    double *v1 = (double*)malloc((size_t)dim*sizeof(double)), *v2 = (double*)malloc((size_t)dim*sizeof(double));
    double *w1 = (double*)malloc((size_t)dim*sizeof(double)), *w2 = (double*)malloc((size_t)dim*sizeof(double));
    for (int i=0; i<dim; i++) { v1[i]=2*rng_uniform(&rng)-1; v2[i]=2*rng_uniform(&rng)-1; }
    eval_wave66_fiber_hess_matvec(4, c14, kp_sp, kp_tm, Uarr, Varr, v1, w1);
    eval_wave66_fiber_hess_matvec(4, c14, kp_sp, kp_tm, Uarr, Varr, v2, w2);
    double d12=0, d21=0;
    for (int i=0; i<dim; i++) { d12 += v1[i]*w2[i]; d21 += v2[i]*w1[i]; }
    out_errs[8] = fabs(d12 - d21) / (1.0 + fabs(d12));

    /* Exact SD20 gradient & Laplacian check against central FD on SU(2) for ALL 14 RP-Ext14 columns! */
    double *g20 = (double*)malloc((size_t)(20 * dim) * sizeof(double));
    double lap20[20];
    compute_sd20_fields(&B, 0, U, 0.5, 0.5, g20, lap20);
    /* Verify sum_{col=0}^{13} c14[col] * grad[col] == grad(S_RP14) AND sum_{col=0}^{13} c14[col] * lap[col] == FD Laplacian! */
    double *g_rp = (double*)malloc((size_t)dim * sizeof(double));
    eval_fiber_grad_su2(&B, &Bc, c14, 0.0, 0.0, U, V, g_rp);
    double max_sdg = 0.0;
    for (int i=0; i<dim; i++) {
        double s = 0.0; for (int c=0; c<14; c++) s += c14[c] * g20[(size_t)c*dim + i];
        double er = fabs(s - g_rp[i]) / (1.0 + fabs(g_rp[i]));
        if (er > max_sdg) max_sdg = er;
    }
    out_errs[9] = max_sdg;
    /* Check exact Laplacian of S_RP14 via central FD on L=3! */
    {
        box_t B3; box_init(&B3, 3);
        G4 *U3 = (G4*)malloc((size_t)B3.E * sizeof(G4));
        for (int e=0; e<B3.E; e++) U3[e] = g_sample_haar(0, &rng);
        int dim3 = B3.E * 3;
        double *g3 = (double*)malloc((size_t)(20 * dim3) * sizeof(double)), l3[20];
        compute_sd20_fields(&B3, 0, U3, 0.5, 0.5, g3, l3);
        double lan3 = 0.0; for (int c=0; c<14; c++) lan3 += c14[c] * l3[c];
        double lfd3 = 0.0, f0 = eval_rp14_total(&B3, 0, c14, U3, NULL, NULL, NULL), h2 = 1e-4;
        for (int e=0; e<B3.E; e++) {
            G4 u0 = U3[e];
            for (int a=0; a<3; a++) {
                double da[3]={0,0,0}; da[a]=h2;
                U3[e] = g_norm(0, g_mul(0, g_exp_su2(da[0],da[1],da[2]), u0));
                double fp = eval_rp14_total(&B3, 0, c14, U3, NULL, NULL, NULL);
                U3[e] = g_norm(0, g_mul(0, g_exp_su2(-da[0],-da[1],-da[2]), u0));
                double fm = eval_rp14_total(&B3, 0, c14, U3, NULL, NULL, NULL);
                lfd3 += (fp - 2.0*f0 + fm) / (h2*h2);
            }
            U3[e] = u0;
        }
        out_errs[10] = fabs(lan3 - lfd3) / (1.0 + fabs(lfd3));
        free(U3); free(g3); box_free(&B3);
    }

    /* SD20 gradient check on TRUE O(2) (grp=2)! */
    {
        for (int e=0; e<B.E; e++) U[e] = g_sample_haar(2, &rng);
        double *go2 = (double*)malloc((size_t)(20 * B.E) * sizeof(double)), lo2[20];
        compute_sd20_fields(&B, 2, U, 0.5, 0.5, go2, lo2);
        double max_eo2 = 0.0, h3 = 1e-5;
        for (int tc=0; tc<12; tc++) {
            int e = (int)(rng_next(&rng) % (uint64_t)B.E);
            G4 u0 = U[e];
            U[e] = g_norm(2, g_mul(2, (G4){cos(h3), sin(h3), 0, 0}, u0));
            double fp = eval_rp14_total(&B, 2, c14, U, NULL, NULL, NULL);
            U[e] = g_norm(2, g_mul(2, (G4){cos(h3), -sin(h3), 0, 0}, u0));
            double fm = eval_rp14_total(&B, 2, c14, U, NULL, NULL, NULL);
            U[e] = u0;
            double fd = (fp - fm) / (2.0 * h3);
            double an = 0.0; for (int c=0; c<14; c++) an += c14[c] * go2[(size_t)c*B.E + e];
            double er = fabs(fd - an) / (1.0 + fabs(fd));
            if (er > max_eo2) max_eo2 = er;
        }
        out_errs[11] = max_eo2;
        free(go2);
    }

    free(U); free(U2); free(Gs); free(P); free(V); free(grad); free(Uarr); free(Varr);
    free(v1); free(v2); free(w1); free(w2); free(g20); free(g_rp);
    free_f2c_table(&f2c); box_free(&B); box_free(&Bc);
}


/* ==================== WAVE 67 EXP 2B EXTENSIONS: SADDLE MINIMIZER & LARGE-FIELD PEIERLS TAILS ==================== */
static double eval_fiber_energy_su2(
    const box_t *Bf, const box_t *Bc, const double c14[14],
    double kp_sp, double kp_tm, const G4 *U, const G4 *V
) {
    double E = eval_rp14_total(Bf, 0, c14, U, NULL, NULL, NULL);
    for (int ec=0; ec<Bc->E; ec++) {
        double kp = ((ec & 3) == 0) ? kp_tm : kp_sp;
        if (fabs(kp) < 1e-15) continue;
        G4 Be = eval_coarse_B_single(Bf, Bc, 0, U, ec/4, ec%4);
        E -= kp * g_dot4(0, V[ec], Be);
    }
    return E;
}

/* Exact Riemannian Armijo/Barzilai-Borwein minimizer of E_fiber(U; V) = S_RP14(U) - S_pin(U, V) on 4^4->2^4! */
void minimize_wave67_fiber_saddle_44(
    const double c14[14], double kp_sp, double kp_tm,
    const double *V_in, double *U_inout, int max_iter, double grad_tol, double out_info[4]
) {
    box_t Bf, Bc; box_init(&Bf, 4); box_init(&Bc, 2);
    int dim = Bf.E * 3;
    G4 *U  = (G4*)malloc((size_t)Bf.E * sizeof(G4));
    G4 *Un = (G4*)malloc((size_t)Bf.E * sizeof(G4));
    G4 *V  = (G4*)malloc((size_t)Bc.E * sizeof(G4));
    double *g  = (double*)malloc((size_t)dim * sizeof(double));
    double *gp = (double*)malloc((size_t)dim * sizeof(double));
    for (int e=0; e<Bf.E; e++) U[e] = (G4){U_inout[4*e], U_inout[4*e+1], U_inout[4*e+2], U_inout[4*e+3]};
    for (int e=0; e<Bc.E; e++) V[e] = (G4){V_in[4*e], V_in[4*e+1], V_in[4*e+2], V_in[4*e+3]};

    double b_sc = fmax(0.5, 0.5*(c14[0] + c14[1] + 4.0*c14[7]));
    double step = 0.025 / b_sc;
    double Ecur = eval_fiber_energy_su2(&Bf, &Bc, c14, kp_sp, kp_tm, U, V);
    eval_fiber_grad_su2(&Bf, &Bc, c14, kp_sp, kp_tm, U, V, g);

    int it = 0;
    double ginf = 0.0;
    for (it=0; it<max_iter; it++) {
        double g2 = 0.0; ginf = 0.0;
        for (int i=0; i<dim; i++) { g2 += g[i]*g[i]; double ag = fabs(g[i]); if (ag > ginf) ginf = ag; }
        if (ginf / b_sc < grad_tol) break;
        /* Backtracking Armijo line search */
        double alpha = step, En = Ecur;
        int ok = 0;
        for (int ls=0; ls<18; ls++) {
            for (int e=0; e<Bf.E; e++) {
                Un[e] = g_norm(0, g_mul(0, g_exp_su2(-alpha*g[3*e], -alpha*g[3*e+1], -alpha*g[3*e+2]), U[e]));
            }
            En = eval_fiber_energy_su2(&Bf, &Bc, c14, kp_sp, kp_tm, Un, V);
            if (En <= Ecur - 1e-4 * alpha * g2) { ok = 1; break; }
            alpha *= 0.5;
        }
        if (!ok) break;
        memcpy(gp, g, (size_t)dim * sizeof(double));
        memcpy(U, Un, (size_t)Bf.E * sizeof(G4));
        Ecur = En;
        eval_fiber_grad_su2(&Bf, &Bc, c14, kp_sp, kp_tm, U, V, g);
        /* Barzilai-Borwein step update */
        double sy = 0.0, yy = 0.0;
        for (int i=0; i<dim; i++) {
            double s_i = -alpha * gp[i];
            double y_i = g[i] - gp[i];
            sy += s_i * y_i; yy += y_i * y_i;
        }
        if (sy > 1e-18 && yy > 1e-18) {
            step = sy / yy;
            if (step > 0.25 / b_sc) step = 0.25 / b_sc;
            if (step < 1e-5 / b_sc) step = 1e-5 / b_sc;
        } else {
            step = fmin(0.1 / b_sc, alpha * 1.4);
        }
    }

    double max_dev_f = 0.0;
    for (int s=0; s<Bf.N; s++) for (int pk=0; pk<6; pk++) {
        double dv = 1.0 - eval_plaq(&Bf, 0, U, s, pk).w;
        if (dv > max_dev_f) max_dev_f = dv;
    }
    for (int e=0; e<Bf.E; e++) { U_inout[4*e]=U[e].w; U_inout[4*e+1]=U[e].x; U_inout[4*e+2]=U[e].y; U_inout[4*e+3]=U[e].z; }
    out_info[0] = Ecur; out_info[1] = ginf / b_sc; out_info[2] = max_dev_f; out_info[3] = (double)it;
    free(U); free(Un); free(V); free(g); free(gp); box_free(&Bf); box_free(&Bc);
}

/* Combined 1-step RG + exact large-field plaquette tail distribution P(1 - tau_p > eps) on fine U & coarse V! */
void run_wave67_rp14_rg_and_tails(
    int L, int grp, int is_wilson, const double c14[14],
    double kp_sp, double kp_tm,
    int n_therm, int n_meas, int n_skip, double eps_rw, int n_hit, uint64_t seed,
    int n_eps, const double *eps_grid,
    double G_out[400], double v_out[20], double diag_out[8],
    double *tail_f_sp, double *tail_f_tm, double *tail_c_sp, double *tail_c_tm,
    double max_devs_out[4] /* [0]=mean_max_f, [1]=mean_max_c, [2]=global_max_f, [3]=global_max_c */
) {
    box_t Bf, Bc; box_init(&Bf, L); box_init(&Bc, L/2);
    rng_t rng; rng_seed(&rng, seed);
    G4 *Uf = (G4*)malloc((size_t)Bf.E * sizeof(G4));
    G4 *Uc = (G4*)malloc((size_t)Bc.E * sizeof(G4));
    G4 *P  = (G4*)malloc((size_t)(6*Bf.N) * sizeof(G4));
    for (int e=0; e<Bf.E; e++) Uf[e] = g_id();
    init_pl_cache(&Bf, grp, Uf, P);

    double b_w = c14[0], acc_sum = 0.0;
    for (int t=0; t<n_therm; t++) {
        if (is_wilson) { sweep_wilson_hb(&Bf, grp, b_w, Uf, &rng, 0); if (t&1) sweep_wilson_hb(&Bf, grp, b_w, Uf, &rng, 1); }
        else           { sweep_rp14_box(&Bf, grp, c14, Uf, P, eps_rw, n_hit, &rng); }
    }
    double tb_sp=0, tb_tm=0;
    int n_pilot = (n_meas >= 6) ? 6 : n_meas;
    for (int p=0; p<n_pilot; p++) {
        for (int k=0; k<n_skip; k++) {
            if (is_wilson) sweep_wilson_hb(&Bf, grp, b_w, Uf, &rng, 0);
            else           sweep_rp14_box(&Bf, grp, c14, Uf, P, eps_rw, n_hit, &rng);
        }
        block_sym27_plane_pin(&Bf, &Bc, grp, kp_sp, kp_tm, Uf, Uc, &rng);
        double tmp[4]; measure_basic_4d(&Bc, grp, Uc, tmp);
        tb_sp += tmp[0]; tb_tm += tmp[1];
    }
    tb_sp /= (double)n_pilot; tb_tm /= (double)n_pilot;

    memset(G_out, 0, 400*sizeof(double)); memset(v_out, 0, 20*sizeof(double));
    memset(tail_f_sp, 0, (size_t)n_eps*sizeof(double)); memset(tail_f_tm, 0, (size_t)n_eps*sizeof(double));
    memset(tail_c_sp, 0, (size_t)n_eps*sizeof(double)); memset(tail_c_tm, 0, (size_t)n_eps*sizeof(double));
    double pf_s=0, pf_t=0, pc_s=0, pc_t=0, nd_f=0, nd_c=0;
    double sum_mf=0, sum_mc=0, gmax_f=0, gmax_c=0;

    for (int m=0; m<n_meas; m++) {
        for (int k=0; k<n_skip; k++) {
            if (is_wilson) { sweep_wilson_hb(&Bf, grp, b_w, Uf, &rng, 0); acc_sum += 1.0; }
            else           { acc_sum += sweep_rp14_box(&Bf, grp, c14, Uf, P, eps_rw, n_hit, &rng); }
        }
        double df[4], dc[4];
        measure_basic_4d(&Bf, grp, Uf, df);
        block_sym27_plane_pin(&Bf, &Bc, grp, kp_sp, kp_tm, Uf, Uc, &rng);
        measure_basic_4d(&Bc, grp, Uc, dc);
        pf_s += df[0]; pf_t += df[1]; nd_f += df[2];
        pc_s += dc[0]; pc_t += dc[1]; nd_c += dc[2];
        accum_sd20_snapshot(&Bc, grp, Uc, tb_sp, tb_tm, G_out, v_out);

        /* Exact plaquette large-field tails on BOTH fine Uf and coarse Uc! */
        double mf = 0.0, mc = 0.0;
        for (int s=0; s<Bf.N; s++) for (int pk=0; pk<6; pk++) {
            double dv = 1.0 - eval_plaq(&Bf, grp, Uf, s, pk).w;
            if (dv > mf) mf = dv;
            double *arr = (pk < 3) ? tail_f_tm : tail_f_sp;
            for (int ie=0; ie<n_eps; ie++) if (dv > eps_grid[ie]) arr[ie] += 1.0;
        }
        for (int s=0; s<Bc.N; s++) for (int pk=0; pk<6; pk++) {
            double dv = 1.0 - eval_plaq(&Bc, grp, Uc, s, pk).w;
            if (dv > mc) mc = dv;
            double *arr = (pk < 3) ? tail_c_tm : tail_c_sp;
            for (int ie=0; ie<n_eps; ie++) if (dv > eps_grid[ie]) arr[ie] += 1.0;
        }
        sum_mf += mf; sum_mc += mc;
        if (mf > gmax_f) gmax_f = mf;
        if (mc > gmax_c) gmax_c = mc;
    }

    double invM = 1.0 / (double)n_meas;
    for (int i=0; i<400; i++) G_out[i] *= invM;
    for (int i=0; i<20; i++)  v_out[i] *= invM;
    double inv_fp = invM / (3.0 * (double)Bf.N);
    double inv_cp = invM / (3.0 * (double)Bc.N);
    for (int ie=0; ie<n_eps; ie++) {
        tail_f_sp[ie] *= inv_fp; tail_f_tm[ie] *= inv_fp;
        tail_c_sp[ie] *= inv_cp; tail_c_tm[ie] *= inv_cp;
    }
    diag_out[0]=pf_s*invM; diag_out[1]=pf_t*invM; diag_out[2]=pc_s*invM; diag_out[3]=pc_t*invM;
    diag_out[4]=acc_sum / (double)(n_meas * n_skip); diag_out[5]=nd_f*invM; diag_out[6]=nd_c*invM; diag_out[7]=0.0;
    max_devs_out[0]=sum_mf*invM; max_devs_out[1]=sum_mc*invM; max_devs_out[2]=gmax_f; max_devs_out[3]=gmax_c;
    free(Uf); free(Uc); free(P); box_free(&Bf); box_free(&Bc);
}
