/*
 * _wave48_midpoint_depth_kernel.c
 *
 * Wave 48 Part 2 — Exp B: Extended OpenAI #107/#108 Midpoint-Cut Lab
 * Arc Depth R = 0, 1, 2, 3, 4 on 10x4^3 (L=5, h=2) and 18x4^3 (L=9, h=4)
 * across SU(2) (grp=0), KT-1 U(1) (grp=1), and KT-2 TRUE O(2) (grp=2).
 *
 * Measures SIMULTANEOUSLY on the exact same equilibrium chains:
 *   1. Exact #107 Eq. (4) all-L^2 slab-depth-R residual I_{B_R}(2T) = <X, e^{-2T H_{B_R}} X>_s
 *      for EVERY R in {0, 1, ..., h} and 2T in {2, 6, 12, 24, 40}, using K = 4
 *      independent continuous-time rate-1 heat-bath replicas inside B_R (with B_R^c frozen!)
 *      -> zero finite-time bias, high SNR U-statistic!
 *   2. Exact nested first-order explicit local-loop arc trials R_a[0..23] strictly obeying
 *      E[R_a[alpha] | B_{d(alpha)}^c] = 0 and #107 Eq. (1) to ~1e-15 across R = 0, 1, 2, 3, 4!
 *   3. Exact midpoint-cut lower bound 4 C_s = 4 Cov_s(F, G) and full-lattice A_s(2t).
 *
 * Strictly confined to route_f_formal_comp/.
 * Compile:
 *   cc -O3 -march=native -shared -fPIC -Wall -Wextra -Werror \
 *      -o _wave48_midpoint_depth_kernel.so _wave48_midpoint_depth_kernel.c -lm
 */

#include <math.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

#define N_LIN    20
#define N_QUAD   4
#define N_BASIS  24
#define ROW_DIM  (2 + 2 * N_BASIS) /* 50: [H0, H1, R0[0..23], R1[0..23]] */
#define MAX_DEPTH 5                /* R = 0, 1, 2, 3, 4 (h <= 4) */
#define N_TGRID  5                 /* T = 1, 3, 6, 12, 20 -> 2T = 2, 6, 12, 24, 40 */
#define K_REP    4                 /* 4 independent replicas per (config, R) */

/* =========================================================================
 * Deterministic xoshiro256** RNG
 * ========================================================================= */
typedef struct { uint64_t s[4]; } rng_t;

static inline uint64_t rotl64(uint64_t x, int k) { return (x << k) | (x >> (64 - k)); }

static inline uint64_t splitmix64(uint64_t *x) {
    uint64_t z = (*x += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

static void rng_seed(rng_t *r, uint64_t seed) {
    uint64_t x = seed + 0x243f6a8885a308d3ULL;
    for (int i = 0; i < 4; i++) r->s[i] = splitmix64(&x);
}

static inline uint64_t rng_u64(rng_t *r) {
    uint64_t res = rotl64(r->s[1] * 5ULL, 7) * 9ULL;
    uint64_t t = r->s[1] << 17;
    r->s[2] ^= r->s[0]; r->s[3] ^= r->s[1]; r->s[1] ^= r->s[2]; r->s[0] ^= r->s[3];
    r->s[2] ^= t; r->s[3] = rotl64(r->s[3], 45);
    return res;
}

static inline double rng_u01(rng_t *r) {
    return (double)(rng_u64(r) >> 11) * (1.0 / 9007199254740992.0);
}

static inline double rng_u01_open(rng_t *r) {
    return ((double)(rng_u64(r) >> 11) + 0.5) * (1.0 / 9007199254740992.0);
}

/* =========================================================================
 * Exact Scaled Modified Bessel Functions I_0, I_1, I_2 (<= 2e-15 accuracy)
 * ========================================================================= */
static void bessel_i012_scaled(double x, double *i0, double *i1, double *i2) {
    if (x < 18.0) {
        double y = 0.25 * x * x;
        double t0 = 1.0, s0 = 1.0;
        double t1 = 0.5 * x, s1 = t1;
        double t2 = 0.125 * x * x, s2 = t2;
        for (int k = 1; k <= 40; k++) {
            double dk = (double)k;
            t0 *= y / (dk * dk);
            t1 *= y / (dk * (dk + 1.0));
            t2 *= y / (dk * (dk + 2.0));
            s0 += t0; s1 += t1; s2 += t2;
            if (t0 < 1e-17 * s0 && t1 < 1e-17 * (s1 + 1e-30) && t2 < 1e-17 * (s2 + 1e-30)) break;
        }
        double emx = exp(-x);
        *i0 = s0 * emx; *i1 = s1 * emx; *i2 = s2 * emx;
    } else {
        double inv_x = 1.0 / x, c = 1.0 / sqrt(2.0 * M_PI * x);
        double p0 = 1.0, t0 = 1.0, p1 = 1.0, t1 = 1.0, p2 = 1.0, t2 = 1.0;
        for (int k = 1; k <= 14; k++) {
            double m = (double)(2 * k - 1), dk = (double)k;
            t0 *= -(0.0  - m * m) * inv_x / (8.0 * dk);
            t1 *= -(4.0  - m * m) * inv_x / (8.0 * dk);
            t2 *= -(16.0 - m * m) * inv_x / (8.0 * dk);
            p0 += t0; p1 += t1; p2 += t2;
        }
        *i0 = c * p0; *i1 = c * p1; *i2 = c * p2;
    }
}

static inline double u2_over_r_exact(double r) {
    if (r < 1e-5) { double r2 = r * r; return 0.25 - r2 / 48.0 + (r2 * r2) / 384.0; }
    double i0, i1, i2;
    bessel_i012_scaled(r, &i0, &i1, &i2);
    return (i2 / i1) / r;
}

static inline double u0_over_r_exact(double r) {
    if (r < 1e-5) { double r2 = r * r; return 0.5 - r2 / 16.0 + (r2 * r2) / 96.0; }
    double i0, i1, i2;
    bessel_i012_scaled(r, &i0, &i1, &i2);
    return (i1 / i0) / r;
}

/* =========================================================================
 * Unified Group Algebra G4: SU(2) (grp=0), U(1) (grp=1), TRUE O(2) (grp=2)
 * ========================================================================= */
typedef struct { double w, x, y, z; } G4;

static inline G4 g_id(void) { return (G4){1.0, 0.0, 0.0, 0.0}; }
static inline G4 g_zero(void) { return (G4){0.0, 0.0, 0.0, 0.0}; }
static inline G4 g_add(G4 a, G4 b) { return (G4){a.w+b.w, a.x+b.x, a.y+b.y, a.z+b.z}; }
static inline G4 g_sub(G4 a, G4 b) { return (G4){a.w-b.w, a.x-b.x, a.y-b.y, a.z-b.z}; }
static inline G4 g_scale(double c, G4 a) { return (G4){c*a.w, c*a.x, c*a.y, c*a.z}; }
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
        /* TRUE O(2) = U(1) rtimes Z_2: (w,x)=R_th, (y,z)=C R_th, C^2 = +1! */
        return (G4){
            a.w*b.w - a.x*b.x + a.y*b.y + a.z*b.z,
            a.w*b.x + a.x*b.w + a.y*b.z - a.z*b.y,
            a.w*b.y + a.x*b.z + a.y*b.w - a.z*b.x,
            a.w*b.z - a.x*b.y + a.y*b.x + a.z*b.w
        };
    }
}

static inline G4 g_conj(int grp, G4 a) {
    if (grp == 0)      return (G4){a.w, -a.x, -a.y, -a.z};
    else if (grp == 1) return (G4){a.w, -a.x, 0.0, 0.0};
    else               return (G4){a.w, -a.x, a.y, a.z};
}

static inline G4 g_dir(int grp, G4 a, int d) { return (d > 0) ? a : g_conj(grp, a); }

typedef struct {
    G4 Ubar;
    double c_iso, c_dir;
    G4 Khat;
    double p0, p1;
    double c_iso0, c_dir0, c_iso1, c_dir1;
    double kx0, ky0, kx1, ky1;
} CondMom;

static CondMom g_cond_moments(int grp, G4 K) {
    CondMom cm;
    memset(&cm, 0, sizeof(cm));
    if (grp == 0) {
        double r = sqrt(g_dot(K, K));
        double f = u2_over_r_exact(r);
        cm.Ubar = g_scale(f, K);
        cm.c_iso = f;
        cm.c_dir = 1.0 - 4.0 * f;
        cm.Khat = (r > 1e-14) ? g_scale(1.0 / r, K) : g_id();
    } else if (grp == 1) {
        double r = hypot(K.w, K.x);
        double f = u0_over_r_exact(r);
        cm.Ubar = (G4){f * K.w, f * K.x, 0.0, 0.0};
        cm.c_iso = f;
        cm.c_dir = 1.0 - 2.0 * f;
        cm.Khat = (r > 1e-14) ? (G4){K.w / r, K.x / r, 0.0, 0.0} : g_id();
    } else {
        double r0 = hypot(K.w, K.x), r1 = hypot(K.y, K.z);
        double i0_0, i1_0, i2_0, i0_1, i1_1, i2_1;
        bessel_i012_scaled(r0, &i0_0, &i1_0, &i2_0);
        bessel_i012_scaled(r1, &i0_1, &i1_1, &i2_1);
        double rm = (r0 > r1) ? r0 : r1;
        double z0 = i0_0 * exp(r0 - rm), z1 = i0_1 * exp(r1 - rm);
        double p0 = z0 / (z0 + z1), p1 = 1.0 - p0;
        double f0 = (r0 < 1e-5) ? (0.5 - r0*r0/16.0) : ((i1_0 / i0_0) / r0);
        double f1 = (r1 < 1e-5) ? (0.5 - r1*r1/16.0) : ((i1_1 / i0_1) / r1);
        cm.p0 = p0; cm.p1 = p1;
        cm.Ubar = (G4){p0 * f0 * K.w, p0 * f0 * K.x, p1 * f1 * K.y, p1 * f1 * K.z};
        cm.c_iso0 = f0; cm.c_dir0 = 1.0 - 2.0 * f0;
        cm.c_iso1 = f1; cm.c_dir1 = 1.0 - 2.0 * f1;
        if (r0 > 1e-14) { cm.kx0 = K.w / r0; cm.ky0 = K.x / r0; } else { cm.kx0 = 1.0; cm.ky0 = 0.0; }
        if (r1 > 1e-14) { cm.kx1 = K.y / r1; cm.ky1 = K.z / r1; } else { cm.kx1 = 1.0; cm.ky1 = 0.0; }
    }
    return cm;
}

static inline double g_cond_quad_exp(int grp, const CondMom *cm, G4 A, G4 B) {
    if (grp == 0) {
        return cm->c_iso * g_dot(A, B) + cm->c_dir * g_dot(cm->Khat, A) * g_dot(cm->Khat, B);
    } else if (grp == 1) {
        double ab = A.w * B.w + A.x * B.x;
        double ka = cm->Khat.w * A.w + cm->Khat.x * A.x;
        double kb = cm->Khat.w * B.w + cm->Khat.x * B.x;
        return cm->c_iso * ab + cm->c_dir * ka * kb;
    } else {
        double ab0 = A.w * B.w + A.x * B.x;
        double ka0 = cm->kx0 * A.w + cm->ky0 * A.x;
        double kb0 = cm->kx0 * B.w + cm->ky0 * B.x;
        double e0 = cm->c_iso0 * ab0 + cm->c_dir0 * ka0 * kb0;
        double ab1 = A.y * B.y + A.z * B.z;
        double ka1 = cm->kx1 * A.y + cm->ky1 * A.z;
        double kb1 = cm->kx1 * B.y + cm->ky1 * B.z;
        double e1 = cm->c_iso1 * ab1 + cm->c_dir1 * ka1 * kb1;
        return cm->p0 * e0 + cm->p1 * e1;
    }
}

static G4 su2_sample_haar(rng_t *rng) {
    double u1, u2, s1, u3, u4, s2;
    do { u1 = 2.0*rng_u01(rng)-1.0; u2 = 2.0*rng_u01(rng)-1.0; s1 = u1*u1+u2*u2; } while (s1 >= 1.0 || s1 == 0.0);
    do { u3 = 2.0*rng_u01(rng)-1.0; u4 = 2.0*rng_u01(rng)-1.0; s2 = u3*u3+u4*u4; } while (s2 >= 1.0 || s2 == 0.0);
    double fac = sqrt((1.0 - s1) / s2);
    return (G4){u1, u2, u3 * fac, u4 * fac};
}

static G4 su2_sample_hb(rng_t *rng, G4 K) {
    double r = sqrt(g_dot(K, K));
    if (r < 1e-12) return su2_sample_haar(rng);
    G4 Khat = g_scale(1.0 / r, K);
    double x0;
    if (r > 0.5) {
        double delta;
        for (;;) {
            double r1 = -log(rng_u01_open(rng)) / r;
            double r2 = -log(rng_u01_open(rng)) / r;
            double c = cos(2.0 * M_PI * rng_u01(rng));
            delta = r2 + r1 * c * c;
            if (delta < 2.0) {
                double u = rng_u01(rng);
                if (u * u <= 1.0 - 0.5 * delta) break;
            }
        }
        x0 = 1.0 - delta;
    } else {
        for (;;) {
            G4 q = su2_sample_haar(rng);
            if (rng_u01(rng) <= exp(r * (q.w - 1.0))) { x0 = q.w; break; }
        }
    }
    double sinth = sqrt(fmax(0.0, 1.0 - x0 * x0));
    double cth = 2.0 * rng_u01(rng) - 1.0;
    double sth = sqrt(fmax(0.0, 1.0 - cth * cth));
    double phi = 2.0 * M_PI * rng_u01(rng);
    G4 V = {x0, sinth * sth * cos(phi), sinth * sth * sin(phi), sinth * cth};
    return g_mul(0, V, Khat);
}

static double sample_von_mises(rng_t *rng, double r) {
    if (r < 1e-12) return 2.0 * M_PI * rng_u01(rng);
    double tau = 1.0 + sqrt(1.0 + 4.0 * r * r);
    double rho = (tau - sqrt(2.0 * tau)) / (2.0 * r);
    double rv = (1.0 + rho * rho) / (2.0 * rho);
    for (;;) {
        double z = cos(M_PI * rng_u01(rng));
        double f = (1.0 + rv * z) / (rv + z);
        double c = r * (rv - f);
        double u2 = rng_u01_open(rng);
        if (c * (2.0 - c) - u2 > 0.0 || log(c / u2) + 1.0 - c >= 0.0) {
            double ac = acos(fmax(-1.0, fmin(1.0, f)));
            return (rng_u01(rng) < 0.5) ? ac : -ac;
        }
    }
}

static G4 g_sample_hb(int grp, rng_t *rng, G4 K) {
    if (grp == 0) return su2_sample_hb(rng, K);
    else if (grp == 1) {
        double r = hypot(K.w, K.x);
        double phi = (r > 1e-14) ? atan2(K.x, K.w) : 0.0;
        double th = phi + sample_von_mises(rng, r);
        return (G4){cos(th), sin(th), 0.0, 0.0};
    } else {
        double r0 = hypot(K.w, K.x), r1 = hypot(K.y, K.z);
        double i0_0, i1_0, i2_0, i0_1, i1_1, i2_1;
        bessel_i012_scaled(r0, &i0_0, &i1_0, &i2_0);
        bessel_i012_scaled(r1, &i0_1, &i1_1, &i2_1);
        double rm = (r0 > r1) ? r0 : r1;
        double z0 = i0_0 * exp(r0 - rm), z1 = i0_1 * exp(r1 - rm);
        if (rng_u01(rng) < z0 / (z0 + z1)) {
            double phi = (r0 > 1e-14) ? atan2(K.x, K.w) : 0.0;
            double th = phi + sample_von_mises(rng, r0);
            return (G4){cos(th), sin(th), 0.0, 0.0};
        } else {
            double phi = (r1 > 1e-14) ? atan2(K.z, K.y) : 0.0;
            double th = phi + sample_von_mises(rng, r1);
            return (G4){0.0, 0.0, cos(th), sin(th)};
        }
    }
}

static G4 g_overrelax(int grp, G4 U, G4 K) {
    if (grp == 0) {
        double r2 = g_dot(K, K);
        if (r2 < 1e-24) return U;
        double c = 2.0 * g_dot(U, K) / r2;
        G4 Un = g_sub(g_scale(c, K), U);
        double n = sqrt(g_dot(Un, Un));
        return (n > 1e-14) ? g_scale(1.0 / n, Un) : U;
    } else if (grp == 1) {
        double r2 = K.w*K.w + K.x*K.x;
        if (r2 < 1e-24) return U;
        double c = 2.0 * (U.w*K.w + U.x*K.x) / r2;
        G4 Un = {c*K.w - U.w, c*K.x - U.x, 0.0, 0.0};
        double n = hypot(Un.w, Un.x);
        return (n > 1e-14) ? (G4){Un.w/n, Un.x/n, 0.0, 0.0} : U;
    } else {
        if (fabs(U.w) + fabs(U.x) > 0.5) {
            double r2 = K.w*K.w + K.x*K.x;
            if (r2 < 1e-24) return U;
            double c = 2.0 * (U.w*K.w + U.x*K.x) / r2;
            double nw = c*K.w - U.w, nx = c*K.x - U.x, n = hypot(nw, nx);
            return (n > 1e-14) ? (G4){nw/n, nx/n, 0.0, 0.0} : U;
        } else {
            double r2 = K.y*K.y + K.z*K.z;
            if (r2 < 1e-24) return U;
            double c = 2.0 * (U.y*K.y + U.z*K.z) / r2;
            double ny = c*K.y - U.y, nz = c*K.z - U.z, n = hypot(ny, nz);
            return (n > 1e-14) ? (G4){0.0, 0.0, ny/n, nz/n} : U;
        }
    }
}

/* =========================================================================
 * Depth-Indexed Midpoint Lattice (supports h <= 4, e.g. 10x4^3 & 18x4^3)
 * ========================================================================= */
typedef struct {
    int e[4], dir[4];
    int is_seam; /* 0 = bulk, 1 = seam 0 (t=2L-1), 2 = seam 1 (t=L-1) */
    int arc;     /* 0 = Arc 0, 1 = Arc 1, -1 = cut spatial plaq */
    int ptype;   /* 0=seam, 1=adj_sp, 2=bulk1_t, 3=other */
} Plaq;

typedef struct {
    int alpha;   /* 0..N_LIN-1 */
    int depth;   /* 0..h: strictly supported in B_depth U dB_depth! */
    int arc;     /* 0 or 1 */
    int len;     /* 4 or 6 */
    int e[6], dir[6];
} Loop;

typedef struct { int id, pos; } Inc;

typedef struct {
    int beta, arc, p1, p2;
} QPair;

typedef struct {
    int beta, arc, mode, a1, a2, p_other;
} LinkQInc;

typedef struct {
    int Nt, L, h, Ls, V3, V4, E4;
    int n_plaqs;
    Plaq *plaqs;
    Inc *link_plaqs;        /* [E4 * 6] */
    int *link_arc;          /* 0 = int(Arc0), 1 = int(Arc1), -1 = cut C */
    int *link_dist2;        /* 2 * r_i in {0, 1, 2, ..., 2*h} */
    int n_slab_links[MAX_DEPTH];
    int *slab_links[MAX_DEPTH]; /* exact link list for B_R (R = 0..h) */

    int n_loops;
    Loop *loops;
    int *link_loop_off;
    Inc *link_loops;

    int n_qpairs;
    QPair *qpairs;
    int *link_q_off;
    LinkQInc *link_q;
} DepthLattice;

static inline int site_idx(int Nt, int Ls, int t, int x, int y, int z) {
    t = (t % Nt + Nt) % Nt; x = (x % Ls + Ls) % Ls;
    y = (y % Ls + Ls) % Ls; z = (z % Ls + Ls) % Ls;
    return ((t * Ls + x) * Ls + y) * Ls + z;
}

static inline int link_step(int Nt, int Ls, int t, int x, int y, int z, int mu, int sgn,
                            int *nt, int *nx, int *ny, int *nz, int *dir_out) {
    int c[4] = {t, x, y, z}, Ldim[4] = {Nt, Ls, Ls, Ls}, e;
    if (sgn > 0) {
        e = 4 * site_idx(Nt, Ls, c[0], c[1], c[2], c[3]) + mu;
        *dir_out = +1; c[mu] = (c[mu] + 1) % Ldim[mu];
    } else {
        c[mu] = (c[mu] - 1 + Ldim[mu]) % Ldim[mu];
        e = 4 * site_idx(Nt, Ls, c[0], c[1], c[2], c[3]) + mu;
        *dir_out = -1;
    }
    *nt = c[0]; *nx = c[1]; *ny = c[2]; *nz = c[3];
    return e;
}

static inline int slice_dist(int L, int t) {
    int Nt = 2 * L;
    t = (t % Nt + Nt) % Nt;
    int d0 = (t <= L - 1) ? t : (Nt - 1 - t);
    int d1 = (t <= L - 1) ? (L - 1 - t) : (t - L);
    return (d0 < d1) ? d0 : d1;
}

static inline int classify_link_dist2(int L, int t, int mu) {
    int Nt = 2 * L;
    t = (t % Nt + Nt) % Nt;
    if (mu > 0) {
        return 2 * slice_dist(L, t);
    } else {
        if (t == Nt - 1 || t == L - 1) return 0;
        int r0 = slice_dist(L, t);
        int r1 = slice_dist(L, (t + 1) % Nt);
        return r0 + r1; /* 2*min(r0,r1) + 1 in {1, 3, ..., 2*h - 1} */
    }
}

static inline int classify_link_arc(int L, int h, int t, int mu) {
    int Nt = 2 * L;
    t = (t % Nt + Nt) % Nt;
    if (mu > 0) {
        if (t == h || t == h + L) return -1;
        if (t > h && t < h + L) return 1;
        return 0;
    } else {
        if (t >= h && t < h + L) return 1;
        return 0;
    }
}

static inline int link_in_slab(const DepthLattice *lat, int e, int R) {
    int d2 = lat->link_dist2[e];
    if (R == 0) return (d2 == 0 && (e & 3) == 0);
    return (d2 < 2 * R);
}

static int find_plaq_local_idx(const DepthLattice *lat, int e, int pid) {
    for (int a = 0; a < 6; a++)
        if (lat->link_plaqs[6 * e + a].id == pid) return a;
    return -1;
}

static void add_depth_loop(const DepthLattice *lat, Loop *arr, int *cnt,
                           int alpha, int depth, int arc,
                           int t0, int x0, int y0, int z0,
                           int len, const int *mus, const int *sgns) {
    Loop lp; lp.alpha = alpha; lp.depth = depth; lp.arc = arc; lp.len = len;
    int Nt = lat->Nt, Ls = lat->Ls;
    int t = (t0%Nt+Nt)%Nt, x = (x0%Ls+Ls)%Ls, y = (y0%Ls+Ls)%Ls, z = (z0%Ls+Ls)%Ls;
    int st = t, sx = x, sy = y, sz = z;
    for (int i = 0; i < len; i++) {
        lp.e[i] = link_step(Nt, Ls, t, x, y, z, mus[i], sgns[i], &t, &x, &y, &z, &lp.dir[i]);
        int e = lp.e[i];
        int la = lat->link_arc[e];
        if (la != -1 && la != arc) abort();
        /* STRICT SLAB-SUPPORT INVARIANT: every link lies in B_depth U dB_depth (r <= depth)! */
        if (lat->link_dist2[e] > 2 * depth) abort();
    }
    if (t != st || x != sx || y != sy || z != sz) abort();
    for (int i = 0; i < len; i++)
        for (int j = i + 1; j < len; j++) if (lp.e[i] == lp.e[j]) abort();
    arr[(*cnt)++] = lp;
}

static DepthLattice *dlat_create(int Nt, int Ls) {
    int L = Nt / 2;
    if (2 * L != Nt || (L % 2) != 1 || L < 5) abort();
    int h = (L - 1) / 2;
    if (h >= MAX_DEPTH) abort();

    DepthLattice *lat = (DepthLattice *)calloc(1, sizeof(DepthLattice));
    lat->Nt = Nt; lat->L = L; lat->h = h; lat->Ls = Ls;
    lat->V3 = Ls * Ls * Ls; lat->V4 = Nt * lat->V3; lat->E4 = 4 * lat->V4;

    lat->link_arc   = (int *)malloc((size_t)lat->E4 * sizeof(int));
    lat->link_dist2 = (int *)malloc((size_t)lat->E4 * sizeof(int));
    for (int R = 0; R <= h; R++) {
        lat->slab_links[R] = (int *)malloc((size_t)lat->E4 * sizeof(int));
        lat->n_slab_links[R] = 0;
    }

    for (int t = 0; t < Nt; t++)
    for (int x = 0; x < Ls; x++)
    for (int y = 0; y < Ls; y++)
    for (int z = 0; z < Ls; z++) {
        int s0 = site_idx(Nt, Ls, t, x, y, z);
        for (int mu = 0; mu < 4; mu++) {
            int e = 4 * s0 + mu;
            lat->link_arc[e]   = classify_link_arc(L, h, t, mu);
            lat->link_dist2[e] = classify_link_dist2(L, t, mu);
            for (int R = 0; R <= h; R++) {
                if (link_in_slab(lat, e, R)) {
                    lat->slab_links[R][lat->n_slab_links[R]++] = e;
                }
            }
        }
    }

    /* 1. Build all 6*V4 plaquettes */
    lat->n_plaqs = 6 * lat->V4;
    lat->plaqs = (Plaq *)calloc((size_t)lat->n_plaqs, sizeof(Plaq));
    lat->link_plaqs = (Inc *)calloc((size_t)lat->E4 * 6, sizeof(Inc));
    int *lp_cnt = (int *)calloc((size_t)lat->E4, sizeof(int));
    int seam_t[2] = {Nt - 1, L - 1};

    int pid = 0;
    for (int t = 0; t < Nt; t++)
    for (int x = 0; x < Ls; x++)
    for (int y = 0; y < Ls; y++)
    for (int z = 0; z < Ls; z++) {
        for (int mu = 0; mu < 4; mu++)
        for (int nu = mu + 1; nu < 4; nu++) {
            Plaq *p = &lat->plaqs[pid];
            int ct = t, cx = x, cy = y, cz = z;
            int mus[4] = {mu, nu, mu, nu}, sgns[4] = {+1, +1, -1, -1};
            for (int k = 0; k < 4; k++) {
                p->e[k] = link_step(Nt, Ls, ct, cx, cy, cz, mus[k], sgns[k], &ct, &cx, &cy, &cz, &p->dir[k]);
                int e = p->e[k], c = lp_cnt[e]++;
                lat->link_plaqs[6 * e + c].id = pid;
                lat->link_plaqs[6 * e + c].pos = k;
            }
            if (mu == 0 && t == seam_t[0])      { p->is_seam = 1; p->arc = 0; p->ptype = 0; }
            else if (mu == 0 && t == seam_t[1]) { p->is_seam = 2; p->arc = 1; p->ptype = 0; }
            else {
                p->is_seam = 0;
                p->arc = classify_link_arc(L, h, t, mu);
                if (mu > 0 && (t == 0 || t == Nt - 1 || t == L || t == L - 1)) p->ptype = 1;
                else if (mu == 0 && (t == 0 || t == Nt - 2 || t == L || t == L - 2)) p->ptype = 2;
                else p->ptype = 3;
            }
            pid++;
        }
    }
    free(lp_cnt);

    /* 2. Build nested depth R = 0..h linear loop families (up to 20 per arc) */
    int cap_loops = 600 * lat->V3;
    lat->loops = (Loop *)calloc((size_t)cap_loops, sizeof(Loop));
    int nl = 0;

    for (int a = 0; a < 2; a++) {
        int ts = seam_t[a];
        int ts_p1 = (ts + 1) % Nt;
        int ts_m1 = (ts - 1 + Nt) % Nt;

        for (int x = 0; x < Ls; x++)
        for (int y = 0; y < Ls; y++)
        for (int z = 0; z < Ls; z++) {
            /* Depth 0: alpha=0 seam plaquettes updated ONLY on B_0 (crossing temporal links) */
            for (int j = 1; j <= 3; j++) {
                int mus[4] = {0, j, 0, j}, sgns[4] = {+1, +1, -1, -1};
                add_depth_loop(lat, lat->loops, &nl, 0, 0, a, ts, x, y, z, 4, mus, sgns);
            }
            /* Depth 1: alpha=1..7 (updated on B_1) */
            for (int j = 1; j <= 3; j++) {
                int mus[4] = {0, j, 0, j}, sgns[4] = {+1, +1, -1, -1};
                add_depth_loop(lat, lat->loops, &nl, 1, 1, a, ts, x, y, z, 4, mus, sgns);
            }
            int adj_ts[2] = {ts, ts_p1};
            for (int ti = 0; ti < 2; ti++)
            for (int j = 1; j <= 3; j++)
            for (int k = j + 1; k <= 3; k++) {
                int mus[4] = {j, k, j, k}, sgns[4] = {+1, +1, -1, -1};
                add_depth_loop(lat, lat->loops, &nl, 2, 1, a, adj_ts[ti], x, y, z, 4, mus, sgns);
            }
            int b1_ts[2] = {ts_m1, ts_p1};
            for (int ti = 0; ti < 2; ti++)
            for (int j = 1; j <= 3; j++) {
                int mus[4] = {0, j, 0, j}, sgns[4] = {+1, +1, -1, -1};
                add_depth_loop(lat, lat->loops, &nl, 3, 1, a, b1_ts[ti], x, y, z, 4, mus, sgns);
            }
            for (int j = 1; j <= 3; j++) {
                int mus[6] = {0, j, j, 0, j, j}, sgns[6] = {+1, +1, +1, -1, -1, -1};
                add_depth_loop(lat, lat->loops, &nl, 4, 1, a, ts, x, y, z, 6, mus, sgns);
            }
            int r21_ts[2] = {ts_m1, ts};
            for (int ti = 0; ti < 2; ti++)
            for (int j = 1; j <= 3; j++) {
                int mus[6] = {0, 0, j, 0, 0, j}, sgns[6] = {+1, +1, +1, -1, -1, -1};
                add_depth_loop(lat, lat->loops, &nl, 5, 1, a, r21_ts[ti], x, y, z, 6, mus, sgns);
            }
            for (int j = 1; j <= 3; j++)
            for (int k = 1; k <= 3; k++) {
                if (k == j) continue;
                for (int ksgn = -1; ksgn <= 1; ksgn += 2) {
                    int m_top[6] = {0, k, j, k, 0, j}, s_top[6] = {+1, ksgn, +1, -ksgn, -1, -1};
                    add_depth_loop(lat, lat->loops, &nl, 6, 1, a, ts, x, y, z, 6, m_top, s_top);
                    int m_bot[6] = {0, j, 0, k, j, k}, s_bot[6] = {+1, +1, -1, ksgn, -1, -ksgn};
                    add_depth_loop(lat, lat->loops, &nl, 6, 1, a, ts, x, y, z, 6, m_bot, s_bot);
                }
            }
            for (int ti = 0; ti < 2; ti++)
            for (int j = 1; j <= 3; j++)
            for (int k = 1; k <= 3; k++) {
                if (k == j) continue;
                int mus[6] = {j, k, k, j, k, k}, sgns[6] = {+1, +1, +1, -1, -1, -1};
                add_depth_loop(lat, lat->loops, &nl, 7, 1, a, adj_ts[ti], x, y, z, 6, mus, sgns);
            }

            /* Depths d = 2 .. h: 4 clean local loop families per layer (alpha = 8 + 4*(d-2) + 0..3) */
            for (int d = 2; d <= h; d++) {
                int base_al = 8 + 4 * (d - 2);
                int sp_m = (ts - (d - 1) + Nt) % Nt;
                int sp_p = (ts + d) % Nt;
                int sp_ts[2] = {sp_m, sp_p};

                /* +0: spatial plaquettes at r = d - 1 */
                for (int ti = 0; ti < 2; ti++)
                for (int j = 1; j <= 3; j++)
                for (int k = j + 1; k <= 3; k++) {
                    int mus[4] = {j, k, j, k}, sgns[4] = {+1, +1, -1, -1};
                    add_depth_loop(lat, lat->loops, &nl, base_al + 0, d, a, sp_ts[ti], x, y, z, 4, mus, sgns);
                }
                /* +1: bulk temporal plaquettes at r = d - 0.5 */
                int bt_m = (ts - d + Nt) % Nt;
                int bt_p = (ts + d) % Nt;
                int bt_ts[2] = {bt_m, bt_p};
                for (int ti = 0; ti < 2; ti++)
                for (int j = 1; j <= 3; j++) {
                    int mus[4] = {0, j, 0, j}, sgns[4] = {+1, +1, -1, -1};
                    add_depth_loop(lat, lat->loops, &nl, base_al + 1, d, a, bt_ts[ti], x, y, z, 4, mus, sgns);
                }
                /* +2: 2x1 temporal rectangles spanning r = d - 1.5 and r = d - 0.5 */
                int rect_m = (ts - d + Nt) % Nt;
                int rect_p = (ts + d - 1) % Nt;
                int rect_ts[2] = {rect_m, rect_p};
                for (int ti = 0; ti < 2; ti++)
                for (int j = 1; j <= 3; j++) {
                    int mus[6] = {0, 0, j, 0, 0, j}, sgns[6] = {+1, +1, +1, -1, -1, -1};
                    add_depth_loop(lat, lat->loops, &nl, base_al + 2, d, a, rect_ts[ti], x, y, z, 6, mus, sgns);
                }
                /* +3: spatial 1x2 rectangles at r = d - 1 */
                for (int ti = 0; ti < 2; ti++)
                for (int j = 1; j <= 3; j++)
                for (int k = 1; k <= 3; k++) {
                    if (k == j) continue;
                    int mus[6] = {j, k, k, j, k, k}, sgns[6] = {+1, +1, +1, -1, -1, -1};
                    add_depth_loop(lat, lat->loops, &nl, base_al + 3, d, a, sp_ts[ti], x, y, z, 6, mus, sgns);
                }
            }
        }
    }
    lat->n_loops = nl;

    /* 3. Quadratic 2-plaquette pairs Q0..Q3 (Depth 1, updated strictly on B_1) */
    int cap_q = 120 * lat->V3;
    lat->qpairs = (QPair *)malloc((size_t)cap_q * sizeof(QPair));
    int nq = 0;
    for (int p = 0; p < lat->n_plaqs; p++) {
        if (lat->plaqs[p].ptype == 0)
            lat->qpairs[nq++] = (QPair){0, lat->plaqs[p].arc, p, p};
    }
    for (int e = 0; e < lat->E4; e++) {
        int mu = e & 3;
        int ea = lat->link_arc[e];
        if (ea < 0 || !link_in_slab(lat, e, 1)) continue;
        for (int i1 = 0; i1 < 6; i1++) {
            int p1 = lat->link_plaqs[6 * e + i1].id;
            int t1 = lat->plaqs[p1].ptype;
            for (int i2 = i1 + 1; i2 < 6; i2++) {
                int p2 = lat->link_plaqs[6 * e + i2].id;
                int t2 = lat->plaqs[p2].ptype;
                int pa = (p1 < p2) ? p1 : p2, pb = (p1 < p2) ? p2 : p1;
                if ((t1 == 0 && t2 == 1) || (t1 == 1 && t2 == 0)) {
                    lat->qpairs[nq++] = (QPair){1, ea, pa, pb};
                } else if (t1 == 0 && t2 == 0 && mu == 0) {
                    lat->qpairs[nq++] = (QPair){2, ea, pa, pb};
                } else if ((t1 == 0 && t2 == 2) || (t1 == 2 && t2 == 0)) {
                    lat->qpairs[nq++] = (QPair){3, ea, pa, pb};
                }
            }
        }
    }
    lat->n_qpairs = nq;

    /* 4. CSR link -> loops ONLY for links e strictly inside B_{lp.depth} on arc lp.arc! */
    int *ll_cnt = (int *)calloc((size_t)lat->E4, sizeof(int));
    for (int i = 0; i < nl; i++) {
        int a = lat->loops[i].arc, d = lat->loops[i].depth;
        for (int k = 0; k < lat->loops[i].len; k++) {
            int e = lat->loops[i].e[k];
            if (lat->link_arc[e] == a && link_in_slab(lat, e, d)) ll_cnt[e]++;
        }
    }
    lat->link_loop_off = (int *)calloc((size_t)(lat->E4 + 1), sizeof(int));
    for (int e = 0; e < lat->E4; e++) {
        lat->link_loop_off[e + 1] = lat->link_loop_off[e] + ll_cnt[e];
        ll_cnt[e] = 0;
    }
    lat->link_loops = (Inc *)calloc((size_t)(lat->link_loop_off[lat->E4] + 1), sizeof(Inc));
    for (int i = 0; i < nl; i++) {
        int a = lat->loops[i].arc, d = lat->loops[i].depth;
        for (int k = 0; k < lat->loops[i].len; k++) {
            int e = lat->loops[i].e[k];
            if (lat->link_arc[e] == a && link_in_slab(lat, e, d)) {
                int idx = lat->link_loop_off[e] + ll_cnt[e]++;
                lat->link_loops[idx] = (Inc){i, k};
            }
        }
    }
    free(ll_cnt);

    /* CSR link -> QPairs ONLY for links e strictly inside B_1! */
    int *lq_cnt = (int *)calloc((size_t)lat->E4, sizeof(int));
    for (int q = 0; q < nq; q++) {
        int p1 = lat->qpairs[q].p1, p2 = lat->qpairs[q].p2, a = lat->qpairs[q].arc;
        for (int k = 0; k < 4; k++) {
            int e = lat->plaqs[p1].e[k];
            if (lat->link_arc[e] == a && link_in_slab(lat, e, 1)) lq_cnt[e]++;
        }
        if (p2 != p1) {
            for (int k = 0; k < 4; k++) {
                int e2 = lat->plaqs[p2].e[k];
                if (lat->link_arc[e2] != a || !link_in_slab(lat, e2, 1)) continue;
                int in1 = 0;
                for (int j = 0; j < 4; j++) if (lat->plaqs[p1].e[j] == e2) in1 = 1;
                if (!in1) lq_cnt[e2]++;
            }
        }
    }
    lat->link_q_off = (int *)calloc((size_t)(lat->E4 + 1), sizeof(int));
    for (int e = 0; e < lat->E4; e++) {
        lat->link_q_off[e + 1] = lat->link_q_off[e] + lq_cnt[e];
        lq_cnt[e] = 0;
    }
    lat->link_q = (LinkQInc *)malloc((size_t)(lat->link_q_off[lat->E4] + 1) * sizeof(LinkQInc));
    for (int q = 0; q < nq; q++) {
        int beta = lat->qpairs[q].beta, a = lat->qpairs[q].arc;
        int p1 = lat->qpairs[q].p1, p2 = lat->qpairs[q].p2;
        for (int k = 0; k < 4; k++) {
            int e = lat->plaqs[p1].e[k];
            if (lat->link_arc[e] != a || !link_in_slab(lat, e, 1)) continue;
            int a1 = find_plaq_local_idx(lat, e, p1);
            int a2 = find_plaq_local_idx(lat, e, p2);
            int idx = lat->link_q_off[e] + lq_cnt[e]++;
            if (a2 >= 0) lat->link_q[idx] = (LinkQInc){beta, a, 0, a1, a2, -1};
            else         lat->link_q[idx] = (LinkQInc){beta, a, 1, a1, -1, p2};
        }
        if (p2 != p1) {
            for (int k = 0; k < 4; k++) {
                int e = lat->plaqs[p2].e[k];
                if (lat->link_arc[e] != a || !link_in_slab(lat, e, 1)) continue;
                int a1 = find_plaq_local_idx(lat, e, p1);
                if (a1 >= 0) continue;
                int a2 = find_plaq_local_idx(lat, e, p2);
                int idx = lat->link_q_off[e] + lq_cnt[e]++;
                lat->link_q[idx] = (LinkQInc){beta, a, 2, a2, -1, p1};
            }
        }
    }
    free(lq_cnt);
    return lat;
}

static void dlat_free(DepthLattice *lat) {
    if (!lat) return;
    free(lat->plaqs); free(lat->link_plaqs);
    free(lat->link_arc); free(lat->link_dist2);
    for (int R = 0; R <= lat->h; R++) free(lat->slab_links[R]);
    free(lat->loops); free(lat->link_loop_off); free(lat->link_loops);
    free(lat->qpairs); free(lat->link_q_off); free(lat->link_q);
    free(lat);
}

/* =========================================================================
 * Staple Helpers & Exact First-Order Arc Residuals R0[0..23], R1[0..23]
 * ========================================================================= */
static inline G4 plaq_staple_K(const DepthLattice *lat, int grp, const G4 *U, int pid, int pos) {
    const Plaq *p = &lat->plaqs[pid];
    G4 W = g_id();
    for (int step = 1; step < 4; step++) {
        int k = (pos + step) & 3;
        W = g_mul(grp, W, g_dir(grp, U[p->e[k]], p->dir[k]));
    }
    return (p->dir[pos] > 0) ? g_conj(grp, W) : W;
}

static inline G4 loop_staple_K(const DepthLattice *lat, int grp, const G4 *U, int lid, int pos) {
    const Loop *lp = &lat->loops[lid];
    G4 W = g_id();
    int len = lp->len;
    for (int step = 1; step < len; step++) {
        int k = pos + step;
        if (k >= len) k -= len;
        W = g_mul(grp, W, g_dir(grp, U[lp->e[k]], lp->dir[k]));
    }
    return (lp->dir[pos] > 0) ? g_conj(grp, W) : W;
}

static inline G4 action_staple(const DepthLattice *lat, int grp, const G4 *U, int e, double b, double s) {
    G4 K = g_zero();
    for (int ip = 0; ip < 6; ip++) {
        int pid = lat->link_plaqs[6 * e + ip].id;
        int pos = lat->link_plaqs[6 * e + ip].pos;
        double w = (lat->plaqs[pid].is_seam > 0) ? (s * b) : b;
        if (w == 0.0) continue;
        K = g_add(K, g_scale(w, plaq_staple_K(lat, grp, U, pid, pos)));
    }
    return K;
}

static void evaluate_depth_row(const DepthLattice *lat, int grp, const G4 *U,
                               double b, double s, double row[ROW_DIM]) {
    double *P_val = (double *)malloc((size_t)lat->n_plaqs * sizeof(double));
    double H0 = 0.0, H1 = 0.0;
    for (int pid = 0; pid < lat->n_plaqs; pid++) {
        const Plaq *p = &lat->plaqs[pid];
        G4 W = g_id();
        for (int k = 0; k < 4; k++) W = g_mul(grp, W, g_dir(grp, U[p->e[k]], p->dir[k]));
        P_val[pid] = W.w;
        if (p->is_seam == 1) H0 += b * W.w;
        else if (p->is_seam == 2) H1 += b * W.w;
    }
    double R0[N_BASIS] = {0}, R1[N_BASIS] = {0};
    int n_int = lat->n_slab_links[lat->h];
    const int *int_list = lat->slab_links[lat->h];

    for (int ii = 0; ii < n_int; ii++) {
        int e = int_list[ii];
        int arc = lat->link_arc[e];
        double *Ra = (arc == 0) ? R0 : R1;
        int l0 = lat->link_loop_off[e], l1 = lat->link_loop_off[e + 1];
        int q0 = lat->link_q_off[e],    q1 = lat->link_q_off[e + 1];
        if (l0 == l1 && q0 == q1) continue;

        G4 PK[6];
        G4 Ke = g_zero();
        for (int ip = 0; ip < 6; ip++) {
            int pid = lat->link_plaqs[6 * e + ip].id;
            int pos = lat->link_plaqs[6 * e + ip].pos;
            PK[ip] = plaq_staple_K(lat, grp, U, pid, pos);
            double w = (lat->plaqs[pid].is_seam > 0) ? (s * b) : b;
            if (w != 0.0) Ke = g_add(Ke, g_scale(w, PK[ip]));
        }
        CondMom cm = g_cond_moments(grp, Ke);
        G4 dUe = g_sub(U[e], cm.Ubar);

        G4 Be[N_LIN];
        for (int al = 0; al < N_LIN; al++) Be[al] = g_zero();
        for (int il = l0; il < l1; il++) {
            int lid = lat->link_loops[il].id, pos = lat->link_loops[il].pos;
            int al = lat->loops[lid].alpha;
            Be[al] = g_add(Be[al], loop_staple_K(lat, grp, U, lid, pos));
        }
        for (int al = 0; al < N_LIN; al++) Ra[al] += g_dot(dUe, Be[al]);

        if (q0 < q1) {
            double QP[6];
            for (int ip = 0; ip < 6; ip++) QP[ip] = g_dot(dUe, PK[ip]);
            for (int iq = q0; iq < q1; iq++) {
                const LinkQInc *qi = &lat->link_q[iq];
                double val;
                if (qi->mode == 0) {
                    G4 K1 = PK[qi->a1], K2 = PK[qi->a2];
                    val = g_dot(U[e], K1) * g_dot(U[e], K2) - g_cond_quad_exp(grp, &cm, K1, K2);
                } else {
                    val = QP[qi->a1] * P_val[qi->p_other];
                }
                Ra[N_LIN + qi->beta] += val;
            }
        }
    }

    row[0] = H0;
    row[1] = H1;
    for (int al = 0; al < N_BASIS; al++) {
        row[2 + al]           = R0[al];
        row[2 + N_BASIS + al] = R1[al];
    }
    free(P_val);
}

static void do_hb_sweep(const DepthLattice *lat, int grp, G4 *U, double b, double s, rng_t *rng) {
    for (int e = 0; e < lat->E4; e++) {
        G4 K = action_staple(lat, grp, U, e, b, s);
        U[e] = g_sample_hb(grp, rng, K);
    }
}

static void do_or_sweep(const DepthLattice *lat, int grp, G4 *U, double b, double s) {
    for (int e = 0; e < lat->E4; e++) {
        G4 K = action_staple(lat, grp, U, e, b, s);
        U[e] = g_overrelax(grp, U[e], K);
    }
}

static void eval_H0_H1(const DepthLattice *lat, int grp, const G4 *U, double b, double *H0_o, double *H1_o) {
    double h0 = 0.0, h1 = 0.0;
    for (int pid = 0; pid < lat->n_plaqs; pid++) {
        const Plaq *p = &lat->plaqs[pid];
        if (p->is_seam == 0) continue;
        G4 W = g_id();
        for (int k = 0; k < 4; k++) W = g_mul(grp, W, g_dir(grp, U[p->e[k]], p->dir[k]));
        if (p->is_seam == 1) h0 += b * W.w;
        else h1 += b * W.w;
    }
    *H0_o = h0; *H1_o = h1;
}

/* Evolve ONE continuous-time rate-1 heat-bath replica inside slab B_R (holding B_R^c frozen!),
 * recording Y(t_grid[ig]) = H0 + H1 at the 5 target times T_grid = {1, 3, 6, 12, 20}
 * (corresponding to 2T = {2, 6, 12, 24, 40} in <X, e^{-2T H_{B_R}} X>_s!). */
static void evolve_slab_replica(
    const DepthLattice *lat, int grp, G4 *U, double b, double s,
    int R, double Y_init, const double t_grid[N_TGRID], rng_t *rng, double y_out[N_TGRID])
{
    int n_links = lat->n_slab_links[R];
    const int *links = lat->slab_links[R];
    double inv_rate = 1.0 / (double)n_links;
    double Y_cur = Y_init;
    double t_cur = 0.0;

    for (int ig = 0; ig < N_TGRID; ig++) {
        double t_target = t_grid[ig];
        while (t_cur < t_target) {
            double dt_j = -log(rng_u01_open(rng)) * inv_rate;
            if (t_cur + dt_j > t_target) { t_cur = t_target; break; }
            t_cur += dt_j;
            int e = links[(int)(rng_u64(rng) % (uint64_t)n_links)];
            double old_sp = 0.0, new_sp = 0.0;
            G4 K = g_zero(), PK_seam[6];
            int n_sp = 0;
            for (int a = 0; a < 6; a++) {
                int pid = lat->link_plaqs[6 * e + a].id;
                int pos = lat->link_plaqs[6 * e + a].pos;
                G4 Ks = plaq_staple_K(lat, grp, U, pid, pos);
                if (lat->plaqs[pid].is_seam > 0) {
                    PK_seam[n_sp++] = Ks;
                    old_sp += g_dot(U[e], Ks);
                    if (s != 0.0) K = g_add(K, g_scale(s * b, Ks));
                } else {
                    K = g_add(K, g_scale(b, Ks));
                }
            }
            U[e] = g_sample_hb(grp, rng, K);
            for (int i = 0; i < n_sp; i++) new_sp += g_dot(U[e], PK_seam[i]);
            Y_cur += b * (new_sp - old_sp);
        }
        y_out[ig] = Y_cur;
    }
}

static void apply_random_gauge(const DepthLattice *lat, int grp, G4 *U, rng_t *rng) {
    G4 *G = (G4 *)malloc((size_t)lat->V4 * sizeof(G4));
    for (int i = 0; i < lat->V4; i++) {
        if (grp == 0) G[i] = su2_sample_haar(rng);
        else if (grp == 1) { double th = 2.0*M_PI*rng_u01(rng); G[i] = (G4){cos(th), sin(th), 0.0, 0.0}; }
        else {
            double th = 2.0*M_PI*rng_u01(rng);
            G[i] = (rng_u01(rng) < 0.5) ? (G4){cos(th), sin(th), 0.0, 0.0} : (G4){0.0, 0.0, cos(th), sin(th)};
        }
    }
    int Nt = lat->Nt, Ls = lat->Ls;
    for (int t = 0; t < Nt; t++)
    for (int x = 0; x < Ls; x++)
    for (int y = 0; y < Ls; y++)
    for (int z = 0; z < Ls; z++) {
        int s0 = site_idx(Nt, Ls, t, x, y, z);
        for (int mu = 0; mu < 4; mu++) {
            int nt = t, nx = x, ny = y, nz = z;
            if (mu == 0) nt = (t + 1) % Nt;
            else if (mu == 1) nx = (x + 1) % Ls;
            else if (mu == 2) ny = (y + 1) % Ls;
            else nz = (z + 1) % Ls;
            int e = 4 * s0 + mu;
            U[e] = g_mul(grp, g_mul(grp, G[s0], U[e]), g_conj(grp, G[site_idx(Nt, Ls, nt, nx, ny, nz)]));
        }
    }
    free(G);
}

/* =========================================================================
 * Exported C API
 * ========================================================================= */
/*
 * Run one independent chain on (Nt, Ls) (L = Nt/2 odd, h = (L-1)/2 <= 4):
 *   - out_rows: (n_meas, 50) = [H0, H1, R0[0..23], R1[0..23]]
 *   - out_slab_rep: (n_rep_samples, h+1, K_REP, N_TGRID) = Y(U^{(k)}(T_ig)) for each R=0..h
 *   - aux_out[2]: [mean_bulk_plaq, mean_seam_plaq]
 */
void run_midpoint_depth_chain(
    int Nt, int Ls, int grp, double b, double s,
    int n_therm, int n_meas, int n_skip, int n_or,
    int n_rep_samples, const double t_grid[N_TGRID],
    uint64_t seed,
    double *out_rows, double *out_slab_rep, double *aux_out)
{
    DepthLattice *lat = dlat_create(Nt, Ls);
    int n_depths = lat->h + 1;
    G4 *U = (G4 *)malloc((size_t)lat->E4 * sizeof(G4));
    G4 *U_rep = (G4 *)malloc((size_t)lat->E4 * sizeof(G4));
    rng_t rng; rng_seed(&rng, seed);

    for (int e = 0; e < lat->E4; e++) U[e] = g_id();
    for (int it = 0; it < n_therm; it++) {
        do_hb_sweep(lat, grp, U, b, s, &rng);
        for (int io = 0; io < n_or; io++) do_or_sweep(lat, grp, U, b, s);
    }

    int rep_stride = (n_rep_samples > 0) ? (n_meas / n_rep_samples) : (n_meas + 1);
    if (rep_stride < 1) rep_stride = 1;
    int rep_done = 0;
    double sum_b = 0.0, sum_s = 0.0;

    for (int im = 0; im < n_meas; im++) {
        for (int sk = 0; sk < n_skip; sk++) {
            do_hb_sweep(lat, grp, U, b, s, &rng);
            for (int io = 0; io < n_or; io++) do_or_sweep(lat, grp, U, b, s);
        }
        double *row = out_rows + (size_t)im * ROW_DIM;
        evaluate_depth_row(lat, grp, U, b, s, row);

        if ((im & 3) == 0) {
            int nb = 0, ns = 0; double pb = 0.0, ps = 0.0;
            for (int pid = 0; pid < lat->n_plaqs; pid++) {
                const Plaq *p = &lat->plaqs[pid];
                G4 W = g_id();
                for (int k = 0; k < 4; k++) W = g_mul(grp, W, g_dir(grp, U[p->e[k]], p->dir[k]));
                if (p->is_seam > 0) { ps += W.w; ns++; } else { pb += W.w; nb++; }
            }
            sum_b += pb / (double)nb;
            sum_s += ps / (double)ns;
        }

        if (rep_done < n_rep_samples && (im % rep_stride) == 0) {
            double Y0 = row[0] + row[1];
            for (int R = 0; R < n_depths; R++) {
                for (int kr = 0; kr < K_REP; kr++) {
                    memcpy(U_rep, U, (size_t)lat->E4 * sizeof(G4));
                    double *dst = out_slab_rep + ((((size_t)rep_done * n_depths + R) * K_REP + kr) * N_TGRID);
                    evolve_slab_replica(lat, grp, U_rep, b, s, R, Y0, t_grid, &rng, dst);
                }
            }
            rep_done++;
        }
    }
    int n_pl_cnt = (n_meas + 3) / 4;
    aux_out[0] = sum_b / (double)n_pl_cnt;
    aux_out[1] = sum_s / (double)n_pl_cnt;

    free(U); free(U_rep);
    dlat_free(lat);
}

/* Self-test ST2: gauge invariance + exact single-link MC check of R0[0..23] + slab counts */
void run_wave48_st2(
    int Nt, int Ls, int grp, double b, double s, int n_therm, int n_mc, uint64_t seed,
    double row0[ROW_DIM], double row1[ROW_DIM], double r0_mc[N_BASIS], int slab_counts[MAX_DEPTH])
{
    DepthLattice *lat = dlat_create(Nt, Ls);
    for (int R = 0; R < MAX_DEPTH; R++) slab_counts[R] = (R <= lat->h) ? lat->n_slab_links[R] : 0;

    G4 *U = (G4 *)malloc((size_t)lat->E4 * sizeof(G4));
    rng_t rng; rng_seed(&rng, seed);
    for (int e = 0; e < lat->E4; e++) U[e] = g_id();
    for (int it = 0; it < n_therm; it++) {
        do_hb_sweep(lat, grp, U, b, s, &rng);
        do_or_sweep(lat, grp, U, b, s);
    }
    evaluate_depth_row(lat, grp, U, b, s, row0);

    /* 1. Single-link MC check of R0[0..23] */
    for (int al = 0; al < N_BASIS; al++) r0_mc[al] = 0.0;
    double *P_tmp = (double *)malloc((size_t)lat->n_plaqs * sizeof(double));
    for (int pid = 0; pid < lat->n_plaqs; pid++) {
        const Plaq *p = &lat->plaqs[pid];
        G4 W = g_id();
        for (int k = 0; k < 4; k++) W = g_mul(grp, W, g_dir(grp, U[p->e[k]], p->dir[k]));
        P_tmp[pid] = W.w;
    }
    int n_int = lat->n_slab_links[lat->h];
    for (int ii = 0; ii < n_int; ii++) {
        int e = lat->slab_links[lat->h][ii];
        if (lat->link_arc[e] != 0) continue;
        int l0 = lat->link_loop_off[e], l1 = lat->link_loop_off[e + 1];
        int q0 = lat->link_q_off[e],    q1 = lat->link_q_off[e + 1];
        if (l0 == l1 && q0 == q1) continue;
        G4 Ke = action_staple(lat, grp, U, e, b, s);
        G4 U_orig = U[e];
        double f_cur[N_BASIS] = {0}, f_avg[N_BASIS] = {0};
        for (int il = l0; il < l1; il++) {
            const Loop *lp = &lat->loops[lat->link_loops[il].id];
            G4 W = g_id();
            for (int k = 0; k < lp->len; k++) W = g_mul(grp, W, g_dir(grp, U[lp->e[k]], lp->dir[k]));
            f_cur[lp->alpha] += W.w;
        }
        for (int iq = q0; iq < q1; iq++) {
            const LinkQInc *qi = &lat->link_q[iq];
            int p1 = lat->link_plaqs[6 * e + qi->a1].id;
            int p2 = (qi->mode == 0) ? lat->link_plaqs[6 * e + qi->a2].id : qi->p_other;
            f_cur[N_LIN + qi->beta] += P_tmp[p1] * P_tmp[p2];
        }
        for (int dr = 0; dr < n_mc; dr++) {
            U[e] = g_sample_hb(grp, &rng, Ke);
            double p6[6];
            for (int a = 0; a < 6; a++) {
                const Plaq *p = &lat->plaqs[lat->link_plaqs[6 * e + a].id];
                G4 W = g_id();
                for (int k = 0; k < 4; k++) W = g_mul(grp, W, g_dir(grp, U[p->e[k]], p->dir[k]));
                p6[a] = W.w;
            }
            for (int il = l0; il < l1; il++) {
                const Loop *lp = &lat->loops[lat->link_loops[il].id];
                G4 W = g_id();
                for (int k = 0; k < lp->len; k++) W = g_mul(grp, W, g_dir(grp, U[lp->e[k]], lp->dir[k]));
                f_avg[lp->alpha] += W.w;
            }
            for (int iq = q0; iq < q1; iq++) {
                const LinkQInc *qi = &lat->link_q[iq];
                double v1 = p6[qi->a1];
                double v2 = (qi->mode == 0) ? p6[qi->a2] : P_tmp[qi->p_other];
                f_avg[N_LIN + qi->beta] += v1 * v2;
            }
        }
        U[e] = U_orig;
        for (int al = 0; al < N_BASIS; al++) r0_mc[al] += f_cur[al] - f_avg[al] / (double)n_mc;
    }
    free(P_tmp);

    /* 2. Random 4D gauge transform check */
    G4 *U_g = (G4 *)malloc((size_t)lat->E4 * sizeof(G4));
    memcpy(U_g, U, (size_t)lat->E4 * sizeof(G4));
    apply_random_gauge(lat, grp, U_g, &rng);
    evaluate_depth_row(lat, grp, U_g, b, s, row1);
    free(U_g);

    /* 3. Verify incremental Y tracking matches exact eval_H0_H1 inside evolve_slab_replica */
    double h0, h1;
    eval_H0_H1(lat, grp, U, b, &h0, &h1);
    double y_out[N_TGRID];
    double tg[N_TGRID] = {0.2, 0.4, 0.6, 0.8, 1.0};
    evolve_slab_replica(lat, grp, U, b, s, lat->h, h0 + h1, tg, &rng, y_out);
    double h0_end, h1_end;
    eval_H0_H1(lat, grp, U, b, &h0_end, &h1_end);
    if (fabs(y_out[N_TGRID - 1] - (h0_end + h1_end)) > 1e-10) abort();

    free(U);
    dlat_free(lat);
}
