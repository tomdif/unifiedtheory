/*
 * _wave50_neutral_107_kernel.c
 *
 * Wave 50 Part 2 — Exp B: Direct 4D Test of Wave 85 Thm E85-1 (Zero-Sign-Problem
 * Neutral #107 + #130 Center-Flip Fusion mu_s^{(0)}) vs Ordinary #107 (mu_s^{ord})
 * on 10x4^3 (2L = 10, L = 5, h = 2) at b in {2.30 (crossover), 3.00 (small-box
 * electric-winding regime)} across:
 *   grp = 0: SU(2), grp = 1: KT-1 U(1), grp = 2: KT-2 TRUE O(2)
 *
 * Exact Thm E85-1 Extended Neutral Measure mu_s^{(0)}(U_0, a_0, U_1, a_1, V_0, V_1):
 *   - Cut slices: V_0 at t = 0, V_1 at t = L = 5.
 *   - Midpoint seams: Seam 0 at t = h = 2 -> 3 (coupling s*b), Seam 1 at t = L+h = 7 -> 8 (s*b).
 *   - Internal center flips a_0, a_1 in F_2^3 attached to cut slice V_0:
 *       Arc 0 touches a_0 . V_0 across temporal plaquettes t = 0 -> 1 (flips sign on x_i = 0 when a_0[i]=1)
 *       Arc 1 touches a_1 . V_0 across temporal plaquettes t = 9 -> 0 (flips sign on x_i = 0 when a_1[i]=1)
 *       Spatial plaquettes inside V_0 are 100% invariant ((-1)^2 = +1)!
 *   - Zero-barrier exact detailed-balance cluster updates (ALL verified against total_action < 1e-13 in ST1!):
 *       (1) Seam-twist flip inside Arc 0: flip a_0[i] + spatial links at x_i=0 on t=1,2 (dS = -2*s*W_seam0_i)
 *       (2) Seam-twist flip inside Arc 1: flip a_1[i] + spatial links at x_i=0 on t=8,9 (dS = -2*s*W_seam1_i)
 *       (3) Zero-action V_0 flip: flip a_0[i], a_1[i] + spatial links at x_i=0 on t=0 (dS = 0 identically!)
 *       (4) Zero-action V_1+ring flip: flip a_0[i], a_1[i] + spatial links at x_i=0 on t=1..9 (dS = 0!)
 *       (5) Exact half-lattice center flip (in BOTH ord & neut!): flip spatial links at x_i=0 on t=3..7
 *           (dS = -2*s*(W_seam0_i + W_seam1_i) — guarantees 100% electric-sector ergodicity even in ord!)
 *       (6) Exact single-link HB + OR sweeps on all links.
 *   - Exact admissible R = 1 arc-supported Heat-Bath Krylov trials (K = 1, 2, 3 on M_REP = 6 replicas)
 *     strictly inside B_1^{(0)} (t=2 temporal + t=2,3 spatial) and B_1^{(1)} (t=7 temporal + t=7,8 spatial),
 *     strictly disjoint from V_0 (t=0) and V_1 (t=5) so E[R_k | V_0, V_1] = 0 IDENTICALLY in BOTH ord & neut!
 *
 * Strictly confined to route_f_formal_comp/.
 * Compile:
 *   cc -O3 -march=native -shared -fPIC -Wall -Wextra -Werror \
 *      -o _wave50_neutral_107_kernel.so _wave50_neutral_107_kernel.c -lm
 */

#include <math.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846264338327950288
#endif

#define NT 10
#define LS 4
#define V_SP 64
#define N_SITES (NT * V_SP)
#define N_LINKS (4 * N_SITES)
#define K_MAX 3
#define M_REP 6

/* ---------- xoshiro256** PRNG ---------- */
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
static inline double rng_u01(rng_t *r) { return (double)(rng_u64(r) >> 11) * (1.0 / 9007199254740992.0); }
static inline double rng_u01_open(rng_t *r) { return ((double)(rng_u64(r) >> 11) + 0.5) * (1.0 / 9007199254740992.0); }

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

/* Patched exact von Mises sampler (r < 0.05 exact rejection!) */
static double sample_von_mises(rng_t *rng, double r) {
    if (r < 0.05) {
        for (;;) {
            double th = (2.0 * rng_u01(rng) - 1.0) * M_PI;
            if (rng_u01(rng) <= exp(r * (cos(th) - 1.0))) return th;
        }
    }
    double tau = 1.0 + sqrt(1.0 + 4.0 * r * r);
    double rho = (tau - sqrt(2.0 * tau)) / (2.0 * r);
    double rv = (1.0 + rho * rho) / (2.0 * rho);
    for (;;) {
        double u1 = rng_u01(rng), u2 = rng_u01_open(rng), u3 = rng_u01(rng);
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

/* ---------- Unified G4 Algebra (SU(2)=0, U(1)=1, TRUE O(2)=2) ---------- */
typedef struct { double w, x, y, z; } G4;

static inline G4 g_id(void) { return (G4){1.0, 0.0, 0.0, 0.0}; }
static inline G4 g_neg(G4 a) { return (G4){-a.w, -a.x, -a.y, -a.z}; }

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
        if (n > 0.0) { double inv = 1.0/n; return (G4){a.w*inv, a.x*inv, a.y*inv, a.z*inv}; }
        return g_id();
    } else if (grp == 1) {
        double n = hypot(a.w, a.x);
        if (n > 0.0) return (G4){a.w/n, a.x/n, 0.0, 0.0};
        return g_id();
    } else {
        double n0 = hypot(a.w, a.x), n1 = hypot(a.y, a.z);
        if (n0 >= n1) return (n0 > 0.0) ? (G4){a.w/n0, a.x/n0, 0.0, 0.0} : g_id();
        else          return (G4){0.0, 0.0, a.y/n1, a.z/n1};
    }
}

static G4 su2_sample_haar(rng_t *rng) {
    double u1, u2, s1, u3, u4, s2;
    do { u1 = 2.0*rng_u01(rng)-1.0; u2 = 2.0*rng_u01(rng)-1.0; s1 = u1*u1+u2*u2; } while (s1 >= 1.0 || s1 == 0.0);
    do { u3 = 2.0*rng_u01(rng)-1.0; u4 = 2.0*rng_u01(rng)-1.0; s2 = u3*u3+u4*u4; } while (s2 >= 1.0 || s2 == 0.0);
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
            double lam;
            for (;;) {
                double r1 = rng_u01_open(rng), r2 = rng_u01_open(rng), r3 = rng_u01_open(rng), r4 = rng_u01(rng);
                double c2 = cos(2.0 * M_PI * r2);
                lam = -(log(r1) + c2 * c2 * log(r3)) / (2.0 * r);
                if (lam > 1.0) continue;
                if (r4 * r4 <= 1.0 - lam) break;
            }
            x0 = 1.0 - 2.0 * lam;
        } else {
            double em2r = exp(-2.0 * r);
            for (;;) {
                double u1 = rng_u01(rng), u2 = rng_u01(rng);
                double z = 1.0 - u1 * (1.0 - em2r);
                x0 = 1.0 + log(z) / r;
                if (x0 < -1.0) x0 = -1.0;
                if (x0 > 1.0) x0 = 1.0;
                if (u2 * u2 <= 1.0 - x0 * x0) break;
            }
        }
        double rad = sqrt(fmax(0.0, 1.0 - x0 * x0));
        double phi = 2.0 * M_PI * rng_u01(rng);
        double cth = 2.0 * rng_u01(rng) - 1.0;
        double sth = sqrt(fmax(0.0, 1.0 - cth * cth));
        G4 V = {x0, rad * sth * cos(phi), rad * sth * sin(phi), rad * cth};
        return g_norm(0, g_mul(0, V, Khat));
    } else if (grp == 1) {
        double r = hypot(K.w, K.x);
        double th0 = (r > 1e-14) ? atan2(K.x, K.w) : 0.0;
        double th = th0 + sample_von_mises(rng, r);
        return (G4){cos(th), sin(th), 0.0, 0.0};
    } else {
        double r0 = hypot(K.w, K.x), r1 = hypot(K.y, K.z);
        double i0_0 = bessel_i0_scaled(r0), i0_1 = bessel_i0_scaled(r1);
        double rmax = fmax(r0, r1);
        double w0 = i0_0 * exp(r0 - rmax), w1 = i0_1 * exp(r1 - rmax);
        if (rng_u01(rng) < w0 / (w0 + w1)) {
            double th0 = (r0 > 1e-14) ? atan2(K.x, K.w) : 0.0;
            double th = th0 + sample_von_mises(rng, r0);
            return (G4){cos(th), sin(th), 0.0, 0.0};
        } else {
            double th1 = (r1 > 1e-14) ? atan2(K.z, K.y) : 0.0;
            double th = th1 + sample_von_mises(rng, r1);
            return (G4){0.0, 0.0, cos(th), sin(th)};
        }
    }
}

/* ---------- 10x4^3 Lattice Geometry & Exact Center-Twist Plaquette Weights ---------- */
static inline int site_id(int t, int x, int y, int z) {
    return ((((t + NT) % NT) * LS + ((x + LS) & 3)) * LS + ((y + LS) & 3)) * LS + ((z + LS) & 3);
}
static inline void site_coords(int s, int c[4]) {
    c[3] = s & 3; s >>= 2;
    c[2] = s & 3; s >>= 2;
    c[1] = s & 3; s >>= 2;
    c[0] = s;
}
static inline int shift_site(int s, int dir, int delta) {
    int c[4]; site_coords(s, c);
    if (dir == 0) c[0] = (c[0] + delta + NT) % NT;
    else          c[dir] = (c[dir] + delta + LS) & 3;
    return site_id(c[0], c[1], c[2], c[3]);
}

/* Signed plaquette coupling w_p(s, mu < nu):
 *   - Spatial plaquettes (mu >= 1, nu >= 1): always +b (100% invariant under a_0, a_1!)
 *   - Temporal plaquettes (mu == 0, nu in {1, 2, 3}):
 *       magnitude: s_seam * b if t == 2 (Seam 0) or t == 7 (Seam 1), else b
 *       center-twist sign:
 *         -1 if t == 0 and coord(s, nu) == 0 and a0[nu-1] == 1
 *         -1 if t == 9 and coord(s, nu) == 0 and a1[nu-1] == 1
 *         +1 otherwise!
 */
static inline double plaq_weight(int s, int mu, int nu, double b, double s_seam,
                                 const int a0[3], const int a1[3]) {
    if (mu > nu) { int tmp = mu; mu = nu; nu = tmp; }
    if (mu > 0) return b;
    int c[4]; site_coords(s, c);
    double mag = (c[0] == 2 || c[0] == 7) ? (s_seam * b) : b;
    double sgn = 1.0;
    if (c[0] == 0 && c[nu] == 0 && a0[nu - 1]) sgn = -1.0;
    if (c[0] == NT - 1 && c[nu] == 0 && a1[nu - 1]) sgn = -1.0;
    return sgn * mag;
}

static double total_action(int grp, const G4 *U, double b, double s_seam,
                           const int a0[3], const int a1[3]) {
    double S = 0.0;
    for (int s = 0; s < N_SITES; s++) {
        for (int mu = 0; mu < 4; mu++) {
            int sp_mu = shift_site(s, mu, +1);
            for (int nu = mu + 1; nu < 4; nu++) {
                int sp_nu = shift_site(s, nu, +1);
                G4 w = g_mul(grp, g_mul(grp, U[4*s+mu], U[4*sp_mu+nu]),
                                  g_mul(grp, g_inv(grp, U[4*sp_nu+mu]), g_inv(grp, U[4*s+nu])));
                S += plaq_weight(s, mu, nu, b, s_seam, a0, a1) * w.w;
            }
        }
    }
    return S;
}

static G4 link_staple_K(int grp, const G4 *U, int s, int mu, double b, double s_seam,
                        const int a0[3], const int a1[3]) {
    G4 K = {0.0, 0.0, 0.0, 0.0};
    int sp_mu = shift_site(s, mu, +1);
    for (int nu = 0; nu < 4; nu++) {
        if (nu == mu) continue;
        /* Forward plaquette at base s in plane (mu, nu) */
        int sp_nu = shift_site(s, nu, +1);
        G4 f = g_mul(grp, g_mul(grp, U[4*sp_mu+nu], g_inv(grp, U[4*sp_nu+mu])), g_inv(grp, U[4*s+nu]));
        G4 fc = g_inv(grp, f);
        double wf = plaq_weight(s, mu, nu, b, s_seam, a0, a1);
        /* Backward plaquette at base sm_nu in plane (mu, nu) */
        int sm_nu = shift_site(s, nu, -1);
        int sm_nu_pmu = shift_site(sm_nu, mu, +1);
        G4 bk = g_mul(grp, g_mul(grp, g_inv(grp, U[4*sm_nu_pmu+nu]), g_inv(grp, U[4*sm_nu+mu])), U[4*sm_nu+nu]);
        G4 bc = g_inv(grp, bk);
        double wb = plaq_weight(sm_nu, mu, nu, b, s_seam, a0, a1);

        K.w += wf*fc.w + wb*bc.w;
        K.x += wf*fc.x + wb*bc.x;
        K.y += wf*fc.y + wb*bc.y;
        K.z += wf*fc.z + wb*bc.z;
    }
    return K;
}

static void hb_sweep_all(int grp, G4 *U, double b, double s_seam,
                         const int a0[3], const int a1[3], rng_t *rng) {
    for (int s = 0; s < N_SITES; s++) {
        for (int mu = 0; mu < 4; mu++) {
            G4 K = link_staple_K(grp, U, s, mu, b, s_seam, a0, a1);
            U[4*s + mu] = g_sample_hb(grp, rng, K);
        }
    }
}

static void or_sweep_all(int grp, G4 *U, double b, double s_seam,
                         const int a0[3], const int a1[3]) {
    if (grp == 2) return; /* keep exact HB for TRUE O(2) */
    for (int s = 0; s < N_SITES; s++) {
        for (int mu = 0; mu < 4; mu++) {
            G4 K = link_staple_K(grp, U, s, mu, b, s_seam, a0, a1);
            double r = (grp == 0) ? sqrt(K.w*K.w + K.x*K.x + K.y*K.y + K.z*K.z) : hypot(K.w, K.x);
            if (r > 1e-12) {
                G4 Khat = g_norm(grp, K);
                U[4*s+mu] = g_norm(grp, g_mul(grp, g_mul(grp, Khat, g_inv(grp, U[4*s+mu])), Khat));
            }
        }
    }
}

/* Sum of temporal plaquette traces at time slice t_sl, direction dir in {1,2,3}, hyperplane coord(dir)==0 */
static double seam_slice_dir_sum(int grp, const G4 *U, int t_sl, int dir) {
    double acc = 0.0;
    for (int x = 0; x < LS; x++)
      for (int y = 0; y < LS; y++)
        for (int z = 0; z < LS; z++) {
            int c[4] = {t_sl, x, y, z};
            if (c[dir] != 0) continue;
            int s = site_id(t_sl, x, y, z);
            int sp0 = shift_site(s, 0, +1);
            int spd = shift_site(s, dir, +1);
            G4 w = g_mul(grp, g_mul(grp, U[4*s+0], U[4*sp0+dir]),
                              g_mul(grp, g_inv(grp, U[4*spd+0]), g_inv(grp, U[4*s+dir])));
            acc += w.w;
        }
    return acc;
}

/* Flip spatial links in direction dir in {1,2,3} with coord(dir)==0 on time slice t_sl */
static void flip_slice_hyperplane(G4 *U, int t_sl, int dir) {
    for (int x = 0; x < LS; x++)
      for (int y = 0; y < LS; y++)
        for (int z = 0; z < LS; z++) {
            int c[4] = {t_sl, x, y, z};
            if (c[dir] != 0) continue;
            int idx = 4 * site_id(t_sl, x, y, z) + dir;
            U[idx] = g_neg(U[idx]);
        }
}

/* Exact detailed-balance cluster updates for BOTH neutral (is_neutral=1) and ordinary (is_neutral=0) */
static void electric_cluster_updates(
    int grp, int is_neutral, G4 *U, int a0[3], int a1[3],
    double b, double s_seam, rng_t *rng,
    long *seam_flip_tries, long *seam_flip_acc
) {
    for (int d = 0; d < 3; d++) {
        int dir = d + 1;
        if (is_neutral) {
            /* Move 1a (Arc 0 seam-twist flip): flip a0[d] + t=1,2 hyperplane -> ONLY Seam 0 (t=2) flips! */
            double W0 = b * seam_slice_dir_sum(grp, U, 2, dir);
            double dS0 = -2.0 * s_seam * W0;
            (*seam_flip_tries)++;
            if (dS0 >= 0.0 || log(rng_u01_open(rng)) < dS0) {
                a0[d] ^= 1;
                flip_slice_hyperplane(U, 1, dir);
                flip_slice_hyperplane(U, 2, dir);
                (*seam_flip_acc)++;
            }
            /* Move 1b (Arc 1 seam-twist flip): flip a1[d] + t=8,9 hyperplane -> ONLY Seam 1 (t=7) flips! */
            double W1 = b * seam_slice_dir_sum(grp, U, 7, dir);
            double dS1 = -2.0 * s_seam * W1;
            (*seam_flip_tries)++;
            if (dS1 >= 0.0 || log(rng_u01_open(rng)) < dS1) {
                a1[d] ^= 1;
                flip_slice_hyperplane(U, 8, dir);
                flip_slice_hyperplane(U, 9, dir);
                (*seam_flip_acc)++;
            }
            /* Move 2 (Zero-action V_0 cut flip): flip a0[d], a1[d] + t=0 hyperplane (dS == 0!) */
            if (rng_u01(rng) < 0.5) {
                a0[d] ^= 1;
                a1[d] ^= 1;
                flip_slice_hyperplane(U, 0, dir);
            }
            /* Move 3 (Zero-action V_1 + ring flip): flip a0[d], a1[d] + t=1..9 hyperplanes (dS == 0!) */
            if (rng_u01(rng) < 0.5) {
                a0[d] ^= 1;
                a1[d] ^= 1;
                for (int t = 1; t < NT; t++) flip_slice_hyperplane(U, t, dir);
            }
        }
        /* Move 4 (Half-lattice V_1 center flip — exact in BOTH ord & neut!):
         * Flip t = 3, 4, 5, 6, 7 hyperplanes -> ONLY Seam 0 (t=2) and Seam 1 (t=7) flip! */
        double W0 = b * seam_slice_dir_sum(grp, U, 2, dir);
        double W1 = b * seam_slice_dir_sum(grp, U, 7, dir);
        double dS = -2.0 * s_seam * (W0 + W1);
        (*seam_flip_tries)++;
        if (dS >= 0.0 || log(rng_u01_open(rng)) < dS) {
            for (int t = 3; t <= 7; t++) flip_slice_hyperplane(U, t, dir);
            (*seam_flip_acc)++;
        }
    }
}

/* Seam energies H_0 (t=2) and H_1 (t=7) */
static double seam_energy(int grp, const G4 *U, int t_sl, double b) {
    double acc = 0.0;
    for (int x = 0; x < LS; x++)
      for (int y = 0; y < LS; y++)
        for (int z = 0; z < LS; z++) {
            int s = site_id(t_sl, x, y, z);
            int sp0 = shift_site(s, 0, +1);
            for (int dir = 1; dir <= 3; dir++) {
                int spd = shift_site(s, dir, +1);
                G4 w = g_mul(grp, g_mul(grp, U[4*s+0], U[4*sp0+dir]),
                                  g_mul(grp, g_inv(grp, U[4*spd+0]), g_inv(grp, U[4*s+dir])));
                acc += w.w;
            }
        }
    return b * acc;
}

/* Spatial Polyakov loop alignment P_align = (1/3) sum_{i=1}^3 P_i(V_0) * P_i(V_1) */
static double spatial_polyakov_align(int grp, const G4 *U) {
    double acc = 0.0;
    for (int dir = 1; dir <= 3; dir++) {
        double p0 = 0.0, p1 = 0.0;
        for (int a = 0; a < LS; a++)
          for (int b_i = 0; b_i < LS; b_i++) {
              G4 prod0 = g_id(), prod1 = g_id();
              for (int step = 0; step < LS; step++) {
                  int x = (dir == 1) ? step : a;
                  int y = (dir == 2) ? step : ((dir == 1) ? a : b_i);
                  int z = (dir == 3) ? step : b_i;
                  prod0 = g_mul(grp, prod0, U[4 * site_id(0, x, y, z) + dir]);
                  prod1 = g_mul(grp, prod1, U[4 * site_id(5, x, y, z) + dir]);
              }
              p0 += prod0.w;
              p1 += prod1.w;
          }
        p0 /= (double)(LS * LS);
        p1 /= (double)(LS * LS);
        acc += p0 * p1;
    }
    return acc / 3.0;
}

/* ---------- Exact R = 1 Slab Link List & Continuous-Time Rate-1 HB Krylov ----------
 * Slab B_1^{(0)} around Seam 0 (t=2->3): temporal links at t=2 (64), spatial links at t=2,3 (384) -> 448 links
 * Slab B_1^{(1)} around Seam 1 (t=7->8): temporal links at t=7 (64), spatial links at t=7,8 (384) -> 448 links
 * Strictly disjoint from cuts V_0 (t=0) and V_1 (t=5) AND strictly disjoint from a_0 (t=0->1) and a_1 (t=9->0)!
 */
static int build_R1_slab_links(int arc, int *link_ids) {
    int t_seam = (arc == 0) ? 2 : 7;
    int n = 0;
    for (int x = 0; x < LS; x++)
      for (int y = 0; y < LS; y++)
        for (int z = 0; z < LS; z++) {
            int s0 = site_id(t_seam, x, y, z);
            int s1 = site_id(t_seam + 1, x, y, z);
            link_ids[n++] = 4 * s0 + 0;
            for (int d = 1; d <= 3; d++) {
                link_ids[n++] = 4 * s0 + d;
                link_ids[n++] = 4 * s1 + d;
            }
        }
    return n; /* 448 */
}

static void run_ct_hb_slab(
    int grp, G4 *U_work, const int *slab_links, int n_slab,
    double b, double s_seam, const int a0[3], const int a1[3],
    double tau_step, rng_t *rng
) {
    /* Poisson(n_slab * tau_step) exact continuous-time rate-1 HB jumps strictly inside slab_links */
    double rate = (double)n_slab * tau_step;
    int n_jumps = 0;
    if (rate < 30.0) {
        double L = exp(-rate), p = 1.0;
        do { n_jumps++; p *= rng_u01_open(rng); } while (p > L);
        n_jumps--;
    } else {
        /* Exact sum of rate ~ 448*tau via exponential waiting times (super fast & exact!) */
        double t = 0.0;
        while (t < rate) {
            t += -log(rng_u01_open(rng));
            if (t < rate) n_jumps++;
        }
    }
    for (int j = 0; j < n_jumps; j++) {
        int lid = slab_links[rng_u64(rng) % (uint64_t)n_slab];
        int s = lid >> 2, mu = lid & 3;
        G4 K = link_staple_K(grp, U_work, s, mu, b, s_seam, a0, a1);
        U_work[lid] = g_sample_hb(grp, rng, K);
    }
}

/* ---------- Exported Self-Test ST1: Exact Action Consistency of ALL Cluster Moves & Local Staples ----------
 * out[0..2]: max |dS_move - (S_after - S_before)| across all 5 cluster moves & random local links
 *            for grp = 0 (SU(2)), 1 (U(1)), 2 (TRUE O(2))
 * out[3]   : max |S(Move2) - S| + |S(Move3) - S| across all 3 groups (must be < 1e-13!)
 */
void wave50_neutral_selftest(double *out) {
    rng_t rng; rng_seed(&rng, 505099ULL);
    double max_zero_mv = 0.0;

    for (int grp = 0; grp < 3; grp++) {
        G4 U[N_LINKS];
        for (int i = 0; i < N_LINKS; i++) {
            if (grp == 0) U[i] = su2_sample_haar(&rng);
            else if (grp == 1) { double th = 2.0*M_PI*rng_u01(&rng); U[i] = (G4){cos(th), sin(th), 0.0, 0.0}; }
            else {
                double th = 2.0*M_PI*rng_u01(&rng);
                if (rng_u01(&rng) < 0.4) U[i] = (G4){0.0, 0.0, cos(th), sin(th)};
                else                     U[i] = (G4){cos(th), sin(th), 0.0, 0.0};
            }
        }
        int a0[3] = {1, 0, 1}, a1[3] = {0, 1, 1};
        double b = 2.75, s_seam = 0.43;
        double max_err = 0.0;

        /* Check local staple dS for 40 random links (including t=0,1,2,7,8,9!) */
        for (int it = 0; it < 40; it++) {
            int lid = (int)(rng_u64(&rng) % (uint64_t)N_LINKS);
            int s = lid >> 2, mu = lid & 3;
            G4 K = link_staple_K(grp, U, s, mu, b, s_seam, a0, a1);
            double S0 = total_action(grp, U, b, s_seam, a0, a1);
            G4 orig = U[lid];
            G4 cand = (grp == 0) ? su2_sample_haar(&rng)
                    : (grp == 1) ? (G4){cos(1.23), sin(1.23), 0.0, 0.0}
                                 : (G4){0.0, 0.0, cos(0.77), sin(0.77)};
            U[lid] = cand;
            double S1 = total_action(grp, U, b, s_seam, a0, a1);
            U[lid] = orig;
            double dS_K = (cand.w - orig.w)*K.w + (cand.x - orig.x)*K.x
                        + (cand.y - orig.y)*K.y + (cand.z - orig.z)*K.z;
            double err = fabs((S1 - S0) - dS_K);
            if (err > max_err) max_err = err;
        }

        /* Check ALL 5 cluster moves across all 3 directions d = 0,1,2 */
        for (int d = 0; d < 3; d++) {
            int dir = d + 1;
            /* Move 1a: Arc 0 seam-twist flip */
            double S0 = total_action(grp, U, b, s_seam, a0, a1);
            double W0 = b * seam_slice_dir_sum(grp, U, 2, dir);
            a0[d] ^= 1; flip_slice_hyperplane(U, 1, dir); flip_slice_hyperplane(U, 2, dir);
            double S1 = total_action(grp, U, b, s_seam, a0, a1);
            double e1a = fabs((S1 - S0) - (-2.0 * s_seam * W0));
            if (e1a > max_err) max_err = e1a;

            /* Move 1b: Arc 1 seam-twist flip */
            S0 = S1;
            double W1 = b * seam_slice_dir_sum(grp, U, 7, dir);
            a1[d] ^= 1; flip_slice_hyperplane(U, 8, dir); flip_slice_hyperplane(U, 9, dir);
            S1 = total_action(grp, U, b, s_seam, a0, a1);
            double e1b = fabs((S1 - S0) - (-2.0 * s_seam * W1));
            if (e1b > max_err) max_err = e1b;

            /* Move 2: Zero-action V_0 flip */
            S0 = S1;
            a0[d] ^= 1; a1[d] ^= 1; flip_slice_hyperplane(U, 0, dir);
            S1 = total_action(grp, U, b, s_seam, a0, a1);
            if (fabs(S1 - S0) > max_zero_mv) max_zero_mv = fabs(S1 - S0);
            if (fabs(S1 - S0) > max_err) max_err = fabs(S1 - S0);

            /* Move 3: Zero-action V_1 + ring flip */
            S0 = S1;
            a0[d] ^= 1; a1[d] ^= 1;
            for (int t = 1; t < NT; t++) flip_slice_hyperplane(U, t, dir);
            S1 = total_action(grp, U, b, s_seam, a0, a1);
            if (fabs(S1 - S0) > max_zero_mv) max_zero_mv = fabs(S1 - S0);
            if (fabs(S1 - S0) > max_err) max_err = fabs(S1 - S0);

            /* Move 4: Half-lattice flip (t=3..7) */
            S0 = S1;
            W0 = b * seam_slice_dir_sum(grp, U, 2, dir);
            W1 = b * seam_slice_dir_sum(grp, U, 7, dir);
            for (int t = 3; t <= 7; t++) flip_slice_hyperplane(U, t, dir);
            S1 = total_action(grp, U, b, s_seam, a0, a1);
            double e4 = fabs((S1 - S0) - (-2.0 * s_seam * (W0 + W1)));
            if (e4 > max_err) max_err = e4;
        }
        out[grp] = max_err;
    }
    out[3] = max_zero_mv;
}

/* ---------- Exported Production Chain (Ordinary OR Neutral mu_s^{(0)}) ----------
 * Outputs:
 *   h_out    : n_meas * 2 * M_REP * (K_MAX + 1) doubles
 *              h_out[((((im * 2 + arc) * M_REP + m) * (K_MAX + 1)) + j)]
 *              j = 0 is H_arc(U), j = 1..K_MAX is H_arc(U^{(arc,m)}(j * tau_step))
 *   diag_out : n_meas * 4 doubles: [H0, H1, P_align(V0, V1), rel_twist_nonzero (0 or 1)]
 *   meta_out : [cluster_acc_rate, mean_rel_twist_frac, mean_P_align, mean_seam_plaq]
 */
void wave50_neutral_run_chain(
    int grp, int is_neutral,
    double b, double s_seam,
    int n_burn, int n_meas, int sweeps_per_meas,
    double tau_step, uint64_t seed,
    double *h_out, double *diag_out, double *meta_out
) {
    rng_t rng; rng_seed(&rng, seed);
    G4 U[N_LINKS], U_work[N_LINKS];
    /* Ordered start (keeps TRUE O(2) in ordered Coulomb phase at b = 2.30, 3.00!) */
    for (int i = 0; i < N_LINKS; i++) U[i] = g_id();

    int a0[3] = {0, 0, 0}, a1[3] = {0, 0, 0};
    int slab_links[2][448];
    int n_slab[2];
    n_slab[0] = build_R1_slab_links(0, slab_links[0]);
    n_slab[1] = build_R1_slab_links(1, slab_links[1]);

    long c_tries = 0, c_acc = 0;
    for (int sw = 0; sw < n_burn; sw++) {
        hb_sweep_all(grp, U, b, s_seam, a0, a1, &rng);
        or_sweep_all(grp, U, b, s_seam, a0, a1);
        electric_cluster_updates(grp, is_neutral, U, a0, a1, b, s_seam, &rng, &c_tries, &c_acc);
    }

    c_tries = 0; c_acc = 0;
    double tw_sum = 0.0, pa_sum = 0.0, sp_sum = 0.0;
    int stride_im = 2 * M_REP * (K_MAX + 1);

    for (int im = 0; im < n_meas; im++) {
        for (int sw = 0; sw < sweeps_per_meas; sw++) {
            hb_sweep_all(grp, U, b, s_seam, a0, a1, &rng);
            or_sweep_all(grp, U, b, s_seam, a0, a1);
            electric_cluster_updates(grp, is_neutral, U, a0, a1, b, s_seam, &rng, &c_tries, &c_acc);
        }

        double H0 = seam_energy(grp, U, 2, b);
        double H1 = seam_energy(grp, U, 7, b);
        double pa = spatial_polyakov_align(grp, U);
        int rel_tw = ((a0[0] ^ a1[0]) || (a0[1] ^ a1[1]) || (a0[2] ^ a1[2])) ? 1 : 0;

        diag_out[4*im + 0] = H0;
        diag_out[4*im + 1] = H1;
        diag_out[4*im + 2] = pa;
        diag_out[4*im + 3] = (double)rel_tw;

        tw_sum += (double)rel_tw;
        pa_sum += pa;
        sp_sum += 0.5 * (H0 + H1) / (b * 3.0 * (double)V_SP);

        /* Run M_REP independent R = 1 Krylov trajectories strictly inside Arc 0 and Arc 1 */
        for (int arc = 0; arc < 2; arc++) {
            int t_seam = (arc == 0) ? 2 : 7;
            double H_init = (arc == 0) ? H0 : H1;
            for (int m = 0; m < M_REP; m++) {
                memcpy(U_work, U, N_LINKS * sizeof(G4));
                int base = im * stride_im + (arc * M_REP + m) * (K_MAX + 1);
                h_out[base + 0] = H_init;
                for (int j = 1; j <= K_MAX; j++) {
                    run_ct_hb_slab(grp, U_work, slab_links[arc], n_slab[arc], b, s_seam, a0, a1, tau_step, &rng);
                    h_out[base + j] = seam_energy(grp, U_work, t_seam, b);
                }
            }
        }
    }

    meta_out[0] = (c_tries > 0) ? ((double)c_acc / (double)c_tries) : 0.0;
    meta_out[1] = tw_sum / (double)n_meas;
    meta_out[2] = pa_sum / (double)n_meas;
    meta_out[3] = sp_sum / (double)n_meas;
}
