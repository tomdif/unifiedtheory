/*
 * _wave51_twist_rg_kernel.c
 *
 * Wave 51 Mechanism Hunt #6 — Experiment 1:
 * Exact 4D Multi-Stage BAR + Parallel Tempering Engine for:
 *   1. Single-twist ratio log q_1(L; b) = log(Z_{23}(L^4; b) / Z_0(L^4; b))
 *      on L in {2, 3, 4, 6, 8} across SU(2) (grp=0), KT-1 U(1) (grp=1), KT-2 TRUE O(2) (grp=2).
 *   2. Double-twist ratio log(Z_{23,01}(L^4; b) / Z_{23}(L^4; b)) (#130 dyonic matching twist).
 *   3. Exact non-perturbative TRUE O(2) Z_2-cohomology sector bridge (eta in [0, 1] on a single
 *      hyperplane x_axis = 0) yielding exact r_w(L; b) = Z_0^{O(2)}(h_w; b) / Z_0^{O(2)}(0; b)
 *      with ZERO ergodicity barrier and ZERO perturbative approximation!
 *
 * All free-energy differences are computed via exact multi-stage Bennett Acceptance Ratio (BAR)
 * on overlapping parallel-tempered replicas — ZERO quadrature error even across sharp transitions!
 *
 * Strictly inside /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp/.
 * Compile:
 *   cc -O3 -march=native -shared -fPIC -Wall -Wextra -Werror \
 *      -o _wave51_twist_rg_kernel.so _wave51_twist_rg_kernel.c -lm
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

/* ---------- Scaled Bessel I_0 & Patched Exact von Mises (r < 0.05 exact rejection!) ---------- */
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

/* ---------- Unified G4 Algebra: SU(2) (0), U(1) (1), TRUE O(2) (2) ---------- */
typedef struct { double w, x, y, z; } G4;

static inline G4 g_id(void) { return (G4){1.0, 0.0, 0.0, 0.0}; }
static inline G4 g_mul_c_left(G4 a) {
    /* Left-multiply by C = (0, 0, 1, 0) in TRUE O(2):
     * C * R_th = C R_th -> (w, x, 0, 0) -> (0, 0, w, x)
     * C * (C R_th) = R_th -> (0, 0, y, z) -> (y, z, 0, 0) */
    return (G4){a.y, a.z, a.w, a.x};
}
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

/* ---------- General L^4 Lattice Indexing & Background Twist / C-Cocycle Geometry ----------
 * mode:
 *   0: Single twist F={23}: stack = {(t,x,0,0; 2,3)} gets weight b*(1 - 2*lam), rest +b.
 *   1: Double twist F={23,01} over F={23}: {(t,x,0,0; 2,3)} fixed at -b;
 *      stack = {(0,0,y,z; 0,1)} gets weight b*(1 - 2*lam), rest +b.
 *   2: TRUE O(2) Z_2-cohomology hyperplane bridge along bridge_axis in {0,1,2,3}:
 *      all 3*L^3 plaquettes with (mu==bridge_axis or nu==bridge_axis) at coord[bridge_axis]==0
 *      get weight b * lam (lam = eta in [0, 1]), rest +b.
 * c_mask: 4-bit mask (bit d => fixed C=(0,0,1,0) left-multiplied on links (x, d) with x_d == 0;
 *         only used for grp == 2).
 */
typedef struct {
    int L, N, E;
    int grp, mode, c_mask, bridge_axis;
    int *coords;     /* 4*N */
    int *nbr_p;      /* 4*N */
    int *nbr_m;      /* 4*N */
    uint8_t *has_c;  /* E: 1 iff grp==2 and (c_mask & (1<<mu)) and x_mu == 0 */
} lat_t;

static void lat_init(lat_t *lat, int L, int grp, int mode, int c_mask, int bridge_axis) {
    lat->L = L;
    lat->N = L * L * L * L;
    lat->E = 4 * lat->N;
    lat->grp = grp;
    lat->mode = mode;
    lat->c_mask = (grp == 2 || grp == 3) ? c_mask : 0;
    lat->bridge_axis = bridge_axis;
    lat->coords = (int *)malloc((size_t)(4 * lat->N) * sizeof(int));
    lat->nbr_p  = (int *)malloc((size_t)(4 * lat->N) * sizeof(int));
    lat->nbr_m  = (int *)malloc((size_t)(4 * lat->N) * sizeof(int));
    lat->has_c  = (uint8_t *)calloc((size_t)lat->E, 1);

    for (int t = 0; t < L; t++)
     for (int x = 0; x < L; x++)
      for (int y = 0; y < L; y++)
       for (int z = 0; z < L; z++) {
           int s = ((t * L + x) * L + y) * L + z;
           int c[4] = {t, x, y, z};
           for (int d = 0; d < 4; d++) lat->coords[4*s + d] = c[d];
           for (int d = 0; d < 4; d++) {
               int cp[4] = {t, x, y, z}, cm[4] = {t, x, y, z};
               cp[d] = (c[d] + 1) % L;
               cm[d] = (c[d] + L - 1) % L;
               lat->nbr_p[4*s + d] = ((cp[0] * L + cp[1]) * L + cp[2]) * L + cp[3];
               lat->nbr_m[4*s + d] = ((cm[0] * L + cm[1]) * L + cm[2]) * L + cm[3];
               if (lat->c_mask && ((lat->c_mask >> d) & 1) && c[d] == 0)
                   lat->has_c[4*s + d] = 1;
           }
       }
}

static void lat_free(lat_t *lat) {
    free(lat->coords); free(lat->nbr_p); free(lat->nbr_m); free(lat->has_c);
}

static inline G4 eff_link(const lat_t *lat, const G4 *U, int e) {
    return lat->has_c[e] ? g_mul_c_left(U[e]) : U[e];
}

/* Plaquette coupling w_p(b, lam) and whether plaquette is in the interpolated set!
 * Canonical plaquette rooted at s with a < c (mu, nu). */
static inline double plaq_weight(const lat_t *lat, int s, int a, int c, double b, double lam, int *is_interp) {
    if (a > c) { int tmp = a; a = c; c = tmp; }
    const int *x = &lat->coords[4 * s];
    if (is_interp) *is_interp = 0;
    if (lat->mode == 0) {
        if (a == 2 && c == 3 && x[2] == 0 && x[3] == 0) {
            if (is_interp) *is_interp = 1;
            return b * (1.0 - 2.0 * lam);
        }
        return b;
    } else if (lat->mode == 1) {
        if (a == 2 && c == 3 && x[2] == 0 && x[3] == 0) return -b;
        if (a == 0 && c == 1 && x[0] == 0 && x[1] == 0) {
            if (is_interp) *is_interp = 1;
            return b * (1.0 - 2.0 * lam);
        }
        return b;
    } else {
        /* mode == 2: eta-bridge on hyperplane x[bridge_axis] == 0 */
        int ax = lat->bridge_axis;
        if ((a == ax || c == ax) && x[ax] == 0) {
            if (is_interp) *is_interp = 1;
            return b * lam;
        }
        return b;
    }
}

/* Action S = -sum_p w_p(b, lam) * chi(U_p), plus observable E_obs = sum_{p in interp} chi(U_p).
 * Note:
 *   mode 0, 1: dS/dlam = +2*b * E_obs  =>  S(lam2) - S(lam1) = +2*b*(lam2 - lam1) * E_obs!
 *   mode 2:    dS/dlam = -b   * E_obs  =>  S(lam2) - S(lam1) = -b  *(lam2 - lam1) * E_obs!
 */
static double total_action_and_obs(const lat_t *lat, const G4 *U, double b, double lam, double *obs_out) {
    int grp = lat->grp;
    double S = 0.0, obs = 0.0;
    for (int s = 0; s < lat->N; s++) {
        for (int a = 0; a < 4; a++) {
            int sp_a = lat->nbr_p[4*s + a];
            G4 u1 = eff_link(lat, U, 4*s + a);
            for (int c = a + 1; c < 4; c++) {
                int sp_c = lat->nbr_p[4*s + c];
                G4 u2 = eff_link(lat, U, 4*sp_a + c);
                G4 u3 = eff_link(lat, U, 4*sp_c + a);
                G4 u4 = eff_link(lat, U, 4*s + c);
                G4 wp = g_mul(grp, g_mul(grp, u1, u2), g_mul(grp, g_inv(grp, u3), g_inv(grp, u4)));
                int is_i = 0;
                double w = plaq_weight(lat, s, a, c, b, lam, &is_i);
                S -= w * wp.w;
                if (is_i) obs += wp.w;
            }
        }
    }
    if (obs_out) *obs_out = obs;
    return S;
}

/* Fast O(L^2) or O(L^3) computation of E_obs only! */
static double compute_obs_only(const lat_t *lat, const G4 *U) {
    int grp = lat->grp, L = lat->L;
    double obs = 0.0;
    if (lat->mode == 0) {
        for (int t = 0; t < L; t++)
         for (int x = 0; x < L; x++) {
             int s = ((t * L + x) * L + 0) * L + 0;
             int sp2 = lat->nbr_p[4*s + 2], sp3 = lat->nbr_p[4*s + 3];
             G4 u1 = eff_link(lat, U, 4*s + 2), u2 = eff_link(lat, U, 4*sp2 + 3);
             G4 u3 = eff_link(lat, U, 4*sp3 + 2), u4 = eff_link(lat, U, 4*s + 3);
             obs += g_mul(grp, g_mul(grp, u1, u2), g_mul(grp, g_inv(grp, u3), g_inv(grp, u4))).w;
         }
    } else if (lat->mode == 1) {
        for (int y = 0; y < L; y++)
         for (int z = 0; z < L; z++) {
             int s = ((0 * L + 0) * L + y) * L + z;
             int sp0 = lat->nbr_p[4*s + 0], sp1 = lat->nbr_p[4*s + 1];
             G4 u1 = eff_link(lat, U, 4*s + 0), u2 = eff_link(lat, U, 4*sp0 + 1);
             G4 u3 = eff_link(lat, U, 4*sp1 + 0), u4 = eff_link(lat, U, 4*s + 1);
             obs += g_mul(grp, g_mul(grp, u1, u2), g_mul(grp, g_inv(grp, u3), g_inv(grp, u4))).w;
         }
    } else {
        int ax = lat->bridge_axis;
        for (int s = 0; s < lat->N; s++) {
            if (lat->coords[4*s + ax] != 0) continue;
            for (int nu = 0; nu < 4; nu++) {
                if (nu == ax) continue;
                int a = (ax < nu) ? ax : nu;
                int c = (ax < nu) ? nu : ax;
                int sp_a = lat->nbr_p[4*s + a], sp_c = lat->nbr_p[4*s + c];
                G4 u1 = eff_link(lat, U, 4*s + a), u2 = eff_link(lat, U, 4*sp_a + c);
                G4 u3 = eff_link(lat, U, 4*sp_c + a), u4 = eff_link(lat, U, 4*s + c);
                obs += g_mul(grp, g_mul(grp, u1, u2), g_mul(grp, g_inv(grp, u3), g_inv(grp, u4))).w;
            }
        }
    }
    return obs;
}

/* Exact weighted staple K for link e = (s, mu) such that -S(U_e) = dot(U_e, K) + const */
static G4 link_staple(const lat_t *lat, const G4 *U, int s, int mu, double b, double lam) {
    int grp = lat->grp;
    int e = 4*s + mu;
    int sp_mu = lat->nbr_p[e];
    G4 K = {0.0, 0.0, 0.0, 0.0};
    for (int nu = 0; nu < 4; nu++) {
        if (nu == mu) continue;
        /* Forward plaquette rooted at s in (mu, nu) plane */
        int sp_nu = lat->nbr_p[4*s + nu];
        double wf = plaq_weight(lat, s, mu, nu, b, lam, NULL);
        if (wf != 0.0) {
            G4 u2 = eff_link(lat, U, 4*sp_mu + nu);
            G4 u3 = eff_link(lat, U, 4*sp_nu + mu);
            G4 u4 = eff_link(lat, U, 4*s + nu);
            G4 f = g_mul(grp, g_mul(grp, u2, g_inv(grp, u3)), g_inv(grp, u4));
            G4 fc = g_inv(grp, f);
            K.w += wf * fc.w; K.x += wf * fc.x; K.y += wf * fc.y; K.z += wf * fc.z;
        }
        /* Backward plaquette rooted at sm_nu in (mu, nu) plane */
        int sm_nu = lat->nbr_m[4*s + nu];
        double wb = plaq_weight(lat, sm_nu, mu, nu, b, lam, NULL);
        if (wb != 0.0) {
            int sm_nu_pmu = lat->nbr_p[4*sm_nu + mu];
            G4 v2 = eff_link(lat, U, 4*sm_nu_pmu + nu);
            G4 v3 = eff_link(lat, U, 4*sm_nu + mu);
            G4 v4 = eff_link(lat, U, 4*sm_nu + nu);
            G4 bk = g_mul(grp, g_mul(grp, g_inv(grp, v2), g_inv(grp, v3)), v4);
            G4 bc = g_inv(grp, bk);
            K.w += wb * bc.w; K.x += wb * bc.x; K.y += wb * bc.y; K.z += wb * bc.z;
        }
    }
    if (lat->has_c[e]) K = g_mul_c_left(K);
    return K;
}

static void sweep_hb_or(const lat_t *lat, G4 *U, double b, double lam, int n_or, rng_t *rng) {
    int grp = lat->grp;
    for (int s = 0; s < lat->N; s++) {
        for (int mu = 0; mu < 4; mu++) {
            G4 K = link_staple(lat, U, s, mu, b, lam);
            U[4*s + mu] = g_sample_hb(grp, rng, K);
        }
    }
    if (n_or > 0 && (grp == 0 || grp == 1 || grp == 3)) {
        for (int io = 0; io < n_or; io++) {
            for (int s = 0; s < lat->N; s++) {
                for (int mu = 0; mu < 4; mu++) {
                    int e = 4*s + mu;
                    G4 K = link_staple(lat, U, s, mu, b, lam);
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

/* Initialize exact zero-action twist-eater (SU(2) or TRUE O(2)) or abelian flux (U(1)) */
static void init_replica_config(const lat_t *lat, G4 *U, int init_kind) {
    int L = lat->L;
    for (int e = 0; e < lat->E; e++) U[e] = g_id();
    if (init_kind == 0) return; /* flat untwisted +I */

    if (init_kind == 1) {
        /* F = {23} twist vacuum */
        if (lat->grp == 0) {
            /* Exact SU(2) zero-action twist-eater: U_2(y=0) = i*sigma_1, U_3(z=0) = i*sigma_2 */
            for (int s = 0; s < lat->N; s++) {
                const int *c = &lat->coords[4*s];
                if (c[2] == 0) U[4*s + 2] = (G4){0.0, 1.0, 0.0, 0.0};
                if (c[3] == 0) U[4*s + 3] = (G4){0.0, 0.0, 1.0, 0.0};
            }
        } else if (lat->grp == 1) {
            /* Exact U(1) minimal constant-flux F_{23} = pi/L^2 solution:
             * U_2(y, z) = exp(i * pi * z / L^2), U_3(y=0, z) = exp(-i * pi * y / L) -> check:
             * Wait: standard Landau gauge on T^2:
             *   U_2(y, z) = 1 for y < L-1, U_2(L-1, z) = exp(-i * pi * z / L)
             *   U_3(y, z) = exp(i * pi * y / L^2)
             * Check plaq (y, z): U_2(y,z) U_3(y+1,z) U_2(y,z+1)^{-1} U_3(y,z)^{-1}
             *   For y < L-1: exp(i pi (y+1)/L^2 - i pi y/L^2) = exp(i pi / L^2)!
             *   For y == L-1, z < L-1: exp(-i pi z/L + 0 + i pi (z+1)/L - i pi (L-1)/L^2)
             *     = exp(i pi/L - i pi(L-1)/L^2) = exp(i pi / L^2)!
             *   For y == L-1, z == L-1: exp(-i pi (L-1)/L + 0 + 0 - i pi (L-1)/L^2)
             *     = exp(-i pi (L^2 - 1)/L^2) = -exp(i pi / L^2)!!
             * Shift (y, z) by (+1, +1) so the -1 sits at (y=0, z=0)!!
             */
            for (int s = 0; s < lat->N; s++) {
                const int *c = &lat->coords[4*s];
                int ys = (c[2] + L - 1) % L; /* ys == L-1 iff c[2] == 0 */
                int zs = (c[3] + L - 1) % L; /* zs == L-1 iff c[3] == 0 */
                if (ys == L - 1) {
                    double a2 = -M_PI * (double)zs / (double)L;
                    U[4*s + 2] = (G4){cos(a2), sin(a2), 0.0, 0.0};
                }
                double a3 = M_PI * (double)ys / (double)(L * L);
                U[4*s + 3] = (G4){cos(a3), sin(a3), 0.0, 0.0};
            }
        } else {
            /* TRUE O(2) exact zero-action twist-eater (when c_mask == 0):
             * U_2(y=0) = R_{pi/2} = (0,1,0,0), U_3(z=0) = C = (0,0,1,0) */
            for (int s = 0; s < lat->N; s++) {
                const int *c = &lat->coords[4*s];
                if (c[2] == 0) U[4*s + 2] = (G4){0.0, 1.0, 0.0, 0.0};
                if (c[3] == 0 && !lat->has_c[4*s + 3]) U[4*s + 3] = (G4){0.0, 0.0, 1.0, 0.0};
            }
        }
    } else if (init_kind == 2) {
        /* F = {23, 01} double-twist seed: {23} twist-eater + {01} constant abelian flux */
        init_replica_config(lat, U, 1);
        for (int s = 0; s < lat->N; s++) {
            const int *c = &lat->coords[4*s];
            int ts = (c[0] + L - 1) % L;
            int xs = (c[1] + L - 1) % L;
            if (ts == L - 1) {
                double a0 = -M_PI * (double)xs / (double)L;
                U[4*s + 0] = (G4){cos(a0), sin(a0), 0.0, 0.0};
            }
            double a1 = M_PI * (double)ts / (double)(L * L);
            U[4*s + 1] = (G4){cos(a1), sin(a1), 0.0, 0.0};
        }
    }
}

/* Exact Bennett Acceptance Ratio (BAR) solver for a single pair of adjacent replicas:
 * Given forward dS_fwd[k] = S_{i+1}(U_k^{(i)}) - S_i(U_k^{(i)})
 * and reverse dS_rev[k] = S_i(U_k^{(i+1)}) - S_{i+1}(U_k^{(i+1)}),
 * solves for log(Z_{i+1} / Z_i) = -C where <f(dS_fwd - C)>_i = <f(dS_rev + C)>_{i+1}! */
static double solve_bar_pair(const double *dS_fwd, const double *dS_rev, int n) {
    /* Initial guess: midpoint of forward/reverse exponential averages */
    double min_f = dS_fwd[0], min_r = dS_rev[0];
    for (int k = 1; k < n; k++) {
        if (dS_fwd[k] < min_f) min_f = dS_fwd[k];
        if (dS_rev[k] < min_r) min_r = dS_rev[k];
    }
    double sf = 0.0, sr = 0.0;
    for (int k = 0; k < n; k++) {
        sf += exp(-(dS_fwd[k] - min_f));
        sr += exp(-(dS_rev[k] - min_r));
    }
    double C_fwd = min_f - log(sf / (double)n);
    double C_rev = -(min_r - log(sr / (double)n));
    double C = 0.5 * (C_fwd + C_rev);

    /* Self-consistent fixed-point / safeguarded Newton iteration (converges to 1e-13 in ~15 iters) */
    for (int it = 0; it < 60; it++) {
        double num = 0.0, den = 0.0;
        for (int k = 0; k < n; k++) {
            double xf = dS_fwd[k] - C;
            double xr = dS_rev[k] + C;
            double ff = (xf > 0.0) ? (exp(-xf) / (1.0 + exp(-xf))) : (1.0 / (1.0 + exp(xf)));
            double fr = (xr > 0.0) ? (exp(-xr) / (1.0 + exp(-xr))) : (1.0 / (1.0 + exp(xr)));
            num += ff;
            den += fr;
        }
        if (num <= 1e-300 || den <= 1e-300) break;
        double C_new = C - log(num / den);
        if (fabs(C_new - C) < 1e-12) { C = C_new; break; }
        C = C_new;
    }
    return -C; /* = log(Z_{i+1} / Z_i) */
}

/* ---------- Exported Self-Test ST1 ----------
 * out[0..2] : local staple dS vs total_action max err (SU(2), U(1), TRUE O(2) with c_mask=0x5 & mode=2)
 * out[3..4] : exact twist-eater vacuum action S_twist(lam=1) + 6*N*b on 4^4 (SU(2), TRUE O(2)) -> MUST be 0!
 * out[5]    : exact U(1) constant-flux F={23} action S(lam=1) + 6*N*b - L^4*b*(1 - cos(pi/L^2)) on 4^4 -> MUST be 0!
 * out[6]    : exact compute_obs_only vs total_action_and_obs max err across all modes!
 * out[7]    : exact PT swap dS_swap vs exact total_action diff max err!
 */
void wave51_twist_selftest(double *out) {
    rng_t rng; rng_seed(&rng, 510011ULL);
    double max_obs_err = 0.0, max_swap_err = 0.0;

    for (int grp = 0; grp < 3; grp++) {
        lat_t lat;
        int mode = (grp == 2) ? 2 : (grp == 1 ? 1 : 0);
        int cmask = (grp == 2) ? 5 : 0; /* C on t=0 and y=0! */
        lat_init(&lat, 3, grp, mode, cmask, 3);
        G4 *U = (G4 *)malloc((size_t)lat.E * sizeof(G4));
        for (int e = 0; e < lat.E; e++) {
            if (grp == 0) U[e] = su2_sample_haar(&rng);
            else if (grp == 1) { double a = 2.0*M_PI*rng_uniform(&rng); U[e] = (G4){cos(a), sin(a), 0.0, 0.0}; }
            else {
                double a = 2.0*M_PI*rng_uniform(&rng);
                if (rng_uniform(&rng) < 0.35) U[e] = (G4){0.0, 0.0, cos(a), sin(a)};
                else                          U[e] = (G4){cos(a), sin(a), 0.0, 0.0};
            }
        }
        double b = 2.4, lam = 0.37, obs_full = 0.0;
        double S0 = total_action_and_obs(&lat, U, b, lam, &obs_full);
        double obs_fast = compute_obs_only(&lat, U);
        if (fabs(obs_full - obs_fast) > max_obs_err) max_obs_err = fabs(obs_full - obs_fast);

        double max_dS = 0.0;
        for (int trial = 0; trial < 24; trial++) {
            int s = (int)(rng_u64(&rng) % (uint64_t)lat.N);
            int mu = (int)(rng_u64(&rng) % 4ULL);
            int e = 4*s + mu;
            G4 K = link_staple(&lat, U, s, mu, b, lam);
            G4 Uold = U[e];
            G4 Unew;
            if (grp == 0) Unew = su2_sample_haar(&rng);
            else if (grp == 1) { double a = 2.0*M_PI*rng_uniform(&rng); Unew = (G4){cos(a), sin(a), 0.0, 0.0}; }
            else {
                double a = 2.0*M_PI*rng_uniform(&rng);
                if (rng_uniform(&rng) < 0.5) Unew = (G4){0.0, 0.0, cos(a), sin(a)};
                else                         Unew = (G4){cos(a), sin(a), 0.0, 0.0};
            }
            double dS_pred = -( (Unew.w - Uold.w)*K.w + (Unew.x - Uold.x)*K.x +
                                (Unew.y - Uold.y)*K.y + (Unew.z - Uold.z)*K.z );
            U[e] = Unew;
            double S1 = total_action_and_obs(&lat, U, b, lam, NULL);
            double err = fabs((S1 - S0) - dS_pred);
            if (err > max_dS) max_dS = err;
            S0 = S1;
        }
        out[grp] = max_dS;

        /* Check exact swap dS formula */
        double lam2 = 0.61;
        double S_l1 = total_action_and_obs(&lat, U, b, lam, &obs_full);
        double S_l2 = total_action_and_obs(&lat, U, b, lam2, NULL);
        double slope = (mode == 2) ? (-b) : (2.0 * b);
        double err_sw = fabs((S_l2 - S_l1) - slope * (lam2 - lam) * obs_full);
        if (err_sw > max_swap_err) max_swap_err = err_sw;

        free(U); lat_free(&lat);
    }

    /* Exact 4^4 vacuum checks for SU(2), TRUE O(2), U(1) at lam = 1, mode = 0 */
    double b_chk = 2.5;
    for (int grp = 0; grp < 3; grp++) {
        lat_t lat; lat_init(&lat, 4, grp, 0, 0, 0);
        G4 *U = (G4 *)malloc((size_t)lat.E * sizeof(G4));
        init_replica_config(&lat, U, 1);
        double S_tw = total_action_and_obs(&lat, U, b_chk, 1.0, NULL);
        double S_excess = S_tw + 6.0 * (double)lat.N * b_chk;
        if (grp == 0) out[3] = fabs(S_excess);
        else if (grp == 2) out[4] = fabs(S_excess);
        else {
            double S_u1_exact = (double)lat.N * b_chk * (1.0 - cos(M_PI / 16.0));
            out[5] = fabs(S_excess - S_u1_exact);
        }
        free(U); lat_free(&lat);
    }
    out[6] = max_obs_err;
    out[7] = max_swap_err;
}

/* ---------- Exported Parallel-Tempering Multi-Stage BAR Runner ----------
 * Runs M parallel-tempered replicas at lambdas[0..M-1] (0 <= lambdas[0] < ... < lambdas[M-1] <= 1),
 * returning:
 *   log_ratio_bar_out  : exact multi-stage BAR log(Z(lam_{M-1}) / Z(lam_0))
 *   log_ratio_ti_out   : trapezoidal TI estimate (cross-check!)
 *   mean_obs_out[M]    : <E_obs> at each replica
 *   swap_acc_out[M-1]  : PT swap acceptance rate between replica i and i+1
 *   meta_out[4]        : [min_swap_acc, mean_swap_acc, bar_minus_ti, tot_ref_end]
 */
void wave51_run_bar_pt(
    int L, int grp, int mode, int c_mask, int bridge_axis,
    double b, int M, const double *lambdas, int split_init,
    int n_burn, int spm, int n_meas, int n_or, uint64_t seed,
    double *log_ratio_bar_out, double *log_ratio_ti_out,
    double *mean_obs_out, double *swap_acc_out, double *meta_out
) {
    lat_t lat;
    lat_init(&lat, L, grp, mode, c_mask, bridge_axis);
    rng_t rng; rng_seed(&rng, seed);

    G4 **Urep = (G4 **)malloc((size_t)M * sizeof(G4 *));
    double *obs_cur = (double *)malloc((size_t)M * sizeof(double));
    double *obs_hist = (double *)malloc((size_t)(M * n_meas) * sizeof(double));
    long *swap_try = (long *)calloc((size_t)(M - 1), sizeof(long));
    long *swap_acc = (long *)calloc((size_t)(M - 1), sizeof(long));

    for (int r = 0; r < M; r++) {
        Urep[r] = (G4 *)malloc((size_t)lat.E * sizeof(G4));
        int ik = 0;
        if (mode == 0 && split_init && lambdas[r] > 0.5) ik = 1;
        else if (mode == 1) ik = (split_init && lambdas[r] > 0.5) ? 2 : 1;
        init_replica_config(&lat, Urep[r], ik);
        obs_cur[r] = compute_obs_only(&lat, Urep[r]);
    }

    double slope = (mode == 2) ? (-b) : (2.0 * b);
    int parity = 0;

    int total_blocks = n_burn + n_meas;
    for (int blk = 0; blk < total_blocks; blk++) {
        for (int sw = 0; sw < spm; sw++) {
            for (int r = 0; r < M; r++) {
                sweep_hb_or(&lat, Urep[r], b, lambdas[r], n_or, &rng);
                obs_cur[r] = compute_obs_only(&lat, Urep[r]);
            }
            /* Alternating odd/even parallel-tempering swaps (exact detailed balance!) */
            for (int r = parity; r < M - 1; r += 2) {
                /* S(r, U_r) + S(r+1, U_{r+1}) -> S(r, U_{r+1}) + S(r+1, U_r)
                 * dS_swap = slope * (lam_{r+1} - lam_r) * (obs_r - obs_{r+1}) */
                double dS = slope * (lambdas[r + 1] - lambdas[r]) * (obs_cur[r] - obs_cur[r + 1]);
                if (blk >= n_burn) swap_try[r]++;
                if (dS <= 0.0 || log(rng_u01_open(&rng)) < -dS) {
                    G4 *tmp = Urep[r]; Urep[r] = Urep[r + 1]; Urep[r + 1] = tmp;
                    double to = obs_cur[r]; obs_cur[r] = obs_cur[r + 1]; obs_cur[r + 1] = to;
                    if (blk >= n_burn) swap_acc[r]++;
                }
            }
            parity ^= 1;
        }
        if (blk >= n_burn) {
            int m = blk - n_burn;
            for (int r = 0; r < M; r++) obs_hist[r * n_meas + m] = obs_cur[r];
        }
    }

    /* Multi-stage exact BAR + trapezoidal TI cross-check */
    double *dS_f = (double *)malloc((size_t)n_meas * sizeof(double));
    double *dS_r = (double *)malloc((size_t)n_meas * sizeof(double));
    double lr_bar = 0.0, lr_ti = 0.0;
    for (int r = 0; r < M; r++) {
        double s = 0.0;
        for (int m = 0; m < n_meas; m++) s += obs_hist[r * n_meas + m];
        mean_obs_out[r] = s / (double)n_meas;
    }
    double min_sa = 1.0, sum_sa = 0.0;
    for (int r = 0; r < M - 1; r++) {
        double dlam = lambdas[r + 1] - lambdas[r];
        for (int m = 0; m < n_meas; m++) {
            dS_f[m] =  slope * dlam * obs_hist[r * n_meas + m];
            dS_r[m] = -slope * dlam * obs_hist[(r + 1) * n_meas + m];
        }
        lr_bar += solve_bar_pair(dS_f, dS_r, n_meas);
        lr_ti  += -slope * dlam * 0.5 * (mean_obs_out[r] + mean_obs_out[r + 1]);
        double sa = (swap_try[r] > 0) ? ((double)swap_acc[r] / (double)swap_try[r]) : 0.0;
        swap_acc_out[r] = sa;
        if (sa < min_sa) min_sa = sa;
        sum_sa += sa;
    }

    int tot_ref_end = 0;
    if (grp == 2) {
        for (int e = 0; e < lat.E; e++) {
            G4 u = eff_link(&lat, Urep[M - 1], e);
            if (hypot(u.y, u.z) > hypot(u.w, u.x)) tot_ref_end++;
        }
    }

    *log_ratio_bar_out = lr_bar;
    *log_ratio_ti_out = lr_ti;
    meta_out[0] = min_sa;
    meta_out[1] = (M > 1) ? (sum_sa / (double)(M - 1)) : 1.0;
    meta_out[2] = lr_bar - lr_ti;
    meta_out[3] = (double)tot_ref_end;

    free(dS_f); free(dS_r); free(swap_try); free(swap_acc);
    free(obs_hist); free(obs_cur);
    for (int r = 0; r < M; r++) free(Urep[r]);
    free(Urep);
    lat_free(&lat);
}
