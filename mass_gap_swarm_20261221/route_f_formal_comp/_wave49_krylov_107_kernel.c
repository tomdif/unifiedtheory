/*
 * _wave49_krylov_107_kernel.c
 *
 * Wave 49 Part 2 — Exp A: Explicit Constructive #107 Heat-Bath Krylov /
 * Truncated-Resolvent Trials (K = 1, 2, 3, 4 on Slabs R = 1, 2) on
 * 10x4^3 (L=5, h=2) and 18x4^3 (L=9, h=4) at b = 2.30 across:
 *   grp = 0: SU(2), grp = 1: KT-1 U(1), grp = 2: KT-2 TRUE O(2).
 *
 * On each equilibrium config U ~ mu_s, for each slab depth R in {1, 2} and
 * each arc a in {0, 1} INDEPENDENTLY, runs M_REP = 8 independent continuous-time
 * rate-1 heat-bath Markov trajectories strictly inside B_R^(a) (holding all
 * links outside B_R^(a) FROZEN!) for K_MAX = 4 steps of size tau (t = 0, tau, ..., 4*tau).
 * Records h[R-1, a, m, j] = H_a(U^{(a,m)}(j*tau)) for j = 0..4, giving exact
 * admissible step-j Krylov increments delta_j = h_j - h_{j+1} with
 * E[delta_j | B_R^c] = 0 IDENTICALLY and #107 Eq. (1) exact to machine precision!
 *
 * Strictly confined to route_f_formal_comp/.
 * Compile:
 *   cc -O3 -march=native -shared -fPIC -Wall -Wextra -Werror \
 *      -o _wave49_krylov_107_kernel.so _wave49_krylov_107_kernel.c -lm
 */

#include <math.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

#define N_RAD   2   /* R in {1, 2} */
#define K_MAX   4   /* K = 1, 2, 3, 4 Krylov steps -> 5 time points j=0..4 */
#define M_REP   8   /* 8 independent inner Markov replicas per (config, R, arc) */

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

static void bessel_i012_scaled(double x, double *i0, double *i1, double *i2) {
    if (x < 18.0) {
        double y = 0.25 * x * x;
        double t0 = 1.0, s0 = 1.0, t1 = 0.5 * x, s1 = t1, t2 = 0.125 * x * x, s2 = t2;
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
    /* Exact rejection for small r < 0.05 avoids catastrophic cancellation in tau - sqrt(2*tau) */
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
 * Odd-L Lattice with Disjoint Arc-Specific Slabs B_R^(0) and B_R^(1) (R=1,2)
 * ========================================================================= */
typedef struct { int e[4], dir[4], is_seam; } Plaq;
typedef struct { int id, pos; } Inc;

typedef struct {
    int Nt, L, h, Ls, V3, V4, E4;
    int n_plaqs;
    Plaq *plaqs;
    Inc *link_plaqs;
    int n_arc_slab[N_RAD][2];   /* [R-1][arc] */
    int *arc_slab[N_RAD][2];
} KrylovLattice;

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
    if (mu > 0) return 2 * slice_dist(L, t);
    if (t == Nt - 1 || t == L - 1) return 0;
    return slice_dist(L, t) + slice_dist(L, (t + 1) % Nt);
}

static inline int classify_link_arc(int L, int h, int t, int mu) {
    int Nt = 2 * L;
    t = (t % Nt + Nt) % Nt;
    if (mu > 0) {
        if (t == h || t == h + L) return -1;
        return (t > h && t < h + L) ? 1 : 0;
    } else {
        return (t >= h && t < h + L) ? 1 : 0;
    }
}

static KrylovLattice *klat_create(int Nt, int Ls) {
    int L = Nt / 2;
    if (2 * L != Nt || (L % 2) != 1 || L < 5) abort();
    int h = (L - 1) / 2;
    KrylovLattice *lat = (KrylovLattice *)calloc(1, sizeof(KrylovLattice));
    lat->Nt = Nt; lat->L = L; lat->h = h; lat->Ls = Ls;
    lat->V3 = Ls * Ls * Ls; lat->V4 = Nt * lat->V3; lat->E4 = 4 * lat->V4;

    for (int ir = 0; ir < N_RAD; ir++)
    for (int a = 0; a < 2; a++) {
        lat->arc_slab[ir][a] = (int *)malloc((size_t)lat->E4 * sizeof(int));
        lat->n_arc_slab[ir][a] = 0;
    }

    for (int t = 0; t < Nt; t++)
    for (int x = 0; x < Ls; x++)
    for (int y = 0; y < Ls; y++)
    for (int z = 0; z < Ls; z++) {
        int s0 = site_idx(Nt, Ls, t, x, y, z);
        for (int mu = 0; mu < 4; mu++) {
            int e = 4 * s0 + mu;
            int a = classify_link_arc(L, h, t, mu);
            int d2 = classify_link_dist2(L, t, mu);
            if (a >= 0) {
                for (int ir = 0; ir < N_RAD; ir++) {
                    int R = ir + 1;
                    if (d2 < 2 * R) lat->arc_slab[ir][a][lat->n_arc_slab[ir][a]++] = e;
                }
            }
        }
    }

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
            if (mu == 0 && t == seam_t[0])      p->is_seam = 1;
            else if (mu == 0 && t == seam_t[1]) p->is_seam = 2;
            else                                p->is_seam = 0;
            pid++;
        }
    }
    free(lp_cnt);
    return lat;
}

static void klat_free(KrylovLattice *lat) {
    if (!lat) return;
    free(lat->plaqs); free(lat->link_plaqs);
    for (int ir = 0; ir < N_RAD; ir++)
    for (int a = 0; a < 2; a++) free(lat->arc_slab[ir][a]);
    free(lat);
}

static inline G4 plaq_staple_K(const KrylovLattice *lat, int grp, const G4 *U, int pid, int pos) {
    const Plaq *p = &lat->plaqs[pid];
    G4 W = g_id();
    for (int step = 1; step < 4; step++) {
        int k = (pos + step) & 3;
        W = g_mul(grp, W, g_dir(grp, U[p->e[k]], p->dir[k]));
    }
    return (p->dir[pos] > 0) ? g_conj(grp, W) : W;
}

static inline G4 action_staple(const KrylovLattice *lat, int grp, const G4 *U, int e, double b, double s) {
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

static void eval_H0_H1(const KrylovLattice *lat, int grp, const G4 *U, double b, double *H0_o, double *H1_o) {
    double h0 = 0.0, h1 = 0.0;
    for (int pid = 0; pid < lat->n_plaqs; pid++) {
        const Plaq *p = &lat->plaqs[pid];
        if (p->is_seam == 0) continue;
        G4 W = g_id();
        for (int k = 0; k < 4; k++) W = g_mul(grp, W, g_dir(grp, U[p->e[k]], p->dir[k]));
        if (p->is_seam == 1) h0 += b * W.w;
        else                 h1 += b * W.w;
    }
    *H0_o = h0; *H1_o = h1;
}

/* Evolve ONE continuous-time rate-1 heat-bath Markov trajectory strictly inside B_R^(arc)
 * for K_MAX steps of length tau, recording H_arc at t = 0, tau, 2*tau, 3*tau, 4*tau! */
static void evolve_arc_krylov_rep(
    const KrylovLattice *lat, int grp, G4 *U, double b, double s,
    int ir, int arc, double H_init, double tau, rng_t *rng, double h_out[K_MAX + 1])
{
    int n_links = lat->n_arc_slab[ir][arc];
    const int *links = lat->arc_slab[ir][arc];
    double inv_rate = 1.0 / (double)n_links;
    int seam_id = arc + 1;
    double H_cur = H_init;
    h_out[0] = H_cur;
    double t_cur = 0.0;

    for (int j = 1; j <= K_MAX; j++) {
        double t_target = (double)j * tau;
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
                int is_s = lat->plaqs[pid].is_seam;
                if (is_s > 0) {
                    if (is_s == seam_id) {
                        PK_seam[n_sp++] = Ks;
                        old_sp += g_dot(U[e], Ks);
                    }
                    if (s != 0.0) K = g_add(K, g_scale(s * b, Ks));
                } else {
                    K = g_add(K, g_scale(b, Ks));
                }
            }
            U[e] = g_sample_hb(grp, rng, K);
            for (int i = 0; i < n_sp; i++) new_sp += g_dot(U[e], PK_seam[i]);
            H_cur += b * (new_sp - old_sp);
        }
        h_out[j] = H_cur;
    }
}

static void do_hb_sweep(const KrylovLattice *lat, int grp, G4 *U, double b, double s, rng_t *rng) {
    for (int e = 0; e < lat->E4; e++) {
        G4 K = action_staple(lat, grp, U, e, b, s);
        U[e] = g_sample_hb(grp, rng, K);
    }
}

static void do_or_sweep(const KrylovLattice *lat, int grp, G4 *U, double b, double s) {
    for (int e = 0; e < lat->E4; e++) {
        G4 K = action_staple(lat, grp, U, e, b, s);
        U[e] = g_overrelax(grp, U[e], K);
    }
}

/* Exported C API:
 *   out_H: (n_meas, 2) = [H0, H1]
 *   out_delta: (n_meas, N_RAD, 2, M_REP, K_MAX) = step-j increments h_j - h_{j+1}
 */
void run_krylov_107_chain(
    int Nt, int Ls, int grp, double b, double s, double tau,
    int n_therm, int n_meas, int n_skip, int n_or,
    uint64_t seed,
    double *out_H, double *out_delta)
{
    KrylovLattice *lat = klat_create(Nt, Ls);
    G4 *U = (G4 *)malloc((size_t)lat->E4 * sizeof(G4));
    G4 *U_rep = (G4 *)malloc((size_t)lat->E4 * sizeof(G4));
    rng_t rng, rng_arc0, rng_arc1;
    rng_seed(&rng, seed);
    rng_seed(&rng_arc0, seed ^ 0x1111222233334444ULL);
    rng_seed(&rng_arc1, seed ^ 0x5555666677778888ULL);

    for (int e = 0; e < lat->E4; e++) U[e] = g_id();
    for (int it = 0; it < n_therm; it++) {
        do_hb_sweep(lat, grp, U, b, s, &rng);
        for (int io = 0; io < n_or; io++) do_or_sweep(lat, grp, U, b, s);
    }

    for (int im = 0; im < n_meas; im++) {
        for (int sk = 0; sk < n_skip; sk++) {
            do_hb_sweep(lat, grp, U, b, s, &rng);
            for (int io = 0; io < n_or; io++) do_or_sweep(lat, grp, U, b, s);
        }
        double H0, H1;
        eval_H0_H1(lat, grp, U, b, &H0, &H1);
        out_H[2 * im + 0] = H0;
        out_H[2 * im + 1] = H1;
        double H_init[2] = {H0, H1};

        for (int ir = 0; ir < N_RAD; ir++) {
            for (int a = 0; a < 2; a++) {
                rng_t *ra = (a == 0) ? &rng_arc0 : &rng_arc1;
                for (int m = 0; m < M_REP; m++) {
                    memcpy(U_rep, U, (size_t)lat->E4 * sizeof(G4));
                    double h_traj[K_MAX + 1];
                    evolve_arc_krylov_rep(lat, grp, U_rep, b, s, ir, a, H_init[a], tau, ra, h_traj);
                    double *dst = out_delta + (((((size_t)im * N_RAD + ir) * 2 + a) * M_REP + m) * K_MAX);
                    for (int j = 0; j < K_MAX; j++) dst[j] = h_traj[j] - h_traj[j + 1];
                }
            }
        }
    }

    free(U); free(U_rep);
    klat_free(lat);
}

/* Self-test ST1: exact arc-slab counts, disjointness, and incremental H_a tracking! */
void run_wave49_st1(
    int Nt, int Ls, int grp, double b, double s, double tau, uint64_t seed,
    int counts_out[4], double *track_err_out, double *other_arc_diff_out)
{
    KrylovLattice *lat = klat_create(Nt, Ls);
    counts_out[0] = lat->n_arc_slab[0][0];
    counts_out[1] = lat->n_arc_slab[0][1];
    counts_out[2] = lat->n_arc_slab[1][0];
    counts_out[3] = lat->n_arc_slab[1][1];

    /* Verify strict disjointness of B_R^(0) and B_R^(1) */
    int *seen = (int *)calloc((size_t)lat->E4, sizeof(int));
    for (int i = 0; i < lat->n_arc_slab[1][0]; i++) seen[lat->arc_slab[1][0][i]] = 1;
    for (int i = 0; i < lat->n_arc_slab[1][1]; i++) if (seen[lat->arc_slab[1][1][i]]) abort();
    free(seen);

    G4 *U = (G4 *)malloc((size_t)lat->E4 * sizeof(G4));
    rng_t rng; rng_seed(&rng, seed);
    for (int e = 0; e < lat->E4; e++) U[e] = g_id();
    for (int it = 0; it < 20; it++) {
        do_hb_sweep(lat, grp, U, b, s, &rng);
        do_or_sweep(lat, grp, U, b, s);
    }
    double H0, H1, H0_end, H1_end;
    eval_H0_H1(lat, grp, U, b, &H0, &H1);
    double h_traj[K_MAX + 1];
    evolve_arc_krylov_rep(lat, grp, U, b, s, 1, 0, H0, tau, &rng, h_traj);
    eval_H0_H1(lat, grp, U, b, &H0_end, &H1_end);

    *track_err_out = fabs(h_traj[K_MAX] - H0_end);
    *other_arc_diff_out = fabs(H1_end - H1); /* Arc 1 MUST be completely untouched! */

    free(U);
    klat_free(lat);
}
