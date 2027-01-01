/*
 * _wave48_block_laplacian_kernel.c
 *
 * Wave 48 Part 2 — Exp A: Direct 4D Test of OpenAI #112/#113/#114
 * (WILSON_FLAT_PATHS, WILSON_ISLAND_SURFACE, WILSON_SEAM_EDGE)
 * Block-Laplacian Spectral Marking, Subcritical Block Percolation,
 * and Normalized Inverse Spectral Moments on 8x6^3 and 8x8^3 across:
 *   grp = 0: SU(2)     (d_rep = 4, O_{xy} q = U_{0,xy} q U_{1,xy}^{-1})
 *   grp = 1: U(1)      (d_rep = 2, O_{xy} = R(theta_{0,xy} - theta_{1,xy}))
 *   grp = 2: TRUE O(2) (d_rep = 4, O_{xy} M = U_{0,xy} M U_{1,xy}^T on R^{2x2})
 *
 * Strictly confined to route_f_formal_comp/.
 * Compile:
 *   cc -O3 -march=native -shared -fPIC -Wall -Wextra -Werror \
 *      -o _wave48_block_laplacian_kernel.so _wave48_block_laplacian_kernel.c -lm
 */

#include <math.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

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
    uint64_t x = seed + 0x9e3779b97f4a7c15ULL;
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
 * Scaled Modified Bessel I_0(x) * exp(-x) (<= 2e-15 accuracy)
 * ========================================================================= */
static double bessel_i0_scaled(double x) {
    if (x < 18.0) {
        double y = 0.25 * x * x;
        double t = 1.0, s = 1.0;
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
            double m = (double)(2 * k - 1), dk = (double)k;
            t *= (m * m) * inv_x / (8.0 * dk);
            p += t;
        }
        return c * p;
    }
}

/* =========================================================================
 * Exact Group Primitives:
 *   SU(2): 4 doubles (a0, a1, a2, a3)
 *   U(1):  angle theta in double (stored in slot 0)
 *   O(2):  2x2 matrix (m00, m01, m10, m11) where
 *          R(th) = (c,-s,s,c) [det=+1], C*R(th) = (c,-s,-s,-c) [det=-1]
 * ========================================================================= */
typedef struct { double c[4]; } q4_t;

static inline q4_t q4_id(void) { q4_t q = {{1.0, 0.0, 0.0, 0.0}}; return q; }
static inline q4_t q4_conj(q4_t a) { q4_t r = {{a.c[0], -a.c[1], -a.c[2], -a.c[3]}}; return r; }
static inline q4_t q4_mul(q4_t a, q4_t b) {
    q4_t r;
    r.c[0] = a.c[0]*b.c[0] - a.c[1]*b.c[1] - a.c[2]*b.c[2] - a.c[3]*b.c[3];
    r.c[1] = a.c[0]*b.c[1] + a.c[1]*b.c[0] + a.c[2]*b.c[3] - a.c[3]*b.c[2];
    r.c[2] = a.c[0]*b.c[2] - a.c[1]*b.c[3] + a.c[2]*b.c[0] + a.c[3]*b.c[1];
    r.c[3] = a.c[0]*b.c[3] + a.c[1]*b.c[2] - a.c[2]*b.c[1] + a.c[3]*b.c[0];
    return r;
}
static inline q4_t q4_norm(q4_t a) {
    double n = sqrt(a.c[0]*a.c[0] + a.c[1]*a.c[1] + a.c[2]*a.c[2] + a.c[3]*a.c[3]);
    if (n < 1e-30) return q4_id();
    double inv = 1.0 / n;
    q4_t r = {{a.c[0]*inv, a.c[1]*inv, a.c[2]*inv, a.c[3]*inv}};
    return r;
}

/* 2x2 real matrix for TRUE O(2) */
typedef struct { double m[4]; } m2_t; /* [00, 01, 10, 11] */

static inline m2_t m2_id(void) { m2_t a = {{1.0, 0.0, 0.0, 1.0}}; return a; }
static inline m2_t m2_tr(m2_t a) { m2_t r = {{a.m[0], a.m[2], a.m[1], a.m[3]}}; return r; }
static inline m2_t m2_mul(m2_t a, m2_t b) {
    m2_t r;
    r.m[0] = a.m[0]*b.m[0] + a.m[1]*b.m[2];
    r.m[1] = a.m[0]*b.m[1] + a.m[1]*b.m[3];
    r.m[2] = a.m[2]*b.m[0] + a.m[3]*b.m[2];
    r.m[3] = a.m[2]*b.m[1] + a.m[3]*b.m[3];
    return r;
}
static inline m2_t m2_from_o2(int s, double th) {
    double c = cos(th), sn = sin(th);
    m2_t r;
    r.m[0] = c; r.m[1] = -sn;
    if (s == 0) { r.m[2] = sn;  r.m[3] = c;  }
    else        { r.m[2] = -sn; r.m[3] = -c; }
    return r;
}
static inline double m2_chi(m2_t a) { return 0.5 * (a.m[0] + a.m[3]); }

/* Exact SU(2) Kennedy-Pendleton heat-bath sampler for exp(alpha * q_0) dHaar(q) */
static q4_t sample_su2_kp(double alpha, rng_t *rng) {
    double a0;
    if (alpha < 1e-12) {
        double u1 = rng_u01_open(rng), u2 = rng_u01(rng), u3 = rng_u01(rng);
        double s1 = sqrt(1.0 - u1), s2 = sqrt(u1);
        q4_t q = {{s1*sin(2.0*M_PI*u2), s1*cos(2.0*M_PI*u2),
                   s2*sin(2.0*M_PI*u3), s2*cos(2.0*M_PI*u3)}};
        return q4_norm(q);
    }
    if (alpha < 1.5) {
        for (;;) {
            double u1 = rng_u01(rng);
            double x = -1.0 + 2.0 * u1; /* cos(theta) uniform on [-1,1] */
            double u2 = rng_u01(rng);
            double w = sqrt(fmax(0.0, 1.0 - x*x)) * exp(alpha * (x - 1.0));
            if (u2 <= w) { a0 = x; break; }
        }
    } else {
        for (;;) {
            double r1 = rng_u01_open(rng);
            double r2 = rng_u01_open(rng);
            double r3 = rng_u01(rng);
            double r4 = rng_u01(rng);
            double c3 = cos(2.0 * M_PI * r3);
            double delta = -(log(r1) + c3 * c3 * log(r2)) / alpha;
            if (delta >= 2.0) continue;
            if (r4 * r4 <= 1.0 - 0.5 * delta) {
                a0 = 1.0 - delta;
                break;
            }
        }
    }
    double rad = sqrt(fmax(0.0, 1.0 - a0 * a0));
    double cz = 2.0 * rng_u01(rng) - 1.0;
    double sz = sqrt(fmax(0.0, 1.0 - cz * cz));
    double phi = 2.0 * M_PI * rng_u01(rng);
    q4_t q = {{a0, rad * sz * cos(phi), rad * sz * sin(phi), rad * cz}};
    return q4_norm(q);
}

/* Exact Best-Fisher von Mises sampler for exp(kappa * cos(th)) dth */
static double sample_von_mises(double kappa, rng_t *rng) {
    if (kappa < 1e-12) return (2.0 * rng_u01(rng) - 1.0) * M_PI;
    double tau = 1.0 + sqrt(1.0 + 4.0 * kappa * kappa);
    double rho = (tau - sqrt(2.0 * tau)) / (2.0 * kappa);
    double r = (1.0 + rho * rho) / (2.0 * rho);
    for (;;) {
        double u1 = rng_u01(rng);
        double z = cos(M_PI * u1);
        double f = (1.0 + r * z) / (r + z);
        double c = kappa * (r - f);
        double u2 = rng_u01_open(rng);
        if (u2 < c * (2.0 - c) || log(c / u2) + 1.0 - c >= 0.0) {
            double u3 = rng_u01(rng);
            double th = acos(fmin(1.0, fmax(-1.0, f)));
            return (u3 > 0.5) ? th : -th;
        }
    }
}

/* =========================================================================
 * 4D Lattice Indexing: site = ((t * Ls + x) * Ls + y) * Ls + z
 * Link index: site * 4 + mu, mu in {0=t, 1=x, 2=y, 3=z}
 * ========================================================================= */
static inline int site_idx(int t, int x, int y, int z, int Nt, int Ls) {
    t = (t % Nt + Nt) % Nt;
    x = (x % Ls + Ls) % Ls;
    y = (y % Ls + Ls) % Ls;
    z = (z % Ls + Ls) % Ls;
    return ((t * Ls + x) * Ls + y) * Ls + z;
}

static inline int shift_site(int s, int mu, int dir, int Nt, int Ls) {
    int z = s % Ls; int tmp = s / Ls;
    int y = tmp % Ls; tmp /= Ls;
    int x = tmp % Ls; int t = tmp / Ls;
    if (mu == 0) t = (t + dir + Nt) % Nt;
    else if (mu == 1) x = (x + dir + Ls) % Ls;
    else if (mu == 2) y = (y + dir + Ls) % Ls;
    else z = (z + dir + Ls) % Ls;
    return ((t * Ls + x) * Ls + y) * Ls + z;
}

static inline int site_t(int s, int Ls) { return s / (Ls * Ls * Ls); }

/* Plaquette coupling b_p: weakened to g_seam on temporal plaquettes (mu=0 or nu=0)
 * anchored at time slice t_base == 0 (the seam between slice 0 and slice 1!). */
static inline double plaq_beta(int t_base, int mu, int nu, double b, double g_seam) {
    if ((mu == 0 || nu == 0) && t_base == 0) return g_seam;
    return b;
}

/* =========================================================================
 * 4D Sweeps: Exact Heat Bath + Microcanonical Overrelaxation
 * Links array layout:
 *   grp == 0 (SU(2)):  4*N_links doubles (q4_t)
 *   grp == 1 (U(1)):   1*N_links doubles (angle theta)
 *   grp == 2 (O(2)):   4*N_links doubles (m2_t)
 * ========================================================================= */
static void sweep_4d(double *U, int Nt, int Ls, int grp, double b, double g_seam,
                     int do_or, rng_t *rng) {
    int Nsites = Nt * Ls * Ls * Ls;
    for (int par = 0; par < 2; par++) {
        for (int s = 0; s < Nsites; s++) {
            int z = s % Ls; int tmp = s / Ls;
            int y = tmp % Ls; tmp /= Ls;
            int x = tmp % Ls; int t = tmp / Ls;
            if (((t + x + y + z) & 1) != par) continue;
            for (int mu = 0; mu < 4; mu++) {
                int sp_mu = shift_site(s, mu, +1, Nt, Ls);
                if (grp == 0) {
                    /* SU(2) staple S such that action = sum_p beta_p * chi(U_{s,mu} * S_p^dag) */
                    q4_t S = {{0.0, 0.0, 0.0, 0.0}};
                    for (int nu = 0; nu < 4; nu++) {
                        if (nu == mu) continue;
                        /* Forward plaquette at base s: U(s,mu) U(s+mu,nu) U(s+nu,mu)^-1 U(s,nu)^-1 */
                        int sp_nu = shift_site(s, nu, +1, Nt, Ls);
                        double bp_f = plaq_beta(t, mu, nu, b, g_seam);
                        q4_t u1, u2, u3;
                        memcpy(u1.c, &U[4*(sp_mu*4 + nu)], 4*sizeof(double));
                        memcpy(u2.c, &U[4*(sp_nu*4 + mu)], 4*sizeof(double));
                        memcpy(u3.c, &U[4*(s*4 + nu)],     4*sizeof(double));
                        /* chi(U * u1 * u2^-1 * u3^-1) = chi(U * (u3 * u2 * u1^-1)^-1) */
                        q4_t st_f = q4_mul(q4_mul(u3, u2), q4_conj(u1));
                        for (int k = 0; k < 4; k++) S.c[k] += bp_f * st_f.c[k];

                        /* Backward plaquette at base sm_nu = s - nu */
                        int sm_nu = shift_site(s, nu, -1, Nt, Ls);
                        int sp_mu_m_nu = shift_site(sp_mu, nu, -1, Nt, Ls);
                        int t_b = site_t(sm_nu, Ls);
                        double bp_b = plaq_beta(t_b, mu, nu, b, g_seam);
                        q4_t v1, v2, v3;
                        memcpy(v1.c, &U[4*(sm_nu*4 + nu)],      4*sizeof(double));
                        memcpy(v2.c, &U[4*(sm_nu*4 + mu)],      4*sizeof(double));
                        memcpy(v3.c, &U[4*(sp_mu_m_nu*4 + nu)], 4*sizeof(double));
                        /* Plaq: U(s-nu,mu) U(s-nu+mu,nu) U(s,mu)^-1 U(s-nu,nu)^-1
                         * chi(U(s,mu) * v3^-1 * v2^-1 * v1) = chi(U * (v1^-1 * v2 * v3)^-1) */
                        q4_t st_b = q4_mul(q4_mul(q4_conj(v1), v2), v3);
                        for (int k = 0; k < 4; k++) S.c[k] += bp_b * st_b.c[k];
                    }
                    double snorm = sqrt(S.c[0]*S.c[0] + S.c[1]*S.c[1] + S.c[2]*S.c[2] + S.c[3]*S.c[3]);
                    q4_t Unew;
                    if (snorm < 1e-14) {
                        Unew = sample_su2_kp(0.0, rng);
                    } else {
                        q4_t V = {{S.c[0]/snorm, S.c[1]/snorm, S.c[2]/snorm, S.c[3]/snorm}};
                        if (do_or) {
                            q4_t Uold;
                            memcpy(Uold.c, &U[4*(s*4 + mu)], 4*sizeof(double));
                            /* Overrelaxation: Unew = V * Uold^-1 * V */
                            Unew = q4_norm(q4_mul(q4_mul(V, q4_conj(Uold)), V));
                        } else {
                            q4_t R = sample_su2_kp(snorm, rng);
                            Unew = q4_norm(q4_mul(R, V));
                        }
                    }
                    memcpy(&U[4*(s*4 + mu)], Unew.c, 4*sizeof(double));
                } else if (grp == 1) {
                    /* U(1) staple: action = sum_p beta_p cos(th_{s,mu} - phi_p) = A cos(th) + B sin(th) */
                    double A = 0.0, B = 0.0;
                    for (int nu = 0; nu < 4; nu++) {
                        if (nu == mu) continue;
                        int sp_nu = shift_site(s, nu, +1, Nt, Ls);
                        double bp_f = plaq_beta(t, mu, nu, b, g_seam);
                        double ang_f = U[s*4 + nu] + U[sp_nu*4 + mu] - U[sp_mu*4 + nu];
                        A += bp_f * cos(ang_f);
                        B += bp_f * sin(ang_f);

                        int sm_nu = shift_site(s, nu, -1, Nt, Ls);
                        int sp_mu_m_nu = shift_site(sp_mu, nu, -1, Nt, Ls);
                        double bp_b = plaq_beta(site_t(sm_nu, Ls), mu, nu, b, g_seam);
                        double ang_b = -U[sm_nu*4 + nu] + U[sm_nu*4 + mu] + U[sp_mu_m_nu*4 + nu];
                        A += bp_b * cos(ang_b);
                        B += bp_b * sin(ang_b);
                    }
                    double r = hypot(A, B);
                    double phi = atan2(B, A);
                    double th_new;
                    if (do_or && r > 1e-12) {
                        th_new = 2.0 * phi - U[s*4 + mu];
                    } else {
                        th_new = phi + sample_von_mises(r, rng);
                    }
                    th_new = remainder(th_new, 2.0 * M_PI);
                    U[s*4 + mu] = th_new;
                } else {
                    /* TRUE O(2): action = sum_p beta_p * (1/2) Tr(U_{s,mu} * S_p^T) */
                    m2_t S = {{0.0, 0.0, 0.0, 0.0}};
                    for (int nu = 0; nu < 4; nu++) {
                        if (nu == mu) continue;
                        int sp_nu = shift_site(s, nu, +1, Nt, Ls);
                        double bp_f = plaq_beta(t, mu, nu, b, g_seam);
                        m2_t u1, u2, u3;
                        memcpy(u1.m, &U[4*(sp_mu*4 + nu)], 4*sizeof(double));
                        memcpy(u2.m, &U[4*(sp_nu*4 + mu)], 4*sizeof(double));
                        memcpy(u3.m, &U[4*(s*4 + nu)],     4*sizeof(double));
                        m2_t st_f = m2_mul(m2_mul(u3, u2), m2_tr(u1));
                        for (int k = 0; k < 4; k++) S.m[k] += bp_f * st_f.m[k];

                        int sm_nu = shift_site(s, nu, -1, Nt, Ls);
                        int sp_mu_m_nu = shift_site(sp_mu, nu, -1, Nt, Ls);
                        double bp_b = plaq_beta(site_t(sm_nu, Ls), mu, nu, b, g_seam);
                        m2_t v1, v2, v3;
                        memcpy(v1.m, &U[4*(sm_nu*4 + nu)],      4*sizeof(double));
                        memcpy(v2.m, &U[4*(sm_nu*4 + mu)],      4*sizeof(double));
                        memcpy(v3.m, &U[4*(sp_mu_m_nu*4 + nu)], 4*sizeof(double));
                        m2_t st_b = m2_mul(m2_mul(m2_tr(v1), v2), v3);
                        for (int k = 0; k < 4; k++) S.m[k] += bp_b * st_b.m[k];
                    }
                    /* s = 0 (det=+1): (1/2)Tr(R(th) S^T) = a0 cos(th) + a1 sin(th)
                     * s = 1 (det=-1): (1/2)Tr(C R(th) S^T) = a2 cos(th) + a3 sin(th) */
                    double a0 = 0.5 * (S.m[0] + S.m[3]);
                    double a1 = 0.5 * (S.m[2] - S.m[1]);
                    double a2 = 0.5 * (S.m[0] - S.m[3]);
                    double a3 = 0.5 * (-S.m[1] - S.m[2]);
                    double r0 = hypot(a0, a1);
                    double r1 = hypot(a2, a3);
                    double rmax = fmax(r0, r1);
                    double w0 = exp(r0 - rmax) * bessel_i0_scaled(r0);
                    double w1 = exp(r1 - rmax) * bessel_i0_scaled(r1);
                    int s_new;
                    double th_new;
                    if (do_or) {
                        /* Keep current det branch and reflect angle about branch field */
                        m2_t Uold;
                        memcpy(Uold.m, &U[4*(s*4 + mu)], 4*sizeof(double));
                        double det = Uold.m[0]*Uold.m[3] - Uold.m[1]*Uold.m[2];
                        s_new = (det < 0.0) ? 1 : 0;
                        double th_old = atan2(-Uold.m[1], Uold.m[0]);
                        double phi = (s_new == 0) ? atan2(a1, a0) : atan2(a3, a2);
                        double rr = (s_new == 0) ? r0 : r1;
                        th_new = (rr > 1e-12) ? (2.0 * phi - th_old) : th_old;
                    } else {
                        s_new = (rng_u01(rng) * (w0 + w1) < w1) ? 1 : 0;
                        double phi = (s_new == 0) ? atan2(a1, a0) : atan2(a3, a2);
                        double rr = (s_new == 0) ? r0 : r1;
                        th_new = phi + sample_von_mises(rr, rng);
                    }
                    m2_t Unew = m2_from_o2(s_new, th_new);
                    memcpy(&U[4*(s*4 + mu)], Unew.m, 4*sizeof(double));
                }
            }
        }
    }
}

/* =========================================================================
 * Build 3D Seam Connection Transport O_{x, dir} (x in 0..V-1, dir in {0,1,2} -> mu in {1,2,3})
 *   O_out: length V * 3 * d_rep * d_rep (row-major d_rep x d_rep per edge)
 * Also computes:
 *   - 12-plaquette trace marks (#112 Eq. 1) at threshold delta
 *   - bulk mean plaquette and seam mean plaquette
 *   - O(2) det=-1 link fraction
 * ========================================================================= */
static void build_transport_O(const double *U, int Nt, int Ls, int grp, double *O_out) {
    int V = Ls * Ls * Ls;
    int d = (grp == 1) ? 2 : 4;
    /* Orthonormal basis of R^{2x2} for TRUE O(2) */
    static const m2_t E[4] = {
        {{1.0,  0.0,  0.0,  1.0}},
        {{0.0, -1.0,  1.0,  0.0}},
        {{1.0,  0.0,  0.0, -1.0}},
        {{0.0, -1.0, -1.0,  0.0}}
    };
    static const q4_t Qbasis[4] = {
        {{1.0, 0.0, 0.0, 0.0}},
        {{0.0, 1.0, 0.0, 0.0}},
        {{0.0, 0.0, 1.0, 0.0}},
        {{0.0, 0.0, 0.0, 1.0}}
    };

    for (int x = 0; x < Ls; x++) {
        for (int y = 0; y < Ls; y++) {
            for (int z = 0; z < Ls; z++) {
                int s3 = (x * Ls + y) * Ls + z;
                int s0 = site_idx(0, x, y, z, Nt, Ls);
                int s1 = site_idx(1, x, y, z, Nt, Ls);
                for (int dir = 0; dir < 3; dir++) {
                    int mu = dir + 1;
                    double *M = &O_out[(s3 * 3 + dir) * d * d];
                    if (grp == 0) {
                        q4_t u0, u1;
                        memcpy(u0.c, &U[4*(s0*4 + mu)], 4*sizeof(double));
                        memcpy(u1.c, &U[4*(s1*4 + mu)], 4*sizeof(double));
                        q4_t u1i = q4_conj(u1);
                        for (int col = 0; col < 4; col++) {
                            q4_t w = q4_mul(q4_mul(u0, Qbasis[col]), u1i);
                            for (int row = 0; row < 4; row++) {
                                M[row * 4 + col] = w.c[row];
                            }
                        }
                    } else if (grp == 1) {
                        double del = U[s0*4 + mu] - U[s1*4 + mu];
                        double c = cos(del), sn = sin(del);
                        M[0] = c;  M[1] = -sn;
                        M[2] = sn; M[3] = c;
                    } else {
                        m2_t u0, u1;
                        memcpy(u0.m, &U[4*(s0*4 + mu)], 4*sizeof(double));
                        memcpy(u1.m, &U[4*(s1*4 + mu)], 4*sizeof(double));
                        m2_t u1t = m2_tr(u1);
                        for (int col = 0; col < 4; col++) {
                            m2_t W = m2_mul(m2_mul(u0, E[col]), u1t);
                            for (int row = 0; row < 4; row++) {
                                /* (1/2) Tr(E[row]^T * W) */
                                M[row * 4 + col] = 0.5 * (
                                    E[row].m[0]*W.m[0] + E[row].m[1]*W.m[1] +
                                    E[row].m[2]*W.m[2] + E[row].m[3]*W.m[3]
                                );
                            }
                        }
                    }
                }
            }
        }
    }
    (void)V;
}

/* Compute exact 12-plaquette trace mark (#112 Eq. 1) at threshold delta:
 *   site x is marked iff all 12 touching spatial plaquettes satisfy
 *   (1/d) Tr(O_p) >= 1 - delta.
 * Returns number of marked sites; writes 0/1 to marked_out[V].
 */
static int compute_12plaq_marks(const double *O, int Ls, int d, double delta, int *marked_out) {
    int V = Ls * Ls * Ls;
    /* Precompute plaquette trace tr_p[s3 * 3 + plane], plane 0=(x,y), 1=(x,z), 2=(y,z) */
    double *tr_p = (double *)malloc((size_t)(V * 3) * sizeof(double));
    static const int pdir[3][2] = {{0, 1}, {0, 2}, {1, 2}};

    for (int x = 0; x < Ls; x++) {
        for (int y = 0; y < Ls; y++) {
            for (int z = 0; z < Ls; z++) {
                int s3 = (x * Ls + y) * Ls + z;
                for (int pl = 0; pl < 3; pl++) {
                    int d1 = pdir[pl][0], d2 = pdir[pl][1];
                    int x1 = (x + (d1 == 0)) % Ls, y1 = (y + (d1 == 1)) % Ls, z1 = (z + (d1 == 2)) % Ls;
                    int x2 = (x + (d2 == 0)) % Ls, y2 = (y + (d2 == 1)) % Ls, z2 = (z + (d2 == 2)) % Ls;
                    int s_d1 = (x1 * Ls + y1) * Ls + z1;
                    int s_d2 = (x2 * Ls + y2) * Ls + z2;
                    const double *A = &O[(s3   * 3 + d1) * d * d];
                    const double *B = &O[(s_d1 * 3 + d2) * d * d];
                    const double *C = &O[(s_d2 * 3 + d1) * d * d];
                    const double *D = &O[(s3   * 3 + d2) * d * d];
                    /* O_p = A * B * C^T * D^T, trace = Tr((A*B) * (D*C)^T) = sum_{i,j} (AB)_{ij} (DC)_{ij} */
                    double tr = 0.0;
                    for (int i = 0; i < d; i++) {
                        for (int j = 0; j < d; j++) {
                            double ab = 0.0, dc = 0.0;
                            for (int k = 0; k < d; k++) {
                                ab += A[i*d + k] * B[k*d + j];
                                dc += D[i*d + k] * C[k*d + j];
                            }
                            tr += ab * dc;
                        }
                    }
                    tr_p[s3 * 3 + pl] = tr / (double)d;
                }
            }
        }
    }

    double thr = 1.0 - delta;
    int n_marked = 0;
    for (int x = 0; x < Ls; x++) {
        for (int y = 0; y < Ls; y++) {
            for (int z = 0; z < Ls; z++) {
                int s3 = (x * Ls + y) * Ls + z;
                int ok = 1;
                for (int pl = 0; pl < 3 && ok; pl++) {
                    int d1 = pdir[pl][0], d2 = pdir[pl][1];
                    for (int o1 = 0; o1 < 2 && ok; o1++) {
                        for (int o2 = 0; o2 < 2 && ok; o2++) {
                            int bx = (x - o1*(d1==0) - o2*(d2==0) + Ls) % Ls;
                            int by = (y - o1*(d1==1) - o2*(d2==1) + Ls) % Ls;
                            int bz = (z - o1*(d1==2) - o2*(d2==2) + Ls) % Ls;
                            int bs = (bx * Ls + by) * Ls + bz;
                            if (tr_p[bs * 3 + pl] < thr) ok = 0;
                        }
                    }
                }
                marked_out[s3] = ok;
                n_marked += ok;
            }
        }
    }
    free(tr_p);
    return n_marked;
}

/* =========================================================================
 * Public C API for Python / ctypes
 * ========================================================================= */

/* Initialize and thermalize one 4D lattice configuration, then run n_sweeps_between
 * and return O (transport), full H matrix (n_dof x n_dof), marked[V], and stats. */
void run_4d_mc_init(double *U, int Nt, int Ls, int grp, double b, double g_seam,
                    int n_therm, uint64_t seed, double *stats_out) {
    int Nsites = Nt * Ls * Ls * Ls;
    int Nlinks = Nsites * 4;
    rng_t rng;
    rng_seed(&rng, seed);

    /* Ordered start (equilibrium phase for all groups at b >= 2.30) */
    if (grp == 0) {
        q4_t id = q4_id();
        for (int i = 0; i < Nlinks; i++) memcpy(&U[4*i], id.c, 4*sizeof(double));
    } else if (grp == 1) {
        for (int i = 0; i < Nlinks; i++) U[i] = 0.0;
    } else {
        m2_t id = m2_id();
        for (int i = 0; i < Nlinks; i++) memcpy(&U[4*i], id.m, 4*sizeof(double));
    }

    for (int sw = 0; sw < n_therm; sw++) {
        sweep_4d(U, Nt, Ls, grp, b, g_seam, 0, &rng);
        if ((sw & 1) == 0) sweep_4d(U, Nt, Ls, grp, b, g_seam, 1, &rng);
    }

    /* Quick plaquette & O(2) det diagnostics */
    double bulk_sum = 0.0, seam_sum = 0.0;
    int n_bulk = 0, n_seam = 0;
    for (int s = 0; s < Nsites; s++) {
        int t = site_t(s, Ls);
        for (int mu = 0; mu < 4; mu++) {
            int sp_mu = shift_site(s, mu, +1, Nt, Ls);
            for (int nu = mu + 1; nu < 4; nu++) {
                int sp_nu = shift_site(s, nu, +1, Nt, Ls);
                double pval;
                if (grp == 0) {
                    q4_t u0, u1, u2, u3;
                    memcpy(u0.c, &U[4*(s*4 + mu)],     4*sizeof(double));
                    memcpy(u1.c, &U[4*(sp_mu*4 + nu)], 4*sizeof(double));
                    memcpy(u2.c, &U[4*(sp_nu*4 + mu)], 4*sizeof(double));
                    memcpy(u3.c, &U[4*(s*4 + nu)],     4*sizeof(double));
                    q4_t P = q4_mul(q4_mul(u0, u1), q4_mul(q4_conj(u2), q4_conj(u3)));
                    pval = P.c[0];
                } else if (grp == 1) {
                    double ang = U[s*4 + mu] + U[sp_mu*4 + nu] - U[sp_nu*4 + mu] - U[s*4 + nu];
                    pval = cos(ang);
                } else {
                    m2_t u0, u1, u2, u3;
                    memcpy(u0.m, &U[4*(s*4 + mu)],     4*sizeof(double));
                    memcpy(u1.m, &U[4*(sp_mu*4 + nu)], 4*sizeof(double));
                    memcpy(u2.m, &U[4*(sp_nu*4 + mu)], 4*sizeof(double));
                    memcpy(u3.m, &U[4*(s*4 + nu)],     4*sizeof(double));
                    m2_t P = m2_mul(m2_mul(u0, u1), m2_mul(m2_tr(u2), m2_tr(u3)));
                    pval = m2_chi(P);
                }
                if (mu == 0 && t == 0) { seam_sum += pval; n_seam++; }
                else                   { bulk_sum += pval; n_bulk++; }
            }
        }
    }
    double neg_det_frac = 0.0;
    if (grp == 2) {
        int n_neg = 0;
        for (int i = 0; i < Nlinks; i++) {
            double det = U[4*i]*U[4*i+3] - U[4*i+1]*U[4*i+2];
            if (det < 0.0) n_neg++;
        }
        neg_det_frac = (double)n_neg / (double)Nlinks;
    }
    if (stats_out) {
        stats_out[0] = bulk_sum / (double)n_bulk;
        stats_out[1] = seam_sum / (double)n_seam;
        stats_out[2] = neg_det_frac;
    }
}

void run_4d_mc_step(double *U, int Nt, int Ls, int grp, double b, double g_seam,
                    int n_sweeps, uint64_t seed) {
    rng_t rng;
    rng_seed(&rng, seed);
    for (int sw = 0; sw < n_sweeps; sw++) {
        sweep_4d(U, Nt, Ls, grp, b, g_seam, 0, &rng);
        if ((sw & 1) == 0) sweep_4d(U, Nt, Ls, grp, b, g_seam, 1, &rng);
    }
}

/* Extract full seam connection Laplacian H (n_dof x n_dof), transport O, and 12-plaq marks. */
int extract_seam_laplacian(const double *U, int Nt, int Ls, int grp, double delta,
                           double *O_out, double *H_out, int *marked_out) {
    int V = Ls * Ls * Ls;
    int d = (grp == 1) ? 2 : 4;
    int N = V * d;

    build_transport_O(U, Nt, Ls, grp, O_out);
    int n_marked = compute_12plaq_marks(O_out, Ls, d, delta, marked_out);

    memset(H_out, 0, (size_t)N * (size_t)N * sizeof(double));
    for (int i = 0; i < N; i++) H_out[(size_t)i * N + i] = 6.0;

    for (int x = 0; x < Ls; x++) {
        for (int y = 0; y < Ls; y++) {
            for (int z = 0; z < Ls; z++) {
                int s3 = (x * Ls + y) * Ls + z;
                for (int dir = 0; dir < 3; dir++) {
                    int nx = (x + (dir == 0)) % Ls;
                    int ny = (y + (dir == 1)) % Ls;
                    int nz = (z + (dir == 2)) % Ls;
                    int t3 = (nx * Ls + ny) * Ls + nz;
                    const double *M = &O_out[(s3 * 3 + dir) * d * d];
                    for (int a = 0; a < d; a++) {
                        for (int c = 0; c < d; c++) {
                            double val = M[a * d + c];
                            H_out[(size_t)(s3 * d + a) * N + (t3 * d + c)] -= val;
                            H_out[(size_t)(t3 * d + c) * N + (s3 * d + a)] -= val;
                        }
                    }
                }
            }
        }
    }
    return n_marked;
}

/* Extract all k^3 Neumann cubic blocks H_{B_alpha}^{Neu} of side Lb = Ls / k
 * directly from transport O_out!
 * Output H_blocks_out has shape (k^3, Nb, Nb) where Nb = Lb^3 * d.
 */
void extract_neumann_blocks(const double *O, int Ls, int d, int k, double *H_blocks_out) {
    int Lb = Ls / k;
    int Vb = Lb * Lb * Lb;
    int Nb = Vb * d;
    int n_blocks = k * k * k;
    memset(H_blocks_out, 0, (size_t)n_blocks * (size_t)Nb * (size_t)Nb * sizeof(double));

    for (int bx = 0; bx < k; bx++) {
        for (int by = 0; by < k; by++) {
            for (int bz = 0; bz < k; bz++) {
                int bid = (bx * k + by) * k + bz;
                double *Hb = &H_blocks_out[(size_t)bid * (size_t)Nb * (size_t)Nb];
                for (int lx = 0; lx < Lb; lx++) {
                    for (int ly = 0; ly < Lb; ly++) {
                        for (int lz = 0; lz < Lb; lz++) {
                            int gx = bx * Lb + lx;
                            int gy = by * Lb + ly;
                            int gz = bz * Lb + lz;
                            int gs = (gx * Ls + gy) * Ls + gz;
                            int ls = (lx * Lb + ly) * Lb + lz;
                            for (int dir = 0; dir < 3; dir++) {
                                /* Only keep edge if target stays strictly INSIDE this block! */
                                int nlx = lx + (dir == 0);
                                int nly = ly + (dir == 1);
                                int nlz = lz + (dir == 2);
                                if (nlx >= Lb || nly >= Lb || nlz >= Lb) continue;
                                int lt = (nlx * Lb + nly) * Lb + nlz;
                                const double *M = &O[(gs * 3 + dir) * d * d];
                                for (int a = 0; a < d; a++) {
                                    Hb[(size_t)(ls * d + a) * Nb + (ls * d + a)] += 1.0;
                                    Hb[(size_t)(lt * d + a) * Nb + (lt * d + a)] += 1.0;
                                    for (int c = 0; c < d; c++) {
                                        double val = M[a * d + c];
                                        Hb[(size_t)(ls * d + a) * Nb + (lt * d + c)] -= val;
                                        Hb[(size_t)(lt * d + c) * Nb + (ls * d + a)] -= val;
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }
}

/* Apply a random 4D gauge transformation g(s) to U (for exact gauge-invariance self-test!) */
void apply_random_gauge_4d(double *U, int Nt, int Ls, int grp, uint64_t seed) {
    int Nsites = Nt * Ls * Ls * Ls;
    rng_t rng;
    rng_seed(&rng, seed);
    if (grp == 0) {
        q4_t *G = (q4_t *)malloc((size_t)Nsites * sizeof(q4_t));
        for (int s = 0; s < Nsites; s++) G[s] = sample_su2_kp(0.0, &rng);
        for (int s = 0; s < Nsites; s++) {
            for (int mu = 0; mu < 4; mu++) {
                int sp = shift_site(s, mu, +1, Nt, Ls);
                q4_t u;
                memcpy(u.c, &U[4*(s*4 + mu)], 4*sizeof(double));
                q4_t un = q4_norm(q4_mul(q4_mul(G[s], u), q4_conj(G[sp])));
                memcpy(&U[4*(s*4 + mu)], un.c, 4*sizeof(double));
            }
        }
        free(G);
    } else if (grp == 1) {
        double *G = (double *)malloc((size_t)Nsites * sizeof(double));
        for (int s = 0; s < Nsites; s++) G[s] = (2.0 * rng_u01(&rng) - 1.0) * M_PI;
        for (int s = 0; s < Nsites; s++) {
            for (int mu = 0; mu < 4; mu++) {
                int sp = shift_site(s, mu, +1, Nt, Ls);
                U[s*4 + mu] = remainder(G[s] + U[s*4 + mu] - G[sp], 2.0 * M_PI);
            }
        }
        free(G);
    } else {
        m2_t *G = (m2_t *)malloc((size_t)Nsites * sizeof(m2_t));
        for (int s = 0; s < Nsites; s++) {
            int sg = (rng_u01(&rng) < 0.5) ? 0 : 1;
            double th = (2.0 * rng_u01(&rng) - 1.0) * M_PI;
            G[s] = m2_from_o2(sg, th);
        }
        for (int s = 0; s < Nsites; s++) {
            for (int mu = 0; mu < 4; mu++) {
                int sp = shift_site(s, mu, +1, Nt, Ls);
                m2_t u;
                memcpy(u.m, &U[4*(s*4 + mu)], 4*sizeof(double));
                m2_t un = m2_mul(m2_mul(G[s], u), m2_tr(G[sp]));
                memcpy(&U[4*(s*4 + mu)], un.m, 4*sizeof(double));
            }
        }
        free(G);
    }
}
