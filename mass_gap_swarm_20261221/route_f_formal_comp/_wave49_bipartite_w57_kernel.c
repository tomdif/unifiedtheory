/*
 * _wave49_bipartite_w57_kernel.c
 *
 * Wave 49 Part 2 — Exp B: Real-4D Test of Route D Wave 57 Thm W57-1A
 * (Bipartite Turning-Square Operator Norm N_p vs (1/2) eta_p vs #103's 1/2,
 *  and Actual White-Sublattice Dobrushin Row Sum rho_white on thermalized 4D
 *  SU(2), KT-1 U(1), and KT-2 TRUE O(2) configurations).
 *
 * Extracts:
 *   - 3D seam transport O_{x, dir} in O(d) (d=4 for SU(2)/O(2), d=2 for U(1))
 *   - Actual thermalized seam temporal spins x_seam[V, d] on slice t=0 -> t=1
 *   - Exact two-sheet spatial plaquette traces chi(P_0), chi(P_1) on all 3*V squares
 *   - Exact random 4D gauge transformation for full 4D gauge-invariance self-test!
 *
 * Strictly confined to route_f_formal_comp/.
 * Compile:
 *   cc -O3 -march=native -shared -fPIC -Wall -Wextra -Werror \
 *      -o _wave49_bipartite_w57_kernel.so _wave49_bipartite_w57_kernel.c -lm
 */

#include <math.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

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
static inline double rng_u01(rng_t *r) { return (double)(rng_u64(r) >> 11) * (1.0 / 9007199254740992.0); }
static inline double rng_u01_open(rng_t *r) { return ((double)(rng_u64(r) >> 11) + 0.5) * (1.0 / 9007199254740992.0); }

static double bessel_i0_scaled(double x) {
    if (x < 18.0) {
        double y = 0.25 * x * x, t = 1.0, s = 1.0;
        for (int k = 1; k <= 40; k++) {
            double dk = (double)k;
            t *= y / (dk * dk); s += t;
            if (t < 1e-17 * s) break;
        }
        return s * exp(-x);
    } else {
        double inv_x = 1.0 / x, c = 1.0 / sqrt(2.0 * M_PI * x), p = 1.0, t = 1.0;
        for (int k = 1; k <= 14; k++) {
            double m = (double)(2 * k - 1), dk = (double)k;
            t *= (m * m) * inv_x / (8.0 * dk); p += t;
        }
        return c * p;
    }
}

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

typedef struct { double m[4]; } m2_t;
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
            double x = -1.0 + 2.0 * rng_u01(rng);
            if (rng_u01(rng) <= sqrt(fmax(0.0, 1.0 - x*x)) * exp(alpha * (x - 1.0))) { a0 = x; break; }
        }
    } else {
        for (;;) {
            double r1 = rng_u01_open(rng), r2 = rng_u01_open(rng), r3 = rng_u01(rng), r4 = rng_u01(rng);
            double c3 = cos(2.0 * M_PI * r3);
            double delta = -(log(r1) + c3 * c3 * log(r2)) / alpha;
            if (delta < 2.0 && r4 * r4 <= 1.0 - 0.5 * delta) { a0 = 1.0 - delta; break; }
        }
    }
    double rad = sqrt(fmax(0.0, 1.0 - a0 * a0));
    double cz = 2.0 * rng_u01(rng) - 1.0, sz = sqrt(fmax(0.0, 1.0 - cz * cz));
    double phi = 2.0 * M_PI * rng_u01(rng);
    q4_t q = {{a0, rad * sz * cos(phi), rad * sz * sin(phi), rad * cz}};
    return q4_norm(q);
}

static double sample_von_mises(double kappa, rng_t *rng) {
    if (kappa < 1e-12) return (2.0 * rng_u01(rng) - 1.0) * M_PI;
    if (kappa < 0.05) {
        for (;;) {
            double th = (2.0 * rng_u01(rng) - 1.0) * M_PI;
            if (rng_u01(rng) <= exp(kappa * (cos(th) - 1.0))) return th;
        }
    }
    double tau = 1.0 + sqrt(1.0 + 4.0 * kappa * kappa);
    double rho = (tau - sqrt(2.0 * tau)) / (2.0 * kappa);
    double r = (1.0 + rho * rho) / (2.0 * rho);
    for (;;) {
        double z = cos(M_PI * rng_u01(rng));
        double f = (1.0 + r * z) / (r + z);
        double c = kappa * (r - f);
        double u2 = rng_u01_open(rng);
        if (u2 < c * (2.0 - c) || log(c / u2) + 1.0 - c >= 0.0) {
            double th = acos(fmin(1.0, fmax(-1.0, f)));
            return (rng_u01(rng) > 0.5) ? th : -th;
        }
    }
}

static inline int site_idx(int t, int x, int y, int z, int Nt, int Ls) {
    t = (t % Nt + Nt) % Nt; x = (x % Ls + Ls) % Ls;
    y = (y % Ls + Ls) % Ls; z = (z % Ls + Ls) % Ls;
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
static inline double plaq_beta(int t_base, int mu, int nu, double b, double g_seam) {
    return ((mu == 0 || nu == 0) && t_base == 0) ? g_seam : b;
}

static void sweep_4d(double *U, int Nt, int Ls, int grp, double b, double g_seam, int do_or, rng_t *rng) {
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
                    q4_t S = {{0,0,0,0}};
                    for (int nu = 0; nu < 4; nu++) {
                        if (nu == mu) continue;
                        int sp_nu = shift_site(s, nu, +1, Nt, Ls);
                        double bp_f = plaq_beta(t, mu, nu, b, g_seam);
                        q4_t u1, u2, u3;
                        memcpy(u1.c, &U[4*(sp_mu*4 + nu)], 4*sizeof(double));
                        memcpy(u2.c, &U[4*(sp_nu*4 + mu)], 4*sizeof(double));
                        memcpy(u3.c, &U[4*(s*4 + nu)],     4*sizeof(double));
                        q4_t st_f = q4_mul(q4_mul(u3, u2), q4_conj(u1));
                        for (int k = 0; k < 4; k++) S.c[k] += bp_f * st_f.c[k];

                        int sm_nu = shift_site(s, nu, -1, Nt, Ls);
                        int sp_mu_m_nu = shift_site(sp_mu, nu, -1, Nt, Ls);
                        double bp_b = plaq_beta(site_t(sm_nu, Ls), mu, nu, b, g_seam);
                        q4_t v1, v2, v3;
                        memcpy(v1.c, &U[4*(sm_nu*4 + nu)],      4*sizeof(double));
                        memcpy(v2.c, &U[4*(sm_nu*4 + mu)],      4*sizeof(double));
                        memcpy(v3.c, &U[4*(sp_mu_m_nu*4 + nu)], 4*sizeof(double));
                        q4_t st_b = q4_mul(q4_mul(q4_conj(v1), v2), v3);
                        for (int k = 0; k < 4; k++) S.c[k] += bp_b * st_b.c[k];
                    }
                    double snorm = sqrt(S.c[0]*S.c[0]+S.c[1]*S.c[1]+S.c[2]*S.c[2]+S.c[3]*S.c[3]);
                    q4_t Unew;
                    if (snorm < 1e-14) Unew = sample_su2_kp(0.0, rng);
                    else {
                        q4_t V = {{S.c[0]/snorm, S.c[1]/snorm, S.c[2]/snorm, S.c[3]/snorm}};
                        if (do_or) {
                            q4_t Uold; memcpy(Uold.c, &U[4*(s*4 + mu)], 4*sizeof(double));
                            Unew = q4_norm(q4_mul(q4_mul(V, q4_conj(Uold)), V));
                        } else {
                            Unew = q4_norm(q4_mul(sample_su2_kp(snorm, rng), V));
                        }
                    }
                    memcpy(&U[4*(s*4 + mu)], Unew.c, 4*sizeof(double));
                } else if (grp == 1) {
                    double A = 0.0, B = 0.0;
                    for (int nu = 0; nu < 4; nu++) {
                        if (nu == mu) continue;
                        int sp_nu = shift_site(s, nu, +1, Nt, Ls);
                        double bp_f = plaq_beta(t, mu, nu, b, g_seam);
                        double ang_f = U[s*4 + nu] + U[sp_nu*4 + mu] - U[sp_mu*4 + nu];
                        A += bp_f * cos(ang_f); B += bp_f * sin(ang_f);
                        int sm_nu = shift_site(s, nu, -1, Nt, Ls);
                        int sp_mu_m_nu = shift_site(sp_mu, nu, -1, Nt, Ls);
                        double bp_b = plaq_beta(site_t(sm_nu, Ls), mu, nu, b, g_seam);
                        double ang_b = -U[sm_nu*4 + nu] + U[sm_nu*4 + mu] + U[sp_mu_m_nu*4 + nu];
                        A += bp_b * cos(ang_b); B += bp_b * sin(ang_b);
                    }
                    double r = hypot(A, B), phi = atan2(B, A);
                    double th_new = (do_or && r > 1e-12) ? (2.0 * phi - U[s*4 + mu]) : (phi + sample_von_mises(r, rng));
                    U[s*4 + mu] = remainder(th_new, 2.0 * M_PI);
                } else {
                    m2_t S = {{0,0,0,0}};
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
                    double a0 = 0.5*(S.m[0]+S.m[3]), a1 = 0.5*(S.m[2]-S.m[1]);
                    double a2 = 0.5*(S.m[0]-S.m[3]), a3 = 0.5*(-S.m[1]-S.m[2]);
                    double r0 = hypot(a0, a1), r1 = hypot(a2, a3), rmax = fmax(r0, r1);
                    double w0 = exp(r0 - rmax)*bessel_i0_scaled(r0), w1 = exp(r1 - rmax)*bessel_i0_scaled(r1);
                    int s_new; double th_new;
                    if (do_or) {
                        m2_t Uold; memcpy(Uold.m, &U[4*(s*4 + mu)], 4*sizeof(double));
                        s_new = ((Uold.m[0]*Uold.m[3] - Uold.m[1]*Uold.m[2]) < 0.0) ? 1 : 0;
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

void w57_mc_init(double *U, int Nt, int Ls, int grp, double b, double g_seam, int n_therm, uint64_t seed) {
    int Nlinks = Nt * Ls * Ls * Ls * 4;
    rng_t rng; rng_seed(&rng, seed);
    if (grp == 0) { q4_t id = q4_id(); for (int i = 0; i < Nlinks; i++) memcpy(&U[4*i], id.c, 4*sizeof(double)); }
    else if (grp == 1) { for (int i = 0; i < Nlinks; i++) U[i] = 0.0; }
    else { m2_t id = m2_id(); for (int i = 0; i < Nlinks; i++) memcpy(&U[4*i], id.m, 4*sizeof(double)); }
    for (int sw = 0; sw < n_therm; sw++) {
        sweep_4d(U, Nt, Ls, grp, b, g_seam, 0, &rng);
        if ((sw & 1) == 0) sweep_4d(U, Nt, Ls, grp, b, g_seam, 1, &rng);
    }
}

void w57_mc_step(double *U, int Nt, int Ls, int grp, double b, double g_seam, int n_sweeps, uint64_t seed) {
    rng_t rng; rng_seed(&rng, seed);
    for (int sw = 0; sw < n_sweeps; sw++) {
        sweep_4d(U, Nt, Ls, grp, b, g_seam, 0, &rng);
        if ((sw & 1) == 0) sweep_4d(U, Nt, Ls, grp, b, g_seam, 1, &rng);
    }
}

/* Extract:
 *   O_out:    [V, 3, d, d] orthogonal seam transport matrices O_{x, dir}
 *   x_out:    [V, d]       actual thermalized seam temporal spins u_x at t=0 (mu=0)
 *   chi0_out: [V, 3]       spatial plaquette traces chi(P_0) on sheet t=0
 *   chi1_out: [V, 3]       spatial plaquette traces chi(P_1) on sheet t=1
 */
void w57_extract_seam_data(const double *U, int Nt, int Ls, int grp,
                           double *O_out, double *x_out, double *chi0_out, double *chi1_out) {
    int d = (grp == 1) ? 2 : 4;
    static const m2_t E[4] = {
        {{1.0,  0.0,  0.0,  1.0}},
        {{0.0, -1.0,  1.0,  0.0}},
        {{1.0,  0.0,  0.0, -1.0}},
        {{0.0, -1.0, -1.0,  0.0}}
    };
    static const q4_t Qbasis[4] = {
        {{1.0, 0.0, 0.0, 0.0}}, {{0.0, 1.0, 0.0, 0.0}},
        {{0.0, 0.0, 1.0, 0.0}}, {{0.0, 0.0, 0.0, 1.0}}
    };
    static const int pmu[3][2] = {{1, 2}, {1, 3}, {2, 3}};

    for (int x = 0; x < Ls; x++)
    for (int y = 0; y < Ls; y++)
    for (int z = 0; z < Ls; z++) {
        int s3 = (x * Ls + y) * Ls + z;
        int s0 = site_idx(0, x, y, z, Nt, Ls);
        int s1 = site_idx(1, x, y, z, Nt, Ls);

        /* Extract seam temporal spin u_x at (t=0, x, y, z, mu=0) in exact R^d coords */
        if (grp == 0) {
            memcpy(&x_out[s3 * 4], &U[4*(s0*4 + 0)], 4*sizeof(double));
        } else if (grp == 1) {
            double th = U[s0*4 + 0];
            x_out[s3 * 2 + 0] = cos(th);
            x_out[s3 * 2 + 1] = sin(th);
        } else {
            m2_t ux; memcpy(ux.m, &U[4*(s0*4 + 0)], 4*sizeof(double));
            for (int a = 0; a < 4; a++) {
                x_out[s3 * 4 + a] = 0.5 * (
                    E[a].m[0]*ux.m[0] + E[a].m[1]*ux.m[1] +
                    E[a].m[2]*ux.m[2] + E[a].m[3]*ux.m[3]
                );
            }
        }

        /* Extract transport O_{x, dir} for dir = 0,1,2 (mu = 1,2,3) */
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
                    for (int row = 0; row < 4; row++) M[row * 4 + col] = w.c[row];
                }
            } else if (grp == 1) {
                double del = U[s0*4 + mu] - U[s1*4 + mu];
                double c = cos(del), sn = sin(del);
                M[0] = c; M[1] = -sn; M[2] = sn; M[3] = c;
            } else {
                m2_t u0, u1;
                memcpy(u0.m, &U[4*(s0*4 + mu)], 4*sizeof(double));
                memcpy(u1.m, &U[4*(s1*4 + mu)], 4*sizeof(double));
                m2_t u1t = m2_tr(u1);
                for (int col = 0; col < 4; col++) {
                    m2_t W = m2_mul(m2_mul(u0, E[col]), u1t);
                    for (int row = 0; row < 4; row++) {
                        M[row * 4 + col] = 0.5 * (
                            E[row].m[0]*W.m[0] + E[row].m[1]*W.m[1] +
                            E[row].m[2]*W.m[2] + E[row].m[3]*W.m[3]
                        );
                    }
                }
            }
        }

        /* Extract sheet-0 and sheet-1 spatial plaquette traces chi(P_0), chi(P_1) */
        for (int pl = 0; pl < 3; pl++) {
            int m1 = pmu[pl][0], m2 = pmu[pl][1];
            int sheets[2] = {s0, s1};
            double *outs[2] = {chi0_out, chi1_out};
            for (int sh = 0; sh < 2; sh++) {
                int st = sheets[sh];
                int st1 = shift_site(st, m1, +1, Nt, Ls);
                int st2 = shift_site(st, m2, +1, Nt, Ls);
                double pval;
                if (grp == 0) {
                    q4_t u0, u1, u2, u3;
                    memcpy(u0.c, &U[4*(st*4 + m1)],  4*sizeof(double));
                    memcpy(u1.c, &U[4*(st1*4 + m2)], 4*sizeof(double));
                    memcpy(u2.c, &U[4*(st2*4 + m1)], 4*sizeof(double));
                    memcpy(u3.c, &U[4*(st*4 + m2)],  4*sizeof(double));
                    pval = q4_mul(q4_mul(u0, u1), q4_mul(q4_conj(u2), q4_conj(u3))).c[0];
                } else if (grp == 1) {
                    pval = cos(U[st*4 + m1] + U[st1*4 + m2] - U[st2*4 + m1] - U[st*4 + m2]);
                } else {
                    m2_t u0, u1, u2, u3;
                    memcpy(u0.m, &U[4*(st*4 + m1)],  4*sizeof(double));
                    memcpy(u1.m, &U[4*(st1*4 + m2)], 4*sizeof(double));
                    memcpy(u2.m, &U[4*(st2*4 + m1)], 4*sizeof(double));
                    memcpy(u3.m, &U[4*(st*4 + m2)],  4*sizeof(double));
                    pval = m2_chi(m2_mul(m2_mul(u0, u1), m2_mul(m2_tr(u2), m2_tr(u3))));
                }
                outs[sh][s3 * 3 + pl] = pval;
            }
        }
    }
}

void w57_apply_random_gauge_4d(double *U, int Nt, int Ls, int grp, uint64_t seed) {
    int Nsites = Nt * Ls * Ls * Ls;
    rng_t rng; rng_seed(&rng, seed);
    if (grp == 0) {
        q4_t *G = (q4_t *)malloc((size_t)Nsites * sizeof(q4_t));
        for (int s = 0; s < Nsites; s++) G[s] = sample_su2_kp(0.0, &rng);
        for (int s = 0; s < Nsites; s++)
        for (int mu = 0; mu < 4; mu++) {
            int sp = shift_site(s, mu, +1, Nt, Ls);
            q4_t u; memcpy(u.c, &U[4*(s*4 + mu)], 4*sizeof(double));
            q4_t un = q4_norm(q4_mul(q4_mul(G[s], u), q4_conj(G[sp])));
            memcpy(&U[4*(s*4 + mu)], un.c, 4*sizeof(double));
        }
        free(G);
    } else if (grp == 1) {
        double *G = (double *)malloc((size_t)Nsites * sizeof(double));
        for (int s = 0; s < Nsites; s++) G[s] = (2.0 * rng_u01(&rng) - 1.0) * M_PI;
        for (int s = 0; s < Nsites; s++)
        for (int mu = 0; mu < 4; mu++) {
            int sp = shift_site(s, mu, +1, Nt, Ls);
            U[s*4 + mu] = remainder(G[s] + U[s*4 + mu] - G[sp], 2.0 * M_PI);
        }
        free(G);
    } else {
        m2_t *G = (m2_t *)malloc((size_t)Nsites * sizeof(m2_t));
        for (int s = 0; s < Nsites; s++) G[s] = m2_from_o2((rng_u01(&rng) < 0.5) ? 0 : 1, (2.0*rng_u01(&rng)-1.0)*M_PI);
        for (int s = 0; s < Nsites; s++)
        for (int mu = 0; mu < 4; mu++) {
            int sp = shift_site(s, mu, +1, Nt, Ls);
            m2_t u; memcpy(u.m, &U[4*(s*4 + mu)], 4*sizeof(double));
            m2_t un = m2_mul(m2_mul(G[s], u), m2_tr(G[sp]));
            memcpy(&U[4*(s*4 + mu)], un.m, 4*sizeof(double));
        }
        free(G);
    }
}
