/*
 * _wave51_adj_laplacian_kernel.c
 *
 * Wave 51 Mechanism Hunt #6 — Experiment 2:
 * Direct 4D Measurement of:
 *   1. Route A's 4D Adjoint Covariant Laplacian -Delta_U^{adj, 4D} = d_U^* d_U on su(2)^{L^4}
 *      (and 1D adjoint on U(1) / TRUE O(2) with exact R(U) = det(U) in {+1, -1}!)
 *   2. Route D's 3D Spatial-Slice Adjoint Covariant Laplacian -Delta_U^{adj, 3D} (Thm MH4-2A)
 *   3. Exact 4D Plaquette Commutator Defect D_comm = 1 - E[chi(W1 W2 W1^{-1} W2^{-1})]
 *      and Frobenius Norm E[||[W1, W2]||_F^2] (= 4*D_comm identically on SU(2) & O(2)!)
 *   4. Exact Makeenko-Migdal Opposite-Orientation Figure-8 Splitting & Schwinger-Dyson Check
 *      (Thm MH4-3A Eq. 3.1: -Delta_U^{S^3} chi(U A U^{-1} B) = 8*(chi(U A U^{-1} B) - chi(A)chi(B)))
 *
 * Exports exact CSR sparse matrices for 4D & 3D -Delta_U^{adj} directly to Python/SciPy eigsh,
 * plus exact ST2 self-test verifying gauge invariance (< 1e-12) and FD Laplacian/SD (< 1e-7)!
 *
 * Strictly inside /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp/.
 * Compile:
 *   cc -O3 -march=native -shared -fPIC -Wall -Wextra -Werror \
 *      -o _wave51_adj_laplacian_kernel.so _wave51_adj_laplacian_kernel.c -lm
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

/* ---------- Unified G4 Algebra ---------- */
typedef struct { double w, x, y, z; } G4;
static inline G4 g_id(void) { return (G4){1.0, 0.0, 0.0, 0.0}; }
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

/* Exact SO(3) adjoint rotation matrix R(U) for SU(2) quaternion U = (w,x,y,z):
 * R(U) v = Im(U * (0, v) * U^{-1}). */
static inline void su2_adj_rot(G4 u, double R[9]) {
    double w = u.w, x = u.x, y = u.y, z = u.z;
    R[0] = w*w + x*x - y*y - z*z; R[1] = 2.0*(x*y - w*z);       R[2] = 2.0*(x*z + w*y);
    R[3] = 2.0*(x*y + w*z);       R[4] = w*w - x*x + y*y - z*z; R[5] = 2.0*(y*z - w*x);
    R[6] = 2.0*(x*z - w*y);       R[7] = 2.0*(y*z + w*x);       R[8] = w*w - x*x - y*y + z*z;
}

static inline int site_idx(int L, int t, int x, int y, int z) {
    return ((t * L + x) * L + y) * L + z;
}

static void build_nbrs(int L, int *nbr_p, int *nbr_m) {
    for (int t = 0; t < L; t++)
     for (int x = 0; x < L; x++)
      for (int y = 0; y < L; y++)
       for (int z = 0; z < L; z++) {
           int s = site_idx(L, t, x, y, z);
           int c[4] = {t, x, y, z};
           for (int d = 0; d < 4; d++) {
               int cp[4] = {t, x, y, z}, cm[4] = {t, x, y, z};
               cp[d] = (c[d] + 1) % L;
               cm[d] = (c[d] + L - 1) % L;
               nbr_p[4*s + d] = site_idx(L, cp[0], cp[1], cp[2], cp[3]);
               nbr_m[4*s + d] = site_idx(L, cm[0], cm[1], cm[2], cm[3]);
           }
       }
}

static G4 wilson_staple(int grp, const G4 *U, const int *nbr_p, const int *nbr_m, int s, int mu, double b) {
    int sp_mu = nbr_p[4*s + mu];
    G4 K = {0.0, 0.0, 0.0, 0.0};
    for (int nu = 0; nu < 4; nu++) {
        if (nu == mu) continue;
        int sp_nu = nbr_p[4*s + nu];
        G4 f = g_mul(grp, g_mul(grp, U[4*sp_mu + nu], g_inv(grp, U[4*sp_nu + mu])), g_inv(grp, U[4*s + nu]));
        int sm_nu = nbr_m[4*s + nu], sm_nu_pmu = nbr_p[4*sm_nu + mu];
        G4 bk = g_mul(grp, g_mul(grp, g_inv(grp, U[4*sm_nu_pmu + nu]), g_inv(grp, U[4*sm_nu + mu])), U[4*sm_nu + nu]);
        G4 fc = g_inv(grp, f), bc = g_inv(grp, bk);
        K.w += b*(fc.w + bc.w); K.x += b*(fc.x + bc.x);
        K.y += b*(fc.y + bc.y); K.z += b*(fc.z + bc.z);
    }
    return K;
}

static inline G4 plaq_loop(int grp, const G4 *U, const int *nbr_p, int s, int mu, int nu) {
    int sp_mu = nbr_p[4*s + mu], sp_nu = nbr_p[4*s + nu];
    return g_mul(grp, g_mul(grp, U[4*s + mu], U[4*sp_mu + nu]),
                      g_mul(grp, g_inv(grp, U[4*sp_nu + mu]), g_inv(grp, U[4*s + nu])));
}

/* ---------- Measure Plaquettes, D_comm, Frobenius Norm, & Makeenko-Migdal Figure-8 ----------
 * obs_out[0] : mean plaquette <chi(W_p)>
 * obs_out[1] : D_comm = 1 - <chi(W_{s;mu,nu} W_{s;mu,rho} W_{s;mu,nu}^{-1} W_{s;mu,rho}^{-1})>
 * obs_out[2] : E[||[W1, W2]||_F^2] (= 4*D_comm identically on SU(2) & O(2))
 * obs_out[3] : E[chi(U_e A U_e^{-1} B^{-1}) - chi(A)*chi(B)] (raw figure-8 excess; B = W_{s;nu,rho})
 * obs_out[4] : E[chi(A)*chi(B)] (denominator for splitting ratio)
 * obs_out[5] : E[-Delta_{U_e} chi(U_e A U_e^{-1} B^{-1})] (= 8*excess on SU(2), 0 on U(1)/O(2)_0)
 * obs_out[6] : Makeenko-Migdal SD RHS = E[grad(-S_staples) . grad chi(U_e A U_e^{-1} B^{-1})]
 * obs_out[7] : fraction of det = -1 links (for TRUE O(2) check)
 */
static void measure_local_obs(int L, int grp, const G4 *U, const int *nbr_p, const int *nbr_m, double b, double *obs_out) {
    int N = L * L * L * L;
    double p_sum = 0.0, dcomm_sum = 0.0, frob_sum = 0.0;
    double fig8_ex_sum = 0.0, chi_ab_sum = 0.0, mm_lhs_sum = 0.0, mm_rhs_sum = 0.0;
    long n_pl = 0, n_comm = 0, n_fig8 = 0;

    for (int s = 0; s < N; s++) {
        G4 W[4][4];
        for (int mu = 0; mu < 4; mu++)
            for (int nu = mu + 1; nu < 4; nu++) {
                W[mu][nu] = plaq_loop(grp, U, nbr_p, s, mu, nu);
                W[nu][mu] = g_inv(grp, W[mu][nu]);
                p_sum += W[mu][nu].w;
                n_pl++;
            }
        /* All 12 pairs of plaquettes sharing link (s, mu) */
        for (int mu = 0; mu < 4; mu++) {
            for (int nu = 0; nu < 4; nu++) {
                if (nu == mu) continue;
                for (int rho = nu + 1; rho < 4; rho++) {
                    if (rho == mu) continue;
                    G4 A = W[mu][nu], B = W[mu][rho];
                    G4 AB = g_mul(grp, A, B), BA = g_mul(grp, B, A);
                    G4 comm = g_mul(grp, AB, g_inv(grp, BA));
                    dcomm_sum += 1.0 - comm.w;
                    /* Exact ||AB - BA||_F^2 = 2 * ||AB - BA||_{G4}^2 for both SU(2) & 2x2 O(2)!
                     * Check: for 2x2 A = a_w I + a_x J + a_y C + a_z C J (each basis has ||.||_F^2 = 2!):
                     *   Tr(M^T M) = 2*(m_w^2 + m_x^2 + m_y^2 + m_z^2)!
                     * For SU(2) M = m_w I + i m_x s1 + i m_y s2 + i m_z s3: Tr(M^\dagger M) = 2*(m_w^2+m_x^2+m_y^2+m_z^2)! */
                    double dw = AB.w - BA.w, dx = AB.x - BA.x, dy = AB.y - BA.y, dz = AB.z - BA.z;
                    frob_sum += 2.0 * (dw*dw + dx*dx + dy*dy + dz*dz);
                    n_comm++;
                }
            }
        }
    }

    /* Makeenko-Migdal opposite-orientation figure-8:
     * For link e=(s,mu) and transverse plane (nu < rho, both != mu):
     *   A = W_{s+mu; nu,rho} (rooted at s+mu, independent of U_e!)
     *   B = W_{s; nu,rho}^{-1} (rooted at s, independent of U_e!)
     *   X = U_e A U_e^{-1},  W_fig8 = X * B. */
    for (int s = 0; s < N; s++) {
        for (int mu = 0; mu < 4; mu++) {
            G4 Ue = U[4*s + mu];
            int sp_mu = nbr_p[4*s + mu];
            G4 K = (grp == 0) ? wilson_staple(0, U, nbr_p, nbr_m, s, mu, b) : (G4){0,0,0,0};
            /* Left-invariant gradient L_k(-S) = dot(e_k * Ue, K) for k = 1, 2, 3 on SU(2) */
            double dS_L[3] = {0.0, 0.0, 0.0};
            if (grp == 0) {
                G4 e1U = {-Ue.x,  Ue.w, -Ue.z,  Ue.y};
                G4 e2U = {-Ue.y,  Ue.z,  Ue.w, -Ue.x};
                G4 e3U = {-Ue.z, -Ue.y,  Ue.x,  Ue.w};
                dS_L[0] = g_dot(e1U, K);
                dS_L[1] = g_dot(e2U, K);
                dS_L[2] = g_dot(e3U, K);
            }
            for (int nu = 0; nu < 4; nu++) {
                if (nu == mu) continue;
                for (int rho = nu + 1; rho < 4; rho++) {
                    if (rho == mu) continue;
                    G4 A = plaq_loop(grp, U, nbr_p, sp_mu, nu, rho);
                    G4 B = g_inv(grp, plaq_loop(grp, U, nbr_p, s, nu, rho));
                    G4 X = g_mul(grp, g_mul(grp, Ue, A), g_inv(grp, Ue));
                    G4 XB = g_mul(grp, X, B);
                    double chi_ab = A.w * B.w;
                    double ex = XB.w - chi_ab;
                    fig8_ex_sum += ex;
                    chi_ab_sum += chi_ab;
                    if (grp == 0) {
                        mm_lhs_sum += 8.0 * ex;
                        /* L_k chi(U A U^{-1} B) = -2 * (x_vec x b_vec)_k */
                        double cx = X.y * B.z - X.z * B.y;
                        double cy = X.z * B.x - X.x * B.z;
                        double cz = X.x * B.y - X.y * B.x;
                        mm_rhs_sum += -2.0 * (dS_L[0]*cx + dS_L[1]*cy + dS_L[2]*cz);
                    }
                    n_fig8++;
                }
            }
        }
    }

    int n_ref = 0;
    if (grp == 2) {
        for (int e = 0; e < 4 * N; e++)
            if (hypot(U[e].y, U[e].z) > hypot(U[e].w, U[e].x)) n_ref++;
    }

    obs_out[0] = p_sum / (double)n_pl;
    obs_out[1] = dcomm_sum / (double)n_comm;
    obs_out[2] = frob_sum / (double)n_comm;
    obs_out[3] = fig8_ex_sum / (double)n_fig8;
    obs_out[4] = chi_ab_sum / (double)n_fig8;
    obs_out[5] = mm_lhs_sum / (double)n_fig8;
    obs_out[6] = mm_rhs_sum / (double)n_fig8;
    obs_out[7] = (double)n_ref / (double)(4 * N);
}

/* ---------- Build Exact CSR for 4D or 3D Adjoint Covariant Laplacian -Delta_U^{adj} ----------
 * dim_space = 4 -> 4D on all N = L^4 sites (mu in {0,1,2,3}, diag = 8*I)
 * dim_space = 3 -> 3D on slice t = 0, N3 = L^3 sites (mu in {1,2,3}, diag = 6*I)
 * For SU(2) (grp=0): mat size = 3*Ns, max nnz = 3*Ns * (3 + 2*dim_space*3)
 * For U(1)/O(2):     mat size = Ns,   max nnz = Ns   * (1 + 2*dim_space)
 * Note: For L = 2, nbr_p and nbr_m coincide so we accumulate into a small dense-row buffer or
 *       sum duplicate column entries in SciPy CSR (SciPy csr_matrix sums duplicates automatically!
 *       Even cleaner: L >= 3 always has distinct nbr_p != nbr_m, so every row has strictly
 *       distinct column indices!).
 */
static int build_adj_lap_csr(
    int L, int grp, int dim_space, const G4 *U, const int *nbr_p, const int *nbr_m,
    double *data_out, int32_t *indices_out, int32_t *indptr_out
) {
    int Ns = (dim_space == 4) ? (L * L * L * L) : (L * L * L);
    int mu0 = (dim_space == 4) ? 0 : 1;
    double diag_val = 2.0 * (double)dim_space;
    int ptr = 0;

    if (grp == 0) {
        for (int s = 0; s < Ns; s++) {
            double Rp[4][9], RmT[4][9];
            int np[4], nm[4];
            for (int mu = mu0; mu < 4; mu++) {
                np[mu] = nbr_p[4*s + mu];
                nm[mu] = nbr_m[4*s + mu];
                su2_adj_rot(U[4*s + mu], Rp[mu]);
                double Rm[9];
                su2_adj_rot(U[4*nm[mu] + mu], Rm);
                /* Transpose of R(U_{s-mu, mu}) */
                for (int r = 0; r < 3; r++)
                    for (int c = 0; c < 3; c++)
                        RmT[mu][3*r + c] = Rm[3*c + r];
            }
            for (int a = 0; a < 3; a++) {
                int row = 3*s + a;
                indptr_out[row] = ptr;
                /* Diagonal entry */
                indices_out[ptr] = row;
                data_out[ptr] = diag_val;
                ptr++;
                /* Off-diagonal blocks: -R(U_{s,mu}) at np[mu] and -R(U_{s-mu,mu})^T at nm[mu] */
                for (int mu = mu0; mu < 4; mu++) {
                    for (int c = 0; c < 3; c++) {
                        indices_out[ptr] = 3*np[mu] + c;
                        data_out[ptr] = -Rp[mu][3*a + c];
                        ptr++;
                    }
                    for (int c = 0; c < 3; c++) {
                        indices_out[ptr] = 3*nm[mu] + c;
                        data_out[ptr] = -RmT[mu][3*a + c];
                        ptr++;
                    }
                }
            }
        }
        indptr_out[3 * Ns] = ptr;
    } else {
        for (int s = 0; s < Ns; s++) {
            indptr_out[s] = ptr;
            indices_out[ptr] = s;
            data_out[ptr] = diag_val;
            ptr++;
            for (int mu = mu0; mu < 4; mu++) {
                int np = nbr_p[4*s + mu], nm = nbr_m[4*s + mu];
                double sp = 1.0, sm = 1.0;
                if (grp == 2) {
                    G4 up = U[4*s + mu], um = U[4*nm + mu];
                    sp = (hypot(up.w, up.x) >= hypot(up.y, up.z)) ? 1.0 : -1.0;
                    sm = (hypot(um.w, um.x) >= hypot(um.y, um.z)) ? 1.0 : -1.0;
                }
                indices_out[ptr] = np; data_out[ptr] = -sp; ptr++;
                indices_out[ptr] = nm; data_out[ptr] = -sm; ptr++;
            }
        }
        indptr_out[Ns] = ptr;
    }
    return ptr;
}

/* ---------- Exported Thermalizer + CSR + Local Observables Runner ----------
 * Thermalizes one independent 4D L^4 config (n_therm HB + 2 OR sweeps from ordered start),
 * optionally applies a random gauge transformation (if gauge_check_seed != 0),
 * fills 4D & 3D CSR arrays, and returns 8 local observables in obs_out!
 */
void wave51_adj_sample_config(
    int L, int grp, double b, int n_therm, int n_or,
    uint64_t seed, uint64_t gauge_check_seed,
    double *data4, int32_t *idx4, int32_t *ptr4, int32_t *nnz4_out,
    double *data3, int32_t *idx3, int32_t *ptr3, int32_t *nnz3_out,
    double *obs_out
) {
    int N = L * L * L * L, E = 4 * N;
    int *nbr_p = (int *)malloc((size_t)E * sizeof(int));
    int *nbr_m = (int *)malloc((size_t)E * sizeof(int));
    build_nbrs(L, nbr_p, nbr_m);

    G4 *U = (G4 *)malloc((size_t)E * sizeof(G4));
    for (int e = 0; e < E; e++) U[e] = g_id();

    rng_t rng; rng_seed(&rng, seed);
    for (int sw = 0; sw < n_therm; sw++) {
        for (int s = 0; s < N; s++) {
            for (int mu = 0; mu < 4; mu++) {
                G4 K = wilson_staple(grp, U, nbr_p, nbr_m, s, mu, b);
                U[4*s + mu] = g_sample_hb(grp, &rng, K);
            }
        }
        if (n_or > 0 && (grp == 0 || grp == 1)) {
            for (int io = 0; io < n_or; io++) {
                for (int s = 0; s < N; s++) {
                    for (int mu = 0; mu < 4; mu++) {
                        int e = 4*s + mu;
                        G4 K = wilson_staple(grp, U, nbr_p, nbr_m, s, mu, 1.0);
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

    /* Optional random gauge transformation (for exact ST2 gauge-invariance test!) */
    if (gauge_check_seed != 0ULL) {
        rng_t grng; rng_seed(&grng, gauge_check_seed);
        G4 *g = (G4 *)malloc((size_t)N * sizeof(G4));
        for (int s = 0; s < N; s++) {
            if (grp == 0) g[s] = su2_sample_haar(&grng);
            else if (grp == 1) { double a = 2.0*M_PI*rng_uniform(&grng); g[s] = (G4){cos(a), sin(a), 0.0, 0.0}; }
            else {
                double a = 2.0*M_PI*rng_uniform(&grng);
                if (rng_uniform(&grng) < 0.5) g[s] = (G4){0.0, 0.0, cos(a), sin(a)};
                else                          g[s] = (G4){cos(a), sin(a), 0.0, 0.0};
            }
        }
        for (int s = 0; s < N; s++)
            for (int mu = 0; mu < 4; mu++) {
                int sp = nbr_p[4*s + mu];
                U[4*s + mu] = g_norm(grp, g_mul(grp, g_mul(grp, g[s], U[4*s + mu]), g_inv(grp, g[sp])));
            }
        free(g);
    }

    measure_local_obs(L, grp, U, nbr_p, nbr_m, b, obs_out);
    *nnz4_out = build_adj_lap_csr(L, grp, 4, U, nbr_p, nbr_m, data4, idx4, ptr4);
    *nnz3_out = build_adj_lap_csr(L, grp, 3, U, nbr_p, nbr_m, data3, idx3, ptr3);

    free(U); free(nbr_p); free(nbr_m);
}

/* ---------- Exported Local Self-Test ST2 (FD Check of Thm MH4-3A Eq. 3.1 & Frob Identity) ----------
 * out[0] : max |(-Delta_U^{S^3} chi(U A U^{-1} B))_FD - 8*(chi(U A U^{-1} B) - chi(A)*chi(B))|
 * out[1] : max |L_k chi(U A U^{-1} B)_FD - (-2*(X x B)_k)|
 * out[2] : max |L_k (-S)_FD - dot(e_k U, K)|
 * out[3] : max | ||[A, B]||_F^2 - 4*(1 - chi(A B A^{-1} B^{-1})) | across SU(2), U(1), TRUE O(2)
 */
void wave51_adj_fd_selftest(double *out) {
    rng_t rng; rng_seed(&rng, 510022ULL);
    double eps = 1e-5;
    double err_lap = 0.0, err_grad = 0.0, err_dS = 0.0, err_frob = 0.0;

    for (int it = 0; it < 20; it++) {
        G4 U = su2_sample_haar(&rng);
        G4 A = su2_sample_haar(&rng);
        G4 B = su2_sample_haar(&rng);
        G4 K = {rng_uniform(&rng)-0.5, rng_uniform(&rng)-0.5, rng_uniform(&rng)-0.5, rng_uniform(&rng)-0.5};

        G4 X = g_mul(0, g_mul(0, U, A), g_inv(0, U));
        double f0 = g_mul(0, X, B).w;
        double lap_fd = 0.0;
        double g_an[3] = {
            -2.0 * (X.y*B.z - X.z*B.y),
            -2.0 * (X.z*B.x - X.x*B.z),
            -2.0 * (X.x*B.y - X.y*B.x)
        };
        G4 eU[3] = {
            {-U.x,  U.w, -U.z,  U.y},
            {-U.y,  U.z,  U.w, -U.x},
            {-U.z, -U.y,  U.x,  U.w}
        };
        for (int k = 0; k < 3; k++) {
            double c = cos(eps), s = sin(eps);
            G4 ep = {c, (k==0)?s:0.0, (k==1)?s:0.0, (k==2)?s:0.0};
            G4 em = {c, (k==0)?-s:0.0, (k==1)?-s:0.0, (k==2)?-s:0.0};
            G4 Up = g_mul(0, ep, U), Um = g_mul(0, em, U);
            double fp = g_mul(0, g_mul(0, g_mul(0, Up, A), g_inv(0, Up)), B).w;
            double fm = g_mul(0, g_mul(0, g_mul(0, Um, A), g_inv(0, Um)), B).w;
            lap_fd += -(fp - 2.0*f0 + fm) / (eps * eps);
            double gf = (fp - fm) / (2.0 * eps);
            if (fabs(gf - g_an[k]) > err_grad) err_grad = fabs(gf - g_an[k]);

            double Sp = g_dot(Up, K), Sm = g_dot(Um, K);
            double dSf = (Sp - Sm) / (2.0 * eps);
            double dSa = g_dot(eU[k], K);
            if (fabs(dSf - dSa) > err_dS) err_dS = fabs(dSf - dSa);
        }
        double lap_an = 8.0 * (f0 - A.w * B.w);
        if (fabs(lap_fd - lap_an) > err_lap) err_lap = fabs(lap_fd - lap_an);

        /* Check Frobenius identity across all 3 groups */
        for (int grp = 0; grp < 3; grp++) {
            G4 P, Q;
            if (grp == 0) { P = A; Q = B; }
            else if (grp == 1) {
                double a1 = 2.0*M_PI*rng_uniform(&rng), a2 = 2.0*M_PI*rng_uniform(&rng);
                P = (G4){cos(a1), sin(a1), 0, 0}; Q = (G4){cos(a2), sin(a2), 0, 0};
            } else {
                double a1 = 2.0*M_PI*rng_uniform(&rng), a2 = 2.0*M_PI*rng_uniform(&rng);
                P = (rng_uniform(&rng) < 0.5) ? (G4){0,0,cos(a1),sin(a1)} : (G4){cos(a1),sin(a1),0,0};
                Q = (rng_uniform(&rng) < 0.5) ? (G4){0,0,cos(a2),sin(a2)} : (G4){cos(a2),sin(a2),0,0};
            }
            G4 PQ = g_mul(grp, P, Q), QP = g_mul(grp, Q, P);
            double dw = PQ.w-QP.w, dx = PQ.x-QP.x, dy = PQ.y-QP.y, dz = PQ.z-QP.z;
            double frob = 2.0 * (dw*dw + dx*dx + dy*dy + dz*dz);
            double d4 = 4.0 * (1.0 - g_mul(grp, PQ, g_inv(grp, QP)).w);
            if (fabs(frob - d4) > err_frob) err_frob = fabs(frob - d4);
        }
    }
    out[0] = err_lap;
    out[1] = err_grad;
    out[2] = err_dS;
    out[3] = err_frob;
}
