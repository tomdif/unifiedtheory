/*
 * Wave 40 Part 2 Exp B — Exact Reversible Riemannian MALA Kernel for Direct Non-Abelian
 * ape2(1/4) Score-Covariance Ratio C_lift^{score}(V) AND Green-Kubo Resolvent C_lift^{exact}(V)
 * on the 4^4 -> 2^4 Pinned Fine Fiber (Route B Wave 22 Thm W22-2A Eq. 2.4 Handoff!)
 *
 * Supports BOTH:
 *   pin_mode = 0: Polar-projected canonical ape2(1/4): Phi_{ec}(U) = M_{ec}(U) / |M_{ec}(U)|
 *   pin_mode = 1: Linear normalized canonical ape2(1/4): Phi_{ec}(U) = 0.4 P_0 + 0.1 sum_{p=1}^6 P_p
 *                 (exact Route B Wave 22 Thm W22-2A Eq. 2.1 smooth map, ZERO polar singularity!)
 *
 * Groups: grp = 0 SU(2) (S^3, score dim = 192), grp = 1 U(1) (S^1, score dim = 64).
 *
 * At every measurement step, records:
 *   - Full coarse score vector Phi^top(U; V) (192 doubles for SU(2), 64 doubles for U(1)):
 *       (Phi^top)_{ec, a} = Im_a(V_{ec}^{-1} Phi_{ec}(U))  [right-trivialized tangent at V]
 *   - Fine fiber observables obs[0..6] = (O_plq, O_pin, O_unpin, P_0..P_3) and exact |nabla O|^2.
 * Also exports the fixed coarse configuration V (4*EC doubles for SU(2), EC doubles for U(1))
 * so Python constructs the exact coarse horizontal projector P_{H_V} = I - d_V (d_V^* d_V)^+ d_V^*!
 *
 * Compiles cleanly with: clang -O3 -Wall -Wextra -Werror -shared -fPIC
 */

#include <math.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846264338327950288
#endif

#define LF 4
#define NF 256
#define EF 1024
#define LC 2
#define NC 16
#define EC 64
#define W_ST 0.25
#define INV_NORM_LIN 0.4 /* 1 / (1 + 6 * 0.25) = 1 / 2.5 = 0.4 */

/* ---------- PRNG ---------- */
typedef struct { uint64_t s[4]; int has_spare; double spare; } rng_t;

static inline uint64_t splitmix64(uint64_t *x) {
    uint64_t z = (*x += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}
static inline void rng_seed(rng_t *r, uint64_t seed) {
    uint64_t x = seed + 0x9e3779b97f4a7c15ULL;
    for (int i = 0; i < 4; i++) r->s[i] = splitmix64(&x);
    r->has_spare = 0; r->spare = 0.0;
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
static inline double rng_normal(rng_t *r) {
    if (r->has_spare) { r->has_spare = 0; return r->spare; }
    double u1, u2;
    do { u1 = rng_uniform(r); } while (u1 <= 1e-300);
    u2 = rng_uniform(r);
    double mag = sqrt(-2.0 * log(u1)), ang = 2.0 * M_PI * u2;
    r->spare = mag * sin(ang); r->has_spare = 1;
    return mag * cos(ang);
}

/* ---------- Group Primitives ---------- */
typedef struct { double w, x, y, z; } quat_t;

static inline quat_t q_mul(quat_t a, quat_t b) {
    quat_t r = {
        a.w*b.w - a.x*b.x - a.y*b.y - a.z*b.z,
        a.w*b.x + a.x*b.w + a.y*b.z - a.z*b.y,
        a.w*b.y - a.x*b.z + a.y*b.w + a.z*b.x,
        a.w*b.z + a.x*b.y - a.y*b.x + a.z*b.w
    };
    return r;
}
static inline quat_t q_conj(quat_t a) { quat_t r = { a.w, -a.x, -a.y, -a.z }; return r; }
static inline quat_t q_norm(quat_t a) {
    double n = sqrt(a.w*a.w + a.x*a.x + a.y*a.y + a.z*a.z);
    if (n > 0.0) { double inv = 1.0 / n; a.w *= inv; a.x *= inv; a.y *= inv; a.z *= inv; }
    else { a.w = 1.0; a.x = a.y = a.z = 0.0; }
    return a;
}
static inline quat_t q_exp_s3(double vx, double vy, double vz) {
    double r2 = vx*vx + vy*vy + vz*vz, r = sqrt(r2);
    double c = cos(r);
    double sinc = (r > 1e-8) ? (sin(r) / r) : (1.0 - r2 / 6.0 + (r2 * r2) / 120.0);
    quat_t q = { c, sinc * vx, sinc * vy, sinc * vz };
    return q;
}
static inline double wrap_pi(double a) {
    a = fmod(a + M_PI, 2.0 * M_PI);
    if (a < 0.0) a += 2.0 * M_PI;
    return a - M_PI;
}

/* ---------- 4^4 Fine & 2^4 Coarse Indexing ---------- */
static inline int f_site(int t, int x, int y, int z) {
    return (((t & 3) * 4 + (x & 3)) * 4 + (y & 3)) * 4 + (z & 3);
}
static inline int f_shift(int s, int dir, int delta) {
    int c[4] = { (s >> 6) & 3, (s >> 4) & 3, (s >> 2) & 3, s & 3 };
    c[dir] = (c[dir] + delta + 4) & 3;
    return f_site(c[0], c[1], c[2], c[3]);
}

typedef struct {
    int len;
    double w;
    int links[4];
    int signs[4];
} ape_path_t;

typedef struct {
    ape_path_t paths[EC][7];
    int link_is_pinned[EF];
} ape_geom_t;

static void ape_geom_init(ape_geom_t *G) {
    memset(G->link_is_pinned, 0, sizeof(G->link_is_pinned));
    for (int cs = 0; cs < NC; cs++) {
        int cx[4] = { (cs >> 3) & 1, (cs >> 2) & 1, (cs >> 1) & 1, cs & 1 };
        int x0 = f_site(2 * cx[0], 2 * cx[1], 2 * cx[2], 2 * cx[3]);
        for (int mu = 0; mu < 4; mu++) {
            int ec = 4 * cs + mu;
            int x1 = f_shift(x0, mu, +1);
            int x2 = f_shift(x1, mu, +1);

            ape_path_t *p0 = &G->paths[ec][0];
            p0->len = 2; p0->w = 1.0;
            p0->links[0] = 4 * x0 + mu; p0->signs[0] = +1;
            p0->links[1] = 4 * x1 + mu; p0->signs[1] = +1;

            int pidx = 1;
            for (int nu = 0; nu < 4; nu++) {
                if (nu == mu) continue;
                int x0p = f_shift(x0, nu, +1), x1p = f_shift(x1, nu, +1);
                ape_path_t *pp = &G->paths[ec][pidx++];
                pp->len = 4; pp->w = W_ST;
                pp->links[0] = 4 * x0 + nu;  pp->signs[0] = +1;
                pp->links[1] = 4 * x0p + mu; pp->signs[1] = +1;
                pp->links[2] = 4 * x1p + mu; pp->signs[2] = +1;
                pp->links[3] = 4 * x2 + nu;  pp->signs[3] = -1;

                int x0m = f_shift(x0, nu, -1), x1m = f_shift(x1, nu, -1), x2m = f_shift(x2, nu, -1);
                ape_path_t *pm = &G->paths[ec][pidx++];
                pm->len = 4; pm->w = W_ST;
                pm->links[0] = 4 * x0m + nu; pm->signs[0] = -1;
                pm->links[1] = 4 * x0m + mu; pm->signs[1] = +1;
                pm->links[2] = 4 * x1m + mu; pm->signs[2] = +1;
                pm->links[3] = 4 * x2m + nu; pm->signs[3] = +1;
            }
            for (int p = 0; p < 7; p++)
                for (int k = 0; k < G->paths[ec][p].len; k++)
                    G->link_is_pinned[G->paths[ec][p].links[k]] = 1;
        }
    }
}

/* ---------- Exact Total Action, Gradient & Optional Coarse Score Phi^top ---------- */
static double su2_fiber_F_grad_score(
    const ape_geom_t *AG, const quat_t *U, const quat_t *Uc,
    double b, double kappa, int pin_mode,
    double *g_out, double *score_out, double *pin_align_out
) {
    if (g_out) memset(g_out, 0, (size_t)(3 * EF) * sizeof(double));
    double F = 0.0;

    if (b != 0.0) {
        for (int s = 0; s < NF; s++) {
            for (int mu = 0; mu < 4; mu++) {
                int e1 = 4 * s + mu, sp_mu = f_shift(s, mu, +1);
                for (int nu = mu + 1; nu < 4; nu++) {
                    int e2 = 4 * sp_mu + nu, sp_nu = f_shift(s, nu, +1);
                    int e3 = 4 * sp_nu + mu, e4 = 4 * s + nu;
                    quat_t u1 = U[e1], u2 = U[e2], u3 = U[e3], u4 = U[e4];
                    quat_t u12 = q_mul(u1, u2), u34i = q_mul(q_conj(u3), q_conj(u4));
                    F += b * q_mul(u12, u34i).w;
                    if (g_out) {
                        quat_t p1 = q_mul(q_mul(u2, u34i), u1);
                        quat_t p2 = q_mul(q_mul(u34i, u1), u2);
                        quat_t u12i = q_conj(u12);
                        quat_t p3 = q_mul(q_mul(u12i, u4), u3);
                        quat_t p4 = q_mul(q_mul(u3, u12i), u4);
                        g_out[3*e1+0] -= b * p1.x; g_out[3*e1+1] -= b * p1.y; g_out[3*e1+2] -= b * p1.z;
                        g_out[3*e2+0] -= b * p2.x; g_out[3*e2+1] -= b * p2.y; g_out[3*e2+2] -= b * p2.z;
                        g_out[3*e3+0] -= b * p3.x; g_out[3*e3+1] -= b * p3.y; g_out[3*e3+2] -= b * p3.z;
                        g_out[3*e4+0] -= b * p4.x; g_out[3*e4+1] -= b * p4.y; g_out[3*e4+2] -= b * p4.z;
                    }
                }
            }
        }
    }

    double pin_sum = 0.0;
    for (int ec = 0; ec < EC; ec++) {
        quat_t M = {0.0, 0.0, 0.0, 0.0};
        for (int p = 0; p < 7; p++) {
            const ape_path_t *ap = &AG->paths[ec][p];
            quat_t acc = {1.0, 0.0, 0.0, 0.0};
            for (int k = 0; k < ap->len; k++) {
                quat_t uk = U[ap->links[k]];
                if (ap->signs[k] < 0) uk = q_conj(uk);
                acc = q_mul(acc, uk);
            }
            M.w += ap->w * acc.w; M.x += ap->w * acc.x;
            M.y += ap->w * acc.y; M.z += ap->w * acc.z;
        }
        quat_t V = Uc[ec];
        quat_t Phi;
        quat_t G = {0.0, 0.0, 0.0, 0.0};
        if (pin_mode == 0) {
            double normM = sqrt(M.w*M.w + M.x*M.x + M.y*M.y + M.z*M.z);
            if (normM < 1e-12) {
                if (score_out) { score_out[3*ec+0] = score_out[3*ec+1] = score_out[3*ec+2] = 0.0; }
                continue;
            }
            double invN = 1.0 / normM;
            Phi.w = M.w * invN; Phi.x = M.x * invN; Phi.y = M.y * invN; Phi.z = M.z * invN;
            double dotBV = Phi.w*V.w + Phi.x*V.x + Phi.y*V.y + Phi.z*V.z;
            pin_sum += dotBV;
            F += kappa * dotBV;
            if (g_out && kappa != 0.0) {
                double fac = kappa * invN;
                G.w = fac * (V.w - dotBV * Phi.w);
                G.x = fac * (V.x - dotBV * Phi.x);
                G.y = fac * (V.y - dotBV * Phi.y);
                G.z = fac * (V.z - dotBV * Phi.z);
            }
        } else {
            /* Linear normalized ape2(1/4): Phi = 0.4 * M = 0.4 P_0 + 0.1 sum P_p */
            Phi.w = INV_NORM_LIN * M.w; Phi.x = INV_NORM_LIN * M.x;
            Phi.y = INV_NORM_LIN * M.y; Phi.z = INV_NORM_LIN * M.z;
            double dotPV = Phi.w*V.w + Phi.x*V.x + Phi.y*V.y + Phi.z*V.z;
            pin_sum += dotPV;
            F += kappa * dotPV;
            if (g_out && kappa != 0.0) {
                double fac = kappa * INV_NORM_LIN;
                G.w = fac * V.w; G.x = fac * V.x; G.y = fac * V.y; G.z = fac * V.z;
            }
        }

        if (score_out) {
            /* Exact right-trivialized coarse score: Im(V_{ec}^{-1} Phi_{ec}(U)) */
            quat_t sc = q_mul(q_conj(V), Phi);
            score_out[3*ec + 0] = sc.x;
            score_out[3*ec + 1] = sc.y;
            score_out[3*ec + 2] = sc.z;
        }

        if (g_out && kappa != 0.0) {
            quat_t Gi = q_conj(G);
            for (int p = 0; p < 7; p++) {
                const ape_path_t *ap = &AG->paths[ec][p];
                quat_t pref[5], suff[5];
                pref[0].w = 1.0; pref[0].x = pref[0].y = pref[0].z = 0.0;
                for (int k = 0; k < ap->len; k++) {
                    quat_t uk = U[ap->links[k]];
                    if (ap->signs[k] < 0) uk = q_conj(uk);
                    pref[k + 1] = q_mul(pref[k], uk);
                }
                suff[ap->len].w = 1.0; suff[ap->len].x = suff[ap->len].y = suff[ap->len].z = 0.0;
                for (int k = ap->len - 1; k >= 0; k--) {
                    quat_t uk = U[ap->links[k]];
                    if (ap->signs[k] < 0) uk = q_conj(uk);
                    suff[k] = q_mul(uk, suff[k + 1]);
                }
                for (int k = 0; k < ap->len; k++) {
                    int e = ap->links[k];
                    quat_t W_e;
                    if (ap->signs[k] > 0) W_e = q_mul(q_mul(suff[k + 1], Gi), pref[k]);
                    else                  W_e = q_mul(q_mul(q_conj(pref[k]), G), q_conj(suff[k + 1]));
                    quat_t prod = q_mul(W_e, U[e]);
                    g_out[3*e+0] -= ap->w * prod.x;
                    g_out[3*e+1] -= ap->w * prod.y;
                    g_out[3*e+2] -= ap->w * prod.z;
                }
            }
        }
    }
    if (pin_align_out) *pin_align_out = pin_sum / (double)EC;
    return F;
}

static double u1_fiber_F_grad_score(
    const ape_geom_t *AG, const double *U, const double *Uc,
    double b, double kappa, int pin_mode,
    double *g_out, double *score_out, double *pin_align_out
) {
    if (g_out) memset(g_out, 0, (size_t)EF * sizeof(double));
    double F = 0.0;
    if (b != 0.0) {
        for (int s = 0; s < NF; s++) {
            for (int mu = 0; mu < 4; mu++) {
                int e1 = 4 * s + mu, sp_mu = f_shift(s, mu, +1);
                for (int nu = mu + 1; nu < 4; nu++) {
                    int e2 = 4 * sp_mu + nu, sp_nu = f_shift(s, nu, +1);
                    int e3 = 4 * sp_nu + mu, e4 = 4 * s + nu;
                    double tp = U[e1] + U[e2] - U[e3] - U[e4];
                    F += b * cos(tp);
                    if (g_out) {
                        double ds = b * sin(tp);
                        g_out[e1] -= ds; g_out[e2] -= ds; g_out[e3] += ds; g_out[e4] += ds;
                    }
                }
            }
        }
    }
    double pin_sum = 0.0;
    for (int ec = 0; ec < EC; ec++) {
        double Mx = 0.0, My = 0.0, thP[7];
        for (int p = 0; p < 7; p++) {
            const ape_path_t *ap = &AG->paths[ec][p];
            double ang = 0.0;
            for (int k = 0; k < ap->len; k++) ang += (double)ap->signs[k] * U[ap->links[k]];
            thP[p] = ang;
            Mx += ap->w * cos(ang);
            My += ap->w * sin(ang);
        }
        double Vx = cos(Uc[ec]), Vy = sin(Uc[ec]);
        double Phix = 0.0, Phiy = 0.0, Gx = 0.0, Gy = 0.0;
        if (pin_mode == 0) {
            double normM = sqrt(Mx * Mx + My * My);
            if (normM < 1e-12) {
                if (score_out) score_out[ec] = 0.0;
                continue;
            }
            double invN = 1.0 / normM;
            Phix = Mx * invN; Phiy = My * invN;
            double dotBV = Phix * Vx + Phiy * Vy;
            pin_sum += dotBV;
            F += kappa * dotBV;
            if (g_out && kappa != 0.0) {
                double fac = kappa * invN;
                Gx = fac * (Vx - dotBV * Phix);
                Gy = fac * (Vy - dotBV * Phiy);
            }
        } else {
            Phix = INV_NORM_LIN * Mx; Phiy = INV_NORM_LIN * My;
            double dotPV = Phix * Vx + Phiy * Vy;
            pin_sum += dotPV;
            F += kappa * dotPV;
            if (g_out && kappa != 0.0) {
                Gx = kappa * INV_NORM_LIN * Vx;
                Gy = kappa * INV_NORM_LIN * Vy;
            }
        }
        if (score_out) {
            /* Im(e^{-i V} * Phi) = cos(V) * Phiy - sin(V) * Phix */
            score_out[ec] = Vx * Phiy - Vy * Phix;
        }
        if (g_out && kappa != 0.0) {
            for (int p = 0; p < 7; p++) {
                const ape_path_t *ap = &AG->paths[ec][p];
                double dphi = ap->w * (-Gx * sin(thP[p]) + Gy * cos(thP[p]));
                for (int k = 0; k < ap->len; k++)
                    g_out[ap->links[k]] += (double)ap->signs[k] * dphi;
            }
        }
    }
    if (pin_align_out) *pin_align_out = pin_sum / (double)EC;
    return F;
}

/* ---------- Fine-Fiber Observables & Exact |nabla O|^2 ---------- */
static void measure_fiber_obs_and_score(
    int grp, const ape_geom_t *AG, const void *U_void, const void *Uc_void, int pin_mode,
    double *g1, double *g2, double *obs, double *gn2, double *score_out
) {
    int dim = (grp == 0) ? 3 : 1;
    memset(g1, 0, (size_t)(dim * EF) * sizeof(double));
    memset(g2, 0, (size_t)(dim * EF) * sizeof(double));

    double inv_all = 1.0 / (6.0 * (double)NF);
    int n_unp = 0;
    for (int s = 0; s < NF; s++)
        for (int mu = 0; mu < 4; mu++) {
            int e1 = 4*s+mu, sp_mu = f_shift(s, mu, +1);
            for (int nu = mu + 1; nu < 4; nu++) {
                int e2 = 4*sp_mu+nu, sp_nu = f_shift(s, nu, +1);
                int e3 = 4*sp_nu+mu, e4 = 4*s+nu;
                if ((4 - AG->link_is_pinned[e1] - AG->link_is_pinned[e2]
                       - AG->link_is_pinned[e3] - AG->link_is_pinned[e4]) >= 2) n_unp++;
            }
        }
    double inv_unp = 1.0 / (double)n_unp;
    double sum_plq = 0.0, sum_unp = 0.0;

    if (grp == 0) {
        const quat_t *U = (const quat_t *)U_void, *Uc = (const quat_t *)Uc_void;
        for (int s = 0; s < NF; s++) {
            for (int mu = 0; mu < 4; mu++) {
                int e1 = 4*s+mu, sp_mu = f_shift(s, mu, +1);
                for (int nu = mu + 1; nu < 4; nu++) {
                    int e2 = 4*sp_mu+nu, sp_nu = f_shift(s, nu, +1);
                    int e3 = 4*sp_nu+mu, e4 = 4*s+nu;
                    int is_u = ((4 - AG->link_is_pinned[e1] - AG->link_is_pinned[e2]
                                    - AG->link_is_pinned[e3] - AG->link_is_pinned[e4]) >= 2) ? 1 : 0;
                    quat_t u1 = U[e1], u2 = U[e2], u3 = U[e3], u4 = U[e4];
                    quat_t u12 = q_mul(u1, u2), u34i = q_mul(q_conj(u3), q_conj(u4));
                    double w = q_mul(u12, u34i).w;
                    sum_plq += w;
                    if (is_u) sum_unp += w;
                    quat_t p1 = q_mul(q_mul(u2, u34i), u1);
                    quat_t p2 = q_mul(q_mul(u34i, u1), u2);
                    quat_t u12i = q_conj(u12);
                    quat_t p3 = q_mul(q_mul(u12i, u4), u3);
                    quat_t p4 = q_mul(q_mul(u3, u12i), u4);
                    g1[3*e1+0] -= inv_all*p1.x; g1[3*e1+1] -= inv_all*p1.y; g1[3*e1+2] -= inv_all*p1.z;
                    g1[3*e2+0] -= inv_all*p2.x; g1[3*e2+1] -= inv_all*p2.y; g1[3*e2+2] -= inv_all*p2.z;
                    g1[3*e3+0] -= inv_all*p3.x; g1[3*e3+1] -= inv_all*p3.y; g1[3*e3+2] -= inv_all*p3.z;
                    g1[3*e4+0] -= inv_all*p4.x; g1[3*e4+1] -= inv_all*p4.y; g1[3*e4+2] -= inv_all*p4.z;
                    if (is_u) {
                        g2[3*e1+0] -= inv_unp*p1.x; g2[3*e1+1] -= inv_unp*p1.y; g2[3*e1+2] -= inv_unp*p1.z;
                        g2[3*e2+0] -= inv_unp*p2.x; g2[3*e2+1] -= inv_unp*p2.y; g2[3*e2+2] -= inv_unp*p2.z;
                        g2[3*e3+0] -= inv_unp*p3.x; g2[3*e3+1] -= inv_unp*p3.y; g2[3*e3+2] -= inv_unp*p3.z;
                        g2[3*e4+0] -= inv_unp*p4.x; g2[3*e4+1] -= inv_unp*p4.y; g2[3*e4+2] -= inv_unp*p4.z;
                    }
                }
            }
        }
        double gp1 = 0.0, gp2 = 0.0;
        for (int i = 0; i < 3 * EF; i++) { gp1 += g1[i]*g1[i]; gp2 += g2[i]*g2[i]; }
        double pin_al = 0.0;
        (void)su2_fiber_F_grad_score(AG, U, Uc, 0.0, 1.0 / (double)EC, pin_mode, g1, score_out, &pin_al);
        double gpin = 0.0;
        for (int i = 0; i < 3 * EF; i++) gpin += g1[i]*g1[i];

        double gP_sum = 0.0, inv64 = 1.0 / 64.0;
        for (int axis = 0; axis < 4; axis++) {
            double psum = 0.0, gsum = 0.0;
            for (int a = 0; a < 4; a++) for (int c = 0; c < 4; c++) for (int d = 0; d < 4; d++) {
                int s0 = (axis == 0) ? f_site(0, a, c, d) : (axis == 1) ? f_site(a, 0, c, d)
                       : (axis == 2) ? f_site(a, c, 0, d) : f_site(a, c, d, 0);
                quat_t prod = {1.0, 0.0, 0.0, 0.0}; int cur = s0;
                for (int k = 0; k < 4; k++) { prod = q_mul(prod, U[4*cur+axis]); cur = f_shift(cur, axis, +1); }
                double w = fmax(-1.0, fmin(1.0, prod.w));
                psum += w; gsum += 4.0 * (1.0 - w * w);
            }
            obs[3 + axis] = psum * inv64;
            gP_sum += gsum * inv64 * inv64;
        }
        obs[0] = sum_plq * inv_all; obs[1] = pin_al; obs[2] = sum_unp * inv_unp;
        gn2[0] = gp1; gn2[1] = gpin; gn2[2] = gp2; gn2[3] = gP_sum / 4.0;
    } else {
        const double *U = (const double *)U_void, *Uc = (const double *)Uc_void;
        for (int s = 0; s < NF; s++) {
            for (int mu = 0; mu < 4; mu++) {
                int e1 = 4*s+mu, sp_mu = f_shift(s, mu, +1);
                for (int nu = mu + 1; nu < 4; nu++) {
                    int e2 = 4*sp_mu+nu, sp_nu = f_shift(s, nu, +1);
                    int e3 = 4*sp_nu+mu, e4 = 4*s+nu;
                    int is_u = ((4 - AG->link_is_pinned[e1] - AG->link_is_pinned[e2]
                                    - AG->link_is_pinned[e3] - AG->link_is_pinned[e4]) >= 2) ? 1 : 0;
                    double tp = U[e1] + U[e2] - U[e3] - U[e4];
                    double ct = cos(tp), st = sin(tp);
                    sum_plq += ct; if (is_u) sum_unp += ct;
                    double d1 = inv_all * st;
                    g1[e1] -= d1; g1[e2] -= d1; g1[e3] += d1; g1[e4] += d1;
                    if (is_u) {
                        double d2 = inv_unp * st;
                        g2[e1] -= d2; g2[e2] -= d2; g2[e3] += d2; g2[e4] += d2;
                    }
                }
            }
        }
        double gp1 = 0.0, gp2 = 0.0;
        for (int i = 0; i < EF; i++) { gp1 += g1[i]*g1[i]; gp2 += g2[i]*g2[i]; }
        double pin_al = 0.0;
        (void)u1_fiber_F_grad_score(AG, U, Uc, 0.0, 1.0 / (double)EC, pin_mode, g1, score_out, &pin_al);
        double gpin = 0.0;
        for (int i = 0; i < EF; i++) gpin += g1[i]*g1[i];

        double gP_sum = 0.0, inv64 = 1.0 / 64.0;
        for (int axis = 0; axis < 4; axis++) {
            double psum = 0.0, gsum = 0.0;
            for (int a = 0; a < 4; a++) for (int c = 0; c < 4; c++) for (int d = 0; d < 4; d++) {
                int s0 = (axis == 0) ? f_site(0, a, c, d) : (axis == 1) ? f_site(a, 0, c, d)
                       : (axis == 2) ? f_site(a, c, 0, d) : f_site(a, c, d, 0);
                double ang = 0.0; int cur = s0;
                for (int k = 0; k < 4; k++) { ang += U[4*cur+axis]; cur = f_shift(cur, axis, +1); }
                psum += cos(ang); gsum += 4.0 * sin(ang) * sin(ang);
            }
            obs[3 + axis] = psum * inv64;
            gP_sum += gsum * inv64 * inv64;
        }
        obs[0] = sum_plq * inv_all; obs[1] = pin_al; obs[2] = sum_unp * inv_unp;
        gn2[0] = gp1; gn2[1] = gpin; gn2[2] = gp2; gn2[3] = gP_sum / 4.0;
    }
}

/* ---------- Exact Fiber MALA Step ---------- */
static int fiber_mala_step(
    int grp, const ape_geom_t *AG, void *U_void, void *Up_void, const void *Uc_void,
    double *F_cur, double *g_cur, double *g_prop, double *v_buf,
    double b, double kappa, int pin_mode, double h, rng_t *rng
) {
    double sq2h = sqrt(2.0 * h);
    int out_ball = 0;
    if (grp == 0) {
        quat_t *U = (quat_t *)U_void, *Up = (quat_t *)Up_void;
        for (int e = 0; e < EF; e++) {
            double vx = h*g_cur[3*e+0] + sq2h*rng_normal(rng);
            double vy = h*g_cur[3*e+1] + sq2h*rng_normal(rng);
            double vz = h*g_cur[3*e+2] + sq2h*rng_normal(rng);
            if (vx*vx + vy*vy + vz*vz >= M_PI*M_PI) out_ball = 1;
            v_buf[3*e+0] = vx; v_buf[3*e+1] = vy; v_buf[3*e+2] = vz;
            Up[e] = q_norm(q_mul(U[e], q_exp_s3(vx, vy, vz)));
        }
        if (out_ball) return 0;
        double F_new = su2_fiber_F_grad_score(AG, Up, (const quat_t *)Uc_void, b, kappa, pin_mode, g_prop, NULL, NULL);
        double dot_vg = 0.0, dg2 = 0.0;
        for (int i = 0; i < 3 * EF; i++) {
            double g0 = g_cur[i], g1 = g_prop[i];
            dot_vg += v_buf[i] * (g0 + g1);
            dg2 += g1*g1 - g0*g0;
        }
        double la = (F_new - *F_cur) - 0.5*dot_vg - 0.25*h*dg2;
        if (la >= 0.0 || log(rng_uniform(rng) + 1e-300) < la) {
            memcpy(U, Up, EF * sizeof(quat_t));
            memcpy(g_cur, g_prop, 3 * EF * sizeof(double));
            *F_cur = F_new;
            return 1;
        }
        return 0;
    } else {
        double *U = (double *)U_void, *Up = (double *)Up_void;
        for (int e = 0; e < EF; e++) {
            double v = h*g_cur[e] + sq2h*rng_normal(rng);
            if (fabs(v) >= M_PI) out_ball = 1;
            v_buf[e] = v; Up[e] = wrap_pi(U[e] + v);
        }
        if (out_ball) return 0;
        double F_new = u1_fiber_F_grad_score(AG, Up, (const double *)Uc_void, b, kappa, pin_mode, g_prop, NULL, NULL);
        double dot_vg = 0.0, dg2 = 0.0;
        for (int e = 0; e < EF; e++) {
            double g0 = g_cur[e], g1 = g_prop[e];
            dot_vg += v_buf[e] * (g0 + g1);
            dg2 += g1*g1 - g0*g0;
        }
        double la = (F_new - *F_cur) - 0.5*dot_vg - 0.25*h*dg2;
        if (la >= 0.0 || log(rng_uniform(rng) + 1e-300) < la) {
            memcpy(U, Up, EF * sizeof(double));
            memcpy(g_cur, g_prop, EF * sizeof(double));
            *F_cur = F_new;
            return 1;
        }
        return 0;
    }
}

/* Generate coarse V on 2^4 (deterministic from coarse_seed!) AND starting fine U:
 *   coarse_mode = 0: FLAT V = I
 *   coarse_mode = 1: THERM V (thermalize 4^4 bare Wilson with 180 Metropolis sweeps -> ape2(1/4) block!)
 */
static void generate_coarse_V(
    int grp, const ape_geom_t *AG, int coarse_mode, double b, uint64_t coarse_seed,
    void *U_init_void, void *Uc_out_void
) {
    rng_t rng; rng_seed(&rng, coarse_seed);
    if (grp == 0) {
        quat_t *U = (quat_t *)U_init_void, *Uc = (quat_t *)Uc_out_void;
        for (int e = 0; e < EF; e++) { U[e].w = 1.0; U[e].x = U[e].y = U[e].z = 0.0; }
        for (int e = 0; e < EC; e++) { Uc[e].w = 1.0; Uc[e].x = Uc[e].y = Uc[e].z = 0.0; }
        if (coarse_mode == 1) {
            double eps = 1.2 / sqrt(1.0 + b);
            for (int sw = 0; sw < 180; sw++) {
                for (int s = 0; s < NF; s++) {
                    for (int mu = 0; mu < 4; mu++) {
                        int e = 4*s+mu, sp_mu = f_shift(s, mu, +1);
                        quat_t st = {0,0,0,0};
                        for (int nu = 0; nu < 4; nu++) {
                            if (nu == mu) continue;
                            int sp_nu = f_shift(s, nu, +1);
                            quat_t f = q_mul(q_mul(U[4*sp_mu+nu], q_conj(U[4*sp_nu+mu])), q_conj(U[4*s+nu]));
                            int sm_nu = f_shift(s, nu, -1), sm_nu_pmu = f_shift(sm_nu, mu, +1);
                            quat_t bk = q_mul(q_mul(q_conj(U[4*sm_nu_pmu+nu]), q_conj(U[4*sm_nu+mu])), U[4*sm_nu+nu]);
                            st.w += f.w + bk.w; st.x += f.x + bk.x; st.y += f.y + bk.y; st.z += f.z + bk.z;
                        }
                        quat_t u0 = U[e]; double f0 = b * q_mul(u0, st).w;
                        for (int hit = 0; hit < 3; hit++) {
                            quat_t u1 = q_norm(q_mul(u0, q_exp_s3(eps*rng_normal(&rng), eps*rng_normal(&rng), eps*rng_normal(&rng))));
                            double f1 = b * q_mul(u1, st).w;
                            if (f1 >= f0 || log(rng_uniform(&rng) + 1e-300) < f1 - f0) { u0 = u1; f0 = f1; }
                        }
                        U[e] = u0;
                    }
                }
            }
            for (int ec = 0; ec < EC; ec++) {
                quat_t M = {0,0,0,0};
                for (int p = 0; p < 7; p++) {
                    const ape_path_t *ap = &AG->paths[ec][p];
                    quat_t acc = {1,0,0,0};
                    for (int k = 0; k < ap->len; k++) {
                        quat_t uk = U[ap->links[k]];
                        if (ap->signs[k] < 0) uk = q_conj(uk);
                        acc = q_mul(acc, uk);
                    }
                    M.w += ap->w*acc.w; M.x += ap->w*acc.x; M.y += ap->w*acc.y; M.z += ap->w*acc.z;
                }
                Uc[ec] = q_norm(M);
            }
        }
    } else {
        double *U = (double *)U_init_void, *Uc = (double *)Uc_out_void;
        memset(U, 0, EF * sizeof(double));
        memset(Uc, 0, EC * sizeof(double));
        if (coarse_mode == 1) {
            double eps = 1.5 / sqrt(1.0 + b);
            for (int sw = 0; sw < 180; sw++) {
                for (int s = 0; s < NF; s++) {
                    for (int mu = 0; mu < 4; mu++) {
                        int e = 4*s+mu, sp_mu = f_shift(s, mu, +1);
                        double u0 = U[e], f0 = 0.0;
                        for (int nu = 0; nu < 4; nu++) {
                            if (nu == mu) continue;
                            int sp_nu = f_shift(s, nu, +1);
                            f0 += b * cos(u0 + U[4*sp_mu+nu] - U[4*sp_nu+mu] - U[4*s+nu]);
                            int sm_nu = f_shift(s, nu, -1), sm_nu_pmu = f_shift(sm_nu, mu, +1);
                            f0 += b * cos(U[4*sm_nu+mu] + U[4*sm_nu_pmu+nu] - u0 - U[4*sm_nu+nu]);
                        }
                        for (int hit = 0; hit < 3; hit++) {
                            double u1 = wrap_pi(u0 + eps * rng_normal(&rng)), f1 = 0.0;
                            for (int nu = 0; nu < 4; nu++) {
                                if (nu == mu) continue;
                                int sp_nu = f_shift(s, nu, +1);
                                f1 += b * cos(u1 + U[4*sp_mu+nu] - U[4*sp_nu+mu] - U[4*s+nu]);
                                int sm_nu = f_shift(s, nu, -1), sm_nu_pmu = f_shift(sm_nu, mu, +1);
                                f1 += b * cos(U[4*sm_nu+mu] + U[4*sm_nu_pmu+nu] - u1 - U[4*sm_nu+nu]);
                            }
                            if (f1 >= f0 || log(rng_uniform(&rng) + 1e-300) < f1 - f0) { u0 = u1; f0 = f1; }
                        }
                        U[e] = u0;
                    }
                }
            }
            for (int ec = 0; ec < EC; ec++) {
                double Mx = 0.0, My = 0.0;
                for (int p = 0; p < 7; p++) {
                    const ape_path_t *ap = &AG->paths[ec][p];
                    double ang = 0.0;
                    for (int k = 0; k < ap->len; k++) ang += (double)ap->signs[k] * U[ap->links[k]];
                    Mx += ap->w * cos(ang); My += ap->w * sin(ang);
                }
                Uc[ec] = atan2(My, Mx);
            }
        }
    }
}

/* ---------- Exported Self-Test ST1B ----------
 * Checks FD gradients of F (both pin_mode=0 polar AND pin_mode=1 linear, both SU(2) and U(1))
 * AND checks exact FD derivative of <V(t), Phi(U)> == Phi^top(U; V) for BOTH polar & linear!
 * out[0..3] = SU2_pol_F, SU2_lin_F, U1_pol_F, U1_lin_F
 * out[4..7] = SU2_pol_score, SU2_lin_score, U1_pol_score, U1_lin_score
 */
void wave40_score_st1(double *out) {
    ape_geom_t AG; ape_geom_init(&AG);
    rng_t rng; rng_seed(&rng, 404041ULL);
    double eps = 1e-5;

    /* SU(2) random U, Uc */
    quat_t U[EF], Uc[EC];
    for (int e = 0; e < EF; e++) U[e] = q_norm(q_exp_s3(0.35*rng_normal(&rng), 0.35*rng_normal(&rng), 0.35*rng_normal(&rng)));
    for (int e = 0; e < EC; e++) Uc[e] = q_norm(q_exp_s3(0.45*rng_normal(&rng), 0.45*rng_normal(&rng), 0.45*rng_normal(&rng)));
    double g[3 * EF], sc[3 * EC];

    for (int pm = 0; pm < 2; pm++) {
        (void)su2_fiber_F_grad_score(&AG, U, Uc, 2.30, 5.75, pm, g, sc, NULL);
        double maxF = 0.0, maxSc = 0.0;
        for (int idx = 0; idx < 24; idx++) {
            int e = (idx * 37) % EF;
            quat_t orig = U[e];
            for (int c = 0; c < 3; c++) {
                double vx = (c==0)?eps:0.0, vy = (c==1)?eps:0.0, vz = (c==2)?eps:0.0;
                U[e] = q_norm(q_mul(orig, q_exp_s3(vx, vy, vz)));
                double Fp = su2_fiber_F_grad_score(&AG, U, Uc, 2.30, 5.75, pm, NULL, NULL, NULL);
                U[e] = q_norm(q_mul(orig, q_exp_s3(-vx, -vy, -vz)));
                double Fm = su2_fiber_F_grad_score(&AG, U, Uc, 2.30, 5.75, pm, NULL, NULL, NULL);
                U[e] = orig;
                double err = fabs((Fp - Fm) / (2.0 * eps) - g[3*e + c]);
                if (err > maxF) maxF = err;
            }
        }
        /* Score check: d/dt sum_{ec} <V_{ec} exp(t xi), Phi_{ec}(U)> == xi . sc */
        for (int ec = 0; ec < 16; ec++) {
            quat_t origV = Uc[ec];
            for (int c = 0; c < 3; c++) {
                double vx = (c==0)?eps:0.0, vy = (c==1)?eps:0.0, vz = (c==2)?eps:0.0;
                Uc[ec] = q_norm(q_mul(origV, q_exp_s3(vx, vy, vz)));
                double Fp = su2_fiber_F_grad_score(&AG, U, Uc, 0.0, 1.0, pm, NULL, NULL, NULL);
                Uc[ec] = q_norm(q_mul(origV, q_exp_s3(-vx, -vy, -vz)));
                double Fm = su2_fiber_F_grad_score(&AG, U, Uc, 0.0, 1.0, pm, NULL, NULL, NULL);
                Uc[ec] = origV;
                double err = fabs((Fp - Fm) / (2.0 * eps) - sc[3*ec + c]);
                if (err > maxSc) maxSc = err;
            }
        }
        out[pm] = maxF;
        out[4 + pm] = maxSc;
    }

    /* U(1) random U, Uc */
    double U1[EF], Uc1[EC], g1[EF], sc1[EC];
    for (int e = 0; e < EF; e++) U1[e] = wrap_pi(0.4 * rng_normal(&rng));
    for (int e = 0; e < EC; e++) Uc1[e] = wrap_pi(0.5 * rng_normal(&rng));

    for (int pm = 0; pm < 2; pm++) {
        (void)u1_fiber_F_grad_score(&AG, U1, Uc1, 2.30, 5.75, pm, g1, sc1, NULL);
        double maxF = 0.0, maxSc = 0.0;
        for (int idx = 0; idx < 24; idx++) {
            int e = (idx * 37) % EF;
            double orig = U1[e];
            U1[e] = wrap_pi(orig + eps);
            double Fp = u1_fiber_F_grad_score(&AG, U1, Uc1, 2.30, 5.75, pm, NULL, NULL, NULL);
            U1[e] = wrap_pi(orig - eps);
            double Fm = u1_fiber_F_grad_score(&AG, U1, Uc1, 2.30, 5.75, pm, NULL, NULL, NULL);
            U1[e] = orig;
            double err = fabs((Fp - Fm) / (2.0 * eps) - g1[e]);
            if (err > maxF) maxF = err;
        }
        for (int ec = 0; ec < 16; ec++) {
            double origV = Uc1[ec];
            Uc1[ec] = wrap_pi(origV + eps);
            double Fp = u1_fiber_F_grad_score(&AG, U1, Uc1, 0.0, 1.0, pm, NULL, NULL, NULL);
            Uc1[ec] = wrap_pi(origV - eps);
            double Fm = u1_fiber_F_grad_score(&AG, U1, Uc1, 0.0, 1.0, pm, NULL, NULL, NULL);
            Uc1[ec] = origV;
            double err = fabs((Fp - Fm) / (2.0 * eps) - sc1[ec]);
            if (err > maxSc) maxSc = err;
        }
        out[2 + pm] = maxF;
        out[6 + pm] = maxSc;
    }
}

/* ---------- Exported Production Fiber Chain with Full Score Vector Time Series ----------
 * Outputs:
 *   V_out     : 4*EC doubles for SU(2) [w,x,y,z per coarse link], EC doubles for U(1)
 *   score_out : n_meas * sdim doubles (sdim = 192 for SU(2), 64 for U(1))
 *   obs_out   : n_meas * 7 doubles
 *   gn2_out   : n_meas * 4 doubles
 *   meta_out  : [acc_rate, mean_pin_align]
 */
void wave40_score_run_chain(
    int grp, int coarse_mode, int pin_mode,
    double b, double kappa,
    double h, int n_burn, int steps_per_meas, int n_meas,
    uint64_t coarse_seed, uint64_t chain_seed,
    double *V_out, double *score_out, double *obs_out, double *gn2_out, double *meta_out
) {
    ape_geom_t AG; ape_geom_init(&AG);
    rng_t rng; rng_seed(&rng, chain_seed);

    int dim = (grp == 0) ? 3 : 1;
    int sdim = (grp == 0) ? (3 * EC) : EC;
    size_t elem_sz = (grp == 0) ? sizeof(quat_t) : sizeof(double);

    void *U  = malloc(EF * elem_sz);
    void *Up = malloc(EF * elem_sz);
    void *Uc = malloc(EC * elem_sz);
    generate_coarse_V(grp, &AG, coarse_mode, b, coarse_seed, U, Uc);

    /* Export fixed coarse V for exact horizontal projector P_{H_V} in Python */
    if (V_out) {
        if (grp == 0) {
            const quat_t *Vq = (const quat_t *)Uc;
            for (int ec = 0; ec < EC; ec++) {
                V_out[4*ec+0] = Vq[ec].w; V_out[4*ec+1] = Vq[ec].x;
                V_out[4*ec+2] = Vq[ec].y; V_out[4*ec+3] = Vq[ec].z;
            }
        } else {
            memcpy(V_out, Uc, EC * sizeof(double));
        }
    }

    /* Randomize initial fine U slightly around the starting fiber point so chains decorrelate fast */
    if (grp == 0) {
        quat_t *Uq = (quat_t *)U;
        for (int e = 0; e < EF; e++)
            Uq[e] = q_norm(q_mul(Uq[e], q_exp_s3(0.08*rng_normal(&rng), 0.08*rng_normal(&rng), 0.08*rng_normal(&rng))));
    } else {
        double *Ud = (double *)U;
        for (int e = 0; e < EF; e++) Ud[e] = wrap_pi(Ud[e] + 0.08 * rng_normal(&rng));
    }
    memcpy(Up, U, EF * elem_sz);

    double *g_cur  = (double *)malloc((size_t)(dim * EF) * sizeof(double));
    double *g_prop = (double *)malloc((size_t)(dim * EF) * sizeof(double));
    double *v_buf  = (double *)malloc((size_t)(dim * EF) * sizeof(double));
    double *g_tmp1 = (double *)malloc((size_t)(dim * EF) * sizeof(double));
    double *g_tmp2 = (double *)malloc((size_t)(dim * EF) * sizeof(double));

    double F_cur = (grp == 0)
        ? su2_fiber_F_grad_score(&AG, (const quat_t *)U, (const quat_t *)Uc, b, kappa, pin_mode, g_cur, NULL, NULL)
        : u1_fiber_F_grad_score(&AG, (const double *)U, (const double *)Uc, b, kappa, pin_mode, g_cur, NULL, NULL);

    for (int st = 0; st < n_burn; st++) {
        (void)fiber_mala_step(grp, &AG, U, Up, Uc, &F_cur, g_cur, g_prop, v_buf, b, kappa, pin_mode, h, &rng);
    }

    long total_steps = 0, total_acc = 0;
    double pin_sum = 0.0;
    for (int m = 0; m < n_meas; m++) {
        for (int st = 0; st < steps_per_meas; st++) {
            total_acc += fiber_mala_step(grp, &AG, U, Up, Uc, &F_cur, g_cur, g_prop, v_buf, b, kappa, pin_mode, h, &rng);
            total_steps++;
        }
        measure_fiber_obs_and_score(
            grp, &AG, U, Uc, pin_mode, g_tmp1, g_tmp2,
            obs_out + 7 * m, gn2_out + 4 * m, score_out + sdim * m
        );
        pin_sum += obs_out[7 * m + 1];
    }

    meta_out[0] = (total_steps > 0) ? ((double)total_acc / (double)total_steps) : 1.0;
    meta_out[1] = pin_sum / (double)n_meas;

    free(U); free(Up); free(Uc);
    free(g_cur); free(g_prop); free(v_buf); free(g_tmp1); free(g_tmp2);
}
