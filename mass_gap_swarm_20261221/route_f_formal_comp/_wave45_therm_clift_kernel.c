/*
 * _wave45_therm_clift_kernel.c
 *
 * Wave 45 Part 2 — Exp B: Thermalized Weak-Coupling Scaling of C_lift(V_therm; b)
 * vs 4.0000 on 4^4 -> 2^4 (b in {2.30, 4.00, 8.00, 16.00}, kappa = 2.5*b) for
 * BOTH polar ape2(1/4) (pin_mode = 0) AND str2 (pin_mode = 2), SU(2) vs U(1).
 *
 * Uses EXACT Nishimori soft-pinned marginal sampling (coarse_mode = 2):
 *   1. Draw exact equilibrium U_0 ~ mu_b on 4^4 via 250 exact HB + 2*OR sweeps.
 *   2. Compute Phi_{ec}(U_0) using exact pin_mode.
 *   3. Draw V_{ec} ~ exp(kappa * chi(V_{ec}^{-1} Phi_{ec}(U_0))) via exact 1-link HB.
 *   By Bayes' theorem, V_therm ~ nu_{b,kappa} AND U_0 ~ pi(U | V_therm) in exact equilibrium!
 *
 * Strictly inside mass_gap_swarm_20261221/route_f_formal_comp/.
 * Compile: cc -O3 -march=native -shared -fPIC -Wall -Wextra -Werror \
 *          -o _wave45_therm_clift_kernel.so _wave45_therm_clift_kernel.c -lm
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
#define INV_NORM_LIN 0.4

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
static inline double rng_u01_open(rng_t *r) {
    double u = rng_uniform(r);
    return (u < 1e-16) ? 1e-16 : ((u > 1.0 - 1e-16) ? (1.0 - 1e-16) : u);
}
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

/* Exact SU(2) Haar & KP/Creutz Heat-Bath for exp(U . K) */
static quat_t su2_sample_haar(rng_t *rng) {
    double u1, u2, s1, u3, u4, s2;
    do { u1 = 2.0*rng_uniform(rng)-1.0; u2 = 2.0*rng_uniform(rng)-1.0; s1 = u1*u1+u2*u2; } while (s1 >= 1.0 || s1 == 0.0);
    do { u3 = 2.0*rng_uniform(rng)-1.0; u4 = 2.0*rng_uniform(rng)-1.0; s2 = u3*u3+u4*u4; } while (s2 >= 1.0 || s2 == 0.0);
    double fac = sqrt((1.0 - s1) / s2);
    quat_t q = {u1, u2, u3 * fac, u4 * fac};
    return q;
}

static quat_t su2_sample_hb(rng_t *rng, quat_t K) {
    double r = sqrt(K.w*K.w + K.x*K.x + K.y*K.y + K.z*K.z);
    if (r < 1e-12) return su2_sample_haar(rng);
    quat_t Khat = {K.w/r, K.x/r, K.y/r, K.z/r};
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
    quat_t V = {x0, rad * sinth * cos(phi), rad * sinth * sin(phi), rad * costh};
    return q_norm(q_mul(V, Khat));
}

static double sample_vonmises(rng_t *rng, double kappa) {
    if (kappa < 1e-8) return 2.0 * M_PI * rng_uniform(rng) - M_PI;
    double tau = 1.0 + sqrt(1.0 + 4.0 * kappa * kappa);
    double rho = (tau - sqrt(2.0 * tau)) / (2.0 * kappa);
    double r = (1.0 + rho * rho) / (2.0 * rho);
    for (;;) {
        double u1 = rng_uniform(rng), u2 = rng_u01_open(rng), u3 = rng_uniform(rng);
        double z = cos(M_PI * u1);
        double f = (1.0 + r * z) / (r + z);
        double c = kappa * (r - f);
        if (c * (2.0 - c) - u2 > 0.0 || log(c / u2) + 1.0 - c >= 0.0) {
            if (f > 1.0) f = 1.0;
            if (f < -1.0) f = -1.0;
            double th = acos(f);
            return (u3 > 0.5) ? th : -th;
        }
    }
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
static inline int c_site(int t, int x, int y, int z) {
    return (((t & 1) * 2 + (x & 1)) * 2 + (y & 1)) * 2 + (z & 1);
}
static inline int c_shift(int s, int dir, int delta) {
    int c[4] = { (s >> 3) & 1, (s >> 2) & 1, (s >> 1) & 1, s & 1 };
    c[dir] = (c[dir] + delta + 2) & 1;
    return c_site(c[0], c[1], c[2], c[3]);
}

typedef struct {
    int len;
    double w;
    int links[4];
    int signs[4];
} ape_path_t;

typedef struct {
    ape_path_t paths[EC][7];
} ape_geom_t;

static void ape_geom_init(ape_geom_t *G) {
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
        }
    }
}

/* ---------- Exact Total Action, Gradient & Coarse Score Phi^top ----------
 * pin_mode = 0: Polar ape2(1/4) (7 paths, normalized)
 * pin_mode = 1: Linear ape2(1/4) (7 paths, 0.4 * M)
 * pin_mode = 2: Straight 2-link str2 (path 0 only, w = 1.0, already unit!)
 */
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

    int n_paths = (pin_mode == 2) ? 1 : 7;
    double pin_sum = 0.0;
    for (int ec = 0; ec < EC; ec++) {
        quat_t M = {0.0, 0.0, 0.0, 0.0};
        for (int p = 0; p < n_paths; p++) {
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
        } else if (pin_mode == 1) {
            Phi.w = INV_NORM_LIN * M.w; Phi.x = INV_NORM_LIN * M.x;
            Phi.y = INV_NORM_LIN * M.y; Phi.z = INV_NORM_LIN * M.z;
            double dotPV = Phi.w*V.w + Phi.x*V.x + Phi.y*V.y + Phi.z*V.z;
            pin_sum += dotPV;
            F += kappa * dotPV;
            if (g_out && kappa != 0.0) {
                double fac = kappa * INV_NORM_LIN;
                G.w = fac * V.w; G.x = fac * V.x; G.y = fac * V.y; G.z = fac * V.z;
            }
        } else {
            /* pin_mode == 2: str2 (unit quaternion M = U_1 U_2) */
            Phi = M;
            double dotPV = Phi.w*V.w + Phi.x*V.x + Phi.y*V.y + Phi.z*V.z;
            pin_sum += dotPV;
            F += kappa * dotPV;
            if (g_out && kappa != 0.0) {
                G.w = kappa * V.w; G.x = kappa * V.x; G.y = kappa * V.y; G.z = kappa * V.z;
            }
        }

        if (score_out) {
            quat_t sc = q_mul(q_conj(V), Phi);
            score_out[3*ec + 0] = sc.x;
            score_out[3*ec + 1] = sc.y;
            score_out[3*ec + 2] = sc.z;
        }

        if (g_out && kappa != 0.0) {
            quat_t Gi = q_conj(G);
            for (int p = 0; p < n_paths; p++) {
                const ape_path_t *ap = &AG->paths[ec][p];
                quat_t pref[5], suff[5];
                pref[0] = (quat_t){1.0, 0.0, 0.0, 0.0};
                for (int k = 0; k < ap->len; k++) {
                    quat_t uk = U[ap->links[k]];
                    if (ap->signs[k] < 0) uk = q_conj(uk);
                    pref[k + 1] = q_mul(pref[k], uk);
                }
                suff[ap->len] = (quat_t){1.0, 0.0, 0.0, 0.0};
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
    int n_paths = (pin_mode == 2) ? 1 : 7;
    double pin_sum = 0.0;
    for (int ec = 0; ec < EC; ec++) {
        double Mx = 0.0, My = 0.0, thP[7];
        for (int p = 0; p < n_paths; p++) {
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
        } else if (pin_mode == 1) {
            Phix = INV_NORM_LIN * Mx; Phiy = INV_NORM_LIN * My;
            double dotPV = Phix * Vx + Phiy * Vy;
            pin_sum += dotPV;
            F += kappa * dotPV;
            if (g_out && kappa != 0.0) {
                Gx = kappa * INV_NORM_LIN * Vx;
                Gy = kappa * INV_NORM_LIN * Vy;
            }
        } else {
            /* pin_mode == 2: str2 */
            Phix = Mx; Phiy = My;
            double dotPV = Phix * Vx + Phiy * Vy;
            pin_sum += dotPV;
            F += kappa * dotPV;
            if (g_out && kappa != 0.0) {
                Gx = kappa * Vx; Gy = kappa * Vy;
            }
        }
        if (score_out) score_out[ec] = Vx * Phiy - Vy * Phix;
        if (g_out && kappa != 0.0) {
            for (int p = 0; p < n_paths; p++) {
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

/* ---------- Coarse Plaquette & Fine Plaquette Diagnostics ---------- */
static double mean_fine_plaq(int grp, const void *U_void) {
    double acc = 0.0;
    if (grp == 0) {
        const quat_t *U = (const quat_t *)U_void;
        for (int s = 0; s < NF; s++)
            for (int mu = 0; mu < 4; mu++) {
                int sp_mu = f_shift(s, mu, +1);
                for (int nu = mu + 1; nu < 4; nu++) {
                    int sp_nu = f_shift(s, nu, +1);
                    quat_t w = q_mul(q_mul(U[4*s+mu], U[4*sp_mu+nu]),
                                     q_mul(q_conj(U[4*sp_nu+mu]), q_conj(U[4*s+nu])));
                    acc += w.w;
                }
            }
    } else {
        const double *U = (const double *)U_void;
        for (int s = 0; s < NF; s++)
            for (int mu = 0; mu < 4; mu++) {
                int sp_mu = f_shift(s, mu, +1);
                for (int nu = mu + 1; nu < 4; nu++) {
                    int sp_nu = f_shift(s, nu, +1);
                    acc += cos(U[4*s+mu] + U[4*sp_mu+nu] - U[4*sp_nu+mu] - U[4*s+nu]);
                }
            }
    }
    return acc / (6.0 * (double)NF);
}

static double mean_coarse_plaq(int grp, const void *Uc_void) {
    double acc = 0.0;
    if (grp == 0) {
        const quat_t *V = (const quat_t *)Uc_void;
        for (int s = 0; s < NC; s++)
            for (int mu = 0; mu < 4; mu++) {
                int sp_mu = c_shift(s, mu, +1);
                for (int nu = mu + 1; nu < 4; nu++) {
                    int sp_nu = c_shift(s, nu, +1);
                    quat_t w = q_mul(q_mul(V[4*s+mu], V[4*sp_mu+nu]),
                                     q_mul(q_conj(V[4*sp_nu+mu]), q_conj(V[4*s+nu])));
                    acc += w.w;
                }
            }
    } else {
        const double *V = (const double *)Uc_void;
        for (int s = 0; s < NC; s++)
            for (int mu = 0; mu < 4; mu++) {
                int sp_mu = c_shift(s, mu, +1);
                for (int nu = mu + 1; nu < 4; nu++) {
                    int sp_nu = c_shift(s, nu, +1);
                    acc += cos(V[4*s+mu] + V[4*sp_mu+nu] - V[4*sp_nu+mu] - V[4*s+nu]);
                }
            }
    }
    return acc / (6.0 * (double)NC);
}

/* ---------- Exact 4^4 HB+OR Thermalization + Nishimori V_therm Generation ----------
 * coarse_mode = 0: FLAT V = I, U_0 = I
 * coarse_mode = 1: Hard-blocked V = Phi(U_0) from exact 250 HB + 2*OR sweeps of U_0 ~ mu_b
 * coarse_mode = 2: EXACT Nishimori soft-pinned marginal V_therm ~ exp(kappa <V, Phi(U_0)>)
 *                  with U_0 ~ mu_b from 250 exact HB + 2*OR sweeps!
 */
static void generate_coarse_V(
    int grp, const ape_geom_t *AG, int coarse_mode, int pin_mode,
    double b, double kappa, uint64_t coarse_seed,
    void *U_init_void, void *Uc_out_void
) {
    rng_t rng; rng_seed(&rng, coarse_seed);
    int n_paths = (pin_mode == 2) ? 1 : 7;

    if (grp == 0) {
        quat_t *U = (quat_t *)U_init_void, *Uc = (quat_t *)Uc_out_void;
        for (int e = 0; e < EF; e++) U[e] = (quat_t){1.0, 0.0, 0.0, 0.0};
        for (int e = 0; e < EC; e++) Uc[e] = (quat_t){1.0, 0.0, 0.0, 0.0};
        if (coarse_mode == 0) return;

        /* 250 exact HB + 2 OR sweeps on 4^4 bare Wilson at b */
        for (int sw = 0; sw < 250; sw++) {
            for (int s = 0; s < NF; s++) {
                for (int mu = 0; mu < 4; mu++) {
                    int e = 4*s+mu, sp_mu = f_shift(s, mu, +1);
                    quat_t K = {0, 0, 0, 0};
                    for (int nu = 0; nu < 4; nu++) {
                        if (nu == mu) continue;
                        int sp_nu = f_shift(s, nu, +1);
                        /* U_p = U_e * f_staple -> K = f_staple^\dagger */
                        quat_t f = q_mul(q_mul(U[4*sp_mu+nu], q_conj(U[4*sp_nu+mu])), q_conj(U[4*s+nu]));
                        int sm_nu = f_shift(s, nu, -1), sm_nu_pmu = f_shift(sm_nu, mu, +1);
                        quat_t bk = q_mul(q_mul(q_conj(U[4*sm_nu_pmu+nu]), q_conj(U[4*sm_nu+mu])), U[4*sm_nu+nu]);
                        quat_t fc = q_conj(f), bc = q_conj(bk);
                        K.w += b*(fc.w + bc.w); K.x += b*(fc.x + bc.x);
                        K.y += b*(fc.y + bc.y); K.z += b*(fc.z + bc.z);
                    }
                    U[e] = su2_sample_hb(&rng, K);
                }
            }
            for (int io = 0; io < 2; io++) {
                for (int s = 0; s < NF; s++) {
                    for (int mu = 0; mu < 4; mu++) {
                        int e = 4*s+mu, sp_mu = f_shift(s, mu, +1);
                        quat_t K = {0, 0, 0, 0};
                        for (int nu = 0; nu < 4; nu++) {
                            if (nu == mu) continue;
                            int sp_nu = f_shift(s, nu, +1);
                            quat_t f = q_mul(q_mul(U[4*sp_mu+nu], q_conj(U[4*sp_nu+mu])), q_conj(U[4*s+nu]));
                            int sm_nu = f_shift(s, nu, -1), sm_nu_pmu = f_shift(sm_nu, mu, +1);
                            quat_t bk = q_mul(q_mul(q_conj(U[4*sm_nu_pmu+nu]), q_conj(U[4*sm_nu+mu])), U[4*sm_nu+nu]);
                            quat_t fc = q_conj(f), bc = q_conj(bk);
                            K.w += fc.w + bc.w; K.x += fc.x + bc.x;
                            K.y += fc.y + bc.y; K.z += fc.z + bc.z;
                        }
                        double r2 = K.w*K.w + K.x*K.x + K.y*K.y + K.z*K.z;
                        if (r2 > 1e-24) {
                            double c = 2.0*(U[e].w*K.w + U[e].x*K.x + U[e].y*K.y + U[e].z*K.z)/r2;
                            quat_t R = {c*K.w - U[e].w, c*K.x - U[e].x, c*K.y - U[e].y, c*K.z - U[e].z};
                            U[e] = q_norm(R);
                        }
                    }
                }
            }
        }

        for (int ec = 0; ec < EC; ec++) {
            quat_t M = {0, 0, 0, 0};
            for (int p = 0; p < n_paths; p++) {
                const ape_path_t *ap = &AG->paths[ec][p];
                quat_t acc = {1, 0, 0, 0};
                for (int k = 0; k < ap->len; k++) {
                    quat_t uk = U[ap->links[k]];
                    if (ap->signs[k] < 0) uk = q_conj(uk);
                    acc = q_mul(acc, uk);
                }
                M.w += ap->w*acc.w; M.x += ap->w*acc.x; M.y += ap->w*acc.y; M.z += ap->w*acc.z;
            }
            quat_t Phi = (pin_mode == 1)
                ? (quat_t){INV_NORM_LIN*M.w, INV_NORM_LIN*M.x, INV_NORM_LIN*M.y, INV_NORM_LIN*M.z}
                : q_norm(M);
            if (coarse_mode == 1) {
                Uc[ec] = q_norm(Phi);
            } else {
                /* Exact Nishimori soft-pinned marginal: V_{ec} ~ exp(kappa * V_{ec} . Phi) */
                quat_t Kpin = {kappa*Phi.w, kappa*Phi.x, kappa*Phi.y, kappa*Phi.z};
                Uc[ec] = su2_sample_hb(&rng, Kpin);
            }
        }
    } else {
        double *U = (double *)U_init_void, *Uc = (double *)Uc_out_void;
        memset(U, 0, EF * sizeof(double));
        memset(Uc, 0, EC * sizeof(double));
        if (coarse_mode == 0) return;

        for (int sw = 0; sw < 250; sw++) {
            for (int s = 0; s < NF; s++) {
                for (int mu = 0; mu < 4; mu++) {
                    int e = 4*s+mu, sp_mu = f_shift(s, mu, +1);
                    double kx = 0.0, ky = 0.0;
                    for (int nu = 0; nu < 4; nu++) {
                        if (nu == mu) continue;
                        int sp_nu = f_shift(s, nu, +1);
                        double a1 = -(U[4*sp_mu+nu] - U[4*sp_nu+mu] - U[4*s+nu]);
                        int sm_nu = f_shift(s, nu, -1), sm_nu_pmu = f_shift(sm_nu, mu, +1);
                        double a2 = U[4*sm_nu+mu] + U[4*sm_nu_pmu+nu] - U[4*sm_nu+nu];
                        kx += b*(cos(a1) + cos(a2));
                        ky += b*(sin(a1) + sin(a2));
                    }
                    double r = hypot(kx, ky);
                    double phi = (r > 1e-14) ? atan2(ky, kx) : 0.0;
                    U[e] = wrap_pi(phi + sample_vonmises(&rng, r));
                }
            }
            for (int io = 0; io < 2; io++) {
                for (int s = 0; s < NF; s++) {
                    for (int mu = 0; mu < 4; mu++) {
                        int e = 4*s+mu, sp_mu = f_shift(s, mu, +1);
                        double kx = 0.0, ky = 0.0;
                        for (int nu = 0; nu < 4; nu++) {
                            if (nu == mu) continue;
                            int sp_nu = f_shift(s, nu, +1);
                            double a1 = -(U[4*sp_mu+nu] - U[4*sp_nu+mu] - U[4*s+nu]);
                            int sm_nu = f_shift(s, nu, -1), sm_nu_pmu = f_shift(sm_nu, mu, +1);
                            double a2 = U[4*sm_nu+mu] + U[4*sm_nu_pmu+nu] - U[4*sm_nu+nu];
                            kx += cos(a1) + cos(a2);
                            ky += sin(a1) + sin(a2);
                        }
                        double r = hypot(kx, ky);
                        if (r > 1e-14) {
                            double phi = atan2(ky, kx);
                            U[e] = wrap_pi(2.0 * phi - U[e]);
                        }
                    }
                }
            }
        }

        for (int ec = 0; ec < EC; ec++) {
            double Mx = 0.0, My = 0.0;
            for (int p = 0; p < n_paths; p++) {
                const ape_path_t *ap = &AG->paths[ec][p];
                double ang = 0.0;
                for (int k = 0; k < ap->len; k++) ang += (double)ap->signs[k] * U[ap->links[k]];
                Mx += ap->w * cos(ang); My += ap->w * sin(ang);
            }
            double phi = atan2(My, Mx);
            if (coarse_mode == 1) {
                Uc[ec] = wrap_pi(phi);
            } else {
                double r_pin = (pin_mode == 1) ? (kappa * INV_NORM_LIN * hypot(Mx, My)) : kappa;
                Uc[ec] = wrap_pi(phi + sample_vonmises(&rng, r_pin));
            }
        }
    }
}

/* ---------- Exported Self-Test ST2 ----------
 * Verifies FD gradients of F AND FD coarse scores for ALL 3 pin_modes (0, 1, 2)
 * on BOTH SU(2) and U(1):
 *   out[0..2]  = SU2 F-grad errs (pm=0,1,2)
 *   out[3..5]  = SU2 score errs  (pm=0,1,2)
 *   out[6..8]  = U1  F-grad errs (pm=0,1,2)
 *   out[9..11] = U1  score errs  (pm=0,1,2)
 */
void wave45_clift_st2(double *out) {
    ape_geom_t AG; ape_geom_init(&AG);
    rng_t rng; rng_seed(&rng, 454541ULL);
    double eps = 1e-5;

    quat_t U[EF], Uc[EC];
    for (int e = 0; e < EF; e++) U[e] = q_norm(q_exp_s3(0.35*rng_normal(&rng), 0.35*rng_normal(&rng), 0.35*rng_normal(&rng)));
    for (int e = 0; e < EC; e++) Uc[e] = q_norm(q_exp_s3(0.45*rng_normal(&rng), 0.45*rng_normal(&rng), 0.45*rng_normal(&rng)));
    double g[3 * EF], sc[3 * EC];

    for (int pm = 0; pm < 3; pm++) {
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
        out[3 + pm] = maxSc;
    }

    double U1[EF], Uc1[EC], g1[EF], sc1[EC];
    for (int e = 0; e < EF; e++) U1[e] = wrap_pi(0.4 * rng_normal(&rng));
    for (int e = 0; e < EC; e++) Uc1[e] = wrap_pi(0.5 * rng_normal(&rng));

    for (int pm = 0; pm < 3; pm++) {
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
        out[6 + pm] = maxF;
        out[9 + pm] = maxSc;
    }
}

/* ---------- Exported Production Fiber Chain ----------
 * Outputs:
 *   V_out     : 4*EC doubles for SU(2), EC doubles for U(1)
 *   score_out : n_meas * sdim doubles (sdim = 192 SU(2), 64 U(1))
 *   meta_out  : [acc_rate, mean_pin_align, P_coarse(V_therm), P_fine_init(U_0)]
 */
void wave45_clift_run_chain(
    int grp, int coarse_mode, int pin_mode,
    double b, double kappa,
    double h, int n_burn, int steps_per_meas, int n_meas,
    uint64_t coarse_seed, uint64_t chain_seed,
    double *V_out, double *score_out, double *meta_out
) {
    ape_geom_t AG; ape_geom_init(&AG);
    rng_t rng; rng_seed(&rng, chain_seed);

    int dim = (grp == 0) ? 3 : 1;
    int sdim = (grp == 0) ? (3 * EC) : EC;
    size_t elem_sz = (grp == 0) ? sizeof(quat_t) : sizeof(double);

    void *U  = malloc(EF * elem_sz);
    void *Up = malloc(EF * elem_sz);
    void *Uc = malloc(EC * elem_sz);
    generate_coarse_V(grp, &AG, coarse_mode, pin_mode, b, kappa, coarse_seed, U, Uc);

    double p_coarse = mean_coarse_plaq(grp, Uc);
    double p_fine0  = mean_fine_plaq(grp, U);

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

    /* Tiny chain-specific decorrelating jitter scaled by 1/sqrt(b) */
    double jit = 0.04 / sqrt(fmax(1.0, b));
    if (grp == 0) {
        quat_t *Uq = (quat_t *)U;
        for (int e = 0; e < EF; e++)
            Uq[e] = q_norm(q_mul(Uq[e], q_exp_s3(jit*rng_normal(&rng), jit*rng_normal(&rng), jit*rng_normal(&rng))));
    } else {
        double *Ud = (double *)U;
        for (int e = 0; e < EF; e++) Ud[e] = wrap_pi(Ud[e] + jit * rng_normal(&rng));
    }
    memcpy(Up, U, EF * elem_sz);

    double *g_cur  = (double *)malloc((size_t)(dim * EF) * sizeof(double));
    double *g_prop = (double *)malloc((size_t)(dim * EF) * sizeof(double));
    double *v_buf  = (double *)malloc((size_t)(dim * EF) * sizeof(double));

    double F_cur = (grp == 0)
        ? su2_fiber_F_grad_score(&AG, (const quat_t *)U, (const quat_t *)Uc, b, kappa, pin_mode, g_cur, NULL, NULL)
        : u1_fiber_F_grad_score(&AG, (const double *)U, (const double *)Uc, b, kappa, pin_mode, g_cur, NULL, NULL);

    for (int st = 0; st < n_burn; st++)
        (void)fiber_mala_step(grp, &AG, U, Up, Uc, &F_cur, g_cur, g_prop, v_buf, b, kappa, pin_mode, h, &rng);

    long total_steps = 0, total_acc = 0;
    double pin_sum = 0.0;
    for (int m = 0; m < n_meas; m++) {
        for (int st = 0; st < steps_per_meas; st++) {
            total_acc += fiber_mala_step(grp, &AG, U, Up, Uc, &F_cur, g_cur, g_prop, v_buf, b, kappa, pin_mode, h, &rng);
            total_steps++;
        }
        double pin_al = 0.0;
        if (grp == 0) {
            (void)su2_fiber_F_grad_score(&AG, (const quat_t *)U, (const quat_t *)Uc, 0.0, 1.0, pin_mode, NULL, score_out + sdim * m, &pin_al);
        } else {
            (void)u1_fiber_F_grad_score(&AG, (const double *)U, (const double *)Uc, 0.0, 1.0, pin_mode, NULL, score_out + sdim * m, &pin_al);
        }
        pin_sum += pin_al;
    }

    meta_out[0] = (total_steps > 0) ? ((double)total_acc / (double)total_steps) : 1.0;
    meta_out[1] = pin_sum / (double)n_meas;
    meta_out[2] = p_coarse;
    meta_out[3] = p_fine0;

    free(U); free(Up); free(Uc);
    free(g_cur); free(g_prop); free(v_buf);
}
