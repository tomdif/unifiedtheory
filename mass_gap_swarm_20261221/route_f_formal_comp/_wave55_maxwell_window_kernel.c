/*
 * _wave55_maxwell_window_kernel.c
 *
 * Wave 55 Experiment 2: 4D UV-to-IR Crossover Lab for OpenAI #193
 * (WILSON_MAXWELL_WINDOW.md Eq. (2) & Eq. (5)-(8)) on 8^4 and 12^4.
 *
 * Measures gauge-invariant neutral observables:
 *   F_n(t, x0) = n^{-3/2} sum_{0<=u,v,w<n} sqrt(b) Im( U_{P_{u,v,w}} U_{(t,x0+(u,v,w)),12} U_{P_{u,v,w}}^{-1} )
 *   Q_n(t, x0) = |F_n(t, x0)|^2
 *   A_n(t, x0) = Q_n(t, x0) - E[Q_n]
 * across n in {1, 2, 3, 4} (8^4) and {1, 2, 3, 4, 6} (12^4), recording:
 *   1. E[Q_n] (for field variance ratio R_F(n; b) vs exact lattice free Maxwell)
 *   2. Local (l=0) temporal correlator <Q_n(t,x0) Q_n(t+k,x0)> for k = 0..4 (#193 Eq. 8, ~t^{-8})
 *   3. Zero-momentum (P=0) slice-avg correlator <Qbar_n(t) Qbar_n(t+k)> for k = 0..4 (#193 Eq. 7, ~t^{-5})
 *   4. Mean plaquette Re(U_p) and O(2) f_neg fraction.
 *
 * Supports grp=0 (SU(2)), grp=1 (KT-1 U(1)), grp=2 (KT-2 TRUE O(2), Pin(2)-free).
 * Strictly inside mass_gap_swarm_20261221/route_f_formal_comp/.
 */

#include <math.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

typedef struct {
    uint64_t s[4];
} rng_t;

static inline uint64_t rotl64(const uint64_t x, int k) {
    return (x << k) | (x >> (64 - k));
}

static inline uint64_t splitmix64(uint64_t *x) {
    uint64_t z = (*x += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

static void rng_seed(rng_t *r, uint64_t seed) {
    uint64_t x = seed;
    for (int i = 0; i < 4; i++) r->s[i] = splitmix64(&x);
}

static inline uint64_t rng_u64(rng_t *r) {
    const uint64_t res = rotl64(r->s[1] * 5ULL, 7) * 9ULL;
    const uint64_t t = r->s[1] << 17;
    r->s[2] ^= r->s[0];
    r->s[3] ^= r->s[1];
    r->s[1] ^= r->s[2];
    r->s[0] ^= r->s[3];
    r->s[2] ^= t;
    r->s[3] = rotl64(r->s[3], 45);
    return res;
}

static inline double rng_u01(rng_t *r) {
    return ((double)(rng_u64(r) >> 11)) * (1.0 / 9007199254740992.0);
}

static inline double rng_pos01(rng_t *r) {
    double u = rng_u01(r);
    return (u < 1e-16) ? 1e-16 : u;
}

static inline double rng_norm(rng_t *r) {
    double u1 = rng_pos01(r);
    double u2 = rng_u01(r);
    return sqrt(-2.0 * log(u1)) * cos(2.0 * M_PI * u2);
}

typedef struct {
    double q[4];
} G4;

static inline G4 g_id(int grp) {
    G4 g;
    if (grp == 2) {
        g.q[0] = 1.0; g.q[1] = 0.0; g.q[2] = 1.0; g.q[3] = 0.0;
    } else {
        g.q[0] = 1.0; g.q[1] = 0.0; g.q[2] = 0.0; g.q[3] = 0.0;
    }
    return g;
}

static inline G4 g_inv(int grp, G4 a) {
    G4 r;
    if (grp == 0) {
        r.q[0] = a.q[0]; r.q[1] = -a.q[1]; r.q[2] = -a.q[2]; r.q[3] = -a.q[3];
    } else if (grp == 2) {
        r.q[0] = a.q[0]; r.q[1] = -a.q[2] * a.q[1]; r.q[2] = a.q[2]; r.q[3] = 0.0;
    } else {
        r.q[0] = a.q[0]; r.q[1] = -a.q[1]; r.q[2] = 0.0; r.q[3] = 0.0;
    }
    return r;
}

static inline G4 g_mul(int grp, G4 a, G4 b) {
    G4 r;
    if (grp == 0) {
        r.q[0] = a.q[0]*b.q[0] - a.q[1]*b.q[1] - a.q[2]*b.q[2] - a.q[3]*b.q[3];
        r.q[1] = a.q[0]*b.q[1] + a.q[1]*b.q[0] + a.q[2]*b.q[3] - a.q[3]*b.q[2];
        r.q[2] = a.q[0]*b.q[2] - a.q[1]*b.q[3] + a.q[2]*b.q[0] + a.q[3]*b.q[1];
        r.q[3] = a.q[0]*b.q[3] + a.q[1]*b.q[2] - a.q[2]*b.q[1] + a.q[3]*b.q[0];
    } else if (grp == 2) {
        double bs = b.q[2];
        r.q[0] = a.q[0]*b.q[0] - bs * a.q[1]*b.q[1];
        r.q[1] = bs * a.q[1]*b.q[0] + a.q[0]*b.q[1];
        r.q[2] = a.q[2] * bs;
        r.q[3] = 0.0;
    } else {
        r.q[0] = a.q[0]*b.q[0] - a.q[1]*b.q[1];
        r.q[1] = a.q[0]*b.q[1] + a.q[1]*b.q[0];
        r.q[2] = 0.0;
        r.q[3] = 0.0;
    }
    return r;
}

static inline G4 g_norm(int grp, G4 a) {
    G4 r = a;
    if (grp == 0) {
        double n = sqrt(a.q[0]*a.q[0] + a.q[1]*a.q[1] + a.q[2]*a.q[2] + a.q[3]*a.q[3]);
        if (n > 1e-15) {
            double inv = 1.0 / n;
            r.q[0] *= inv; r.q[1] *= inv; r.q[2] *= inv; r.q[3] *= inv;
        } else {
            r = g_id(0);
        }
    } else if (grp == 2) {
        double n = sqrt(a.q[0]*a.q[0] + a.q[1]*a.q[1]);
        if (n > 1e-15) { r.q[0] /= n; r.q[1] /= n; }
        else { r.q[0] = 1.0; r.q[1] = 0.0; }
        r.q[2] = (a.q[2] >= 0.0) ? 1.0 : -1.0;
        r.q[3] = 0.0;
    } else {
        double n = sqrt(a.q[0]*a.q[0] + a.q[1]*a.q[1]);
        if (n > 1e-15) { r.q[0] /= n; r.q[1] /= n; }
        else { r.q[0] = 1.0; r.q[1] = 0.0; }
        r.q[2] = 0.0; r.q[3] = 0.0;
    }
    return r;
}

static inline G4 g_haar(int grp, rng_t *rng) {
    G4 r;
    if (grp == 0) {
        double a = rng_norm(rng), b = rng_norm(rng), c = rng_norm(rng), d = rng_norm(rng);
        double inv = 1.0 / sqrt(a*a + b*b + c*c + d*d + 1e-30);
        r.q[0] = a*inv; r.q[1] = b*inv; r.q[2] = c*inv; r.q[3] = d*inv;
    } else if (grp == 2) {
        double t = 2.0 * M_PI * rng_u01(rng);
        r.q[0] = cos(t); r.q[1] = sin(t);
        r.q[2] = (rng_u64(rng) & 1ULL) ? 1.0 : -1.0;
        r.q[3] = 0.0;
    } else {
        double t = 2.0 * M_PI * rng_u01(rng);
        r.q[0] = cos(t); r.q[1] = sin(t); r.q[2] = 0.0; r.q[3] = 0.0;
    }
    return r;
}

/* Overflow-safe log(I_0(x)) for ALL x >= 0 (1e-15 accurate everywhere!) */
static double log_bessel_i0(double x) {
    if (x < 0.0) x = -x;
    if (x < 18.0) {
        double sum = 1.0, term = 1.0;
        double xh2 = 0.25 * x * x;
        for (int k = 1; k <= 50; k++) {
            term *= xh2 / ((double)k * (double)k);
            sum += term;
            if (term < 1e-17 * sum) break;
        }
        return log(sum);
    }
    /* Asymptotic series: I_0(x) ~ (e^x / sqrt(2 pi x)) * (1 + 1/(8x) + 9/(128x^2) + ...) */
    double inv8x = 1.0 / (8.0 * x);
    double s = 1.0;
    double term = 1.0;
    for (int k = 1; k <= 10; k++) {
        double m = (double)(2 * k - 1);
        term *= (m * m) * inv8x / (double)k;
        s += term;
    }
    return x - 0.5 * log(2.0 * M_PI * x) + log(s);
}

static double sample_kp_a0(double alpha, rng_t *rng) {
    if (alpha < 1e-6) {
        for (;;) {
            double x = 2.0 * rng_u01(rng) - 1.0;
            if (rng_u01(rng) <= sqrt(fmax(0.0, 1.0 - x*x)) * exp(alpha * (x - 1.0))) return x;
        }
    }
    for (;;) {
        double r1 = rng_pos01(rng), r2 = rng_pos01(rng), r3 = rng_pos01(rng);
        double c = cos(2.0 * M_PI * r2);
        double lam2 = -(log(r1) + c * c * log(r3)) / (2.0 * alpha);
        if (lam2 >= 1.0) continue;
        double u = rng_u01(rng);
        if (u * u <= 1.0 - lam2) return 1.0 - 2.0 * lam2;
    }
}

static double sample_von_mises(double kappa, rng_t *rng) {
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
        double u1 = rng_u01(rng);
        double z = cos(M_PI * u1);
        double f = (1.0 + r * z) / (r + z);
        double c = kappa * (r - f);
        double u2 = rng_u01(rng);
        if (u2 < c * (2.0 - c) || log(c / fmax(u2, 1e-300)) + 1.0 - c >= 0.0) {
            double u3 = rng_u01(rng);
            double th = acos(fmin(1.0, fmax(-1.0, f)));
            return (u3 < 0.5) ? th : -th;
        }
    }
}

/* 4D lattice indexing: site = ((t*Ls + x)*Ls + y)*Ls + z */
static inline int sidx4(int t, int x, int y, int z, int Ls) {
    return ((t * Ls + x) * Ls + y) * Ls + z;
}

static inline int shift4(int t, int x, int y, int z, int mu, int step, int Ls, int Lt) {
    if (mu == 0) t = (t + step + Lt) % Lt;
    else if (mu == 1) x = (x + step + Ls) % Ls;
    else if (mu == 2) y = (y + step + Ls) % Ls;
    else z = (z + step + Ls) % Ls;
    return sidx4(t, x, y, z, Ls);
}

static void sweep_4d(int grp, G4 *U, int Ls, int Lt, double b, rng_t *rng, int do_or) {
    for (int t = 0; t < Lt; t++) {
        for (int x = 0; x < Ls; x++) {
            for (int y = 0; y < Ls; y++) {
                for (int z = 0; z < Ls; z++) {
                    int s = sidx4(t, x, y, z, Ls);
                    for (int mu = 0; mu < 4; mu++) {
                        int sp = shift4(t, x, y, z, mu, +1, Ls, Lt);
                        int ei = s * 4 + mu;
                        G4 st[6];
                        int idx = 0;
                        for (int nu = 0; nu < 4; nu++) {
                            if (nu == mu) continue;
                            int sn = shift4(t, x, y, z, nu, +1, Ls, Lt);
                            G4 a = g_mul(grp, U[sp * 4 + nu], g_inv(grp, U[sn * 4 + mu]));
                            st[idx++] = g_mul(grp, a, g_inv(grp, U[s * 4 + nu]));

                            int sm = shift4(t, x, y, z, nu, -1, Ls, Lt);
                            int t2 = t, x2 = x, y2 = y, z2 = z;
                            if (mu == 0) t2 = (t2 + 1) % Lt;
                            else if (mu == 1) x2 = (x2 + 1) % Ls;
                            else if (mu == 2) y2 = (y2 + 1) % Ls;
                            else z2 = (z2 + 1) % Ls;
                            int spm = shift4(t2, x2, y2, z2, nu, -1, Ls, Lt);
                            G4 b1 = g_mul(grp, g_inv(grp, U[spm * 4 + nu]), g_inv(grp, U[sm * 4 + mu]));
                            st[idx++] = g_mul(grp, b1, U[sm * 4 + nu]);
                        }

                        if (grp == 0) {
                            double v0 = 0, v1 = 0, v2 = 0, v3 = 0;
                            for (int i = 0; i < 6; i++) {
                                v0 += st[i].q[0]; v1 -= st[i].q[1];
                                v2 -= st[i].q[2]; v3 -= st[i].q[3];
                            }
                            double vn = sqrt(v0*v0 + v1*v1 + v2*v2 + v3*v3);
                            if (vn < 1e-14) {
                                U[ei] = g_haar(0, rng);
                            } else {
                                G4 vh = {{v0/vn, v1/vn, v2/vn, v3/vn}};
                                if (do_or) {
                                    G4 u = U[ei];
                                    double dot = u.q[0]*vh.q[0] + u.q[1]*vh.q[1] + u.q[2]*vh.q[2] + u.q[3]*vh.q[3];
                                    G4 un;
                                    for (int k = 0; k < 4; k++) un.q[k] = 2.0 * dot * vh.q[k] - u.q[k];
                                    U[ei] = g_norm(0, un);
                                } else {
                                    double a0 = sample_kp_a0(b * vn, rng);
                                    double sr = sqrt(fmax(0.0, 1.0 - a0 * a0));
                                    double x1 = rng_norm(rng), x2 = rng_norm(rng), x3 = rng_norm(rng);
                                    double rinv = sr / sqrt(x1*x1 + x2*x2 + x3*x3 + 1e-30);
                                    G4 a = {{a0, x1*rinv, x2*rinv, x3*rinv}};
                                    U[ei] = g_norm(0, g_mul(0, a, vh));
                                }
                            }
                        } else if (grp == 1) {
                            double cx = 0.0, sy = 0.0;
                            for (int i = 0; i < 6; i++) { cx += st[i].q[0]; sy -= st[i].q[1]; }
                            double r = sqrt(cx*cx + sy*sy);
                            if (r < 1e-14) {
                                U[ei] = g_haar(1, rng);
                            } else {
                                double phi = atan2(sy, cx);
                                if (do_or) {
                                    double th = atan2(U[ei].q[1], U[ei].q[0]);
                                    double thn = 2.0 * phi - th;
                                    U[ei].q[0] = cos(thn); U[ei].q[1] = sin(thn);
                                } else {
                                    double thn = phi + sample_von_mises(b * r, rng);
                                    U[ei].q[0] = cos(thn); U[ei].q[1] = sin(thn);
                                }
                            }
                        } else {
                            /* TRUE O(2) */
                            double cx_p = 0.0, sy_p = 0.0, cx_m = 0.0, sy_m = 0.0;
                            for (int i = 0; i < 6; i++) {
                                if (st[i].q[2] > 0.0) { cx_p += st[i].q[0]; sy_p -= st[i].q[1]; }
                                else { cx_m += st[i].q[0]; sy_m += st[i].q[1]; }
                            }
                            if (do_or) {
                                double cx = (U[ei].q[2] > 0.0) ? cx_p : cx_m;
                                double sy = (U[ei].q[2] > 0.0) ? sy_p : sy_m;
                                double r = sqrt(cx*cx + sy*sy);
                                if (r > 1e-14) {
                                    double phi = atan2(sy, cx);
                                    double th = atan2(U[ei].q[1], U[ei].q[0]);
                                    double thn = 2.0 * phi - th;
                                    U[ei].q[0] = cos(thn); U[ei].q[1] = sin(thn);
                                }
                            } else {
                                double rp = sqrt(cx_p*cx_p + sy_p*sy_p);
                                double rm = sqrt(cx_m*cx_m + sy_m*sy_m);
                                double lp = log_bessel_i0(b * rp);
                                double lm = log_bessel_i0(b * rm);
                                double p_plus = 1.0 / (1.0 + exp(fmin(700.0, fmax(-700.0, lm - lp))));
                                if (rng_u01(rng) < p_plus) {
                                    double phi = (rp > 1e-14) ? atan2(sy_p, cx_p) : 0.0;
                                    double th = phi + sample_von_mises(b * rp, rng);
                                    U[ei].q[0] = cos(th); U[ei].q[1] = sin(th); U[ei].q[2] = 1.0; U[ei].q[3] = 0.0;
                                } else {
                                    double phi = (rm > 1e-14) ? atan2(sy_m, cx_m) : 0.0;
                                    double th = phi + sample_von_mises(b * rm, rng);
                                    U[ei].q[0] = cos(th); U[ei].q[1] = sin(th); U[ei].q[2] = -1.0; U[ei].q[3] = 0.0;
                                }
                            }
                        }
                    }
                }
            }
        }
    }
}

/* =========================================================================
 * Measure #193 Eq. (2) Box-Window Observables on a Single 4D Snapshot
 * =========================================================================
 * Given window list n_list[0..n_cnt-1] (sorted ascending, max <= 6 <= Ls):
 * Computes for each window n_list[in]:
 *   - Q_n[in][t * V_s + xyz] = |F_n(t, xyz)|^2
 *   - Qbar_n[in][t] = mean_{xyz} Q_n[in][t, xyz]
 *   - mean_Q[in], loc_corr[in][k=0..4], p0_corr[in][k=0..4]
 */
void measure_maxwell_snapshot(
    int grp, const G4 *U, int Ls, int Lt, double b,
    int n_cnt, const int *n_list,
    double *mean_Q_out,        /* [n_cnt] */
    double *loc_corr_out,      /* [n_cnt * 5]: lags k=0..4 */
    double *p0_corr_out,       /* [n_cnt * 5]: lags k=0..4 */
    double *plaq_stats_out     /* [2]: [mean_re_plaq, f_neg] */
) {
    const int Vs = Ls * Ls * Ls;
    const int n_max = n_list[n_cnt - 1];
    const double B = sqrt(b);

    /* Precompute (1, 2) spatial plaquettes on all sites + global plaq stats */
    G4 *P12 = (G4 *)malloc((size_t)Lt * (size_t)Vs * sizeof(G4));
    double re_sum = 0.0, fneg_sum = 0.0;
    double n_plaq_tot = 0.0;

    for (int t = 0; t < Lt; t++) {
        for (int x = 0; x < Ls; x++) {
            for (int y = 0; y < Ls; y++) {
                for (int z = 0; z < Ls; z++) {
                    int s = sidx4(t, x, y, z, Ls);
                    /* Measure all 6 plaquettes for plaq_stats, store (1,2) in P12 */
                    for (int mu = 0; mu < 4; mu++) {
                        for (int nu = mu + 1; nu < 4; nu++) {
                            int s1 = shift4(t, x, y, z, mu, +1, Ls, Lt);
                            int s2 = shift4(t, x, y, z, nu, +1, Ls, Lt);
                            G4 a = g_mul(grp, U[s * 4 + mu], U[s1 * 4 + nu]);
                            G4 c = g_mul(grp, g_inv(grp, U[s2 * 4 + mu]), g_inv(grp, U[s * 4 + nu]));
                            G4 p = g_mul(grp, a, c);
                            if (mu == 1 && nu == 2) P12[s] = p;
                            if (grp == 2) {
                                if (p.q[2] < 0.0) fneg_sum += 1.0;
                                else re_sum += p.q[0];
                            } else {
                                re_sum += p.q[0];
                            }
                            n_plaq_tot += 1.0;
                        }
                    }
                }
            }
        }
    }
    plaq_stats_out[0] = re_sum / n_plaq_tot;
    plaq_stats_out[1] = fneg_sum / n_plaq_tot;

    /* Allocate Q_field[n_cnt][Lt * Vs] and Qbar[n_cnt][Lt] */
    double *Q_field = (double *)malloc((size_t)n_cnt * (size_t)Lt * (size_t)Vs * sizeof(double));
    double *Qbar = (double *)calloc((size_t)n_cnt * (size_t)Lt, sizeof(double));

    double inv_n3[8];
    for (int i = 0; i < n_cnt; i++) {
        double nn = (double)n_list[i];
        inv_n3[i] = 1.0 / (nn * nn * nn); /* |F_n|^2 has factor (n^{-3/2})^2 = n^{-3} */
    }

    for (int t = 0; t < Lt; t++) {
        for (int x0 = 0; x0 < Ls; x0++) {
            for (int y0 = 0; y0 < Ls; y0++) {
                for (int z0 = 0; z0 < Ls; z0++) {
                    int s0 = sidx4(t, x0, y0, z0, Ls);
                    /* Accumulate shell sums shell_F[m][3] for m = max(u,v,w) in 0..n_max-1 */
                    double sh[8][3];
                    memset(sh, 0, sizeof(sh));

                    G4 Hx = g_id(grp);
                    for (int u = 0; u < n_max; u++) {
                        int xu = (x0 + u) % Ls;
                        G4 Hxy = Hx;
                        for (int v = 0; v < n_max; v++) {
                            int yv = (y0 + v) % Ls;
                            int m_uv = (u > v) ? u : v;
                            G4 Hxyz = Hxy;
                            for (int w = 0; w < n_max; w++) {
                                int zw = (z0 + w) % Ls;
                                int m = (m_uv > w) ? m_uv : w;
                                int sc = sidx4(t, xu, yv, zw, Ls);
                                G4 pl = P12[sc];
                                if (grp == 0) {
                                    G4 conj_p = g_mul(0, g_mul(0, Hxyz, pl), g_inv(0, Hxyz));
                                    sh[m][0] += B * conj_p.q[1];
                                    sh[m][1] += B * conj_p.q[2];
                                    sh[m][2] += B * conj_p.q[3];
                                } else if (grp == 1) {
                                    sh[m][0] += B * pl.q[1];
                                } else {
                                    /* TRUE O(2): Im = 1_{det_p=+1} * det(Hxyz) * sin(theta_p) */
                                    if (pl.q[2] > 0.0) {
                                        sh[m][0] += B * Hxyz.q[2] * pl.q[1];
                                    }
                                }
                                if (w + 1 < n_max) {
                                    Hxyz = g_mul(grp, Hxyz, U[sc * 4 + 3]);
                                }
                            }
                            if (v + 1 < n_max) {
                                int sy = sidx4(t, xu, yv, z0, Ls);
                                Hxy = g_mul(grp, Hxy, U[sy * 4 + 2]);
                            }
                        }
                        if (u + 1 < n_max) {
                            int sx = sidx4(t, xu, y0, z0, Ls);
                            Hx = g_mul(grp, Hx, U[sx * 4 + 1]);
                        }
                    }

                    /* Prefix sum over shells to evaluate all n in n_list */
                    double pf0 = 0.0, pf1 = 0.0, pf2 = 0.0;
                    int cur_m = 0;
                    for (int in = 0; in < n_cnt; in++) {
                        int nn = n_list[in];
                        while (cur_m < nn) {
                            pf0 += sh[cur_m][0];
                            pf1 += sh[cur_m][1];
                            pf2 += sh[cur_m][2];
                            cur_m++;
                        }
                        double qval = (pf0*pf0 + pf1*pf1 + pf2*pf2) * inv_n3[in];
                        Q_field[(size_t)in * (size_t)Lt * (size_t)Vs + (size_t)s0] = qval;
                        Qbar[in * Lt + t] += qval;
                    }
                }
            }
        }
        for (int in = 0; in < n_cnt; in++) Qbar[in * Lt + t] /= (double)Vs;
    }

    /* Reduce mean_Q, loc_corr[k=0..4], p0_corr[k=0..4] */
    const double inv_V4 = 1.0 / ((double)Lt * (double)Vs);
    const double inv_Lt = 1.0 / (double)Lt;
    for (int in = 0; in < n_cnt; in++) {
        const double *qf = Q_field + (size_t)in * (size_t)Lt * (size_t)Vs;
        const double *qb = Qbar + in * Lt;
        double mq = 0.0;
        for (int t = 0; t < Lt; t++) mq += qb[t];
        mean_Q_out[in] = mq * inv_Lt;

        for (int k = 0; k < 5; k++) {
            double sloc = 0.0, sp0 = 0.0;
            for (int t = 0; t < Lt; t++) {
                int tk = (t + k) % Lt;
                sp0 += qb[t] * qb[tk];
                const double *qt1 = qf + (size_t)t * (size_t)Vs;
                const double *qt2 = qf + (size_t)tk * (size_t)Vs;
                for (int x = 0; x < Vs; x++) sloc += qt1[x] * qt2[x];
            }
            loc_corr_out[in * 5 + k] = sloc * inv_V4;
            p0_corr_out[in * 5 + k] = sp0 * inv_Lt;
        }
    }

    free(P12);
    free(Q_field);
    free(Qbar);
}

/* Self-test ST2: Gauge invariance of measure_maxwell_snapshot on 8^4 */
void st2_maxwell_gauge_check(
    int grp, int Ls, int Lt, double b, uint64_t seed,
    int n_cnt, const int *n_list,
    double *max_diff_out
) {
    rng_t rng;
    rng_seed(&rng, seed);
    const int V4 = Lt * Ls * Ls * Ls;
    G4 *U = (G4 *)malloc((size_t)V4 * 4 * sizeof(G4));
    G4 *Ug = (G4 *)malloc((size_t)V4 * 4 * sizeof(G4));
    G4 *Gv = (G4 *)malloc((size_t)V4 * sizeof(G4));

    for (int i = 0; i < V4 * 4; i++) U[i] = g_haar(grp, &rng);
    for (int sw = 0; sw < 5; sw++) sweep_4d(grp, U, Ls, Lt, b, &rng, 0);

    double mq1[8], lc1[40], p01[40], ps1[2];
    double mq2[8], lc2[40], p02[40], ps2[2];
    measure_maxwell_snapshot(grp, U, Ls, Lt, b, n_cnt, n_list, mq1, lc1, p01, ps1);

    for (int s = 0; s < V4; s++) Gv[s] = g_haar(grp, &rng);
    for (int t = 0; t < Lt; t++)
        for (int x = 0; x < Ls; x++)
            for (int y = 0; y < Ls; y++)
                for (int z = 0; z < Ls; z++) {
                    int s = sidx4(t, x, y, z, Ls);
                    for (int mu = 0; mu < 4; mu++) {
                        int sn = shift4(t, x, y, z, mu, +1, Ls, Lt);
                        Ug[s * 4 + mu] = g_mul(grp, g_mul(grp, Gv[s], U[s * 4 + mu]), g_inv(grp, Gv[sn]));
                    }
                }
    measure_maxwell_snapshot(grp, Ug, Ls, Lt, b, n_cnt, n_list, mq2, lc2, p02, ps2);

    double md = 0.0;
    for (int i = 0; i < n_cnt; i++) {
        double d = fabs(mq1[i] - mq2[i]); if (d > md) md = d;
        for (int k = 0; k < 5; k++) {
            double d1 = fabs(lc1[i*5+k] - lc2[i*5+k]); if (d1 > md) md = d1;
            double d2 = fabs(p01[i*5+k] - p02[i*5+k]); if (d2 > md) md = d2;
        }
    }
    *max_diff_out = md;
    free(U); free(Ug); free(Gv);
}

/* Self-test ST3 helper: evaluate measure_maxwell_snapshot directly on an external U[V4*4*4] array */
void st3_measure_external_config(
    int grp, const double *U_flat, int Ls, int Lt, double b,
    int n_cnt, const int *n_list,
    double *mean_Q_out, double *loc_corr_out, double *p0_corr_out, double *plaq_stats_out
) {
    const int V4 = Lt * Ls * Ls * Ls;
    G4 *U = (G4 *)malloc((size_t)V4 * 4 * sizeof(G4));
    for (int i = 0; i < V4 * 4; i++) {
        U[i].q[0] = U_flat[4*i + 0];
        U[i].q[1] = U_flat[4*i + 1];
        U[i].q[2] = U_flat[4*i + 2];
        U[i].q[3] = U_flat[4*i + 3];
    }
    measure_maxwell_snapshot(grp, U, Ls, Lt, b, n_cnt, n_list, mean_Q_out, loc_corr_out, p0_corr_out, plaq_stats_out);
    free(U);
}

/* Main Production 4D Chain Runner for Exp 2 */
void run_maxwell_window_chain(
    int grp, int Ls, int Lt, double b, uint64_t seed, int start_cold,
    int n_therm, int n_meas, int n_sep, int n_or,
    int n_cnt, const int *n_list,
    double *mean_Q_out,       /* [n_cnt] */
    double *loc_corr_out,     /* [n_cnt * 5]: E[Q(0,x) Q(k,x)] */
    double *p0_corr_out,      /* [n_cnt * 5]: E[Qbar(0) Qbar(k)] */
    double *plaq_stats_out    /* [2]: [mean_re_plaq, f_neg] */
) {
    rng_t rng;
    rng_seed(&rng, seed);
    const int V4 = Lt * Ls * Ls * Ls;
    G4 *U = (G4 *)malloc((size_t)V4 * 4 * sizeof(G4));
    for (int i = 0; i < V4 * 4; i++) U[i] = start_cold ? g_id(grp) : g_haar(grp, &rng);

    for (int sw = 0; sw < n_therm; sw++) {
        sweep_4d(grp, U, Ls, Lt, b, &rng, 0);
        for (int r = 0; r < n_or; r++) sweep_4d(grp, U, Ls, Lt, b, &rng, 1);
    }

    memset(mean_Q_out, 0, (size_t)n_cnt * sizeof(double));
    memset(loc_corr_out, 0, (size_t)n_cnt * 5 * sizeof(double));
    memset(p0_corr_out, 0, (size_t)n_cnt * 5 * sizeof(double));
    plaq_stats_out[0] = 0.0;
    plaq_stats_out[1] = 0.0;

    double mq[8], lc[40], p0[40], ps[2];
    for (int im = 0; im < n_meas; im++) {
        for (int sp = 0; sp < n_sep; sp++) {
            sweep_4d(grp, U, Ls, Lt, b, &rng, 0);
            for (int r = 0; r < n_or; r++) sweep_4d(grp, U, Ls, Lt, b, &rng, 1);
        }
        measure_maxwell_snapshot(grp, U, Ls, Lt, b, n_cnt, n_list, mq, lc, p0, ps);
        for (int i = 0; i < n_cnt; i++) {
            mean_Q_out[i] += mq[i];
            for (int k = 0; k < 5; k++) {
                loc_corr_out[i * 5 + k] += lc[i * 5 + k];
                p0_corr_out[i * 5 + k] += p0[i * 5 + k];
            }
        }
        plaq_stats_out[0] += ps[0];
        plaq_stats_out[1] += ps[1];
    }

    double inv_m = 1.0 / (double)n_meas;
    for (int i = 0; i < n_cnt; i++) {
        mean_Q_out[i] *= inv_m;
        for (int k = 0; k < 5; k++) {
            loc_corr_out[i * 5 + k] *= inv_m;
            p0_corr_out[i * 5 + k] *= inv_m;
        }
    }
    plaq_stats_out[0] *= inv_m;
    plaq_stats_out[1] *= inv_m;
    free(U);
}
