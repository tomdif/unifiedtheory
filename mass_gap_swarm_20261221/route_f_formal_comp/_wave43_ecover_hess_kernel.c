/*
 * _wave43_ecover_hess_kernel.c
 *
 * Wave 43 Part 2 Exp B — Exact 4D E_cover Effective Action & Riemannian Hessian
 * for SU(2), U(1), and TRUE O(2) = U(1) rtimes Z_2 on arbitrary even L^4 tori!
 *
 * Exact period-2 skew-line cover muCov from SwarmWave40_D43.lean (pure-kernel decide 96/96):
 *   On 4^4 (V=256, E=1024): |E_cover| = 256, |E_rem| = 768 (exact 6-regular graph G_rem),
 *   ALL 1,536/1,536 plaquettes hit EXACTLY ONCE by E_cover!
 *
 * Exact marginal effective actions under F(U) = b * sum_p chi(U_p):
 *   - SU(2):    S_eff(U_rem) = -sum_{e0 in E_cover} log(2 I_1(b |Sigma_{e0}|) / (b |Sigma_{e0}|))
 *   - U(1):     S_eff(U_rem) = -sum_{e0 in E_cover} log I_0(b |Sigma_{e0}|)
 *   - TRUE O(2): S_eff(U_rem) = -sum_{e0 in E_cover} log((I_0(b R_0) + I_0(b R_1)) / 2)
 *               (summing BOTH s_{e0} in {0, 1} exact Haar measure on O(2)!)
 *
 * Strictly confined to mass_gap_swarm_20261221/route_f_formal_comp/.
 * Compile: clang -O3 -Wall -Wextra -Werror -shared -fPIC ... -lm
 */

#include <math.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

/* ======================= Exact muCov Lookup Table (SwarmWave40_D43.lean) ======================= */
static inline int mu_cov_z2(int a0, int a1, int a2, int a3) {
    static const int TBL[16] = {
        0, /* 0000 */
        1, /* 0001 */
        3, /* 0010 */
        3, /* 0011 */
        2, /* 0100 */
        1, /* 0101 */
        2, /* 0110 */
        0, /* 0111 */
        0, /* 1000 */
        2, /* 1001 */
        1, /* 1010 */
        2, /* 1011 */
        3, /* 1100 */
        3, /* 1101 */
        1, /* 1110 */
        0  /* 1111 */
    };
    int idx = ((a0 & 1) << 3) | ((a1 & 1) << 2) | ((a2 & 1) << 1) | (a3 & 1);
    return TBL[idx];
}

/* ======================= High-Precision (< 1e-14) Bessel Ratios ======================= */
/* Compute scaled e^{-x} I_0(x), e^{-x} I_1(x), e^{-x} I_2(x) for any x >= 0 */
static void bessel_i012_scaled(double x, double *eI0, double *eI1, double *eI2) {
    if (x <= 35.0) {
        double h = 0.5 * x, h2 = h * h;
        double t0 = 1.0, s0 = 1.0;
        double t1 = h,   s1 = h;
        double t2 = 0.5 * h2, s2 = 0.5 * h2;
        for (int k = 1; k <= 80; k++) {
            double kd = (double)k;
            t0 *= h2 / (kd * kd);
            t1 *= h2 / (kd * (kd + 1.0));
            t2 *= h2 / (kd * (kd + 2.0));
            s0 += t0; s1 += t1; s2 += t2;
            if (t0 < 1e-17 * s0 && t1 < 1e-17 * (s1 + 1e-300) && t2 < 1e-17 * (s2 + 1e-300)) break;
        }
        double em = exp(-x);
        *eI0 = em * s0;
        *eI1 = em * s1;
        *eI2 = em * s2;
    } else {
        /* Asymptotic expansion for x > 35: exact to < 1e-15 */
        double inv8x = 1.0 / (8.0 * x);
        double pref = 1.0 / sqrt(2.0 * M_PI * x);
        double nus[3] = {0.0, 1.0, 2.0};
        double out[3];
        for (int n = 0; n < 3; n++) {
            double m4 = 4.0 * nus[n] * nus[n];
            double term = 1.0, sum = 1.0;
            for (int k = 1; k <= 16; k++) {
                double odd = 2.0 * k - 1.0;
                double next = -term * (m4 - odd * odd) * inv8x / (double)k;
                if (k > 4 && fabs(next) > fabs(term)) break;
                term = next;
                sum += term;
                if (fabs(term) < 1e-17 * fabs(sum)) break;
            }
            out[n] = pref * sum;
        }
        *eI0 = out[0]; *eI1 = out[1]; *eI2 = out[2];
    }
}

/* SU(2): phi(x) = log(2 I_1(x) / x), g1_unit(x) = -u2(x)/x, g2_unit(x) = (u2(x)/x - u2'(x))/x^2 */
static void su2_phi_g12_unit(double x, double *phi, double *g1u, double *g2u) {
    if (x < 0.15) {
        double x2 = x * x;
        /* Exact SymPy-verified Taylor series through O(x^12):
         *   phi(x) = x^2/8 - x^4/384 + x^6/9216 - x^8/184320 + 13 x^10/44236800 - 11 x^12/660602880 */
        *phi = x2 * (1.0/8.0 + x2 * (-1.0/384.0 + x2 * (1.0/9216.0
             + x2 * (-1.0/184320.0 + x2 * (13.0/44236800.0 - x2 * (11.0/660602880.0))))));
        *g1u = -(1.0/4.0 + x2 * (-1.0/96.0 + x2 * (1.0/1536.0
             + x2 * (-1.0/23040.0 + x2 * (13.0/4423680.0 - x2 * (11.0/55050240.0))))));
        *g2u = (1.0/48.0 + x2 * (-1.0/384.0 + x2 * (1.0/3840.0
             + x2 * (-13.0/552960.0 + x2 * (11.0/5505024.0)))));
    } else {
        double e0, e1, e2;
        bessel_i012_scaled(x, &e0, &e1, &e2);
        *phi = x + log(2.0 * e1 / x);
        double u2 = e2 / e1;
        double u2x = u2 / x;
        double u2p = 1.0 - 3.0 * u2x - u2 * u2;
        *g1u = -u2x;
        *g2u = (u2x - u2p) / (x * x);
    }
}

/* U(1): logI0(x), g1_unit(x) = -u0(x)/x, g2_unit(x) = (u0(x)/x - u0'(x))/x^2 */
static void u1_phi_g12_unit(double x, double *lI0, double *g1u, double *g2u) {
    if (x < 0.15) {
        double x2 = x * x;
        /* Exact SymPy-verified Taylor series through O(x^12):
         *   log I_0(x) = x^2/4 - x^4/64 + x^6/576 - 11 x^8/49152 + 19 x^10/614400 - 473 x^12/106168320 */
        *lI0 = x2 * (1.0/4.0 + x2 * (-1.0/64.0 + x2 * (1.0/576.0
             + x2 * (-11.0/49152.0 + x2 * (19.0/614400.0 - x2 * (473.0/106168320.0))))));
        *g1u = -(1.0/2.0 + x2 * (-1.0/16.0 + x2 * (1.0/96.0
             + x2 * (-11.0/6144.0 + x2 * (19.0/61440.0 - x2 * (473.0/8847360.0))))));
        *g2u = (1.0/8.0 + x2 * (-1.0/24.0 + x2 * (11.0/1024.0
             + x2 * (-19.0/7680.0 + x2 * (473.0/884736.0)))));
    } else {
        double e0, e1, e2;
        bessel_i012_scaled(x, &e0, &e1, &e2);
        *lI0 = x + log(e0);
        double u0 = e1 / e0;
        double u0x = u0 / x;
        double u0p = 1.0 - u0x - u0 * u0;
        *g1u = -u0x;
        *g2u = (u0x - u0p) / (x * x);
    }
}

void bessel_test_c(int n, const double *xs, double *out_su2 /* [3*n] */, double *out_u1 /* [3*n] */) {
    for (int i = 0; i < n; i++) {
        su2_phi_g12_unit(xs[i], &out_su2[3*i], &out_su2[3*i+1], &out_su2[3*i+2]);
        u1_phi_g12_unit(xs[i], &out_u1[3*i], &out_u1[3*i+1], &out_u1[3*i+2]);
    }
}

/* ======================= Quaternion & O(2) Algebra ======================= */
typedef struct { double a0, a1, a2, a3; } su2_t;
typedef struct { int s; double th; } o2_t;

static inline su2_t su2_mul(su2_t a, su2_t b) {
    return (su2_t){
        a.a0*b.a0 - a.a1*b.a1 - a.a2*b.a2 - a.a3*b.a3,
        a.a0*b.a1 + a.a1*b.a0 + a.a2*b.a3 - a.a3*b.a2,
        a.a0*b.a2 - a.a1*b.a3 + a.a2*b.a0 + a.a3*b.a1,
        a.a0*b.a3 + a.a1*b.a2 - a.a2*b.a1 + a.a3*b.a0
    };
}
static inline su2_t su2_dag(su2_t a) { return (su2_t){a.a0, -a.a1, -a.a2, -a.a3}; }
static inline void su2_ad_rot(su2_t q, double R[3][3]) {
    double w = q.a0, x = q.a1, y = q.a2, z = q.a3;
    R[0][0] = 1.0 - 2.0*(y*y + z*z); R[0][1] = 2.0*(x*y - z*w);       R[0][2] = 2.0*(x*z + y*w);
    R[1][0] = 2.0*(x*y + z*w);       R[1][1] = 1.0 - 2.0*(x*x + z*z); R[1][2] = 2.0*(y*z - x*w);
    R[2][0] = 2.0*(x*z - y*w);       R[2][1] = 2.0*(y*z + x*w);       R[2][2] = 1.0 - 2.0*(x*x + y*y);
}
static inline o2_t o2_mul(o2_t a, o2_t b) {
    return (o2_t){ a.s ^ b.s, (b.s ? -a.th : a.th) + b.th };
}
static inline o2_t o2_inv(o2_t a) { return (o2_t){ a.s, a.s ? a.th : -a.th }; }

/* ======================= Isotropic L^4 Torus & E_cover Map ======================= */
typedef struct {
    int L, V, E, E_cov, E_rem;
    int *up, *dn, *coords;
    int *is_cov, *rem_of_full, *full_of_rem;
} lat4_ec_t;

static inline int l4_idx(int L, int x0, int x1, int x2, int x3) {
    int a0 = (x0 % L + L) % L, a1 = (x1 % L + L) % L;
    int a2 = (x2 % L + L) % L, a3 = (x3 % L + L) % L;
    return (((a0 * L + a1) * L + a2) * L + a3);
}

static void lat4_ec_init(lat4_ec_t *lat, int L) {
    lat->L = L; lat->V = L * L * L * L; lat->E = 4 * lat->V;
    lat->up = (int *)malloc((size_t)lat->E * sizeof(int));
    lat->dn = (int *)malloc((size_t)lat->E * sizeof(int));
    lat->coords = (int *)malloc((size_t)4 * lat->V * sizeof(int));
    lat->is_cov = (int *)calloc((size_t)lat->E, sizeof(int));
    lat->rem_of_full = (int *)malloc((size_t)lat->E * sizeof(int));
    lat->full_of_rem = (int *)malloc((size_t)lat->E * sizeof(int));
    for (int x0 = 0; x0 < L; x0++)
    for (int x1 = 0; x1 < L; x1++)
    for (int x2 = 0; x2 < L; x2++)
    for (int x3 = 0; x3 < L; x3++) {
        int id = l4_idx(L, x0, x1, x2, x3);
        lat->coords[4*id+0] = x0; lat->coords[4*id+1] = x1;
        lat->coords[4*id+2] = x2; lat->coords[4*id+3] = x3;
        int c[4] = {x0, x1, x2, x3};
        for (int mu = 0; mu < 4; mu++) {
            int cp[4] = {c[0], c[1], c[2], c[3]};
            int cm[4] = {c[0], c[1], c[2], c[3]};
            cp[mu] = (cp[mu] + 1) % L;
            cm[mu] = (cm[mu] + L - 1) % L;
            lat->up[4*id + mu] = l4_idx(L, cp[0], cp[1], cp[2], cp[3]);
            lat->dn[4*id + mu] = l4_idx(L, cm[0], cm[1], cm[2], cm[3]);
        }
        int mc = mu_cov_z2(x0, x1, x2, x3);
        lat->is_cov[4*id + mc] = 1;
    }
    int nr = 0, nc = 0;
    for (int u = 0; u < lat->E; u++) {
        if (lat->is_cov[u]) {
            lat->rem_of_full[u] = -1;
            nc++;
        } else {
            lat->rem_of_full[u] = nr;
            lat->full_of_rem[nr] = u;
            nr++;
        }
    }
    lat->E_cov = nc;
    lat->E_rem = nr;
}

static void lat4_ec_free(lat4_ec_t *lat) {
    free(lat->up); free(lat->dn); free(lat->coords);
    free(lat->is_cov); free(lat->rem_of_full); free(lat->full_of_rem);
}

void ecover_build_map_c(
    int L, int *out_is_cov /* [4*V] */, int *out_rem_of_full /* [4*V] */,
    int *out_full_of_rem /* [3*V] */, int *out_stats /* [6] */
) {
    lat4_ec_t lat; lat4_ec_init(&lat, L);
    memcpy(out_is_cov, lat.is_cov, (size_t)lat.E * sizeof(int));
    memcpy(out_rem_of_full, lat.rem_of_full, (size_t)lat.E * sizeof(int));
    memcpy(out_full_of_rem, lat.full_of_rem, (size_t)lat.E_rem * sizeof(int));

    int n_plaq = 0, n_hit1 = 0, min_deg = 999, max_deg = -1;
    for (int x = 0; x < lat.V; x++) {
        int deg = 0;
        for (int mu = 0; mu < 4; mu++) {
            if (!lat.is_cov[4*x + mu]) deg++;
            int xm = lat.dn[4*x + mu];
            if (!lat.is_cov[4*xm + mu]) deg++;
        }
        if (deg < min_deg) min_deg = deg;
        if (deg > max_deg) max_deg = deg;
        for (int a = 0; a < 4; a++)
        for (int c = a + 1; c < 4; c++) {
            int xpa = lat.up[4*x + a], xpc = lat.up[4*x + c];
            int h = lat.is_cov[4*x + a] + lat.is_cov[4*xpa + c]
                  + lat.is_cov[4*xpc + a] + lat.is_cov[4*x + c];
            n_plaq++;
            if (h == 1) n_hit1++;
        }
    }
    out_stats[0] = lat.E_cov;
    out_stats[1] = lat.E_rem;
    out_stats[2] = n_plaq;
    out_stats[3] = n_hit1;
    out_stats[4] = min_deg;
    out_stats[5] = max_deg;
    lat4_ec_free(&lat);
}

/* Fill the 6 staples (3 full-link indices + 3 orientations) of cover link (x, mu) */
static inline void fill_6_staples(
    const lat4_ec_t *lat, int x, int mu,
    int full_e[6][3], int sg[6][3]
) {
    int xpm = lat->up[4*x + mu];
    int m = 0;
    for (int nu = 0; nu < 4; nu++) {
        if (nu == mu) continue;
        int xpn = lat->up[4*x + nu];
        int xmn = lat->dn[4*x + nu];
        int xpmmn = lat->dn[4*xpm + nu];
        /* Forward staple: Wf = U(x+mu, nu) * U(x+nu, mu)^-1 * U(x, nu)^-1 */
        full_e[m][0] = 4*xpm + nu; sg[m][0] = +1;
        full_e[m][1] = 4*xpn + mu; sg[m][1] = -1;
        full_e[m][2] = 4*x   + nu; sg[m][2] = -1;
        m++;
        /* Backward staple: Wb = U(x+mu-nu, nu)^-1 * U(x-nu, mu)^-1 * U(x-nu, nu) */
        full_e[m][0] = 4*xpmmn + nu; sg[m][0] = -1;
        full_e[m][1] = 4*xmn   + mu; sg[m][1] = -1;
        full_e[m][2] = 4*xmn   + nu; sg[m][2] = +1;
        m++;
    }
}

/* ======================= SU(2) E_cover Effective Action & Exact Riemannian Hessian ======================= */
double su2_ecover_action_c(int L, double b, const double *U_full /* [4*4*V] */) {
    lat4_ec_t lat; lat4_ec_init(&lat, L);
    su2_t *U = (su2_t *)malloc((size_t)lat.E * sizeof(su2_t));
    for (int u = 0; u < lat.E; u++)
        U[u] = (su2_t){U_full[4*u+0], U_full[4*u+1], U_full[4*u+2], U_full[4*u+3]};

    double S_tot = 0.0;
    for (int x = 0; x < lat.V; x++) {
        int mu = mu_cov_z2(lat.coords[4*x+0], lat.coords[4*x+1], lat.coords[4*x+2], lat.coords[4*x+3]);
        int fe[6][3], sg[6][3];
        fill_6_staples(&lat, x, mu, fe, sg);
        double sig[4] = {0, 0, 0, 0};
        for (int m = 0; m < 6; m++) {
            su2_t s0 = (sg[m][0] == 1) ? U[fe[m][0]] : su2_dag(U[fe[m][0]]);
            su2_t s1 = (sg[m][1] == 1) ? U[fe[m][1]] : su2_dag(U[fe[m][1]]);
            su2_t s2 = (sg[m][2] == 1) ? U[fe[m][2]] : su2_dag(U[fe[m][2]]);
            su2_t W = su2_mul(su2_mul(s0, s1), s2);
            sig[0] += W.a0; sig[1] += W.a1; sig[2] += W.a2; sig[3] += W.a3;
        }
        double R = sqrt(sig[0]*sig[0] + sig[1]*sig[1] + sig[2]*sig[2] + sig[3]*sig[3]);
        double phi, g1u, g2u;
        su2_phi_g12_unit(b * R, &phi, &g1u, &g2u);
        S_tot -= phi;
    }
    free(U); lat4_ec_free(&lat);
    return S_tot;
}

void su2_ecover_hess_c(
    int L, double b, const double *U_full /* [4*4*V] */,
    double *out_S, double *out_H /* [3*E_rem * 3*E_rem] */, double *out_mean_R
) {
    lat4_ec_t lat; lat4_ec_init(&lat, L);
    int N = 3 * lat.E_rem;
    memset(out_H, 0, (size_t)N * (size_t)N * sizeof(double));
    su2_t *U = (su2_t *)malloc((size_t)lat.E * sizeof(su2_t));
    double (*AdU)[3][3] = (double (*)[3][3])malloc((size_t)lat.E * sizeof(double[3][3]));
    for (int u = 0; u < lat.E; u++) {
        U[u] = (su2_t){U_full[4*u+0], U_full[4*u+1], U_full[4*u+2], U_full[4*u+3]};
        su2_ad_rot(U[u], AdU[u]);
    }

    double S_tot = 0.0, R_sum = 0.0;
    double b2 = b * b, b4 = b2 * b2;

    for (int x = 0; x < lat.V; x++) {
        int mu = mu_cov_z2(lat.coords[4*x+0], lat.coords[4*x+1], lat.coords[4*x+2], lat.coords[4*x+3]);
        int fe[6][3], sg[6][3];
        fill_6_staples(&lat, x, mu, fe, sg);

        su2_t Wm[6];
        double M[6][3][3][3];
        double J[18][4][3];
        int rem_slot[18];
        su2_t Sig = {0.0, 0.0, 0.0, 0.0};

        for (int m = 0; m < 6; m++) {
            su2_t steps[3];
            for (int j = 0; j < 3; j++) {
                steps[j] = (sg[m][j] == 1) ? U[fe[m][j]] : su2_dag(U[fe[m][j]]);
                rem_slot[3*m + j] = lat.rem_of_full[fe[m][j]];
            }
            Wm[m] = su2_mul(su2_mul(steps[0], steps[1]), steps[2]);
            Sig.a0 += Wm[m].a0; Sig.a1 += Wm[m].a1; Sig.a2 += Wm[m].a2; Sig.a3 += Wm[m].a3;

            su2_t Rj[3];
            Rj[2] = (su2_t){1.0, 0.0, 0.0, 0.0};
            Rj[1] = steps[2];
            Rj[0] = su2_mul(steps[1], steps[2]);

            for (int j = 0; j < 3; j++) {
                double Ri[3][3];
                su2_ad_rot(su2_dag(Rj[j]), Ri);
                if (sg[m][j] == 1) {
                    memcpy(M[m][j], Ri, sizeof(Ri));
                } else {
                    int ef = fe[m][j];
                    for (int r = 0; r < 3; r++)
                    for (int col = 0; col < 3; col++) {
                        double acc = 0.0;
                        for (int k = 0; k < 3; k++) acc -= Ri[r][k] * AdU[ef][k][col];
                        M[m][j][r][col] = acc;
                    }
                }
                /* 4x3 Jacobian J[3m+j][:, c] = Wm[m] * (0, M[m][j][:, c]) */
                int sl = 3*m + j;
                for (int col = 0; col < 3; col++) {
                    su2_t p = {0.0, M[m][j][0][col], M[m][j][1][col], M[m][j][2][col]};
                    su2_t dW = su2_mul(Wm[m], p);
                    J[sl][0][col] = dW.a0;
                    J[sl][1][col] = dW.a1;
                    J[sl][2][col] = dW.a2;
                    J[sl][3][col] = dW.a3;
                }
            }
        }

        double R = sqrt(Sig.a0*Sig.a0 + Sig.a1*Sig.a1 + Sig.a2*Sig.a2 + Sig.a3*Sig.a3);
        R_sum += R;
        double phi, g1u, g2u;
        su2_phi_g12_unit(b * R, &phi, &g1u, &g2u);
        S_tot -= phi;
        double g1 = b2 * g1u;
        double g2 = b4 * g2u;

        /* Precompute a[sl][c] = <Sig, J[sl][:, c]> for all 18 slots */
        double a_dot[18][3];
        for (int sl = 0; sl < 18; sl++) {
            for (int col = 0; col < 3; col++) {
                a_dot[sl][col] = Sig.a0 * J[sl][0][col] + Sig.a1 * J[sl][1][col]
                               + Sig.a2 * J[sl][2][col] + Sig.a3 * J[sl][3][col];
            }
        }

        /* Piece 1: g1 * (J_p^T J_q) + g2 * (a_p a_q^T) over all 18x18 slot pairs */
        for (int p = 0; p < 18; p++) {
            int r0 = 3 * rem_slot[p];
            for (int q = 0; q < 18; q++) {
                int c0 = 3 * rem_slot[q];
                for (int r = 0; r < 3; r++)
                for (int col = 0; col < 3; col++) {
                    double jj = J[p][0][r]*J[q][0][col] + J[p][1][r]*J[q][1][col]
                              + J[p][2][r]*J[q][2][col] + J[p][3][r]*J[q][3][col];
                    out_H[(size_t)(r0 + r) * N + (c0 + col)] += g1 * jj + g2 * a_dot[p][r] * a_dot[q][col];
                }
            }
        }

        /* Piece 2: g1 * <Sig, ddot W_m> for each staple m = 0..5 */
        for (int m = 0; m < 6; m++) {
            su2_t qm = su2_mul(su2_dag(Wm[m]), Sig);
            double wm = qm.a0;
            double Su[3][3] = {
                { 0.0,    qm.a3, -qm.a2},
                {-qm.a3,  0.0,    qm.a1},
                { qm.a2, -qm.a1,  0.0  }
            };
            for (int j = 0; j < 3; j++)
            for (int k = 0; k < 3; k++) {
                double blk[3][3];
                for (int r = 0; r < 3; r++)
                for (int col = 0; col < 3; col++) {
                    double acc = 0.0;
                    for (int t = 0; t < 3; t++) acc += M[m][j][t][r] * M[m][k][t][col];
                    blk[r][col] = -g1 * wm * acc;
                }
                if (j < k) {
                    double tmp[3][3];
                    for (int r = 0; r < 3; r++)
                    for (int col = 0; col < 3; col++) {
                        double acc = 0.0;
                        for (int t = 0; t < 3; t++) acc += Su[r][t] * M[m][k][t][col];
                        tmp[r][col] = acc;
                    }
                    for (int r = 0; r < 3; r++)
                    for (int col = 0; col < 3; col++) {
                        double acc = 0.0;
                        for (int t = 0; t < 3; t++) acc += M[m][j][t][r] * tmp[t][col];
                        blk[r][col] += g1 * acc;
                    }
                } else if (j > k) {
                    double tmp[3][3];
                    for (int r = 0; r < 3; r++)
                    for (int col = 0; col < 3; col++) {
                        double acc = 0.0;
                        for (int t = 0; t < 3; t++) acc += Su[r][t] * M[m][j][t][col];
                        tmp[r][col] = acc;
                    }
                    for (int r = 0; r < 3; r++)
                    for (int col = 0; col < 3; col++) {
                        double acc = 0.0;
                        for (int t = 0; t < 3; t++) acc += M[m][k][t][r] * tmp[t][col];
                        blk[col][r] += g1 * acc;
                    }
                }
                int r0 = 3 * rem_slot[3*m + j];
                int c0 = 3 * rem_slot[3*m + k];
                for (int r = 0; r < 3; r++)
                for (int col = 0; col < 3; col++)
                    out_H[(size_t)(r0 + r) * N + (c0 + col)] += blk[r][col];
            }
        }
    }

    for (int i = 0; i < N; i++)
    for (int j = i + 1; j < N; j++) {
        double avg = 0.5 * (out_H[(size_t)i * N + j] + out_H[(size_t)j * N + i]);
        out_H[(size_t)i * N + j] = avg;
        out_H[(size_t)j * N + i] = avg;
    }
    *out_S = S_tot;
    *out_mean_R = R_sum / (double)lat.V;
    free(U); free(AdU); lat4_ec_free(&lat);
}

/* ======================= U(1) E_cover Effective Action & Exact Hessian ======================= */
double u1_ecover_action_c(int L, double b, const double *th_full /* [4*V] */) {
    lat4_ec_t lat; lat4_ec_init(&lat, L);
    double S_tot = 0.0;
    for (int x = 0; x < lat.V; x++) {
        int mu = mu_cov_z2(lat.coords[4*x+0], lat.coords[4*x+1], lat.coords[4*x+2], lat.coords[4*x+3]);
        int fe[6][3], sg[6][3];
        fill_6_staples(&lat, x, mu, fe, sg);
        double sx = 0.0, sy = 0.0;
        for (int m = 0; m < 6; m++) {
            double alpha = sg[m][0]*th_full[fe[m][0]] + sg[m][1]*th_full[fe[m][1]] + sg[m][2]*th_full[fe[m][2]];
            sx += cos(alpha); sy += sin(alpha);
        }
        double R = sqrt(sx*sx + sy*sy);
        double lI0, g1u, g2u;
        u1_phi_g12_unit(b * R, &lI0, &g1u, &g2u);
        S_tot -= lI0;
    }
    lat4_ec_free(&lat);
    return S_tot;
}

void u1_ecover_hess_c(
    int L, double b, const double *th_full /* [4*V] */,
    double *out_S, double *out_H /* [E_rem * E_rem] */, double *out_mean_R
) {
    lat4_ec_t lat; lat4_ec_init(&lat, L);
    int N = lat.E_rem;
    memset(out_H, 0, (size_t)N * (size_t)N * sizeof(double));
    double S_tot = 0.0, R_sum = 0.0;
    double b2 = b * b, b4 = b2 * b2;

    for (int x = 0; x < lat.V; x++) {
        int mu = mu_cov_z2(lat.coords[4*x+0], lat.coords[4*x+1], lat.coords[4*x+2], lat.coords[4*x+3]);
        int fe[6][3], sg[6][3];
        fill_6_staples(&lat, x, mu, fe, sg);
        double ca[6], sa[6], sx = 0.0, sy = 0.0;
        int re[18];
        double dsx[18], dsy[18];

        for (int m = 0; m < 6; m++) {
            double alpha = sg[m][0]*th_full[fe[m][0]] + sg[m][1]*th_full[fe[m][1]] + sg[m][2]*th_full[fe[m][2]];
            ca[m] = cos(alpha); sa[m] = sin(alpha);
            sx += ca[m]; sy += sa[m];
            for (int j = 0; j < 3; j++) {
                int sl = 3*m + j;
                re[sl] = lat.rem_of_full[fe[m][j]];
                double sgn = (double)sg[m][j];
                dsx[sl] = -sa[m] * sgn;
                dsy[sl] =  ca[m] * sgn;
            }
        }
        double R = sqrt(sx*sx + sy*sy);
        R_sum += R;
        double lI0, g1u, g2u;
        u1_phi_g12_unit(b * R, &lI0, &g1u, &g2u);
        S_tot -= lI0;
        double g1 = b2 * g1u, g2 = b4 * g2u;

        double adot[18];
        for (int sl = 0; sl < 18; sl++) adot[sl] = sx * dsx[sl] + sy * dsy[sl];

        /* Piece 1: g1 * (dsx_p dsx_q + dsy_p dsy_q) + g2 * adot_p adot_q */
        for (int p = 0; p < 18; p++)
        for (int q = 0; q < 18; q++) {
            out_H[(size_t)re[p] * N + re[q]] +=
                g1 * (dsx[p]*dsx[q] + dsy[p]*dsy[q]) + g2 * adot[p] * adot[q];
        }
        /* Piece 2: g1 * <Sig, ddot Sig> = -g1 * sum_m (sx*ca[m] + sy*sa[m]) * dalpha_m^2 */
        for (int m = 0; m < 6; m++) {
            double coeff = -g1 * (sx * ca[m] + sy * sa[m]);
            for (int j = 0; j < 3; j++)
            for (int k = 0; k < 3; k++) {
                out_H[(size_t)re[3*m + j] * N + re[3*m + k]] += coeff * (double)(sg[m][j] * sg[m][k]);
            }
        }
    }

    for (int i = 0; i < N; i++)
    for (int j = i + 1; j < N; j++) {
        double avg = 0.5 * (out_H[(size_t)i * N + j] + out_H[(size_t)j * N + i]);
        out_H[(size_t)i * N + j] = avg;
        out_H[(size_t)j * N + i] = avg;
    }
    *out_S = S_tot;
    *out_mean_R = R_sum / (double)lat.V;
    lat4_ec_free(&lat);
}

/* ======================= TRUE O(2) E_cover Effective Action & Exact Log-Sum-Exp Hessian ======================= */
static inline void o2_staple_eval(
    const o2_t *U, const int fe[3], const int sg[3],
    int *out_s, double *out_alpha, double dalpha[3]
) {
    o2_t steps[3];
    for (int j = 0; j < 3; j++)
        steps[j] = (sg[j] == 1) ? U[fe[j]] : o2_inv(U[fe[j]]);
    o2_t W = o2_mul(o2_mul(steps[0], steps[1]), steps[2]);
    *out_s = W.s;
    *out_alpha = W.th;
    for (int j = 0; j < 3; j++) {
        int suf_s = 0;
        for (int k = j + 1; k < 3; k++) suf_s ^= steps[k].s;
        double loc = (sg[j] == 1) ? 1.0 : (steps[j].s ? 1.0 : -1.0);
        dalpha[j] = suf_s ? -loc : loc;
    }
}

double o2_ecover_action_c(int L, double b, const double *o2_full /* [2*4*V] */) {
    lat4_ec_t lat; lat4_ec_init(&lat, L);
    o2_t *U = (o2_t *)malloc((size_t)lat.E * sizeof(o2_t));
    for (int u = 0; u < lat.E; u++) {
        U[u].s  = (o2_full[2*u+0] > 0.5) ? 1 : 0;
        U[u].th = o2_full[2*u+1];
    }
    double S_tot = 0.0;
    for (int x = 0; x < lat.V; x++) {
        int mu = mu_cov_z2(lat.coords[4*x+0], lat.coords[4*x+1], lat.coords[4*x+2], lat.coords[4*x+3]);
        int fe[6][3], sg[6][3];
        fill_6_staples(&lat, x, mu, fe, sg);
        double sx[2] = {0.0, 0.0}, sy[2] = {0.0, 0.0};
        for (int m = 0; m < 6; m++) {
            int sm; double alpha, da[3];
            o2_staple_eval(U, fe[m], sg[m], &sm, &alpha, da);
            sx[sm] += cos(alpha); sy[sm] += sin(alpha);
        }
        double R0 = sqrt(sx[0]*sx[0] + sy[0]*sy[0]);
        double R1 = sqrt(sx[1]*sx[1] + sy[1]*sy[1]);
        double l0, l1, t1, t2;
        u1_phi_g12_unit(b * R0, &l0, &t1, &t2);
        u1_phi_g12_unit(b * R1, &l1, &t1, &t2);
        double mx = (l0 > l1) ? l0 : l1;
        double lse = mx + log(0.5 * (exp(l0 - mx) + exp(l1 - mx)));
        S_tot -= lse;
    }
    free(U); lat4_ec_free(&lat);
    return S_tot;
}

void o2_ecover_hess_c(
    int L, double b, const double *o2_full /* [2*4*V] */,
    double *out_S, double *out_H /* [E_rem * E_rem] */, double *out_mean_R
) {
    lat4_ec_t lat; lat4_ec_init(&lat, L);
    int N = lat.E_rem;
    memset(out_H, 0, (size_t)N * (size_t)N * sizeof(double));
    o2_t *U = (o2_t *)malloc((size_t)lat.E * sizeof(o2_t));
    for (int u = 0; u < lat.E; u++) {
        U[u].s  = (o2_full[2*u+0] > 0.5) ? 1 : 0;
        U[u].th = o2_full[2*u+1];
    }

    double S_tot = 0.0, R_sum = 0.0;
    double b2 = b * b, b4 = b2 * b2;

    for (int x = 0; x < lat.V; x++) {
        int mu = mu_cov_z2(lat.coords[4*x+0], lat.coords[4*x+1], lat.coords[4*x+2], lat.coords[4*x+3]);
        int fe[6][3], sg[6][3];
        fill_6_staples(&lat, x, mu, fe, sg);

        int sm[6], re[18];
        double ca[6], sa[6], da[6][3];
        double sx[2] = {0.0, 0.0}, sy[2] = {0.0, 0.0};
        double dsx[2][18], dsy[2][18];
        memset(dsx, 0, sizeof(dsx));
        memset(dsy, 0, sizeof(dsy));

        for (int m = 0; m < 6; m++) {
            double alpha;
            o2_staple_eval(U, fe[m], sg[m], &sm[m], &alpha, da[m]);
            ca[m] = cos(alpha); sa[m] = sin(alpha);
            int s = sm[m];
            sx[s] += ca[m]; sy[s] += sa[m];
            for (int j = 0; j < 3; j++) {
                int sl = 3*m + j;
                re[sl] = lat.rem_of_full[fe[m][j]];
                dsx[s][sl] = -sa[m] * da[m][j];
                dsy[s][sl] =  ca[m] * da[m][j];
            }
        }

        double R[2], lI[2], g1[2], g2[2];
        for (int s = 0; s < 2; s++) {
            R[s] = sqrt(sx[s]*sx[s] + sy[s]*sy[s]);
            double g1u, g2u;
            u1_phi_g12_unit(b * R[s], &lI[s], &g1u, &g2u);
            g1[s] = b2 * g1u;
            g2[s] = b4 * g2u;
        }
        double mx = (lI[0] > lI[1]) ? lI[0] : lI[1];
        double e0 = exp(lI[0] - mx), e1 = exp(lI[1] - mx);
        double w[2] = { e0 / (e0 + e1), e1 / (e0 + e1) };
        S_tot -= mx + log(0.5 * (e0 + e1));
        R_sum += w[0] * R[0] + w[1] * R[1];

        /* Gradients of f_0 and f_1 on the 18 slots: grad_s[sl] = g1[s] * <Sig_s, dSig_s[sl]> */
        double adot[2][18], grad_diff[18];
        for (int sl = 0; sl < 18; sl++) {
            adot[0][sl] = sx[0] * dsx[0][sl] + sy[0] * dsy[0][sl];
            adot[1][sl] = sx[1] * dsx[1][sl] + sy[1] * dsy[1][sl];
            grad_diff[sl] = g1[0] * adot[0][sl] - g1[1] * adot[1][sl];
        }

        /* Weighted sum w_0 H_0 + w_1 H_1 - w_0 w_1 (g_0 - g_1)(g_0 - g_1)^T */
        double w01 = w[0] * w[1];
        for (int p = 0; p < 18; p++)
        for (int q = 0; q < 18; q++) {
            double val = -w01 * grad_diff[p] * grad_diff[q];
            for (int s = 0; s < 2; s++) {
                val += w[s] * (g1[s] * (dsx[s][p]*dsx[s][q] + dsy[s][p]*dsy[s][q])
                             + g2[s] * adot[s][p] * adot[s][q]);
            }
            out_H[(size_t)re[p] * N + re[q]] += val;
        }
        for (int m = 0; m < 6; m++) {
            int s = sm[m];
            double coeff = -w[s] * g1[s] * (sx[s] * ca[m] + sy[s] * sa[m]);
            for (int j = 0; j < 3; j++)
            for (int k = 0; k < 3; k++) {
                out_H[(size_t)re[3*m + j] * N + re[3*m + k]] += coeff * da[m][j] * da[m][k];
            }
        }
    }

    for (int i = 0; i < N; i++)
    for (int j = i + 1; j < N; j++) {
        double avg = 0.5 * (out_H[(size_t)i * N + j] + out_H[(size_t)j * N + i]);
        out_H[(size_t)i * N + j] = avg;
        out_H[(size_t)j * N + i] = avg;
    }
    *out_S = S_tot;
    *out_mean_R = R_sum / (double)lat.V;
    free(U); lat4_ec_free(&lat);
}
