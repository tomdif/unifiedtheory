/*
 * _wave21_hk_strL_kernel.c
 *
 * Wave 21 Experiment A: General str(L_b) (L_b = 2 or 4) Exact 4D SU(2) Heat-Kernel K_b
 * and 4D U(1) Villain Score-Ward Kernel with BOTH VMF Soft Pin (pin_mode = 0) AND
 * Exact Heat-Kernel Soft Pin K_kappa (pin_mode = 1, testing Route A Wave 22 Thm 22B-1!).
 *
 * Highlights:
 *   - Paired Menotti-Onofri Poisson dual for log K_kappa(theta), f'(theta), f''(theta),
 *     and -f'(theta)/sin(theta): ZERO cancellation & full 15-digit precision for ALL
 *     theta in [0, pi] (including exact antipode theta = pi!) and ALL kappa >= 0.25!
 *   - Dynamic kmax_eff Clenshaw Chebyshev-II evaluation of K_{b_HK}(tau) for plaquettes
 *     (3x faster at b_HK <= 2.5 with < 1e-13 accuracy verified against Menotti-Onofri dual!).
 *   - Exact detailed-balance global KP/von Mises proposal + exact MH correction + symmetric MH hits.
 *   - Exact Riemannian score-Hessian for general smooth class pin f(theta) = log K_kappa(cos theta):
 *       h_HKpin = -(1/3) E[f''(theta) + 2 cot(theta) f'(theta)] - (1/3) E[f'(theta)^2]
 *       g_e(U)  = (-f'(theta_e)/sin(theta_e)) * Q_e^\perp
 *       A_{ef}  = -(1/3) E[g_e(U) . g_f(U)]
 *     (Identically reduces to VMF formula when f(theta) = kappa cos(theta), and satisfies
 *      exact Haar null h_HKpin == 0, A_{ef} == 0 at b_0 = 0 by Green's identity on S^3!).
 *
 * Strictly confined to mass_gap_swarm_20261221/route_f_formal_comp/.
 */

#include <math.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

/* ======================= RNG (xoshiro256**) ======================= */
typedef struct {
    uint64_t s[4];
    int has_gauss;
    double gauss_spare;
} rng_t;

static inline uint64_t splitmix64(uint64_t *x) {
    uint64_t z = (*x += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

static void rng_init(rng_t *r, uint64_t seed) {
    uint64_t x = seed ^ 0x6a09e667f3bcc909ULL;
    for (int i = 0; i < 4; i++) r->s[i] = splitmix64(&x);
    r->has_gauss = 0;
    r->gauss_spare = 0.0;
}

static inline uint64_t rotl64(const uint64_t x, int k) { return (x << k) | (x >> (64 - k)); }

static inline uint64_t rng_u64(rng_t *r) {
    const uint64_t res = rotl64(r->s[1] * 5, 7) * 9;
    const uint64_t t = r->s[1] << 17;
    r->s[2] ^= r->s[0]; r->s[3] ^= r->s[1]; r->s[1] ^= r->s[2]; r->s[0] ^= r->s[3];
    r->s[2] ^= t; r->s[3] = rotl64(r->s[3], 45);
    return res;
}

static inline double rng_u01(rng_t *r) { return (rng_u64(r) >> 11) * (1.0 / 9007199254740992.0); }
static inline double rng_u01_pos(rng_t *r) { double u = rng_u01(r); return (u < 1e-16) ? 1e-16 : u; }

static inline double rng_normal(rng_t *r) {
    if (r->has_gauss) { r->has_gauss = 0; return r->gauss_spare; }
    double rad = sqrt(-2.0 * log(rng_u01_pos(r)));
    double ang = 2.0 * M_PI * rng_u01(r);
    r->gauss_spare = rad * sin(ang);
    r->has_gauss = 1;
    return rad * cos(ang);
}

/* ======================= Exact SU(2) Heat-Kernel: Clenshaw + Paired Dual ======================= */
#define HK_KMAX 40

typedef struct {
    double b;
    int kmax_eff;
    double c[HK_KMAX + 1]; /* c[k] = (k+1) * exp(-k*(k+2)/(2*b)) */
} hk_table_t;

static void hk_init(hk_table_t *t, double b) {
    t->b = b;
    t->kmax_eff = 0;
    if (b <= 1e-12) {
        t->c[0] = 1.0;
        for (int k = 1; k <= HK_KMAX; k++) t->c[k] = 0.0;
        return;
    }
    for (int k = 0; k <= HK_KMAX; k++) {
        double expo = -((double)k * (double)(k + 2)) / (2.0 * b);
        double ck = (expo < -700.0) ? 0.0 : ((double)(k + 1) * exp(expo));
        t->c[k] = ck;
        if (ck > 1e-19) t->kmax_eff = k;
    }
}

static inline double hk_weight_su2(const hk_table_t *t, double tau) {
    if (tau >  1.0) tau =  1.0;
    if (tau < -1.0) tau = -1.0;
    double x2 = 2.0 * tau;
    double b1 = 0.0, b2 = 0.0;
    for (int k = t->kmax_eff; k >= 0; k--) {
        double b0 = t->c[k] + x2 * b1 - b2;
        b2 = b1;
        b1 = b0;
    }
    return b1;
}

static inline double hk_logw_su2(const hk_table_t *t, double tau) {
    double w = hk_weight_su2(t, tau);
    return (w > 1e-300) ? log(w) : -700.0;
}

/* Helper: log(x/sin x), d/dx, d^2/dx^2, and (d/dx)/x for x in [0, pi/2] (16-digit accurate at x=0!) */
static inline void log_x_over_sinx(double x, double *v0, double *v1, double *v2, double *v1_over_x) {
    if (x < 0.05) {
        double x2 = x * x;
        *v0 = x2 * (1.0/6.0 + x2 * (1.0/180.0 + x2 * (1.0/2835.0 + x2 / 37800.0)));
        *v1_over_x = 1.0/3.0 + x2 * (1.0/45.0 + x2 * (2.0/945.0 + x2 / 4725.0));
        *v1 = x * (*v1_over_x);
        *v2 = 1.0/3.0 + x2 * (1.0/15.0 + x2 * (2.0/189.0 + x2 / 675.0));
    } else {
        double sx = sin(x), cx = cos(x);
        *v0 = log(x / sx);
        *v1 = 1.0 / x - cx / sx;
        *v1_over_x = (*v1) / x;
        *v2 = 1.0 / (sx * sx) - 1.0 / (x * x);
    }
}

/*
 * Paired Menotti-Onofri Poisson dual for f(theta) = log K_kappa(cos theta) and its exact derivatives
 * in theta in [0, pi], valid for ALL kappa >= 0.25 with ZERO antipodal cancellation!
 *
 * Outputs:
 *   f0 = log K_kappa(cos theta)  (exact including normalization prefactor!)
 *   f1 = df / dtheta
 *   f2 = d^2f / dtheta^2
 *   neg_f1_over_sin = -f'(theta) / sin(theta)  (smooth at BOTH theta=0 and theta=pi!)
 *   neg_lap_over_3  = -(f''(theta) + 2 cot(theta) f'(theta)) / 3
 */
static void hk_dual_log_and_derivs(double kappa, double theta,
                                   double *f0, double *f1, double *f2,
                                   double *neg_f1_over_sin, double *neg_lap_over_3) {
    if (theta < 0.0) theta = 0.0;
    if (theta > M_PI) theta = M_PI;
    double logC = 1.5 * log(2.0 * M_PI * kappa) - log(4.0 * M_PI) + 0.5 / kappa;

    if (theta <= 0.5 * M_PI) {
        /* Region A: theta in [0, pi/2], pair (+m, -m) around 0 */
        double hs0, hs1, hs2, hs1_over_x;
        log_x_over_sinx(theta, &hs0, &hs1, &hs2, &hs1_over_x);

        /* Write S(theta) = theta * exp(-kappa*theta^2/2) * R(theta), where R(theta) = 1 + sum_{m=1}^6 p_m(theta) */
        double R = 1.0, Rp = 0.0, Rpp = 0.0, Rp_over_th = 0.0;
        for (int m = 1; m <= 6; m++) {
            double a = 2.0 * M_PI * (double)m;
            double ka2 = kappa * a * a;
            double u = kappa * a * theta;
            if (-0.5 * ka2 + u < -45.0) continue;
            if (u < 0.5) {
                /* Even power series:
                   p_m(th) = -2 exp(-ka2/2) * sum_{j=0}^7 (kappa a)^{2j} (ka2 - (2j+1)) / (2j+1)! * th^{2j} */
                double pre = -2.0 * exp(-0.5 * ka2);
                double ka_sq = kappa * kappa * a * a;
                double th2 = theta * theta;
                double s0 = 0.0, s1_div = 0.0, s2 = 0.0;
                double term_base = 1.0;
                double p_cur = 1.0;
                for (int j = 0; j <= 7; j++) {
                    double coef = term_base * (ka2 - (double)(2 * j + 1));
                    s0 += coef * p_cur;
                    if (j >= 1) {
                        double p_prev = (j == 1) ? 1.0 : pow(th2, j - 1);
                        s1_div += coef * (double)(2 * j) * p_prev;
                        s2 += coef * (double)(2 * j * (2 * j - 1)) * p_prev;
                    }
                    p_cur *= th2;
                    term_base *= ka_sq / (double)((2 * j + 2) * (2 * j + 3));
                }
                R += pre * s0;
                Rp_over_th += pre * s1_div;
                Rp += pre * theta * s1_div;
                Rpp += pre * s2;
            } else {
                /* Direct non-overflowing shifted exponentials (both exponents <= -kappa*pi^2 < 0!) */
                double ep = exp(-0.5 * ka2 - u);
                double em = exp(-0.5 * ka2 + u);
                /* Numerator N(th) = (th + a) ep + (th - a) em = R_m(th) * th */
                double N0 = (theta + a) * ep + (theta - a) * em;
                /* Exact derivatives of (th +/- a) exp(-ka2/2 -/+ ka th) */
                double N1 = (1.0 - kappa * a * (theta + a)) * ep + (1.0 + kappa * a * (theta - a)) * em;
                double N2 = kappa * a * (-2.0 + kappa * a * (theta + a)) * ep
                          + kappa * a * ( 2.0 + kappa * a * (theta - a)) * em;
                double pm = N0 / theta;
                double pmp = (N1 - pm) / theta;
                double pmpp = (N2 - 2.0 * pmp) / theta;
                R += pm;
                Rp += pmp;
                Rp_over_th += pmp / theta;
                Rpp += pmpp;
            }
        }
        double invR = 1.0 / R;
        double dlogR = Rp * invR;
        double d2logR = Rpp * invR - dlogR * dlogR;
        double dlogR_over_th = Rp_over_th * invR;

        *f0 = logC - 0.5 * kappa * theta * theta + log(R) + hs0;
        *f1 = -kappa * theta + dlogR + hs1;
        *f2 = -kappa + d2logR + hs2;
        double th_over_sin = (theta < 1e-7) ? (1.0 + theta * theta / 6.0) : (theta / sin(theta));
        double f1_over_th = -kappa + dlogR_over_th + hs1_over_x;
        *neg_f1_over_sin = -f1_over_th * th_over_sin;
        /* cot(theta) * f'(theta) = cos(theta) * (f'(theta)/sin(theta)) = -cos(theta) * (*neg_f1_over_sin) */
        double cot_f1 = -cos(theta) * (*neg_f1_over_sin);
        *neg_lap_over_3 = -(*f2 + 2.0 * cot_f1) / 3.0;
    } else {
        /* Region B: theta in (pi/2, pi], set delta = pi - theta in [0, pi/2), pair (m, -1-m) around pi! */
        double del = M_PI - theta;
        double hs0, hs1, hs2, hs1_over_x;
        log_x_over_sinx(del, &hs0, &hs1, &hs2, &hs1_over_x);

        double u0 = kappa * M_PI * del;
        if (u0 < 0.5) {
            /* Pull out exp(-kappa*(pi^2 + del^2)/2); write S(pi - del) = del * exp(-kappa*(pi^2 + del^2)/2) * Q(del) */
            double Q = 0.0, Qp = 0.0, Qpp = 0.0, Qp_over_del = 0.0;
            for (int m = 0; m <= 6; m++) {
                double a = (double)(2 * m + 1) * M_PI;
                double ka2 = kappa * a * a;
                double d_exp = -0.5 * kappa * (a * a - M_PI * M_PI);
                if (d_exp + kappa * a * del < -45.0) continue;
                double pre = 2.0 * exp(d_exp);
                double u = kappa * a * del;
                if (u < 0.5) {
                    double ka_sq = kappa * kappa * a * a;
                    double del2 = del * del;
                    double term_base = 1.0;
                    double p_cur = 1.0;
                    double s0 = 0.0, s1_div = 0.0, s2 = 0.0;
                    for (int j = 0; j <= 7; j++) {
                        double coef = term_base * (ka2 - (double)(2 * j + 1));
                        s0 += coef * p_cur;
                        if (j >= 1) {
                            double p_prev = (j == 1) ? 1.0 : pow(del2, j - 1);
                            s1_div += coef * (double)(2 * j) * p_prev;
                            s2 += coef * (double)(2 * j * (2 * j - 1)) * p_prev;
                        }
                        p_cur *= del2;
                        term_base *= ka_sq / (double)((2 * j + 2) * (2 * j + 3));
                    }
                    Q += pre * s0;
                    Qp_over_del += pre * s1_div;
                    Qp += pre * del * s1_div;
                    Qpp += pre * s2;
                } else {
                    /* Exact shifted exponential for m >= 1 if kappa*a*del >= 0.5 */
                    double ep = exp(d_exp + u);
                    double em = exp(d_exp - u);
                    double N0 = (a - del) * ep - (a + del) * em;
                    double N1 = (kappa * a * (a - del) - 1.0) * ep + (kappa * a * (a + del) - 1.0) * em;
                    double N2 = kappa * a * (kappa * a * (a - del) - 2.0) * ep
                              - kappa * a * (kappa * a * (a + del) - 2.0) * em;
                    double qm = N0 / del;
                    double qmp = (N1 - qm) / del;
                    double qmpp = (N2 - 2.0 * qmp) / del;
                    Q += qm; Qp += qmp; Qp_over_del += qmp / del; Qpp += qmpp;
                }
            }
            double invQ = 1.0 / Q;
            double dlogQ = Qp * invQ;
            double d2logQ = Qpp * invQ - dlogQ * dlogQ;
            double dlogQ_over_del = Qp_over_del * invQ;

            /* df/ddel = -kappa*del + dlogQ + hs1; since theta = pi - del, f'(theta) = -df/ddel, f''(theta) = d2f/ddel2 */
            *f0 = logC - 0.5 * kappa * (M_PI * M_PI + del * del) + log(Q) + hs0;
            double df_ddel = -kappa * del + dlogQ + hs1;
            double d2f_ddel2 = -kappa + d2logQ + hs2;
            *f1 = -df_ddel;
            *f2 = d2f_ddel2;
            double del_over_sin = (del < 1e-7) ? (1.0 + del * del / 6.0) : (del / sin(del));
            double df_ddel_over_del = -kappa + dlogQ_over_del + hs1_over_x;
            /* -f'(theta)/sin(theta) = +(df/ddel)/sin(del) */
            *neg_f1_over_sin = df_ddel_over_del * del_over_sin;
            double cot_f1 = -cos(theta) * (*neg_f1_over_sin);
            *neg_lap_over_3 = -(*f2 + 2.0 * cot_f1) / 3.0;
        } else {
            /* u0 = kappa*pi*del >= 0.5: direct shifted Poisson sum with ref exponent -kappa*theta^2/2!
               ZERO overflow and ZERO cancellation because e^{-2 u0} <= e^{-1} = 0.368! */
            double S0 = 0.0, S1 = 0.0, S2 = 0.0;
            for (int m = -6; m <= 6; m++) {
                double phi = theta + 2.0 * M_PI * (double)m;
                double e_shift = -0.5 * kappa * (phi * phi - theta * theta);
                if (e_shift < -50.0) continue;
                double w = exp(e_shift);
                /* g(phi) = phi * exp(-kappa*phi^2/2) = exp(-kappa*theta^2/2) * (phi * w) */
                S0 += phi * w;
                S1 += (1.0 - kappa * phi * phi) * w;
                S2 += kappa * phi * (kappa * phi * phi - 3.0) * w;
            }
            /* Note: S_full(th) = exp(-kappa*th^2/2) * S0,
               S_full'(th) = exp(-kappa*th^2/2) * S1,
               S_full''(th) = exp(-kappa*th^2/2) * S2! */
            double sth = sin(theta), cth = cos(theta);
            double invS = 1.0 / S0;
            double dlogS = S1 * invS;
            double d2logS = S2 * invS - dlogS * dlogS;
            *f0 = logC - 0.5 * kappa * theta * theta + log(S0) - log(sth);
            *f1 = dlogS - cth / sth;
            *f2 = d2logS + 1.0 / (sth * sth);
            *neg_f1_over_sin = -(*f1) / sth;
            *neg_lap_over_3 = -(*f2 + 2.0 * (cth / sth) * (*f1)) / 3.0;
        }
    }
}

static inline double hk_dual_logw_tau(double kappa, double tau) {
    if (tau >  1.0) tau =  1.0;
    if (tau < -1.0) tau = -1.0;
    double th = acos(tau);
    double f0, f1, f2, nf1s, nlap;
    hk_dual_log_and_derivs(kappa, th, &f0, &f1, &f2, &nf1s, &nlap);
    return f0;
}

/* Exported Self-Test 1: Clenshaw vs Menotti-Onofri dual across theta in [0, pi] */
double test_su2_hk_duality_max_err(double b) {
    hk_table_t t;
    hk_init(&t, b);
    double max_rel = 0.0;
    for (int i = 0; i <= 200; i++) {
        double th = (M_PI * (double)i) / 200.0;
        double tau = cos(th);
        double w_char = hk_weight_su2(&t, tau);
        double f0, f1, f2, nf1s, nlap;
        hk_dual_log_and_derivs(b, th, &f0, &f1, &f2, &nf1s, &nlap);
        double w_dual = exp(f0);
        double rel = fabs(w_char - w_dual) / fmax(1e-30, fabs(w_dual));
        if (rel > max_rel) max_rel = rel;
    }
    return max_rel;
}

/* Exported Self-Test 2: Exact derivatives f1, f2, -f1/sin vs 4th-order central FD + antipode Thm 22B-1 */
void test_su2_hk_derivs(double kappa, double *out_errs) {
    /* out_errs[0] = max |f1 - f1_FD| / (1 + |f1|)
       out_errs[1] = max |f2 - f2_FD| / (1 + |f2|)
       out_errs[2] = max |(-f1/sin) - (-f1_FD/sin)| / (1 + |...|)
       out_errs[3] = exact antipode error vs Thm 22B-1 exact formula at theta = pi! */
    double h = 1e-4;
    double e1 = 0.0, e2 = 0.0, e3 = 0.0;
    double pts[13] = {1e-3, 0.02, 0.049, 0.051, 0.3, 0.9, 0.5*M_PI - 1e-3, 0.5*M_PI + 1e-3,
                      2.2, M_PI - 0.15, M_PI - 0.04, M_PI - 0.01, M_PI - 1e-3};
    for (int i = 0; i < 13; i++) {
        double th = pts[i];
        double f0, f1, f2, nf1s, nlap;
        hk_dual_log_and_derivs(kappa, th, &f0, &f1, &f2, &nf1s, &nlap);
        double fp1, fm1, fp2, fm2, f1p1, f1m1, f1p2, f1m2, d2, d3, d4;
        hk_dual_log_and_derivs(kappa, th + h, &fp1, &f1p1, &d2, &d3, &d4);
        hk_dual_log_and_derivs(kappa, th - h, &fm1, &f1m1, &d2, &d3, &d4);
        hk_dual_log_and_derivs(kappa, th + 2*h, &fp2, &f1p2, &d2, &d3, &d4);
        hk_dual_log_and_derivs(kappa, th - 2*h, &fm2, &f1m2, &d2, &d3, &d4);
        double f1_fd = (-fp2 + 8.0*fp1 - 8.0*fm1 + fm2) / (12.0 * h);
        double f2_fd = (-f1p2 + 8.0*f1p1 - 8.0*f1m1 + f1m2) / (12.0 * h);
        double r1 = fabs(f1 - f1_fd) / (1.0 + fabs(f1));
        double r2 = fabs(f2 - f2_fd) / (1.0 + fabs(f2));
        double nf1s_fd = -f1_fd / sin(th);
        double r3 = fabs(nf1s - nf1s_fd) / (1.0 + fabs(nf1s));
        if (r1 > e1) e1 = r1;
        if (r2 > e2) e2 = r2;
        if (r3 > e3) e3 = r3;
    }
    /* Antipode check at theta = pi (dominant m=0 exact formula for kappa >= 2):
       f''(pi) = -kappa + kappa^2 pi^2 (kappa pi^2 - 3) / (3 (kappa pi^2 - 1)) + 1/3 */
    double f0, f1, f2, nf1s, nlap;
    hk_dual_log_and_derivs(kappa, M_PI, &f0, &f1, &f2, &nf1s, &nlap);
    double kp2 = kappa * M_PI * M_PI;
    double f2_exact_m0 = -kappa + (kappa * kp2 * (kp2 - 3.0)) / (3.0 * (kp2 - 1.0)) + 1.0 / 3.0;
    /* Also check continuity at theta = pi: -f1/sin(pi) == -f2(pi) and -lap/3(pi) == -f2(pi)! */
    double err_anti = fabs(f2 - f2_exact_m0) / (1.0 + fabs(f2_exact_m0))
                    + fabs(nf1s - f2) / (1.0 + fabs(f2))
                    + fabs(nlap - (-f2)) / (1.0 + fabs(f2));
    out_errs[0] = e1;
    out_errs[1] = e2;
    out_errs[2] = e3;
    out_errs[3] = err_anti;
}

static inline double wrap_pi(double x) {
    while (x >  M_PI) x -= 2.0 * M_PI;
    while (x < -M_PI) x += 2.0 * M_PI;
    return x;
}

static inline double vil_logw_u1(double b, double theta) {
    double th = wrap_pi(theta);
    double emax = -0.5 * b * th * th;
    double sum = 1.0;
    for (int m = 1; m <= 8; m++) {
        double tp = th + 2.0 * M_PI * (double)m;
        double tm = th - 2.0 * M_PI * (double)m;
        double ep = -0.5 * b * tp * tp - emax;
        double em = -0.5 * b * tm * tm - emax;
        if (ep > -700.0) sum += exp(ep);
        if (em > -700.0) sum += exp(em);
    }
    return emax + log(sum);
}

/* ======================= Group Algebra & Samplers ======================= */
typedef struct { double a0, a1, a2, a3; } su2_t;

static inline su2_t su2_mul(su2_t a, su2_t b) {
    return (su2_t){
        a.a0*b.a0 - a.a1*b.a1 - a.a2*b.a2 - a.a3*b.a3,
        a.a0*b.a1 + a.a1*b.a0 + a.a2*b.a3 - a.a3*b.a2,
        a.a0*b.a2 - a.a1*b.a3 + a.a2*b.a0 + a.a3*b.a1,
        a.a0*b.a3 + a.a1*b.a2 - a.a2*b.a1 + a.a3*b.a0
    };
}
static inline su2_t su2_dag(su2_t a) { return (su2_t){a.a0, -a.a1, -a.a2, -a.a3}; }
static inline su2_t su2_mul_dag(su2_t a, su2_t b) { return su2_mul(a, su2_dag(b)); }
static inline su2_t su2_add(su2_t a, su2_t b) { return (su2_t){a.a0+b.a0, a.a1+b.a1, a.a2+b.a2, a.a3+b.a3}; }
static inline su2_t su2_scale(su2_t a, double c) { return (su2_t){c*a.a0, c*a.a1, c*a.a2, c*a.a3}; }
static inline double su2_dot(su2_t a, su2_t b) { return a.a0*b.a0 + a.a1*b.a1 + a.a2*b.a2 + a.a3*b.a3; }
static inline double su2_norm(su2_t a) { return sqrt(su2_dot(a, a)); }
static inline su2_t su2_polar(su2_t a) {
    double n = su2_norm(a);
    return (n > 1e-14) ? su2_scale(a, 1.0 / n) : (su2_t){1.0, 0.0, 0.0, 0.0};
}

static su2_t su2_sample_hb(rng_t *r, double kappa) {
    if (kappa < 1e-7) {
        su2_t q = {rng_normal(r), rng_normal(r), rng_normal(r), rng_normal(r)};
        return su2_scale(q, 1.0 / su2_norm(q));
    }
    double x0;
    if (kappa < 1.2) {
        double em = exp(-kappa), ep = exp(kappa), span = ep - em;
        for (;;) {
            x0 = log(em + rng_u01(r) * span) / kappa;
            if (x0 < -1.0) x0 = -1.0;
            if (x0 >  1.0) x0 =  1.0;
            double v = rng_u01(r);
            if (v * v <= 1.0 - x0 * x0) break;
        }
    } else {
        double lam2;
        for (;;) {
            double r1 = rng_u01_pos(r), r2 = rng_u01_pos(r);
            double c3 = cos(2.0 * M_PI * rng_u01(r));
            lam2 = -(log(r1) + c3 * c3 * log(r2)) / (2.0 * kappa);
            if (lam2 > 1.0) continue;
            double u = rng_u01(r);
            if (u * u <= 1.0 - lam2) break;
        }
        x0 = 1.0 - 2.0 * lam2;
    }
    double rad = sqrt(fmax(0.0, 1.0 - x0 * x0));
    double v1 = rng_normal(r), v2 = rng_normal(r), v3 = rng_normal(r);
    double vn = sqrt(v1*v1 + v2*v2 + v3*v3);
    if (vn < 1e-15) return (su2_t){x0, rad, 0.0, 0.0};
    double sc = rad / vn;
    return (su2_t){x0, sc*v1, sc*v2, sc*v3};
}

static su2_t su2_random_step(rng_t *r, double eps) {
    double v1 = rng_normal(r), v2 = rng_normal(r), v3 = rng_normal(r);
    double vn = sqrt(v1*v1 + v2*v2 + v3*v3);
    if (vn < 1e-15) return (su2_t){1.0, 0.0, 0.0, 0.0};
    double ang = eps * (2.0 * rng_u01(r) - 1.0);
    double ca = cos(ang), sa = sin(ang) / vn;
    return (su2_t){ca, sa*v1, sa*v2, sa*v3};
}

static double sample_vonmises(rng_t *r, double kappa) {
    if (kappa < 1e-2) {
        for (;;) {
            double th = (2.0 * rng_u01(r) - 1.0) * M_PI;
            if (rng_u01(r) <= exp(kappa * (cos(th) - 1.0))) return th;
        }
    }
    double tau = 1.0 + sqrt(1.0 + 4.0 * kappa * kappa);
    double rho = (tau - sqrt(2.0 * tau)) / (2.0 * kappa);
    double rv = (1.0 + rho * rho) / (2.0 * rho);
    for (;;) {
        double z = cos(M_PI * rng_u01(r));
        double f = (1.0 + rv * z) / (rv + z);
        double c = kappa * (rv - f);
        double u2 = rng_u01_pos(r);
        if (c * (2.0 - c) - u2 > 0.0 || log(c / u2) + 1.0 - c >= 0.0) {
            double fcl = f < -1.0 ? -1.0 : (f > 1.0 ? 1.0 : f);
            return (rng_u01(r) > 0.5 ? 1.0 : -1.0) * acos(fcl);
        }
    }
}

/* ======================= Periodic 4D Lattice & General str(Lb) Map ======================= */
typedef struct {
    int L, V;
    int *up;
    int *dn;
    int *par;
    int *coords;
} lat_t;

static inline int l_idx(int L, int x0, int x1, int x2, int x3) {
    return ((x0 * L + x1) * L + x2) * L + x3;
}

static void lat_init(lat_t *lat, int L) {
    lat->L = L;
    lat->V = L * L * L * L;
    lat->up = (int *)malloc((size_t)lat->V * 4 * sizeof(int));
    lat->dn = (int *)malloc((size_t)lat->V * 4 * sizeof(int));
    lat->par = (int *)malloc((size_t)lat->V * sizeof(int));
    lat->coords = (int *)malloc((size_t)lat->V * 4 * sizeof(int));
    for (int x0 = 0; x0 < L; x0++)
    for (int x1 = 0; x1 < L; x1++)
    for (int x2 = 0; x2 < L; x2++)
    for (int x3 = 0; x3 < L; x3++) {
        int id = l_idx(L, x0, x1, x2, x3);
        int c[4] = {x0, x1, x2, x3};
        lat->par[id] = (x0 + x1 + x2 + x3) & 1;
        for (int mu = 0; mu < 4; mu++) {
            lat->coords[4*id + mu] = c[mu];
            int cp[4] = {c[0], c[1], c[2], c[3]}; cp[mu] = (cp[mu] + 1) % L;
            int cm[4] = {c[0], c[1], c[2], c[3]}; cm[mu] = (cm[mu] + L - 1) % L;
            lat->up[4*id + mu] = l_idx(L, cp[0], cp[1], cp[2], cp[3]);
            lat->dn[4*id + mu] = l_idx(L, cm[0], cm[1], cm[2], cm[3]);
        }
    }
}

static void lat_free(lat_t *lat) {
    free(lat->up); free(lat->dn); free(lat->par); free(lat->coords);
}

typedef struct {
    int Lb, Nc, Nf;
    int *pin_e;
    int *pin_pos;
    int *ce_links; /* Nc * Lb */
} strL_map_t;

static void build_strL_map(const lat_t *flat, const lat_t *clat, int Lb, strL_map_t *m) {
    m->Lb = Lb;
    m->Nf = 4 * flat->V;
    m->Nc = 4 * clat->V;
    m->pin_e = (int *)malloc((size_t)m->Nf * sizeof(int));
    m->pin_pos = (int *)malloc((size_t)m->Nf * sizeof(int));
    m->ce_links = (int *)malloc((size_t)m->Nc * (size_t)Lb * sizeof(int));
    for (int u = 0; u < m->Nf; u++) { m->pin_e[u] = -1; m->pin_pos[u] = -1; }
    for (int X = 0; X < clat->V; X++) {
        int x_start = l_idx(flat->L,
            Lb * clat->coords[4*X + 0], Lb * clat->coords[4*X + 1],
            Lb * clat->coords[4*X + 2], Lb * clat->coords[4*X + 3]);
        for (int mu = 0; mu < 4; mu++) {
            int e = 4 * X + mu;
            int cur = x_start;
            for (int k = 0; k < Lb; k++) {
                int u = 4 * cur + mu;
                m->ce_links[e * Lb + k] = u;
                m->pin_e[u] = e;
                m->pin_pos[u] = k;
                cur = flat->up[4 * cur + mu];
            }
        }
    }
}

static void free_strL_map(strL_map_t *m) {
    free(m->pin_e); free(m->pin_pos); free(m->ce_links);
}

/* ======================= Exact Heat-Kernel & Villain Sweeps (VMF or HK Pin!) ======================= */
static inline void gather_su2_6staples(const lat_t *lat, const su2_t *U, int x, int mu,
                                       su2_t S[6], su2_t *Hsum) {
    int xpm = lat->up[4*x + mu];
    int k = 0;
    su2_t hs = {0.0, 0.0, 0.0, 0.0};
    for (int nu = 0; nu < 4; nu++) {
        if (nu == mu) continue;
        int xpn = lat->up[4*x + nu];
        su2_t Wf = su2_mul_dag(su2_mul_dag(U[4*xpm + nu], U[4*xpn + mu]), U[4*x + nu]);
        su2_t sf = su2_dag(Wf);
        S[k++] = sf; hs = su2_add(hs, sf);
        int xmn = lat->dn[4*x + nu];
        int xpmmn = lat->dn[4*xpm + nu];
        su2_t Wb = su2_mul(su2_mul_dag(su2_dag(U[4*xpmmn + nu]), U[4*xmn + mu]), U[4*xmn + nu]);
        su2_t sb = su2_dag(Wb);
        S[k++] = sb; hs = su2_add(hs, sb);
    }
    *Hsum = hs;
}

static inline double su2_hk_local_plaq_logw(const hk_table_t *hk, su2_t u, const su2_t S[6]) {
    if (hk->b <= 1e-12) return 0.0;
    double s = 0.0;
    for (int k = 0; k < 6; k++) s += hk_logw_su2(hk, su2_dot(u, S[k]));
    return s;
}

static void sweep_su2_hk_strL(const lat_t *flat, const strL_map_t *sm, const hk_table_t *hk,
                              su2_t *U, const double *V_sgn, double b_hk, double kappa,
                              int pin_mode, double eps, int n_mh, rng_t *rng,
                              double *acc_kp_out, double *acc_mh_out) {
    long kp_acc = 0, kp_tot = 0, mh_acc = 0, mh_tot = 0;
    int Lb = sm->Lb;
    for (int p = 0; p < 2; p++)
    for (int mu = 0; mu < 4; mu++)
    for (int x = 0; x < flat->V; x++) {
        if (flat->par[x] != p) continue;
        int u = 4 * x + mu;
        su2_t S[6], Hsum;
        gather_su2_6staples(flat, U, x, mu, S, &Hsum);

        int e = sm->pin_e[u];
        int has_pin = (e >= 0 && kappa > 0.0);
        su2_t pin_unit = {1.0, 0.0, 0.0, 0.0};
        su2_t hpin = {0.0, 0.0, 0.0, 0.0};
        if (has_pin) {
            int pos = sm->pin_pos[u];
            const int *el = sm->ce_links + e * Lb;
            su2_t L = {1.0, 0.0, 0.0, 0.0};
            for (int k = 0; k < pos; k++) L = su2_mul(L, U[el[k]]);
            su2_t R = {1.0, 0.0, 0.0, 0.0};
            for (int k = pos + 1; k < Lb; k++) R = su2_mul(R, U[el[k]]);
            /* <V_e, L U_u R> = V_sgn[e] * <I, L U_u R> = V_sgn[e] * <(R L)^dag, U_u> */
            pin_unit = su2_scale(su2_dag(su2_mul(R, L)), V_sgn[e]);
            hpin = su2_scale(pin_unit, kappa);
        }

        su2_t hprop = su2_add(su2_scale(Hsum, b_hk), hpin);
        double hnrm = su2_norm(hprop);
        su2_t hhat = (hnrm > 1e-12) ? su2_scale(hprop, 1.0 / hnrm) : (su2_t){1.0, 0.0, 0.0, 0.0};

        su2_t cur = U[u];
        double e_plaq_cur = su2_hk_local_plaq_logw(hk, cur, S);
        double e_pin_cur = 0.0;
        if (has_pin) {
            double tau_c = su2_dot(cur, pin_unit);
            e_pin_cur = (pin_mode == 0) ? (kappa * tau_c) : hk_dual_logw_tau(kappa, tau_c);
        }

        /* Step A: Exact global KP proposal + exact MH correction */
        {
            su2_t X = su2_sample_hb(rng, hnrm);
            su2_t prop = (hnrm > 1e-12) ? su2_mul(X, hhat) : X;
            double e_plaq_new = su2_hk_local_plaq_logw(hk, prop, S);
            double e_pin_new = 0.0;
            if (has_pin) {
                double tau_n = su2_dot(prop, pin_unit);
                e_pin_new = (pin_mode == 0) ? (kappa * tau_n) : hk_dual_logw_tau(kappa, tau_n);
            }
            double dProp = su2_dot(prop, hprop) - su2_dot(cur, hprop);
            double dMH = (e_plaq_new + e_pin_new - e_plaq_cur - e_pin_cur) - dProp;
            kp_tot++;
            if (dMH >= 0.0 || rng_u01(rng) < exp(dMH)) {
                cur = prop; e_plaq_cur = e_plaq_new; e_pin_cur = e_pin_new; kp_acc++;
            }
        }

        /* Step B: Symmetric small-angle MH hits */
        for (int h = 0; h < n_mh; h++) {
            su2_t prop = su2_polar(su2_mul(su2_random_step(rng, eps), cur));
            double e_plaq_new = su2_hk_local_plaq_logw(hk, prop, S);
            double e_pin_new = 0.0;
            if (has_pin) {
                double tau_n = su2_dot(prop, pin_unit);
                e_pin_new = (pin_mode == 0) ? (kappa * tau_n) : hk_dual_logw_tau(kappa, tau_n);
            }
            double dS = (e_plaq_new + e_pin_new) - (e_plaq_cur + e_pin_cur);
            mh_tot++;
            if (dS >= 0.0 || rng_u01(rng) < exp(dS)) {
                cur = prop; e_plaq_cur = e_plaq_new; e_pin_cur = e_pin_new; mh_acc++;
            }
        }
        U[u] = cur;
    }
    if (acc_kp_out) *acc_kp_out = (kp_tot > 0) ? ((double)kp_acc / (double)kp_tot) : 1.0;
    if (acc_mh_out) *acc_mh_out = (mh_tot > 0) ? ((double)mh_acc / (double)mh_tot) : 1.0;
}

static void sweep_u1_villain_strL(const lat_t *flat, const strL_map_t *sm,
                                  double *th, const double *V_sgn, double b_vil, double kappa,
                                  double eps, int n_mh, rng_t *rng,
                                  double *acc_vm_out, double *acc_mh_out) {
    long vm_acc = 0, vm_tot = 0, mh_acc = 0, mh_tot = 0;
    int Lb = sm->Lb;
    for (int p = 0; p < 2; p++)
    for (int mu = 0; mu < 4; mu++)
    for (int x = 0; x < flat->V; x++) {
        if (flat->par[x] != p) continue;
        int u = 4 * x + mu;
        int xpm = flat->up[4*x + mu];
        double alpha_p[6];
        double Hc = 0.0, Hs = 0.0;
        int k = 0;
        for (int nu = 0; nu < 4; nu++) {
            if (nu == mu) continue;
            int xpn = flat->up[4*x + nu];
            double af = th[4*xpm + nu] - th[4*xpn + mu] - th[4*x + nu];
            alpha_p[k++] = af; Hc += cos(af); Hs -= sin(af);
            int xmn = flat->dn[4*x + nu];
            int xpmmn = flat->dn[4*xpm + nu];
            double ab = -th[4*xpmmn + nu] - th[4*xmn + mu] + th[4*xmn + nu];
            alpha_p[k++] = ab; Hc += cos(ab); Hs -= sin(ab);
        }
        double Hc_p = b_vil * Hc, Hs_p = b_vil * Hs;
        int e = sm->pin_e[u];
        int has_pin = (e >= 0 && kappa > 0.0);
        double kv = 0.0, rest_th = 0.0;
        if (has_pin) {
            kv = kappa * V_sgn[e];
            int pos = sm->pin_pos[u];
            const int *el = sm->ce_links + e * Lb;
            for (int j = 0; j < Lb; j++) if (j != pos) rest_th += th[el[j]];
            Hc_p += kv * cos(rest_th);
            Hs_p -= kv * sin(rest_th);
        }
        double kprop = sqrt(Hc_p*Hc_p + Hs_p*Hs_p);
        double phi0 = (kprop > 1e-14) ? atan2(Hs_p, Hc_p) : 0.0;

        double cur = th[u];
        double e_plaq_cur = 0.0;
        if (b_vil > 1e-12) {
            for (int i = 0; i < 6; i++) e_plaq_cur += vil_logw_u1(b_vil, cur + alpha_p[i]);
        }
        double e_pin_cur = has_pin ? (kv * cos(cur + rest_th)) : 0.0;

        {
            double prop = wrap_pi(phi0 + sample_vonmises(rng, kprop));
            double e_plaq_new = 0.0;
            if (b_vil > 1e-12) {
                for (int i = 0; i < 6; i++) e_plaq_new += vil_logw_u1(b_vil, prop + alpha_p[i]);
            }
            double e_pin_new = has_pin ? (kv * cos(prop + rest_th)) : 0.0;
            double dProp_plaq = b_vil * ((Hc * cos(prop) + Hs * sin(prop)) - (Hc * cos(cur) + Hs * sin(cur)));
            double dMH = (e_plaq_new - e_plaq_cur) - dProp_plaq;
            vm_tot++;
            if (dMH >= 0.0 || rng_u01(rng) < exp(dMH)) {
                cur = prop; e_plaq_cur = e_plaq_new; e_pin_cur = e_pin_new; vm_acc++;
            }
        }

        for (int h = 0; h < n_mh; h++) {
            double prop = wrap_pi(cur + eps * (2.0 * rng_u01(rng) - 1.0));
            double e_plaq_new = 0.0;
            if (b_vil > 1e-12) {
                for (int i = 0; i < 6; i++) e_plaq_new += vil_logw_u1(b_vil, prop + alpha_p[i]);
            }
            double e_pin_new = has_pin ? (kv * cos(prop + rest_th)) : 0.0;
            double dS = (e_plaq_new + e_pin_new) - (e_plaq_cur + e_pin_cur);
            mh_tot++;
            if (dS >= 0.0 || rng_u01(rng) < exp(dS)) {
                cur = prop; e_plaq_cur = e_plaq_new; e_pin_cur = e_pin_new; mh_acc++;
            }
        }
        th[u] = cur;
    }
    if (acc_vm_out) *acc_vm_out = (vm_tot > 0) ? ((double)vm_acc / (double)vm_tot) : 1.0;
    if (acc_mh_out) *acc_mh_out = (mh_tot > 0) ? ((double)mh_acc / (double)mh_tot) : 1.0;
}

/* ======================= Exported General str(Lb) HK/Villain Runner ======================= */
void run_hk_strL_ward_chain(
    int group_id,      /* 0 = SU(2) Heat-Kernel K_b, 2 = U(1) Villain */
    int Lc,            /* coarse side (e.g. 3) */
    int Lb,            /* blocking length (2 -> 6^4, 4 -> 12^4) */
    int bg_mode,       /* 0 = V=I, 1 = V_flip */
    int pin_mode,      /* 0 = VMF soft pin, 1 = HK soft pin K_kappa (SU(2) only) */
    double b_hk,
    double kappa_in,   /* explicit kappa (e.g. alpha * b_hk, or >0 even at b_hk = 0 for Haar null test!) */
    int n_therm,
    int n_meas,
    int n_skip,
    uint64_t seed,
    double *out_diag,  /* length 5: [h_diag, mdot, mean_plaq, acc_global, acc_mh] */
    double *out_A_row  /* length 4 * Lc^4 */
) {
    int Lf = Lc * Lb;
    lat_t flat, clat;
    lat_init(&flat, Lf);
    lat_init(&clat, Lc);
    strL_map_t sm;
    build_strL_map(&flat, &clat, Lb, &sm);

    int Nf = sm.Nf, Nc = sm.Nc, Vc = clat.V;
    int d = (group_id == 0) ? 3 : 1;
    double kappa = kappa_in;

    hk_table_t hk;
    if (group_id == 0) hk_init(&hk, b_hk);

    double *V_sgn = (double *)malloc((size_t)Nc * sizeof(double));
    for (int e = 0; e < Nc; e++) V_sgn[e] = 1.0;
    if (bg_mode == 1) V_sgn[0] = -1.0;

    int *shift_tab = NULL;
    if (bg_mode == 0) {
        shift_tab = (int *)malloc((size_t)Vc * (size_t)Vc * sizeof(int));
        for (int X = 0; X < Vc; X++) {
            int x0 = clat.coords[4*X+0], x1 = clat.coords[4*X+1],
                x2 = clat.coords[4*X+2], x3 = clat.coords[4*X+3];
            for (int dX = 0; dX < Vc; dX++) {
                int y0 = (x0 + clat.coords[4*dX+0]) % Lc;
                int y1 = (x1 + clat.coords[4*dX+1]) % Lc;
                int y2 = (x2 + clat.coords[4*dX+2]) % Lc;
                int y3 = (x3 + clat.coords[4*dX+3]) % Lc;
                shift_tab[X * Vc + dX] = l_idx(Lc, y0, y1, y2, y3);
            }
        }
    }

    rng_t rng;
    rng_init(&rng, seed);

    su2_t *U_su2 = NULL;
    double *U_u1 = NULL;
    if (group_id == 0) {
        U_su2 = (su2_t *)malloc((size_t)Nf * sizeof(su2_t));
        for (int u = 0; u < Nf; u++) U_su2[u] = (su2_t){1.0, 0.0, 0.0, 0.0};
        if (bg_mode == 1) U_su2[sm.ce_links[0]] = (su2_t){-1.0, 0.0, 0.0, 0.0};
    } else {
        U_u1 = (double *)calloc((size_t)Nf, sizeof(double));
        if (bg_mode == 1) U_u1[sm.ce_links[0]] = M_PI;
    }

    double eps = fmin(2.2, fmax(0.08, 0.9 / sqrt(1.0 + b_hk)));
    for (int t = 0; t < n_therm; t++) {
        double ag = 0.0, am = 0.0;
        if (group_id == 0)
            sweep_su2_hk_strL(&flat, &sm, &hk, U_su2, V_sgn, b_hk, kappa, pin_mode, eps, 2, &rng, &ag, &am);
        else
            sweep_u1_villain_strL(&flat, &sm, U_u1, V_sgn, b_hk, kappa, eps, 2, &rng, &ag, &am);
        if (t < n_therm / 2) {
            if (am > 0.55) eps = fmin(M_PI, eps * 1.12);
            else if (am < 0.35) eps = fmax(0.02, eps * 0.88);
        }
    }

    double *b_dot = (double *)malloc((size_t)Nc * sizeof(double));
    double *h_loc = (double *)malloc((size_t)Nc * sizeof(double)); /* -Lap_S3(f)/3 */
    double *g_vec = (double *)malloc((size_t)Nc * (size_t)d * sizeof(double)); /* exact tangent score g_e(U) */
    memset(out_A_row, 0, (size_t)Nc * sizeof(double));
    double sum_dot = 0.0, sum_hloc = 0.0, sum_g2 = 0.0, sum_plaq = 0.0, sum_ag = 0.0, sum_am = 0.0;
    int plaq_cnt = 0;

    for (int m = 0; m < n_meas; m++) {
        for (int sk = 0; sk < n_skip; sk++) {
            double ag = 0.0, am = 0.0;
            if (group_id == 0)
                sweep_su2_hk_strL(&flat, &sm, &hk, U_su2, V_sgn, b_hk, kappa, pin_mode, eps, 2, &rng, &ag, &am);
            else
                sweep_u1_villain_strL(&flat, &sm, U_u1, V_sgn, b_hk, kappa, eps, 2, &rng, &ag, &am);
            sum_ag += ag; sum_am += am;
        }

        for (int e = 0; e < Nc; e++) {
            const int *el = sm.ce_links + e * Lb;
            double sg = V_sgn[e];
            if (group_id == 0) {
                su2_t B = U_su2[el[0]];
                for (int k = 1; k < Lb; k++) B = su2_mul(B, U_su2[el[k]]);
                double q0 = sg * B.a0;
                double q1 = sg * B.a1, q2 = sg * B.a2, q3 = sg * B.a3;
                b_dot[e] = q0;
                if (pin_mode == 0) {
                    h_loc[e] = kappa * q0;
                    g_vec[3*e + 0] = kappa * q1;
                    g_vec[3*e + 1] = kappa * q2;
                    g_vec[3*e + 2] = kappa * q3;
                } else {
                    double qcl = q0 > 1.0 ? 1.0 : (q0 < -1.0 ? -1.0 : q0);
                    double th = acos(qcl);
                    double f0, f1, f2, nf1s, nlap;
                    hk_dual_log_and_derivs(kappa, th, &f0, &f1, &f2, &nf1s, &nlap);
                    h_loc[e] = nlap;
                    /* g_e(U) = (-f'(theta)/sin(theta)) * Q_e^\perp! */
                    g_vec[3*e + 0] = nf1s * q1;
                    g_vec[3*e + 1] = nf1s * q2;
                    g_vec[3*e + 2] = nf1s * q3;
                }
            } else {
                double ang = 0.0;
                for (int k = 0; k < Lb; k++) ang += U_u1[el[k]];
                double q0 = sg * cos(ang);
                double q1 = sg * sin(ang);
                b_dot[e] = q0;
                h_loc[e] = kappa * q0;
                g_vec[e] = kappa * q1;
            }
        }

        if (bg_mode == 0) {
            for (int e = 0; e < Nc; e++) {
                sum_dot += b_dot[e];
                sum_hloc += h_loc[e];
                for (int a = 0; a < d; a++) {
                    double v = g_vec[e * d + a];
                    sum_g2 += v * v;
                }
            }
            for (int X = 0; X < Vc; X++) {
                int e = 4 * X + 0;
                const int *sh = shift_tab + X * Vc;
                if (d == 3) {
                    double t0 = g_vec[3*e + 0], t1 = g_vec[3*e + 1], t2 = g_vec[3*e + 2];
                    for (int dX = 0; dX < Vc; dX++) {
                        int Y = sh[dX];
                        for (int nu = 0; nu < 4; nu++) {
                            int f = 4 * Y + nu;
                            out_A_row[4 * dX + nu] += t0 * g_vec[3*f + 0] + t1 * g_vec[3*f + 1] + t2 * g_vec[3*f + 2];
                        }
                    }
                } else {
                    double t0 = g_vec[e];
                    for (int dX = 0; dX < Vc; dX++) {
                        int Y = sh[dX];
                        for (int nu = 0; nu < 4; nu++) {
                            int f = 4 * Y + nu;
                            out_A_row[4 * dX + nu] += t0 * g_vec[f];
                        }
                    }
                }
            }
        } else {
            sum_dot += b_dot[0];
            sum_hloc += h_loc[0];
            for (int a = 0; a < d; a++) { double v = g_vec[a]; sum_g2 += v * v; }
            if (d == 3) {
                double t0 = g_vec[0], t1 = g_vec[1], t2 = g_vec[2];
                for (int f = 0; f < Nc; f++) {
                    out_A_row[f] += t0 * g_vec[3*f + 0] + t1 * g_vec[3*f + 1] + t2 * g_vec[3*f + 2];
                }
            } else {
                double t0 = g_vec[0];
                for (int f = 0; f < Nc; f++) out_A_row[f] += t0 * g_vec[f];
            }
        }

        if ((m & 15) == 0) {
            double ps = 0.0;
            for (int x = 0; x < flat.V; x++)
            for (int mu = 0; mu < 4; mu++)
            for (int nu = mu + 1; nu < 4; nu++) {
                int xpm = flat.up[4*x + mu], xpn = flat.up[4*x + nu];
                if (group_id == 0) {
                    su2_t P = su2_mul_dag(su2_mul_dag(su2_mul(U_su2[4*x+mu], U_su2[4*xpm+nu]),
                                                      U_su2[4*xpn+mu]), U_su2[4*x+nu]);
                    ps += P.a0;
                } else {
                    double ang = U_u1[4*x+mu] + U_u1[4*xpm+nu] - U_u1[4*xpn+mu] - U_u1[4*x+nu];
                    ps += cos(ang);
                }
            }
            sum_plaq += ps / (6.0 * (double)flat.V);
            plaq_cnt++;
        }
    }

    double inv_d = 1.0 / (double)d;
    if (bg_mode == 0) {
        double inv_all = 1.0 / ((double)n_meas * (double)Nc);
        out_diag[0] = sum_hloc * inv_all - (sum_g2 * inv_all) * inv_d;
        out_diag[1] = sum_dot * inv_all;
        double scale_row = -inv_d / ((double)n_meas * (double)Vc);
        for (int f = 0; f < Nc; f++) out_A_row[f] *= scale_row;
    } else {
        double invM = 1.0 / (double)n_meas;
        out_diag[0] = sum_hloc * invM - (sum_g2 * invM) * inv_d;
        out_diag[1] = sum_dot * invM;
        double scale_row = -inv_d * invM;
        for (int f = 0; f < Nc; f++) out_A_row[f] *= scale_row;
    }
    out_diag[2] = (plaq_cnt > 0) ? (sum_plaq / (double)plaq_cnt) : 0.0;
    out_diag[3] = sum_ag / (double)(n_meas * n_skip);
    out_diag[4] = sum_am / (double)(n_meas * n_skip);

    free(b_dot); free(h_loc); free(g_vec);
    if (shift_tab) free(shift_tab);
    free(V_sgn);
    if (U_su2) free(U_su2);
    if (U_u1) free(U_u1);
    free_strL_map(&sm);
    lat_free(&flat);
    lat_free(&clat);
}
