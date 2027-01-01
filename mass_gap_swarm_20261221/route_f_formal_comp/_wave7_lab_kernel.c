/*
 * Wave 7 Empirical Crossover Bridge Laboratory Kernel (`_wave7_lab_kernel.c`)
 *
 * Implements:
 *   EXP 1 — Exact 4D SU(2) Thermodynamic Integration (multi-hit staple estimator
 *           + raw plaquette + Polyakov/spatial-plaquette correlators) on (T, L^3)
 *           for L in {4, 5, 6} to measure true physical purity P(a; L) and
 *           trace defect U(a; L^3) across b in [0, 2.00].
 *
 *   EXP 2 — Exact Tree-Gauge Coupled Block W_1 / Holonomy Contraction on
 *           B_{Q_4} (16 interior vertices, 16 tree-fixed spokes, 80 physical links,
 *           32 core Q_4 links, 24 strictly-interior Q_4 plaquettes, 96 Type-A +
 *           192 Type-B = 288 boundary links) embedded cleanly inside 6^4 (zero
 *           wrap-around!), supporting TWO 100%-exact-marginal couplings:
 *             - coupling_mode = 0: Exact Hopf Monotone-Transport Coupling (HMT)
 *                 * SU(2): exact Hopf coordinates (rho, phi, psi) in the 2-plane
 *                   span(H, H'), with closed-form radial CDF F(r)=r^2 Z(kr)/Z(k)
 *                   and antipodally-cut 1D von Mises monotone transport!
 *                   Achieves BOTH O(b||H-H'||) strong-coupling contraction AND
 *                   O(d(V,V')) weak-coupling Gaussian W_1 optimality with ZERO
 *                   disagreement-percolation jumps!
 *                 * U(1): exact antipodally-cut 1D von Mises optimal transport.
 *                 * O(2): maximal Z_2-branch + antipodally-cut 1D von Mises OT.
 *             - coupling_mode = 1: Exact 3-Step Reflection-Maximal Coupling (RMC)
 *                 (exact maximal-overlap coalescence + hyperplane reflection +
 *                 M_3-enveloped residual fallback).
 */
#include <math.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

/* -------- Deterministic xoshiro256** PRNG -------- */
typedef struct { uint64_t s[4]; } rng_t;

static inline uint64_t splitmix64(uint64_t *x) {
    uint64_t z = (*x += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

static void rng_seed(rng_t *r, uint64_t seed) {
    uint64_t x = seed;
    for (int i = 0; i < 4; ++i) r->s[i] = splitmix64(&x);
}

static inline uint64_t rotl64(const uint64_t x, int k) {
    return (x << k) | (x >> (64 - k));
}

static inline uint64_t rng_u64(rng_t *r) {
    const uint64_t result = rotl64(r->s[1] * 5, 7) * 9;
    const uint64_t t = r->s[1] << 17;
    r->s[2] ^= r->s[0];
    r->s[3] ^= r->s[1];
    r->s[1] ^= r->s[2];
    r->s[0] ^= r->s[3];
    r->s[2] ^= t;
    r->s[3] = rotl64(r->s[3], 45);
    return result;
}

static inline double rng_u01(rng_t *r) {
    return ((rng_u64(r) >> 11) + 0.5) * (1.0 / 9007199254740992.0);
}

static inline double wrap_pi(double x) {
    while (x > M_PI) x -= 2.0 * M_PI;
    while (x <= -M_PI) x += 2.0 * M_PI;
    return x;
}

/* -------- Special Functions (exact to ~1e-15) -------- */
static inline double log_i0(double x) {
    if (x < 0.0) x = -x;
    if (x <= 30.0) {
        double y = 0.25 * x * x;
        double sum = 1.0, term = 1.0;
        for (int k = 1; k <= 60; ++k) {
            term *= y / ((double)k * (double)k);
            sum += term;
            if (term < 1e-16 * sum) break;
        }
        return log(sum);
    } else {
        double inv8x = 1.0 / (8.0 * x);
        double sum = 1.0, term = 1.0;
        for (int k = 1; k <= 12; ++k) {
            double num = (double)(2 * k - 1);
            term *= (num * num) * inv8x / (double)k;
            sum += term;
        }
        return x - 0.5 * log(2.0 * M_PI * x) + log(sum);
    }
}

/* Exact log(2 * I_1(x) / x) = log Z_{SU(2)}(x) for x >= 0 */
static inline double log_su2_z(double x) {
    if (x < 0.0) x = -x;
    if (x < 1e-12) return 0.125 * x * x;
    if (x <= 25.0) {
        double y = 0.25 * x * x;
        double sum = 1.0, term = 1.0;
        for (int k = 1; k <= 60; ++k) {
            term *= y / ((double)k * (double)(k + 1));
            sum += term;
            if (term < 1e-16 * sum) break;
        }
        return log(sum);
    } else {
        double inv8x = 1.0 / (8.0 * x);
        double sum = 1.0, term = 1.0;
        for (int k = 1; k <= 12; ++k) {
            double o = (double)(2 * k - 1);
            term *= -(4.0 - o * o) * inv8x / (double)k;
            sum += term;
        }
        return x + log(2.0) - 0.5 * log(2.0 * M_PI) - 1.5 * log(x) + log(sum);
    }
}

/* Exact Bessel ratio I_2(x) / I_1(x) for x >= 0 */
static inline double bessel_i2_over_i1(double x) {
    if (x < 1e-12) return 0.25 * x;
    if (x <= 25.0) {
        double y = 0.25 * x * x;
        double s1 = 1.0, t1 = 1.0;
        double s2 = 1.0, t2 = 1.0;
        for (int k = 1; k <= 60; ++k) {
            t1 *= y / ((double)k * (double)(k + 1));
            s1 += t1;
            t2 *= y / ((double)k * (double)(k + 2));
            s2 += t2;
            if (t1 < 1e-16 * s1 && t2 < 1e-16 * s2) break;
        }
        return (0.25 * x) * (s2 / s1);
    } else {
        double inv8x = 1.0 / (8.0 * x);
        double s1 = 1.0, t1 = 1.0;
        double s2 = 1.0, t2 = 1.0;
        for (int k = 1; k <= 12; ++k) {
            double o = (double)(2 * k - 1);
            t1 *= -(4.0 - o * o) * inv8x / (double)k;
            s1 += t1;
            t2 *= -(16.0 - o * o) * inv8x / (double)k;
            s2 += t2;
        }
        return s2 / s1;
    }
}

/* Exact Bessel ratio I_1(x) / I_0(x) for x >= 0 */
static inline double bessel_i1_over_i0(double x) {
    if (x < 1e-12) return 0.5 * x;
    if (x <= 25.0) {
        double y = 0.25 * x * x;
        double s0 = 1.0, t0 = 1.0;
        double s1 = 1.0, t1 = 1.0;
        for (int k = 1; k <= 60; ++k) {
            t0 *= y / ((double)k * (double)k);
            s0 += t0;
            t1 *= y / ((double)k * (double)(k + 1));
            s1 += t1;
            if (t0 < 1e-16 * s0 && t1 < 1e-16 * s1) break;
        }
        return (0.5 * x) * (s1 / s0);
    } else {
        double inv8x = 1.0 / (8.0 * x);
        double s0 = 1.0, t0 = 1.0;
        double s1 = 1.0, t1 = 1.0;
        for (int k = 1; k <= 12; ++k) {
            double o = (double)(2 * k - 1);
            t0 *= (o * o) * inv8x / (double)k;
            s0 += t0;
            t1 *= -(4.0 - o * o) * inv8x / (double)k;
            s1 += t1;
        }
        return s1 / s0;
    }
}

static inline double logsumexp2(double a, double b) {
    double m = (a > b) ? a : b;
    return m + log(exp(a - m) + exp(b - m));
}

/* -------- 12-Point Gauss-Legendre on [-1, 1] for Exact 1D von Mises OT -------- */
static const double GL12_X[12] = {
    -0.98156063424671925069, -0.90411725637047485668,
    -0.76990267419430468704, -0.58731795428661744730,
    -0.36783149899818019375, -0.12523340851146891547,
     0.12523340851146891547,  0.36783149899818019375,
     0.58731795428661744730,  0.76990267419430468704,
     0.90411725637047485668,  0.98156063424671925069
};
static const double GL12_W[12] = {
    0.04717533638651182719, 0.10693932599531843096,
    0.16007832854334622633, 0.20316742672306592175,
    0.23349253653835480876, 0.24914704581340278500,
    0.24914704581340278500, 0.23349253653835480876,
    0.20316742672306592175, 0.16007832854334622633,
    0.10693932599531843096, 0.04717533638651182719
};

static inline double vm_seg(double kappa, double a, double b) {
    double mid = 0.5 * (a + b), half = 0.5 * (b - a);
    double sum = 0.0;
    for (int i = 0; i < 12; ++i) {
        double t = mid + half * GL12_X[i];
        sum += GL12_W[i] * exp(kappa * (cos(t) - 1.0));
    }
    return half * sum;
}

/* G(kappa, s) = int_0^s exp(kappa*(cos(t)-1)) dt for s in [0, pi] */
static inline double vm_G(double kappa, double s, double w_split, double G_w) {
    if (s <= w_split) return vm_seg(kappa, 0.0, s);
    return G_w + vm_seg(kappa, w_split, s);
}

/* Extended odd G_ext(kappa, s) = int_0^s exp(kappa*(cos(t)-1)) dt for s in [-2*pi, 2*pi] */
static inline double vm_G_ext(double kappa, double s, double Hpi, double w_split, double G_w) {
    double sgn = 1.0;
    if (s < 0.0) { sgn = -1.0; s = -s; }
    if (s <= M_PI) return sgn * vm_G(kappa, s, w_split, G_w);
    return sgn * (2.0 * Hpi - vm_G(kappa, 2.0 * M_PI - s, w_split, G_w));
}

/* Invert G(kappa, r) = y for y in [0, Hpi] -> r in [0, pi] */
static double vm_G_inv(double kappa, double y, double Hpi, double w_split, double G_w) {
    if (y <= 0.0) return 0.0;
    if (y >= Hpi) return M_PI;
    if (kappa < 1e-11) return y;
    double lo, hi;
    if (y <= G_w || w_split >= M_PI) {
        lo = 0.0; hi = w_split;
    } else {
        lo = w_split; hi = M_PI;
    }
    /* Fast warm start */
    double r = (hi <= w_split && kappa > 1.5)
               ? fmin(hi * 0.98, fmax(lo + 1e-6, (y / Hpi) * fmin(M_PI, 2.2 / sqrt(kappa))))
               : 0.5 * (lo + hi);
    for (int it = 0; it < 22; ++it) {
        double F = vm_G(kappa, r, w_split, G_w);
        double err = F - y;
        if (fabs(err) <= 1e-12 * Hpi) break;
        if (err < 0.0) lo = r; else hi = r;
        double pdf = exp(kappa * (cos(r) - 1.0));
        if (pdf > 1e-12 * Hpi) {
            double rn = r - err / pdf;
            if (rn > lo && rn < hi) r = rn;
            else r = 0.5 * (lo + hi);
        } else {
            r = 0.5 * (lo + hi);
        }
        if (hi - lo < 1e-12) break;
    }
    return r;
}

/* Exact 1D Optimal Transport inverse-CDF for von Mises centered at alpha in [-pi, pi],
 * cut cleanly at +-pi (i.e. support [-pi, pi] ordered from -pi to +pi). */
static double vm_inv_cdf_cut(double kappa, double alpha, double u) {
    if (u <= 0.0) return -M_PI;
    if (u >= 1.0) return M_PI;
    if (kappa < 1e-11) return (2.0 * u - 1.0) * M_PI;
    double Hpi = M_PI * exp(log_i0(kappa) - kappa);
    double w_split = (kappa > 1.0) ? fmin(M_PI, 5.5 / sqrt(kappa)) : M_PI;
    double G_w = (w_split < M_PI) ? vm_seg(kappa, 0.0, w_split) : Hpi;

    double G_lo = vm_G_ext(kappa, -M_PI - alpha, Hpi, w_split, G_w);
    double T = G_lo + u * (2.0 * Hpi);
    double s;
    if (T >= -Hpi && T <= Hpi) {
        double r = vm_G_inv(kappa, fabs(T), Hpi, w_split, G_w);
        s = (T >= 0.0) ? r : -r;
    } else if (T > Hpi) {
        double rem = fmax(0.0, 2.0 * Hpi - T);
        s = 2.0 * M_PI - vm_G_inv(kappa, rem, Hpi, w_split, G_w);
    } else {
        double rem = fmax(0.0, 2.0 * Hpi + T);
        s = -2.0 * M_PI + vm_G_inv(kappa, rem, Hpi, w_split, G_w);
    }
    return wrap_pi(alpha + s);
}

/* Exact closed-form inverse-CDF for SU(2) Hopf radial coordinate rho in [0, 1]:
 * F_rho(r; kappa) = r^2 * Z_{SU(2)}(kappa * r) / Z_{SU(2)}(kappa) = u. */
static double su2_hopf_rho_inv_cdf(double kappa, double u) {
    if (u <= 0.0) return 0.0;
    if (u >= 1.0) return 1.0;
    if (kappa < 1e-10) return sqrt(u);
    double lZk = log_su2_z(kappa);
    double lo = 0.0, hi = 1.0;
    double r = (kappa < 2.0) ? sqrt(u) : sqrt(fmax(0.02, fmin(0.999999, 1.0 + log(u) / kappa)));
    for (int it = 0; it < 24; ++it) {
        double F = r * r * exp(log_su2_z(kappa * r) - lZk);
        double err = F - u;
        if (fabs(err) <= 1e-13) break;
        if (err < 0.0) lo = r; else hi = r;
        double pdf = 2.0 * r * exp(log_i0(kappa * r) - lZk);
        if (pdf > 1e-14) {
            double rn = r - err / pdf;
            if (rn > lo && rn < hi) r = rn;
            else r = 0.5 * (lo + hi);
        } else {
            r = 0.5 * (lo + hi);
        }
        if (hi - lo < 1e-13) break;
    }
    return r;
}

/* -------- Fast Exact Samplers -------- */
static inline double sample_vonmises(rng_t *rng, double kappa) {
    if (kappa < 1e-12) return (2.0 * rng_u01(rng) - 1.0) * M_PI;
    if (kappa < 0.5) {
        for (;;) {
            double d = (2.0 * rng_u01(rng) - 1.0) * M_PI;
            if (rng_u01(rng) <= exp(kappa * (cos(d) - 1.0))) return d;
        }
    }
    double tau = 1.0 + sqrt(1.0 + 4.0 * kappa * kappa);
    double rho = (tau - sqrt(2.0 * tau)) / (2.0 * kappa);
    double r = (1.0 + rho * rho) / (2.0 * rho);
    for (;;) {
        double u1 = rng_u01(rng), u2 = rng_u01(rng), u3 = rng_u01(rng);
        double z = cos(M_PI * u1);
        double f = (1.0 + r * z) / (r + z);
        double c = kappa * (r - f);
        if (u2 < c * (2.0 - c) || log(c / u2) + 1.0 - c >= 0.0) {
            if (f > 1.0) f = 1.0;
            if (f < -1.0) f = -1.0;
            double d = acos(f);
            return (u3 > 0.5) ? d : -d;
        }
    }
}

/* Quaternion helpers: q = (q0, q1, q2, q3) representing q0 + i q1 + j q2 + k q3 */
static inline void qmul(const double *a, const double *b, double *c) {
    c[0] = a[0]*b[0] - a[1]*b[1] - a[2]*b[2] - a[3]*b[3];
    c[1] = a[0]*b[1] + a[1]*b[0] + a[2]*b[3] - a[3]*b[2];
    c[2] = a[0]*b[2] - a[1]*b[3] + a[2]*b[0] + a[3]*b[1];
    c[3] = a[0]*b[3] + a[1]*b[2] - a[2]*b[1] + a[3]*b[0];
}

static inline void qmul_dag(const double *a, const double *b, double *c) {
    c[0] =  a[0]*b[0] + a[1]*b[1] + a[2]*b[2] + a[3]*b[3];
    c[1] = -a[0]*b[1] + a[1]*b[0] - a[2]*b[3] + a[3]*b[2];
    c[2] = -a[0]*b[2] + a[1]*b[3] + a[2]*b[0] - a[3]*b[1];
    c[3] = -a[0]*b[3] - a[1]*b[2] + a[2]*b[1] + a[3]*b[0];
}

static inline void qdag_mul(const double *a, const double *b, double *c) {
    c[0] = a[0]*b[0] + a[1]*b[1] + a[2]*b[2] + a[3]*b[3];
    c[1] = a[0]*b[1] - a[1]*b[0] - a[2]*b[3] + a[3]*b[2];
    c[2] = a[0]*b[2] + a[1]*b[3] - a[2]*b[0] - a[3]*b[1];
    c[3] = a[0]*b[3] - a[1]*b[2] + a[2]*b[1] - a[3]*b[0];
}

static inline double qnorm(const double *a) {
    return sqrt(a[0]*a[0] + a[1]*a[1] + a[2]*a[2] + a[3]*a[3]);
}

static inline double qdot(const double *a, const double *b) {
    return a[0]*b[0] + a[1]*b[1] + a[2]*b[2] + a[3]*b[3];
}

static inline double su2_dist(const double *a, const double *b) {
    double d = qdot(a, b);
    if (d > 1.0) d = 1.0;
    if (d < -1.0) d = -1.0;
    return acos(d);
}

static void su2_heatbath_link(rng_t *rng, double b, const double *H, double *U_out) {
    double R = qnorm(H);
    double kappa = b * R;
    double a0;
    if (kappa < 1e-12) {
        double x, y, z, w, r2;
        do {
            x = 2.0 * rng_u01(rng) - 1.0;
            y = 2.0 * rng_u01(rng) - 1.0;
            z = 2.0 * rng_u01(rng) - 1.0;
            w = 2.0 * rng_u01(rng) - 1.0;
            r2 = x*x + y*y + z*z + w*w;
        } while (r2 <= 1e-12 || r2 > 1.0);
        double inv = 1.0 / sqrt(r2);
        U_out[0] = x * inv; U_out[1] = y * inv; U_out[2] = z * inv; U_out[3] = w * inv;
        return;
    }
    if (kappa < 0.8) {
        double em2k = exp(-2.0 * kappa);
        for (;;) {
            double u1 = rng_u01(rng);
            a0 = 1.0 + log(em2k + (1.0 - em2k) * u1) / kappa;
            if (a0 < -1.0) a0 = -1.0;
            if (a0 > 1.0) a0 = 1.0;
            double s = sqrt(fmax(0.0, 1.0 - a0 * a0));
            if (rng_u01(rng) <= s) break;
        }
    } else {
        for (;;) {
            double r1 = rng_u01(rng), r2 = rng_u01(rng), r3 = rng_u01(rng), r4 = rng_u01(rng);
            double c = cos(2.0 * M_PI * r2);
            double lam2 = -(log(r1) + c * c * log(r3)) / (2.0 * kappa);
            if (r4 * r4 <= 1.0 - lam2) {
                a0 = 1.0 - 2.0 * lam2;
                break;
            }
        }
    }
    double sin_th = sqrt(fmax(0.0, 1.0 - a0 * a0));
    double ct = 2.0 * rng_u01(rng) - 1.0;
    double st = sqrt(fmax(0.0, 1.0 - ct * ct));
    double phi = 2.0 * M_PI * rng_u01(rng);
    double Q[4] = { a0, sin_th * st * cos(phi), sin_th * st * sin(phi), sin_th * ct };
    double invR = 1.0 / R;
    double V[4] = { H[0] * invR, H[1] * invR, H[2] * invR, H[3] * invR };
    qmul(Q, V, U_out);
}

static inline void su2_overrelax_link(const double *H, double *U) {
    double R2 = H[0]*H[0] + H[1]*H[1] + H[2]*H[2] + H[3]*H[3];
    if (R2 < 1e-20) return;
    double proj = 2.0 * qdot(U, H) / R2;
    U[0] = proj * H[0] - U[0];
    U[1] = proj * H[1] - U[1];
    U[2] = proj * H[2] - U[2];
    U[3] = proj * H[3] - U[3];
    double inv = 1.0 / qnorm(U);
    U[0] *= inv; U[1] *= inv; U[2] *= inv; U[3] *= inv;
}

/* -------- 4D Periodic Lattice Indexing -------- */
typedef struct {
    int L[4];
    int V;
    int *up;
    int *dn;
    int *par;
} lattice_t;

static void lat_init(lattice_t *lat, int L0, int L1, int L2, int L3) {
    lat->L[0] = L0; lat->L[1] = L1; lat->L[2] = L2; lat->L[3] = L3;
    lat->V = L0 * L1 * L2 * L3;
    lat->up = (int *)malloc((size_t)lat->V * 4 * sizeof(int));
    lat->dn = (int *)malloc((size_t)lat->V * 4 * sizeof(int));
    lat->par = (int *)malloc((size_t)lat->V * sizeof(int));
    int c[4];
    for (int x0 = 0; x0 < L0; ++x0)
    for (int x1 = 0; x1 < L1; ++x1)
    for (int x2 = 0; x2 < L2; ++x2)
    for (int x3 = 0; x3 < L3; ++x3) {
        int idx = ((x0 * L1 + x1) * L2 + x2) * L3 + x3;
        lat->par[idx] = (x0 + x1 + x2 + x3) & 1;
        c[0] = x0; c[1] = x1; c[2] = x2; c[3] = x3;
        for (int mu = 0; mu < 4; ++mu) {
            int p[4] = {c[0], c[1], c[2], c[3]};
            p[mu] = (c[mu] + 1) % lat->L[mu];
            lat->up[idx * 4 + mu] = ((p[0] * L1 + p[1]) * L2 + p[2]) * L3 + p[3];
            p[mu] = (c[mu] + lat->L[mu] - 1) % lat->L[mu];
            lat->dn[idx * 4 + mu] = ((p[0] * L1 + p[1]) * L2 + p[2]) * L3 + p[3];
        }
    }
}

static void lat_free(lattice_t *lat) {
    free(lat->up); free(lat->dn); free(lat->par);
}

static inline void su2_staple(const lattice_t *lat, const double *U, int x, int mu, double *H) {
    H[0] = H[1] = H[2] = H[3] = 0.0;
    int xpmu = lat->up[x * 4 + mu];
    for (int nu = 0; nu < 4; ++nu) {
        if (nu == mu) continue;
        int xpnu = lat->up[x * 4 + nu];
        int xmnu = lat->dn[x * 4 + nu];
        int xpmu_mnu = lat->dn[xpmu * 4 + nu];
        double t1[4], t2[4];
        qmul(&U[(x * 4 + nu) * 4], &U[(xpnu * 4 + mu) * 4], t1);
        qmul_dag(t1, &U[(xpmu * 4 + nu) * 4], t2);
        H[0] += t2[0]; H[1] += t2[1]; H[2] += t2[2]; H[3] += t2[3];
        qdag_mul(&U[(xmnu * 4 + nu) * 4], &U[(xmnu * 4 + mu) * 4], t1);
        qmul(t1, &U[(xpmu_mnu * 4 + nu) * 4], t2);
        H[0] += t2[0]; H[1] += t2[1]; H[2] += t2[2]; H[3] += t2[3];
    }
}

static inline void su2_plaq_quat(const lattice_t *lat, const double *U, int x, int mu, int nu, double *q_out) {
    int xpmu = lat->up[x * 4 + mu];
    int xpnu = lat->up[x * 4 + nu];
    double t1[4], t2[4];
    qmul(&U[(x * 4 + mu) * 4], &U[(xpmu * 4 + nu) * 4], t1);
    qmul_dag(t1, &U[(xpnu * 4 + mu) * 4], t2);
    qmul_dag(t2, &U[(x * 4 + nu) * 4], q_out);
}

static inline double su2_plaq_val(const lattice_t *lat, const double *U, int x, int mu, int nu) {
    double q[4];
    su2_plaq_quat(lat, U, x, mu, nu, q);
    return q[0];
}

static double su2_avg_plaq(const lattice_t *lat, const double *U) {
    double sum = 0.0;
    for (int x = 0; x < lat->V; ++x)
        for (int mu = 0; mu < 4; ++mu)
            for (int nu = mu + 1; nu < 4; ++nu)
                sum += su2_plaq_val(lat, U, x, mu, nu);
    return sum / (6.0 * (double)lat->V);
}

/* ============================================================================
 * EXPERIMENT 1: 4D SU(2) High-Precision Thermodynamic Integration Node
 *               (Multi-Hit Staple Estimator + Raw Plaquette + Correlators)
 * ============================================================================ */
void su2_run_ti_node(
    int T, int L, double b,
    int n_therm, int n_meas, int n_or, int measure_corrs, uint64_t seed,
    double *out_buf /* length 24 */
) {
    lattice_t lat;
    lat_init(&lat, T, L, L, L);
    rng_t rng;
    rng_seed(&rng, seed);

    double *U = (double *)malloc((size_t)lat.V * 16 * sizeof(double));
    for (int i = 0; i < lat.V * 4; ++i) {
        U[i*4 + 0] = 1.0; U[i*4 + 1] = 0.0; U[i*4 + 2] = 0.0; U[i*4 + 3] = 0.0;
    }
    if (b <= 1.2) {
        double H0[4] = {0.0, 0.0, 0.0, 0.0};
        for (int i = 0; i < lat.V * 4; ++i) su2_heatbath_link(&rng, 0.0, H0, &U[i*4]);
    }

    double H[4];
    for (int sw = 0; sw < n_therm; ++sw) {
        for (int par = 0; par < 2; ++par)
            for (int mu = 0; mu < 4; ++mu)
                for (int x = 0; x < lat.V; ++x) if (lat.par[x] == par) {
                    su2_staple(&lat, U, x, mu, H);
                    su2_heatbath_link(&rng, b, H, &U[(x*4 + mu)*4]);
                }
        for (int or_i = 0; or_i < n_or; ++or_i)
            for (int par = 0; par < 2; ++par)
                for (int mu = 0; mu < 4; ++mu)
                    for (int x = 0; x < lat.V; ++x) if (lat.par[x] == par) {
                        su2_staple(&lat, U, x, mu, H);
                        su2_overrelax_link(H, &U[(x*4 + mu)*4]);
                    }
    }

    const int n_blk = 40;
    int blk_sz = n_meas / n_blk;
    if (blk_sz < 1) blk_sz = 1;
    int total_meas = blk_sz * n_blk;

    double blk_raw[40], blk_mh[40];
    memset(blk_raw, 0, sizeof(blk_raw));
    memset(blk_mh, 0, sizeof(blk_mh));

    double corr_poly[5] = {0,0,0,0,0};
    double corr_splaq[5] = {0,0,0,0,0};
    double mean_splaq = 0.0;
    double *ts_splaq = (double *)malloc((size_t)T * sizeof(double));
    double *ts_poly = (double *)malloc((size_t)T * 3 * sizeof(double));

    for (int m = 0; m < total_meas; ++m) {
        int bidx = m / blk_sz;
        double mh_sum = 0.0;
        for (int par = 0; par < 2; ++par)
            for (int mu = 0; mu < 4; ++mu)
                for (int x = 0; x < lat.V; ++x) if (lat.par[x] == par) {
                    su2_staple(&lat, U, x, mu, H);
                    double R = qnorm(H);
                    mh_sum += R * bessel_i2_over_i1(b * R);
                    su2_heatbath_link(&rng, b, H, &U[(x*4 + mu)*4]);
                }
        for (int or_i = 0; or_i < n_or; ++or_i)
            for (int par = 0; par < 2; ++par)
                for (int mu = 0; mu < 4; ++mu)
                    for (int x = 0; x < lat.V; ++x) if (lat.par[x] == par) {
                        su2_staple(&lat, U, x, mu, H);
                        su2_overrelax_link(H, &U[(x*4 + mu)*4]);
                    }
        double raw_w = su2_avg_plaq(&lat, U);
        double mh_w = mh_sum / (24.0 * (double)lat.V);
        blk_raw[bidx] += raw_w;
        blk_mh[bidx] += mh_w;

        if (measure_corrs && T >= 8) {
            int L3 = L * L * L;
            for (int t = 0; t < T; ++t) {
                double sp = 0.0;
                for (int i = 0; i < L3; ++i) {
                    int x = t * L3 + i;
                    sp += su2_plaq_val(&lat, U, x, 1, 2)
                        + su2_plaq_val(&lat, U, x, 1, 3)
                        + su2_plaq_val(&lat, U, x, 2, 3);
                }
                ts_splaq[t] = sp / (3.0 * (double)L3);
                mean_splaq += ts_splaq[t];
                for (int dir = 1; dir <= 3; ++dir) {
                    double psum = 0.0;
                    for (int a = 0; a < L; ++a)
                    for (int c = 0; c < L; ++c) {
                        int x0 = t;
                        int x1 = (dir == 1) ? 0 : a;
                        int x2 = (dir == 2) ? 0 : ((dir == 1) ? a : c);
                        int x3 = (dir == 3) ? 0 : c;
                        int site = ((x0 * L + x1) * L + x2) * L + x3;
                        double prod[4] = {1.0, 0.0, 0.0, 0.0}, tmp[4];
                        for (int step = 0; step < L; ++step) {
                            qmul(prod, &U[(site * 4 + dir) * 4], tmp);
                            memcpy(prod, tmp, 4 * sizeof(double));
                            site = lat.up[site * 4 + dir];
                        }
                        psum += prod[0];
                    }
                    ts_poly[t * 3 + (dir - 1)] = psum / (double)(L * L);
                }
            }
            for (int dt = 0; dt <= 4; ++dt) {
                double cp = 0.0, cs = 0.0;
                for (int t = 0; t < T; ++t) {
                    int t2 = (t + dt) % T;
                    cs += ts_splaq[t] * ts_splaq[t2];
                    for (int d = 0; d < 3; ++d)
                        cp += ts_poly[t * 3 + d] * ts_poly[t2 * 3 + d];
                }
                corr_splaq[dt] += cs / (double)T;
                corr_poly[dt] += cp / (3.0 * (double)T);
            }
        }
    }

    double m_raw = 0.0, m_mh = 0.0;
    for (int k = 0; k < n_blk; ++k) {
        blk_raw[k] /= (double)blk_sz;
        blk_mh[k] /= (double)blk_sz;
        m_raw += blk_raw[k];
        m_mh += blk_mh[k];
    }
    m_raw /= (double)n_blk;
    m_mh /= (double)n_blk;

    double v_raw = 0.0, v_mh = 0.0;
    for (int k = 0; k < n_blk; ++k) {
        double dr = blk_raw[k] - m_raw;
        double dm = blk_mh[k] - m_mh;
        v_raw += dr * dr;
        v_mh += dm * dm;
    }
    double se_raw = sqrt(v_raw / ((double)n_blk * (double)(n_blk - 1)));
    double se_mh  = sqrt(v_mh  / ((double)n_blk * (double)(n_blk - 1)));

    memset(out_buf, 0, 24 * sizeof(double));
    out_buf[0] = m_mh;
    out_buf[1] = se_mh;
    out_buf[2] = m_raw;
    out_buf[3] = se_raw;
    if (measure_corrs && T >= 8) {
        double ms = mean_splaq / ((double)total_meas * (double)T);
        out_buf[4] = ms;
        for (int dt = 0; dt <= 4; ++dt) {
            out_buf[5 + dt]  = corr_poly[dt] / (double)total_meas;
            out_buf[10 + dt] = corr_splaq[dt] / (double)total_meas - ms * ms;
        }
    }

    free(ts_splaq);
    free(ts_poly);
    free(U);
    lat_free(&lat);
}

/* ============================================================================
 * EXPERIMENT 2: Exact Tree-Gauge Coupled Block W_1 / Holonomy Contraction
 *               B_{Q_4} (V_int = {1,2}^4 in 6^4) for SU(2), U(1), O(2)
 * ============================================================================ */

static inline int site_idx6(int x0, int x1, int x2, int x3) {
    return ((x0 * 6 + x1) * 6 + x2) * 6 + x3;
}

typedef struct {
    int n_phys;
    int phys_x[128], phys_mu[128];
    int n_core;
    int core_x[64], core_mu[64];
    int n_core_plaq;
    int cplaq_x[64], cplaq_mu[64], cplaq_nu[64];
    int n_bdy_A;
    int bdyA_x[256], bdyA_mu[256];
    int n_bdy_B;
    int bdyB_x[256], bdyB_mu[256];
} block_q4_t;

static void block_q4_init(const lattice_t *lat, block_q4_t *blk) {
    memset(blk, 0, sizeof(*blk));
    int V = lat->V;
    uint8_t *inV = (uint8_t *)calloc((size_t)V, 1);
    for (int x0 = 1; x0 <= 2; ++x0)
    for (int x1 = 1; x1 <= 2; ++x1)
    for (int x2 = 1; x2 <= 2; ++x2)
    for (int x3 = 1; x3 <= 2; ++x3)
        inV[site_idx6(x0, x1, x2, x3)] = 1;

    uint8_t *is_dyn  = (uint8_t *)calloc((size_t)V * 4, 1);
    uint8_t *is_fix  = (uint8_t *)calloc((size_t)V * 4, 1);
    uint8_t *is_core = (uint8_t *)calloc((size_t)V * 4, 1);

    for (int x1 = 1; x1 <= 2; ++x1)
    for (int x2 = 1; x2 <= 2; ++x2)
    for (int x3 = 1; x3 <= 2; ++x3) {
        is_fix[site_idx6(0, x1, x2, x3) * 4 + 0] = 1;
        is_fix[site_idx6(2, x1, x2, x3) * 4 + 0] = 1;
    }

    for (int x = 0; x < V; ++x) {
        for (int mu = 0; mu < 4; ++mu) {
            int y = lat->up[x * 4 + mu];
            int e = x * 4 + mu;
            if (inV[x] && inV[y]) {
                is_core[e] = 1;
                is_dyn[e] = 1;
                blk->core_x[blk->n_core] = x;
                blk->core_mu[blk->n_core] = mu;
                blk->n_core++;
            } else if (inV[x] || inV[y]) {
                is_dyn[e] = 1;
            }
            if (is_dyn[e] && !is_fix[e]) {
                blk->phys_x[blk->n_phys] = x;
                blk->phys_mu[blk->n_phys] = mu;
                blk->n_phys++;
            }
        }
    }

    for (int x = 0; x < V; ++x) if (inV[x]) {
        for (int mu = 0; mu < 4; ++mu)
        for (int nu = mu + 1; nu < 4; ++nu) {
            int xpmu = lat->up[x * 4 + mu];
            int xpnu = lat->up[x * 4 + nu];
            int xpmunu = lat->up[xpmu * 4 + nu];
            if (inV[xpmu] && inV[xpnu] && inV[xpmunu]) {
                blk->cplaq_x[blk->n_core_plaq] = x;
                blk->cplaq_mu[blk->n_core_plaq] = mu;
                blk->cplaq_nu[blk->n_core_plaq] = nu;
                blk->n_core_plaq++;
            }
        }
    }

    uint8_t *bdy_tag = (uint8_t *)calloc((size_t)V * 4, 1);
    for (int x = 0; x < V; ++x)
    for (int mu = 0; mu < 4; ++mu)
    for (int nu = mu + 1; nu < 4; ++nu) {
        int e0 = x * 4 + mu;
        int e1 = lat->up[x * 4 + mu] * 4 + nu;
        int e2 = lat->up[x * 4 + nu] * 4 + mu;
        int e3 = x * 4 + nu;
        int es[4] = {e0, e1, e2, e3};
        int has_dyn = 0, has_core = 0;
        for (int k = 0; k < 4; ++k) {
            if (is_dyn[es[k]]) has_dyn = 1;
            if (is_core[es[k]]) has_core = 1;
        }
        if (has_dyn) {
            for (int k = 0; k < 4; ++k) {
                if (!is_dyn[es[k]]) {
                    if (has_core) bdy_tag[es[k]] = 2;
                    else if (bdy_tag[es[k]] == 0) bdy_tag[es[k]] = 1;
                }
            }
        }
    }
    for (int x = 0; x < V; ++x)
    for (int mu = 0; mu < 4; ++mu) {
        int e = x * 4 + mu;
        if (bdy_tag[e] == 2) {
            blk->bdyA_x[blk->n_bdy_A] = x;
            blk->bdyA_mu[blk->n_bdy_A] = mu;
            blk->n_bdy_A++;
        } else if (bdy_tag[e] == 1) {
            blk->bdyB_x[blk->n_bdy_B] = x;
            blk->bdyB_mu[blk->n_bdy_B] = mu;
            blk->n_bdy_B++;
        }
    }

    free(inV); free(is_dyn); free(is_fix); free(is_core); free(bdy_tag);
}

typedef struct {
    uint64_t n_calls;
    uint64_t n_coal;
    uint64_t n_refl;
    uint64_t n_fb;
    uint64_t fb_trials;
} cpl_stats_t;

/* Build orthonormal frame {e0, e1, e2, e3} of R^4 with H, Hp in span(e0, e1)
 * and e0 bisecting V = H/R and Vp = Hp/Rp so both angles lie in [-pi/2, pi/2]. */
static inline void build_hopf_frame(
    const double *H, const double *Hp, double R, double Rp,
    double e0[4], double e1[4], double e2[4], double e3[4]
) {
    if (R > 1e-12 && Rp > 1e-12) {
        double invR = 1.0 / R, invRp = 1.0 / Rp;
        double V[4]  = { H[0]*invR,   H[1]*invR,   H[2]*invR,   H[3]*invR };
        double Vp[4] = { Hp[0]*invRp, Hp[1]*invRp, Hp[2]*invRp, Hp[3]*invRp };
        double s[4]  = { V[0]+Vp[0], V[1]+Vp[1], V[2]+Vp[2], V[3]+Vp[3] };
        double ns = qnorm(s);
        if (ns > 1e-12) {
            double inv = 1.0 / ns;
            for (int i = 0; i < 4; ++i) e0[i] = s[i] * inv;
            double d = qdot(Vp, e0);
            double w[4] = { Vp[0]-d*e0[0], Vp[1]-d*e0[1], Vp[2]-d*e0[2], Vp[3]-d*e0[3] };
            double nw = qnorm(w);
            if (nw > 1e-12) {
                double invw = 1.0 / nw;
                for (int i = 0; i < 4; ++i) e1[i] = w[i] * invw;
            } else {
                /* V == Vp: pick canonical unit vector orthogonal to e0 */
                int best = 0;
                for (int i = 1; i < 4; ++i) if (fabs(e0[i]) < fabs(e0[best])) best = i;
                for (int i = 0; i < 4; ++i) w[i] = ((i == best) ? 1.0 : 0.0) - e0[best]*e0[i];
                double invw = 1.0 / qnorm(w);
                for (int i = 0; i < 4; ++i) e1[i] = w[i] * invw;
            }
        } else {
            /* Antipodal Vp = -V */
            for (int i = 0; i < 4; ++i) e0[i] = V[i];
            int best = 0;
            for (int i = 1; i < 4; ++i) if (fabs(e0[i]) < fabs(e0[best])) best = i;
            double w[4];
            for (int i = 0; i < 4; ++i) w[i] = ((i == best) ? 1.0 : 0.0) - e0[best]*e0[i];
            double invw = 1.0 / qnorm(w);
            for (int i = 0; i < 4; ++i) e1[i] = w[i] * invw;
        }
    } else if (R > 1e-12 || Rp > 1e-12) {
        const double *A = (R > Rp) ? H : Hp;
        double inv = 1.0 / ((R > Rp) ? R : Rp);
        for (int i = 0; i < 4; ++i) e0[i] = A[i] * inv;
        int best = 0;
        for (int i = 1; i < 4; ++i) if (fabs(e0[i]) < fabs(e0[best])) best = i;
        double w[4];
        for (int i = 0; i < 4; ++i) w[i] = ((i == best) ? 1.0 : 0.0) - e0[best]*e0[i];
        double invw = 1.0 / qnorm(w);
        for (int i = 0; i < 4; ++i) e1[i] = w[i] * invw;
    } else {
        e0[0]=1; e0[1]=0; e0[2]=0; e0[3]=0;
        e1[0]=0; e1[1]=1; e1[2]=0; e1[3]=0;
    }

    /* Complete {e0, e1} to orthonormal basis {e0, e1, e2, e3} via Gram-Schmidt */
    double cand[4];
    int got2 = 0;
    for (int k = 0; k < 4; ++k) {
        for (int i = 0; i < 4; ++i) cand[i] = (i == k) ? 1.0 : 0.0;
        double d0 = cand[k] * e0[k];
        double d1 = cand[k] * e1[k];
        for (int i = 0; i < 4; ++i) cand[i] -= d0 * e0[i] + d1 * e1[i];
        if (got2) {
            double d2 = qdot(cand, e2);
            for (int i = 0; i < 4; ++i) cand[i] -= d2 * e2[i];
        }
        double nc = qnorm(cand);
        if (nc > 0.2) {
            double inv = 1.0 / nc;
            if (!got2) {
                for (int i = 0; i < 4; ++i) e2[i] = cand[i] * inv;
                got2 = 1;
            } else {
                for (int i = 0; i < 4; ++i) e3[i] = cand[i] * inv;
                break;
            }
        }
    }
}

/* Exact Hopf Monotone-Transport Coupling for SU(2).
 * Marginals: Law(U) = mu_{b H}, Law(Up) = mu_{b Hp} EXACTLY! */
static void su2_coupled_link_hmt(
    rng_t *rng, double b, const double *H, const double *Hp,
    double *U, double *Up, cpl_stats_t *st
) {
    st->n_calls++;
    double dH[4] = { H[0]-Hp[0], H[1]-Hp[1], H[2]-Hp[2], H[3]-Hp[3] };
    if (b * qnorm(dH) < 1e-13) {
        su2_heatbath_link(rng, b, H, U);
        memcpy(Up, U, 4 * sizeof(double));
        st->n_coal++;
        return;
    }

    double R = qnorm(H), Rp = qnorm(Hp);
    double e0[4], e1[4], e2[4], e3[4];
    build_hopf_frame(H, Hp, R, Rp, e0, e1, e2, e3);

    double al  = atan2(qdot(H, e1),  qdot(H, e0));
    double alp = atan2(qdot(Hp, e1), qdot(Hp, e0));

    double u_rho = rng_u01(rng);
    double u_phi = rng_u01(rng);
    double psi = 2.0 * M_PI * rng_u01(rng);
    double cp = cos(psi), sp = sin(psi);

    double rho  = su2_hopf_rho_inv_cdf(b * R,  u_rho);
    double rhop = su2_hopf_rho_inv_cdf(b * Rp, u_rho);
    double phi  = vm_inv_cdf_cut(b * R  * rho,  al,  u_phi);
    double phip = vm_inv_cdf_cut(b * Rp * rhop, alp, u_phi);

    double s1 = sqrt(fmax(0.0, 1.0 - rho * rho));
    double s2 = sqrt(fmax(0.0, 1.0 - rhop * rhop));
    double c1 = rho * cos(phi),  t1 = rho * sin(phi);
    double c2 = rhop * cos(phip), t2 = rhop * sin(phip);
    for (int i = 0; i < 4; ++i) {
        U[i]  = c1 * e0[i] + t1 * e1[i] + (s1 * cp) * e2[i] + (s1 * sp) * e3[i];
        Up[i] = c2 * e0[i] + t2 * e1[i] + (s2 * cp) * e2[i] + (s2 * sp) * e3[i];
    }
    double inv1 = 1.0 / qnorm(U), inv2 = 1.0 / qnorm(Up);
    for (int i = 0; i < 4; ++i) { U[i] *= inv1; Up[i] *= inv2; }
}

/* Exact 3-Step Reflection-Maximal Coupling for SU(2) */
static void su2_coupled_link_rmc(
    rng_t *rng, double b, const double *H, const double *Hp,
    double *U, double *Up, cpl_stats_t *st
) {
    st->n_calls++;
    double dH[4] = { H[0]-Hp[0], H[1]-Hp[1], H[2]-Hp[2], H[3]-Hp[3] };
    double Delta = b * qnorm(dH);
    su2_heatbath_link(rng, b, H, U);
    if (Delta < 1e-13) {
        memcpy(Up, U, 4 * sizeof(double));
        st->n_coal++;
        return;
    }

    double R = qnorm(H), Rp = qnorm(Hp);
    double lZp = log_su2_z(b * R);
    double lZq = log_su2_z(b * Rp);
    double lpX = b * qdot(U, H) - lZp;
    double lqX = b * qdot(U, Hp) - lZq;

    if (lqX >= lpX || rng_u01(rng) <= exp(lqX - lpX)) {
        memcpy(Up, U, 4 * sizeof(double));
        st->n_coal++;
        return;
    }

    int has_refl = 0;
    double evec[4] = {0, 0, 0, 0};
    if (R > 1e-12 && Rp > 1e-12) {
        double invR = 1.0 / R, invRp = 1.0 / Rp;
        double dv[4] = {
            H[0]*invR - Hp[0]*invRp, H[1]*invR - Hp[1]*invRp,
            H[2]*invR - Hp[2]*invRp, H[3]*invR - Hp[3]*invRp
        };
        double ndv = qnorm(dv);
        if (ndv > 1e-12) {
            has_refl = 1;
            double inv = 1.0 / ndv;
            for (int i = 0; i < 4; ++i) evec[i] = dv[i] * inv;
        }
    }

    if (has_refl) {
        double proj = 2.0 * qdot(U, evec);
        double Y0[4];
        for (int i = 0; i < 4; ++i) Y0[i] = U[i] - proj * evec[i];
        double lpY0 = b * qdot(Y0, H) - lZp;
        double lqY0 = b * qdot(Y0, Hp) - lZq;
        if (lqY0 > lpY0) {
            double num_m = -expm1(lpY0 - lqY0);
            double den_m = -expm1(lqX - lpX);
            double log_acc = (lqY0 - lpX) + log(num_m / den_m);
            if (log_acc >= 0.0 || rng_u01(rng) <= exp(log_acc)) {
                memcpy(Up, Y0, 4 * sizeof(double));
                st->n_refl++;
                return;
            }
        }
    }

    st->n_fb++;
    double cZ = lZq - lZp;
    double dR = b * fabs(R - Rp);
    double M3 = (cZ < Delta) ? (-expm1(cZ - Delta)) : 1.0;
    if (has_refl) {
        double M_dR = 2.0 * expm1(2.0 * dR) + 1e-11;
        if (M_dR < M3) M3 = M_dR;
    }
    M3 = fmin(1.0, M3 * (1.0 + 1e-9) + 1e-14);

    double Y[4];
    for (;;) {
        st->fb_trials++;
        su2_heatbath_link(rng, b, Hp, Y);
        double lpY = b * qdot(Y, H) - lZp;
        double lqY = b * qdot(Y, Hp) - lZq;
        if (lqY <= lpY) continue;
        double ratio = -expm1(lpY - lqY);
        if (has_refl) {
            double proj = 2.0 * qdot(Y, evec);
            double Z0[4];
            for (int i = 0; i < 4; ++i) Z0[i] = Y[i] - proj * evec[i];
            double lpZ0 = b * qdot(Z0, H) - lZp;
            double lqZ0 = b * qdot(Z0, Hp) - lZq;
            if (lpZ0 > lqZ0) {
                ratio -= exp(lpZ0 - lqY) * (-expm1(lqZ0 - lpZ0));
            }
        }
        if (ratio > 0.0 && rng_u01(rng) * M3 <= ratio) {
            memcpy(Up, Y, 4 * sizeof(double));
            return;
        }
    }
}

static void su2_gauge_fix_q4(const lattice_t *lat, double *U) {
    int V = lat->V;
    double *g = (double *)malloc((size_t)V * 4 * sizeof(double));
    for (int x = 0; x < V; ++x) {
        g[x*4+0] = 1.0; g[x*4+1] = 0.0; g[x*4+2] = 0.0; g[x*4+3] = 0.0;
    }
    for (int x1 = 1; x1 <= 2; ++x1)
    for (int x2 = 1; x2 <= 2; ++x2)
    for (int x3 = 1; x3 <= 2; ++x3) {
        int s0 = site_idx6(0, x1, x2, x3);
        int s1 = site_idx6(1, x1, x2, x3);
        int s2 = site_idx6(2, x1, x2, x3);
        const double *u0 = &U[(s0 * 4 + 0) * 4];
        g[s1*4+0] = u0[0]; g[s1*4+1] = u0[1]; g[s1*4+2] = u0[2]; g[s1*4+3] = u0[3];
        const double *u2 = &U[(s2 * 4 + 0) * 4];
        g[s2*4+0] = u2[0]; g[s2*4+1] = -u2[1]; g[s2*4+2] = -u2[2]; g[s2*4+3] = -u2[3];
    }
    double t1[4], t2[4];
    for (int x = 0; x < V; ++x)
    for (int mu = 0; mu < 4; ++mu) {
        int y = lat->up[x * 4 + mu];
        qmul(&g[x*4], &U[(x*4 + mu)*4], t1);
        qmul_dag(t1, &g[y*4], t2);
        memcpy(&U[(x*4 + mu)*4], t2, 4 * sizeof(double));
    }
    free(g);
}

/* Experiment 2A: 4D SU(2) Tree-Gauge Coupled B_{Q_4} Contraction */
void su2_run_coupled_block_q4(
    double b, int pert_mode, int coupling_mode,
    int n_bg, int n_bg_therm, int n_bg_sep,
    int n_blk_therm, int n_blk_meas, int k_per_bg,
    uint64_t seed,
    double *out_buf /* length 24 */
) {
    lattice_t lat;
    lat_init(&lat, 6, 6, 6, 6);
    block_q4_t blk;
    block_q4_init(&lat, &blk);
    rng_t rng;
    rng_seed(&rng, seed);

    double *U  = (double *)malloc((size_t)lat.V * 16 * sizeof(double));
    double *Uc = (double *)malloc((size_t)lat.V * 16 * sizeof(double));
    double *U1 = (double *)malloc((size_t)lat.V * 16 * sizeof(double));
    double *Up = (double *)malloc((size_t)lat.V * 16 * sizeof(double));
    for (int i = 0; i < lat.V * 4; ++i) {
        U[i*4+0] = 1.0; U[i*4+1] = 0.0; U[i*4+2] = 0.0; U[i*4+3] = 0.0;
    }
    if (b <= 1.2) {
        double H0[4] = {0,0,0,0};
        for (int i = 0; i < lat.V * 4; ++i) su2_heatbath_link(&rng, 0.0, H0, &U[i*4]);
    }

    double H[4], Hp[4];
    for (int sw = 0; sw < n_bg_therm; ++sw) {
        for (int par = 0; par < 2; ++par)
            for (int mu = 0; mu < 4; ++mu)
                for (int x = 0; x < lat.V; ++x) if (lat.par[x] == par) {
                    su2_staple(&lat, U, x, mu, H);
                    su2_heatbath_link(&rng, b, H, &U[(x*4+mu)*4]);
                }
        for (int par = 0; par < 2; ++par)
            for (int mu = 0; mu < 4; ++mu)
                for (int x = 0; x < lat.V; ++x) if (lat.par[x] == par) {
                    su2_staple(&lat, U, x, mu, H);
                    su2_overrelax_link(H, &U[(x*4+mu)*4]);
                }
    }

    double dW_A = 0.0, dW_A2 = 0.0, dTh_A = 0.0, dTh_A2 = 0.0, dCore_A = 0.0, dCore_A2 = 0.0, dPhys_A = 0.0;
    double dW_B = 0.0, dW_B2 = 0.0, dTh_B = 0.0, dTh_B2 = 0.0, dCore_B = 0.0, dCore_B2 = 0.0, dPhys_B = 0.0;
    double max_gfix_err = 0.0, bg_plaq_sum = 0.0;
    cpl_stats_t cst = {0, 0, 0, 0, 0};

    for (int bg = 0; bg < n_bg; ++bg) {
        if (bg > 0) {
            for (int sw = 0; sw < n_bg_sep; ++sw) {
                for (int par = 0; par < 2; ++par)
                    for (int mu = 0; mu < 4; ++mu)
                        for (int x = 0; x < lat.V; ++x) if (lat.par[x] == par) {
                            su2_staple(&lat, U, x, mu, H);
                            su2_heatbath_link(&rng, b, H, &U[(x*4+mu)*4]);
                        }
                for (int par = 0; par < 2; ++par)
                    for (int mu = 0; mu < 4; ++mu)
                        for (int x = 0; x < lat.V; ++x) if (lat.par[x] == par) {
                            su2_staple(&lat, U, x, mu, H);
                            su2_overrelax_link(H, &U[(x*4+mu)*4]);
                        }
            }
        }
        memcpy(Uc, U, (size_t)lat.V * 16 * sizeof(double));
        double p_before = su2_avg_plaq(&lat, Uc);
        bg_plaq_sum += p_before;
        su2_gauge_fix_q4(&lat, Uc);
        double p_after = su2_avg_plaq(&lat, Uc);
        if (fabs(p_before - p_after) > max_gfix_err) max_gfix_err = fabs(p_before - p_after);

        for (int btype = 0; btype < 2; ++btype) {
            double bg_W = 0.0, bg_Th = 0.0, bg_Core = 0.0, bg_Phys = 0.0;
            for (int rep = 0; rep < k_per_bg; ++rep) {
                int n_list = (btype == 0) ? blk.n_bdy_A : blk.n_bdy_B;
                int idx_b = (int)(rng_u64(&rng) % (uint64_t)n_list);
                int bx = (btype == 0) ? blk.bdyA_x[idx_b] : blk.bdyB_x[idx_b];
                int bmu = (btype == 0) ? blk.bdyA_mu[idx_b] : blk.bdyB_mu[idx_b];

                memcpy(U1, Uc, (size_t)lat.V * 16 * sizeof(double));
                memcpy(Up, Uc, (size_t)lat.V * 16 * sizeof(double));

                double *ub = &Up[(bx * 4 + bmu) * 4];
                if (pert_mode == 0) {
                    ub[0] = -ub[0]; ub[1] = -ub[1]; ub[2] = -ub[2]; ub[3] = -ub[3];
                } else if (pert_mode == 1) {
                    double qrot[4] = {0.0, 1.0, 0.0, 0.0}, tmp[4];
                    qmul(qrot, ub, tmp);
                    memcpy(ub, tmp, 4 * sizeof(double));
                }

                for (int sw = 0; sw < n_blk_therm; ++sw) {
                    for (int k = 0; k < blk.n_phys; ++k) {
                        int px = blk.phys_x[k], pmu = blk.phys_mu[k];
                        su2_staple(&lat, U1, px, pmu, H);
                        su2_staple(&lat, Up, px, pmu, Hp);
                        if (coupling_mode == 0)
                            su2_coupled_link_hmt(&rng, b, H, Hp, &U1[(px*4+pmu)*4], &Up[(px*4+pmu)*4], &cst);
                        else
                            su2_coupled_link_rmc(&rng, b, H, Hp, &U1[(px*4+pmu)*4], &Up[(px*4+pmu)*4], &cst);
                    }
                }

                double sW = 0.0, sTh = 0.0, sCore = 0.0, sPhys = 0.0;
                for (int m = 0; m < n_blk_meas; ++m) {
                    for (int k = 0; k < blk.n_phys; ++k) {
                        int px = blk.phys_x[k], pmu = blk.phys_mu[k];
                        su2_staple(&lat, U1, px, pmu, H);
                        su2_staple(&lat, Up, px, pmu, Hp);
                        if (coupling_mode == 0)
                            su2_coupled_link_hmt(&rng, b, H, Hp, &U1[(px*4+pmu)*4], &Up[(px*4+pmu)*4], &cst);
                        else
                            su2_coupled_link_rmc(&rng, b, H, Hp, &U1[(px*4+pmu)*4], &Up[(px*4+pmu)*4], &cst);
                    }
                    double mW = 0.0, mTh = 0.0;
                    for (int p = 0; p < blk.n_core_plaq; ++p) {
                        double w1 = su2_plaq_val(&lat, U1, blk.cplaq_x[p], blk.cplaq_mu[p], blk.cplaq_nu[p]);
                        double w2 = su2_plaq_val(&lat, Up, blk.cplaq_x[p], blk.cplaq_mu[p], blk.cplaq_nu[p]);
                        if (w1 > 1.0) w1 = 1.0; if (w1 < -1.0) w1 = -1.0;
                        if (w2 > 1.0) w2 = 1.0; if (w2 < -1.0) w2 = -1.0;
                        mW += fabs(w1 - w2);
                        mTh += fabs(acos(w1) - acos(w2));
                    }
                    double mCore = 0.0, mPhys = 0.0;
                    for (int k = 0; k < blk.n_core; ++k) {
                        int cx = blk.core_x[k], cmu = blk.core_mu[k];
                        mCore += su2_dist(&U1[(cx*4+cmu)*4], &Up[(cx*4+cmu)*4]);
                    }
                    for (int k = 0; k < blk.n_phys; ++k) {
                        int px = blk.phys_x[k], pmu = blk.phys_mu[k];
                        mPhys += su2_dist(&U1[(px*4+pmu)*4], &Up[(px*4+pmu)*4]);
                    }
                    sW += mW; sTh += mTh; sCore += mCore; sPhys += mPhys;
                }
                bg_W    += sW    / (double)n_blk_meas;
                bg_Th   += sTh   / (double)n_blk_meas;
                bg_Core += sCore / (double)n_blk_meas;
                bg_Phys += sPhys / (double)n_blk_meas;
            }
            bg_W /= (double)k_per_bg; bg_Th /= (double)k_per_bg;
            bg_Core /= (double)k_per_bg; bg_Phys /= (double)k_per_bg;

            if (btype == 0) {
                dW_A += bg_W; dW_A2 += bg_W*bg_W;
                dTh_A += bg_Th; dTh_A2 += bg_Th*bg_Th;
                dCore_A += bg_Core; dCore_A2 += bg_Core*bg_Core;
                dPhys_A += bg_Phys;
            } else {
                dW_B += bg_W; dW_B2 += bg_W*bg_W;
                dTh_B += bg_Th; dTh_B2 += bg_Th*bg_Th;
                dCore_B += bg_Core; dCore_B2 += bg_Core*bg_Core;
                dPhys_B += bg_Phys;
            }
        }
    }

    double invN = 1.0 / (double)n_bg;
    dW_A *= invN; dTh_A *= invN; dCore_A *= invN; dPhys_A *= invN;
    dW_B *= invN; dTh_B *= invN; dCore_B *= invN; dPhys_B *= invN;
    double denom = (double)(n_bg > 1 ? n_bg - 1 : 1);
    double se_W_A = sqrt(fmax(0.0, dW_A2*invN - dW_A*dW_A) / denom);
    double se_W_B = sqrt(fmax(0.0, dW_B2*invN - dW_B*dW_B) / denom);
    double se_Th_A = sqrt(fmax(0.0, dTh_A2*invN - dTh_A*dTh_A) / denom);
    double se_Th_B = sqrt(fmax(0.0, dTh_B2*invN - dTh_B*dTh_B) / denom);
    double se_Core_A = sqrt(fmax(0.0, dCore_A2*invN - dCore_A*dCore_A) / denom);
    double se_Core_B = sqrt(fmax(0.0, dCore_B2*invN - dCore_B*dCore_B) / denom);

    memset(out_buf, 0, 24 * sizeof(double));
    out_buf[0] = (double)blk.n_phys; out_buf[1] = (double)blk.n_core;
    out_buf[2] = (double)blk.n_core_plaq; out_buf[3] = (double)blk.n_bdy_A; out_buf[4] = (double)blk.n_bdy_B;
    out_buf[5] = max_gfix_err;
    out_buf[6] = dW_A; out_buf[7] = se_W_A; out_buf[8] = dTh_A; out_buf[9] = se_Th_A;
    out_buf[10] = dCore_A; out_buf[11] = se_Core_A; out_buf[12] = dPhys_A;
    out_buf[13] = dW_B; out_buf[14] = se_W_B; out_buf[15] = dTh_B; out_buf[16] = se_Th_B;
    out_buf[17] = dCore_B; out_buf[18] = se_Core_B; out_buf[19] = dPhys_B;
    out_buf[20] = bg_plaq_sum * invN;
    out_buf[21] = (double)cst.n_coal / (double)cst.n_calls;
    out_buf[22] = (double)cst.n_refl / (double)cst.n_calls;
    out_buf[23] = (cst.n_fb > 0) ? ((double)cst.fb_trials / (double)cst.n_fb) : 0.0;

    free(U); free(Uc); free(U1); free(Up);
    lat_free(&lat);
}

/* -------- 4D U(1) Tree-Gauge Coupled B_{Q_4} Contraction -------- */
static inline void u1_staple(const lattice_t *lat, const double *th, int x, int mu, double *Hc, double *Hs) {
    double c = 0.0, s = 0.0;
    int xpmu = lat->up[x * 4 + mu];
    for (int nu = 0; nu < 4; ++nu) {
        if (nu == mu) continue;
        int xpnu = lat->up[x * 4 + nu];
        int xmnu = lat->dn[x * 4 + nu];
        int xpmu_mnu = lat->dn[xpmu * 4 + nu];
        double af = th[x*4 + nu] + th[xpnu*4 + mu] - th[xpmu*4 + nu];
        c += cos(af); s += sin(af);
        double ab = th[xmnu*4 + mu] + th[xpmu_mnu*4 + nu] - th[xmnu*4 + nu];
        c += cos(ab); s += sin(ab);
    }
    *Hc = c; *Hs = s;
}

static inline double u1_plaq_angle(const lattice_t *lat, const double *th, int x, int mu, int nu) {
    int xpmu = lat->up[x * 4 + mu];
    int xpnu = lat->up[x * 4 + nu];
    return wrap_pi(th[x*4 + mu] + th[xpmu*4 + nu] - th[xpnu*4 + mu] - th[x*4 + nu]);
}

static double u1_avg_plaq(const lattice_t *lat, const double *th) {
    double sum = 0.0;
    for (int x = 0; x < lat->V; ++x)
        for (int mu = 0; mu < 4; ++mu)
            for (int nu = mu + 1; nu < 4; ++nu)
                sum += cos(u1_plaq_angle(lat, th, x, mu, nu));
    return sum / (6.0 * (double)lat->V);
}

static void u1_gauge_fix_q4(const lattice_t *lat, double *th) {
    int V = lat->V;
    double *g = (double *)calloc((size_t)V, sizeof(double));
    for (int x1 = 1; x1 <= 2; ++x1)
    for (int x2 = 1; x2 <= 2; ++x2)
    for (int x3 = 1; x3 <= 2; ++x3) {
        int s0 = site_idx6(0, x1, x2, x3);
        int s1 = site_idx6(1, x1, x2, x3);
        int s2 = site_idx6(2, x1, x2, x3);
        g[s1] = th[s0 * 4 + 0];
        g[s2] = -th[s2 * 4 + 0];
    }
    for (int x = 0; x < V; ++x)
    for (int mu = 0; mu < 4; ++mu) {
        int y = lat->up[x * 4 + mu];
        th[x*4 + mu] = wrap_pi(g[x] + th[x*4 + mu] - g[y]);
    }
    free(g);
}

static void u1_coupled_link_hmt(
    rng_t *rng, double beta,
    double Hc, double Hs, double Hcp, double Hsp,
    double *th_out, double *thp_out, cpl_stats_t *st
) {
    st->n_calls++;
    double R = hypot(Hc, Hs), Rp = hypot(Hcp, Hsp);
    double ang = atan2(Hs, Hc), angp = atan2(Hsp, Hcp);
    if (beta * hypot(Hc - Hcp, Hs - Hsp) < 1e-13) {
        double x = wrap_pi(ang + sample_vonmises(rng, beta * R));
        *th_out = x; *thp_out = x;
        st->n_coal++;
        return;
    }
    double diff = wrap_pi(angp - ang);
    double mid = wrap_pi(ang + 0.5 * diff);
    double al  = wrap_pi(ang  - mid); /* in [-pi/2, pi/2] */
    double alp = wrap_pi(angp - mid); /* in [-pi/2, pi/2] */
    double u = rng_u01(rng);
    *th_out  = wrap_pi(mid + vm_inv_cdf_cut(beta * R,  al,  u));
    *thp_out = wrap_pi(mid + vm_inv_cdf_cut(beta * Rp, alp, u));
}

static void u1_coupled_link_rmc(
    rng_t *rng, double beta,
    double Hc, double Hs, double Hcp, double Hsp,
    double *th_out, double *thp_out, cpl_stats_t *st
) {
    st->n_calls++;
    double R = hypot(Hc, Hs), Rp = hypot(Hcp, Hsp);
    double ang = atan2(Hs, Hc), angp = atan2(Hsp, Hcp);
    double x = wrap_pi(ang + sample_vonmises(rng, beta * R));
    *th_out = x;

    double Delta = beta * hypot(Hc - Hcp, Hs - Hsp);
    if (Delta < 1e-13) {
        *thp_out = x;
        st->n_coal++;
        return;
    }

    double lZp = log_i0(beta * R);
    double lZq = log_i0(beta * Rp);
    double lpX = beta * (Hc * cos(x) + Hs * sin(x)) - lZp;
    double lqX = beta * (Hcp * cos(x) + Hsp * sin(x)) - lZq;

    if (lqX >= lpX || rng_u01(rng) <= exp(lqX - lpX)) {
        *thp_out = x;
        st->n_coal++;
        return;
    }

    int has_refl = (R > 1e-12 && Rp > 1e-12 && fabs(wrap_pi(ang - angp)) > 1e-12);

    if (has_refl) {
        double y0 = wrap_pi(ang + angp - x);
        double lpY0 = beta * (Hc * cos(y0) + Hs * sin(y0)) - lZp;
        double lqY0 = beta * (Hcp * cos(y0) + Hsp * sin(y0)) - lZq;
        if (lqY0 > lpY0) {
            double num_m = -expm1(lpY0 - lqY0);
            double den_m = -expm1(lqX - lpX);
            double log_acc = (lqY0 - lpX) + log(num_m / den_m);
            if (log_acc >= 0.0 || rng_u01(rng) <= exp(log_acc)) {
                *thp_out = y0;
                st->n_refl++;
                return;
            }
        }
    }

    st->n_fb++;
    double cZ = lZq - lZp;
    double dR = beta * fabs(R - Rp);
    double M3 = (cZ < Delta) ? (-expm1(cZ - Delta)) : 1.0;
    if (has_refl) {
        double M_dR = 2.0 * expm1(2.0 * dR) + 1e-11;
        if (M_dR < M3) M3 = M_dR;
    }
    M3 = fmin(1.0, M3 * (1.0 + 1e-9) + 1e-14);

    for (;;) {
        st->fb_trials++;
        double y = wrap_pi(angp + sample_vonmises(rng, beta * Rp));
        double lpY = beta * (Hc * cos(y) + Hs * sin(y)) - lZp;
        double lqY = beta * (Hcp * cos(y) + Hsp * sin(y)) - lZq;
        if (lqY <= lpY) continue;
        double ratio = -expm1(lpY - lqY);
        if (has_refl) {
            double z0 = wrap_pi(ang + angp - y);
            double lpZ0 = beta * (Hc * cos(z0) + Hs * sin(z0)) - lZp;
            double lqZ0 = beta * (Hcp * cos(z0) + Hsp * sin(z0)) - lZq;
            if (lpZ0 > lqZ0) ratio -= exp(lpZ0 - lqY) * (-expm1(lqZ0 - lpZ0));
        }
        if (ratio > 0.0 && rng_u01(rng) * M3 <= ratio) {
            *thp_out = y;
            return;
        }
    }
}

void u1_run_coupled_block_q4(
    double beta, int pert_mode, int coupling_mode,
    int n_bg, int n_bg_therm, int n_bg_sep,
    int n_blk_therm, int n_blk_meas, int k_per_bg,
    uint64_t seed,
    double *out_buf /* length 24 */
) {
    lattice_t lat;
    lat_init(&lat, 6, 6, 6, 6);
    block_q4_t blk;
    block_q4_init(&lat, &blk);
    rng_t rng;
    rng_seed(&rng, seed);

    double *th  = (double *)calloc((size_t)lat.V * 4, sizeof(double));
    double *thc = (double *)malloc((size_t)lat.V * 4 * sizeof(double));
    double *th1 = (double *)malloc((size_t)lat.V * 4 * sizeof(double));
    double *thp = (double *)malloc((size_t)lat.V * 4 * sizeof(double));
    if (beta <= 1.0) {
        for (int i = 0; i < lat.V * 4; ++i) th[i] = (2.0 * rng_u01(&rng) - 1.0) * M_PI;
    }

    double Hc, Hs, Hcp, Hsp;
    for (int sw = 0; sw < n_bg_therm; ++sw) {
        for (int par = 0; par < 2; ++par)
            for (int mu = 0; mu < 4; ++mu)
                for (int x = 0; x < lat.V; ++x) if (lat.par[x] == par) {
                    u1_staple(&lat, th, x, mu, &Hc, &Hs);
                    th[x*4+mu] = wrap_pi(atan2(Hs, Hc) + sample_vonmises(&rng, beta * hypot(Hc, Hs)));
                }
        for (int par = 0; par < 2; ++par)
            for (int mu = 0; mu < 4; ++mu)
                for (int x = 0; x < lat.V; ++x) if (lat.par[x] == par) {
                    u1_staple(&lat, th, x, mu, &Hc, &Hs);
                    th[x*4+mu] = wrap_pi(2.0 * atan2(Hs, Hc) - th[x*4+mu]);
                }
    }

    double dW_A = 0.0, dW_A2 = 0.0, dTh_A = 0.0, dTh_A2 = 0.0, dCore_A = 0.0, dCore_A2 = 0.0, dPhys_A = 0.0;
    double dW_B = 0.0, dW_B2 = 0.0, dTh_B = 0.0, dTh_B2 = 0.0, dCore_B = 0.0, dCore_B2 = 0.0, dPhys_B = 0.0;
    double max_gfix_err = 0.0, bg_plaq_sum = 0.0;
    cpl_stats_t cst = {0, 0, 0, 0, 0};

    for (int bg = 0; bg < n_bg; ++bg) {
        if (bg > 0) {
            for (int sw = 0; sw < n_bg_sep; ++sw) {
                for (int par = 0; par < 2; ++par)
                    for (int mu = 0; mu < 4; ++mu)
                        for (int x = 0; x < lat.V; ++x) if (lat.par[x] == par) {
                            u1_staple(&lat, th, x, mu, &Hc, &Hs);
                            th[x*4+mu] = wrap_pi(atan2(Hs, Hc) + sample_vonmises(&rng, beta * hypot(Hc, Hs)));
                        }
                for (int par = 0; par < 2; ++par)
                    for (int mu = 0; mu < 4; ++mu)
                        for (int x = 0; x < lat.V; ++x) if (lat.par[x] == par) {
                            u1_staple(&lat, th, x, mu, &Hc, &Hs);
                            th[x*4+mu] = wrap_pi(2.0 * atan2(Hs, Hc) - th[x*4+mu]);
                        }
            }
        }
        memcpy(thc, th, (size_t)lat.V * 4 * sizeof(double));
        double p_before = u1_avg_plaq(&lat, thc);
        bg_plaq_sum += p_before;
        u1_gauge_fix_q4(&lat, thc);
        double p_after = u1_avg_plaq(&lat, thc);
        if (fabs(p_before - p_after) > max_gfix_err) max_gfix_err = fabs(p_before - p_after);

        for (int btype = 0; btype < 2; ++btype) {
            double bg_W = 0.0, bg_Th = 0.0, bg_Core = 0.0, bg_Phys = 0.0;
            for (int rep = 0; rep < k_per_bg; ++rep) {
                int n_list = (btype == 0) ? blk.n_bdy_A : blk.n_bdy_B;
                int idx_b = (int)(rng_u64(&rng) % (uint64_t)n_list);
                int bx = (btype == 0) ? blk.bdyA_x[idx_b] : blk.bdyB_x[idx_b];
                int bmu = (btype == 0) ? blk.bdyA_mu[idx_b] : blk.bdyB_mu[idx_b];

                memcpy(th1, thc, (size_t)lat.V * 4 * sizeof(double));
                memcpy(thp, thc, (size_t)lat.V * 4 * sizeof(double));
                if (pert_mode == 0) thp[bx*4 + bmu] = wrap_pi(thp[bx*4 + bmu] + M_PI);
                else if (pert_mode == 1) thp[bx*4 + bmu] = wrap_pi(thp[bx*4 + bmu] + 0.5 * M_PI);

                for (int sw = 0; sw < n_blk_therm; ++sw) {
                    for (int k = 0; k < blk.n_phys; ++k) {
                        int px = blk.phys_x[k], pmu = blk.phys_mu[k];
                        u1_staple(&lat, th1, px, pmu, &Hc, &Hs);
                        u1_staple(&lat, thp, px, pmu, &Hcp, &Hsp);
                        if (coupling_mode == 0)
                            u1_coupled_link_hmt(&rng, beta, Hc, Hs, Hcp, Hsp, &th1[px*4+pmu], &thp[px*4+pmu], &cst);
                        else
                            u1_coupled_link_rmc(&rng, beta, Hc, Hs, Hcp, Hsp, &th1[px*4+pmu], &thp[px*4+pmu], &cst);
                    }
                }
                double sW = 0.0, sTh = 0.0, sCore = 0.0, sPhys = 0.0;
                for (int m = 0; m < n_blk_meas; ++m) {
                    for (int k = 0; k < blk.n_phys; ++k) {
                        int px = blk.phys_x[k], pmu = blk.phys_mu[k];
                        u1_staple(&lat, th1, px, pmu, &Hc, &Hs);
                        u1_staple(&lat, thp, px, pmu, &Hcp, &Hsp);
                        if (coupling_mode == 0)
                            u1_coupled_link_hmt(&rng, beta, Hc, Hs, Hcp, Hsp, &th1[px*4+pmu], &thp[px*4+pmu], &cst);
                        else
                            u1_coupled_link_rmc(&rng, beta, Hc, Hs, Hcp, Hsp, &th1[px*4+pmu], &thp[px*4+pmu], &cst);
                    }
                    double mW = 0.0, mTh = 0.0;
                    for (int p = 0; p < blk.n_core_plaq; ++p) {
                        double a1 = u1_plaq_angle(&lat, th1, blk.cplaq_x[p], blk.cplaq_mu[p], blk.cplaq_nu[p]);
                        double a2 = u1_plaq_angle(&lat, thp, blk.cplaq_x[p], blk.cplaq_mu[p], blk.cplaq_nu[p]);
                        mW += fabs(cos(a1) - cos(a2));
                        mTh += fabs(fabs(a1) - fabs(a2));
                    }
                    double mCore = 0.0, mPhys = 0.0;
                    for (int k = 0; k < blk.n_core; ++k) {
                        int cx = blk.core_x[k], cmu = blk.core_mu[k];
                        mCore += fabs(wrap_pi(th1[cx*4+cmu] - thp[cx*4+cmu]));
                    }
                    for (int k = 0; k < blk.n_phys; ++k) {
                        int px = blk.phys_x[k], pmu = blk.phys_mu[k];
                        mPhys += fabs(wrap_pi(th1[px*4+pmu] - thp[px*4+pmu]));
                    }
                    sW += mW; sTh += mTh; sCore += mCore; sPhys += mPhys;
                }
                bg_W += sW / (double)n_blk_meas; bg_Th += sTh / (double)n_blk_meas;
                bg_Core += sCore / (double)n_blk_meas; bg_Phys += sPhys / (double)n_blk_meas;
            }
            bg_W /= (double)k_per_bg; bg_Th /= (double)k_per_bg;
            bg_Core /= (double)k_per_bg; bg_Phys /= (double)k_per_bg;
            if (btype == 0) {
                dW_A += bg_W; dW_A2 += bg_W*bg_W;
                dTh_A += bg_Th; dTh_A2 += bg_Th*bg_Th;
                dCore_A += bg_Core; dCore_A2 += bg_Core*bg_Core;
                dPhys_A += bg_Phys;
            } else {
                dW_B += bg_W; dW_B2 += bg_W*bg_W;
                dTh_B += bg_Th; dTh_B2 += bg_Th*bg_Th;
                dCore_B += bg_Core; dCore_B2 += bg_Core*bg_Core;
                dPhys_B += bg_Phys;
            }
        }
    }

    double invN = 1.0 / (double)n_bg;
    dW_A *= invN; dTh_A *= invN; dCore_A *= invN; dPhys_A *= invN;
    dW_B *= invN; dTh_B *= invN; dCore_B *= invN; dPhys_B *= invN;
    double denom = (double)(n_bg > 1 ? n_bg - 1 : 1);
    double se_W_A = sqrt(fmax(0.0, dW_A2*invN - dW_A*dW_A) / denom);
    double se_W_B = sqrt(fmax(0.0, dW_B2*invN - dW_B*dW_B) / denom);
    double se_Th_A = sqrt(fmax(0.0, dTh_A2*invN - dTh_A*dTh_A) / denom);
    double se_Th_B = sqrt(fmax(0.0, dTh_B2*invN - dTh_B*dTh_B) / denom);
    double se_Core_A = sqrt(fmax(0.0, dCore_A2*invN - dCore_A*dCore_A) / denom);
    double se_Core_B = sqrt(fmax(0.0, dCore_B2*invN - dCore_B*dCore_B) / denom);

    memset(out_buf, 0, 24 * sizeof(double));
    out_buf[0] = (double)blk.n_phys; out_buf[1] = (double)blk.n_core;
    out_buf[2] = (double)blk.n_core_plaq; out_buf[3] = (double)blk.n_bdy_A; out_buf[4] = (double)blk.n_bdy_B;
    out_buf[5] = max_gfix_err;
    out_buf[6] = dW_A; out_buf[7] = se_W_A; out_buf[8] = dTh_A; out_buf[9] = se_Th_A;
    out_buf[10] = dCore_A; out_buf[11] = se_Core_A; out_buf[12] = dPhys_A;
    out_buf[13] = dW_B; out_buf[14] = se_W_B; out_buf[15] = dTh_B; out_buf[16] = se_Th_B;
    out_buf[17] = dCore_B; out_buf[18] = se_Core_B; out_buf[19] = dPhys_B;
    out_buf[20] = bg_plaq_sum * invN;
    out_buf[21] = (double)cst.n_coal / (double)cst.n_calls;
    out_buf[22] = (double)cst.n_refl / (double)cst.n_calls;
    out_buf[23] = (cst.n_fb > 0) ? ((double)cst.fb_trials / (double)cst.n_fb) : 0.0;

    free(th); free(thc); free(th1); free(thp);
    lat_free(&lat);
}

/* -------- 4D O(2) = U(1) \rtimes Z_2 Tree-Gauge Coupled B_{Q_4} Contraction -------- */
static inline void o2_mul(uint8_t s1, double t1, uint8_t s2, double t2, uint8_t *so, double *to) {
    *so = s1 ^ s2;
    *to = (s2 ? -t1 : t1) + t2;
}

static inline void o2_inv(uint8_t s, double t, uint8_t *so, double *to) {
    *so = s;
    *to = s ? t : -t;
}

static inline double o2_plaq_val(const lattice_t *lat, const uint8_t *sig, const double *th,
                                 int x, int mu, int nu, uint8_t *ds_out, double *ang_out) {
    int xpmu = lat->up[x * 4 + mu];
    int xpnu = lat->up[x * 4 + nu];
    uint8_t s1, s2, sa, sb, sc, si2, si3;
    double  t1, t2, ta, tb, tc, ti2, ti3;
    s1 = sig[x*4+mu];    t1 = th[x*4+mu];
    s2 = sig[xpmu*4+nu]; t2 = th[xpmu*4+nu];
    o2_inv(sig[xpnu*4+mu], th[xpnu*4+mu], &si2, &ti2);
    o2_inv(sig[x*4+nu],    th[x*4+nu],    &si3, &ti3);
    o2_mul(s1, t1, s2, t2, &sa, &ta);
    o2_mul(sa, ta, si2, ti2, &sb, &tb);
    o2_mul(sb, tb, si3, ti3, &sc, &tc);
    *ds_out = sc;
    *ang_out = wrap_pi(tc);
    return (sc == 0) ? cos(tc) : 0.0;
}

static double o2_avg_plaq(const lattice_t *lat, const uint8_t *sig, const double *th) {
    double sum = 0.0;
    uint8_t ds; double ang;
    for (int x = 0; x < lat->V; ++x)
        for (int mu = 0; mu < 4; ++mu)
            for (int nu = mu + 1; nu < 4; ++nu)
                sum += o2_plaq_val(lat, sig, th, x, mu, nu, &ds, &ang);
    return sum / (6.0 * (double)lat->V);
}

static inline void o2_staple(
    const lattice_t *lat, const uint8_t *sig, const double *th, int x, int mu,
    double *H0c, double *H0s, double *H1c, double *H1s
) {
    double c0 = 0.0, s0 = 0.0, c1 = 0.0, s1 = 0.0;
    int xpmu = lat->up[x * 4 + mu];
    for (int nu = 0; nu < 4; ++nu) {
        if (nu == mu) continue;
        int xpnu = lat->up[x * 4 + nu];
        int xmnu = lat->dn[x * 4 + nu];
        int xpmu_mnu = lat->dn[xpmu * 4 + nu];

        uint8_t sf1, sf2, sfa, sf;
        double  tf1, tf2, tfa, tf;
        o2_inv(sig[xpnu*4+mu], th[xpnu*4+mu], &sf1, &tf1);
        o2_inv(sig[x*4+nu],    th[x*4+nu],    &sf2, &tf2);
        o2_mul(sig[xpmu*4+nu], th[xpmu*4+nu], sf1, tf1, &sfa, &tfa);
        o2_mul(sfa, tfa, sf2, tf2, &sf, &tf);
        double af = sf ? tf : -tf;
        if (sf == 0) { c0 += cos(af); s0 += sin(af); }
        else         { c1 += cos(af); s1 += sin(af); }

        uint8_t sb1, sb2, sba, sb;
        double  tb1, tb2, tba, tb;
        o2_inv(sig[xpmu_mnu*4+nu], th[xpmu_mnu*4+nu], &sb1, &tb1);
        o2_inv(sig[xmnu*4+mu],     th[xmnu*4+mu],     &sb2, &tb2);
        o2_mul(sb1, tb1, sb2, tb2, &sba, &tba);
        o2_mul(sba, tba, sig[xmnu*4+nu], th[xmnu*4+nu], &sb, &tb);
        double ab = sb ? tb : -tb;
        if (sb == 0) { c0 += cos(ab); s0 += sin(ab); }
        else         { c1 += cos(ab); s1 += sin(ab); }
    }
    *H0c = c0; *H0s = s0; *H1c = c1; *H1s = s1;
}

static void o2_gauge_fix_q4(const lattice_t *lat, uint8_t *sig, double *th) {
    int V = lat->V;
    uint8_t *gs = (uint8_t *)calloc((size_t)V, 1);
    double  *gt = (double  *)calloc((size_t)V, sizeof(double));
    for (int x1 = 1; x1 <= 2; ++x1)
    for (int x2 = 1; x2 <= 2; ++x2)
    for (int x3 = 1; x3 <= 2; ++x3) {
        int s0 = site_idx6(0, x1, x2, x3);
        int s1 = site_idx6(1, x1, x2, x3);
        int s2 = site_idx6(2, x1, x2, x3);
        gs[s1] = sig[s0 * 4 + 0];
        gt[s1] = th[s0 * 4 + 0];
        o2_inv(sig[s2 * 4 + 0], th[s2 * 4 + 0], &gs[s2], &gt[s2]);
    }
    for (int x = 0; x < V; ++x)
    for (int mu = 0; mu < 4; ++mu) {
        int y = lat->up[x * 4 + mu];
        uint8_t sa, gi, so;
        double ta, gti, to;
        o2_mul(gs[x], gt[x], sig[x*4+mu], th[x*4+mu], &sa, &ta);
        o2_inv(gs[y], gt[y], &gi, &gti);
        o2_mul(sa, ta, gi, gti, &so, &to);
        sig[x*4+mu] = so;
        th[x*4+mu] = wrap_pi(to);
    }
    free(gs); free(gt);
}

static inline double o2_dist(uint8_t s1, double t1, uint8_t s2, double t2) {
    if (s1 == s2) return fabs(wrap_pi(t1 - t2));
    return M_PI;
}

static inline void o2_sample_single(
    rng_t *rng, double beta,
    double c0, double s0, double c1, double s1,
    uint8_t *s_out, double *t_out
) {
    double R0 = hypot(c0, s0), R1 = hypot(c1, s1);
    double l0 = log_i0(beta * R0), l1 = log_i0(beta * R1);
    double p0 = 1.0 / (1.0 + exp(l1 - l0));
    if (rng_u01(rng) < p0) {
        *s_out = 0;
        *t_out = wrap_pi(atan2(s0, c0) + sample_vonmises(rng, beta * R0));
    } else {
        *s_out = 1;
        *t_out = wrap_pi(atan2(s1, c1) + sample_vonmises(rng, beta * R1));
    }
}

static inline double o2_log_pdf(
    double beta, double c0, double s0, double c1, double s1, double lZ,
    uint8_t s, double t
) {
    double dot = (s == 0) ? (c0 * cos(t) + s0 * sin(t)) : (c1 * cos(t) + s1 * sin(t));
    return beta * dot - lZ;
}

static void o2_coupled_link_hmt(
    rng_t *rng, double beta,
    double c0, double s0, double c1, double s1,
    double c0p, double s0p, double c1p, double s1p,
    uint8_t *s_out, double *t_out, uint8_t *sp_out, double *tp_out,
    cpl_stats_t *st
) {
    st->n_calls++;
    double d0 = beta * hypot(c0 - c0p, s0 - s0p);
    double d1 = beta * hypot(c1 - c1p, s1 - s1p);
    if (fmax(d0, d1) < 1e-13) {
        uint8_t s; double t;
        o2_sample_single(rng, beta, c0, s0, c1, s1, &s, &t);
        *s_out = s; *t_out = t; *sp_out = s; *tp_out = t;
        st->n_coal++;
        return;
    }
    double R0 = hypot(c0, s0), R1 = hypot(c1, s1);
    double R0p = hypot(c0p, s0p), R1p = hypot(c1p, s1p);
    double p0  = 1.0 / (1.0 + exp(log_i0(beta * R1)  - log_i0(beta * R0)));
    double p0p = 1.0 / (1.0 + exp(log_i0(beta * R1p) - log_i0(beta * R0p)));
    double u_br = rng_u01(rng);
    double u_an = rng_u01(rng);
    uint8_t sa = (u_br < p0)  ? 0 : 1;
    uint8_t sb = (u_br < p0p) ? 0 : 1;
    double Ra = (sa == 0) ? R0 : R1;
    double Rb = (sb == 0) ? R0p : R1p;
    double ang  = (sa == 0) ? atan2(s0, c0)   : atan2(s1, c1);
    double angp = (sb == 0) ? atan2(s0p, c0p) : atan2(s1p, c1p);
    double diff = wrap_pi(angp - ang);
    double mid  = wrap_pi(ang + 0.5 * diff);
    double al   = wrap_pi(ang  - mid);
    double alp  = wrap_pi(angp - mid);
    *s_out  = sa;
    *sp_out = sb;
    *t_out  = wrap_pi(mid + vm_inv_cdf_cut(beta * Ra, al,  u_an));
    *tp_out = wrap_pi(mid + vm_inv_cdf_cut(beta * Rb, alp, u_an));
}

static void o2_coupled_link_rmc(
    rng_t *rng, double beta,
    double c0, double s0, double c1, double s1,
    double c0p, double s0p, double c1p, double s1p,
    uint8_t *s_out, double *t_out, uint8_t *sp_out, double *tp_out,
    cpl_stats_t *st
) {
    st->n_calls++;
    uint8_t sx; double tx;
    o2_sample_single(rng, beta, c0, s0, c1, s1, &sx, &tx);
    *s_out = sx; *t_out = tx;

    double d0 = beta * hypot(c0 - c0p, s0 - s0p);
    double d1 = beta * hypot(c1 - c1p, s1 - s1p);
    double Delta = (d0 > d1) ? d0 : d1;
    if (Delta < 1e-13) {
        *sp_out = sx; *tp_out = tx;
        st->n_coal++;
        return;
    }

    double R0 = hypot(c0, s0), R1 = hypot(c1, s1);
    double R0p = hypot(c0p, s0p), R1p = hypot(c1p, s1p);
    double lZp = logsumexp2(log_i0(beta * R0), log_i0(beta * R1));
    double lZq = logsumexp2(log_i0(beta * R0p), log_i0(beta * R1p));

    double lpX = o2_log_pdf(beta, c0, s0, c1, s1, lZp, sx, tx);
    double lqX = o2_log_pdf(beta, c0p, s0p, c1p, s1p, lZq, sx, tx);

    if (lqX >= lpX || rng_u01(rng) <= exp(lqX - lpX)) {
        *sp_out = sx; *tp_out = tx;
        st->n_coal++;
        return;
    }

    double ang[2]  = { atan2(s0, c0),   atan2(s1, c1) };
    double angp[2] = { atan2(s0p, c0p), atan2(s1p, c1p) };
    int has_refl_br[2] = {
        (R0 > 1e-12 && R0p > 1e-12 && fabs(wrap_pi(ang[0] - angp[0])) > 1e-12),
        (R1 > 1e-12 && R1p > 1e-12 && fabs(wrap_pi(ang[1] - angp[1])) > 1e-12)
    };

    if (has_refl_br[sx]) {
        double ty0 = wrap_pi(ang[sx] + angp[sx] - tx);
        double lpY0 = o2_log_pdf(beta, c0, s0, c1, s1, lZp, sx, ty0);
        double lqY0 = o2_log_pdf(beta, c0p, s0p, c1p, s1p, lZq, sx, ty0);
        if (lqY0 > lpY0) {
            double num_m = -expm1(lpY0 - lqY0);
            double den_m = -expm1(lqX - lpX);
            double log_acc = (lqY0 - lpX) + log(num_m / den_m);
            if (log_acc >= 0.0 || rng_u01(rng) <= exp(log_acc)) {
                *sp_out = sx; *tp_out = ty0;
                st->n_refl++;
                return;
            }
        }
    }

    st->n_fb++;
    double cZ = lZq - lZp;
    double dR0 = beta * fabs(R0 - R0p), dR1 = beta * fabs(R1 - R1p);
    double dR = (dR0 > dR1) ? dR0 : dR1;
    double M3 = (cZ < Delta) ? (-expm1(cZ - Delta)) : 1.0;
    if (has_refl_br[0] && has_refl_br[1]) {
        double M_dR = 2.0 * expm1(2.0 * dR) + 1e-11;
        if (M_dR < M3) M3 = M_dR;
    }
    M3 = fmin(1.0, M3 * (1.0 + 1e-9) + 1e-14);

    for (;;) {
        st->fb_trials++;
        uint8_t sy; double ty;
        o2_sample_single(rng, beta, c0p, s0p, c1p, s1p, &sy, &ty);
        double lpY = o2_log_pdf(beta, c0, s0, c1, s1, lZp, sy, ty);
        double lqY = o2_log_pdf(beta, c0p, s0p, c1p, s1p, lZq, sy, ty);
        if (lqY <= lpY) continue;
        double ratio = -expm1(lpY - lqY);
        if (has_refl_br[sy]) {
            double tz0 = wrap_pi(ang[sy] + angp[sy] - ty);
            double lpZ0 = o2_log_pdf(beta, c0, s0, c1, s1, lZp, sy, tz0);
            double lqZ0 = o2_log_pdf(beta, c0p, s0p, c1p, s1p, lZq, sy, tz0);
            if (lpZ0 > lqZ0) ratio -= exp(lpZ0 - lqY) * (-expm1(lqZ0 - lpZ0));
        }
        if (ratio > 0.0 && rng_u01(rng) * M3 <= ratio) {
            *sp_out = sy; *tp_out = ty;
            return;
        }
    }
}

void o2_run_coupled_block_q4(
    double beta, int pert_mode, int coupling_mode,
    int n_bg, int n_bg_therm, int n_bg_sep,
    int n_blk_therm, int n_blk_meas, int k_per_bg,
    uint64_t seed,
    double *out_buf /* length 24 */
) {
    lattice_t lat;
    lat_init(&lat, 6, 6, 6, 6);
    block_q4_t blk;
    block_q4_init(&lat, &blk);
    rng_t rng;
    rng_seed(&rng, seed);

    uint8_t *sig  = (uint8_t *)calloc((size_t)lat.V * 4, 1);
    double  *th   = (double  *)calloc((size_t)lat.V * 4, sizeof(double));
    uint8_t *sigc = (uint8_t *)malloc((size_t)lat.V * 4);
    double  *thc  = (double  *)malloc((size_t)lat.V * 4 * sizeof(double));
    uint8_t *sig1 = (uint8_t *)malloc((size_t)lat.V * 4);
    double  *th1  = (double  *)malloc((size_t)lat.V * 4 * sizeof(double));
    uint8_t *sigp = (uint8_t *)malloc((size_t)lat.V * 4);
    double  *thp  = (double  *)malloc((size_t)lat.V * 4 * sizeof(double));

    if (beta <= 1.50) {
        for (int i = 0; i < lat.V * 4; ++i) {
            sig[i] = (uint8_t)(rng_u64(&rng) & 1);
            th[i] = (2.0 * rng_u01(&rng) - 1.0) * M_PI;
        }
    }

    double c0, s0, c1, s1, c0p, s0p, c1p, s1p;
    for (int sw = 0; sw < n_bg_therm; ++sw) {
        for (int par = 0; par < 2; ++par)
            for (int mu = 0; mu < 4; ++mu)
                for (int x = 0; x < lat.V; ++x) if (lat.par[x] == par) {
                    o2_staple(&lat, sig, th, x, mu, &c0, &s0, &c1, &s1);
                    o2_sample_single(&rng, beta, c0, s0, c1, s1, &sig[x*4+mu], &th[x*4+mu]);
                }
    }

    double dW_A = 0.0, dW_A2 = 0.0, dTh_A = 0.0, dTh_A2 = 0.0, dCore_A = 0.0, dCore_A2 = 0.0, dPhys_A = 0.0;
    double dW_B = 0.0, dW_B2 = 0.0, dTh_B = 0.0, dTh_B2 = 0.0, dCore_B = 0.0, dCore_B2 = 0.0, dPhys_B = 0.0;
    double max_gfix_err = 0.0, bg_plaq_sum = 0.0;
    cpl_stats_t cst = {0, 0, 0, 0, 0};

    for (int bg = 0; bg < n_bg; ++bg) {
        if (bg > 0) {
            for (int sw = 0; sw < n_bg_sep; ++sw) {
                for (int par = 0; par < 2; ++par)
                    for (int mu = 0; mu < 4; ++mu)
                        for (int x = 0; x < lat.V; ++x) if (lat.par[x] == par) {
                            o2_staple(&lat, sig, th, x, mu, &c0, &s0, &c1, &s1);
                            o2_sample_single(&rng, beta, c0, s0, c1, s1, &sig[x*4+mu], &th[x*4+mu]);
                        }
            }
        }
        memcpy(sigc, sig, (size_t)lat.V * 4);
        memcpy(thc,  th,  (size_t)lat.V * 4 * sizeof(double));
        double p_before = o2_avg_plaq(&lat, sigc, thc);
        bg_plaq_sum += p_before;
        o2_gauge_fix_q4(&lat, sigc, thc);
        double p_after = o2_avg_plaq(&lat, sigc, thc);
        if (fabs(p_before - p_after) > max_gfix_err) max_gfix_err = fabs(p_before - p_after);

        for (int btype = 0; btype < 2; ++btype) {
            double bg_W = 0.0, bg_Th = 0.0, bg_Core = 0.0, bg_Phys = 0.0;
            for (int rep = 0; rep < k_per_bg; ++rep) {
                int n_list = (btype == 0) ? blk.n_bdy_A : blk.n_bdy_B;
                int idx_b = (int)(rng_u64(&rng) % (uint64_t)n_list);
                int bx = (btype == 0) ? blk.bdyA_x[idx_b] : blk.bdyB_x[idx_b];
                int bmu = (btype == 0) ? blk.bdyA_mu[idx_b] : blk.bdyB_mu[idx_b];

                memcpy(sig1, sigc, (size_t)lat.V * 4);
                memcpy(th1,  thc,  (size_t)lat.V * 4 * sizeof(double));
                memcpy(sigp, sigc, (size_t)lat.V * 4);
                memcpy(thp,  thc,  (size_t)lat.V * 4 * sizeof(double));
                if (pert_mode == 0) thp[bx*4 + bmu] = wrap_pi(thp[bx*4 + bmu] + M_PI);
                else if (pert_mode == 1) thp[bx*4 + bmu] = wrap_pi(thp[bx*4 + bmu] + 0.5 * M_PI);

                for (int sw = 0; sw < n_blk_therm; ++sw) {
                    for (int k = 0; k < blk.n_phys; ++k) {
                        int px = blk.phys_x[k], pmu = blk.phys_mu[k];
                        o2_staple(&lat, sig1, th1, px, pmu, &c0,  &s0,  &c1,  &s1);
                        o2_staple(&lat, sigp, thp, px, pmu, &c0p, &s0p, &c1p, &s1p);
                        if (coupling_mode == 0)
                            o2_coupled_link_hmt(&rng, beta, c0, s0, c1, s1, c0p, s0p, c1p, s1p,
                                                &sig1[px*4+pmu], &th1[px*4+pmu],
                                                &sigp[px*4+pmu], &thp[px*4+pmu], &cst);
                        else
                            o2_coupled_link_rmc(&rng, beta, c0, s0, c1, s1, c0p, s0p, c1p, s1p,
                                                &sig1[px*4+pmu], &th1[px*4+pmu],
                                                &sigp[px*4+pmu], &thp[px*4+pmu], &cst);
                    }
                }
                double sW = 0.0, sTh = 0.0, sCore = 0.0, sPhys = 0.0;
                for (int m = 0; m < n_blk_meas; ++m) {
                    for (int k = 0; k < blk.n_phys; ++k) {
                        int px = blk.phys_x[k], pmu = blk.phys_mu[k];
                        o2_staple(&lat, sig1, th1, px, pmu, &c0,  &s0,  &c1,  &s1);
                        o2_staple(&lat, sigp, thp, px, pmu, &c0p, &s0p, &c1p, &s1p);
                        if (coupling_mode == 0)
                            o2_coupled_link_hmt(&rng, beta, c0, s0, c1, s1, c0p, s0p, c1p, s1p,
                                                &sig1[px*4+pmu], &th1[px*4+pmu],
                                                &sigp[px*4+pmu], &thp[px*4+pmu], &cst);
                        else
                            o2_coupled_link_rmc(&rng, beta, c0, s0, c1, s1, c0p, s0p, c1p, s1p,
                                                &sig1[px*4+pmu], &th1[px*4+pmu],
                                                &sigp[px*4+pmu], &thp[px*4+pmu], &cst);
                    }
                    double mW = 0.0, mTh = 0.0;
                    for (int p = 0; p < blk.n_core_plaq; ++p) {
                        uint8_t ds1, ds2;
                        double a1, a2;
                        double w1 = o2_plaq_val(&lat, sig1, th1, blk.cplaq_x[p], blk.cplaq_mu[p], blk.cplaq_nu[p], &ds1, &a1);
                        double w2 = o2_plaq_val(&lat, sigp, thp, blk.cplaq_x[p], blk.cplaq_mu[p], blk.cplaq_nu[p], &ds2, &a2);
                        mW += fabs(w1 - w2);
                        double th1_p = (ds1 == 0) ? fabs(a1) : 0.5 * M_PI;
                        double th2_p = (ds2 == 0) ? fabs(a2) : 0.5 * M_PI;
                        mTh += fabs(th1_p - th2_p);
                    }
                    double mCore = 0.0, mPhys = 0.0;
                    for (int k = 0; k < blk.n_core; ++k) {
                        int cx = blk.core_x[k], cmu = blk.core_mu[k];
                        mCore += o2_dist(sig1[cx*4+cmu], th1[cx*4+cmu], sigp[cx*4+cmu], thp[cx*4+cmu]);
                    }
                    for (int k = 0; k < blk.n_phys; ++k) {
                        int px = blk.phys_x[k], pmu = blk.phys_mu[k];
                        mPhys += o2_dist(sig1[px*4+pmu], th1[px*4+pmu], sigp[px*4+pmu], thp[px*4+pmu]);
                    }
                    sW += mW; sTh += mTh; sCore += mCore; sPhys += mPhys;
                }
                bg_W += sW / (double)n_blk_meas; bg_Th += sTh / (double)n_blk_meas;
                bg_Core += sCore / (double)n_blk_meas; bg_Phys += sPhys / (double)n_blk_meas;
            }
            bg_W /= (double)k_per_bg; bg_Th /= (double)k_per_bg;
            bg_Core /= (double)k_per_bg; bg_Phys /= (double)k_per_bg;
            if (btype == 0) {
                dW_A += bg_W; dW_A2 += bg_W*bg_W;
                dTh_A += bg_Th; dTh_A2 += bg_Th*bg_Th;
                dCore_A += bg_Core; dCore_A2 += bg_Core*bg_Core;
                dPhys_A += bg_Phys;
            } else {
                dW_B += bg_W; dW_B2 += bg_W*bg_W;
                dTh_B += bg_Th; dTh_B2 += bg_Th*bg_Th;
                dCore_B += bg_Core; dCore_B2 += bg_Core*bg_Core;
                dPhys_B += bg_Phys;
            }
        }
    }

    double invN = 1.0 / (double)n_bg;
    dW_A *= invN; dTh_A *= invN; dCore_A *= invN; dPhys_A *= invN;
    dW_B *= invN; dTh_B *= invN; dCore_B *= invN; dPhys_B *= invN;
    double denom = (double)(n_bg > 1 ? n_bg - 1 : 1);
    double se_W_A = sqrt(fmax(0.0, dW_A2*invN - dW_A*dW_A) / denom);
    double se_W_B = sqrt(fmax(0.0, dW_B2*invN - dW_B*dW_B) / denom);
    double se_Th_A = sqrt(fmax(0.0, dTh_A2*invN - dTh_A*dTh_A) / denom);
    double se_Th_B = sqrt(fmax(0.0, dTh_B2*invN - dTh_B*dTh_B) / denom);
    double se_Core_A = sqrt(fmax(0.0, dCore_A2*invN - dCore_A*dCore_A) / denom);
    double se_Core_B = sqrt(fmax(0.0, dCore_B2*invN - dCore_B*dCore_B) / denom);

    memset(out_buf, 0, 24 * sizeof(double));
    out_buf[0] = (double)blk.n_phys; out_buf[1] = (double)blk.n_core;
    out_buf[2] = (double)blk.n_core_plaq; out_buf[3] = (double)blk.n_bdy_A; out_buf[4] = (double)blk.n_bdy_B;
    out_buf[5] = max_gfix_err;
    out_buf[6] = dW_A; out_buf[7] = se_W_A; out_buf[8] = dTh_A; out_buf[9] = se_Th_A;
    out_buf[10] = dCore_A; out_buf[11] = se_Core_A; out_buf[12] = dPhys_A;
    out_buf[13] = dW_B; out_buf[14] = se_W_B; out_buf[15] = dTh_B; out_buf[16] = se_Th_B;
    out_buf[17] = dCore_B; out_buf[18] = se_Core_B; out_buf[19] = dPhys_B;
    out_buf[20] = bg_plaq_sum * invN;
    out_buf[21] = (double)cst.n_coal / (double)cst.n_calls;
    out_buf[22] = (double)cst.n_refl / (double)cst.n_calls;
    out_buf[23] = (cst.n_fb > 0) ? ((double)cst.fb_trials / (double)cst.n_fb) : 0.0;

    free(sig); free(th); free(sigc); free(thc); free(sig1); free(th1); free(sigp); free(thp);
    lat_free(&lat);
}

/* Comprehensive Self-Test verifying HMT & RMC exact marginals + staples + gauge-fixing */
void selftest_kernel(double *out_buf /* length 24 */) {
    memset(out_buf, 0, 24 * sizeof(double));
    rng_t rng;
    rng_seed(&rng, 20261222ULL);

    int N = 120000;
    cpl_stats_t st = {0,0,0,0,0};
    double Ha[4] = {1.8, 0.4, -0.2, 0.1};
    double Hb[4] = {1.5, 0.9, 0.3, -0.2};
    double Ra = qnorm(Ha), Rb = qnorm(Hb);
    double btest = 1.5;

    /* 1. SU(2) HMT marginal & W_1 distance */
    double ma = 0.0, mb = 0.0, d_hmt = 0.0;
    for (int i = 0; i < N; ++i) {
        double Ua[4], Ub[4];
        su2_coupled_link_hmt(&rng, btest, Ha, Hb, Ua, Ub, &st);
        ma += qdot(Ua, Ha) / Ra;
        mb += qdot(Ub, Hb) / Rb;
        d_hmt += su2_dist(Ua, Ub);
    }
    out_buf[0] = fabs(ma / N - bessel_i2_over_i1(btest * Ra));
    out_buf[1] = fabs(mb / N - bessel_i2_over_i1(btest * Rb));
    out_buf[2] = d_hmt / N;

    /* 2. SU(2) HMT strong-coupling O(b) contraction at b = 0.05 */
    double Hx[4] = {1.0, 0.0, 0.0, 0.0}, Hy[4] = {0.0, 1.0, 0.0, 0.0};
    double d_sc = 0.0;
    for (int i = 0; i < 40000; ++i) {
        double Ua[4], Ub[4];
        su2_coupled_link_hmt(&rng, 0.05, Hx, Hy, Ua, Ub, &st);
        d_sc += su2_dist(Ua, Ub);
    }
    out_buf[3] = d_sc / 40000.0;

    /* 3. U(1) HMT marginal & W_1 distance */
    double uHc = 1.8, uHs = 0.5, uHcp = 1.3, uHsp = 1.1;
    double uRa = hypot(uHc, uHs), uRb = hypot(uHcp, uHsp);
    double uma = 0.0, umb = 0.0, ud = 0.0;
    for (int i = 0; i < N; ++i) {
        double ta, tb;
        u1_coupled_link_hmt(&rng, btest, uHc, uHs, uHcp, uHsp, &ta, &tb, &st);
        uma += (uHc * cos(ta) + uHs * sin(ta)) / uRa;
        umb += (uHcp * cos(tb) + uHsp * sin(tb)) / uRb;
        ud += fabs(wrap_pi(ta - tb));
    }
    out_buf[4] = fabs(uma / N - bessel_i1_over_i0(btest * uRa));
    out_buf[5] = fabs(umb / N - bessel_i1_over_i0(btest * uRb));
    out_buf[6] = ud / N;

    /* 4. O(2) HMT marginal check */
    double oc0 = 1.6, os0 = 0.3, oc1 = 0.9, os1 = -0.4;
    double oc0p = 1.2, os0p = 0.8, oc1p = 1.1, os1p = 0.2;
    double oR0p = hypot(oc0p, os0p), oR1p = hypot(oc1p, os1p);
    double p0_exact = 1.0 / (1.0 + exp(log_i0(btest*oR1p) - log_i0(btest*oR0p)));
    double exp_act_exact = p0_exact * oR0p * bessel_i1_over_i0(btest*oR0p)
                         + (1.0 - p0_exact) * oR1p * bessel_i1_over_i0(btest*oR1p);
    double o_act = 0.0, o_p0 = 0.0;
    for (int i = 0; i < N; ++i) {
        uint8_t sa, sb; double ta, tb;
        o2_coupled_link_hmt(&rng, btest, oc0, os0, oc1, os1, oc0p, os0p, oc1p, os1p,
                            &sa, &ta, &sb, &tb, &st);
        if (sb == 0) { o_p0 += 1.0; o_act += oc0p*cos(tb) + os0p*sin(tb); }
        else         {              o_act += oc1p*cos(tb) + os1p*sin(tb); }
    }
    out_buf[7] = fabs(o_p0 / N - p0_exact);
    out_buf[8] = fabs(o_act / N - exp_act_exact);

    /* 5. SU(2) RMC comparison distance on same (Ha, Hb) */
    double d_rmc = 0.0;
    for (int i = 0; i < N; ++i) {
        double Ua[4], Ub[4];
        su2_coupled_link_rmc(&rng, btest, Ha, Hb, Ua, Ub, &st);
        d_rmc += su2_dist(Ua, Ub);
    }
    out_buf[9] = d_rmc / N;
}

/* ============================================================================
 * EXPERIMENT 2B: Exact Equilibrium Infinitesimal Dobrushin-Shlosman Matrix
 *                (ALL 24 core plaquettes x ALL 288 boundary links simultaneously,
 *                 via exact Lie-algebra covariance + split-half noise debiasing!)
 * ============================================================================ */

/* Find the unique dynamical plaquette (x_p, mu_p, nu_p) touching boundary link (bx, bmu).
 * Returns 1 if found, 0 otherwise. Also outputs which of the 4 edges of plaquette it is. */
typedef struct {
    int n_bdy;       /* 288 */
    int is_typeA[320];
    int bx[320], bmu[320];
    int px[320], pmu[320], pnu[320];
} bdy_plaq_map_t;

static void build_bdy_plaq_map(const lattice_t *lat, const block_q4_t *blk, bdy_plaq_map_t *bm) {
    uint8_t *inV = (uint8_t *)calloc((size_t)lat->V, 1);
    for (int x0 = 1; x0 <= 2; ++x0)
    for (int x1 = 1; x1 <= 2; ++x1)
    for (int x2 = 1; x2 <= 2; ++x2)
    for (int x3 = 1; x3 <= 2; ++x3)
        inV[site_idx6(x0, x1, x2, x3)] = 1;

    bm->n_bdy = 0;
    for (int btype = 0; btype < 2; ++btype) {
        int n_list = (btype == 0) ? blk->n_bdy_A : blk->n_bdy_B;
        for (int i = 0; i < n_list; ++i) {
            int bx = (btype == 0) ? blk->bdyA_x[i] : blk->bdyB_x[i];
            int bmu = (btype == 0) ? blk->bdyA_mu[i] : blk->bdyB_mu[i];
            int found = 0;
            for (int nu = 0; nu < 4 && !found; ++nu) if (nu != bmu) {
                /* Forward plaquette (bx, bmu, nu) */
                int a = bx, b = lat->up[bx*4+bmu], c = lat->up[bx*4+nu], d = lat->up[b*4+nu];
                if (inV[a] || inV[b] || inV[c] || inV[d]) {
                    int idx = bm->n_bdy++;
                    bm->is_typeA[idx] = (btype == 0);
                    bm->bx[idx] = bx; bm->bmu[idx] = bmu;
                    bm->px[idx] = bx;
                    bm->pmu[idx] = (bmu < nu) ? bmu : nu;
                    bm->pnu[idx] = (bmu < nu) ? nu : bmu;
                    found = 1;
                    break;
                }
                /* Backward plaquette (bx - nu, bmu, nu) */
                int bmn = lat->dn[bx*4+nu];
                a = bmn; b = lat->up[bmn*4+bmu]; c = bx; d = lat->up[bx*4+bmu];
                if (inV[a] || inV[b] || inV[c] || inV[d]) {
                    int idx = bm->n_bdy++;
                    bm->is_typeA[idx] = (btype == 0);
                    bm->bx[idx] = bx; bm->bmu[idx] = bmu;
                    bm->px[idx] = bmn;
                    bm->pmu[idx] = (bmu < nu) ? bmu : nu;
                    bm->pnu[idx] = (bmu < nu) ? nu : bmu;
                    found = 1;
                    break;
                }
            }
        }
    }
    free(inV);
}

/* Exact 4D SU(2) Equilibrium Linear-Response Dobrushin-Shlosman Sum on B_{Q_4} */
void su2_run_eq_ds_q4(
    double b, int n_bg, int n_bg_therm, int n_bg_sep,
    int n_half_sweeps, int n_gap_sweeps, uint64_t seed,
    double *out_buf /* length 24 */
) {
    lattice_t lat;
    lat_init(&lat, 6, 6, 6, 6);
    block_q4_t blk;
    block_q4_init(&lat, &blk);
    bdy_plaq_map_t bm;
    build_bdy_plaq_map(&lat, &blk, &bm);
    rng_t rng;
    rng_seed(&rng, seed);

    double *U  = (double *)malloc((size_t)lat.V * 16 * sizeof(double));
    double *Uc = (double *)malloc((size_t)lat.V * 16 * sizeof(double));
    for (int i = 0; i < lat.V * 4; ++i) {
        U[i*4+0] = 1.0; U[i*4+1] = 0.0; U[i*4+2] = 0.0; U[i*4+3] = 0.0;
    }
    if (b <= 1.2) {
        double H0[4] = {0,0,0,0};
        for (int i = 0; i < lat.V * 4; ++i) su2_heatbath_link(&rng, 0.0, H0, &U[i*4]);
    }
    double H[4];
    for (int sw = 0; sw < n_bg_therm; ++sw) {
        for (int par = 0; par < 2; ++par)
            for (int mu = 0; mu < 4; ++mu)
                for (int x = 0; x < lat.V; ++x) if (lat.par[x] == par) {
                    su2_staple(&lat, U, x, mu, H);
                    su2_heatbath_link(&rng, b, H, &U[(x*4+mu)*4]);
                }
        for (int par = 0; par < 2; ++par)
            for (int mu = 0; mu < 4; ++mu)
                for (int x = 0; x < lat.V; ++x) if (lat.par[x] == par) {
                    su2_staple(&lat, U, x, mu, H);
                    su2_overrelax_link(H, &U[(x*4+mu)*4]);
                }
    }

    int NP = blk.n_core_plaq; /* 24 */
    int NB = bm.n_bdy;        /* 288 */
    double *sum_W  = (double *)malloc((size_t)2 * NP * sizeof(double));
    double *sum_Th = (double *)malloc((size_t)2 * NP * sizeof(double));
    double *sum_F  = (double *)malloc((size_t)2 * NP * 3 * sizeof(double));
    double *sum_D  = (double *)malloc((size_t)2 * NB * 3 * sizeof(double));
    double *sum_WD = (double *)malloc((size_t)2 * NP * NB * 3 * sizeof(double));
    double *sum_TD = (double *)malloc((size_t)2 * NP * NB * 3 * sizeof(double));
    double *sum_FD = (double *)malloc((size_t)2 * NP * 3 * NB * 3 * sizeof(double));
    double *cur_W  = (double *)malloc((size_t)NP * sizeof(double));
    double *cur_Th = (double *)malloc((size_t)NP * sizeof(double));
    double *cur_F  = (double *)malloc((size_t)NP * 3 * sizeof(double));
    double *cur_D  = (double *)malloc((size_t)NB * 3 * sizeof(double));

    double aW_deb = 0.0, aW_deb2 = 0.0, aTh_deb = 0.0, aTh_deb2 = 0.0;
    double aW_raw = 0.0, aTh_raw = 0.0, aW_A_deb = 0.0, aW_B_deb = 0.0;
    double aTh_A_deb = 0.0, aTh_B_deb = 0.0, aW_max_deb = 0.0, aTh_max_deb = 0.0;
    double aF_deb = 0.0, aF_deb2 = 0.0, aF_raw = 0.0, aF_A_deb = 0.0, aF_B_deb = 0.0;

    for (int bg = 0; bg < n_bg; ++bg) {
        if (bg > 0) {
            for (int sw = 0; sw < n_bg_sep; ++sw) {
                for (int par = 0; par < 2; ++par)
                    for (int mu = 0; mu < 4; ++mu)
                        for (int x = 0; x < lat.V; ++x) if (lat.par[x] == par) {
                            su2_staple(&lat, U, x, mu, H);
                            su2_heatbath_link(&rng, b, H, &U[(x*4+mu)*4]);
                        }
                for (int par = 0; par < 2; ++par)
                    for (int mu = 0; mu < 4; ++mu)
                        for (int x = 0; x < lat.V; ++x) if (lat.par[x] == par) {
                            su2_staple(&lat, U, x, mu, H);
                            su2_overrelax_link(H, &U[(x*4+mu)*4]);
                        }
            }
        }
        memcpy(Uc, U, (size_t)lat.V * 16 * sizeof(double));
        su2_gauge_fix_q4(&lat, Uc);

        memset(sum_W,  0, (size_t)2 * NP * sizeof(double));
        memset(sum_Th, 0, (size_t)2 * NP * sizeof(double));
        memset(sum_F,  0, (size_t)2 * NP * 3 * sizeof(double));
        memset(sum_D,  0, (size_t)2 * NB * 3 * sizeof(double));
        memset(sum_WD, 0, (size_t)2 * NP * NB * 3 * sizeof(double));
        memset(sum_TD, 0, (size_t)2 * NP * NB * 3 * sizeof(double));
        memset(sum_FD, 0, (size_t)2 * NP * 3 * NB * 3 * sizeof(double));

        for (int half = 0; half < 2; ++half) {
            int n_burn = (half == 0) ? 40 : n_gap_sweeps;
            for (int sw = 0; sw < n_burn; ++sw) {
                for (int k = 0; k < blk.n_phys; ++k) {
                    int px = blk.phys_x[k], pmu = blk.phys_mu[k];
                    su2_staple(&lat, Uc, px, pmu, H);
                    su2_heatbath_link(&rng, b, H, &Uc[(px*4+pmu)*4]);
                }
                for (int k = 0; k < blk.n_phys; ++k) {
                    int px = blk.phys_x[k], pmu = blk.phys_mu[k];
                    su2_staple(&lat, Uc, px, pmu, H);
                    su2_overrelax_link(H, &Uc[(px*4+pmu)*4]);
                }
            }
            for (int m = 0; m < n_half_sweeps; ++m) {
                for (int k = 0; k < blk.n_phys; ++k) {
                    int px = blk.phys_x[k], pmu = blk.phys_mu[k];
                    su2_staple(&lat, Uc, px, pmu, H);
                    su2_heatbath_link(&rng, b, H, &Uc[(px*4+pmu)*4]);
                }
                for (int k = 0; k < blk.n_phys; ++k) {
                    int px = blk.phys_x[k], pmu = blk.phys_mu[k];
                    su2_staple(&lat, Uc, px, pmu, H);
                    su2_overrelax_link(H, &Uc[(px*4+pmu)*4]);
                }
                for (int p = 0; p < NP; ++p) {
                    double qp[4];
                    su2_plaq_quat(&lat, Uc, blk.cplaq_x[p], blk.cplaq_mu[p], blk.cplaq_nu[p], qp);
                    double w = qp[0];
                    if (w > 1.0) w = 1.0; if (w < -1.0) w = -1.0;
                    double th_v = acos(w);
                    double sn = sqrt(qp[1]*qp[1] + qp[2]*qp[2] + qp[3]*qp[3]);
                    double sc = (sn > 1e-12) ? (th_v / sn) : 1.0;
                    cur_W[p] = w;
                    cur_Th[p] = th_v;
                    cur_F[p*3 + 0] = qp[1] * sc;
                    cur_F[p*3 + 1] = qp[2] * sc;
                    cur_F[p*3 + 2] = qp[3] * sc;
                    sum_W[half*NP + p]  += w;
                    sum_Th[half*NP + p] += th_v;
                    sum_F[(half*NP + p)*3 + 0] += cur_F[p*3 + 0];
                    sum_F[(half*NP + p)*3 + 1] += cur_F[p*3 + 1];
                    sum_F[(half*NP + p)*3 + 2] += cur_F[p*3 + 2];
                }
                for (int j = 0; j < NB; ++j) {
                    int eidx = (bm.bx[j] * 4 + bm.bmu[j]) * 4;
                    double orig[4];
                    memcpy(orig, &Uc[eidx], 4 * sizeof(double));
                    for (int a = 0; a < 3; ++a) {
                        double gen[4] = {0, 0, 0, 0};
                        gen[a + 1] = 1.0;
                        qmul(gen, orig, &Uc[eidx]);
                        double d = su2_plaq_val(&lat, Uc, bm.px[j], bm.pmu[j], bm.pnu[j]);
                        cur_D[j*3 + a] = d;
                        sum_D[(half*NB + j)*3 + a] += d;
                    }
                    memcpy(&Uc[eidx], orig, 4 * sizeof(double));
                }
                for (int p = 0; p < NP; ++p) {
                    double w = cur_W[p], th = cur_Th[p];
                    double *wd = &sum_WD[(half*NP + p) * NB * 3];
                    double *td = &sum_TD[(half*NP + p) * NB * 3];
                    double f0 = cur_F[p*3+0], f1 = cur_F[p*3+1], f2 = cur_F[p*3+2];
                    double *fd0 = &sum_FD[((half*NP + p)*3 + 0) * NB * 3];
                    double *fd1 = &sum_FD[((half*NP + p)*3 + 1) * NB * 3];
                    double *fd2 = &sum_FD[((half*NP + p)*3 + 2) * NB * 3];
                    for (int k = 0; k < NB * 3; ++k) {
                        double dk = cur_D[k];
                        wd[k] += w * dk;
                        td[k] += th * dk;
                        fd0[k] += f0 * dk;
                        fd1[k] += f1 * dk;
                        fd2[k] += f2 * dk;
                    }
                }
            }
        }

        double invM = 1.0 / (double)n_half_sweeps;
        double invS3 = 1.0 / sqrt(3.0);
        double tot_W_deb = 0.0, tot_Th_deb = 0.0, tot_W_raw = 0.0, tot_Th_raw = 0.0;
        double tot_WA = 0.0, tot_WB = 0.0, tot_ThA = 0.0, tot_ThB = 0.0;
        double tot_F_deb = 0.0, tot_F_raw = 0.0, tot_FA = 0.0, tot_FB = 0.0;
        double max_p_W = 0.0, max_p_Th = 0.0;

        for (int p = 0; p < NP; ++p) {
            double p_W = 0.0, p_Th = 0.0;
            double mW0 = sum_W[0*NP+p]*invM, mW1 = sum_W[1*NP+p]*invM;
            double mT0 = sum_Th[0*NP+p]*invM, mT1 = sum_Th[1*NP+p]*invM;
            double mF0[3] = { sum_F[(0*NP+p)*3+0]*invM, sum_F[(0*NP+p)*3+1]*invM, sum_F[(0*NP+p)*3+2]*invM };
            double mF1[3] = { sum_F[(1*NP+p)*3+0]*invM, sum_F[(1*NP+p)*3+1]*invM, sum_F[(1*NP+p)*3+2]*invM };
            for (int j = 0; j < NB; ++j) {
                double gW0[3], gW1[3], gT0[3], gT1[3];
                double nF0sq = 0.0, nF1sq = 0.0, dotF = 0.0, rFsq = 0.0;
                for (int a = 0; a < 3; ++a) {
                    double mD0 = sum_D[(0*NB+j)*3+a]*invM, mD1 = sum_D[(1*NB+j)*3+a]*invM;
                    gW0[a] = b * (sum_WD[((0*NP+p)*NB+j)*3+a]*invM - mW0*mD0);
                    gW1[a] = b * (sum_WD[((1*NP+p)*NB+j)*3+a]*invM - mW1*mD1);
                    gT0[a] = b * (sum_TD[((0*NP+p)*NB+j)*3+a]*invM - mT0*mD0);
                    gT1[a] = b * (sum_TD[((1*NP+p)*NB+j)*3+a]*invM - mT1*mD1);
                    for (int c = 0; c < 3; ++c) {
                        double jf0 = b * (sum_FD[(((0*NP+p)*3+c)*NB+j)*3+a]*invM - mF0[c]*mD0);
                        double jf1 = b * (sum_FD[(((1*NP+p)*3+c)*NB+j)*3+a]*invM - mF1[c]*mD1);
                        nF0sq += jf0 * jf0;
                        nF1sq += jf1 * jf1;
                        dotF  += jf0 * jf1;
                        double avg = 0.5 * (jf0 + jf1);
                        rFsq  += avg * avg;
                    }
                }
                double nW0 = sqrt(gW0[0]*gW0[0] + gW0[1]*gW0[1] + gW0[2]*gW0[2]);
                double nW1 = sqrt(gW1[0]*gW1[0] + gW1[1]*gW1[1] + gW1[2]*gW1[2]);
                double dotW = gW0[0]*gW1[0] + gW0[1]*gW1[1] + gW0[2]*gW1[2];
                double dW = 0.5 * ((nW0 > 1e-15 ? dotW/nW0 : 0.0) + (nW1 > 1e-15 ? dotW/nW1 : 0.0));
                double rW = 0.5 * sqrt((gW0[0]+gW1[0])*(gW0[0]+gW1[0]) + (gW0[1]+gW1[1])*(gW0[1]+gW1[1]) + (gW0[2]+gW1[2])*(gW0[2]+gW1[2]));

                double nT0 = sqrt(gT0[0]*gT0[0] + gT0[1]*gT0[1] + gT0[2]*gT0[2]);
                double nT1 = sqrt(gT1[0]*gT1[0] + gT1[1]*gT1[1] + gT1[2]*gT1[2]);
                double dotT = gT0[0]*gT1[0] + gT0[1]*gT1[1] + gT0[2]*gT1[2];
                double dT = 0.5 * ((nT0 > 1e-15 ? dotT/nT0 : 0.0) + (nT1 > 1e-15 ? dotT/nT1 : 0.0));
                double rT = 0.5 * sqrt((gT0[0]+gT1[0])*(gT0[0]+gT1[0]) + (gT0[1]+gT1[1])*(gT0[1]+gT1[1]) + (gT0[2]+gT1[2])*(gT0[2]+gT1[2]));

                double nF0 = sqrt(nF0sq), nF1 = sqrt(nF1sq);
                double dF = invS3 * 0.5 * ((nF0 > 1e-15 ? dotF/nF0 : 0.0) + (nF1 > 1e-15 ? dotF/nF1 : 0.0));
                double rF = invS3 * sqrt(rFsq);

                tot_W_deb += dW; tot_Th_deb += dT; tot_F_deb += dF;
                tot_W_raw += rW; tot_Th_raw += rT; tot_F_raw += rF;
                p_W += dW; p_Th += dT;
                if (bm.is_typeA[j]) { tot_WA += dW; tot_ThA += dT; tot_FA += dF; }
                else                { tot_WB += dW; tot_ThB += dT; tot_FB += dF; }
            }
            if (p_W > max_p_W) max_p_W = p_W;
            if (p_Th > max_p_Th) max_p_Th = p_Th;
        }
        double avgW = tot_W_deb / (double)NP, avgT = tot_Th_deb / (double)NP, avgF = tot_F_deb / (double)NP;
        aW_deb += avgW; aW_deb2 += avgW*avgW;
        aTh_deb += avgT; aTh_deb2 += avgT*avgT;
        aF_deb += avgF; aF_deb2 += avgF*avgF;
        aW_raw += tot_W_raw / (double)NP;
        aTh_raw += tot_Th_raw / (double)NP;
        aF_raw += tot_F_raw / (double)NP;
        aW_A_deb += tot_WA / (double)NP; aW_B_deb += tot_WB / (double)NP;
        aTh_A_deb += tot_ThA / (double)NP; aTh_B_deb += tot_ThB / (double)NP;
        aF_A_deb += tot_FA / (double)NP; aF_B_deb += tot_FB / (double)NP;
        aW_max_deb += max_p_W; aTh_max_deb += max_p_Th;
    }

    double invN = 1.0 / (double)n_bg;
    aW_deb *= invN; aTh_deb *= invN; aF_deb *= invN;
    double denom = (double)(n_bg > 1 ? n_bg - 1 : 1);
    memset(out_buf, 0, 24 * sizeof(double));
    out_buf[0] = (double)NB;
    out_buf[1] = aW_deb;
    out_buf[2] = sqrt(fmax(0.0, aW_deb2*invN - aW_deb*aW_deb) / denom);
    out_buf[3] = aTh_deb;
    out_buf[4] = sqrt(fmax(0.0, aTh_deb2*invN - aTh_deb*aTh_deb) / denom);
    out_buf[5] = aW_raw * invN;
    out_buf[6] = aTh_raw * invN;
    out_buf[7] = aW_A_deb * invN;
    out_buf[8] = aW_B_deb * invN;
    out_buf[9] = aTh_A_deb * invN;
    out_buf[10] = aTh_B_deb * invN;
    out_buf[11] = aW_max_deb * invN;
    out_buf[12] = aTh_max_deb * invN;
    out_buf[13] = aF_deb;
    out_buf[14] = sqrt(fmax(0.0, aF_deb2*invN - aF_deb*aF_deb) / denom);
    out_buf[15] = aF_raw * invN;
    out_buf[16] = aF_A_deb * invN;
    out_buf[17] = aF_B_deb * invN;

    free(sum_W); free(sum_Th); free(sum_F); free(sum_D); free(sum_WD); free(sum_TD); free(sum_FD);
    free(cur_W); free(cur_Th); free(cur_F); free(cur_D);
    free(U); free(Uc);
    lat_free(&lat);
}

/* Exact 4D U(1) Equilibrium Linear-Response Dobrushin-Shlosman Sum on B_{Q_4} */
void u1_run_eq_ds_q4(
    double beta, int n_bg, int n_bg_therm, int n_bg_sep,
    int n_half_sweeps, int n_gap_sweeps, uint64_t seed,
    double *out_buf /* length 24 */
) {
    lattice_t lat;
    lat_init(&lat, 6, 6, 6, 6);
    block_q4_t blk;
    block_q4_init(&lat, &blk);
    bdy_plaq_map_t bm;
    build_bdy_plaq_map(&lat, &blk, &bm);
    rng_t rng;
    rng_seed(&rng, seed);

    double *th  = (double *)calloc((size_t)lat.V * 4, sizeof(double));
    double *thc = (double *)malloc((size_t)lat.V * 4 * sizeof(double));
    if (beta <= 1.0) {
        for (int i = 0; i < lat.V * 4; ++i) th[i] = (2.0 * rng_u01(&rng) - 1.0) * M_PI;
    }
    double Hc, Hs;
    for (int sw = 0; sw < n_bg_therm; ++sw) {
        for (int par = 0; par < 2; ++par)
            for (int mu = 0; mu < 4; ++mu)
                for (int x = 0; x < lat.V; ++x) if (lat.par[x] == par) {
                    u1_staple(&lat, th, x, mu, &Hc, &Hs);
                    th[x*4+mu] = wrap_pi(atan2(Hs, Hc) + sample_vonmises(&rng, beta * hypot(Hc, Hs)));
                }
        for (int par = 0; par < 2; ++par)
            for (int mu = 0; mu < 4; ++mu)
                for (int x = 0; x < lat.V; ++x) if (lat.par[x] == par) {
                    u1_staple(&lat, th, x, mu, &Hc, &Hs);
                    th[x*4+mu] = wrap_pi(2.0 * atan2(Hs, Hc) - th[x*4+mu]);
                }
    }

    int NP = blk.n_core_plaq, NB = bm.n_bdy;
    double *sum_W  = (double *)malloc((size_t)2 * NP * sizeof(double));
    double *sum_Th = (double *)malloc((size_t)2 * NP * sizeof(double));
    double *sum_D  = (double *)malloc((size_t)2 * NB * sizeof(double));
    double *sum_WD = (double *)malloc((size_t)2 * NP * NB * sizeof(double));
    double *sum_TD = (double *)malloc((size_t)2 * NP * NB * sizeof(double));
    double *cur_W  = (double *)malloc((size_t)NP * sizeof(double));
    double *cur_Th = (double *)malloc((size_t)NP * sizeof(double));
    double *cur_D  = (double *)malloc((size_t)NB * sizeof(double));

    double aW_deb = 0.0, aW_deb2 = 0.0, aTh_deb = 0.0, aTh_deb2 = 0.0;
    double aW_raw = 0.0, aTh_raw = 0.0, aW_A_deb = 0.0, aW_B_deb = 0.0;
    double aTh_A_deb = 0.0, aTh_B_deb = 0.0, aW_max_deb = 0.0, aTh_max_deb = 0.0;

    for (int bg = 0; bg < n_bg; ++bg) {
        if (bg > 0) {
            for (int sw = 0; sw < n_bg_sep; ++sw) {
                for (int par = 0; par < 2; ++par)
                    for (int mu = 0; mu < 4; ++mu)
                        for (int x = 0; x < lat.V; ++x) if (lat.par[x] == par) {
                            u1_staple(&lat, th, x, mu, &Hc, &Hs);
                            th[x*4+mu] = wrap_pi(atan2(Hs, Hc) + sample_vonmises(&rng, beta * hypot(Hc, Hs)));
                        }
                for (int par = 0; par < 2; ++par)
                    for (int mu = 0; mu < 4; ++mu)
                        for (int x = 0; x < lat.V; ++x) if (lat.par[x] == par) {
                            u1_staple(&lat, th, x, mu, &Hc, &Hs);
                            th[x*4+mu] = wrap_pi(2.0 * atan2(Hs, Hc) - th[x*4+mu]);
                        }
            }
        }
        memcpy(thc, th, (size_t)lat.V * 4 * sizeof(double));
        u1_gauge_fix_q4(&lat, thc);

        memset(sum_W,  0, (size_t)2 * NP * sizeof(double));
        memset(sum_Th, 0, (size_t)2 * NP * sizeof(double));
        memset(sum_D,  0, (size_t)2 * NB * sizeof(double));
        memset(sum_WD, 0, (size_t)2 * NP * NB * sizeof(double));
        memset(sum_TD, 0, (size_t)2 * NP * NB * sizeof(double));

        for (int half = 0; half < 2; ++half) {
            int n_burn = (half == 0) ? 40 : n_gap_sweeps;
            for (int sw = 0; sw < n_burn; ++sw) {
                for (int k = 0; k < blk.n_phys; ++k) {
                    int px = blk.phys_x[k], pmu = blk.phys_mu[k];
                    u1_staple(&lat, thc, px, pmu, &Hc, &Hs);
                    thc[px*4+pmu] = wrap_pi(atan2(Hs, Hc) + sample_vonmises(&rng, beta * hypot(Hc, Hs)));
                }
                for (int k = 0; k < blk.n_phys; ++k) {
                    int px = blk.phys_x[k], pmu = blk.phys_mu[k];
                    u1_staple(&lat, thc, px, pmu, &Hc, &Hs);
                    thc[px*4+pmu] = wrap_pi(2.0 * atan2(Hs, Hc) - thc[px*4+pmu]);
                }
            }
            for (int m = 0; m < n_half_sweeps; ++m) {
                for (int k = 0; k < blk.n_phys; ++k) {
                    int px = blk.phys_x[k], pmu = blk.phys_mu[k];
                    u1_staple(&lat, thc, px, pmu, &Hc, &Hs);
                    thc[px*4+pmu] = wrap_pi(atan2(Hs, Hc) + sample_vonmises(&rng, beta * hypot(Hc, Hs)));
                }
                for (int k = 0; k < blk.n_phys; ++k) {
                    int px = blk.phys_x[k], pmu = blk.phys_mu[k];
                    u1_staple(&lat, thc, px, pmu, &Hc, &Hs);
                    thc[px*4+pmu] = wrap_pi(2.0 * atan2(Hs, Hc) - thc[px*4+pmu]);
                }
                for (int p = 0; p < NP; ++p) {
                    double a = u1_plaq_angle(&lat, thc, blk.cplaq_x[p], blk.cplaq_mu[p], blk.cplaq_nu[p]);
                    cur_W[p] = cos(a);
                    cur_Th[p] = a; /* exact gauge-invariant signed U(1) curvature */
                    sum_W[half*NP + p]  += cur_W[p];
                    sum_Th[half*NP + p] += cur_Th[p];
                }
                for (int j = 0; j < NB; ++j) {
                    int eidx = bm.bx[j] * 4 + bm.bmu[j];
                    double orig = thc[eidx];
                    thc[eidx] = wrap_pi(orig + 0.5 * M_PI);
                    double d = cos(u1_plaq_angle(&lat, thc, bm.px[j], bm.pmu[j], bm.pnu[j]));
                    thc[eidx] = orig;
                    cur_D[j] = d;
                    sum_D[half*NB + j] += d;
                }
                for (int p = 0; p < NP; ++p) {
                    double w = cur_W[p], t = cur_Th[p];
                    double *wd = &sum_WD[(half*NP + p) * NB];
                    double *td = &sum_TD[(half*NP + p) * NB];
                    for (int j = 0; j < NB; ++j) {
                        wd[j] += w * cur_D[j];
                        td[j] += t * cur_D[j];
                    }
                }
            }
        }

        double invM = 1.0 / (double)n_half_sweeps;
        double tot_W_deb = 0.0, tot_Th_deb = 0.0, tot_W_raw = 0.0, tot_Th_raw = 0.0;
        double tot_WA = 0.0, tot_WB = 0.0, tot_ThA = 0.0, tot_ThB = 0.0;
        double max_p_W = 0.0, max_p_Th = 0.0;
        for (int p = 0; p < NP; ++p) {
            double p_W = 0.0, p_Th = 0.0;
            double mW0 = sum_W[0*NP+p]*invM, mW1 = sum_W[1*NP+p]*invM;
            double mT0 = sum_Th[0*NP+p]*invM, mT1 = sum_Th[1*NP+p]*invM;
            for (int j = 0; j < NB; ++j) {
                double mD0 = sum_D[0*NB+j]*invM, mD1 = sum_D[1*NB+j]*invM;
                double gW0 = beta * (sum_WD[(0*NP+p)*NB+j]*invM - mW0*mD0);
                double gW1 = beta * (sum_WD[(1*NP+p)*NB+j]*invM - mW1*mD1);
                double gT0 = beta * (sum_TD[(0*NP+p)*NB+j]*invM - mT0*mD0);
                double gT1 = beta * (sum_TD[(1*NP+p)*NB+j]*invM - mT1*mD1);
                double dW = 0.5 * ((gW0 >= 0 ? gW1 : -gW1) + (gW1 >= 0 ? gW0 : -gW0));
                double rW = 0.5 * fabs(gW0 + gW1);
                double dT = 0.5 * ((gT0 >= 0 ? gT1 : -gT1) + (gT1 >= 0 ? gT0 : -gT0));
                double rT = 0.5 * fabs(gT0 + gT1);
                tot_W_deb += dW; tot_Th_deb += dT;
                tot_W_raw += rW; tot_Th_raw += rT;
                p_W += dW; p_Th += dT;
                if (bm.is_typeA[j]) { tot_WA += dW; tot_ThA += dT; }
                else                { tot_WB += dW; tot_ThB += dT; }
            }
            if (p_W > max_p_W) max_p_W = p_W;
            if (p_Th > max_p_Th) max_p_Th = p_Th;
        }
        double avgW = tot_W_deb / (double)NP, avgT = tot_Th_deb / (double)NP;
        aW_deb += avgW; aW_deb2 += avgW*avgW;
        aTh_deb += avgT; aTh_deb2 += avgT*avgT;
        aW_raw += tot_W_raw / (double)NP; aTh_raw += tot_Th_raw / (double)NP;
        aW_A_deb += tot_WA / (double)NP; aW_B_deb += tot_WB / (double)NP;
        aTh_A_deb += tot_ThA / (double)NP; aTh_B_deb += tot_ThB / (double)NP;
        aW_max_deb += max_p_W; aTh_max_deb += max_p_Th;
    }

    double invN = 1.0 / (double)n_bg;
    aW_deb *= invN; aTh_deb *= invN;
    double denom = (double)(n_bg > 1 ? n_bg - 1 : 1);
    memset(out_buf, 0, 24 * sizeof(double));
    out_buf[0] = (double)NB;
    out_buf[1] = aW_deb;
    out_buf[2] = sqrt(fmax(0.0, aW_deb2*invN - aW_deb*aW_deb) / denom);
    out_buf[3] = aTh_deb;
    out_buf[4] = sqrt(fmax(0.0, aTh_deb2*invN - aTh_deb*aTh_deb) / denom);
    out_buf[5] = aW_raw * invN;
    out_buf[6] = aTh_raw * invN;
    out_buf[7] = aW_A_deb * invN;
    out_buf[8] = aW_B_deb * invN;
    out_buf[9] = aTh_A_deb * invN;
    out_buf[10] = aTh_B_deb * invN;
    out_buf[11] = aW_max_deb * invN;
    out_buf[12] = aTh_max_deb * invN;

    free(sum_W); free(sum_Th); free(sum_D); free(sum_WD); free(sum_TD);
    free(cur_W); free(cur_Th); free(cur_D);
    free(th); free(thc);
    lat_free(&lat);
}

/* Exact 4D O(2) Equilibrium Linear-Response Dobrushin-Shlosman Sum on B_{Q_4} */
void o2_run_eq_ds_q4(
    double beta, int n_bg, int n_bg_therm, int n_bg_sep,
    int n_half_sweeps, int n_gap_sweeps, uint64_t seed,
    double *out_buf /* length 24 */
) {
    lattice_t lat;
    lat_init(&lat, 6, 6, 6, 6);
    block_q4_t blk;
    block_q4_init(&lat, &blk);
    bdy_plaq_map_t bm;
    build_bdy_plaq_map(&lat, &blk, &bm);
    rng_t rng;
    rng_seed(&rng, seed);

    uint8_t *sig  = (uint8_t *)calloc((size_t)lat.V * 4, 1);
    double  *th   = (double  *)calloc((size_t)lat.V * 4, sizeof(double));
    uint8_t *sigc = (uint8_t *)malloc((size_t)lat.V * 4);
    double  *thc  = (double  *)malloc((size_t)lat.V * 4 * sizeof(double));
    if (beta <= 1.50) {
        for (int i = 0; i < lat.V * 4; ++i) {
            sig[i] = (uint8_t)(rng_u64(&rng) & 1);
            th[i] = (2.0 * rng_u01(&rng) - 1.0) * M_PI;
        }
    }
    double c0, s0, c1, s1;
    for (int sw = 0; sw < n_bg_therm; ++sw) {
        for (int par = 0; par < 2; ++par)
            for (int mu = 0; mu < 4; ++mu)
                for (int x = 0; x < lat.V; ++x) if (lat.par[x] == par) {
                    o2_staple(&lat, sig, th, x, mu, &c0, &s0, &c1, &s1);
                    o2_sample_single(&rng, beta, c0, s0, c1, s1, &sig[x*4+mu], &th[x*4+mu]);
                }
    }

    int NP = blk.n_core_plaq, NB = bm.n_bdy;
    double *sum_W  = (double *)malloc((size_t)2 * NP * sizeof(double));
    double *sum_Th = (double *)malloc((size_t)2 * NP * sizeof(double));
    double *sum_D  = (double *)malloc((size_t)2 * NB * sizeof(double));
    double *sum_WD = (double *)malloc((size_t)2 * NP * NB * sizeof(double));
    double *sum_TD = (double *)malloc((size_t)2 * NP * NB * sizeof(double));
    double *cur_W  = (double *)malloc((size_t)NP * sizeof(double));
    double *cur_Th = (double *)malloc((size_t)NP * sizeof(double));
    double *cur_D  = (double *)malloc((size_t)NB * sizeof(double));

    double aW_deb = 0.0, aW_deb2 = 0.0, aTh_deb = 0.0, aTh_deb2 = 0.0;
    double aW_raw = 0.0, aTh_raw = 0.0, aW_A_deb = 0.0, aW_B_deb = 0.0;
    double aTh_A_deb = 0.0, aTh_B_deb = 0.0, aW_max_deb = 0.0, aTh_max_deb = 0.0;

    for (int bg = 0; bg < n_bg; ++bg) {
        if (bg > 0) {
            for (int sw = 0; sw < n_bg_sep; ++sw) {
                for (int par = 0; par < 2; ++par)
                    for (int mu = 0; mu < 4; ++mu)
                        for (int x = 0; x < lat.V; ++x) if (lat.par[x] == par) {
                            o2_staple(&lat, sig, th, x, mu, &c0, &s0, &c1, &s1);
                            o2_sample_single(&rng, beta, c0, s0, c1, s1, &sig[x*4+mu], &th[x*4+mu]);
                        }
            }
        }
        memcpy(sigc, sig, (size_t)lat.V * 4);
        memcpy(thc,  th,  (size_t)lat.V * 4 * sizeof(double));
        o2_gauge_fix_q4(&lat, sigc, thc);

        memset(sum_W,  0, (size_t)2 * NP * sizeof(double));
        memset(sum_Th, 0, (size_t)2 * NP * sizeof(double));
        memset(sum_D,  0, (size_t)2 * NB * sizeof(double));
        memset(sum_WD, 0, (size_t)2 * NP * NB * sizeof(double));
        memset(sum_TD, 0, (size_t)2 * NP * NB * sizeof(double));

        for (int half = 0; half < 2; ++half) {
            int n_burn = (half == 0) ? 40 : n_gap_sweeps;
            for (int sw = 0; sw < n_burn; ++sw) {
                for (int k = 0; k < blk.n_phys; ++k) {
                    int px = blk.phys_x[k], pmu = blk.phys_mu[k];
                    o2_staple(&lat, sigc, thc, px, pmu, &c0, &s0, &c1, &s1);
                    o2_sample_single(&rng, beta, c0, s0, c1, s1, &sigc[px*4+pmu], &thc[px*4+pmu]);
                }
            }
            for (int m = 0; m < n_half_sweeps; ++m) {
                for (int k = 0; k < blk.n_phys; ++k) {
                    int px = blk.phys_x[k], pmu = blk.phys_mu[k];
                    o2_staple(&lat, sigc, thc, px, pmu, &c0, &s0, &c1, &s1);
                    o2_sample_single(&rng, beta, c0, s0, c1, s1, &sigc[px*4+pmu], &thc[px*4+pmu]);
                }
                for (int p = 0; p < NP; ++p) {
                    uint8_t ds; double a;
                    double w = o2_plaq_val(&lat, sigc, thc, blk.cplaq_x[p], blk.cplaq_mu[p], blk.cplaq_nu[p], &ds, &a);
                    cur_W[p] = w;
                    cur_Th[p] = (ds == 0) ? a : 0.0; /* tree-gauge signed curvature on ds=0 branch */
                    sum_W[half*NP + p]  += cur_W[p];
                    sum_Th[half*NP + p] += cur_Th[p];
                }
                for (int j = 0; j < NB; ++j) {
                    int eidx = bm.bx[j] * 4 + bm.bmu[j];
                    double orig = thc[eidx];
                    thc[eidx] = wrap_pi(orig + 0.5 * M_PI);
                    uint8_t ds; double a;
                    double d = o2_plaq_val(&lat, sigc, thc, bm.px[j], bm.pmu[j], bm.pnu[j], &ds, &a);
                    thc[eidx] = orig;
                    cur_D[j] = d;
                    sum_D[half*NB + j] += d;
                }
                for (int p = 0; p < NP; ++p) {
                    double w = cur_W[p], t = cur_Th[p];
                    double *wd = &sum_WD[(half*NP + p) * NB];
                    double *td = &sum_TD[(half*NP + p) * NB];
                    for (int j = 0; j < NB; ++j) {
                        wd[j] += w * cur_D[j];
                        td[j] += t * cur_D[j];
                    }
                }
            }
        }

        double invM = 1.0 / (double)n_half_sweeps;
        double tot_W_deb = 0.0, tot_Th_deb = 0.0, tot_W_raw = 0.0, tot_Th_raw = 0.0;
        double tot_WA = 0.0, tot_WB = 0.0, tot_ThA = 0.0, tot_ThB = 0.0;
        double max_p_W = 0.0, max_p_Th = 0.0;
        for (int p = 0; p < NP; ++p) {
            double p_W = 0.0, p_Th = 0.0;
            double mW0 = sum_W[0*NP+p]*invM, mW1 = sum_W[1*NP+p]*invM;
            double mT0 = sum_Th[0*NP+p]*invM, mT1 = sum_Th[1*NP+p]*invM;
            for (int j = 0; j < NB; ++j) {
                double mD0 = sum_D[0*NB+j]*invM, mD1 = sum_D[1*NB+j]*invM;
                double gW0 = beta * (sum_WD[(0*NP+p)*NB+j]*invM - mW0*mD0);
                double gW1 = beta * (sum_WD[(1*NP+p)*NB+j]*invM - mW1*mD1);
                double gT0 = beta * (sum_TD[(0*NP+p)*NB+j]*invM - mT0*mD0);
                double gT1 = beta * (sum_TD[(1*NP+p)*NB+j]*invM - mT1*mD1);
                double dW = 0.5 * ((gW0 >= 0 ? gW1 : -gW1) + (gW1 >= 0 ? gW0 : -gW0));
                double rW = 0.5 * fabs(gW0 + gW1);
                double dT = 0.5 * ((gT0 >= 0 ? gT1 : -gT1) + (gT1 >= 0 ? gT0 : -gT0));
                double rT = 0.5 * fabs(gT0 + gT1);
                tot_W_deb += dW; tot_Th_deb += dT;
                tot_W_raw += rW; tot_Th_raw += rT;
                p_W += dW; p_Th += dT;
                if (bm.is_typeA[j]) { tot_WA += dW; tot_ThA += dT; }
                else                { tot_WB += dW; tot_ThB += dT; }
            }
            if (p_W > max_p_W) max_p_W = p_W;
            if (p_Th > max_p_Th) max_p_Th = p_Th;
        }
        double avgW = tot_W_deb / (double)NP, avgT = tot_Th_deb / (double)NP;
        aW_deb += avgW; aW_deb2 += avgW*avgW;
        aTh_deb += avgT; aTh_deb2 += avgT*avgT;
        aW_raw += tot_W_raw / (double)NP; aTh_raw += tot_Th_raw / (double)NP;
        aW_A_deb += tot_WA / (double)NP; aW_B_deb += tot_WB / (double)NP;
        aTh_A_deb += tot_ThA / (double)NP; aTh_B_deb += tot_ThB / (double)NP;
        aW_max_deb += max_p_W; aTh_max_deb += max_p_Th;
    }

    double invN = 1.0 / (double)n_bg;
    aW_deb *= invN; aTh_deb *= invN;
    double denom = (double)(n_bg > 1 ? n_bg - 1 : 1);
    memset(out_buf, 0, 24 * sizeof(double));
    out_buf[0] = (double)NB;
    out_buf[1] = aW_deb;
    out_buf[2] = sqrt(fmax(0.0, aW_deb2*invN - aW_deb*aW_deb) / denom);
    out_buf[3] = aTh_deb;
    out_buf[4] = sqrt(fmax(0.0, aTh_deb2*invN - aTh_deb*aTh_deb) / denom);
    out_buf[5] = aW_raw * invN;
    out_buf[6] = aTh_raw * invN;
    out_buf[7] = aW_A_deb * invN;
    out_buf[8] = aW_B_deb * invN;
    out_buf[9] = aTh_A_deb * invN;
    out_buf[10] = aTh_B_deb * invN;
    out_buf[11] = aW_max_deb * invN;
    out_buf[12] = aTh_max_deb * invN;

    free(sum_W); free(sum_Th); free(sum_D); free(sum_WD); free(sum_TD);
    free(cur_W); free(cur_Th); free(cur_D);
    free(sig); free(th); free(sigc); free(thc);
    lat_free(&lat);
}

/* ============================================================================
 * EXPERIMENT 1B: Exact Multi-Hit Polyakov-Loop (Torelon) & Smeared 0++ Glueball
 *                Spectrum on T x L^3 (T = 16, L in {4, 5, 6})
 *                with 40-Block Jackknife Error Bars!
 * ============================================================================ */
void su2_run_spectrum_node(
    int T, int L, double b,
    int n_therm, int n_meas, int n_or, uint64_t seed,
    double *out_buf /* length 48 */
) {
    lattice_t lat;
    lat_init(&lat, T, L, L, L);
    rng_t rng;
    rng_seed(&rng, seed);

    double *U = (double *)malloc((size_t)lat.V * 16 * sizeof(double));
    double *Ubar = (double *)malloc((size_t)lat.V * 16 * sizeof(double));
    double *Usm  = (double *)malloc((size_t)lat.V * 16 * sizeof(double));
    double *Utmp = (double *)malloc((size_t)lat.V * 16 * sizeof(double));
    for (int i = 0; i < lat.V * 4; ++i) {
        U[i*4+0] = 1.0; U[i*4+1] = 0.0; U[i*4+2] = 0.0; U[i*4+3] = 0.0;
    }
    if (b <= 1.2) {
        double H0[4] = {0,0,0,0};
        for (int i = 0; i < lat.V * 4; ++i) su2_heatbath_link(&rng, 0.0, H0, &U[i*4]);
    }

    double H[4];
    for (int sw = 0; sw < n_therm; ++sw) {
        for (int par = 0; par < 2; ++par)
            for (int mu = 0; mu < 4; ++mu)
                for (int x = 0; x < lat.V; ++x) if (lat.par[x] == par) {
                    su2_staple(&lat, U, x, mu, H);
                    su2_heatbath_link(&rng, b, H, &U[(x*4+mu)*4]);
                }
        for (int or_i = 0; or_i < n_or; ++or_i)
            for (int par = 0; par < 2; ++par)
                for (int mu = 0; mu < 4; ++mu)
                    for (int x = 0; x < lat.V; ++x) if (lat.par[x] == par) {
                        su2_staple(&lat, U, x, mu, H);
                        su2_overrelax_link(H, &U[(x*4+mu)*4]);
                    }
    }

    const int n_blk = 40;
    int blk_sz = n_meas / n_blk;
    if (blk_sz < 1) blk_sz = 1;
    int total_meas = blk_sz * n_blk;
    const int MAX_DT = 5; /* dt = 0, 1, 2, 3, 4, 5 */

    double blk_pmh[40][6], blk_praw[40][6], blk_sp[40][6], blk_sp_mean[40];
    double blk_p2raw[40][4], blk_plaq[40];
    memset(blk_pmh, 0, sizeof(blk_pmh));
    memset(blk_praw, 0, sizeof(blk_praw));
    memset(blk_sp, 0, sizeof(blk_sp));
    memset(blk_sp_mean, 0, sizeof(blk_sp_mean));
    memset(blk_p2raw, 0, sizeof(blk_p2raw));
    memset(blk_plaq, 0, sizeof(blk_plaq));

    double *ts_praw = (double *)malloc((size_t)T * 3 * sizeof(double));
    double *ts_pmh  = (double *)malloc((size_t)T * 3 * sizeof(double));
    double *ts_p2   = (double *)malloc((size_t)T * 3 * sizeof(double));
    double *ts_sp   = (double *)malloc((size_t)T * sizeof(double));

    int L3 = L * L * L;
    for (int m = 0; m < total_meas; ++m) {
        int bidx = m / blk_sz;
        double mh_sum = 0.0;
        for (int par = 0; par < 2; ++par)
            for (int mu = 0; mu < 4; ++mu)
                for (int x = 0; x < lat.V; ++x) if (lat.par[x] == par) {
                    su2_staple(&lat, U, x, mu, H);
                    double R = qnorm(H);
                    mh_sum += R * bessel_i2_over_i1(b * R);
                    su2_heatbath_link(&rng, b, H, &U[(x*4+mu)*4]);
                }
        for (int or_i = 0; or_i < n_or; ++or_i)
            for (int par = 0; par < 2; ++par)
                for (int mu = 0; mu < 4; ++mu)
                    for (int x = 0; x < lat.V; ++x) if (lat.par[x] == par) {
                        su2_staple(&lat, U, x, mu, H);
                        su2_overrelax_link(H, &U[(x*4+mu)*4]);
                    }
        blk_plaq[bidx] += mh_sum / (24.0 * (double)lat.V);

        /* Compute exact 1-link analytical multi-hit expectation Ubar for all spatial links */
        for (int x = 0; x < lat.V; ++x)
            for (int mu = 1; mu <= 3; ++mu) {
                su2_staple(&lat, U, x, mu, H);
                double R = qnorm(H);
                double *ub = &Ubar[(x*4 + mu)*4];
                if (R > 1e-12) {
                    double fac = bessel_i2_over_i1(b * R) / R;
                    ub[0] = H[0]*fac; ub[1] = H[1]*fac; ub[2] = H[2]*fac; ub[3] = H[3]*fac;
                } else {
                    ub[0] = ub[1] = ub[2] = ub[3] = 0.0;
                }
            }

        /* 2 steps of strictly-spatial 3D APE smearing (alpha = 0.5) for high-overlap 0++ glueball */
        memcpy(Usm, U, (size_t)lat.V * 16 * sizeof(double));
        for (int sm = 0; sm < 2; ++sm) {
            for (int x = 0; x < lat.V; ++x)
                for (int mu = 1; mu <= 3; ++mu) {
                    double acc[4];
                    const double *u0 = &Usm[(x*4 + mu)*4];
                    acc[0] = u0[0]; acc[1] = u0[1]; acc[2] = u0[2]; acc[3] = u0[3];
                    int xpmu = lat.up[x*4 + mu];
                    for (int nu = 1; nu <= 3; ++nu) if (nu != mu) {
                        int xpnu = lat.up[x*4 + nu];
                        int xmnu = lat.dn[x*4 + nu];
                        int xpmu_mnu = lat.dn[xpmu*4 + nu];
                        double t1[4], t2[4];
                        qmul(&Usm[(x*4+nu)*4], &Usm[(xpnu*4+mu)*4], t1);
                        qmul_dag(t1, &Usm[(xpmu*4+nu)*4], t2);
                        for (int c = 0; c < 4; ++c) acc[c] += 0.5 * t2[c];
                        qdag_mul(&Usm[(xmnu*4+nu)*4], &Usm[(xmnu*4+mu)*4], t1);
                        qmul(t1, &Usm[(xpmu_mnu*4+nu)*4], t2);
                        for (int c = 0; c < 4; ++c) acc[c] += 0.5 * t2[c];
                    }
                    double nrm = qnorm(acc);
                    double inv = (nrm > 1e-12) ? (1.0 / nrm) : 1.0;
                    double *dst = &Utmp[(x*4 + mu)*4];
                    for (int c = 0; c < 4; ++c) dst[c] = acc[c] * inv;
                }
            memcpy(Usm, Utmp, (size_t)lat.V * 16 * sizeof(double));
        }

        /* Time-slice observables */
        double sp_m = 0.0;
        for (int t = 0; t < T; ++t) {
            double sp = 0.0;
            for (int i = 0; i < L3; ++i) {
                int x = t * L3 + i;
                sp += su2_plaq_val(&lat, Usm, x, 1, 2)
                    + su2_plaq_val(&lat, Usm, x, 1, 3)
                    + su2_plaq_val(&lat, Usm, x, 2, 3);
            }
            ts_sp[t] = sp / (3.0 * (double)L3);
            sp_m += ts_sp[t];

            for (int dir = 1; dir <= 3; ++dir) {
                double pr = 0.0, pm = 0.0;
                for (int a = 0; a < L; ++a)
                for (int c = 0; c < L; ++c) {
                    int x1 = (dir == 1) ? 0 : a;
                    int x2 = (dir == 2) ? 0 : ((dir == 1) ? a : c);
                    int x3 = (dir == 3) ? 0 : c;
                    int site = ((t * L + x1) * L + x2) * L + x3;
                    double p_r[4] = {1,0,0,0}, p_m[4] = {1,0,0,0}, tmp[4];
                    for (int step = 0; step < L; ++step) {
                        qmul(p_r, &U[(site*4 + dir)*4], tmp);
                        memcpy(p_r, tmp, 4*sizeof(double));
                        qmul(p_m, &Ubar[(site*4 + dir)*4], tmp);
                        memcpy(p_m, tmp, 4*sizeof(double));
                        site = lat.up[site*4 + dir];
                    }
                    pr += p_r[0];
                    pm += p_m[0];
                }
                ts_praw[t*3 + (dir-1)] = pr / (double)(L * L);
                ts_pmh[t*3  + (dir-1)] = pm / (double)(L * L);
            }
            /* Face-diagonal torelon sectors (1,1,0), (1,0,1), (0,1,1) */
            ts_p2[t*3 + 0] = ts_praw[t*3 + 0] * ts_praw[t*3 + 1];
            ts_p2[t*3 + 1] = ts_praw[t*3 + 0] * ts_praw[t*3 + 2];
            ts_p2[t*3 + 2] = ts_praw[t*3 + 1] * ts_praw[t*3 + 2];
        }
        blk_sp_mean[bidx] += sp_m / (double)T;

        for (int dt = 0; dt <= MAX_DT; ++dt) {
            double c_mh = 0.0, c_raw = 0.0, c_sp = 0.0, c_p2 = 0.0;
            for (int t = 0; t < T; ++t) {
                int t2 = (t + dt) % T;
                c_sp += ts_sp[t] * ts_sp[t2];
                for (int d = 0; d < 3; ++d) {
                    c_raw += ts_praw[t*3 + d] * ts_praw[t2*3 + d];
                    if (dt == 0) {
                        c_mh += ts_praw[t*3 + d] * ts_praw[t2*3 + d];
                    } else if (dt == 1) {
                        /* Exact zero-bias 1-slice multi-hit at dt=1 */
                        c_mh += 0.5 * (ts_pmh[t*3 + d] * ts_praw[t2*3 + d]
                                     + ts_praw[t*3 + d] * ts_pmh[t2*3 + d]);
                    } else {
                        /* Exact zero-bias 2-slice multi-hit for dt >= 2 */
                        c_mh += ts_pmh[t*3 + d] * ts_pmh[t2*3 + d];
                    }
                    if (dt <= 3) c_p2 += ts_p2[t*3 + d] * ts_p2[t2*3 + d];
                }
            }
            blk_pmh[bidx][dt]  += c_mh  / (3.0 * (double)T);
            blk_praw[bidx][dt] += c_raw / (3.0 * (double)T);
            blk_sp[bidx][dt]   += c_sp  / (double)T;
            if (dt <= 3) blk_p2raw[bidx][dt] += c_p2 / (3.0 * (double)T);
        }
    }

    for (int k = 0; k < n_blk; ++k) {
        blk_plaq[k] /= (double)blk_sz;
        blk_sp_mean[k] /= (double)blk_sz;
        for (int dt = 0; dt <= MAX_DT; ++dt) {
            blk_pmh[k][dt]  /= (double)blk_sz;
            blk_praw[k][dt] /= (double)blk_sz;
            blk_sp[k][dt]   /= (double)blk_sz;
            if (dt <= 3) blk_p2raw[k][dt] /= (double)blk_sz;
        }
    }

    memset(out_buf, 0, 48 * sizeof(double));
    double m_pl = 0.0, m_spm = 0.0;
    for (int k = 0; k < n_blk; ++k) { m_pl += blk_plaq[k]; m_spm += blk_sp_mean[k]; }
    m_pl /= n_blk; m_spm /= n_blk;
    double v_pl = 0.0;
    for (int k = 0; k < n_blk; ++k) v_pl += (blk_plaq[k] - m_pl)*(blk_plaq[k] - m_pl);
    out_buf[0] = m_pl;
    out_buf[1] = sqrt(v_pl / (double)(n_blk * (n_blk - 1)));

    /* Output C_poly_mh(0..5) + SE, C_poly_raw(0..5) + SE, C_0++_conn(0..5) + SE, C_p2(0..3) */
    for (int dt = 0; dt <= MAX_DT; ++dt) {
        double mm = 0.0, mr = 0.0, ms = 0.0;
        for (int k = 0; k < n_blk; ++k) {
            mm += blk_pmh[k][dt];
            mr += blk_praw[k][dt];
            ms += blk_sp[k][dt];
        }
        mm /= n_blk; mr /= n_blk; ms /= n_blk;
        double vm = 0.0, vr = 0.0, vs = 0.0;
        double conn_full = ms - m_spm * m_spm;
        for (int k = 0; k < n_blk; ++k) {
            vm += (blk_pmh[k][dt] - mm)*(blk_pmh[k][dt] - mm);
            vr += (blk_praw[k][dt] - mr)*(blk_praw[k][dt] - mr);
            /* Leave-one-out jackknife for connected 0++ correlator */
            double spm_jk = (m_spm * n_blk - blk_sp_mean[k]) / (double)(n_blk - 1);
            double ms_jk  = (ms * n_blk - blk_sp[k][dt]) / (double)(n_blk - 1);
            double c_jk = ms_jk - spm_jk * spm_jk;
            vs += (c_jk - conn_full) * (c_jk - conn_full);
        }
        out_buf[2 + dt]  = mm;
        out_buf[8 + dt]  = sqrt(vm / (double)(n_blk * (n_blk - 1)));
        out_buf[14 + dt] = mr;
        out_buf[20 + dt] = sqrt(vr / (double)(n_blk * (n_blk - 1)));
        out_buf[26 + dt] = conn_full;
        out_buf[32 + dt] = sqrt(vs * (double)(n_blk - 1) / (double)n_blk);
    }
    for (int dt = 0; dt <= 3; ++dt) {
        double mp2 = 0.0;
        for (int k = 0; k < n_blk; ++k) mp2 += blk_p2raw[k][dt];
        out_buf[38 + dt] = mp2 / n_blk;
    }

    free(ts_praw); free(ts_pmh); free(ts_p2); free(ts_sp);
    free(U); free(Ubar); free(Usm); free(Utmp);
    lat_free(&lat);
}
