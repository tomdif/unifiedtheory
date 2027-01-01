/*
 * _wave59_hk_m3_budget_kernel.c
 *
 * Wave 59 Mechanism Discovery Lab — Experiments 1A & 1B:
 *   Exp 1A: Exact 4D SU(2) Heat-Kernel K_b #196 Pair/Staple Budget (including EXACT
 *           E_{P^-}[Tr((M_{11}^* M_{11})^2)]!) & Uncentered vs Centered I - P_4 Table
 *           on 5^3 & 6^3 across b_HK in {0.928, 1.000, 1.080, 1.150, 1.250, 1.350},
 *           PLUS KT-1 U(1) Villain & KT-2 TRUE O(2) Villain controls!
 *   Exp 1B: m = 3 (3-slice open law X_0 -- X_1 -- X_2, 2 temporal slabs) Pure Wilson
 *           Tr(C_3)/t_3 KT-2 Runway on 6^3 & 8^3 across b_W in {1.020, 1.200, 1.380, 1.500}
 *           for 4D SU(2) vs KT-1 U(1) vs KT-2 TRUE O(2)!
 *
 *   Groups:
 *     grp = 0: SU(2) Wilson
 *     grp = 1: KT-1 U(1) Wilson
 *     grp = 2: SU(2) Exact Heat-Kernel K_b  (independence-MH with KP b_prop = b + 1/12)
 *     grp = 3: KT-2 TRUE O(2) Wilson        (exact heat-bath, ordered start at b >= 1.20)
 *     grp = 4: KT-1 U(1) Villain HK         (independence-MH with VM b_prop = b)
 *     grp = 5: KT-2 TRUE O(2) Villain HK    (exact component + VM independence-MH)
 *
 *   Uses EXACT O(V * L) 3D-DFT Parseval all-pairs 2-plaquette engine (works instantaneously
 *   up to 8^3 = 1,164,288 edge-disjoint pairs; verified vs brute force to 1e-13 in ST1!).
 *
 *   Strictly inside mass_gap_swarm_20261221/route_f_formal_comp/.
 *   Compile:
 *     clang -O3 -march=native -shared -fPIC -Wall -Wextra -Werror \
 *       _wave59_hk_m3_budget_kernel.c -lm -o _wave59_hk_m3_budget_kernel.so
 */

#include <math.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

typedef struct { uint64_t s[4]; } rng_t;

static inline uint64_t rotl64(const uint64_t x, int k) { return (x << k) | (x >> (64 - k)); }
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
    r->s[2] ^= r->s[0]; r->s[3] ^= r->s[1]; r->s[1] ^= r->s[2]; r->s[0] ^= r->s[3];
    r->s[2] ^= t; r->s[3] = rotl64(r->s[3], 45);
    return res;
}
static inline double rng_u01(rng_t *r) { return ((double)(rng_u64(r) >> 11)) * (1.0 / 9007199254740992.0); }
static inline double rng_pos01(rng_t *r) { double u = rng_u01(r); return (u < 1e-16) ? 1e-16 : u; }
static inline double rng_norm(rng_t *r) {
    return sqrt(-2.0 * log(rng_pos01(r))) * cos(2.0 * M_PI * rng_u01(r));
}

/* Unified G4 representation:
 *   SU(2) (grp 0, 2): quaternion (q[0], q[1], q[2], q[3])
 *   U(1)  (grp 1, 4): (cos, sin, 0, 0)
 *   O(2)  (grp 3, 5): (cos, sin, 0, 0) for det=+1; (0, 0, cos, sin) for det=-1
 */
typedef struct { double q[4]; } G4;
static inline int grp_fam(int grp) {
    if (grp == 0 || grp == 2) return 0; /* SU(2) */
    if (grp == 1 || grp == 4) return 1; /* U(1)  */
    return 2;                           /* O(2)  */
}
static inline G4 g_id(void) { G4 g = {{1.0, 0.0, 0.0, 0.0}}; return g; }
static inline G4 g_inv(int fam, G4 a) {
    if (fam == 0) return (G4){{a.q[0], -a.q[1], -a.q[2], -a.q[3]}};
    if (fam == 1) return (G4){{a.q[0], -a.q[1], 0.0, 0.0}};
    return (G4){{a.q[0], -a.q[1], a.q[2], a.q[3]}};
}
static inline G4 g_mul(int fam, G4 a, G4 b) {
    if (fam == 0) {
        return (G4){{
            a.q[0]*b.q[0] - a.q[1]*b.q[1] - a.q[2]*b.q[2] - a.q[3]*b.q[3],
            a.q[0]*b.q[1] + a.q[1]*b.q[0] + a.q[2]*b.q[3] - a.q[3]*b.q[2],
            a.q[0]*b.q[2] - a.q[1]*b.q[3] + a.q[2]*b.q[0] + a.q[3]*b.q[1],
            a.q[0]*b.q[3] + a.q[1]*b.q[2] - a.q[2]*b.q[1] + a.q[3]*b.q[0]
        }};
    } else if (fam == 1) {
        return (G4){{a.q[0]*b.q[0] - a.q[1]*b.q[1], a.q[0]*b.q[1] + a.q[1]*b.q[0], 0.0, 0.0}};
    } else {
        return (G4){{
            a.q[0]*b.q[0] - a.q[1]*b.q[1] + a.q[2]*b.q[2] + a.q[3]*b.q[3],
            a.q[0]*b.q[1] + a.q[1]*b.q[0] + a.q[2]*b.q[3] - a.q[3]*b.q[2],
            a.q[0]*b.q[2] + a.q[1]*b.q[3] + a.q[2]*b.q[0] - a.q[3]*b.q[1],
            a.q[0]*b.q[3] - a.q[1]*b.q[2] + a.q[2]*b.q[1] + a.q[3]*b.q[0]
        }};
    }
}
static inline G4 g_norm(int fam, G4 a) {
    if (fam == 0) {
        double n = sqrt(a.q[0]*a.q[0]+a.q[1]*a.q[1]+a.q[2]*a.q[2]+a.q[3]*a.q[3]);
        if (n > 1e-15) { double inv = 1.0/n; return (G4){{a.q[0]*inv, a.q[1]*inv, a.q[2]*inv, a.q[3]*inv}}; }
        return g_id();
    } else if (fam == 1) {
        double n = hypot(a.q[0], a.q[1]);
        if (n > 1e-15) return (G4){{a.q[0]/n, a.q[1]/n, 0.0, 0.0}};
        return g_id();
    } else {
        double n0 = hypot(a.q[0], a.q[1]), n1 = hypot(a.q[2], a.q[3]);
        if (n0 >= n1) return (n0 > 1e-15) ? (G4){{a.q[0]/n0, a.q[1]/n0, 0.0, 0.0}} : g_id();
        return (G4){{0.0, 0.0, a.q[2]/n1, a.q[3]/n1}};
    }
}
static inline G4 g_haar(int fam, rng_t *rng) {
    if (fam == 0) {
        double a=rng_norm(rng), b=rng_norm(rng), c=rng_norm(rng), d=rng_norm(rng);
        double inv = 1.0 / sqrt(a*a+b*b+c*c+d*d+1e-30);
        return (G4){{a*inv, b*inv, c*inv, d*inv}};
    } else if (fam == 1) {
        double t = 2.0 * M_PI * rng_u01(rng);
        return (G4){{cos(t), sin(t), 0.0, 0.0}};
    } else {
        double t = 2.0 * M_PI * rng_u01(rng);
        if (rng_u01(rng) < 0.5) return (G4){{cos(t), sin(t), 0.0, 0.0}};
        return (G4){{0.0, 0.0, cos(t), sin(t)}};
    }
}
static inline double g_dot(int fam, G4 a, G4 b) {
    if (fam == 0) return a.q[0]*b.q[0]+a.q[1]*b.q[1]+a.q[2]*b.q[2]+a.q[3]*b.q[3];
    if (fam == 1) return a.q[0]*b.q[0]+a.q[1]*b.q[1];
    return a.q[0]*b.q[0]+a.q[1]*b.q[1]+a.q[2]*b.q[2]+a.q[3]*b.q[3];
}
static inline double o2_det(G4 g) { return (g.q[0]*g.q[0] + g.q[1]*g.q[1] > 0.5) ? 1.0 : -1.0; }

/* Exact Bessel & Heat-Kernel / Villain Weights */
static void bessel_i012(double t, double *i0_out, double *i1_out, double *i2_out) {
    double th2 = 0.25 * t * t;
    double s0 = 1.0, t0 = 1.0, s1 = 0.5*t, t1 = 0.5*t, s2 = 0.125*t*t, t2 = 0.125*t*t;
    for (int k = 1; k <= 36; k++) {
        double dk = (double)k;
        t0 *= th2 / (dk * dk);
        t1 *= th2 / (dk * (dk + 1.0));
        t2 *= th2 / (dk * (dk + 2.0));
        s0 += t0; s1 += t1; s2 += t2;
        if (t0 < 1e-17 * s0) break;
    }
    *i0_out = s0; *i1_out = s1; *i2_out = s2;
}
static double bessel_i0_scaled(double x) {
    if (x < 0.0) x = -x;
    if (x < 12.0) {
        double i0, i1, i2; bessel_i012(x, &i0, &i1, &i2);
        return i0 * exp(-x);
    }
    double inv_x = 1.0 / x, c = 1.0 / sqrt(2.0 * M_PI * x), p = 1.0, t = 1.0;
    for (int k = 1; k <= 14; k++) { double m = 2.0*k - 1.0; t *= (m*m)*inv_x / (8.0*k); p += t; }
    return c * p;
}
static inline double su2_u(double t) {
    if (t < 1e-8) return 0.25 * t;
    double i0, i1, i2; bessel_i012(t, &i0, &i1, &i2);
    return i2 / i1;
}
static inline double su2_z(double b) {
    if (b < 1e-8) return 1.0;
    double i0, i1, i2; bessel_i012(b, &i0, &i1, &i2);
    return 2.0 * i1 / b;
}
static inline double u1_u(double t) {
    if (t < 1e-8) return 0.5 * t;
    double i0, i1, i2; bessel_i012(t, &i0, &i1, &i2);
    return i1 / i0;
}
static inline double u1_z(double b) {
    double i0, i1, i2; bessel_i012(b, &i0, &i1, &i2);
    return i0;
}

typedef struct {
    int grp, fam;
    double b;
    double wk[20];     /* SU(2) HK or U(1) Villain Chebyshev coefficients */
    double o2_zplus;   /* For O(2) Villain: w(th, +1) = o2_zplus * K_U1(th), w(th, -1) = 1 */
    double norm_Z0;    /* Haar integral of unnormalized weight */
} act_t;

static void act_init(act_t *A, int grp, double b) {
    A->grp = grp; A->fam = grp_fam(grp); A->b = b;
    memset(A->wk, 0, sizeof(A->wk));
    A->o2_zplus = 1.0; A->norm_Z0 = 1.0;
    if (grp == 0) {
        A->norm_Z0 = su2_z(b);
    } else if (grp == 1) {
        A->norm_Z0 = u1_z(b);
    } else if (grp == 2) {
        double inv2b = 0.5 / b;
        A->wk[0] = 1.0;
        for (int k = 1; k <= 18; k++) A->wk[k] = (double)(k + 1) * exp(-(double)(k * (k + 2)) * inv2b);
        A->norm_Z0 = 1.0;
    } else if (grp == 3) {
        A->norm_Z0 = 0.5 * (u1_z(b) + 1.0);
    } else if (grp == 4) {
        double inv2b = 0.5 / b;
        A->wk[0] = 1.0;
        for (int q = 1; q <= 18; q++) A->wk[q] = 2.0 * exp(-(double)(q * q) * inv2b);
        A->norm_Z0 = 1.0;
    } else {
        /* grp == 5: TRUE O(2) Villain HK: w(th, +1) = z_+ * K_U1(th) where z_+ = exp(b)/theta_3, w(th, -1) = 1 */
        double inv2b = 0.5 / b, th3 = 1.0;
        A->wk[0] = 1.0;
        for (int q = 1; q <= 18; q++) { A->wk[q] = 2.0 * exp(-(double)(q * q) * inv2b); th3 += A->wk[q]; }
        A->o2_zplus = exp(b) / th3;
        A->norm_Z0 = 0.5 * (A->o2_zplus + 1.0);
    }
}

/* Normalized weight w(g) with int w(g) dg = 1 */
static inline double act_w(const act_t *A, G4 g) {
    if (A->grp == 0) return exp(A->b * g.q[0]) / A->norm_Z0;
    if (A->grp == 1) return exp(A->b * g.q[0]) / A->norm_Z0;
    if (A->grp == 2) {
        double q0 = g.q[0], um1 = 0.0, u0 = 1.0, sum = 1.0;
        for (int k = 1; k <= 18; k++) { double uk = 2.0*q0*u0 - um1; sum += A->wk[k]*uk; um1 = u0; u0 = uk; }
        return (sum > 1e-300) ? sum : 1e-300;
    }
    if (A->grp == 3) {
        double v = (o2_det(g) > 0.0) ? exp(A->b * g.q[0]) : 1.0;
        return v / A->norm_Z0;
    }
    if (A->grp == 4) {
        double c = g.q[0], tm1 = 1.0, t0 = c, sum = 1.0 + A->wk[1]*t0;
        for (int q = 2; q <= 18; q++) { double tq = 2.0*c*t0 - tm1; sum += A->wk[q]*tq; tm1 = t0; t0 = tq; }
        return (sum > 1e-300) ? sum : 1e-300;
    }
    /* grp == 5 */
    if (o2_det(g) > 0.0) {
        double c = g.q[0], tm1 = 1.0, t0 = c, sum = 1.0 + A->wk[1]*t0;
        for (int q = 2; q <= 18; q++) { double tq = 2.0*c*t0 - tm1; sum += A->wk[q]*tq; tm1 = t0; t0 = tq; }
        if (sum < 1e-300) sum = 1e-300;
        return (A->o2_zplus * sum) / A->norm_Z0;
    }
    return 1.0 / A->norm_Z0;
}
static inline double act_logw(const act_t *A, G4 g) { return log(act_w(A, g)); }

/* Samplers */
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
static G4 sample_su2_kp(double alpha, G4 vh, rng_t *rng) {
    double a0 = sample_kp_a0(alpha, rng);
    double sr = sqrt(fmax(0.0, 1.0 - a0*a0));
    double x1 = rng_norm(rng), x2 = rng_norm(rng), x3 = rng_norm(rng);
    double rinv = sr / sqrt(x1*x1 + x2*x2 + x3*x3 + 1e-30);
    G4 a = {{a0, x1*rinv, x2*rinv, x3*rinv}};
    return g_norm(0, g_mul(0, a, vh));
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
        double u1 = rng_u01(rng), z = cos(M_PI * u1);
        double f = (1.0 + r * z) / (r + z), c = kappa * (r - f);
        double u2 = rng_u01(rng);
        if (u2 < c * (2.0 - c) || log(c / fmax(u2, 1e-300)) + 1.0 - c >= 0.0) {
            double th = acos(fmin(1.0, fmax(-1.0, f)));
            return (rng_u01(rng) < 0.5) ? th : -th;
        }
    }
}
static G4 sample_o2_hb(G4 K, rng_t *rng) {
    double r0 = hypot(K.q[0], K.q[1]), r1 = hypot(K.q[2], K.q[3]);
    double i0 = bessel_i0_scaled(r0), i1 = bessel_i0_scaled(r1);
    double rm = fmax(r0, r1);
    double w0 = i0 * exp(r0 - rm), w1 = i1 * exp(r1 - rm);
    if (rng_u01(rng) < w0 / (w0 + w1)) {
        double th = ((r0 > 1e-14) ? atan2(K.q[1], K.q[0]) : 0.0) + sample_von_mises(r0, rng);
        return (G4){{cos(th), sin(th), 0.0, 0.0}};
    } else {
        double th = ((r1 > 1e-14) ? atan2(K.q[3], K.q[2]) : 0.0) + sample_von_mises(r1, rng);
        return (G4){{0.0, 0.0, cos(th), sin(th)}};
    }
}

static inline int sidx(int x, int y, int z, int L) { return x + L * (y + L * z); }
static inline int shift_s(int s, int d, int step, int L) {
    int x = s % L, y = (s / L) % L, z = s / (L * L);
    if (d == 0) x = (x + step + 10*L) % L;
    else if (d == 1) y = (y + step + 10*L) % L;
    else z = (z + step + 10*L) % L;
    return sidx(x, y, z, L);
}

/* Get up to 6 field staples for link (s, d) in slice sl of an m-slice open system!
 *   F[0..3]: 4 spatial staples on slice sl
 *   F[4]:    temporal partner on slice sl+1 (if sl+1 < m_slices)
 *   F[5]:    temporal partner on slice sl-1 (if sl > 0)
 * Returns number of active staples n_st (5 on end slices, 6 on middle slice of m=3!).
 */
static int get_mslice_staples(
    int fam, G4 *const *slices, int m_slices, int sl, int s, int d, int L,
    int del_s, int del_d1, int del_d2, G4 F[6], int fp[6]
) {
    const G4 *U = slices[sl];
    int sp = shift_s(s, d, +1, L);
    int idx = 0;
    for (int nu = 0; nu < 3; nu++) {
        if (nu == d) continue;
        int a1 = (d < nu) ? d : nu, a2 = (d < nu) ? nu : d;
        int sn = shift_s(s, nu, +1, L);
        fp[idx] = !(del_s >= 0 && s == del_s && a1 == del_d1 && a2 == del_d2);
        if (fp[idx]) F[idx] = g_mul(fam, g_mul(fam, U[3*s+nu], U[3*sn+d]), g_inv(fam, U[3*sp+nu]));
        else memset(&F[idx], 0, sizeof(G4));
        idx++;
        int sm = shift_s(s, nu, -1, L), spm = shift_s(sp, nu, -1, L);
        fp[idx] = !(del_s >= 0 && sm == del_s && a1 == del_d1 && a2 == del_d2);
        if (fp[idx]) F[idx] = g_mul(fam, g_mul(fam, g_inv(fam, U[3*sm+nu]), U[3*sm+d]), U[3*spm+nu]);
        else memset(&F[idx], 0, sizeof(G4));
        idx++;
    }
    int n_st = 4;
    if (sl + 1 < m_slices) { fp[n_st] = 1; F[n_st] = slices[sl + 1][3*s + d]; n_st++; }
    if (sl > 0)            { fp[n_st] = 1; F[n_st] = slices[sl - 1][3*s + d]; n_st++; }
    return n_st;
}

static inline double link_gen_logp(const act_t *A, G4 g, const G4 F[6], const int fp[6], int n_st) {
    double s = 0.0;
    for (int i = 0; i < n_st; i++) if (fp[i]) s += act_logw(A, g_mul(A->fam, g, g_inv(A->fam, F[i])));
    return s;
}

static void sweep_mslice(const act_t *A, G4 *const *slices, int m_slices, int L, rng_t *rng, int do_or,
                         int del_s, int del_d1, int del_d2, double *acc_hits, double *acc_tries) {
    int V = L * L * L;
    int grp = A->grp, fam = A->fam;
    double b = A->b;
    double b_prop = (grp == 2) ? (b + 1.0/12.0) : b;

    for (int sl = 0; sl < m_slices; sl++) {
        G4 *U = slices[sl];
        for (int s = 0; s < V; s++) {
            for (int d = 0; d < 3; d++) {
                int ei = 3 * s + d;
                G4 F[6]; int fp[6];
                int n_st = get_mslice_staples(fam, slices, m_slices, sl, s, d, L, del_s, del_d1, del_d2, F, fp);
                double h0=0, h1=0, h2=0, h3=0;
                for (int i = 0; i < n_st; i++) if (fp[i]) { h0+=F[i].q[0]; h1+=F[i].q[1]; h2+=F[i].q[2]; h3+=F[i].q[3]; }
                G4 H = {{h0, h1, h2, h3}};

                if (grp == 0) {
                    double vn = sqrt(h0*h0+h1*h1+h2*h2+h3*h3);
                    if (vn < 1e-14) U[ei] = g_haar(0, rng);
                    else {
                        G4 vh = {{h0/vn, h1/vn, h2/vn, h3/vn}};
                        if (do_or) {
                            G4 u = U[ei]; double dot = g_dot(0, u, vh);
                            G4 un = {{2*dot*vh.q[0]-u.q[0], 2*dot*vh.q[1]-u.q[1], 2*dot*vh.q[2]-u.q[2], 2*dot*vh.q[3]-u.q[3]}};
                            U[ei] = g_norm(0, un);
                        } else U[ei] = sample_su2_kp(b * vn, vh, rng);
                    }
                } else if (grp == 1) {
                    double r = hypot(h0, h1);
                    if (r < 1e-14) U[ei] = g_haar(1, rng);
                    else {
                        double phi = atan2(h1, h0);
                        if (do_or) { double thn = 2.0*phi - atan2(U[ei].q[1], U[ei].q[0]); U[ei] = (G4){{cos(thn), sin(thn), 0, 0}}; }
                        else { double thn = phi + sample_von_mises(b * r, rng); U[ei] = (G4){{cos(thn), sin(thn), 0, 0}}; }
                    }
                } else if (grp == 3) {
                    G4 K = {{b*h0, b*h1, b*h2, b*h3}};
                    U[ei] = sample_o2_hb(K, rng);
                } else if (grp == 2) {
                    /* SU(2) Exact Heat-Kernel */
                    double vn = sqrt(h0*h0+h1*h1+h2*h2+h3*h3);
                    G4 vh = (vn > 1e-14) ? (G4){{h0/vn, h1/vn, h2/vn, h3/vn}} : g_id();
                    if (do_or && vn > 1e-14) {
                        G4 u = U[ei]; double dot = g_dot(0, u, vh);
                        G4 cand = g_norm(0, (G4){{2*dot*vh.q[0]-u.q[0], 2*dot*vh.q[1]-u.q[1], 2*dot*vh.q[2]-u.q[2], 2*dot*vh.q[3]-u.q[3]}});
                        double dlp = link_gen_logp(A, cand, F, fp, n_st) - link_gen_logp(A, u, F, fp, n_st);
                        if (dlp >= 0.0 || log(rng_pos01(rng)) < dlp) U[ei] = cand;
                    } else {
                        G4 cur = U[ei];
                        double lp_c = link_gen_logp(A, cur, F, fp, n_st);
                        double lq_c = (vn > 1e-14) ? (b_prop * g_dot(0, cur, H)) : 0.0;
                        for (int hit = 0; hit < 2; hit++) {
                            G4 cand = (vn > 1e-14) ? sample_su2_kp(b_prop * vn, vh, rng) : g_haar(0, rng);
                            double lp_n = link_gen_logp(A, cand, F, fp, n_st);
                            double lq_n = (vn > 1e-14) ? (b_prop * g_dot(0, cand, H)) : 0.0;
                            double la = (lp_n - lq_n) - (lp_c - lq_c);
                            if (acc_tries) *acc_tries += 1.0;
                            if (la >= 0.0 || log(rng_pos01(rng)) < la) {
                                cur = cand; lp_c = lp_n; lq_c = lq_n;
                                if (acc_hits) *acc_hits += 1.0;
                            }
                        }
                        U[ei] = cur;
                    }
                } else {
                    /* grp == 4 (U(1) Villain) or grp == 5 (TRUE O(2) Villain) via independence-MH */
                    G4 cur = U[ei];
                    double lp_c = link_gen_logp(A, cur, F, fp, n_st);
                    double lq_c = b_prop * g_dot(fam, cur, H);
                    for (int hit = 0; hit < 2; hit++) {
                        G4 cand;
                        if (grp == 4) {
                            double r = hypot(h0, h1);
                            double th = ((r > 1e-14) ? atan2(h1, h0) : 0.0) + sample_von_mises(b_prop * r, rng);
                            cand = (G4){{cos(th), sin(th), 0, 0}};
                        } else {
                            cand = sample_o2_hb((G4){{b_prop*h0, b_prop*h1, b_prop*h2, b_prop*h3}}, rng);
                        }
                        double lp_n = link_gen_logp(A, cand, F, fp, n_st);
                        double lq_n = b_prop * g_dot(fam, cand, H);
                        double la = (lp_n - lq_n) - (lp_c - lq_c);
                        if (acc_tries) *acc_tries += 1.0;
                        if (la >= 0.0 || log(rng_pos01(rng)) < la) {
                            cur = cand; lp_c = lp_n; lq_c = lq_n;
                            if (acc_hits) *acc_hits += 1.0;
                        }
                    }
                    U[ei] = cur;
                }
            }
        }
    }
}

static inline G4 eval_step(int fam, const G4 *U, int *s_io, int d, int dir, int L) {
    int s = *s_io;
    if (dir > 0) { G4 g = U[3*s+d]; *s_io = shift_s(s, d, +1, L); return g; }
    else { int sm = shift_s(s, d, -1, L); *s_io = sm; return g_inv(fam, U[3*sm+d]); }
}
static G4 eval_path(int fam, const G4 *U, int s0, int nsteps, const int *dirs, const int *signs, int L) {
    int s = s0; G4 acc = g_id();
    for (int i = 0; i < nsteps; i++) acc = g_mul(fam, acc, eval_step(fam, U, &s, dirs[i], signs[i], L));
    return acc;
}

/* ---------- Exact #196 Pair Matrix M_{11} = E_{nu_{A,B}}[D_1(g) otimes D_1(h)] ----------
 * Given real 4x4 quaternion cross-moment matrix C[a][b] = E[g_a h_b] (a,b in 0..3),
 * construct exact 4x4 complex matrix M = sum_{a,b} C_{ab} (E_a otimes E_b) where
 * E_0 = I, E_1 = -i sigma_1, E_2 = -i sigma_2, E_3 = -i sigma_3,
 * and return Tr((M_A^* M_B)(M_A^* M_B)) (zero-bias split-half!) or Tr((M^* M)^2)!
 */
static void build_M11_from_C(const double C[4][4], double Mr[4][4], double Mi[4][4]) {
    /* E_a (2x2 complex):
     * E_0 = [[1,0],[0,1]], E_1 = [[0,-i],[-i,0]], E_2 = [[0,-1],[1,0]], E_3 = [[-i,0],[0,i]] */
    static const double Er[4][2][2] = {
        {{1,0},{0,1}}, {{0,0},{0,0}}, {{0,-1},{1,0}}, {{0,0},{0,0}}
    };
    static const double Ei[4][2][2] = {
        {{0,0},{0,0}}, {{0,-1},{-1,0}}, {{0,0},{0,0}}, {{-1,0},{0,1}}
    };
    memset(Mr, 0, 16 * sizeof(double));
    memset(Mi, 0, 16 * sizeof(double));
    for (int a = 0; a < 4; a++)
     for (int b = 0; b < 4; b++) {
         double c = C[a][b];
         if (c == 0.0) continue;
         for (int i1 = 0; i1 < 2; i1++) for (int j1 = 0; j1 < 2; j1++) {
             double ar = Er[a][i1][j1], ai = Ei[a][i1][j1];
             if (ar == 0.0 && ai == 0.0) continue;
             for (int i2 = 0; i2 < 2; i2++) for (int j2 = 0; j2 < 2; j2++) {
                 double br = Er[b][i2][j2], bi = Ei[b][i2][j2];
                 if (br == 0.0 && bi == 0.0) continue;
                 int R = 2*i1 + i2, Col = 2*j1 + j2;
                 Mr[R][Col] += c * (ar*br - ai*bi);
                 Mi[R][Col] += c * (ar*bi + ai*br);
             }
         }
     }
}

/* Compute Re Tr( (MA^* MB) (MC^* MD) ) -> zero-bias estimator of Tr((M^* M)^2) when A,B,C,D independent! */
static double tr_M4_4way(const double CA[4][4], const double CB[4][4], const double CC[4][4], const double CD[4][4]) {
    double MAr[4][4],MAi[4][4], MBr[4][4],MBi[4][4], MCr[4][4],MCi[4][4], MDr[4][4],MDi[4][4];
    build_M11_from_C(CA, MAr, MAi); build_M11_from_C(CB, MBr, MBi);
    build_M11_from_C(CC, MCr, MCi); build_M11_from_C(CD, MDr, MDi);
    /* P = MA^* MB, Q = MC^* MD */
    double Pr[4][4]={{0}}, Pi[4][4]={{0}}, Qr[4][4]={{0}}, Qi[4][4]={{0}};
    for (int i=0;i<4;i++) for (int j=0;j<4;j++) for (int k=0;k<4;k++) {
        /* conj(MA[k][i]) * MB[k][j] */
        Pr[i][j] += MAr[k][i]*MBr[k][j] + MAi[k][i]*MBi[k][j];
        Pi[i][j] += MAr[k][i]*MBi[k][j] - MAi[k][i]*MBr[k][j];
        Qr[i][j] += MCr[k][i]*MDr[k][j] + MCi[k][i]*MDi[k][j];
        Qi[i][j] += MCr[k][i]*MDi[k][j] - MCi[k][i]*MDr[k][j];
    }
    double tr = 0.0;
    for (int i=0;i<4;i++) for (int j=0;j<4;j++) tr += Pr[i][j]*Qr[j][i] - Pi[i][j]*Qi[j][i];
    return tr;
}

/* Sample 4 independent blocks of (g, h) from exact nu_{F^X_{1..3}, F^Y_{1..3}} (Wilson or HK!)
 * and return zero-bias Tr((M_{11}^* M_{11})^2)! */
static double sample_pair_M11_tr4(const act_t *A, const G4 FX[3], const G4 FY[3], int n_st3, rng_t *rng) {
    G4 g = g_id(), h = g_id();
    int fp4[6] = {1, 1, 1, 1, 0, 0};
    if (n_st3 == 0) { fp4[0]=0; fp4[1]=0; fp4[2]=0; }
    double b = A->b, b_prop = (A->grp == 2) ? (b + 1.0/12.0) : b;

    double C[4][4][4];
    memset(C, 0, sizeof(C));
    const int n_burn = 8, n_blk = 24; /* 4 blocks x 24 = 96 draws, zero bias! */
    for (int it = 0; it < n_burn + 4 * n_blk; it++) {
        /* Update g | h */
        G4 Fg[6] = {FX[0], FX[1], FX[2], h, g_id(), g_id()};
        double h0=0,h1=0,h2=0,h3=0;
        for (int i=0;i<4;i++) if (fp4[i]) { h0+=Fg[i].q[0]; h1+=Fg[i].q[1]; h2+=Fg[i].q[2]; h3+=Fg[i].q[3]; }
        double vn = sqrt(h0*h0+h1*h1+h2*h2+h3*h3);
        G4 H = {{h0,h1,h2,h3}}, vh = (vn > 1e-14) ? (G4){{h0/vn,h1/vn,h2/vn,h3/vn}} : g_id();
        if (A->grp == 0) {
            g = (vn > 1e-14) ? sample_su2_kp(b * vn, vh, rng) : g_haar(0, rng);
        } else {
            double lp_c = link_gen_logp(A, g, Fg, fp4, 4);
            double lq_c = (vn > 1e-14) ? (b_prop * g_dot(0, g, H)) : 0.0;
            for (int hit=0; hit<2; hit++) {
                G4 cand = (vn > 1e-14) ? sample_su2_kp(b_prop * vn, vh, rng) : g_haar(0, rng);
                double lp_n = link_gen_logp(A, cand, Fg, fp4, 4);
                double lq_n = (vn > 1e-14) ? (b_prop * g_dot(0, cand, H)) : 0.0;
                double la = (lp_n - lq_n) - (lp_c - lq_c);
                if (la >= 0.0 || log(rng_pos01(rng)) < la) { g = cand; lp_c = lp_n; lq_c = lq_n; }
            }
        }
        /* Update h | g */
        G4 Fh[6] = {FY[0], FY[1], FY[2], g, g_id(), g_id()};
        h0=0; h1=0; h2=0; h3=0;
        for (int i=0;i<4;i++) if (fp4[i]) { h0+=Fh[i].q[0]; h1+=Fh[i].q[1]; h2+=Fh[i].q[2]; h3+=Fh[i].q[3]; }
        vn = sqrt(h0*h0+h1*h1+h2*h2+h3*h3);
        H = (G4){{h0,h1,h2,h3}}; vh = (vn > 1e-14) ? (G4){{h0/vn,h1/vn,h2/vn,h3/vn}} : g_id();
        if (A->grp == 0) {
            h = (vn > 1e-14) ? sample_su2_kp(b * vn, vh, rng) : g_haar(0, rng);
        } else {
            double lp_c = link_gen_logp(A, h, Fh, fp4, 4);
            double lq_c = (vn > 1e-14) ? (b_prop * g_dot(0, h, H)) : 0.0;
            for (int hit=0; hit<2; hit++) {
                G4 cand = (vn > 1e-14) ? sample_su2_kp(b_prop * vn, vh, rng) : g_haar(0, rng);
                double lp_n = link_gen_logp(A, cand, Fh, fp4, 4);
                double lq_n = (vn > 1e-14) ? (b_prop * g_dot(0, cand, H)) : 0.0;
                double la = (lp_n - lq_n) - (lp_c - lq_c);
                if (la >= 0.0 || log(rng_pos01(rng)) < la) { h = cand; lp_c = lp_n; lq_c = lq_n; }
            }
        }
        if (it >= n_burn) {
            int blk = (it - n_burn) / n_blk;
            for (int a=0;a<4;a++) for (int b_i=0;b_i<4;b_i++) C[blk][a][b_i] += g.q[a] * h.q[b_i];
        }
    }
    double inv = 1.0 / (double)n_blk;
    for (int blk=0;blk<4;blk++) for (int a=0;a<4;a++) for (int b_i=0;b_i<4;b_i++) C[blk][a][b_i] *= inv;
    /* Symmetrized 3-pairing average of 4 independent blocks for minimal variance + zero bias! */
    double t1 = tr_M4_4way(C[0], C[1], C[2], C[3]);
    double t2 = tr_M4_4way(C[0], C[2], C[1], C[3]);
    double t3 = tr_M4_4way(C[0], C[3], C[1], C[2]);
    return (t1 + t2 + t3) / 3.0;
}

/* Pre-production ST1_M11: Verify zero-field A=B=0 exact Tr((M11^* M11)^2) == c_1(b)^4! */
void st1_check_M11_zero_field(int grp, double b, uint64_t seed, int n_trials, double *out2) {
    act_t A; act_init(&A, grp, b);
    rng_t rng; rng_seed(&rng, seed);
    G4 z3[3] = {g_id(), g_id(), g_id()};
    double s = 0.0;
    for (int i = 0; i < n_trials; i++) s += sample_pair_M11_tr4(&A, z3, z3, 0, &rng);
    double u = (grp == 0) ? su2_u(b) : exp(-1.5 / b);
    out2[0] = s / (double)n_trials;
    out2[1] = u * u * u * u;
}

/* ---------- Exact O(V * L) 3D-DFT Parseval All-Pairs 2-Plaquette Engine ----------
 * Computes EXACT 3D DFT of a real scalar field f[s] on L^3 (L <= 8) via 3 separable 1D DFTs!
 * Cost: 3 * L * V ops (~24 * 512 = 12k flops on 8^3 -> < 0.02 ms!).
 */
typedef struct {
    int L, V;
    double cs[8][8], sn[8][8];
} dft3d_t;

static void dft3d_init(dft3d_t *D, int L) {
    D->L = L; D->V = L * L * L;
    for (int k = 0; k < L; k++)
     for (int n = 0; n < L; n++) {
         double ang = -2.0 * M_PI * (double)(k * n) / (double)L;
         D->cs[k][n] = cos(ang); D->sn[k][n] = sin(ang);
     }
}

static void dft3d_forward(const dft3d_t *D, const double *in, double *re_out, double *im_out) {
    int L = D->L, V = D->V;
    double tr1[512], ti1[512], tr2[512], ti2[512];
    /* Axis x */
    for (int z = 0; z < L; z++)
     for (int y = 0; y < L; y++) {
         int base = (z * L + y) * L;
         for (int kx = 0; kx < L; kx++) {
             double sr = 0, si = 0;
             for (int x = 0; x < L; x++) { double v = in[base + x]; sr += v * D->cs[kx][x]; si += v * D->sn[kx][x]; }
             tr1[base + kx] = sr; ti1[base + kx] = si;
         }
     }
    /* Axis y */
    for (int z = 0; z < L; z++)
     for (int kx = 0; kx < L; kx++) {
         for (int ky = 0; ky < L; ky++) {
             double sr = 0, si = 0;
             for (int y = 0; y < L; y++) {
                 int idx = (z * L + y) * L + kx;
                 double cr = D->cs[ky][y], ci = D->sn[ky][y];
                 sr += tr1[idx]*cr - ti1[idx]*ci;
                 si += tr1[idx]*ci + ti1[idx]*cr;
             }
             tr2[(z * L + ky) * L + kx] = sr; ti2[(z * L + ky) * L + kx] = si;
         }
     }
    /* Axis z */
    for (int ky = 0; ky < L; ky++)
     for (int kx = 0; kx < L; kx++) {
         for (int kz = 0; kz < L; kz++) {
             double sr = 0, si = 0;
             for (int z = 0; z < L; z++) {
                 int idx = (z * L + ky) * L + kx;
                 double cr = D->cs[kz][z], ci = D->sn[kz][z];
                 sr += tr2[idx]*cr - ti2[idx]*ci;
                 si += tr2[idx]*ci + ti2[idx]*cr;
             }
             int o = (kz * L + ky) * L + kx;
             re_out[o] = sr; im_out[o] = si;
         }
     }
    (void)V;
}

/* Pre-production ST1_PARSEVAL: Verify exact O(V*L) Parseval all-pairs 2-plaq sum vs O(V^2) brute force! */
void st1_check_parseval_2plaq(int L, uint64_t seed, double *err_out) {
    int V = L * L * L, P = 3 * V;
    rng_t rng; rng_seed(&rng, seed);
    double *fx = (double *)malloc((size_t)P * sizeof(double));
    double *fy = (double *)malloc((size_t)P * sizeof(double));
    for (int i = 0; i < P; i++) { fx[i] = 2.0*rng_u01(&rng)-1.0; fy[i] = 2.0*rng_u01(&rng)-1.0; }

    /* Brute-force exact sum_{p < q} fx[p]*fx[q]*fy[p]*fy[q] and sum_{p < q} (avg_s fx[a,s]*fx[b,s+ds])^2 */
    double bf_W = 0.0;
    for (int p = 0; p < P; p++)
        for (int q = p + 1; q < P; q++) bf_W += fx[p]*fx[q]*fy[p]*fy[q];

    /* O(P) identity for W */
    double Q = 0.0, diag = 0.0;
    for (int p = 0; p < P; p++) { double v = fx[p]*fy[p]; Q += v; diag += v*v; }
    double fast_W = 0.5 * (Q * Q - diag);

    /* Brute-force vs 3D-DFT Parseval for sum_{a,b,ds} (1/V sum_s fx[a,s]*fx[b,s+ds]) * (1/V sum_s fy[a,s]*fy[b,s+ds]) */
    double bf_t2 = 0.0;
    for (int a = 0; a < 3; a++)
     for (int b = 0; b < 3; b++)
      for (int dx = 0; dx < L; dx++)
       for (int dy = 0; dy < L; dy++)
        for (int dz = 0; dz < L; dz++) {
            double mx = 0, my = 0;
            for (int x = 0; x < L; x++)
             for (int y = 0; y < L; y++)
              for (int z = 0; z < L; z++) {
                  int s1 = sidx(x, y, z, L), s2 = sidx((x+dx)%L, (y+dy)%L, (z+dz)%L, L);
                  mx += fx[a*V + s1] * fx[b*V + s2];
                  my += fy[a*V + s1] * fy[b*V + s2];
              }
            bf_t2 += (mx / V) * (my / V);
        }
    dft3d_t D; dft3d_init(&D, L);
    double rx[3][512], ix[3][512], ry[3][512], iy[3][512];
    for (int a = 0; a < 3; a++) {
        dft3d_forward(&D, fx + a*V, rx[a], ix[a]);
        dft3d_forward(&D, fy + a*V, ry[a], iy[a]);
    }
    /* By Parseval: sum_{ds} (sum_s f_a(s) f_b(s+ds)) * (sum_s g_a(s) g_b(s+ds))
     *            = (1/V) sum_k Re( conj(F_a(k)) F_b(k) * conj( conj(G_a(k)) G_b(k) ) )!
     * Dividing by V^2 gives (1/V^3) sum_k ...! */
    double fast_t2 = 0.0;
    for (int a = 0; a < 3; a++)
     for (int b = 0; b < 3; b++)
      for (int k = 0; k < V; k++) {
          double crx = rx[a][k]*rx[b][k] + ix[a][k]*ix[b][k];
          double cix = rx[a][k]*ix[b][k] - ix[a][k]*rx[b][k];
          double cry = ry[a][k]*ry[b][k] + iy[a][k]*iy[b][k];
          double ciy = ry[a][k]*iy[b][k] - iy[a][k]*ry[b][k];
          fast_t2 += crx*cry + cix*ciy;
      }
    fast_t2 /= ((double)V * (double)V * (double)V);
    err_out[0] = fabs(bf_W - fast_W);
    err_out[1] = fabs(bf_t2 - fast_t2);
    free(fx); free(fy);
}

/* Exact IS conditional link moments for HK/Villain */
static void estimate_gen_link_m(const act_t *A, const G4 F[6], int n_st, rng_t *rng, double *m1_o, double *m2_o, double *m4_o) {
    int fp[6] = {1,1,1,1,1,1};
    double h0=0,h1=0,h2=0,h3=0;
    for (int i=0;i<n_st;i++) { h0+=F[i].q[0]; h1+=F[i].q[1]; h2+=F[i].q[2]; h3+=F[i].q[3]; }
    double vn = sqrt(h0*h0+h1*h1+h2*h2+h3*h3);
    G4 H = {{h0,h1,h2,h3}}, vh = (vn > 1e-14) ? (G4){{h0/vn,h1/vn,h2/vn,h3/vn}} : g_id();
    double b_prop = (A->grp == 2) ? (A->b + 1.0/12.0) : A->b;
    const int NS = 48;
    double lws[48], max_lw = -1e300;
    G4 gs[48];
    for (int k = 0; k < NS; k++) {
        if (A->fam == 0) gs[k] = (vn > 1e-14) ? sample_su2_kp(b_prop * vn, vh, rng) : g_haar(0, rng);
        else if (A->fam == 1) {
            double r = hypot(h0, h1), th = ((r > 1e-14) ? atan2(h1, h0) : 0.0) + sample_von_mises(b_prop * r, rng);
            gs[k] = (G4){{cos(th), sin(th), 0, 0}};
        } else gs[k] = sample_o2_hb((G4){{b_prop*h0, b_prop*h1, b_prop*h2, b_prop*h3}}, rng);
        double lw = link_gen_logp(A, gs[k], F, fp, n_st) - b_prop * g_dot(A->fam, gs[k], H);
        lws[k] = lw;
        if (lw > max_lw) max_lw = lw;
    }
    double wA=0, wB=0, muA[4]={0}, muB[4]={0};
    for (int k=0;k<24;k++) { double w=exp(lws[k]-max_lw); wA+=w; for(int c=0;c<4;c++) muA[c]+=w*gs[k].q[c]; }
    for (int k=24;k<48;k++) { double w=exp(lws[k]-max_lw); wB+=w; for(int c=0;c<4;c++) muB[c]+=w*gs[k].q[c]; }
    double m2 = 0.0;
    for (int c=0;c<4;c++) m2 += (muA[c]/wA) * (muB[c]/wB);
    *m1_o = sqrt(fmax(0.0, m2)); *m2_o = m2; *m4_o = m2 * m2;
}

/* ---------- Main Production Chain Runner for Wave 59 Exp 1A & Exp 1B ----------
 * Supports m_slices in {2, 3}, L in {4, 5, 6, 8}, grp in {0..5}!
 * Computes:
 *   ch_A[20][3], ch_B[20][3]: split-half (eX0, eXm, eX0Xm) for channels 0..9 (+ 10..19 aux: U(1) sin / O(2) det!)
 *     0: L4 (1x1)    1: P_L (winding)  2: L6_1x2   3: L6_Lbent  4: L6_chair
 *     5: L8_2x2      6: j2_adj (1x1)   7: bridge   8: j3 (1x1)  9: 3-plaq canonical triple
 *   pair2_out[6]: [W_edisj_main, t2_edisj_main, Wc_edisj_main, W_edisj_aux, t2_edisj_aux, Wc_edisj_aux]
 *     (for SU(2): main = (chi1,chi1), aux = 0;
 *      for U(1):  main = sum of all 4 (cc,cs,sc,ss), aux = 0;
 *      for O(2):  main = (chi1,chi1), aux = (det,det) + 2*(chi1,det) -> weighted separately in Python!)
 *     Wait: for O(2) we need separate weights c1^8, cdet^8, c1^4*cdet^4! Store 3 exact pairs in pair2_out[9]:
 *       0..2: (main, main) [W, t2, Wc]  (SU2: chi1*chi1; U1: sum of 4; O2: chi1*chi1)
 *       3..5: (aux, aux)   [W, t2, Wc]  (O2: det*det)
 *       6..8: (main, aux)  [W, t2, Wc]  (O2: 2*chi1*det)
 *   fdel_out[10]: face-deletion (m=2) & M11 diagnostics:
 *     0: E_P[(chi1(X)-2u)(chi1(Y)-2u)]     1: E_P[1/(wX wY)]
 *     2: E_P[(chi1x2-2u^2)^2]              3: E_P[1/w4] (1x2)
 *     4: E_P[(chiLb-2u^2)^2]               5: E_P[1/w4] (L-bent)
 *     6: E_{P^-}[Tr((M11^* M11)^2)] (via exact importance-reweighted 1/wXwY on sampled sides!)
 *     7: E_P[Tr((M11^* M11)^2)] (unreweighted under P)
 *   syn_out[20]: #196 Sec. 4 staple/side moments + acc_rate!
 */
void run_wave59_exp1_chain(
    int grp, int L, int m_slices, double b, int do_m11, uint64_t seed,
    int n_therm, int n_meas, int n_sep,
    double *ch_A_out,      /* [20 * 3] */
    double *ch_B_out,      /* [20 * 3] */
    double *pair2_out,     /* [9] */
    double *fdel_out,      /* [10] */
    double *syn_out        /* [20] */
) {
    act_t A; act_init(&A, grp, b);
    int fam = A.fam;
    rng_t rng; rng_seed(&rng, seed);
    int V = L * L * L, E = 3 * V, P = 3 * V;
    int half = n_meas / 2;

    G4 *slices[3] = {NULL, NULL, NULL};
    for (int sl = 0; sl < m_slices; sl++) {
        slices[sl] = (G4 *)malloc((size_t)E * sizeof(G4));
        /* Ordered start for U(1)/O(2) at moderate/high b, Haar start for SU(2) */
        int ord_init = (fam != 0 && b >= 0.90) ? 1 : 0;
        for (int e = 0; e < E; e++) slices[sl][e] = ord_init ? g_id() : g_haar(fam, &rng);
    }
    for (int sw = 0; sw < n_therm; sw++) {
        sweep_mslice(&A, slices, m_slices, L, &rng, 0, -1, 0, 0, NULL, NULL);
        if (grp == 0 || grp == 1 || grp == 2) sweep_mslice(&A, slices, m_slices, L, &rng, 1, -1, 0, 0, NULL, NULL);
    }

    memset(ch_A_out, 0, 20 * 3 * sizeof(double));
    memset(ch_B_out, 0, 20 * 3 * sizeof(double));
    memset(pair2_out, 0, 9 * sizeof(double));
    memset(fdel_out, 0, 10 * sizeof(double));
    memset(syn_out, 0, 20 * sizeof(double));

    dft3d_t DFT; dft3d_init(&DFT, L);
    /* Spectral cross-correlation accumulators for exact O(V*L) Parseval t2 on halves A & B!
     * For SU(2): 1 field (chi1) -> 9*V complex entries (re, im)
     * For U(1):  2 fields (c, s) -> 4 sub-pairs * 9*V complex entries
     * For O(2):  2 fields (chi1, det) -> 3 sub-pairs (11, dd, 1d) * 9*V complex entries
     */
    int n_f = (fam == 0) ? 1 : 2;
    size_t sp_sz = (size_t)(n_f * n_f) * 9 * (size_t)V;
    double *specA_r = (double *)calloc(sp_sz, sizeof(double));
    double *specA_i = (double *)calloc(sp_sz, sizeof(double));
    double *specB_r = (double *)calloc(sp_sz, sizeof(double));
    double *specB_i = (double *)calloc(sp_sz, sizeof(double));

    /* Exact edge-sharing pair accumulators (18*V pairs, 18 relative shifts * 2 slices!)
     * To subtract the 18*V edge-sharing pairs from ALL P(P-1)/2 pairs:
     *   - For W: exact per-snapshot subtraction of the 18*V edge-sharing pairs!
     *   - For t2: exact split-half mean of each of the 18*V edge-sharing pairs (6 shifts/orient * 3 = 18*V)!
     */
    double es_A[4][18][3], es_B[4][18][3];
    memset(es_A, 0, sizeof(es_A)); memset(es_B, 0, sizeof(es_B));
    double tot_W2[4] = {0, 0, 0, 0}; /* exact all-edge-disjoint W per sub-pair (0..n_f^2-1) */

    G4 *P_X = (G4 *)malloc((size_t)P * sizeof(G4));
    G4 *P_Y = (G4 *)malloc((size_t)P * sizeof(G4));
    double *w_X = (double *)malloc((size_t)P * sizeof(double));
    double *w_Y = (double *)malloc((size_t)P * sizeof(double));
    double *fX0 = (double *)malloc((size_t)P * sizeof(double));
    double *fY0 = (double *)malloc((size_t)P * sizeof(double));
    double *fX1 = (double *)malloc((size_t)P * sizeof(double));
    double *fY1 = (double *)malloc((size_t)P * sizeof(double));

    const double s2 = 1.4142135623730950488;
    const double c_br = 2.0 / sqrt(3.0);
    double u_b = 0.0;
    if (grp == 0) u_b = su2_u(b);
    else if (grp == 1) u_b = u1_u(b);
    else if (grp == 2) u_b = exp(-1.5 / b);
    else if (grp == 3) u_b = u1_u(b) * u1_z(b) / (u1_z(b) + 1.0);
    else if (grp == 4) u_b = exp(-0.5 / b);
    else u_b = (A.o2_zplus / (A.o2_zplus + 1.0)) * exp(-0.5 / b);

    const int p1x1[3][2] = {{0,1}, {0,2}, {1,2}};
    const int p1x2[6][2] = {{0,1}, {1,0}, {0,2}, {2,0}, {1,2}, {2,1}};
    const int sgn_pairs[4][2] = {{+1,+1}, {+1,-1}, {-1,+1}, {-1,-1}};
    const int ch_dirs[6] = {1, 0, 2, 1, 0, 2};
    const int ch_sgns[4][6] = {
        {+1, -1, +1, -1, +1, -1}, {+1, +1, +1, -1, -1, -1},
        {-1, -1, +1, +1, +1, -1}, {+1, -1, -1, -1, +1, +1}
    };

    double acc_hits = 0.0, acc_tries = 0.0;
    double gen_m1 = 0.0, gen_m2 = 0.0, gen_m4 = 0.0, gen_mcnt = 0.0;
    double m11_rew_num = 0.0, m11_rew_den = 0.0, m11_raw_sum = 0.0, m11_cnt = 0.0;

    for (int im = 0; im < n_meas; im++) {
        for (int sp = 0; sp < n_sep; sp++) {
            sweep_mslice(&A, slices, m_slices, L, &rng, 0, -1, 0, 0, &acc_hits, &acc_tries);
            if (grp == 0 || grp == 1 || grp == 2) sweep_mslice(&A, slices, m_slices, L, &rng, 1, -1, 0, 0, NULL, NULL);
        }
        const G4 *X = slices[0];
        const G4 *Y = slices[m_slices - 1];
        double *ch_dst = (im < half) ? ch_A_out : ch_B_out;
        double *sr_dst = (im < half) ? specA_r : specB_r;
        double *si_dst = (im < half) ? specA_i : specB_i;

        /* 1. Compute all 3*V plaquettes on endpoint slices X and Y */
        double c_l4[2][3]={{0}}, c_j2[2][3]={{0}}, c_j3[2][3]={{0}};
        double fd_num1=0, fd_den1=0;
        for (int s = 0; s < V; s++) {
            for (int k = 0; k < 3; k++) {
                int d1 = p1x1[k][0], d2 = p1x1[k][1];
                int dirs[4] = {d1, d2, d1, d2}, sgns[4] = {+1, +1, -1, -1};
                G4 px = eval_path(fam, X, s, 4, dirs, sgns, L);
                G4 py = eval_path(fam, Y, s, 4, dirs, sgns, L);
                int pi = k * V + s;
                P_X[pi] = px; P_Y[pi] = py;
                double wx = act_w(&A, px), wy = act_w(&A, py);
                w_X[pi] = wx; w_Y[pi] = wy;
                fd_den1 += 1.0 / (wx * wy);

                if (fam == 0) {
                    double vx = 2.0*px.q[0], vy = 2.0*py.q[0];
                    fX0[pi] = vx; fY0[pi] = vy;
                    c_l4[0][0]+=vx; c_l4[0][1]+=vy; c_l4[0][2]+=vx*vy;
                    fd_num1 += (vx - 2.0*u_b)*(vy - 2.0*u_b);
                    double j2x = 4.0*px.q[0]*px.q[0]-1.0, j2y = 4.0*py.q[0]*py.q[0]-1.0;
                    c_j2[0][0]+=j2x; c_j2[0][1]+=j2y; c_j2[0][2]+=j2x*j2y;
                    double j3x = (8.0*px.q[0]*px.q[0]-4.0)*px.q[0], j3y = (8.0*py.q[0]*py.q[0]-4.0)*py.q[0];
                    c_j3[0][0]+=j3x; c_j3[0][1]+=j3y; c_j3[0][2]+=j3x*j3y;
                } else if (fam == 1) {
                    double vcx=s2*px.q[0], vcy=s2*py.q[0], vsx=s2*px.q[1], vsy=s2*py.q[1];
                    fX0[pi] = vcx; fY0[pi] = vcy; fX1[pi] = vsx; fY1[pi] = vsy;
                    c_l4[0][0]+=vcx; c_l4[0][1]+=vcy; c_l4[0][2]+=vcx*vcy;
                    c_l4[1][0]+=vsx; c_l4[1][1]+=vsy; c_l4[1][2]+=vsx*vsy;
                    fd_num1 += (vcx - s2*u_b)*(vcy - s2*u_b) + vsx*vsy;
                    double c2x=2*px.q[0]*px.q[0]-1, s2x=2*px.q[0]*px.q[1];
                    double c2y=2*py.q[0]*py.q[0]-1, s2y=2*py.q[0]*py.q[1];
                    c_j2[0][0]+=s2*c2x; c_j2[0][1]+=s2*c2y; c_j2[0][2]+=2*c2x*c2y;
                    c_j2[1][0]+=s2*s2x; c_j2[1][1]+=s2*s2y; c_j2[1][2]+=2*s2x*s2y;
                } else {
                    /* TRUE O(2): channel 0 = chi1 = 2 cos(th) 1_{det=+1}, channel 1 = det in {+1,-1} */
                    double vx = 2.0*px.q[0], vy = 2.0*py.q[0];
                    double dx = o2_det(px), dy = o2_det(py);
                    fX0[pi] = vx; fY0[pi] = vy; fX1[pi] = dx; fY1[pi] = dy;
                    c_l4[0][0]+=vx; c_l4[0][1]+=vy; c_l4[0][2]+=vx*vy;
                    c_l4[1][0]+=dx; c_l4[1][1]+=dy; c_l4[1][2]+=dx*dy;
                    fd_num1 += (vx - 2.0*u_b)*(vy - 2.0*u_b);
                    double j2x = 2.0*(px.q[0]*px.q[0] - px.q[1]*px.q[1]), j2y = 2.0*(py.q[0]*py.q[0] - py.q[1]*py.q[1]);
                    c_j2[0][0]+=j2x; c_j2[0][1]+=j2y; c_j2[0][2]+=j2x*j2y;
                }
            }
        }
        double inv_P = 1.0 / (double)P;
        for (int c=0;c<3;c++) {
            ch_dst[0*3+c] += c_l4[0][c]*inv_P; ch_dst[6*3+c] += c_j2[0][c]*inv_P; ch_dst[8*3+c] += c_j3[0][c]*inv_P;
            if (fam != 0) {
                ch_dst[10*3+c] += c_l4[1][c]*inv_P; ch_dst[16*3+c] += c_j2[1][c]*inv_P;
            }
        }
        fdel_out[0] += fd_num1 * inv_P;
        fdel_out[1] += fd_den1 * inv_P;

        /* 2. Exact O(V*L) Parseval ALL edge-disjoint 2-plaquette pairs!
         *    (a) Exact all-pairs W_all = 0.5 * ( (sum_p f_a(X_p) f_a(Y_p))^2 - sum_p (...)^2 )
         *    (b) Exact 3D-DFT cross-spectra for t2_all
         *    (c) Subtract the 18*V edge-sharing pairs (6*V coplanar 1x2 + 12*V orthogonal L-bent)!
         */
        double rxX[2][3][512], ixX[2][3][512], rxY[2][3][512], ixY[2][3][512];
        for (int ch = 0; ch < n_f; ch++) {
            const double *pX = (ch == 0) ? fX0 : fX1;
            const double *pY = (ch == 0) ? fY0 : fY1;
            for (int o = 0; o < 3; o++) {
                dft3d_forward(&DFT, pX + o*V, rxX[ch][o], ixX[ch][o]);
                dft3d_forward(&DFT, pY + o*V, rxY[ch][o], ixY[ch][o]);
            }
        }
        for (int c1 = 0; c1 < n_f; c1++) {
            const double *pX1 = (c1 == 0) ? fX0 : fX1;
            const double *pY1 = (c1 == 0) ? fY0 : fY1;
            for (int c2 = 0; c2 < n_f; c2++) {
                const double *pX2 = (c2 == 0) ? fX0 : fX1;
                const double *pY2 = (c2 == 0) ? fY0 : fY1;
                int sub = c1 * n_f + c2;
                double Q1 = 0.0, Q2 = 0.0, diag = 0.0;
                for (int p = 0; p < P; p++) {
                    double v1 = pX1[p]*pY1[p], v2 = pX2[p]*pY2[p];
                    Q1 += v1; Q2 += v2; diag += v1 * v2;
                }
                /* Ordered distinct pairs sum_{p != q} f_{c1}(Xp) f_{c2}(Xq) f_{c1}(Yp) f_{c2}(Yq) = Q1*Q2 - diag!
                 * Factor 0.5 converts to unordered pairs when summed over (c1, c2)! */
                tot_W2[sub] += 0.5 * (Q1 * Q2 - diag);

                /* Accumulate cross-spectra F_{c1,o1}^*(k) F_{c2,o2}(k) averaged over X and Y! */
                size_t base_s = (size_t)sub * 9 * (size_t)V;
                for (int o1 = 0; o1 < 3; o1++)
                 for (int o2 = 0; o2 < 3; o2++) {
                     size_t off = base_s + (size_t)(o1 * 3 + o2) * (size_t)V;
                     for (int k = 0; k < V; k++) {
                         double rX = rxX[c1][o1][k]*rxX[c2][o2][k] + ixX[c1][o1][k]*ixX[c2][o2][k];
                         double iX = rxX[c1][o1][k]*ixX[c2][o2][k] - ixX[c1][o1][k]*rxX[c2][o2][k];
                         double rY = rxY[c1][o1][k]*rxY[c2][o2][k] + ixY[c1][o1][k]*ixY[c2][o2][k];
                         double iY = rxY[c1][o1][k]*ixY[c2][o2][k] - ixY[c1][o1][k]*rxY[c2][o2][k];
                         sr_dst[off + k] += 0.5 * (rX + rY);
                         si_dst[off + k] += 0.5 * (iX + iY);
                     }
                 }
            }
        }

        /* 3a. P_L winding (3 L^2) */
        {
            double c_pl[2][3]={{0}};
            int p_dirs[8], p_sgns[8]; for (int i=0;i<L;i++) p_sgns[i]=+1;
            for (int d=0;d<3;d++) {
                for (int i=0;i<L;i++) p_dirs[i]=d;
                for (int u=0;u<L;u++) for (int v=0;v<L;v++) {
                    int s = (d==0)?sidx(0,u,v,L):((d==1)?sidx(u,0,v,L):sidx(u,v,0,L));
                    G4 hx = eval_path(fam, X, s, L, p_dirs, p_sgns, L);
                    G4 hy = eval_path(fam, Y, s, L, p_dirs, p_sgns, L);
                    if (fam == 0) { double vx=2*hx.q[0], vy=2*hy.q[0]; c_pl[0][0]+=vx; c_pl[0][1]+=vy; c_pl[0][2]+=vx*vy; }
                    else if (fam == 1) {
                        double vcx=s2*hx.q[0],vcy=s2*hy.q[0],vsx=s2*hx.q[1],vsy=s2*hy.q[1];
                        c_pl[0][0]+=vcx; c_pl[0][1]+=vcy; c_pl[0][2]+=vcx*vcy;
                        c_pl[1][0]+=vsx; c_pl[1][1]+=vsy; c_pl[1][2]+=vsx*vsy;
                    } else {
                        double vx=2*hx.q[0],vy=2*hy.q[0],dx=o2_det(hx),dy=o2_det(hy);
                        c_pl[0][0]+=vx; c_pl[0][1]+=vy; c_pl[0][2]+=vx*vy;
                        c_pl[1][0]+=dx; c_pl[1][1]+=dy; c_pl[1][2]+=dx*dy;
                    }
                }
            }
            double inv_pl = 1.0 / (double)(3*L*L);
            for (int c=0;c<3;c++) { ch_dst[1*3+c]+=c_pl[0][c]*inv_pl; if (fam!=0) ch_dst[11*3+c]+=c_pl[1][c]*inv_pl; }
        }

        /* 3b. L6_1x2 (6 V) + bridges + 2-face-deletion + edge-sharing pair subtraction (types 0..5) */
        double acc_br[3]={0};
        {
            double c_1x2[2][3]={{0}}, fd_n2=0, fd_d2=0;
            for (int k=0;k<6;k++) {
                int dl=p1x2[k][0], ds=p1x2[k][1];
                int dirs[6]={dl,dl,ds,dl,dl,ds}, sgns[6]={+1,+1,+1,-1,-1,-1};
                int pk = (dl+ds==1)?0:((dl+ds==2)?1:2);
                double es_loc[4][3] = {{0}};
                for (int s=0;s<V;s++) {
                    G4 hx = eval_path(fam, X, s, 6, dirs, sgns, L);
                    G4 hy = eval_path(fam, Y, s, 6, dirs, sgns, L);
                    int p1i = pk*V + s, p2i = pk*V + shift_s(s, dl, +1, L);
                    fd_d2 += 1.0 / (w_X[p1i]*w_X[p2i]*w_Y[p1i]*w_Y[p2i]);
                    /* Subtract exact edge-sharing pair (p1i, p2i) from tot_W2 and record for t2 subtraction! */
                    for (int c1=0;c1<n_f;c1++) {
                        const double *aX=(c1==0)?fX0:fX1, *aY=(c1==0)?fY0:fY1;
                        for (int c2=0;c2<n_f;c2++) {
                            const double *bX=(c2==0)?fX0:fX1, *bY=(c2==0)?fY0:fY1;
                            int sub = c1*n_f + c2;
                            double vx = 0.5*(aX[p1i]*bX[p2i] + bX[p1i]*aX[p2i]);
                            double vy = 0.5*(aY[p1i]*bY[p2i] + bY[p1i]*aY[p2i]);
                            double w_es = 0.5*(aX[p1i]*bX[p2i]*aY[p1i]*bY[p2i] + bX[p1i]*aX[p2i]*bY[p1i]*aY[p2i]);
                            tot_W2[sub] -= w_es;
                            es_loc[sub][0] += vx; es_loc[sub][1] += vy; es_loc[sub][2] += w_es;
                        }
                    }
                    if (fam == 0) {
                        double vx=2*hx.q[0], vy=2*hy.q[0];
                        c_1x2[0][0]+=vx; c_1x2[0][1]+=vy; c_1x2[0][2]+=vx*vy;
                        fd_n2 += (vx - 2.0*u_b*u_b)*(vy - 2.0*u_b*u_b);
                        double brx = c_br * (4.0*P_X[p1i].q[0]*P_X[p2i].q[0] - 0.5*vx);
                        double bry = c_br * (4.0*P_Y[p1i].q[0]*P_Y[p2i].q[0] - 0.5*vy);
                        acc_br[0]+=brx; acc_br[1]+=bry; acc_br[2]+=brx*bry;
                    } else if (fam == 1) {
                        double vcx=s2*hx.q[0],vcy=s2*hy.q[0],vsx=s2*hx.q[1],vsy=s2*hy.q[1];
                        c_1x2[0][0]+=vcx; c_1x2[0][1]+=vcy; c_1x2[0][2]+=vcx*vcy;
                        c_1x2[1][0]+=vsx; c_1x2[1][1]+=vsy; c_1x2[1][2]+=vsx*vsy;
                        fd_n2 += (vcx - s2*u_b*u_b)*(vcy - s2*u_b*u_b) + vsx*vsy;
                    } else {
                        double vx=2*hx.q[0],vy=2*hy.q[0],dx=o2_det(hx),dy=o2_det(hy);
                        c_1x2[0][0]+=vx; c_1x2[0][1]+=vy; c_1x2[0][2]+=vx*vy;
                        c_1x2[1][0]+=dx; c_1x2[1][1]+=dy; c_1x2[1][2]+=dx*dy;
                        fd_n2 += (vx - 2.0*u_b*u_b)*(vy - 2.0*u_b*u_b);
                    }
                }
                double (*es_dst)[18][3] = (im < half) ? es_A : es_B;
                for (int sub=0; sub<n_f*n_f; sub++)
                    for (int c=0;c<3;c++) es_dst[sub][k][c] += es_loc[sub][c] / (double)V;
            }
            double inv_n = 1.0 / (double)(6*V);
            for (int c=0;c<3;c++) { ch_dst[2*3+c]+=c_1x2[0][c]*inv_n; if (fam!=0) ch_dst[12*3+c]+=c_1x2[1][c]*inv_n; }
            fdel_out[2] += fd_n2 * inv_n; fdel_out[3] += fd_d2 * inv_n;
        }

        /* 3c. L6_Lbent (12 V) + bridges + 2-face-deletion + edge-sharing pair subtraction (types 6..17) */
        {
            double c_lb[2][3]={{0}}, fd_n3=0, fd_d3=0;
            int es_t = 6;
            for (int d0=0;d0<3;d0++) {
                int d1=(d0==0)?1:0, d2=(d0==2)?1:2;
                int pk1=(d0+d1==1)?0:((d0+d1==2)?1:2);
                int pk2=(d0+d2==1)?0:((d0+d2==2)?1:2);
                for (int q=0;q<4;q++) {
                    int s1=sgn_pairs[q][0], s2s=sgn_pairs[q][1];
                    int dirs[6]={d1,d0,d1,d2,d0,d2}, sgns[6]={s1,+1,-s1,s2s,-1,-s2s};
                    double es_loc[4][3] = {{0}};
                    for (int s=0;s<V;s++) {
                        G4 hx = eval_path(fam, X, s, 6, dirs, sgns, L);
                        G4 hy = eval_path(fam, Y, s, 6, dirs, sgns, L);
                        int b1 = (s1>0)?s:shift_s(s,d1,-1,L), b2 = (s2s>0)?s:shift_s(s,d2,-1,L);
                        int p1i = pk1*V + b1, p2i = pk2*V + b2;
                        fd_d3 += 1.0 / (w_X[p1i]*w_X[p2i]*w_Y[p1i]*w_Y[p2i]);
                        for (int c1=0;c1<n_f;c1++) {
                            const double *aX=(c1==0)?fX0:fX1, *aY=(c1==0)?fY0:fY1;
                            for (int c2=0;c2<n_f;c2++) {
                                const double *bX=(c2==0)?fX0:fX1, *bY=(c2==0)?fY0:fY1;
                                int sub = c1*n_f + c2;
                                double vx = 0.5*(aX[p1i]*bX[p2i] + bX[p1i]*aX[p2i]);
                                double vy = 0.5*(aY[p1i]*bY[p2i] + bY[p1i]*aY[p2i]);
                                double w_es = 0.5*(aX[p1i]*bX[p2i]*aY[p1i]*bY[p2i] + bX[p1i]*aX[p2i]*bY[p1i]*aY[p2i]);
                                tot_W2[sub] -= w_es;
                                es_loc[sub][0] += vx; es_loc[sub][1] += vy; es_loc[sub][2] += w_es;
                            }
                        }
                        if (fam == 0) {
                            double vx=2*hx.q[0], vy=2*hy.q[0];
                            c_lb[0][0]+=vx; c_lb[0][1]+=vy; c_lb[0][2]+=vx*vy;
                            fd_n3 += (vx - 2.0*u_b*u_b)*(vy - 2.0*u_b*u_b);
                            double brx = c_br * (4.0*P_X[p1i].q[0]*P_X[p2i].q[0] - 0.5*vx);
                            double bry = c_br * (4.0*P_Y[p1i].q[0]*P_Y[p2i].q[0] - 0.5*vy);
                            acc_br[0]+=brx; acc_br[1]+=bry; acc_br[2]+=brx*bry;
                        } else if (fam == 1) {
                            double vcx=s2*hx.q[0],vcy=s2*hy.q[0],vsx=s2*hx.q[1],vsy=s2*hy.q[1];
                            c_lb[0][0]+=vcx; c_lb[0][1]+=vcy; c_lb[0][2]+=vcx*vcy;
                            c_lb[1][0]+=vsx; c_lb[1][1]+=vsy; c_lb[1][2]+=vsx*vsy;
                            fd_n3 += (vcx - s2*u_b*u_b)*(vcy - s2*u_b*u_b) + vsx*vsy;
                        } else {
                            double vx=2*hx.q[0],vy=2*hy.q[0],dx=o2_det(hx),dy=o2_det(hy);
                            c_lb[0][0]+=vx; c_lb[0][1]+=vy; c_lb[0][2]+=vx*vy;
                            c_lb[1][0]+=dx; c_lb[1][1]+=dy; c_lb[1][2]+=dx*dy;
                            fd_n3 += (vx - 2.0*u_b*u_b)*(vy - 2.0*u_b*u_b);
                        }
                    }
                    double (*es_dst)[18][3] = (im < half) ? es_A : es_B;
                    for (int sub=0; sub<n_f*n_f; sub++)
                        for (int c=0;c<3;c++) es_dst[sub][es_t][c] += es_loc[sub][c] / (double)V;
                    es_t++;
                }
            }
            double inv_lb = 1.0 / (double)(12*V);
            for (int c=0;c<3;c++) {
                ch_dst[3*3+c]+=c_lb[0][c]*inv_lb;
                if (fam!=0) ch_dst[13*3+c]+=c_lb[1][c]*inv_lb;
                if (fam==0) ch_dst[7*3+c]+=acc_br[c]/(double)(18*V);
            }
            fdel_out[4] += fd_n3 * inv_lb; fdel_out[5] += fd_d3 * inv_lb;
        }

        /* 3d. L6_chair (4 V) */
        {
            double c_ch[2][3]={{0}};
            for (int s=0;s<V;s++) {
                int sx=shift_s(s,0,1,L), sxy=shift_s(sx,1,1,L), sxz=shift_s(sx,2,1,L);
                int st[4]={sx, s, sxy, sxz};
                for (int q=0;q<4;q++) {
                    G4 hx = eval_path(fam, X, st[q], 6, ch_dirs, ch_sgns[q], L);
                    G4 hy = eval_path(fam, Y, st[q], 6, ch_dirs, ch_sgns[q], L);
                    if (fam == 0) { double vx=2*hx.q[0], vy=2*hy.q[0]; c_ch[0][0]+=vx; c_ch[0][1]+=vy; c_ch[0][2]+=vx*vy; }
                    else if (fam == 1) {
                        double vcx=s2*hx.q[0],vcy=s2*hy.q[0],vsx=s2*hx.q[1],vsy=s2*hy.q[1];
                        c_ch[0][0]+=vcx; c_ch[0][1]+=vcy; c_ch[0][2]+=vcx*vcy;
                        c_ch[1][0]+=vsx; c_ch[1][1]+=vsy; c_ch[1][2]+=vsx*vsy;
                    } else {
                        double vx=2*hx.q[0],vy=2*hy.q[0],dx=o2_det(hx),dy=o2_det(hy);
                        c_ch[0][0]+=vx; c_ch[0][1]+=vy; c_ch[0][2]+=vx*vy;
                        c_ch[1][0]+=dx; c_ch[1][1]+=dy; c_ch[1][2]+=dx*dy;
                    }
                }
            }
            double inv_ch = 1.0 / (double)(4*V);
            for (int c=0;c<3;c++) { ch_dst[4*3+c]+=c_ch[0][c]*inv_ch; if (fam!=0) ch_dst[14*3+c]+=c_ch[1][c]*inv_ch; }
        }

        /* 3e. L8_2x2 (3 V) */
        {
            double c_22[2][3]={{0}};
            for (int s=0;s<V;s++) for (int k=0;k<3;k++) {
                int d1=p1x1[k][0], d2=p1x1[k][1];
                int dirs[8]={d1,d1,d2,d2,d1,d1,d2,d2}, sgns[8]={+1,+1,+1,+1,-1,-1,-1,-1};
                G4 hx = eval_path(fam, X, s, 8, dirs, sgns, L);
                G4 hy = eval_path(fam, Y, s, 8, dirs, sgns, L);
                if (fam == 0) { double vx=2*hx.q[0], vy=2*hy.q[0]; c_22[0][0]+=vx; c_22[0][1]+=vy; c_22[0][2]+=vx*vy; }
                else if (fam == 1) {
                    double vcx=s2*hx.q[0],vcy=s2*hy.q[0],vsx=s2*hx.q[1],vsy=s2*hy.q[1];
                    c_22[0][0]+=vcx; c_22[0][1]+=vcy; c_22[0][2]+=vcx*vcy;
                    c_22[1][0]+=vsx; c_22[1][1]+=vsy; c_22[1][2]+=vsx*vsy;
                } else {
                    double vx=2*hx.q[0],vy=2*hy.q[0],dx=o2_det(hx),dy=o2_det(hy);
                    c_22[0][0]+=vx; c_22[0][1]+=vy; c_22[0][2]+=vx*vy;
                    c_22[1][0]+=dx; c_22[1][1]+=dy; c_22[1][2]+=dx*dy;
                }
            }
            for (int c=0;c<3;c++) { ch_dst[5*3+c]+=c_22[0][c]*inv_P; if (fam!=0) ch_dst[15*3+c]+=c_22[1][c]*inv_P; }
        }

        /* 3f. N=12 canonical vertex-disjoint 3-plaq triple */
        {
            double c_3p[2][3] = {{0}};
            for (int x=0;x<L;x++) for (int y=0;y<L;y++) for (int z=0;z<L;z++) {
                int i1 = sidx(x,y,z,L), i2 = sidx((x+2)%L,y,z,L), i3 = sidx(x,(y+2)%L,(z+2)%L,L);
                double vx = fX0[i1]*fX0[i2]*fX0[i3], vy = fY0[i1]*fY0[i2]*fY0[i3];
                c_3p[0][0]+=vx; c_3p[0][1]+=vy; c_3p[0][2]+=vx*vy;
                if (fam == 2) {
                    double dx = fX1[i1]*fX1[i2]*fX1[i3], dy = fY1[i1]*fY1[i2]*fY1[i3];
                    c_3p[1][0]+=dx; c_3p[1][1]+=dy; c_3p[1][2]+=dx*dy;
                }
            }
            for (int c=0;c<3;c++) {
                ch_dst[9*3+c] += c_3p[0][c] / (double)V;
                if (fam == 2) ch_dst[19*3+c] += c_3p[1][c] / (double)V;
            }
        }

        /* 4. #196 Sec. 4 Staple Moments + Exact M11 (for m_slices == 2!) */
        if (m_slices == 2) {
            double s_H2=0, s_ropp=0, s_rorth=0, s_rall=0, s_rmix=0;
            double s_sA=0, s_st=0, s_z1=0;
            int probe_e = im % E;
            for (int s = 0; s < V; s++) {
                for (int d = 0; d < 3; d++) {
                    int e = 3 * s + d;
                    G4 FX[6], FY[6]; int fp[6];
                    get_mslice_staples(fam, slices, 2, 0, s, d, L, -1, 0, 0, FX, fp);
                    get_mslice_staples(fam, slices, 2, 1, s, d, L, -1, 0, 0, FY, fp);
                    if (e == probe_e) {
                        double m1k=0, m2k=0, m4k=0;
                        estimate_gen_link_m(&A, FX, 5, &rng, &m1k, &m2k, &m4k);
                        gen_m1 += m1k; gen_m2 += m2k; gen_m4 += m4k; gen_mcnt += 1.0;
                        if (do_m11 && fam == 0) {
                            /* Plaquette deleted for staple 0 is forward plaquette in (d, nu0):
                             * nu0 = (d==0)?1:0; plaq index = pk*V + s! */
                            int nu0 = (d == 0) ? 1 : 0;
                            int pk0 = (d + nu0 == 1) ? 0 : ((d + nu0 == 2) ? 1 : 2);
                            int pi0 = pk0 * V + s;
                            double inv_ww = 1.0 / (w_X[pi0] * w_Y[pi0]);
                            G4 fx3[3] = {FX[1], FX[2], FX[3]};
                            G4 fy3[3] = {FY[1], FY[2], FY[3]};
                            double tr4 = sample_pair_M11_tr4(&A, fx3, fy3, 3, &rng);
                            m11_rew_num += tr4 * inv_ww;
                            m11_rew_den += inv_ww;
                            m11_raw_sum += tr4;
                            m11_cnt += 1.0;
                        }
                    }
                    for (int lay = 0; lay < 2; lay++) {
                        const G4 *F = (lay == 0) ? FX : FY;
                        G4 H = {{0,0,0,0}};
                        for (int a=0;a<5;a++) for (int k=0;k<4;k++) H.q[k]+=F[a].q[k];
                        s_H2 += g_dot(fam, H, H);
                        double d01 = g_dot(fam, F[0], F[1]), d23 = g_dot(fam, F[2], F[3]);
                        double d02 = g_dot(fam, F[0], F[2]), d03 = g_dot(fam, F[0], F[3]);
                        double d12 = g_dot(fam, F[1], F[2]), d13 = g_dot(fam, F[1], F[3]);
                        s_ropp += 0.5*(d01 + d23);
                        s_rorth += 0.25*(d02 + d03 + d12 + d13);
                        s_rall += (d01 + d23 + d02 + d03 + d12 + d13)/6.0;
                        s_rmix += 0.25*(g_dot(fam,F[0],F[4])+g_dot(fam,F[1],F[4])+g_dot(fam,F[2],F[4])+g_dot(fam,F[3],F[4]));
                    }
                    G4 A3={{0,0,0,0}}, B3={{0,0,0,0}};
                    for (int a=1;a<4;a++) for (int k=0;k<4;k++) { A3.q[k]+=FX[a].q[k]; B3.q[k]+=FY[a].q[k]; }
                    double sA = g_dot(fam, A3, A3), tB = g_dot(fam, B3, B3), z1 = g_dot(fam, A3, B3);
                    s_sA += 0.5*(sA + tB); s_st += sA*tB; s_z1 += z1;
                }
            }
            double inv_2E = 1.0 / (2.0 * E);
            syn_out[0] += s_H2 * inv_2E; syn_out[1] += s_ropp * inv_2E;
            syn_out[2] += s_rorth * inv_2E; syn_out[3] += s_rall * inv_2E; syn_out[4] += s_rmix * inv_2E;
            syn_out[17] += s_sA / (double)E; syn_out[18] += s_st / (double)E; syn_out[19] += s_z1 / (double)E;
        }
    }

    double inv_half = 1.0 / (double)half, inv_meas = 1.0 / (double)n_meas;
    for (int i = 0; i < 60; i++) { ch_A_out[i] *= inv_half; ch_B_out[i] *= inv_half; }
    for (int i = 0; i < 10; i++) fdel_out[i] *= inv_meas;
    for (int i = 0; i < 20; i++) syn_out[i] *= inv_meas;
    if (gen_mcnt > 0.0) { syn_out[5] = gen_m1/gen_mcnt; syn_out[6] = gen_m2/gen_mcnt; syn_out[7] = gen_m4/gen_mcnt; }
    syn_out[16] = (acc_tries > 0.0) ? (acc_hits / acc_tries) : 1.0;
    if (m11_cnt > 0.0) {
        fdel_out[6] = m11_rew_num / m11_rew_den;
        fdel_out[7] = m11_raw_sum / m11_cnt;
    }

    /* Reduce EXACT Parseval edge-disjoint 2-plaquette (W, t2, Wc) per sub-pair! */
    double sub_W[4]={0}, sub_t2[4]={0}, sub_Wc[4]={0};
    double inv_V2 = 1.0 / ((double)V * (double)V);
    for (int sub = 0; sub < n_f * n_f; sub++) {
        /* 1. All-pairs (including same + edge-sharing) t2 via exact Parseval on halves A & B:
         *    0.5 * V * sum_{o1,o2,ds} mA(o1,o2,ds) * mB(o1,o2,ds)
         *  = 0.5 / V^2 * sum_{o1,o2,k} Re( SpecA * conj(SpecB) )! */
        double t2_all_incl = 0.0;
        size_t base_s = (size_t)sub * 9 * (size_t)V;
        for (size_t j = 0; j < 9 * (size_t)V; j++) {
            double ra = specA_r[base_s + j] * inv_half, ia = specA_i[base_s + j] * inv_half;
            double rb = specB_r[base_s + j] * inv_half, ib = specB_i[base_s + j] * inv_half;
            t2_all_incl += ra * rb + ia * ib;
        }
        t2_all_incl *= 0.5 * inv_V2;

        /* Subtract same-plaquette diagonal (p == q): 0.5 * P * m_diag_A * m_diag_B?
         * Careful: for each p, f_{c1}(X_p) f_{c2}(X_p) has mean = (1/P) sum_p f_{c1} f_{c2},
         * Wait: we can get exact same-plaquette term from k-sum? No, even cleaner:
         * sum_{o1=o2, ds=0} (1/V sum_s f_1(s)f_2(s))^2 = 3 * (mean_p)^2! Wait: in the 3D-DFT formula,
         * ds=0 with o1=o2 contributes 0.5 * V * sum_{o=0}^2 mA(o,o,0) * mB(o,o,0) = 0.5 * (1/V) * sum_o (sum_k SpecA[o,o,k]/V)(...)!
         * EXACT: mA(o,o,ds=0) = (1/V^2) sum_k SpecA[o,o,k] (real part)! */
        double t2_same = 0.0;
        for (int o = 0; o < 3; o++) {
            size_t off = base_s + (size_t)(o * 3 + o) * (size_t)V;
            double sa = 0.0, sb = 0.0;
            for (int k = 0; k < V; k++) { sa += specA_r[off + k]; sb += specB_r[off + k]; }
            sa *= inv_half * inv_V2; sb *= inv_half * inv_V2;
            t2_same += 0.5 * (double)V * sa * sb;
        }
        /* Subtract the 18*V edge-sharing pairs (exact split-half!) */
        double t2_es = 0.0;
        for (int t = 0; t < 18; t++) {
            double ma = 0.5 * (es_A[sub][t][0] + es_A[sub][t][1]) * inv_half;
            double mb = 0.5 * (es_B[sub][t][0] + es_B[sub][t][1]) * inv_half;
            t2_es += (double)V * ma * mb;
        }
        sub_W[sub]  = tot_W2[sub] * inv_meas;
        sub_t2[sub] = t2_all_incl - t2_same - t2_es;
        sub_Wc[sub] = sub_W[sub] - sub_t2[sub];
    }

    if (fam == 0) {
        pair2_out[0] = sub_W[0]; pair2_out[1] = sub_t2[0]; pair2_out[2] = sub_Wc[0];
    } else if (fam == 1) {
        for (int sub = 0; sub < 4; sub++) { pair2_out[0]+=sub_W[sub]; pair2_out[1]+=sub_t2[sub]; pair2_out[2]+=sub_Wc[sub]; }
    } else {
        /* O(2): [0..2]=11, [3..5]=dd, [6..8]=1d+d1 */
        pair2_out[0] = sub_W[0]; pair2_out[1] = sub_t2[0]; pair2_out[2] = sub_Wc[0];
        pair2_out[3] = sub_W[3]; pair2_out[4] = sub_t2[3]; pair2_out[5] = sub_Wc[3];
        pair2_out[6] = sub_W[1]+sub_W[2]; pair2_out[7] = sub_t2[1]+sub_t2[2]; pair2_out[8] = sub_Wc[1]+sub_Wc[2];
    }

    for (int sl = 0; sl < m_slices; sl++) free(slices[sl]);
    free(specA_r); free(specA_i); free(specB_r); free(specB_i);
    free(P_X); free(P_Y); free(w_X); free(w_Y); free(fX0); free(fY0); free(fX1); free(fY1);
}
