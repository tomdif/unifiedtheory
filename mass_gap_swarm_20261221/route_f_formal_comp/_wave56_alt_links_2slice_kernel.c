/*
 * _wave56_alt_links_2slice_kernel.c
 *
 * Wave 56 Experiment 1: Exact 2-Slice Open Law P(X, Y) = D(X, Y) mu^{x2} / Z_2
 * on L^3 (L in {4, 5, 6}) in temporal gauge U_t = I (OpenAI #195 WILSON_ALTERNATING_LINKS.md).
 *
 * Measures:
 *   1. Exact #195 alternating-class local field |H_i|, E[|H_i|^2] (vs Y),
 *      E[m_i], E[m_i^2] (vs v^2), E[m_i^5]^{1/5} (vs Q_5), AND multi-link products:
 *      - Full 4-link plaquette prod_{e in p} m_{e,X} vs (E m)^4 and Q_5^4
 *      - Exact #195 alternating-class A-subset prod_{i in p cap A} m_i (LHS of #195 Eq. 7!)
 *      - Full 6-link loop (1x2, L-bent) prod_{e in gamma} m_{e,X} and A-subset prod_{i in gamma cap A} m_i
 *   2. Exact uncentered W_k = d_k E_P[Psi_k(X) Psi_k(Y)], vacuum term t_{2,k} = d_k (E_P Psi_k)^2,
 *      and exact centered W_k^{cent} = d_k Cov_P(Psi_k(X), Psi_k(Y)) across ALL low-degree shells
 *      (L4, L6_1x2, L6_Lbent, L6_chair, L8_2x2, P_L, j2_adj, j3_spin32) with zero-bias split-half!
 *
 * Supports grp=0 (SU(2)), grp=1 (KT-1 U(1)), grp=2 (KT-2 TRUE O(2), Pin(2)-free).
 * Site indexing: s = x + L*(y + L*z), edge = 3*s + d (matches OpenAI #195 verbatim!).
 * Strictly inside mass_gap_swarm_20261221/route_f_formal_comp/.
 */

#include <math.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

/* Exact OpenAI #195 LEFT and RIGHT link sets on 5^3 (78 links each) */
static const int OPENAI_L5_LEFT[78] = {
    5,15,21,24,27,32,33,41,50,51,54,57,62,67,71,73,80,81,84,87,92,93,101,110,112,
    118,127,133,137,146,155,157,163,167,172,176,178,185,195,198,201,204,207,212,217,
    221,223,230,231,234,237,242,243,251,260,261,264,267,272,277,281,283,302,307,311,
    313,322,328,332,337,341,343,350,360,363,366,369,372
};
static const int OPENAI_L5_RIGHT[78] = {
    1,8,10,14,20,36,39,42,45,53,59,65,66,69,72,83,89,95,96,99,102,105,108,115,121,
    128,130,134,136,145,151,158,160,164,166,170,175,181,188,194,200,210,213,216,219,
    222,245,246,249,252,255,263,269,275,276,279,282,289,293,295,299,300,303,306,309,
    312,316,323,325,329,331,335,340,346,353,355,359,365
};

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
    if (grp == 2) { g.q[0]=1.0; g.q[1]=0.0; g.q[2]=1.0; g.q[3]=0.0; }
    else { g.q[0]=1.0; g.q[1]=0.0; g.q[2]=0.0; g.q[3]=0.0; }
    return g;
}

static inline G4 g_inv(int grp, G4 a) {
    G4 r;
    if (grp == 0) {
        r.q[0]=a.q[0]; r.q[1]=-a.q[1]; r.q[2]=-a.q[2]; r.q[3]=-a.q[3];
    } else if (grp == 2) {
        r.q[0]=a.q[0]; r.q[1]=-a.q[2]*a.q[1]; r.q[2]=a.q[2]; r.q[3]=0.0;
    } else {
        r.q[0]=a.q[0]; r.q[1]=-a.q[1]; r.q[2]=0.0; r.q[3]=0.0;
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
        r.q[2] = 0.0; r.q[3] = 0.0;
    }
    return r;
}

static inline G4 g_norm(int grp, G4 a) {
    G4 r = a;
    if (grp == 0) {
        double n = sqrt(a.q[0]*a.q[0] + a.q[1]*a.q[1] + a.q[2]*a.q[2] + a.q[3]*a.q[3]);
        if (n > 1e-15) { double inv = 1.0/n; for (int k=0;k<4;k++) r.q[k]*=inv; }
        else r = g_id(0);
    } else if (grp == 2) {
        double n = sqrt(a.q[0]*a.q[0] + a.q[1]*a.q[1]);
        if (n > 1e-15) { r.q[0]/=n; r.q[1]/=n; } else { r.q[0]=1.0; r.q[1]=0.0; }
        r.q[2] = (a.q[2] >= 0.0) ? 1.0 : -1.0; r.q[3] = 0.0;
    } else {
        double n = sqrt(a.q[0]*a.q[0] + a.q[1]*a.q[1]);
        if (n > 1e-15) { r.q[0]/=n; r.q[1]/=n; } else { r.q[0]=1.0; r.q[1]=0.0; }
        r.q[2] = 0.0; r.q[3] = 0.0;
    }
    return r;
}

static inline G4 g_haar(int grp, rng_t *rng) {
    G4 r;
    if (grp == 0) {
        double a=rng_norm(rng), b=rng_norm(rng), c=rng_norm(rng), d=rng_norm(rng);
        double inv = 1.0 / sqrt(a*a + b*b + c*c + d*d + 1e-30);
        r.q[0]=a*inv; r.q[1]=b*inv; r.q[2]=c*inv; r.q[3]=d*inv;
    } else if (grp == 2) {
        double t = 2.0 * M_PI * rng_u01(rng);
        r.q[0]=cos(t); r.q[1]=sin(t);
        r.q[2] = (rng_u64(rng) & 1ULL) ? 1.0 : -1.0;
        r.q[3] = 0.0;
    } else {
        double t = 2.0 * M_PI * rng_u01(rng);
        r.q[0]=cos(t); r.q[1]=sin(t); r.q[2]=0.0; r.q[3]=0.0;
    }
    return r;
}

/* Exact Bessel I_0, I_1, I_2 for t in [0, 15] via power series (1e-16 accurate) */
static void bessel_i012(double t, double *i0_out, double *i1_out, double *i2_out) {
    double th2 = 0.25 * t * t;
    double s0 = 1.0, t0 = 1.0;
    double s1 = 0.5 * t, t1 = 0.5 * t;
    double s2 = 0.125 * t * t, t2 = 0.125 * t * t;
    for (int k = 1; k <= 32; k++) {
        double dk = (double)k;
        t0 *= th2 / (dk * dk);
        t1 *= th2 / (dk * (dk + 1.0));
        t2 *= th2 / (dk * (dk + 2.0));
        s0 += t0; s1 += t1; s2 += t2;
        if (t0 < 1e-17 * s0) break;
    }
    *i0_out = s0; *i1_out = s1; *i2_out = s2;
}

static inline double su2_u(double t) {
    if (t < 1e-8) return 0.25 * t;
    double i0, i1, i2;
    bessel_i012(t, &i0, &i1, &i2);
    return i2 / i1;
}

static inline double u1_u(double t) {
    if (t < 1e-8) return 0.5 * t;
    double i0, i1, i2;
    bessel_i012(t, &i0, &i1, &i2);
    return i1 / i0;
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

/* OpenAI #195 site indexing: s = x + L*(y + L*z), edge = 3*s + d */
static inline int sidx(int x, int y, int z, int L) {
    return x + L * (y + L * z);
}

static inline int shift_s(int s, int d, int step, int L) {
    int x = s % L;
    int y = (s / L) % L;
    int z = s / (L * L);
    if (d == 0) x = (x + step + 10 * L) % L;
    else if (d == 1) y = (y + step + 10 * L) % L;
    else z = (z + step + 10 * L) % L;
    return sidx(x, y, z, L);
}

/* Build #195 alternating-class membership masks on L^3:
 *   in_I[e] = 1 iff e in I, in_J[e] = 1 iff e in J.
 *   Then A = I_X cup J_Y, C = J_X cup I_Y.
 */
static void build_alt_sets(int L, uint8_t *in_I, uint8_t *in_J) {
    int E = 3 * L * L * L;
    memset(in_I, 0, (size_t)E);
    memset(in_J, 0, (size_t)E);
    if (L % 2 == 0) {
        const int a[3] = {0, 2, 3};
        const int w[3][3] = {{0,1,2}, {1,0,3}, {2,3,0}};
        for (int z = 0; z < L; z++) {
            for (int y = 0; y < L; y++) {
                for (int x = 0; x < L; x++) {
                    int s = sidx(x, y, z, L);
                    for (int d = 0; d < 3; d++) {
                        int col = a[d];
                        if (x & 1) col ^= w[d][0];
                        if (y & 1) col ^= w[d][1];
                        if (z & 1) col ^= w[d][2];
                        if (col == 0) in_I[3 * s + d] = 1;
                        else if (col == 1) in_J[3 * s + d] = 1;
                    }
                }
            }
        }
    } else if (L == 5) {
        for (int i = 0; i < 78; i++) {
            in_I[OPENAI_L5_LEFT[i]] = 1;
            in_J[OPENAI_L5_RIGHT[i]] = 1;
        }
    }
}

/* Self-test helper: verify #195 coloring / LEFT-RIGHT independence and neighbor degree counts */
void st1_check_alt_graph(int L, int *counts_out) {
    /* counts_out[0..7]: [|I|, |J|, overlap, same_class_conflicts, r3, r4, r5, other_r] */
    int V = L * L * L;
    int E = 3 * V;
    uint8_t *in_I = (uint8_t *)calloc((size_t)E, 1);
    uint8_t *in_J = (uint8_t *)calloc((size_t)E, 1);
    build_alt_sets(L, in_I, in_J);
    memset(counts_out, 0, 8 * sizeof(int));

    for (int e = 0; e < E; e++) {
        if (in_I[e]) counts_out[0]++;
        if (in_J[e]) counts_out[1]++;
        if (in_I[e] && in_J[e]) counts_out[2]++;
    }
    /* Check independence: at most 1 of I and at most 1 of J per magnetic plaquette */
    for (int s = 0; s < V; s++) {
        for (int d1 = 0; d1 < 3; d1++) {
            for (int d2 = d1 + 1; d2 < 3; d2++) {
                int s1 = shift_s(s, d1, +1, L);
                int s2 = shift_s(s, d2, +1, L);
                int pe[4] = {3*s+d1, 3*s1+d2, 3*s2+d1, 3*s+d2};
                int ci = 0, cj = 0;
                for (int k = 0; k < 4; k++) { ci += in_I[pe[k]]; cj += in_J[pe[k]]; }
                if (ci > 1 || cj > 1) counts_out[3]++;
            }
        }
    }
    /* Degree counts of class A = I_X cup J_Y into C = J_X cup I_Y:
     * Each link in I_X has 0 temporal neighbors in C (since I, J disjoint => e not in J_Y -> wait:
     * e in I_X has temporal partner e in I_Y which IS in C = J_X cup I_Y! So +1 temporal neighbor ALWAYS!)
     * Plus spatial cofacial links in J_X (up to 4!).
     * Symmetrically, each link in J_Y has +1 temporal neighbor in J_X plus spatial cofacial links in I_Y!
     */
    for (int layer = 0; layer < 2; layer++) {
        const uint8_t *my_set = (layer == 0) ? in_I : in_J;
        const uint8_t *opp_same_layer = (layer == 0) ? in_J : in_I;
        for (int s = 0; s < V; s++) {
            for (int d = 0; d < 3; d++) {
                int e = 3 * s + d;
                if (!my_set[e]) continue;
                int r = 1; /* temporal partner is ALWAYS in opposite class! */
                int sp = shift_s(s, d, +1, L);
                for (int nu = 0; nu < 3; nu++) {
                    if (nu == d) continue;
                    int sn = shift_s(s, nu, +1, L);
                    int sm = shift_s(s, nu, -1, L);
                    int spm = shift_s(sp, nu, -1, L);
                    /* Forward plaq edges other than e: (sp, nu), (sn, d), (s, nu) */
                    r += opp_same_layer[3*sp+nu] + opp_same_layer[3*sn+d] + opp_same_layer[3*s+nu];
                    /* Backward plaq edges other than e: (spm, nu), (sm, d), (sm, nu) */
                    r += opp_same_layer[3*spm+nu] + opp_same_layer[3*sm+d] + opp_same_layer[3*sm+nu];
                }
                if (r == 3) counts_out[4]++;
                else if (r == 4) counts_out[5]++;
                else if (r == 5) counts_out[6]++;
                else counts_out[7]++;
            }
        }
    }
    free(in_I); free(in_J);
}

/* Compute the 5 staples around link e = (s, d) in layer X (partner layer Y):
 * st[0..3] = 4 spatial staples in X; st[4] = Y_e^{-1} (so X_e * st[4] = X_e Y_e^{-1}).
 */
static void get_5_staples(int grp, const G4 *X, const G4 *Y, int s, int d, int L, G4 st[5]) {
    int sp = shift_s(s, d, +1, L);
    int idx = 0;
    for (int nu = 0; nu < 3; nu++) {
        if (nu == d) continue;
        int sn = shift_s(s, nu, +1, L);
        G4 a = g_mul(grp, X[3*sp+nu], g_inv(grp, X[3*sn+d]));
        st[idx++] = g_mul(grp, a, g_inv(grp, X[3*s+nu]));

        int sm = shift_s(s, nu, -1, L);
        int spm = shift_s(sp, nu, -1, L);
        G4 b = g_mul(grp, g_inv(grp, X[3*spm+nu]), g_inv(grp, X[3*sm+d]));
        st[idx++] = g_mul(grp, b, X[3*sm+nu]);
    }
    st[4] = g_inv(grp, Y[3*s+d]);
}

/* Compute exact local field norm |H_i| and conditional mean m_i = u(b|H_i|) for link (s, d) in layer X */
static void eval_local_H_m(int grp, const G4 *X, const G4 *Y, int s, int d, int L, double b,
                           double *H_norm_out, double *m_out) {
    G4 st[5];
    get_5_staples(grp, X, Y, s, d, L, st);
    if (grp == 0) {
        double v0 = 0, v1 = 0, v2 = 0, v3 = 0;
        for (int i = 0; i < 5; i++) {
            v0 += st[i].q[0]; v1 -= st[i].q[1]; v2 -= st[i].q[2]; v3 -= st[i].q[3];
        }
        double h = sqrt(v0*v0 + v1*v1 + v2*v2 + v3*v3);
        *H_norm_out = h;
        *m_out = su2_u(b * h);
    } else if (grp == 1) {
        double cx = 0, sy = 0;
        for (int i = 0; i < 5; i++) { cx += st[i].q[0]; sy -= st[i].q[1]; }
        double h = sqrt(cx*cx + sy*sy);
        *H_norm_out = h;
        *m_out = u1_u(b * h);
    } else {
        /* TRUE O(2): conditional field norms rp (s=+1) and rm (s=-1) */
        double cxp = 0, syp = 0, cxm = 0, sym = 0;
        for (int i = 0; i < 5; i++) {
            if (st[i].q[2] > 0.0) { cxp += st[i].q[0]; syp -= st[i].q[1]; }
            else { cxm += st[i].q[0]; sym += st[i].q[1]; }
        }
        double rp = sqrt(cxp*cxp + syp*syp);
        double rm = sqrt(cxm*cxm + sym*sym);
        double i0p, i1p, i2p, i0m, i1m, i2m;
        bessel_i012(b * rp, &i0p, &i1p, &i2p);
        bessel_i012(b * rm, &i0m, &i1m, &i2m);
        *H_norm_out = (X[3*s+d].q[2] > 0.0) ? rp : rm;
        /* Exact conditional operator-norm mean on 2D irrep of O(2): (I_1(b rp) + I_1(b rm)) / (I_0(b rp) + I_0(b rm)) */
        *m_out = (i1p + i1m) / (i0p + i0m);
    }
}

/* Single heat-bath / overrelaxation sweep over BOTH layers X and Y */
static void sweep_2slice(int grp, G4 *X, G4 *Y, int L, double b, rng_t *rng, int do_or) {
    int V = L * L * L;
    for (int layer = 0; layer < 2; layer++) {
        G4 *curL = (layer == 0) ? X : Y;
        const G4 *othL = (layer == 0) ? Y : X;
        for (int s = 0; s < V; s++) {
            for (int d = 0; d < 3; d++) {
                int ei = 3 * s + d;
                G4 st[5];
                get_5_staples(grp, curL, othL, s, d, L, st);
                if (grp == 0) {
                    double v0=0, v1=0, v2=0, v3=0;
                    for (int i = 0; i < 5; i++) {
                        v0 += st[i].q[0]; v1 -= st[i].q[1]; v2 -= st[i].q[2]; v3 -= st[i].q[3];
                    }
                    double vn = sqrt(v0*v0 + v1*v1 + v2*v2 + v3*v3);
                    if (vn < 1e-14) {
                        curL[ei] = g_haar(0, rng);
                    } else {
                        G4 vh = {{v0/vn, v1/vn, v2/vn, v3/vn}};
                        if (do_or) {
                            G4 u = curL[ei];
                            double dot = u.q[0]*vh.q[0]+u.q[1]*vh.q[1]+u.q[2]*vh.q[2]+u.q[3]*vh.q[3];
                            G4 un;
                            for (int k=0;k<4;k++) un.q[k] = 2.0*dot*vh.q[k] - u.q[k];
                            curL[ei] = g_norm(0, un);
                        } else {
                            double a0 = sample_kp_a0(b * vn, rng);
                            double sr = sqrt(fmax(0.0, 1.0 - a0*a0));
                            double x1=rng_norm(rng), x2=rng_norm(rng), x3=rng_norm(rng);
                            double rinv = sr / sqrt(x1*x1+x2*x2+x3*x3+1e-30);
                            G4 a = {{a0, x1*rinv, x2*rinv, x3*rinv}};
                            curL[ei] = g_norm(0, g_mul(0, a, vh));
                        }
                    }
                } else if (grp == 1) {
                    double cx=0, sy=0;
                    for (int i = 0; i < 5; i++) { cx += st[i].q[0]; sy -= st[i].q[1]; }
                    double r = sqrt(cx*cx + sy*sy);
                    if (r < 1e-14) {
                        curL[ei] = g_haar(1, rng);
                    } else {
                        double phi = atan2(sy, cx);
                        if (do_or) {
                            double th = atan2(curL[ei].q[1], curL[ei].q[0]);
                            double thn = 2.0 * phi - th;
                            curL[ei].q[0] = cos(thn); curL[ei].q[1] = sin(thn);
                        } else {
                            double thn = phi + sample_von_mises(b * r, rng);
                            curL[ei].q[0] = cos(thn); curL[ei].q[1] = sin(thn);
                        }
                    }
                } else {
                    double cxp=0, syp=0, cxm=0, sym=0;
                    for (int i = 0; i < 5; i++) {
                        if (st[i].q[2] > 0.0) { cxp += st[i].q[0]; syp -= st[i].q[1]; }
                        else { cxm += st[i].q[0]; sym += st[i].q[1]; }
                    }
                    if (do_or) {
                        double cx = (curL[ei].q[2] > 0.0) ? cxp : cxm;
                        double sy = (curL[ei].q[2] > 0.0) ? syp : sym;
                        double r = sqrt(cx*cx + sy*sy);
                        if (r > 1e-14) {
                            double phi = atan2(sy, cx);
                            double th = atan2(curL[ei].q[1], curL[ei].q[0]);
                            double thn = 2.0 * phi - th;
                            curL[ei].q[0] = cos(thn); curL[ei].q[1] = sin(thn);
                        }
                    } else {
                        double rp = sqrt(cxp*cxp + syp*syp);
                        double rm = sqrt(cxm*cxm + sym*sym);
                        double i0p, i1p, i2p, i0m, i1m, i2m;
                        bessel_i012(b * rp, &i0p, &i1p, &i2p);
                        bessel_i012(b * rm, &i0m, &i1m, &i2m);
                        double p_plus = i0p / (i0p + i0m);
                        if (rng_u01(rng) < p_plus) {
                            double phi = (rp > 1e-14) ? atan2(syp, cxp) : 0.0;
                            double th = phi + sample_von_mises(b * rp, rng);
                            curL[ei].q[0]=cos(th); curL[ei].q[1]=sin(th); curL[ei].q[2]=1.0; curL[ei].q[3]=0.0;
                        } else {
                            double phi = (rm > 1e-14) ? atan2(sym, cxm) : 0.0;
                            double th = phi + sample_von_mises(b * rm, rng);
                            curL[ei].q[0]=cos(th); curL[ei].q[1]=sin(th); curL[ei].q[2]=-1.0; curL[ei].q[3]=0.0;
                        }
                    }
                }
            }
        }
    }
}

/* Loop evaluation on L^3 */
static inline G4 eval_step(int grp, const G4 *U, int *s_io, int d, int dir, int L) {
    int s = *s_io;
    if (dir > 0) {
        G4 g = U[3 * s + d];
        *s_io = shift_s(s, d, +1, L);
        return g;
    } else {
        int sm = shift_s(s, d, -1, L);
        *s_io = sm;
        return g_inv(grp, U[3 * sm + d]);
    }
}

static G4 eval_path(int grp, const G4 *U, int s0, int nsteps, const int *dirs, const int *signs, int L) {
    int s = s0;
    G4 acc = g_id(grp);
    for (int i = 0; i < nsteps; i++) acc = g_mul(grp, acc, eval_step(grp, U, &s, dirs[i], signs[i], L));
    return acc;
}

/* Evaluate one loop family's mean(X), mean(Y), mean(X*Y) across all translated instances.
 * For SU(2): chi_1, chi_2, chi_3.
 * For U(1):  (sqrt(2)*cos, sqrt(2)*sin) -> sum of both channels = 2 * <cos(q*(thX - thY))> etc.
 *            Explicitly: <Psi_c(X)Psi_c(Y) + Psi_s(X)Psi_s(Y)> = 2 <cX cY + sX sY>,
 *            and <Psi_c(X)>^2 + <Psi_s(X)>^2 = 2 (<cX>^2 + <sX>^2).
 * For O(2):  Track BOTH chi_det AND chi_1 separately (so we can weight with c_det^len and c_1^len!).
 */

/* Helper: accumulate (eX, eY, eXY) into out[3] for a single loop holonomy pair (hX, hY) */
static inline void acc_su2_j(G4 hX, G4 hY, int j, double acc[3]) {
    double x = hX.q[0], y = hY.q[0];
    double vx, vy;
    if (j == 1) { vx = 2.0 * x; vy = 2.0 * y; }
    else if (j == 2) { vx = 4.0*x*x - 1.0; vy = 4.0*y*y - 1.0; }
    else { vx = (8.0*x*x - 4.0)*x; vy = (8.0*y*y - 4.0)*y; }
    acc[0] += vx; acc[1] += vy; acc[2] += vx * vy;
}

static inline void acc_u1_q(G4 hX, G4 hY, int q, double acc_c[3], double acc_s[3]) {
    double cx = hX.q[0], sx = hX.q[1], cy = hY.q[0], sy = hY.q[1];
    double rx, ix, ry, iy;
    if (q == 1) { rx=cx; ix=sx; ry=cy; iy=sy; }
    else if (q == 2) { rx=2*cx*cx-1; ix=2*cx*sx; ry=2*cy*cy-1; iy=2*cy*sy; }
    else {
        double c2x=2*cx*cx-1, s2x=2*cx*sx, c2y=2*cy*cy-1, s2y=2*cy*sy;
        rx = c2x*cx - s2x*sx; ix = s2x*cx + c2x*sx;
        ry = c2y*cy - s2y*sy; iy = s2y*cy + c2y*sy;
    }
    const double s2 = 1.4142135623730950488;
    double vcx = s2*rx, vcy = s2*ry, vsx = s2*ix, vsy = s2*iy;
    acc_c[0] += vcx; acc_c[1] += vcy; acc_c[2] += vcx * vcy;
    acc_s[0] += vsx; acc_s[1] += vsy; acc_s[2] += vsx * vsy;
}

static inline void acc_o2_ch(G4 hX, G4 hY, int mode, double acc[3]) {
    /* mode 0: chi_det; mode 1: chi_1; mode 2: chi_2; mode 3: chi_3 */
    double vx = 0.0, vy = 0.0;
    if (mode == 0) { vx = hX.q[2]; vy = hY.q[2]; }
    else if (mode == 1) {
        vx = (hX.q[2] > 0.0) ? (2.0 * hX.q[0]) : 0.0;
        vy = (hY.q[2] > 0.0) ? (2.0 * hY.q[0]) : 0.0;
    } else if (mode == 2) {
        vx = (hX.q[2] > 0.0) ? (2.0 * (2.0*hX.q[0]*hX.q[0] - 1.0)) : 0.0;
        vy = (hY.q[2] > 0.0) ? (2.0 * (2.0*hY.q[0]*hY.q[0] - 1.0)) : 0.0;
    } else {
        double c = hX.q[0], cy = hY.q[0];
        vx = (hX.q[2] > 0.0) ? (2.0 * (4.0*c*c*c - 3.0*c)) : 0.0;
        vy = (hY.q[2] > 0.0) ? (2.0 * (4.0*cy*cy*cy - 3.0*cy)) : 0.0;
    }
    acc[0] += vx; acc[1] += vy; acc[2] += vx * vy;
}

/* Measure 16 channels per snapshot:
 *   SU(2): 0=L4, 1=L6_1x2, 2=L6_Lbent, 3=L6_chair, 4=L8_2x2, 5=P_L, 6=j2_adj(L4), 7=j3_spin32(L4) [8..15 unused]
 *   U(1):  0..7 = cos channels for [L4, L6_1x2, L6_Lbent, L6_chair, L8_2x2, P_L, q2(L4), q3(L4)]; 8..15 = sin channels!
 *   O(2):  0..5 = chi_1 for [L4..P_L], 6=chi_2(L4), 7=chi_3(L4), 8..13 = chi_det for [L4..P_L], 14=chi_2(P_L), 15=unused!
 * Also measures #195 alternating-class slack observables into alt_out[16]:
 *   0: E[|H_i|]
 *   1: E[|H_i|^2]
 *   2: E[m_i]
 *   3: E[m_i^2]
 *   4: E[m_i^5]
 *   5: E[prod_{e in p} m_{e,X}]                  (4-link full plaq)
 *   6: E[prod_{i in p cap A} m_i]                (exact #195 Eq. 7 A-subset on plaq!)
 *   7: E[prod_{e in 1x2} m_{e,X}]                (6-link full 1x2)
 *   8: E[prod_{i in 1x2 cap A} m_i]              (A-subset on 1x2)
 *   9: E[prod_{e in Lbent} m_{e,X}]              (6-link full L-bent)
 *  10: E[prod_{i in Lbent cap A} m_i]            (A-subset on L-bent)
 *  11: avg |p cap A|                             (should be 2.000 on even L, ~1.664 on 5^3!)
 *  12: avg |1x2 cap A|
 *  13: avg |Lbent cap A|
 *  14: E[m_i^5 | i in A, r_i=5]                  (exact r=5 subset on 5^3 or all on even!)
 *  15: f_neg (O(2) negative-det plaq fraction)
 */
static void measure_2slice_snapshot(
    int grp, const G4 *X, const G4 *Y, int L, double b,
    const uint8_t *in_I, const uint8_t *in_J,
    double ch_out[16][3],
    double alt_out[16]
) {
    int V = L * L * L;
    int E = 3 * V;
    memset(ch_out, 0, 16 * 3 * sizeof(double));
    memset(alt_out, 0, 16 * sizeof(double));

    /* 1. Compute local |H_i| and m_i on ALL 2*E links (X and Y) */
    double *H_X = (double *)malloc((size_t)E * sizeof(double));
    double *m_X = (double *)malloc((size_t)E * sizeof(double));
    double *H_Y = (double *)malloc((size_t)E * sizeof(double));
    double *m_Y = (double *)malloc((size_t)E * sizeof(double));

    double sH = 0, sH2 = 0, sm = 0, sm2 = 0, sm5 = 0;
    double sm5_A = 0, cnt_A = 0;
    for (int s = 0; s < V; s++) {
        for (int d = 0; d < 3; d++) {
            int e = 3 * s + d;
            eval_local_H_m(grp, X, Y, s, d, L, b, &H_X[e], &m_X[e]);
            eval_local_H_m(grp, Y, X, s, d, L, b, &H_Y[e], &m_Y[e]);
            double hx = H_X[e], mx = m_X[e], hy = H_Y[e], my = m_Y[e];
            sH += hx + hy;
            sH2 += hx*hx + hy*hy;
            sm += mx + my;
            sm2 += mx*mx + my*my;
            double mx5 = mx*mx*mx*mx*mx, my5 = my*my*my*my*my;
            sm5 += mx5 + my5;
            if (in_I[e]) { sm5_A += mx5; cnt_A += 1.0; }
            if (in_J[e]) { sm5_A += my5; cnt_A += 1.0; }
        }
    }
    alt_out[0] = sH / (2.0 * E);
    alt_out[1] = sH2 / (2.0 * E);
    alt_out[2] = sm / (2.0 * E);
    alt_out[3] = sm2 / (2.0 * E);
    alt_out[4] = sm5 / (2.0 * E);
    alt_out[14] = (cnt_A > 0.0) ? (sm5_A / cnt_A) : 0.0;

    /* Helper macro to accumulate channel based on grp */
    const int p1x1[3][2] = {{0,1}, {0,2}, {1,2}};
    const int p1x2[6][2] = {{0,1}, {1,0}, {0,2}, {2,0}, {1,2}, {2,1}};

    /* 2. L4 (1x1 plaquettes) + j2, j3 + multi-link plaq products + f_neg */
    double p_m4 = 0, p_mA = 0, p_szA = 0, fneg = 0;
    for (int s = 0; s < V; s++) {
        for (int k = 0; k < 3; k++) {
            int d1 = p1x1[k][0], d2 = p1x1[k][1];
            int dirs[4] = {d1, d2, d1, d2};
            int sgns[4] = {+1, +1, -1, -1};
            G4 hX = eval_path(grp, X, s, 4, dirs, sgns, L);
            G4 hY = eval_path(grp, Y, s, 4, dirs, sgns, L);
            if (grp == 2) {
                if (hX.q[2] < 0.0) fneg += 1.0;
                if (hY.q[2] < 0.0) fneg += 1.0;
            }
            if (grp == 0) {
                acc_su2_j(hX, hY, 1, ch_out[0]);
                acc_su2_j(hX, hY, 2, ch_out[6]);
                acc_su2_j(hX, hY, 3, ch_out[7]);
            } else if (grp == 1) {
                acc_u1_q(hX, hY, 1, ch_out[0], ch_out[8]);
                acc_u1_q(hX, hY, 2, ch_out[6], ch_out[14]);
                acc_u1_q(hX, hY, 3, ch_out[7], ch_out[15]);
            } else {
                acc_o2_ch(hX, hY, 1, ch_out[0]);
                acc_o2_ch(hX, hY, 2, ch_out[6]);
                acc_o2_ch(hX, hY, 3, ch_out[7]);
                acc_o2_ch(hX, hY, 0, ch_out[8]);
            }
            /* Multi-link products on plaquette edges */
            int s1 = shift_s(s, d1, +1, L), s2 = shift_s(s, d2, +1, L);
            int pe[4] = {3*s+d1, 3*s1+d2, 3*s2+d1, 3*s+d2};
            double prX = 1.0, prY = 1.0, prA = 1.0;
            int szA = 0;
            for (int i = 0; i < 4; i++) {
                prX *= m_X[pe[i]];
                prY *= m_Y[pe[i]];
                if (in_I[pe[i]]) { prA *= m_X[pe[i]]; szA++; }
                if (in_J[pe[i]]) { prA *= m_Y[pe[i]]; szA++; }
            }
            p_m4 += 0.5 * (prX + prY);
            p_mA += prA;
            p_szA += (double)szA;
        }
    }
    double n_l4 = (double)(3 * V);
    for (int c = 0; c < 3; c++) {
        ch_out[0][c] /= n_l4; ch_out[6][c] /= n_l4; ch_out[7][c] /= n_l4;
        if (grp == 1) { ch_out[8][c] /= n_l4; ch_out[14][c] /= n_l4; ch_out[15][c] /= n_l4; }
        if (grp == 2) { ch_out[8][c] /= n_l4; }
    }
    alt_out[5] = p_m4 / n_l4;
    alt_out[6] = p_mA / n_l4;
    alt_out[11] = p_szA / n_l4;
    alt_out[15] = fneg / (2.0 * n_l4);

    /* 3. L6_1x2 (6 V loops) + multi-link products */
    double r_m6 = 0, r_mA = 0, r_szA = 0;
    for (int s = 0; s < V; s++) {
        for (int k = 0; k < 6; k++) {
            int dl = p1x2[k][0], ds = p1x2[k][1];
            int dirs[6] = {dl, dl, ds, dl, dl, ds};
            int sgns[6] = {+1, +1, +1, -1, -1, -1};
            G4 hX = eval_path(grp, X, s, 6, dirs, sgns, L);
            G4 hY = eval_path(grp, Y, s, 6, dirs, sgns, L);
            if (grp == 0) acc_su2_j(hX, hY, 1, ch_out[1]);
            else if (grp == 1) acc_u1_q(hX, hY, 1, ch_out[1], ch_out[9]);
            else { acc_o2_ch(hX, hY, 1, ch_out[1]); acc_o2_ch(hX, hY, 0, ch_out[9]); }

            int cur = s;
            double prX = 1.0, prY = 1.0, prA = 1.0;
            int szA = 0;
            for (int i = 0; i < 6; i++) {
                int e;
                if (sgns[i] > 0) { e = 3*cur + dirs[i]; cur = shift_s(cur, dirs[i], +1, L); }
                else { cur = shift_s(cur, dirs[i], -1, L); e = 3*cur + dirs[i]; }
                prX *= m_X[e]; prY *= m_Y[e];
                if (in_I[e]) { prA *= m_X[e]; szA++; }
                if (in_J[e]) { prA *= m_Y[e]; szA++; }
            }
            r_m6 += 0.5 * (prX + prY);
            r_mA += prA;
            r_szA += (double)szA;
        }
    }
    double n_1x2 = (double)(6 * V);
    for (int c = 0; c < 3; c++) { ch_out[1][c] /= n_1x2; if (grp > 0) ch_out[9][c] /= n_1x2; }
    alt_out[7] = r_m6 / n_1x2; alt_out[8] = r_mA / n_1x2; alt_out[12] = r_szA / n_1x2;

    /* 4. L6_Lbent (12 V loops) + multi-link products */
    double lb_m6 = 0, lb_mA = 0, lb_szA = 0;
    const int sgn_pairs[4][2] = {{+1,+1}, {+1,-1}, {-1,+1}, {-1,-1}};
    for (int s = 0; s < V; s++) {
        for (int d0 = 0; d0 < 3; d0++) {
            int d1 = (d0 == 0) ? 1 : 0;
            int d2 = (d0 == 2) ? 1 : 2;
            for (int q = 0; q < 4; q++) {
                int s1 = sgn_pairs[q][0], s2 = sgn_pairs[q][1];
                int dirs[6] = {d1, d0, d1, d2, d0, d2};
                int sgns[6] = {s1, +1, -s1, s2, -1, -s2};
                G4 hX = eval_path(grp, X, s, 6, dirs, sgns, L);
                G4 hY = eval_path(grp, Y, s, 6, dirs, sgns, L);
                if (grp == 0) acc_su2_j(hX, hY, 1, ch_out[2]);
                else if (grp == 1) acc_u1_q(hX, hY, 1, ch_out[2], ch_out[10]);
                else { acc_o2_ch(hX, hY, 1, ch_out[2]); acc_o2_ch(hX, hY, 0, ch_out[10]); }

                int cur = s;
                double prX = 1.0, prY = 1.0, prA = 1.0;
                int szA = 0;
                for (int i = 0; i < 6; i++) {
                    int e;
                    if (sgns[i] > 0) { e = 3*cur + dirs[i]; cur = shift_s(cur, dirs[i], +1, L); }
                    else { cur = shift_s(cur, dirs[i], -1, L); e = 3*cur + dirs[i]; }
                    prX *= m_X[e]; prY *= m_Y[e];
                    if (in_I[e]) { prA *= m_X[e]; szA++; }
                    if (in_J[e]) { prA *= m_Y[e]; szA++; }
                }
                lb_m6 += 0.5 * (prX + prY);
                lb_mA += prA;
                lb_szA += (double)szA;
            }
        }
    }
    double n_lb = (double)(12 * V);
    for (int c = 0; c < 3; c++) { ch_out[2][c] /= n_lb; if (grp > 0) ch_out[10][c] /= n_lb; }
    alt_out[9] = lb_m6 / n_lb; alt_out[10] = lb_mA / n_lb; alt_out[13] = lb_szA / n_lb;

    /* 5. L6_chair (4 V loops) */
    const int ch_dirs[6] = {1, 0, 2, 1, 0, 2};
    const int ch_sgns[4][6] = {
        {+1, -1, +1, -1, +1, -1},
        {+1, +1, +1, -1, -1, -1},
        {-1, -1, +1, +1, +1, -1},
        {+1, -1, -1, -1, +1, +1}
    };
    for (int s = 0; s < V; s++) {
        int sx = shift_s(s, 0, +1, L);
        int sxy = shift_s(sx, 1, +1, L);
        int sxz = shift_s(sx, 2, +1, L);
        int starts[4] = {sx, s, sxy, sxz};
        for (int q = 0; q < 4; q++) {
            G4 hX = eval_path(grp, X, starts[q], 6, ch_dirs, ch_sgns[q], L);
            G4 hY = eval_path(grp, Y, starts[q], 6, ch_dirs, ch_sgns[q], L);
            if (grp == 0) acc_su2_j(hX, hY, 1, ch_out[3]);
            else if (grp == 1) acc_u1_q(hX, hY, 1, ch_out[3], ch_out[11]);
            else { acc_o2_ch(hX, hY, 1, ch_out[3]); acc_o2_ch(hX, hY, 0, ch_out[11]); }
        }
    }
    double n_ch = (double)(4 * V);
    for (int c = 0; c < 3; c++) { ch_out[3][c] /= n_ch; if (grp > 0) ch_out[11][c] /= n_ch; }

    /* 6. L8_2x2 (3 V loops; note on L=4 each 2x2 has opposite half-torus translate -> still 3 V distinct loops?
     *    Wait: on L=4, shifting a 2x2 square by +2 along BOTH axes gives a DIFFERENT set of 8 edges,
     *    because the edges of [0,2]x[0,2] are {0,1}x{0,2} and {0,2}x{0,1}, whereas [2,4]x[2,4] has
     *    {2,3}x{2,0} and {2,0}x{2,3} (disjoint!). So 3*V = 192 distinct 2x2 loops even on L=4! Exact!) */
    for (int s = 0; s < V; s++) {
        for (int k = 0; k < 3; k++) {
            int d1 = p1x1[k][0], d2 = p1x1[k][1];
            int dirs[8] = {d1, d1, d2, d2, d1, d1, d2, d2};
            int sgns[8] = {+1, +1, +1, +1, -1, -1, -1, -1};
            G4 hX = eval_path(grp, X, s, 8, dirs, sgns, L);
            G4 hY = eval_path(grp, Y, s, 8, dirs, sgns, L);
            if (grp == 0) acc_su2_j(hX, hY, 1, ch_out[4]);
            else if (grp == 1) acc_u1_q(hX, hY, 1, ch_out[4], ch_out[12]);
            else { acc_o2_ch(hX, hY, 1, ch_out[4]); acc_o2_ch(hX, hY, 0, ch_out[12]); }
        }
    }
    for (int c = 0; c < 3; c++) { ch_out[4][c] /= n_l4; if (grp > 0) ch_out[12][c] /= n_l4; }

    /* 7. P_L straight winding loops (3 L^2 distinct loops) */
    int p_dirs[8], p_sgns[8];
    for (int i = 0; i < L; i++) p_sgns[i] = +1;
    for (int d = 0; d < 3; d++) {
        for (int i = 0; i < L; i++) p_dirs[i] = d;
        for (int u = 0; u < L; u++) {
            for (int v = 0; v < L; v++) {
                int s = (d == 0) ? sidx(0, u, v, L) : ((d == 1) ? sidx(u, 0, v, L) : sidx(u, v, 0, L));
                G4 hX = eval_path(grp, X, s, L, p_dirs, p_sgns, L);
                G4 hY = eval_path(grp, Y, s, L, p_dirs, p_sgns, L);
                if (grp == 0) acc_su2_j(hX, hY, 1, ch_out[5]);
                else if (grp == 1) acc_u1_q(hX, hY, 1, ch_out[5], ch_out[13]);
                else {
                    acc_o2_ch(hX, hY, 1, ch_out[5]);
                    acc_o2_ch(hX, hY, 0, ch_out[13]);
                    acc_o2_ch(hX, hY, 2, ch_out[14]);
                }
            }
        }
    }
    double n_pl = (double)(3 * L * L);
    for (int c = 0; c < 3; c++) {
        ch_out[5][c] /= n_pl;
        if (grp > 0) ch_out[13][c] /= n_pl;
        if (grp == 2) ch_out[14][c] /= n_pl;
    }

    free(H_X); free(m_X); free(H_Y); free(m_Y);
}

/* Self-test ST1b: Time-independent 3D gauge invariance of P(X,Y) observables & |H_i|, m_i */
void st1_2slice_gauge_check(int grp, int L, double b, uint64_t seed, double *max_diff_out) {
    rng_t rng;
    rng_seed(&rng, seed);
    int V = L * L * L, E = 3 * V;
    G4 *X = (G4 *)malloc((size_t)E * sizeof(G4));
    G4 *Y = (G4 *)malloc((size_t)E * sizeof(G4));
    G4 *Xg = (G4 *)malloc((size_t)E * sizeof(G4));
    G4 *Yg = (G4 *)malloc((size_t)E * sizeof(G4));
    G4 *Gv = (G4 *)malloc((size_t)V * sizeof(G4));
    uint8_t *in_I = (uint8_t *)calloc((size_t)E, 1);
    uint8_t *in_J = (uint8_t *)calloc((size_t)E, 1);
    build_alt_sets(L, in_I, in_J);

    for (int e = 0; e < E; e++) { X[e] = g_haar(grp, &rng); Y[e] = g_haar(grp, &rng); }
    for (int sw = 0; sw < 5; sw++) sweep_2slice(grp, X, Y, L, b, &rng, 0);

    double ch1[16][3], alt1[16], ch2[16][3], alt2[16];
    measure_2slice_snapshot(grp, X, Y, L, b, in_I, in_J, ch1, alt1);

    /* Apply identical 3D gauge transformation g(s) on BOTH layers X and Y */
    for (int s = 0; s < V; s++) Gv[s] = g_haar(grp, &rng);
    for (int s = 0; s < V; s++) {
        for (int d = 0; d < 3; d++) {
            int sn = shift_s(s, d, +1, L);
            int e = 3 * s + d;
            Xg[e] = g_mul(grp, g_mul(grp, Gv[s], X[e]), g_inv(grp, Gv[sn]));
            Yg[e] = g_mul(grp, g_mul(grp, Gv[s], Y[e]), g_inv(grp, Gv[sn]));
        }
    }
    measure_2slice_snapshot(grp, Xg, Yg, L, b, in_I, in_J, ch2, alt2);

    double md = 0.0;
    for (int i = 0; i < 16; i++) {
        double da = fabs(alt1[i] - alt2[i]); if (da > md) md = da;
        for (int c = 0; c < 3; c++) {
            double dc = fabs(ch1[i][c] - ch2[i][c]); if (dc > md) md = dc;
        }
    }
    *max_diff_out = md;
    free(X); free(Y); free(Xg); free(Yg); free(Gv); free(in_I); free(in_J);
}

/* Main Production 2-Slice Open Chain Runner (with split-half zero-bias centering!) */
void run_2slice_chain(
    int grp, int L, double b, uint64_t seed, int start_cold,
    int n_therm, int n_meas, int n_sep,
    double *ch_A_out,    /* [16 * 3]: half-A (eX, eY, eXY) */
    double *ch_B_out,    /* [16 * 3]: half-B (eX, eY, eXY) */
    double *alt_out      /* [16]: full-chain #195 alternating-class observables */
) {
    rng_t rng;
    rng_seed(&rng, seed);
    int V = L * L * L, E = 3 * V;
    int half = n_meas / 2;
    G4 *X = (G4 *)malloc((size_t)E * sizeof(G4));
    G4 *Y = (G4 *)malloc((size_t)E * sizeof(G4));
    uint8_t *in_I = (uint8_t *)calloc((size_t)E, 1);
    uint8_t *in_J = (uint8_t *)calloc((size_t)E, 1);
    build_alt_sets(L, in_I, in_J);

    for (int e = 0; e < E; e++) {
        X[e] = start_cold ? g_id(grp) : g_haar(grp, &rng);
        Y[e] = start_cold ? g_id(grp) : g_haar(grp, &rng);
    }
    for (int sw = 0; sw < n_therm; sw++) {
        sweep_2slice(grp, X, Y, L, b, &rng, 0);
        sweep_2slice(grp, X, Y, L, b, &rng, 1);
    }

    memset(ch_A_out, 0, 16 * 3 * sizeof(double));
    memset(ch_B_out, 0, 16 * 3 * sizeof(double));
    memset(alt_out, 0, 16 * sizeof(double));

    double ch[16][3], alt[16];
    for (int im = 0; im < n_meas; im++) {
        for (int sp = 0; sp < n_sep; sp++) {
            sweep_2slice(grp, X, Y, L, b, &rng, 0);
            sweep_2slice(grp, X, Y, L, b, &rng, 1);
        }
        measure_2slice_snapshot(grp, X, Y, L, b, in_I, in_J, ch, alt);
        double *dst = (im < half) ? ch_A_out : ch_B_out;
        for (int i = 0; i < 16; i++) {
            dst[3*i + 0] += ch[i][0];
            dst[3*i + 1] += ch[i][1];
            dst[3*i + 2] += ch[i][2];
            alt_out[i] += alt[i];
        }
    }
    double inv_h = 1.0 / (double)half;
    double inv_m = 1.0 / (double)n_meas;
    for (int i = 0; i < 16; i++) {
        for (int c = 0; c < 3; c++) {
            ch_A_out[3*i + c] *= inv_h;
            ch_B_out[3*i + c] *= inv_h;
        }
        alt_out[i] *= inv_m;
    }
    free(X); free(Y); free(in_I); free(in_J);
}
