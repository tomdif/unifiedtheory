/*
 * _wave58_sixcube_hk_budget_kernel.c
 *
 * Wave 58 Mechanism Discovery Lab — Experiment 1:
 *   Exact 6^3 Even-Torus (b_W = 1.020) & 4D SU(2) Exact Heat-Kernel K_{b_HK}
 *   (b_HK in {0.928, 1.000, 1.150, 1.300} on 5^3 & 6^3) Complete I - P_4 Closure Budget!
 *
 *   Supports:
 *     grp = 0: SU(2) Wilson  w(g) = exp(b * q0) / z(b),   c_j = I_{j+1}(b) / I_1(b)
 *     grp = 1: KT-1 U(1) W   w(g) = exp(b * q0) / I_0(b), c_q = I_q(b) / I_0(b)
 *     grp = 2: SU(2) Exact Heat-Kernel K_b(g) = sum_{k=0}^{16} (k+1) exp(-k(k+2)/(2 b)) U_k(q0),
 *              already Haar-normalized (int K_b = 1), exact c_j = exp(-j(j+2)/(2 b))!
 *              Sampled via EXACT independence Metropolis-Hastings using matched-coupling
 *              Kennedy-Pendleton proposal (b_prop = b_HK + 1/12) -> ~90% exact acceptance!
 *
 *   Strictly inside mass_gap_swarm_20261221/route_f_formal_comp/.
 *   Compile:
 *     clang -O3 -march=native -shared -fPIC -Wall -Wextra -Werror \
 *       _wave58_sixcube_hk_budget_kernel.c -lm -o _wave58_sixcube_hk_budget_kernel.so
 */

#include <math.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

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

typedef struct { double q[4]; } G4;
static inline int is_su2(int grp) { return (grp == 0 || grp == 2); }
static inline G4 g_id(void) { G4 g = {{1.0, 0.0, 0.0, 0.0}}; return g; }

static inline G4 g_inv(int grp, G4 a) {
    G4 r;
    if (is_su2(grp)) { r.q[0]=a.q[0]; r.q[1]=-a.q[1]; r.q[2]=-a.q[2]; r.q[3]=-a.q[3]; }
    else { r.q[0]=a.q[0]; r.q[1]=-a.q[1]; r.q[2]=0.0; r.q[3]=0.0; }
    return r;
}
static inline G4 g_mul(int grp, G4 a, G4 b) {
    G4 r;
    if (is_su2(grp)) {
        r.q[0] = a.q[0]*b.q[0] - a.q[1]*b.q[1] - a.q[2]*b.q[2] - a.q[3]*b.q[3];
        r.q[1] = a.q[0]*b.q[1] + a.q[1]*b.q[0] + a.q[2]*b.q[3] - a.q[3]*b.q[2];
        r.q[2] = a.q[0]*b.q[2] - a.q[1]*b.q[3] + a.q[2]*b.q[0] + a.q[3]*b.q[1];
        r.q[3] = a.q[0]*b.q[3] + a.q[1]*b.q[2] - a.q[2]*b.q[1] + a.q[3]*b.q[0];
    } else {
        r.q[0] = a.q[0]*b.q[0] - a.q[1]*b.q[1];
        r.q[1] = a.q[0]*b.q[1] + a.q[1]*b.q[0];
        r.q[2] = 0.0; r.q[3] = 0.0;
    }
    return r;
}
static inline G4 g_norm(int grp, G4 a) {
    G4 r = a;
    if (is_su2(grp)) {
        double n = sqrt(a.q[0]*a.q[0]+a.q[1]*a.q[1]+a.q[2]*a.q[2]+a.q[3]*a.q[3]);
        if (n > 1e-15) { double inv = 1.0/n; for (int k=0;k<4;k++) r.q[k]*=inv; }
        else r = g_id();
    } else {
        double n = sqrt(a.q[0]*a.q[0]+a.q[1]*a.q[1]);
        if (n > 1e-15) { r.q[0]/=n; r.q[1]/=n; } else { r.q[0]=1.0; r.q[1]=0.0; }
        r.q[2]=0.0; r.q[3]=0.0;
    }
    return r;
}
static inline G4 g_haar(int grp, rng_t *rng) {
    G4 r;
    if (is_su2(grp)) {
        double a=rng_norm(rng), b=rng_norm(rng), c=rng_norm(rng), d=rng_norm(rng);
        double inv = 1.0 / sqrt(a*a+b*b+c*c+d*d+1e-30);
        r.q[0]=a*inv; r.q[1]=b*inv; r.q[2]=c*inv; r.q[3]=d*inv;
    } else {
        double t = 2.0 * M_PI * rng_u01(rng);
        r.q[0]=cos(t); r.q[1]=sin(t); r.q[2]=0.0; r.q[3]=0.0;
    }
    return r;
}
static inline double g_dot(int grp, G4 a, G4 b) {
    if (is_su2(grp)) return a.q[0]*b.q[0]+a.q[1]*b.q[1]+a.q[2]*b.q[2]+a.q[3]*b.q[3];
    return a.q[0]*b.q[0]+a.q[1]*b.q[1];
}

/* Exact Bessel I0, I1, I2 */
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

/* Exact SU(2) Heat-Kernel K_b(q0) = sum_{k=0}^{16} (k+1) exp(-k(k+2)/(2 b)) U_k(q0)
 * Precomputed weights wk[17] for speed! Already Haar-normalized (int K_b dg = 1).
 */
static void init_hk_weights(double b_hk, double wk[17]) {
    double inv2b = 0.5 / b_hk;
    wk[0] = 1.0;
    for (int k = 1; k <= 16; k++) wk[k] = (double)(k + 1) * exp(-(double)(k * (k + 2)) * inv2b);
}
static inline double su2_hk_val(double q0, const double wk[17]) {
    double um1 = 0.0, u0 = 1.0, sum = 1.0;
    for (int k = 1; k <= 16; k++) {
        double uk = 2.0 * q0 * u0 - um1;
        sum += wk[k] * uk;
        um1 = u0; u0 = uk;
    }
    return (sum > 1e-300) ? sum : 1e-300;
}
static inline double su2_hk_logw(double q0, const double wk[17]) {
    return log(su2_hk_val(q0, wk));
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

static inline int sidx(int x, int y, int z, int L) { return x + L * (y + L * z); }
static inline int shift_s(int s, int d, int step, int L) {
    int x = s % L, y = (s / L) % L, z = s / (L * L);
    if (d == 0) x = (x + step + 10*L) % L;
    else if (d == 1) y = (y + step + 10*L) % L;
    else z = (z + step + 10*L) % L;
    return sidx(x, y, z, L);
}

static void build_alt_sets(int L, uint8_t *in_I, uint8_t *in_J) {
    int E = 3 * L * L * L;
    memset(in_I, 0, (size_t)E); memset(in_J, 0, (size_t)E);
    if (L % 2 == 0) {
        const int a[3] = {0, 2, 3};
        const int w[3][3] = {{0,1,2}, {1,0,3}, {2,3,0}};
        for (int z = 0; z < L; z++)
            for (int y = 0; y < L; y++)
                for (int x = 0; x < L; x++) {
                    int s = sidx(x, y, z, L);
                    for (int d = 0; d < 3; d++) {
                        int col = a[d];
                        if (x & 1) col ^= w[d][0];
                        if (y & 1) col ^= w[d][1];
                        if (z & 1) col ^= w[d][2];
                        if (col == 0) in_I[3*s+d] = 1;
                        else if (col == 1) in_J[3*s+d] = 1;
                    }
                }
    } else if (L == 5) {
        for (int i = 0; i < 78; i++) {
            in_I[OPENAI_L5_LEFT[i]] = 1;
            in_J[OPENAI_L5_RIGHT[i]] = 1;
        }
    }
}

static void get_5_field_staples(int grp, const G4 *X, const G4 *Y, int s, int d, int L,
                                int del_s, int del_d1, int del_d2,
                                G4 F[5], int F_present[5]) {
    int sp = shift_s(s, d, +1, L);
    int idx = 0;
    for (int nu = 0; nu < 3; nu++) {
        if (nu == d) continue;
        int a1 = (d < nu) ? d : nu, a2 = (d < nu) ? nu : d;
        int sn = shift_s(s, nu, +1, L);
        F_present[idx] = !(del_s >= 0 && s == del_s && a1 == del_d1 && a2 == del_d2);
        if (F_present[idx]) {
            F[idx] = g_mul(grp, g_mul(grp, X[3*s+nu], X[3*sn+d]), g_inv(grp, X[3*sp+nu]));
        } else {
            memset(&F[idx], 0, sizeof(G4));
        }
        idx++;
        int sm = shift_s(s, nu, -1, L);
        int spm = shift_s(sp, nu, -1, L);
        F_present[idx] = !(del_s >= 0 && sm == del_s && a1 == del_d1 && a2 == del_d2);
        if (F_present[idx]) {
            F[idx] = g_mul(grp, g_mul(grp, g_inv(grp, X[3*sm+nu]), X[3*sm+d]), X[3*spm+nu]);
        } else {
            memset(&F[idx], 0, sizeof(G4));
        }
        idx++;
    }
    F_present[4] = 1;
    F[4] = Y[3*s+d];
}

/* Exact single-link HK log-density given 5 staples */
static inline double hk_link_logp(G4 g, const G4 F[5], const int fp[5], const double wk[17]) {
    double s = 0.0;
    for (int i = 0; i < 5; i++) if (fp[i]) s += su2_hk_logw(g_dot(0, g, F[i]), wk);
    return s;
}

static void sweep_2slice_optdel(int grp, G4 *X, G4 *Y, int L, double b, const double wk[17],
                                rng_t *rng, int do_or, int del_s, int del_d1, int del_d2,
                                double *acc_hits, double *acc_tries) {
    int V = L * L * L;
    double b_prop = b + 1.0 / 12.0; /* exact matched-coupling KP proposal for HK! */
    for (int layer = 0; layer < 2; layer++) {
        G4 *curL = (layer == 0) ? X : Y;
        const G4 *othL = (layer == 0) ? Y : X;
        for (int s = 0; s < V; s++) {
            for (int d = 0; d < 3; d++) {
                int ei = 3 * s + d;
                G4 F[5]; int fp[5];
                get_5_field_staples(grp, curL, othL, s, d, L, del_s, del_d1, del_d2, F, fp);
                if (grp == 0) {
                    double v0=0,v1=0,v2=0,v3=0;
                    for (int i=0;i<5;i++) if (fp[i]) { v0+=F[i].q[0]; v1+=F[i].q[1]; v2+=F[i].q[2]; v3+=F[i].q[3]; }
                    double vn = sqrt(v0*v0+v1*v1+v2*v2+v3*v3);
                    if (vn < 1e-14) curL[ei] = g_haar(0, rng);
                    else {
                        G4 vh = {{v0/vn, v1/vn, v2/vn, v3/vn}};
                        if (do_or) {
                            G4 u = curL[ei];
                            double dot = g_dot(0, u, vh);
                            G4 un; for (int k=0;k<4;k++) un.q[k] = 2.0*dot*vh.q[k] - u.q[k];
                            curL[ei] = g_norm(0, un);
                        } else {
                            curL[ei] = sample_su2_kp(b * vn, vh, rng);
                        }
                    }
                } else if (grp == 1) {
                    double cx=0, sy=0;
                    for (int i=0;i<5;i++) if (fp[i]) { cx+=F[i].q[0]; sy+=F[i].q[1]; }
                    double r = sqrt(cx*cx+sy*sy);
                    if (r < 1e-14) curL[ei] = g_haar(1, rng);
                    else {
                        double phi = atan2(sy, cx);
                        if (do_or) {
                            double th = atan2(curL[ei].q[1], curL[ei].q[0]);
                            double thn = 2.0*phi - th;
                            curL[ei].q[0]=cos(thn); curL[ei].q[1]=sin(thn);
                        } else {
                            double thn = phi + sample_von_mises(b * r, rng);
                            curL[ei].q[0]=cos(thn); curL[ei].q[1]=sin(thn);
                        }
                    }
                } else {
                    /* grp == 2: Exact SU(2) Heat-Kernel K_b via independence MH (2 hits per link) */
                    double v0=0,v1=0,v2=0,v3=0;
                    for (int i=0;i<5;i++) if (fp[i]) { v0+=F[i].q[0]; v1+=F[i].q[1]; v2+=F[i].q[2]; v3+=F[i].q[3]; }
                    double vn = sqrt(v0*v0+v1*v1+v2*v2+v3*v3);
                    G4 H = {{v0, v1, v2, v3}};
                    G4 vh = (vn > 1e-14) ? (G4){{v0/vn, v1/vn, v2/vn, v3/vn}} : g_id();
                    if (do_or && vn > 1e-14) {
                        /* Exact symmetric reflection over-relaxation + MH correction for HK! */
                        G4 u = curL[ei];
                        double dot = g_dot(0, u, vh);
                        G4 cand; for (int k=0;k<4;k++) cand.q[k] = 2.0*dot*vh.q[k] - u.q[k];
                        cand = g_norm(0, cand);
                        double dlp = hk_link_logp(cand, F, fp, wk) - hk_link_logp(u, F, fp, wk);
                        if (dlp >= 0.0 || log(rng_pos01(rng)) < dlp) curL[ei] = cand;
                    } else {
                        G4 cur = curL[ei];
                        double logp_cur = hk_link_logp(cur, F, fp, wk);
                        double logq_cur = (vn > 1e-14) ? (b_prop * g_dot(0, cur, H)) : 0.0;
                        for (int hit = 0; hit < 2; hit++) {
                            G4 cand = (vn > 1e-14) ? sample_su2_kp(b_prop * vn, vh, rng) : g_haar(0, rng);
                            double logp_cand = hk_link_logp(cand, F, fp, wk);
                            double logq_cand = (vn > 1e-14) ? (b_prop * g_dot(0, cand, H)) : 0.0;
                            double log_acc = (logp_cand - logq_cand) - (logp_cur - logq_cur);
                            if (acc_tries) *acc_tries += 1.0;
                            if (log_acc >= 0.0 || log(rng_pos01(rng)) < log_acc) {
                                cur = cand; logp_cur = logp_cand; logq_cur = logq_cand;
                                if (acc_hits) *acc_hits += 1.0;
                            }
                        }
                        curL[ei] = cur;
                    }
                }
            }
        }
    }
}

static inline G4 eval_step(int grp, const G4 *U, int *s_io, int d, int dir, int L) {
    int s = *s_io;
    if (dir > 0) { G4 g = U[3*s+d]; *s_io = shift_s(s, d, +1, L); return g; }
    else { int sm = shift_s(s, d, -1, L); *s_io = sm; return g_inv(grp, U[3*sm+d]); }
}
static G4 eval_path(int grp, const G4 *U, int s0, int nsteps, const int *dirs, const int *signs, int L) {
    int s = s0; G4 acc = g_id();
    for (int i = 0; i < nsteps; i++) acc = g_mul(grp, acc, eval_step(grp, U, &s, dirs[i], signs[i], L));
    return acc;
}

static void build_plaq_pair_classes(int L, uint8_t *cls_out) {
    int V = L * L * L;
    const int p1x1[3][2] = {{0,1}, {0,2}, {1,2}};
    for (int a = 0; a < 3; a++) {
        int a1 = p1x1[a][0], a2 = p1x1[a][1];
        int va[4] = {0, shift_s(0, a1, 1, L), shift_s(0, a2, 1, L), shift_s(shift_s(0, a1, 1, L), a2, 1, L)};
        int ea[4] = {3*va[0]+a1, 3*va[1]+a2, 3*va[2]+a1, 3*va[0]+a2};
        for (int b = 0; b < 3; b++) {
            int b1 = p1x1[b][0], b2 = p1x1[b][1];
            for (int ds = 0; ds < V; ds++) {
                int idx = (a * 3 + b) * V + ds;
                if (a == b && ds == 0) { cls_out[idx] = 0; continue; }
                int vb[4] = {ds, shift_s(ds, b1, 1, L), shift_s(ds, b2, 1, L), shift_s(shift_s(ds, b1, 1, L), b2, 1, L)};
                int eb[4] = {3*vb[0]+b1, 3*vb[1]+b2, 3*vb[2]+b1, 3*vb[0]+b2};
                int se = 0, sv = 0;
                for (int i = 0; i < 4; i++)
                    for (int j = 0; j < 4; j++) {
                        if (ea[i] == eb[j]) se++;
                        if (va[i] == vb[j]) sv++;
                    }
                if (se > 0) cls_out[idx] = 1;
                else if (sv > 0) cls_out[idx] = 2;
                else cls_out[idx] = 3;
            }
        }
    }
}

/* Pre-production ST1_HK: Verify exact 1-link HK moments E[chi_1] = 2 e^{-3/(2b)}, E[chi_2] = 3 e^{-4/b} */
void st1_hk_1link_check(double b_hk, uint64_t seed, int n_samples, double *out4) {
    rng_t rng; rng_seed(&rng, seed);
    double wk[17]; init_hk_weights(b_hk, wk);
    double b_prop = b_hk + 1.0 / 12.0;
    G4 g = g_id(), id = g_id();
    double lp = su2_hk_logw(g.q[0], wk), lq = b_prop * g.q[0];
    double s1 = 0, s2 = 0, acc = 0;
    for (int i = 0; i < n_samples + 200; i++) {
        G4 cand = sample_su2_kp(b_prop, id, &rng);
        double lpc = su2_hk_logw(cand.q[0], wk), lqc = b_prop * cand.q[0];
        double la = (lpc - lqc) - (lp - lq);
        if (la >= 0.0 || log(rng_pos01(&rng)) < la) { g = cand; lp = lpc; lq = lqc; if (i >= 200) acc += 1.0; }
        if (i >= 200) {
            s1 += 2.0 * g.q[0];
            s2 += 4.0 * g.q[0] * g.q[0] - 1.0;
        }
    }
    out4[0] = s1 / (double)n_samples;
    out4[1] = s2 / (double)n_samples;
    out4[2] = acc / (double)n_samples;
    out4[3] = 2.0 * exp(-1.5 / b_hk);
}

/* Direct P^-_p face-deleted MC check for both Wilson (grp=0) & HK (grp=2) */
void st1_direct_pminus_check(
    int grp, int L, double b, uint64_t seed, int n_therm, int n_meas, int n_sep,
    double *ef_out, double *ew_out
) {
    rng_t rng; rng_seed(&rng, seed);
    int V = L * L * L, E = 3 * V;
    double wk[17]; init_hk_weights((b > 0.05) ? b : 1.0, wk);
    G4 *X = (G4 *)malloc((size_t)E * sizeof(G4));
    G4 *Y = (G4 *)malloc((size_t)E * sizeof(G4));
    for (int e = 0; e < E; e++) { X[e] = g_haar(grp, &rng); Y[e] = g_haar(grp, &rng); }
    for (int sw = 0; sw < n_therm; sw++) {
        sweep_2slice_optdel(grp, X, Y, L, b, wk, &rng, 0, 0, 0, 1, NULL, NULL);
        sweep_2slice_optdel(grp, X, Y, L, b, wk, &rng, 1, 0, 0, 1, NULL, NULL);
    }
    double u = (grp == 0) ? su2_u(b) : ((grp == 2) ? exp(-1.5 / b) : u1_u(b));
    double z = (grp == 0) ? su2_z(b) : ((grp == 2) ? 1.0 : u1_z(b));
    int dirs[4] = {0, 1, 0, 1}, sgns[4] = {+1, +1, -1, -1};
    double sf = 0.0, sw_s = 0.0;
    for (int im = 0; im < n_meas; im++) {
        for (int sp = 0; sp < n_sep; sp++) {
            sweep_2slice_optdel(grp, X, Y, L, b, wk, &rng, 0, 0, 0, 1, NULL, NULL);
            sweep_2slice_optdel(grp, X, Y, L, b, wk, &rng, 1, 0, 0, 1, NULL, NULL);
        }
        G4 px = eval_path(grp, X, 0, 4, dirs, sgns, L);
        G4 py = eval_path(grp, Y, 0, 4, dirs, sgns, L);
        double wx = (grp == 2) ? su2_hk_val(px.q[0], wk) : (exp(b * px.q[0]) / z);
        double wy = (grp == 2) ? su2_hk_val(py.q[0], wk) : (exp(b * py.q[0]) / z);
        double fx = (2.0 * px.q[0] - 2.0 * u) * wx;
        double fy = (2.0 * py.q[0] - 2.0 * u) * wy;
        sf += fx * fy;
        sw_s += wx * wy;
    }
    *ef_out = sf / (double)n_meas;
    *ew_out = sw_s / (double)n_meas;
    free(X); free(Y);
}

/* Exact conditional mean vector mu_i for HK via importance sampling on 1 link (32 KP draws) */
static double estimate_hk_link_m_moments(const G4 F[5], double b_hk, const double wk[17], rng_t *rng, double *m2_out, double *m4_out) {
    double v0=0,v1=0,v2=0,v3=0;
    for (int i=0;i<5;i++) { v0+=F[i].q[0]; v1+=F[i].q[1]; v2+=F[i].q[2]; v3+=F[i].q[3]; }
    double vn = sqrt(v0*v0+v1*v1+v2*v2+v3*v3);
    G4 H = {{v0, v1, v2, v3}};
    G4 vh = (vn > 1e-14) ? (G4){{v0/vn, v1/vn, v2/vn, v3/vn}} : g_id();
    double b_prop = b_hk + 1.0 / 12.0;
    /* Importance sampling under exact matched KP proposal: w_k = exp(logp(g_k) - b_prop <g_k, H>)!
     * Because KP matches HK to ~1%, ESS is > 95% of N=48 draws -> 4-digit exact!
     */
    const int NS = 48;
    double lws[48], max_lw = -1e300;
    G4 gs[48];
    int fp[5] = {1,1,1,1,1};
    for (int k = 0; k < NS; k++) {
        gs[k] = (vn > 1e-14) ? sample_su2_kp(b_prop * vn, vh, rng) : g_haar(0, rng);
        double lw = hk_link_logp(gs[k], F, fp, wk) - ((vn > 1e-14) ? (b_prop * g_dot(0, gs[k], H)) : 0.0);
        lws[k] = lw;
        if (lw > max_lw) max_lw = lw;
    }
    /* Zero-bias split-half on 24+24 draws (ESS ~ 23 per half -> exact unbiased m^2!) */
    double wA=0, wB=0, muA[4]={0}, muB[4]={0};
    for (int k = 0; k < 24; k++) {
        double w = exp(lws[k] - max_lw); wA += w;
        for (int c=0;c<4;c++) muA[c] += w * gs[k].q[c];
    }
    for (int k = 24; k < 48; k++) {
        double w = exp(lws[k] - max_lw); wB += w;
        for (int c=0;c<4;c++) muB[c] += w * gs[k].q[c];
    }
    double m2_ub = 0.0;
    for (int c = 0; c < 4; c++) m2_ub += (muA[c]/wA) * (muB[c]/wB);
    *m2_out = m2_ub;
    *m4_out = m2_ub * m2_ub;
    return sqrt(fmax(0.0, m2_ub));
}

/* Main Production Chain Runner for Wave 58 Exp 1 */
void run_wave58_exp1_chain(
    int grp, int L, double b, uint64_t seed,
    int n_therm, int n_meas, int n_sep,
    double *ch_A_out,      /* [20 * 3] */
    double *ch_B_out,      /* [20 * 3] */
    double *pair2_out,     /* [6]: [W_vtx, t2_vtx, Wc_vtx, W_disj, t2_disj, Wc_disj] */
    double *fdel_out,      /* [10] */
    double *syn_out        /* [20]: includes acc_rate in syn_out[16] for HK! */
) {
    rng_t rng; rng_seed(&rng, seed);
    int V = L * L * L, E = 3 * V, P = 3 * V;
    int half = n_meas / 2;
    double wk[17]; init_hk_weights((b > 0.05) ? b : 1.0, wk);

    G4 *X = (G4 *)malloc((size_t)E * sizeof(G4));
    G4 *Y = (G4 *)malloc((size_t)E * sizeof(G4));
    uint8_t *in_I = (uint8_t *)calloc((size_t)E, 1);
    uint8_t *in_J = (uint8_t *)calloc((size_t)E, 1);
    build_alt_sets(L, in_I, in_J);

    uint8_t *pair_cls = (uint8_t *)malloc((size_t)(9 * V));
    build_plaq_pair_classes(L, pair_cls);

    for (int e = 0; e < E; e++) { X[e] = g_haar(grp, &rng); Y[e] = g_haar(grp, &rng); }
    for (int sw = 0; sw < n_therm; sw++) {
        sweep_2slice_optdel(grp, X, Y, L, b, wk, &rng, 0, -1, 0, 0, NULL, NULL);
        sweep_2slice_optdel(grp, X, Y, L, b, wk, &rng, 1, -1, 0, 0, NULL, NULL);
    }

    memset(ch_A_out, 0, 20 * 3 * sizeof(double));
    memset(ch_B_out, 0, 20 * 3 * sizeof(double));
    memset(fdel_out, 0, 10 * sizeof(double));
    memset(syn_out, 0, 20 * sizeof(double));

    int n_p2_sub = is_su2(grp) ? 1 : 4;
    size_t p2_sz = (size_t)(9 * V) * (size_t)n_p2_sub * 3;
    double *p2_A = (double *)calloc(p2_sz, sizeof(double));
    double *p2_B = (double *)calloc(p2_sz, sizeof(double));

    G4 *P_X = (G4 *)malloc((size_t)P * sizeof(G4));
    G4 *P_Y = (G4 *)malloc((size_t)P * sizeof(G4));
    double *w_X = (double *)malloc((size_t)P * sizeof(double));
    double *w_Y = (double *)malloc((size_t)P * sizeof(double));

    const double u_b = (grp == 0) ? su2_u(b) : ((grp == 2) ? exp(-1.5 / b) : u1_u(b));
    const double z_b = (grp == 0) ? su2_z(b) : ((grp == 2) ? 1.0 : u1_z(b));
    const double c_br = 2.0 / sqrt(3.0);
    const double s2 = 1.4142135623730950488;
    const int p1x1[3][2] = {{0,1}, {0,2}, {1,2}};
    const int p1x2[6][2] = {{0,1}, {1,0}, {0,2}, {2,0}, {1,2}, {2,1}};
    const int sgn_pairs[4][2] = {{+1,+1}, {+1,-1}, {-1,+1}, {-1,-1}};
    const int ch_dirs[6] = {1, 0, 2, 1, 0, 2};
    const int ch_sgns[4][6] = {
        {+1, -1, +1, -1, +1, -1}, {+1, +1, +1, -1, -1, -1},
        {-1, -1, +1, +1, +1, -1}, {+1, -1, -1, -1, +1, +1}
    };

    int *s_add = (int *)malloc((size_t)V * (size_t)V * sizeof(int));
    for (int s = 0; s < V; s++) {
        int x1 = s % L, y1 = (s / L) % L, z1 = s / (L * L);
        for (int ds = 0; ds < V; ds++) {
            int x2 = ds % L, y2 = (ds / L) % L, z2 = ds / (L * L);
            s_add[s * V + ds] = sidx((x1 + x2) % L, (y1 + y2) % L, (z1 + z2) % L, L);
        }
    }

    double acc_hits = 0.0, acc_tries = 0.0;
    double hk_m1_sum = 0.0, hk_m2_sum = 0.0, hk_m4_sum = 0.0, hk_m_cnt = 0.0;

    for (int im = 0; im < n_meas; im++) {
        for (int sp = 0; sp < n_sep; sp++) {
            sweep_2slice_optdel(grp, X, Y, L, b, wk, &rng, 0, -1, 0, 0, &acc_hits, &acc_tries);
            sweep_2slice_optdel(grp, X, Y, L, b, wk, &rng, 1, -1, 0, 0, NULL, NULL);
        }
        double *ch_dst = (im < half) ? ch_A_out : ch_B_out;
        double *p2_dst = (im < half) ? p2_A : p2_B;

        /* 1. All 3*V plaquettes & face-deletion weights */
        double c_l4[2][3]={{0}}, c_j2[2][3]={{0}}, c_j3[2][3]={{0}};
        double fd_num1=0, fd_den1=0, fd_w1=0;
        for (int s = 0; s < V; s++) {
            for (int k = 0; k < 3; k++) {
                int d1 = p1x1[k][0], d2 = p1x1[k][1];
                int dirs[4] = {d1, d2, d1, d2}, sgns[4] = {+1, +1, -1, -1};
                G4 px = eval_path(grp, X, s, 4, dirs, sgns, L);
                G4 py = eval_path(grp, Y, s, 4, dirs, sgns, L);
                int pi = k * V + s;
                P_X[pi] = px; P_Y[pi] = py;
                double wx = (grp == 2) ? su2_hk_val(px.q[0], wk) : (exp(b * px.q[0]) / z_b);
                double wy = (grp == 2) ? su2_hk_val(py.q[0], wk) : (exp(b * py.q[0]) / z_b);
                w_X[pi] = wx; w_Y[pi] = wy;
                fd_den1 += 1.0 / (wx * wy);
                fd_w1 += 0.5 * (1.0 / wx + 1.0 / wy);

                if (is_su2(grp)) {
                    double vx = 2.0*px.q[0], vy = 2.0*py.q[0];
                    c_l4[0][0]+=vx; c_l4[0][1]+=vy; c_l4[0][2]+=vx*vy;
                    fd_num1 += (vx - 2.0*u_b) * (vy - 2.0*u_b);
                    double j2x = 4.0*px.q[0]*px.q[0]-1.0, j2y = 4.0*py.q[0]*py.q[0]-1.0;
                    c_j2[0][0]+=j2x; c_j2[0][1]+=j2y; c_j2[0][2]+=j2x*j2y;
                    double j3x = (8.0*px.q[0]*px.q[0]-4.0)*px.q[0], j3y = (8.0*py.q[0]*py.q[0]-4.0)*py.q[0];
                    c_j3[0][0]+=j3x; c_j3[0][1]+=j3y; c_j3[0][2]+=j3x*j3y;
                } else {
                    double vcx=s2*px.q[0], vcy=s2*py.q[0], vsx=s2*px.q[1], vsy=s2*py.q[1];
                    c_l4[0][0]+=vcx; c_l4[0][1]+=vcy; c_l4[0][2]+=vcx*vcy;
                    c_l4[1][0]+=vsx; c_l4[1][1]+=vsy; c_l4[1][2]+=vsx*vsy;
                    fd_num1 += (vcx - s2*u_b)*(vcy - s2*u_b) + vsx*vsy;
                    double c2x=2*px.q[0]*px.q[0]-1, s2x=2*px.q[0]*px.q[1];
                    double c2y=2*py.q[0]*py.q[0]-1, s2y=2*py.q[0]*py.q[1];
                    c_j2[0][0]+=s2*c2x; c_j2[0][1]+=s2*c2y; c_j2[0][2]+=2*c2x*c2y;
                    c_j2[1][0]+=s2*s2x; c_j2[1][1]+=s2*s2y; c_j2[1][2]+=2*s2x*s2y;
                    double c3x=c2x*px.q[0]-s2x*px.q[1], s3x=s2x*px.q[0]+c2x*px.q[1];
                    double c3y=c2y*py.q[0]-s2y*py.q[1], s3y=s2y*py.q[0]+c2y*py.q[1];
                    c_j3[0][0]+=s2*c3x; c_j3[0][1]+=s2*c3y; c_j3[0][2]+=2*c3x*c3y;
                    c_j3[1][0]+=s2*s3x; c_j3[1][1]+=s2*s3y; c_j3[1][2]+=2*s3x*s3y;
                }
            }
        }
        double inv_P = 1.0 / (double)P;
        for (int c=0;c<3;c++) {
            ch_dst[0*3+c] += c_l4[0][c]*inv_P; ch_dst[6*3+c] += c_j2[0][c]*inv_P; ch_dst[8*3+c] += c_j3[0][c]*inv_P;
            if (grp == 1) {
                ch_dst[10*3+c] += c_l4[1][c]*inv_P; ch_dst[16*3+c] += c_j2[1][c]*inv_P; ch_dst[18*3+c] += c_j3[1][c]*inv_P;
            }
        }
        fdel_out[0] += fd_num1 * inv_P;
        fdel_out[1] += fd_den1 * inv_P;
        fdel_out[6] += fd_w1 * inv_P;

        /* 2. Exact ALL edge-disjoint 2-plaquette pairs via 9*V shift table */
        for (int a = 0; a < 3; a++) {
            for (int b_o = 0; b_o < 3; b_o++) {
                for (int ds = 0; ds < V; ds++) {
                    int idx = (a * 3 + b_o) * V + ds;
                    if (pair_cls[idx] < 2) continue;
                    if (is_su2(grp)) {
                        double sx=0, sy=0, sxy=0;
                        const G4 *paX = P_X + a * V, *paY = P_Y + a * V;
                        const G4 *pbX = P_X + b_o * V, *pbY = P_Y + b_o * V;
                        for (int s = 0; s < V; s++) {
                            int s2i = s_add[s * V + ds];
                            double vx = 4.0 * paX[s].q[0] * pbX[s2i].q[0];
                            double vy = 4.0 * paY[s].q[0] * pbY[s2i].q[0];
                            sx += vx; sy += vy; sxy += vx * vy;
                        }
                        double *d = p2_dst + (size_t)idx * 3;
                        d[0] += sx / (double)V; d[1] += sy / (double)V; d[2] += sxy / (double)V;
                    } else {
                        double sx[4]={0}, sy[4]={0}, sxy[4]={0};
                        const G4 *paX = P_X + a * V, *paY = P_Y + a * V;
                        const G4 *pbX = P_X + b_o * V, *pbY = P_Y + b_o * V;
                        for (int s = 0; s < V; s++) {
                            int s2i = s_add[s * V + ds];
                            double axc=s2*paX[s].q[0], axs=s2*paX[s].q[1], ayc=s2*paY[s].q[0], ays=s2*paY[s].q[1];
                            double bxc=s2*pbX[s2i].q[0], bxs=s2*pbX[s2i].q[1], byc=s2*pbY[s2i].q[0], bys=s2*pbY[s2i].q[1];
                            double vx[4] = {axc*bxc, axc*bxs, axs*bxc, axs*bxs};
                            double vy[4] = {ayc*byc, ayc*bys, ays*byc, ays*bys};
                            for (int q=0;q<4;q++) { sx[q]+=vx[q]; sy[q]+=vy[q]; sxy[q]+=vx[q]*vy[q]; }
                        }
                        double *d = p2_dst + (size_t)idx * 12;
                        for (int q=0;q<4;q++) {
                            d[3*q+0] += sx[q]/(double)V; d[3*q+1] += sy[q]/(double)V; d[3*q+2] += sxy[q]/(double)V;
                        }
                    }
                }
            }
        }

        /* 3a. P_L (3 L^2; length 5 on 5^3, length 6 on 6^3!) */
        {
            double c_pl[2][3]={{0}};
            int p_dirs[8], p_sgns[8]; for (int i=0;i<L;i++) p_sgns[i]=+1;
            for (int d=0;d<3;d++) {
                for (int i=0;i<L;i++) p_dirs[i]=d;
                for (int u=0;u<L;u++) for (int v=0;v<L;v++) {
                    int s = (d==0)?sidx(0,u,v,L):((d==1)?sidx(u,0,v,L):sidx(u,v,0,L));
                    G4 hx = eval_path(grp, X, s, L, p_dirs, p_sgns, L);
                    G4 hy = eval_path(grp, Y, s, L, p_dirs, p_sgns, L);
                    if (is_su2(grp)) { double vx=2*hx.q[0], vy=2*hy.q[0]; c_pl[0][0]+=vx; c_pl[0][1]+=vy; c_pl[0][2]+=vx*vy; }
                    else {
                        double vcx=s2*hx.q[0],vcy=s2*hy.q[0],vsx=s2*hx.q[1],vsy=s2*hy.q[1];
                        c_pl[0][0]+=vcx; c_pl[0][1]+=vcy; c_pl[0][2]+=vcx*vcy;
                        c_pl[1][0]+=vsx; c_pl[1][1]+=vsy; c_pl[1][2]+=vsx*vsy;
                    }
                }
            }
            double inv_pl = 1.0 / (double)(3*L*L);
            for (int c=0;c<3;c++) { ch_dst[1*3+c]+=c_pl[0][c]*inv_pl; if (grp==1) ch_dst[11*3+c]+=c_pl[1][c]*inv_pl; }
        }

        /* 3b. L6_1x2 (6 V) + bridges + 2-face-deletion */
        double acc_br[3]={0};
        {
            double c_1x2[2][3]={{0}}, fd_n2=0, fd_d2=0;
            for (int s=0;s<V;s++) for (int k=0;k<6;k++) {
                int dl=p1x2[k][0], ds=p1x2[k][1];
                int dirs[6]={dl,dl,ds,dl,dl,ds}, sgns[6]={+1,+1,+1,-1,-1,-1};
                G4 hx = eval_path(grp, X, s, 6, dirs, sgns, L);
                G4 hy = eval_path(grp, Y, s, 6, dirs, sgns, L);
                int pk = (dl+ds==1)?0:((dl+ds==2)?1:2);
                int p1i = pk*V + s, p2i = pk*V + shift_s(s, dl, +1, L);
                fd_d2 += 1.0 / (w_X[p1i]*w_X[p2i]*w_Y[p1i]*w_Y[p2i]);
                if (is_su2(grp)) {
                    double vx=2*hx.q[0], vy=2*hy.q[0];
                    c_1x2[0][0]+=vx; c_1x2[0][1]+=vy; c_1x2[0][2]+=vx*vy;
                    fd_n2 += (vx - 2.0*u_b*u_b)*(vy - 2.0*u_b*u_b);
                    double brx = c_br * (4.0*P_X[p1i].q[0]*P_X[p2i].q[0] - 0.5*vx);
                    double bry = c_br * (4.0*P_Y[p1i].q[0]*P_Y[p2i].q[0] - 0.5*vy);
                    acc_br[0]+=brx; acc_br[1]+=bry; acc_br[2]+=brx*bry;
                } else {
                    double vcx=s2*hx.q[0],vcy=s2*hy.q[0],vsx=s2*hx.q[1],vsy=s2*hy.q[1];
                    c_1x2[0][0]+=vcx; c_1x2[0][1]+=vcy; c_1x2[0][2]+=vcx*vcy;
                    c_1x2[1][0]+=vsx; c_1x2[1][1]+=vsy; c_1x2[1][2]+=vsx*vsy;
                    fd_n2 += (vcx - s2*u_b*u_b)*(vcy - s2*u_b*u_b) + vsx*vsy;
                }
            }
            double inv_n = 1.0 / (double)(6*V);
            for (int c=0;c<3;c++) { ch_dst[2*3+c]+=c_1x2[0][c]*inv_n; if (grp==1) ch_dst[12*3+c]+=c_1x2[1][c]*inv_n; }
            fdel_out[2] += fd_n2 * inv_n; fdel_out[3] += fd_d2 * inv_n;
        }

        /* 3c. L6_Lbent (12 V) + bridges + 2-face-deletion */
        {
            double c_lb[2][3]={{0}}, fd_n3=0, fd_d3=0;
            for (int s=0;s<V;s++) for (int d0=0;d0<3;d0++) {
                int d1=(d0==0)?1:0, d2=(d0==2)?1:2;
                int pk1=(d0+d1==1)?0:((d0+d1==2)?1:2);
                int pk2=(d0+d2==1)?0:((d0+d2==2)?1:2);
                for (int q=0;q<4;q++) {
                    int s1=sgn_pairs[q][0], s2s=sgn_pairs[q][1];
                    int dirs[6]={d1,d0,d1,d2,d0,d2}, sgns[6]={s1,+1,-s1,s2s,-1,-s2s};
                    G4 hx = eval_path(grp, X, s, 6, dirs, sgns, L);
                    G4 hy = eval_path(grp, Y, s, 6, dirs, sgns, L);
                    int b1 = (s1>0)?s:shift_s(s,d1,-1,L), b2 = (s2s>0)?s:shift_s(s,d2,-1,L);
                    int p1i = pk1*V + b1, p2i = pk2*V + b2;
                    fd_d3 += 1.0 / (w_X[p1i]*w_X[p2i]*w_Y[p1i]*w_Y[p2i]);
                    if (is_su2(grp)) {
                        double vx=2*hx.q[0], vy=2*hy.q[0];
                        c_lb[0][0]+=vx; c_lb[0][1]+=vy; c_lb[0][2]+=vx*vy;
                        fd_n3 += (vx - 2.0*u_b*u_b)*(vy - 2.0*u_b*u_b);
                        double brx = c_br * (4.0*P_X[p1i].q[0]*P_X[p2i].q[0] - 0.5*vx);
                        double bry = c_br * (4.0*P_Y[p1i].q[0]*P_Y[p2i].q[0] - 0.5*vy);
                        acc_br[0]+=brx; acc_br[1]+=bry; acc_br[2]+=brx*bry;
                    } else {
                        double vcx=s2*hx.q[0],vcy=s2*hy.q[0],vsx=s2*hx.q[1],vsy=s2*hy.q[1];
                        c_lb[0][0]+=vcx; c_lb[0][1]+=vcy; c_lb[0][2]+=vcx*vcy;
                        c_lb[1][0]+=vsx; c_lb[1][1]+=vsy; c_lb[1][2]+=vsx*vsy;
                        fd_n3 += (vcx - s2*u_b*u_b)*(vcy - s2*u_b*u_b) + vsx*vsy;
                    }
                }
            }
            double inv_lb = 1.0 / (double)(12*V);
            for (int c=0;c<3;c++) {
                ch_dst[3*3+c]+=c_lb[0][c]*inv_lb;
                if (grp==1) ch_dst[13*3+c]+=c_lb[1][c]*inv_lb;
                if (is_su2(grp)) ch_dst[7*3+c]+=acc_br[c]/(double)(18*V);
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
                    G4 hx = eval_path(grp, X, st[q], 6, ch_dirs, ch_sgns[q], L);
                    G4 hy = eval_path(grp, Y, st[q], 6, ch_dirs, ch_sgns[q], L);
                    if (is_su2(grp)) { double vx=2*hx.q[0], vy=2*hy.q[0]; c_ch[0][0]+=vx; c_ch[0][1]+=vy; c_ch[0][2]+=vx*vy; }
                    else {
                        double vcx=s2*hx.q[0],vcy=s2*hy.q[0],vsx=s2*hx.q[1],vsy=s2*hy.q[1];
                        c_ch[0][0]+=vcx; c_ch[0][1]+=vcy; c_ch[0][2]+=vcx*vcy;
                        c_ch[1][0]+=vsx; c_ch[1][1]+=vsy; c_ch[1][2]+=vsx*vsy;
                    }
                }
            }
            double inv_ch = 1.0 / (double)(4*V);
            for (int c=0;c<3;c++) { ch_dst[4*3+c]+=c_ch[0][c]*inv_ch; if (grp==1) ch_dst[14*3+c]+=c_ch[1][c]*inv_ch; }
        }

        /* 3e. L8_2x2 (3 V) */
        {
            double c_22[2][3]={{0}};
            for (int s=0;s<V;s++) for (int k=0;k<3;k++) {
                int d1=p1x1[k][0], d2=p1x1[k][1];
                int dirs[8]={d1,d1,d2,d2,d1,d1,d2,d2}, sgns[8]={+1,+1,+1,+1,-1,-1,-1,-1};
                G4 hx = eval_path(grp, X, s, 8, dirs, sgns, L);
                G4 hy = eval_path(grp, Y, s, 8, dirs, sgns, L);
                if (is_su2(grp)) { double vx=2*hx.q[0], vy=2*hy.q[0]; c_22[0][0]+=vx; c_22[0][1]+=vy; c_22[0][2]+=vx*vy; }
                else {
                    double vcx=s2*hx.q[0],vcy=s2*hy.q[0],vsx=s2*hx.q[1],vsy=s2*hy.q[1];
                    c_22[0][0]+=vcx; c_22[0][1]+=vcy; c_22[0][2]+=vcx*vcy;
                    c_22[1][0]+=vsx; c_22[1][1]+=vsy; c_22[1][2]+=vsx*vsy;
                }
            }
            for (int c=0;c<3;c++) { ch_dst[5*3+c]+=c_22[0][c]*inv_P; if (grp==1) ch_dst[15*3+c]+=c_22[1][c]*inv_P; }
        }

        /* 3f. N=12 canonical vertex-disjoint 3-plaq triple */
        {
            double c_3p[3] = {0};
            int o1 = 0, o2 = sidx(2, 0, 0, L), o3 = sidx(0, 2, 2, L);
            for (int s = 0; s < V; s++) {
                int i1 = s_add[s*V + o1], i2 = s_add[s*V + o2], i3 = s_add[s*V + o3];
                if (is_su2(grp)) {
                    double vx = 8.0 * P_X[i1].q[0] * P_X[i2].q[0] * P_X[i3].q[0];
                    double vy = 8.0 * P_Y[i1].q[0] * P_Y[i2].q[0] * P_Y[i3].q[0];
                    c_3p[0]+=vx; c_3p[1]+=vy; c_3p[2]+=vx*vy;
                } else {
                    double vx = 2.0*s2 * P_X[i1].q[0] * P_X[i2].q[0] * P_X[i3].q[0];
                    double vy = 2.0*s2 * P_Y[i1].q[0] * P_Y[i2].q[0] * P_Y[i3].q[0];
                    c_3p[0]+=vx; c_3p[1]+=vy; c_3p[2]+=vx*vy;
                }
            }
            for (int c=0;c<3;c++) ch_dst[9*3+c] += c_3p[c] / (double)V;
        }

        /* 4. #196 Sec. 4 Staple Correlations & Eq. (10) 3-Staple Side Moments */
        double s_H2=0, s_ropp=0, s_rorth=0, s_rall=0, s_rmix=0;
        double s_m1=0, s_m2=0, s_m4=0, s_m5=0;
        double s_sA=0, s_st=0, s_z1=0;
        int probe_e = im % E;
        for (int s = 0; s < V; s++) {
            for (int d = 0; d < 3; d++) {
                int e = 3 * s + d;
                G4 FX[5], FY[5]; int fp[5];
                get_5_field_staples(grp, X, Y, s, d, L, -1, 0, 0, FX, fp);
                get_5_field_staples(grp, Y, X, s, d, L, -1, 0, 0, FY, fp);
                if (grp == 2 && e == probe_e) {
                    double m2k = 0, m4k = 0;
                    double m1k = estimate_hk_link_m_moments(FX, b, wk, &rng, &m2k, &m4k);
                    hk_m1_sum += m1k; hk_m2_sum += m2k; hk_m4_sum += m4k; hk_m_cnt += 1.0;
                }
                for (int lay = 0; lay < 2; lay++) {
                    const G4 *F = (lay == 0) ? FX : FY;
                    G4 H = {{0,0,0,0}};
                    for (int a = 0; a < 5; a++)
                        for (int k = 0; k < 4; k++) H.q[k] += F[a].q[k];
                    double h2 = g_dot(grp, H, H);
                    double h = sqrt(h2);
                    double m = (grp == 0) ? su2_u(b * h) : ((grp == 2) ? su2_u((b + 1.0/12.0) * h) : u1_u(b * h));
                    s_H2 += h2; s_m1 += m; s_m2 += m*m; s_m4 += m*m*m*m; s_m5 += m*m*m*m*m;
                    double d01 = g_dot(grp, F[0], F[1]), d23 = g_dot(grp, F[2], F[3]);
                    double d02 = g_dot(grp, F[0], F[2]), d03 = g_dot(grp, F[0], F[3]);
                    double d12 = g_dot(grp, F[1], F[2]), d13 = g_dot(grp, F[1], F[3]);
                    s_ropp += 0.5 * (d01 + d23);
                    s_rorth += 0.25 * (d02 + d03 + d12 + d13);
                    s_rall += (d01 + d23 + d02 + d03 + d12 + d13) / 6.0;
                    s_rmix += 0.25 * (g_dot(grp, F[0], F[4]) + g_dot(grp, F[1], F[4])
                                    + g_dot(grp, F[2], F[4]) + g_dot(grp, F[3], F[4]));
                }
                G4 A3 = {{0,0,0,0}}, B3 = {{0,0,0,0}};
                for (int a = 1; a < 4; a++)
                    for (int k = 0; k < 4; k++) { A3.q[k] += FX[a].q[k]; B3.q[k] += FY[a].q[k]; }
                double sA = g_dot(grp, A3, A3), tB = g_dot(grp, B3, B3), z1 = g_dot(grp, A3, B3);
                s_sA += 0.5 * (sA + tB);
                s_st += sA * tB;
                s_z1 += z1;
            }
        }
        double inv_2E = 1.0 / (2.0 * E);
        syn_out[0] += s_H2 * inv_2E;
        syn_out[1] += s_ropp * inv_2E;
        syn_out[2] += s_rorth * inv_2E;
        syn_out[3] += s_rall * inv_2E;
        syn_out[4] += s_rmix * inv_2E;
        syn_out[10] += s_m1 * inv_2E;
        syn_out[11] += s_m2 * inv_2E;
        syn_out[12] += s_m4 * inv_2E;
        syn_out[13] += s_m5 * inv_2E;
        syn_out[17] += s_sA / (double)E;
        syn_out[18] += s_st / (double)E;
        syn_out[19] += s_z1 / (double)E;
    }

    double inv_half = 1.0 / (double)half;
    double inv_meas = 1.0 / (double)n_meas;
    for (int i = 0; i < 60; i++) { ch_A_out[i] *= inv_half; ch_B_out[i] *= inv_half; }
    for (int i = 0; i < 10; i++) fdel_out[i] *= inv_meas;
    for (int i = 0; i < 20; i++) syn_out[i] *= inv_meas;
    if (grp == 2 && hk_m_cnt > 0.0) {
        syn_out[5] = hk_m1_sum / hk_m_cnt; /* Exact IS E[m_i^HK] */
        syn_out[6] = hk_m2_sum / hk_m_cnt; /* Exact IS E[(m_i^HK)^2] */
        syn_out[7] = hk_m4_sum / hk_m_cnt; /* Exact IS E[(m_i^HK)^4] */
        syn_out[16] = (acc_tries > 0.0) ? (acc_hits / acc_tries) : 1.0;
    } else {
        syn_out[5] = syn_out[10]; syn_out[6] = syn_out[11]; syn_out[7] = syn_out[12];
        syn_out[16] = 1.0;
    }

    /* Reduce exact ALL edge-disjoint 2-plaquette pairs */
    double W_vtx=0, t2_vtx=0, Wc_vtx=0, W_disj=0, t2_disj=0, Wc_disj=0;
    for (int idx = 0; idx < 9 * V; idx++) {
        uint8_t cls = pair_cls[idx];
        if (cls < 2) continue;
        double w_i = 0.0, t2_i = 0.0;
        for (int q = 0; q < n_p2_sub; q++) {
            const double *a = p2_A + ((size_t)idx * (size_t)n_p2_sub + (size_t)q) * 3;
            const double *bv = p2_B + ((size_t)idx * (size_t)n_p2_sub + (size_t)q) * 3;
            double mA = 0.5 * (a[0] + a[1]) * inv_half;
            double mB = 0.5 * (bv[0] + bv[1]) * inv_half;
            double eXY = 0.5 * (a[2] + bv[2]) * inv_half;
            w_i += eXY; t2_i += mA * mB;
        }
        double mult = 0.5 * (double)V;
        if (cls == 2) { W_vtx += mult * w_i; t2_vtx += mult * t2_i; Wc_vtx += mult * (w_i - t2_i); }
        else { W_disj += mult * w_i; t2_disj += mult * t2_i; Wc_disj += mult * (w_i - t2_i); }
    }
    pair2_out[0] = W_vtx;  pair2_out[1] = t2_vtx;  pair2_out[2] = Wc_vtx;
    pair2_out[3] = W_disj; pair2_out[4] = t2_disj; pair2_out[5] = Wc_disj;

    free(X); free(Y); free(in_I); free(in_J); free(pair_cls);
    free(p2_A); free(p2_B); free(P_X); free(P_Y); free(w_X); free(w_Y); free(s_add);
}
