/*
 * _wave66_omega_channels_kernel.c
 * ===============================
 * Wave 66 EXP 1 (Route F — Agent 6): Exact 6^3 b_W = 1.020 (and b_HK = 0.928) Channel & Residual Anatomy for Omega* Closeout!
 *
 *   1. EXP 1.1 — Exact Single-Slice #208 Tilted Magnetic Law nu (L^2 dmu):
 *        - Joint 152-channel Gram (6 B_4 + 12 B_8 + 4 Chair chi_ch + 4 Chair N_ch + 126 #215 N_gamma),
 *          rotated Phi, split-half zero-bias CV (both spectral norm & Gershgorin row sum)!
 *        - Full #222 K_0 211-channel Gram (4 Chairs + ALL 207 Octagons, rotated Phi * chi_gamma)!
 *        - Baseline 3-channel Z_p calibration check (asserts beta_op ~ 0.00330 at b_W = 1.020)!
 *   2. EXP 1.2 — Exact 2-Slice Open-Law Magnitudes of Remaining #221 / #222 Classes (in #220 lambda units!):
 *        - Exact D, T, Qexc_sq/D, dressed traces & exact vacuum overlaps of (B_4, B_8, Chair chi/N, N_gamma);
 *        - ALL edge-disjoint 6x6 pairs (|k|=12) across ALL 25 length-6 classes (6 rect + 12 Lbent + 4 chair + 3 wrap6)
 *          via exact complex 3D-DFT cross-correlation (verified against brute-force to <1e-12 in Phase 0!);
 *        - ALL deg-4 Figure-8 orthogonal contractions Psi_1 = (-4/sqrt(3))*(a.b) at |k|=8, 10, 12;
 *        - ALL j=1-rung Theta graphs Psi_theta = (1/sqrt(3))*(2 chi_1(P1 R^-1) chi_1(P2 R^-1) - chi_1(P1 P2^-1))
 *          at |k|=8, 10, 12;
 *        - ALL j=1 spin-1 simple cycles chi_adj = chi_1^2 - 1 at |k|=8 (648 sq) & |k|=12 (all 4,860 L=6!).
 *   3. Supports BOTH pure Wilson (is_hk=0) AND exact 4D Heat-Kernel K_b (is_hk=1, b_HK=0.928)!
 *   4. Phase 0 exact Haar-orthonormality, gauge-invariance, and 3D-DFT brute-force self-tests!
 *
 * STRICTLY INSIDE /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp/
 * Compile:
 *   cc -O3 -march=native -shared -fPIC -Wall -Wextra -Werror \
 *      -o _wave66_omega_channels_kernel.so _wave66_omega_channels_kernel.c -lm
 */

#include <math.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

/* ==================== Xoshiro256** PRNG ==================== */
typedef struct { uint64_t s[4]; } rng_t;
static inline uint64_t rotl64(uint64_t x, int k) { return (x << k) | (x >> (64 - k)); }
static inline uint64_t rng_u64(rng_t *r) {
    uint64_t res = rotl64(r->s[1] * 5ULL, 7) * 9ULL;
    uint64_t t = r->s[1] << 17;
    r->s[2] ^= r->s[0]; r->s[3] ^= r->s[1]; r->s[1] ^= r->s[2]; r->s[0] ^= r->s[3];
    r->s[2] ^= t; r->s[3] = rotl64(r->s[3], 45);
    return res;
}
static void rng_seed(rng_t *r, uint64_t seed) {
    for (int i = 0; i < 4; i++) {
        seed += 0x9e3779b97f4a7c15ULL;
        uint64_t z = seed;
        z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
        z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
        r->s[i] = z ^ (z >> 31);
    }
}
static inline double rng_dbl(rng_t *r) { return ((double)(rng_u64(r) >> 11)) * (1.0 / 9007199254740992.0); }

/* ==================== SU(2) Quaternion Ops ==================== */
static inline void q_id(double q[4]) { q[0]=1.0; q[1]=0.0; q[2]=0.0; q[3]=0.0; }
static inline void q_mul(const double a[4], const double b[4], double out[4]) {
    double w = a[0]*b[0] - a[1]*b[1] - a[2]*b[2] - a[3]*b[3];
    double x = a[0]*b[1] + a[1]*b[0] + a[2]*b[3] - a[3]*b[2];
    double y = a[0]*b[2] - a[1]*b[3] + a[2]*b[0] + a[3]*b[1];
    double z = a[0]*b[3] + a[1]*b[2] - a[2]*b[1] + a[3]*b[0];
    out[0]=w; out[1]=x; out[2]=y; out[3]=z;
}
static inline void q_mul_dag(const double a[4], const double b[4], double out[4]) {
    double w =  a[0]*b[0] + a[1]*b[1] + a[2]*b[2] + a[3]*b[3];
    double x = -a[0]*b[1] + a[1]*b[0] - a[2]*b[3] + a[3]*b[2];
    double y = -a[0]*b[2] + a[1]*b[3] + a[2]*b[0] - a[3]*b[1];
    double z = -a[0]*b[3] - a[1]*b[2] + a[2]*b[1] + a[3]*b[0];
    out[0]=w; out[1]=x; out[2]=y; out[3]=z;
}
static inline void q_dag_mul(const double a[4], const double b[4], double out[4]) {
    double w =  a[0]*b[0] + a[1]*b[1] + a[2]*b[2] + a[3]*b[3];
    double x =  a[0]*b[1] - a[1]*b[0] - a[2]*b[3] + a[3]*b[2];
    double y =  a[0]*b[2] + a[1]*b[3] - a[2]*b[0] - a[3]*b[1];
    double z =  a[0]*b[3] - a[1]*b[2] + a[2]*b[1] - a[3]*b[0];
    out[0]=w; out[1]=x; out[2]=y; out[3]=z;
}
static inline void q_rand(rng_t *r, double q[4]) {
    for (;;) {
        double u1=2.0*rng_dbl(r)-1.0, u2=2.0*rng_dbl(r)-1.0;
        double s1=u1*u1+u2*u2; if (s1>=1.0 || s1<1e-30) continue;
        double u3=2.0*rng_dbl(r)-1.0, u4=2.0*rng_dbl(r)-1.0;
        double s2=u3*u3+u4*u4; if (s2>=1.0 || s2<1e-30) continue;
        double f=sqrt((1.0-s1)/s2);
        q[0]=u1; q[1]=u2; q[2]=u3*f; q[3]=u4*f; return;
    }
}

/* Exact SU(2) Heat-Kernel K_b(tau) = sum_{j=0}^{20} (j+1) exp(-j(j+2)/(2b)) U_j(tau) */
static double su2_hk_eval(double tau, double b_hk) {
    if (b_hk <= 1e-12) return 1.0;
    double inv2b = 0.5 / b_hk;
    double um2 = 1.0, um1 = 2.0 * tau;
    double sum = 1.0 + 2.0 * exp(-3.0 * inv2b) * um1;
    for (int j = 2; j <= 20; j++) {
        double uj = 2.0 * tau * um1 - um2;
        double cj = exp(-(double)(j * (j + 2)) * inv2b);
        sum += (double)(j + 1) * cj * uj;
        um2 = um1; um1 = uj;
        if (cj < 1e-17) break;
    }
    return (sum > 1e-300) ? sum : 1e-300;
}
static inline double su2_hk_log(double tau, double b_hk) { return log(su2_hk_eval(tau, b_hk)); }

/* Exact Kennedy-Pendleton heatbath for exp(kappa * dot(U, S)) = exp((kappa/2) * Re Tr(U S^dag)) */
static void su2_heatbath(double kappa, const double S[4], rng_t *r, double U[4]) {
    double a = sqrt(S[0]*S[0] + S[1]*S[1] + S[2]*S[2] + S[3]*S[3]);
    double alpha = kappa * a;
    if (alpha < 1e-12) { q_rand(r, U); return; }
    double x0;
    if (alpha > 1.5) {
        for (;;) {
            double r1=rng_dbl(r), r2=rng_dbl(r), r3=rng_dbl(r);
            if (r1<1e-16) r1=1e-16;
            if (r2<1e-16) r2=1e-16;
            double lam2 = -(log(r1) + log(r2)*cos(2.0*M_PI*r3)*cos(2.0*M_PI*r3)) / (2.0*alpha);
            if (lam2 > 1.0) continue;
            double r4 = rng_dbl(r);
            if (r4*r4 <= 1.0 - lam2) { x0 = 1.0 - 2.0*lam2; break; }
        }
    } else {
        double ea = exp(alpha), ema = exp(-alpha);
        for (;;) {
            double u = rng_dbl(r);
            x0 = log(ema + u*(ea - ema)) / alpha;
            if (x0 > 1.0) x0 = 1.0;
            if (x0 < -1.0) x0 = -1.0;
            if (rng_dbl(r) <= sqrt(fmax(0.0, 1.0 - x0*x0))) break;
        }
    }
    double sr = sqrt(fmax(0.0, 1.0 - x0*x0));
    double cz = 2.0*rng_dbl(r) - 1.0, sz = sqrt(fmax(0.0, 1.0 - cz*cz)), ph = 2.0*M_PI*rng_dbl(r);
    double h[4] = {x0, sr*sz*cos(ph), sr*sz*sin(ph), sr*cz};
    double inv_a = 1.0 / a;
    double V[4] = {S[0]*inv_a, S[1]*inv_a, S[2]*inv_a, S[3]*inv_a};
    q_mul(h, V, U);
}

/* ==================== 3D Torus Helpers ==================== */
static inline int shift3(int s, int dir, int sgn, int L) {
    int z = s % L, y = (s/L) % L, x = s / (L*L);
    if (dir == 0) x = (x + sgn + L) % L;
    else if (dir == 1) y = (y + sgn + L) % L;
    else z = (z + sgn + L) % L;
    return (x*L + y)*L + z;
}
static inline int shift3_off(int sx, int sy, int sz, int dx, int dy, int dz, int L) {
    return ((((sx + dx + 6*L) % L)*L + ((sy + dy + 6*L) % L))*L + ((sz + dz + 6*L) % L));
}
static inline void plaq_hol(const double *U, int s, int pl, int L, double out[4]) {
    int d1 = (pl == 0) ? 0 : (pl == 1 ? 0 : 1);
    int d2 = (pl == 0) ? 1 : (pl == 1 ? 2 : 2);
    int s1 = shift3(s, d1, +1, L), s2 = shift3(s, d2, +1, L);
    double t1[4], t2[4];
    q_mul(U + (s*3 + d1)*4, U + (s1*3 + d2)*4, t1);
    q_mul_dag(t1, U + (s2*3 + d1)*4, t2);
    q_mul_dag(t2, U + (s*3 + d2)*4, out);
}
static inline void path_hol(const double *U, int s0, const int *steps, int len, int L, double out[4]) {
    int s = s0; q_id(out);
    for (int i=0; i<len; i++) {
        int st = steps[i], d = st >> 1, rev = st & 1;
        double tmp[4];
        if (!rev) { q_mul(out, U + (s*3 + d)*4, tmp); s = shift3(s, d, +1, L); }
        else      { s = shift3(s, d, -1, L); q_mul_dag(out, U + (s*3 + d)*4, tmp); }
        out[0]=tmp[0]; out[1]=tmp[1]; out[2]=tmp[2]; out[3]=tmp[3];
    }
}
static inline int pid_off(int sx, int sy, int sz, const int *off, int L) {
    return shift3_off(sx, sy, sz, off[0], off[1], off[2], L)*3 + off[3];
}

static void staples_3d_list(const double *U, int s, int mu, int L, double S_list[4][4], double Sp[4]) {
    Sp[0]=Sp[1]=Sp[2]=Sp[3]=0.0;
    int smu = shift3(s, mu, +1, L), idx_p = 0;
    for (int nu=0; nu<3; nu++) {
        if (nu == mu) continue;
        int snu = shift3(s, nu, +1, L);
        double t1[4], t2[4];
        q_mul(U+(s*3+nu)*4, U+(snu*3+mu)*4, t1); q_mul_dag(t1, U+(smu*3+nu)*4, t2);
        for (int k=0;k<4;k++) { S_list[idx_p][k]=t2[k]; Sp[k]+=t2[k]; } idx_p++;
        int smn = shift3(s, nu, -1, L), smun = shift3(smu, nu, -1, L);
        q_dag_mul(U+(smn*3+nu)*4, U+(smn*3+mu)*4, t1); q_mul(t1, U+(smun*3+nu)*4, t2);
        for (int k=0;k<4;k++) { S_list[idx_p][k]=t2[k]; Sp[k]+=t2[k]; } idx_p++;
    }
}

/* Exact 2-slice open-boundary sweep: Wilson (is_hk=0) or Heat-Kernel K_b (is_hk=1) */
static double sweep_open_2slice(int L, double b, int is_hk, double *X, double *Y, double *T, rng_t *r) {
    int V = L*L*L, acc = 0, tot = 0;
    double b_prop = is_hk ? (b + 0.08) : b;
    for (int s=0; s<V; s++) for (int mu=0; mu<3; mu++) {
        int smu = shift3(s, mu, +1, L);
        double Sl[5][4], Sp[4], t1[4], t2[4], S[4];
        staples_3d_list(X, s, mu, L, Sl, Sp);
        q_mul(T+s*4, Y+(s*3+mu)*4, t1); q_mul_dag(t1, T+smu*4, t2);
        for (int k=0;k<4;k++) { Sl[4][k]=t2[k]; S[k] = Sp[k] + t2[k]; }
        if (!is_hk) {
            su2_heatbath(b, S, r, X+(s*3+mu)*4); acc++; tot++;
        } else {
            double Uold[4], Unew[4]; memcpy(Uold, X+(s*3+mu)*4, 4*sizeof(double));
            su2_heatbath(b_prop, S, r, Unew);
            double lr = 0.0;
            for (int p=0; p<5; p++) {
                double to = Uold[0]*Sl[p][0]+Uold[1]*Sl[p][1]+Uold[2]*Sl[p][2]+Uold[3]*Sl[p][3];
                double tn = Unew[0]*Sl[p][0]+Unew[1]*Sl[p][1]+Unew[2]*Sl[p][2]+Unew[3]*Sl[p][3];
                lr += (su2_hk_log(tn, b) - su2_hk_log(to, b)) - b_prop*(tn - to);
            }
            tot++;
            if (lr >= 0.0 || rng_dbl(r) < exp(lr)) { memcpy(X+(s*3+mu)*4, Unew, 4*sizeof(double)); acc++; }
        }
    }
    for (int s=0; s<V; s++) for (int mu=0; mu<3; mu++) {
        int smu = shift3(s, mu, +1, L);
        double Sl[5][4], Sp[4], t1[4], t2[4], S[4];
        staples_3d_list(Y, s, mu, L, Sl, Sp);
        q_dag_mul(T+s*4, X+(s*3+mu)*4, t1); q_mul(t1, T+smu*4, t2);
        for (int k=0;k<4;k++) { Sl[4][k]=t2[k]; S[k] = Sp[k] + t2[k]; }
        if (!is_hk) {
            su2_heatbath(b, S, r, Y+(s*3+mu)*4); acc++; tot++;
        } else {
            double Uold[4], Unew[4]; memcpy(Uold, Y+(s*3+mu)*4, 4*sizeof(double));
            su2_heatbath(b_prop, S, r, Unew);
            double lr = 0.0;
            for (int p=0; p<5; p++) {
                double to = Uold[0]*Sl[p][0]+Uold[1]*Sl[p][1]+Uold[2]*Sl[p][2]+Uold[3]*Sl[p][3];
                double tn = Unew[0]*Sl[p][0]+Unew[1]*Sl[p][1]+Unew[2]*Sl[p][2]+Unew[3]*Sl[p][3];
                lr += (su2_hk_log(tn, b) - su2_hk_log(to, b)) - b_prop*(tn - to);
            }
            tot++;
            if (lr >= 0.0 || rng_dbl(r) < exp(lr)) { memcpy(Y+(s*3+mu)*4, Unew, 4*sizeof(double)); acc++; }
        }
    }
    for (int s=0; s<V; s++) {
        double Sl[6][4], S[4] = {0,0,0,0};
        int idx_p = 0;
        for (int mu=0; mu<3; mu++) {
            int smu = shift3(s, mu, +1, L), sprev = shift3(s, mu, -1, L);
            double t1[4], t2[4];
            q_mul(X+(s*3+mu)*4, T+smu*4, t1); q_mul_dag(t1, Y+(s*3+mu)*4, t2);
            for (int k=0;k<4;k++) { Sl[idx_p][k]=t2[k]; S[k]+=t2[k]; } idx_p++;
            q_dag_mul(X+(sprev*3+mu)*4, T+sprev*4, t1); q_mul(t1, Y+(sprev*3+mu)*4, t2);
            for (int k=0;k<4;k++) { Sl[idx_p][k]=t2[k]; S[k]+=t2[k]; } idx_p++;
        }
        if (!is_hk) {
            su2_heatbath(b, S, r, T+s*4); acc++; tot++;
        } else {
            double Uold[4], Unew[4]; memcpy(Uold, T+s*4, 4*sizeof(double));
            su2_heatbath(b_prop, S, r, Unew);
            double lr = 0.0;
            for (int p=0; p<6; p++) {
                double to = Uold[0]*Sl[p][0]+Uold[1]*Sl[p][1]+Uold[2]*Sl[p][2]+Uold[3]*Sl[p][3];
                double tn = Unew[0]*Sl[p][0]+Unew[1]*Sl[p][1]+Unew[2]*Sl[p][2]+Unew[3]*Sl[p][3];
                lr += (su2_hk_log(tn, b) - su2_hk_log(to, b)) - b_prop*(tn - to);
            }
            tot++;
            if (lr >= 0.0 || rng_dbl(r) < exp(lr)) { memcpy(T+s*4, Unew, 4*sizeof(double)); acc++; }
        }
    }
    return (double)acc / (double)tot;
}

/* Exact single-slice #208 tilted magnetic law nu prop L(X)^2 dmu(X): Wilson (is_hk=0) or HK (is_hk=1) */
static double sweep_mag_nu(int L, double b, int is_hk, double aw, double *U, rng_t *r) {
    int V = L*L*L;
    double b_prop = (is_hk ? (b + 0.08) : b) + 4.0*aw;
    int acc = 0, tot = 0;
    for (int s=0; s<V; s++) for (int mu=0; mu<3; mu++) {
        double Sp[4], S_list[4][4];
        staples_3d_list(U, s, mu, L, S_list, Sp);
        double Uold[4], Unew[4];
        memcpy(Uold, U+(s*3+mu)*4, 4*sizeof(double));
        su2_heatbath(b_prop, Sp, r, Unew);
        double log_rat = 0.0;
        for (int p=0; p<4; p++) {
            double to = Uold[0]*S_list[p][0]+Uold[1]*S_list[p][1]+Uold[2]*S_list[p][2]+Uold[3]*S_list[p][3];
            double tn = Unew[0]*S_list[p][0]+Unew[1]*S_list[p][1]+Unew[2]*S_list[p][2]+Unew[3]*S_list[p][3];
            double xo = 2.0*to, xn = 2.0*tn;
            double dact = is_hk ? (su2_hk_log(tn, b) - su2_hk_log(to, b)) : (b*(tn - to));
            log_rat += dact + 2.0*(log(1.0 + aw*xn) - log(1.0 + aw*xo)) - b_prop*(tn - to);
        }
        tot++;
        if (log_rat >= 0.0 || rng_dbl(r) < exp(log_rat)) { memcpy(U+(s*3+mu)*4, Unew, 4*sizeof(double)); acc++; }
    }
    return (double)acc / (double)tot;
}

static void dft3d_real(int L, const double *in, double *re, double *im) {
    double ctab[16][16], stab[16][16];
    double ang = 2.0 * M_PI / (double)L;
    for (int k=0;k<L;k++) for (int n=0;n<L;n++) { ctab[k][n]=cos(ang*k*n); stab[k][n]=-sin(ang*k*n); }
    double t1r[256], t1i[256], t2r[256], t2i[256];
    for (int x=0;x<L;x++) for (int y=0;y<L;y++) {
        int base=(x*L+y)*L;
        for (int kz=0;kz<L;kz++) {
            double sr=0, si=0;
            for (int z=0;z<L;z++) { double v=in[base+z]; sr+=v*ctab[kz][z]; si+=v*stab[kz][z]; }
            t1r[base+kz]=sr; t1i[base+kz]=si;
        }
    }
    for (int x=0;x<L;x++) for (int kz=0;kz<L;kz++) for (int ky=0;ky<L;ky++) {
        double sr=0, si=0;
        for (int y=0;y<L;y++) {
            int idx=(x*L+y)*L+kz; double vr=t1r[idx], vi=t1i[idx], c=ctab[ky][y], s=stab[ky][y];
            sr += vr*c - vi*s; si += vr*s + vi*c;
        }
        int o=(x*L+ky)*L+kz; t2r[o]=sr; t2i[o]=si;
    }
    for (int ky=0;ky<L;ky++) for (int kz=0;kz<L;kz++) for (int kx=0;kx<L;kx++) {
        double sr=0, si=0;
        for (int x=0;x<L;x++) {
            int idx=(x*L+ky)*L+kz; double vr=t2r[idx], vi=t2i[idx], c=ctab[kx][x], s=stab[kx][x];
            sr += vr*c - vi*s; si += vr*s + vi*c;
        }
        int o=(kx*L+ky)*L+kz; re[o]=sr; im[o]=si;
    }
}

/* Exact Haar-orthonormal deg-4 Figure-8 and pure j=1-rung Theta states */
static inline double eval_psi_fig8(const double A[4], const double B[4]) {
    return (-4.0 / sqrt(3.0)) * (A[1]*B[1] + A[2]*B[2] + A[3]*B[3]);
}
static inline double eval_psi_theta(const double P1[4], const double P2[4], const double R[4]) {
    double A[4], B[4], C[4];
    q_mul_dag(P1, R, A);
    q_mul_dag(P2, R, B);
    q_mul_dag(P1, P2, C);
    return (1.0 / sqrt(3.0)) * (8.0*A[0]*B[0] - 2.0*C[0]);
}

/* ==================== PHASE 0 SELF-TESTS ==================== */
void test_wave66_exp1_states(uint64_t seed, double out_errs[7]) {
    /* [0]=fig8_norm, [1]=fig8_orth, [2]=theta_norm, [3]=theta_orth, [4]=gauge_inv, [5]=adj_norm, [6]=dft3d_xcorr */
    rng_t rng; rng_seed(&rng, seed);
    int N = 200000;
    double f8_n=0, f8_o=0, th_n=0, th_o=0, adj_n=0;
    for (int i=0; i<N; i++) {
        double A[4], B[4], R[4], C[4];
        q_rand(&rng, A); q_rand(&rng, B); q_rand(&rng, R);
        double p8 = eval_psi_fig8(A, B);
        f8_n += p8*p8; f8_o += p8 * (4.0*A[0]*B[0]);
        double pt = eval_psi_theta(A, B, R);
        q_mul_dag(A, B, C);
        th_n += pt*pt; th_o += pt * (2.0*C[0]);
        double ca = 4.0*A[0]*A[0] - 1.0;
        adj_n += ca*ca;
    }
    out_errs[0] = fabs(f8_n/N - 1.0);
    out_errs[1] = fabs(f8_o/N);
    out_errs[2] = fabs(th_n/N - 1.0);
    out_errs[3] = fabs(th_o/N);
    out_errs[5] = fabs(adj_n/N - 1.0);

    double eg = 0.0;
    for (int i=0; i<200; i++) {
        double A[4], B[4], R[4], gu[4], gv[4], t[4], Ag[4], Bg[4], Rg[4];
        q_rand(&rng, A); q_rand(&rng, B); q_rand(&rng, R); q_rand(&rng, gu); q_rand(&rng, gv);
        q_mul(gu, A, t); q_mul_dag(t, gu, Ag);
        q_mul(gu, B, t); q_mul_dag(t, gu, Bg);
        double e1 = fabs(eval_psi_fig8(A, B) - eval_psi_fig8(Ag, Bg));
        if (e1 > eg) eg = e1;
        q_mul(gu, A, t); q_mul_dag(t, gv, Ag);
        q_mul(gu, B, t); q_mul_dag(t, gv, Bg);
        q_mul(gu, R, t); q_mul_dag(t, gv, Rg);
        double e2 = fabs(eval_psi_theta(A, B, R) - eval_psi_theta(Ag, Bg, Rg));
        if (e2 > eg) eg = e2;
    }
    out_errs[4] = eg;

    /* Exact complex 3D-DFT cross-correlation check vs brute force on 6^3! */
    int L = 6, V = 216;
    double fa[216], fb[216], ra[216], ia[216], rb[216], ib[216], pr[216], pi[216];
    for (int s=0; s<V; s++) { fa[s] = 2.0*rng_dbl(&rng)-1.0; fb[s] = 2.0*rng_dbl(&rng)-1.0; }
    dft3d_real(L, fa, ra, ia); dft3d_real(L, fb, rb, ib);
    double invV = 1.0 / (double)V;
    for (int k=0; k<V; k++) {
        pr[k] = (ra[k]*rb[k] + ia[k]*ib[k]) * invV;
        pi[k] = (ia[k]*rb[k] - ra[k]*ib[k]) * invV;
    }
    double max_de = 0.0, ang = 2.0 * M_PI / 6.0;
    for (int dx=0; dx<6; dx++) for (int dy=0; dy<6; dy++) for (int dz=0; dz<6; dz++) {
        double brute = 0.0;
        for (int sx=0; sx<6; sx++) for (int sy=0; sy<6; sy++) for (int sz=0; sz<6; sz++) {
            int s1 = (sx*6 + sy)*6 + sz;
            int s2 = (((sx+dx)%6)*6 + ((sy+dy)%6))*6 + ((sz+dz)%6);
            brute += fa[s1] * fb[s2];
        }
        double fftv = 0.0;
        for (int kx=0; kx<6; kx++) for (int ky=0; ky<6; ky++) for (int kz=0; kz<6; kz++) {
            int k = (kx*6 + ky)*6 + kz;
            double ph = ang * (double)(kx*dx + ky*dy + kz*dz);
            fftv += pr[k]*cos(ph) + pi[k]*sin(ph);
        }
        double de = fabs(brute - fftv);
        if (de > max_de) max_de = de;
    }
    out_errs[6] = max_de;
}

/* ==================== EXP 1.1: SINGLE-SLICE #208 MAGNETIC nu JOINT 152-CH + #222 211-CH GRAM ==================== */
void run_wave66_exp1_mag_nu_joint_chain(
    int L, double b, int is_hk, double u1,
    int n_therm, int n_meas, int n_skip, uint64_t seed,
    const int *poly18_steps, const int *poly18_p1, const int *poly18_p2, const int *poly18_tcnt, const int *poly18_tpl,
    const int *ch4_steps, const int *ch4_f, const int *ch4_tcnt, const int *ch4_tpl,
    const int *e2_steps, const int *e2_p, const int *e2_q, const int *e2_d, const int *e2_tcnt, const int *e2_tpl,
    const int *all8_steps, const int *all8_tcnt, const int *all8_tpl,
    double *G152_re, double *G152_im,
    double *GK211_re, double *GK211_im,
    double *GZ_re, double *GZ_im,
    double *out_diag
) {
    int V = L*L*L, m = 3*V;
    double *U = (double*)malloc((size_t)m*4*sizeof(double));
    rng_t rng; rng_seed(&rng, seed);
    for (int i=0; i<m; i++) q_rand(&rng, U+i*4);

    double w = u1*u1*u1*u1, a = 2.0*u1, aw = a*w, sw = sqrt(w), c_sc = sqrt(1.0 + w*a*a);
    double u2 = u1*u1, u3 = u2*u1;
    for (int t=0; t<n_therm; t++) sweep_mag_nu(L, b, is_hk, aw, U, &rng);

    memset(G152_re, 0, (size_t)V*152*152*sizeof(double)); memset(G152_im, 0, (size_t)V*152*152*sizeof(double));
    memset(GK211_re,0, (size_t)V*211*211*sizeof(double)); memset(GK211_im,0, (size_t)V*211*211*sizeof(double));
    memset(GZ_re,   0, (size_t)V*9*sizeof(double));       memset(GZ_im,   0, (size_t)V*9*sizeof(double));

    double Xp[1024], fInv[1024];
    double Zv[3][256], Zr[3][256], Zi[3][256];
    double (*F152)[256] = malloc((size_t)152 * 256 * sizeof(double));
    double (*R152)[256] = malloc((size_t)152 * 256 * sizeof(double));
    double (*I152)[256] = malloc((size_t)152 * 256 * sizeof(double));
    double (*F211)[256] = malloc((size_t)211 * 256 * sizeof(double));
    double (*R211)[256] = malloc((size_t)211 * 256 * sizeof(double));
    double (*I211)[256] = malloc((size_t)211 * 256 * sizeof(double));

    double acc_sum = 0.0, invV = 1.0 / (double)V;

    for (int im=0; im<n_meas; im++) {
        for (int k=0; k<n_skip; k++) acc_sum += sweep_mag_nu(L, b, is_hk, aw, U, &rng);
        for (int s=0; s<V; s++) for (int pl=0; pl<3; pl++) {
            double h[4]; plaq_hol(U, s, pl, L, h);
            double xv = 2.0*h[0];
            int pid = s*3 + pl;
            Xp[pid] = xv; fInv[pid] = c_sc / (1.0 + aw*xv);
            Zv[pl][s] = sw * (xv - a) / (1.0 + aw*xv);
        }
        /* 0..17: B_4 + B_8 */
        for (int ch=0; ch<18; ch++) {
            int tc = poly18_tcnt[ch]; const int *tp = poly18_tpl + ch*24*4;
            for (int s=0; s<V; s++) {
                int sz=s%L, sy=(s/L)%L, sx=s/(L*L);
                double h[4]; path_hol(U, s, poly18_steps+ch*6, 6, L, h);
                int id1=pid_off(sx,sy,sz, poly18_p1+ch*4, L), id2=pid_off(sx,sy,sz, poly18_p2+ch*4, L);
                double bv = 2.0*h[0] - u1*(Xp[id1]+Xp[id2]) + 2.0*u2;
                double phi = 1.0; for (int t=0; t<tc; t++) phi *= fInv[pid_off(sx,sy,sz, tp+t*4, L)];
                F152[ch][s] = bv * phi;
            }
        }
        /* 18..21: Chair chi_ch * Phi; 22..25: Chair N_ch * Phi; also K211[0..3] */
        for (int ch=0; ch<4; ch++) {
            int tc = ch4_tcnt[ch]; const int *tp = ch4_tpl + ch*32*4;
            const int *cf = ch4_f + ch*2*12;
            for (int s=0; s<V; s++) {
                int sz=s%L, sy=(s/L)%L, sx=s/(L*L);
                double h[4]; path_hol(U, s, ch4_steps+ch*6, 6, L, h);
                double cv = 2.0*h[0];
                int id1=pid_off(sx,sy,sz, cf+0, L), id2=pid_off(sx,sy,sz, cf+4, L), id3=pid_off(sx,sy,sz, cf+8, L);
                double nv = cv - u2*(Xp[id1]+Xp[id2]+Xp[id3]) + 4.0*u3;
                double phi = 1.0; for (int t=0; t<tc; t++) phi *= fInv[pid_off(sx,sy,sz, tp+t*4, L)];
                F152[18 + ch][s] = cv * phi;
                F152[22 + ch][s] = nv * phi;
                F211[ch][s]      = cv * phi;
            }
        }
        /* 26..151: #215 N_gamma * Phi */
        for (int ch=0; ch<126; ch++) {
            int tc = e2_tcnt[ch]; const int *tp = e2_tpl + ch*32*4;
            for (int s=0; s<V; s++) {
                int sz=s%L, sy=(s/L)%L, sx=s/(L*L);
                double h[4]; path_hol(U, s, e2_steps+ch*8, 8, L, h);
                int idp=pid_off(sx,sy,sz, e2_p+ch*4, L), idq=pid_off(sx,sy,sz, e2_q+ch*4, L), idd=pid_off(sx,sy,sz, e2_d+ch*4, L);
                double nv = 2.0*h[0] - u2*(Xp[idp]+Xp[idq]+Xp[idd]) + 4.0*u3;
                double phi = 1.0; for (int t=0; t<tc; t++) phi *= fInv[pid_off(sx,sy,sz, tp+t*4, L)];
                F152[26 + ch][s] = nv * phi;
            }
        }
        /* K211[4..210]: ALL 207 Octagons chi_gamma * Phi */
        for (int ch=0; ch<207; ch++) {
            int tc = all8_tcnt[ch]; const int *tp = all8_tpl + ch*32*4;
            for (int s=0; s<V; s++) {
                int sz=s%L, sy=(s/L)%L, sx=s/(L*L);
                double h[4]; path_hol(U, s, all8_steps+ch*8, 8, L, h);
                double phi = 1.0; for (int t=0; t<tc; t++) phi *= fInv[pid_off(sx,sy,sz, tp+t*4, L)];
                F211[4 + ch][s] = (2.0*h[0]) * phi;
            }
        }

        for (int pl=0; pl<3; pl++) dft3d_real(L, Zv[pl], Zr[pl], Zi[pl]);
        for (int ch=0; ch<152; ch++) dft3d_real(L, F152[ch], R152[ch], I152[ch]);
        for (int ch=0; ch<211; ch++) dft3d_real(L, F211[ch], R211[ch], I211[ch]);

        for (int k=0; k<V; k++) {
            double *gzr = GZ_re + k*9, *gzi = GZ_im + k*9;
            for (int a0=0; a0<3; a0++) for (int b0=a0; b0<3; b0++) {
                int o = a0*3+b0;
                gzr[o] += (Zr[a0][k]*Zr[b0][k] + Zi[a0][k]*Zi[b0][k]) * invV;
                gzi[o] += (Zi[a0][k]*Zr[b0][k] - Zr[a0][k]*Zi[b0][k]) * invV;
            }
            double *g1r = G152_re + (size_t)k*152*152, *g1i = G152_im + (size_t)k*152*152;
            for (int a0=0; a0<152; a0++) {
                double ar = R152[a0][k], ai = I152[a0][k];
                double *rr = g1r + a0*152, *ri = g1i + a0*152;
                for (int b0=a0; b0<152; b0++) {
                    double br = R152[b0][k], bi = I152[b0][k];
                    rr[b0] += ar*br + ai*bi; ri[b0] += ai*br - ar*bi;
                }
            }
            double *g2r = GK211_re + (size_t)k*211*211, *g2i = GK211_im + (size_t)k*211*211;
            for (int a0=0; a0<211; a0++) {
                double ar = R211[a0][k], ai = I211[a0][k];
                double *rr = g2r + a0*211, *ri = g2i + a0*211;
                for (int b0=a0; b0<211; b0++) {
                    double br = R211[b0][k], bi = I211[b0][k];
                    rr[b0] += ar*br + ai*bi; ri[b0] += ai*br - ar*bi;
                }
            }
        }
    }

    double invM = 1.0 / (double)n_meas, invMV = invM * invV;
    for (int k=0; k<V; k++) {
        double *gzr=GZ_re+k*9, *gzi=GZ_im+k*9;
        for (int a0=0;a0<3;a0++) { gzr[a0*3+a0]*=invM; gzi[a0*3+a0]=0; for (int b0=a0+1;b0<3;b0++) {
            double vr=gzr[a0*3+b0]*invM, vi=gzi[a0*3+b0]*invM; gzr[a0*3+b0]=vr; gzi[a0*3+b0]=vi; gzr[b0*3+a0]=vr; gzi[b0*3+a0]=-vi;
        }}
        double *g1r=G152_re+(size_t)k*152*152, *g1i=G152_im+(size_t)k*152*152;
        for (int a0=0;a0<152;a0++) { g1r[a0*152+a0]*=invMV; g1i[a0*152+a0]=0; for (int b0=a0+1;b0<152;b0++) {
            double vr=g1r[a0*152+b0]*invMV, vi=g1i[a0*152+b0]*invMV; g1r[a0*152+b0]=vr; g1i[a0*152+b0]=vi; g1r[b0*152+a0]=vr; g1i[b0*152+a0]=-vi;
        }}
        double *g2r=GK211_re+(size_t)k*211*211, *g2i=GK211_im+(size_t)k*211*211;
        for (int a0=0;a0<211;a0++) { g2r[a0*211+a0]*=invMV; g2i[a0*211+a0]=0; for (int b0=a0+1;b0<211;b0++) {
            double vr=g2r[a0*211+b0]*invMV, vi=g2i[a0*211+b0]*invMV; g2r[a0*211+b0]=vr; g2i[a0*211+b0]=vi; g2r[b0*211+a0]=vr; g2i[b0*211+a0]=-vi;
        }}
    }
    out_diag[0] = acc_sum / ((double)n_meas * (double)n_skip);
    free(U); free(F152); free(R152); free(I152); free(F211); free(R211); free(I211);
}

/* ==================== EXP 1.2: 2-SLICE OPEN-LAW REMAINING #221 / #222 CLASSES & Qexc/D ==================== */
/*
 * ALL 25 length-6 classes for exact 6x6 edge-disjoint pairs (|k|=12):
 *   0..5   : 6 planar rects
 *   6..17  : 12 L-bent hexagons
 *   18..21 : 4 chairs
 *   22..24 : 3 straight wrap6
 * Categories (out_pairs6[0..5] bare, [6..11] dressed Pi/den_a/den_b):
 *   0: (rect/Lbent) x (rect/Lbent)
 *   1: (rect/Lbent) x chair
 *   2: (rect/Lbent) x wrap6
 *   3: chair x chair
 *   4: chair x wrap6
 *   5: wrap6 x wrap6
 */
void run_wave66_exp1_remaining_classes_chain(
    int L, double b, int is_hk, double u1, double c2,
    int n_therm, int n_meas, int n_skip, uint64_t seed,
    const int *poly18_steps, const int *poly18_p1, const int *poly18_p2, const int *poly18_tcnt, const int *poly18_tpl,
    const int *ch4_steps, const int *ch4_f, const int *ch4_tcnt, const int *ch4_tpl,
    const int *e2_steps, const int *e2_p, const int *e2_q, const int *e2_d, const int *e2_tcnt, const int *e2_tpl,
    const uint8_t *mask25, /* 25 * 25 * V edge-disjoint mask */
    int n_f8, const int *f8_tag, const double *f8_mult, const int *f8_lenA, const int *f8_stA, const int *f8_lenB, const int *f8_stB,
    const int *f8_tcnt, const int *f8_tpl,
    int n_th, const int *th_tag, const double *th_mult, const int *th_lr, const int *th_str,
    const int *th_l1, const int *th_st1, const int *th_l2, const int *th_st2,
    const int *th_tcnt, const int *th_tpl,
    double *out_glob,   /* 16 */
    double *out_pairs6, /* 12: [0..5]=bare, [6..11]=dressed */
    double *out_f8,     /* 14: 7 tags x (bare, dressed) */
    double *out_th,     /* 18: 9 tags x (bare, dressed) */
    double *out_j1      /* 10: 5 tags x (bare, dressed) */
) {
    int V = L*L*L, m = 3*V;
    double *X = (double*)malloc((size_t)m*4*sizeof(double));
    double *Y = (double*)malloc((size_t)m*4*sizeof(double));
    double *T = (double*)malloc((size_t)V*4*sizeof(double));
    rng_t rng; rng_seed(&rng, seed);
    for (int i=0; i<m; i++) { q_rand(&rng, X+i*4); q_rand(&rng, Y+i*4); }
    for (int i=0; i<V; i++) q_rand(&rng, T+i*4);
    for (int t=0; t<n_therm; t++) sweep_open_2slice(L, b, is_hk, X, Y, T, &rng);

    memset(out_glob,   0, 16*sizeof(double));
    memset(out_pairs6, 0, 12*sizeof(double));
    memset(out_f8,     0, 14*sizeof(double));
    memset(out_th,     0, 18*sizeof(double));
    memset(out_j1,     0, 10*sizeof(double));

    double w = u1*u1*u1*u1, a = 2.0*u1, aw = a*w, c_sc = sqrt(1.0 + w*a*a);
    double u2 = u1*u1, u3 = u2*u1, u6 = u3*u3, u8 = u6*u2;
    double u10 = u8*u2, u12 = u6*u6;
    double c2_4 = c2*c2*c2*c2, c2_6 = c2_4*c2*c2;
    double invV = 1.0 / (double)V;

    double Xp[1024], Yp[1024], gfac[1024], fInvX[1024];
    double (*P25_b)[256]  = malloc((size_t)25 * 256 * sizeof(double));
    double (*P25_d)[256]  = malloc((size_t)25 * 256 * sizeof(double));
    double (*R25_b)[256]  = malloc((size_t)25 * 256 * sizeof(double));
    double (*I25_b)[256]  = malloc((size_t)25 * 256 * sizeof(double));
    double (*R25_d)[256]  = malloc((size_t)25 * 256 * sizeof(double));
    double (*I25_d)[256]  = malloc((size_t)25 * 256 * sizeof(double));
    double *C25_br = (double*)calloc((size_t)25*25*V, sizeof(double));
    double *C25_bi = (double*)calloc((size_t)25*25*V, sizeof(double));
    double *C25_dr = (double*)calloc((size_t)25*25*V, sizeof(double));
    double *C25_di = (double*)calloc((size_t)25*25*V, sizeof(double));

    double acc_sum = 0.0;

    for (int im=0; im<n_meas; im++) {
        for (int k=0; k<n_skip; k++) acc_sum += sweep_open_2slice(L, b, is_hk, X, Y, T, &rng);
        double logLX = 0, logLY = 0, logPi = 0;
        for (int s=0; s<V; s++) for (int pl=0; pl<3; pl++) {
            double hx[4], hy[4];
            plaq_hol(X, s, pl, L, hx); plaq_hol(Y, s, pl, L, hy);
            int pid = s*3 + pl;
            double xv = 2.0*hx[0], yv = 2.0*hy[0];
            Xp[pid] = xv; Yp[pid] = yv;
            fInvX[pid] = c_sc / (1.0 + aw*xv);
            logLX += log((1.0 + aw*xv)/c_sc); logLY += log((1.0 + aw*yv)/c_sc);
            double gf = 1.0 + w*xv*yv; gfac[pid] = gf; logPi += log(gf);
        }
        double LX = exp(logLX), LY = exp(logLY), Pi = exp(logPi);
        out_glob[0] += LX * LY;
        out_glob[1] += Pi;

        /* j=1 squares (|k|=8, 648 squares -> tag 0) */
        for (int s=0; s<V; s++) for (int pl=0; pl<3; pl++) {
            int pid = s*3 + pl;
            double cx = Xp[pid]*Xp[pid] - 1.0, cy = Yp[pid]*Yp[pid] - 1.0;
            int d1 = (pl==0)?0:(pl==1?0:1), d2 = (pl==0)?1:(pl==1?2:2), d3 = 3 - d1 - d2;
            int s1 = shift3(s, d1, +1, L), s2 = shift3(s, d2, +1, L);
            int m1 = shift3(s, d1, -1, L), m2 = shift3(s, d2, -1, L), m3 = shift3(s, d3, -1, L);
            int pl13 = (d1<d3)?((d1==0)?(d3-1):2):((d3==0)?(d1-1):2);
            int pl23 = (d2<d3)?((d2==0)?(d3-1):2):((d3==0)?(d2-1):2);
            double den = gfac[pid]
                       * gfac[s1*3+pl] * gfac[m1*3+pl] * gfac[s2*3+pl] * gfac[m2*3+pl]
                       * gfac[s*3+pl13] * gfac[m3*3+pl13] * gfac[s2*3+pl13] * gfac[shift3(s2,d3,-1,L)*3+pl13]
                       * gfac[s*3+pl23] * gfac[m3*3+pl23] * gfac[s1*3+pl23] * gfac[shift3(s1,d3,-1,L)*3+pl23];
            out_j1[0] += c2_4 * cx * cy;
            out_j1[1] += c2_4 * (Pi / den) * cx * cy;
        }

        /* B_4 (0..5), B_8 (6..17) + P25[0..17] + j=1 rects/Lbent */
        for (int ch=0; ch<18; ch++) {
            int tc = poly18_tcnt[ch]; const int *tp = poly18_tpl + ch*24*4;
            for (int s=0; s<V; s++) {
                int sz=s%L, sy=(s/L)%L, sx=s/(L*L);
                double hx[4], hy[4];
                path_hol(X, s, poly18_steps+ch*6, 6, L, hx); path_hol(Y, s, poly18_steps+ch*6, 6, L, hy);
                double cx = 2.0*hx[0], cy = 2.0*hy[0];
                int id1=pid_off(sx,sy,sz, poly18_p1+ch*4, L), id2=pid_off(sx,sy,sz, poly18_p2+ch*4, L);
                double bx = cx - u1*(Xp[id1]+Xp[id2]) + 2.0*u2;
                double by = cy - u1*(Yp[id1]+Yp[id2]) + 2.0*u2;
                double den = 1.0, phix = 1.0;
                for (int t=0; t<tc; t++) {
                    int pid = pid_off(sx,sy,sz, tp+t*4, L);
                    den *= gfac[pid]; phix *= fInvX[pid];
                }
                double dr = Pi / den;
                if (ch < 6) { out_glob[2] += u6 * dr * bx * by; out_glob[8] += LX * phix * bx; }
                else        { out_glob[3] += u6 * dr * bx * by; out_glob[9] += LX * phix * bx; }
                double ax = cx*cx - 1.0, ay = cy*cy - 1.0;
                int jtag = (ch < 6) ? 1 : 2;
                out_j1[jtag*2 + 0] += c2_6 * ax * ay;
                out_j1[jtag*2 + 1] += c2_6 * dr * ax * ay;
                P25_b[ch][s] = cx * cy;
                P25_d[ch][s] = (cx * cy) / den;
            }
        }

        /* 864 Chairs (P25[18..21], bare, dressed, N_ch, j=1 tag 3) */
        for (int ch=0; ch<4; ch++) {
            int tc = ch4_tcnt[ch]; const int *tp = ch4_tpl + ch*32*4;
            const int *cf = ch4_f + ch*2*12;
            for (int s=0; s<V; s++) {
                int sz=s%L, sy=(s/L)%L, sx=s/(L*L);
                double hx[4], hy[4];
                path_hol(X, s, ch4_steps+ch*6, 6, L, hx); path_hol(Y, s, ch4_steps+ch*6, 6, L, hy);
                double cx = 2.0*hx[0], cy = 2.0*hy[0];
                int id1=pid_off(sx,sy,sz, cf+0, L), id2=pid_off(sx,sy,sz, cf+4, L), id3=pid_off(sx,sy,sz, cf+8, L);
                double nx = cx - u2*(Xp[id1]+Xp[id2]+Xp[id3]) + 4.0*u3;
                double ny = cy - u2*(Yp[id1]+Yp[id2]+Yp[id3]) + 4.0*u3;
                double den = 1.0, phix = 1.0;
                for (int t=0; t<tc; t++) {
                    int pid = pid_off(sx,sy,sz, tp+t*4, L);
                    den *= gfac[pid]; phix *= fInvX[pid];
                }
                double dr = Pi / den;
                out_glob[4]  += u6 * cx * cy;
                out_glob[5]  += u6 * dr * cx * cy;
                out_glob[6]  += u6 * dr * nx * ny;
                out_glob[10] += LX * phix * cx;
                out_glob[11] += LX * phix * nx;
                double ax = cx*cx - 1.0, ay = cy*cy - 1.0;
                out_j1[3*2 + 0] += c2_6 * ax * ay;
                out_j1[3*2 + 1] += c2_6 * dr * ax * ay;
                P25_b[18+ch][s] = cx * cy;
                P25_d[18+ch][s] = (cx * cy) / den;
            }
        }

        /* 108 wrap6 straight Polyakov loops (P25[22..24], j=1 tag 4) */
        for (int d=0; d<3; d++) {
            int st6[6] = {2*d, 2*d, 2*d, 2*d, 2*d, 2*d};
            int pA = (d==0)?0:((d==1)?0:1), pB = (d==0)?1:((d==1)?2:2);
            int oA = (d==0)?1:((d==1)?0:0), oB = (d==0)?2:((d==1)?2:1);
            for (int s=0; s<V; s++) {
                double hx[4], hy[4];
                path_hol(X, s, st6, 6, L, hx); path_hol(Y, s, st6, 6, L, hy);
                double cx = 2.0*hx[0], cy = 2.0*hy[0];
                double den = 1.0; int cur = s;
                for (int step=0; step<L; step++) {
                    den *= gfac[cur*3+pA] * gfac[shift3(cur,oA,-1,L)*3+pA];
                    den *= gfac[cur*3+pB] * gfac[shift3(cur,oB,-1,L)*3+pB];
                    cur = shift3(cur, d, +1, L);
                }
                P25_b[22+d][s] = cx * cy;
                P25_d[22+d][s] = (cx * cy) / den;
                int sz=s%L, sy=(s/L)%L, sx=s/(L*L);
                int cd = (d==0)?sx:((d==1)?sy:sz);
                if (cd == 0) {
                    double ax = cx*cx - 1.0, ay = cy*cy - 1.0;
                    out_j1[4*2 + 0] += c2_6 * ax * ay;
                    out_j1[4*2 + 1] += c2_6 * (Pi / den) * ax * ay;
                }
            }
        }

        /* Exact complex 3D-DFT cross-correlation of ALL 25 length-6 classes! */
        for (int a0=0; a0<25; a0++) {
            dft3d_real(L, P25_b[a0], R25_b[a0], I25_b[a0]);
            dft3d_real(L, P25_d[a0], R25_d[a0], I25_d[a0]);
        }
        for (int a0=0; a0<25; a0++) for (int b0=a0; b0<25; b0++) {
            size_t base = ((size_t)a0*25 + b0) * V;
            for (int k=0; k<V; k++) {
                double ar=R25_b[a0][k], ai=I25_b[a0][k], br=R25_b[b0][k], bi=I25_b[b0][k];
                C25_br[base+k] += (ar*br + ai*bi) * invV;
                C25_bi[base+k] += (ai*br - ar*bi) * invV;
                double adr=R25_d[a0][k], adi=I25_d[a0][k], bdr=R25_d[b0][k], bdi=I25_d[b0][k];
                C25_dr[base+k] += Pi * (adr*bdr + adi*bdi) * invV;
                C25_di[base+k] += Pi * (adi*bdr - adr*bdi) * invV;
            }
        }

        /* #215 N_gamma all-sq^k dressed trace + vac overlap */
        for (int ch=0; ch<126; ch++) {
            int tc = e2_tcnt[ch]; const int *tp = e2_tpl + ch*32*4;
            for (int s=0; s<V; s++) {
                int sz=s%L, sy=(s/L)%L, sx=s/(L*L);
                double hx[4], hy[4];
                path_hol(X, s, e2_steps+ch*8, 8, L, hx); path_hol(Y, s, e2_steps+ch*8, 8, L, hy);
                int idp=pid_off(sx,sy,sz, e2_p+ch*4, L), idq=pid_off(sx,sy,sz, e2_q+ch*4, L), idd=pid_off(sx,sy,sz, e2_d+ch*4, L);
                double nx = 2.0*hx[0] - u2*(Xp[idp]+Xp[idq]+Xp[idd]) + 4.0*u3;
                double ny = 2.0*hy[0] - u2*(Yp[idp]+Yp[idq]+Yp[idd]) + 4.0*u3;
                double den = 1.0, phix = 1.0;
                for (int t=0; t<tc; t++) {
                    int pid = pid_off(sx,sy,sz, tp+t*4, L);
                    den *= gfac[pid]; phix *= fInvX[pid];
                }
                out_glob[7]  += u8 * (Pi / den) * nx * ny;
                out_glob[12] += LX * phix * nx;
            }
        }

        /* deg-4 Figure-8 orthogonal contractions Psi_1 (tags 0..6, exact O_h orbit multiplicity!) */
        for (int ci=0; ci<n_f8; ci++) {
            int tag = f8_tag[ci], lA = f8_lenA[ci], lB = f8_lenB[ci], tc = f8_tcnt[ci];
            const int *sA = f8_stA + ci*6, *sB = f8_stB + ci*6, *tp = f8_tpl + ci*56*4;
            double up = ((lA+lB == 8) ? u8 : ((lA+lB == 10) ? u10 : u12)) * f8_mult[ci];
            for (int s=0; s<V; s++) {
                int sz=s%L, sy=(s/L)%L, sx=s/(L*L);
                double AX[4], BX[4], AY[4], BY[4];
                path_hol(X, s, sA, lA, L, AX); path_hol(X, s, sB, lB, L, BX);
                path_hol(Y, s, sA, lA, L, AY); path_hol(Y, s, sB, lB, L, BY);
                double px = eval_psi_fig8(AX, BX), py = eval_psi_fig8(AY, BY);
                double den = 1.0; for (int t=0; t<tc; t++) den *= gfac[pid_off(sx,sy,sz, tp+t*4, L)];
                out_f8[tag*2 + 0] += up * px * py;
                out_f8[tag*2 + 1] += up * (Pi / den) * px * py;
            }
        }

        /* j=1-rung Theta graphs Psi_theta (tags 0..8, exact O_h orbit multiplicity!) */
        for (int ci=0; ci<n_th; ci++) {
            int tag = th_tag[ci], lr = th_lr[ci], l1 = th_l1[ci], l2 = th_l2[ci], tc = th_tcnt[ci];
            const int *sr = th_str + ci*4, *s1 = th_st1 + ci*6, *s2 = th_st2 + ci*6, *tp = th_tpl + ci*56*4;
            double wt = pow(c2, lr) * pow(u1, l1 + l2) * th_mult[ci];
            for (int s=0; s<V; s++) {
                int sz=s%L, sy=(s/L)%L, sx=s/(L*L);
                double RX[4], P1X[4], P2X[4], RY[4], P1Y[4], P2Y[4];
                path_hol(X, s, sr, lr, L, RX); path_hol(X, s, s1, l1, L, P1X); path_hol(X, s, s2, l2, L, P2X);
                path_hol(Y, s, sr, lr, L, RY); path_hol(Y, s, s1, l1, L, P1Y); path_hol(Y, s, s2, l2, L, P2Y);
                double px = eval_psi_theta(P1X, P2X, RX), py = eval_psi_theta(P1Y, P2Y, RY);
                double den = 1.0; for (int t=0; t<tc; t++) den *= gfac[pid_off(sx,sy,sz, tp+t*4, L)];
                out_th[tag*2 + 0] += wt * px * py;
                out_th[tag*2 + 1] += wt * (Pi / den) * px * py;
            }
        }
    }

    double invM = 1.0 / (double)n_meas;
    for (int i=0; i<13; i++) out_glob[i] *= invM;
    out_glob[13] = acc_sum / ((double)n_meas * (double)n_skip);
    for (int i=0; i<14; i++) out_f8[i] *= invM;
    for (int i=0; i<18; i++) out_th[i] *= invM;
    for (int i=0; i<10; i++) out_j1[i] *= invM;

    /* Exact complex inverse 3D-DFT over ALL edge-disjoint 6x6 pairs! */
    double ang = 2.0 * M_PI / (double)L;
    double *ct = (double*)malloc((size_t)V*V*sizeof(double));
    double *st = (double*)malloc((size_t)V*V*sizeof(double));
    for (int dx=0; dx<L; dx++) for (int dy=0; dy<L; dy++) for (int dz=0; dz<L; dz++) {
        int di = (dx*L + dy)*L + dz;
        for (int kx=0; kx<L; kx++) for (int ky=0; ky<L; ky++) for (int kz=0; kz<L; kz++) {
            int ki = (kx*L + ky)*L + kz;
            double ph = ang * (double)(kx*dx + ky*dy + kz*dz);
            ct[(size_t)di*V + ki] = cos(ph);
            st[(size_t)di*V + ki] = sin(ph);
        }
    }
    for (int a0=0; a0<25; a0++) for (int b0=a0; b0<25; b0++) {
        size_t base = ((size_t)a0*25 + b0) * V;
        const double *br = C25_br + base, *bi = C25_bi + base;
        const double *dr = C25_dr + base, *di_c = C25_di + base;
        double sum_b = 0.0, sum_d = 0.0;
        for (int d_idx=0; d_idx<V; d_idx++) {
            if (!mask25[base + d_idx]) continue;
            const double *cc = ct + (size_t)d_idx*V, *ss = st + (size_t)d_idx*V;
            double vb = 0.0, vd = 0.0;
            for (int k=0; k<V; k++) {
                vb += br[k]*cc[k] + bi[k]*ss[k];
                vd += dr[k]*cc[k] + di_c[k]*ss[k];
            }
            sum_b += vb;
            sum_d += vd;
        }
        double fac = (a0 == b0) ? 0.5 : 1.0;
        if (a0 >= 22) fac /= (double)L;
        if (b0 >= 22) fac /= (double)L;
        sum_b *= fac * u12 * invM;
        sum_d *= fac * u12 * invM;
        int ga = (a0 < 18) ? 0 : ((a0 < 22) ? 1 : 2);
        int gb = (b0 < 18) ? 0 : ((b0 < 22) ? 1 : 2);
        int cat = (ga == 0 && gb == 0) ? 0 : ((ga == 0 && gb == 1) ? 1 : ((ga == 0 && gb == 2) ? 2 :
                  ((ga == 1 && gb == 1) ? 3 : ((ga == 1 && gb == 2) ? 4 : 5))));
        out_pairs6[cat]     += sum_b;
        out_pairs6[cat + 6] += sum_d;
    }

    free(ct); free(st);
    free(P25_b); free(P25_d); free(R25_b); free(I25_b); free(R25_d); free(I25_d);
    free(C25_br); free(C25_bi); free(C25_dr); free(C25_di);
    free(X); free(Y); free(T);
}
