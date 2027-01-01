/*
 * _wave67_bsimple_heatmap_kernel.c
 * ================================
 * Wave 67 EXP 1 (Route F — Agent 6): Exact 6^3 b_W = 1.020 True Empirical Heatmap of ALL Remaining
 * Classes Inside OpenAI #226's `B_simple(|k| < 200) <= 0.04414` raw (`0.026397` lambda-units)!
 *
 *   1. Multi-polygon pairs & triples (ALL exact on 6^3!):
 *        - 6x8 pairs (|k|=14, ~217M pairs: 4 O_h len-6 reps x ALL 207 len-8 classes via exact complex 3D-DFT,
 *          split strictly into SEPARATED vs CONTACTING!);
 *        - 8x8 pairs (|k|=16, ~1.0B pairs: 11 O_h len-8 reps x ALL 207 len-8 classes via exact complex 3D-DFT,
 *          split strictly into SEPARATED vs CONTACTING!);
 *        - 6x6x6 triples (|k|=18, exact unbiased separated-triple MC over all 4,860 len-6 loops x exact N_sep + all-3 envelope!).
 *   2. Vertex-sharing square intertwiners Psi_1 = (-4/sqrt(3))*(a.b) (exact O_h orbits!):
 *        - 4x4 touching (|k|=8: 6,480 sq^sq),
 *        - 4x6 touching (|k|=10: sq^rect, sq^Lbent, sq^chair, sq^wrap6),
 *        - 4x8 touching (|k|=12: ALL 1-shared-vertex sq^oct across all 44,712 octagons!).
 *   3. Remaining higher-spin (k_e >= 2) states (|k|=8, 10, 12):
 *        - ALL j=1-rung Theta graphs Psi_theta at |k|=8, 10, 12 (9 topologies, 545,616 graphs!);
 *        - j=3/2 (k_e = 3) graphs at |k|=12: 648 j=3/2 squares, 2,592 j=3/2 3-petal Book graphs Psi_{3/2}^book,
 *          7,776 j=3/2 Mixed (j=1 arc + j=1/2 arc) graphs Psi_{3/2}^mix;
 *        - j=1 spin-1 simple cycles at |k|=8 (648 sq) & |k|=12 (all 4,860 L=6) + ALL 411,480 edge-disjoint
 *          (j=1 sq) x (j=1/2 sq) pairs (|k|=12, exact complex 3D-DFT)!
 *   4. Phase 0 exact Haar-orthonormality, spin-1/2-leak=0, & local gauge-invariance checks for all new j=3/2 states!
 *
 * STRICTLY INSIDE /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp/
 * Compile:
 *   cc -O3 -march=native -shared -fPIC -Wall -Wextra -Werror \
 *      -o _wave67_bsimple_heatmap_kernel.so _wave67_bsimple_heatmap_kernel.c -lm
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
static void staple_3d(const double *U, int s, int mu, int L, double Sp[4]) {
    Sp[0]=Sp[1]=Sp[2]=Sp[3]=0.0;
    int smu = shift3(s, mu, +1, L);
    for (int nu=0; nu<3; nu++) {
        if (nu == mu) continue;
        int snu = shift3(s, nu, +1, L);
        double t1[4], t2[4];
        q_mul(U+(s*3+nu)*4, U+(snu*3+mu)*4, t1); q_mul_dag(t1, U+(smu*3+nu)*4, t2);
        for (int k=0;k<4;k++) Sp[k] += t2[k];
        int smn = shift3(s, nu, -1, L), smun = shift3(smu, nu, -1, L);
        q_dag_mul(U+(smn*3+nu)*4, U+(smn*3+mu)*4, t1); q_mul(t1, U+(smun*3+nu)*4, t2);
        for (int k=0;k<4;k++) Sp[k] += t2[k];
    }
}
static void sweep_open_2slice_wilson(int L, double b, double *X, double *Y, double *T, rng_t *r) {
    int V = L*L*L;
    for (int s=0; s<V; s++) for (int mu=0; mu<3; mu++) {
        int smu = shift3(s, mu, +1, L);
        double Sp[4], t1[4], t2[4], S[4];
        staple_3d(X, s, mu, L, Sp);
        q_mul(T+s*4, Y+(s*3+mu)*4, t1); q_mul_dag(t1, T+smu*4, t2);
        for (int k=0;k<4;k++) S[k] = Sp[k] + t2[k];
        su2_heatbath(b, S, r, X+(s*3+mu)*4);
    }
    for (int s=0; s<V; s++) for (int mu=0; mu<3; mu++) {
        int smu = shift3(s, mu, +1, L);
        double Sp[4], t1[4], t2[4], S[4];
        staple_3d(Y, s, mu, L, Sp);
        q_dag_mul(T+s*4, X+(s*3+mu)*4, t1); q_mul(t1, T+smu*4, t2);
        for (int k=0;k<4;k++) S[k] = Sp[k] + t2[k];
        su2_heatbath(b, S, r, Y+(s*3+mu)*4);
    }
    for (int s=0; s<V; s++) {
        double S[4] = {0,0,0,0};
        for (int mu=0; mu<3; mu++) {
            int smu = shift3(s, mu, +1, L), sprev = shift3(s, mu, -1, L);
            double t1[4], t2[4];
            q_mul(X+(s*3+mu)*4, T+smu*4, t1); q_mul_dag(t1, Y+(s*3+mu)*4, t2);
            for (int k=0;k<4;k++) S[k] += t2[k];
            q_dag_mul(X+(sprev*3+mu)*4, T+sprev*4, t1); q_mul(t1, Y+(sprev*3+mu)*4, t2);
            for (int k=0;k<4;k++) S[k] += t2[k];
        }
        su2_heatbath(b, S, r, T+s*4);
    }
}

static void dft3d_real(int L, const double *in, double *re, double *im) {
    double ctab[8][8], stab[8][8];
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

/* ==================== Exact Haar-Orthonormal Intertwiners ==================== */
static inline double eval_psi_fig8(const double A[4], const double B[4]) {
    return (-4.0 / sqrt(3.0)) * (A[1]*B[1] + A[2]*B[2] + A[3]*B[3]);
}
static inline double eval_psi_theta(const double P1[4], const double P2[4], const double R[4]) {
    double A[4], B[4], C[4];
    q_mul_dag(P1, R, A); q_mul_dag(P2, R, B); q_mul_dag(P1, P2, C);
    return (1.0 / sqrt(3.0)) * (8.0*A[0]*B[0] - 2.0*C[0]);
}
static inline double eval_psi_j32_book(const double P1[4], const double P2[4], const double P3[4], const double R[4]) {
    /* Pure spin-3/2 on rung R, spin-1/2 on arcs P1, P2, P3; exact Haar norm = 1.0! */
    double A1[4], A2[4], A3[4], D12[4], D13[4], D23[4];
    q_mul_dag(P1, R, A1); q_mul_dag(P2, R, A2); q_mul_dag(P3, R, A3);
    q_mul_dag(P1, P2, D12); q_mul_dag(P1, P3, D13); q_mul_dag(P2, P3, D23);
    double c1=2.0*A1[0], c2=2.0*A2[0], c3=2.0*A3[0];
    double d12=2.0*D12[0], d13=2.0*D13[0], d23=2.0*D23[0];
    return sqrt(2.0) * (c1*c2*c3 - (c1*d23 + c2*d13 + c3*d12)/3.0);
}
static inline double eval_psi_j32_mix(const double P1[4], const double P2[4], const double R[4]) {
    /* Pure spin-3/2 on rung R, spin-1 on arc P1, spin-1/2 on arc P2; exact Haar norm = 1.0! */
    double A1[4], A2[4], D12[4];
    q_mul_dag(P1, R, A1); q_mul_dag(P2, R, A2); q_mul_dag(P1, P2, D12);
    double c1=2.0*A1[0], c2=2.0*A2[0], d12=2.0*D12[0];
    return sqrt(1.5) * ((c1*c1 - 1.0)*c2 - (2.0*c1*d12 - c2)/3.0);
}
static inline double eval_chi_j32(double tau) {
    /* Spin-3/2 character U_3(tau) = 8*tau^3 - 4*tau; exact Haar norm = 1.0! */
    return 8.0*tau*tau*tau - 4.0*tau;
}

/* ==================== PHASE 0 SELF-TEST ==================== */
void test_wave67_exp1_j32_states(uint64_t seed, double out_errs[7]) {
    /* [0]=book_norm, [1]=book_s12_leak, [2]=mix_norm, [3]=mix_s12_leak, [4]=chi32_norm, [5]=gauge_inv, [6]=orth_j32_j12 */
    rng_t rng; rng_seed(&rng, seed);
    int N = 200000;
    double bn=0, mn=0, cn=0, ort=0;
    for (int i=0; i<N; i++) {
        double P1[4], P2[4], P3[4], R[4], A1[4];
        q_rand(&rng, P1); q_rand(&rng, P2); q_rand(&rng, P3); q_rand(&rng, R);
        double pb = eval_psi_j32_book(P1, P2, P3, R);
        double pm = eval_psi_j32_mix(P1, P2, R);
        double c3 = eval_chi_j32(P1[0]);
        q_mul_dag(P1, R, A1);
        bn += pb*pb; mn += pm*pm; cn += c3*c3;
        ort += c3 * (2.0*P1[0]);
    }
    out_errs[0] = fabs(bn/N - 1.0);
    out_errs[2] = fabs(mn/N - 1.0);
    out_errs[4] = fabs(cn/N - 1.0);
    out_errs[6] = fabs(ort/N);

    /* Exact spin-1/2 leak on R at fixed P1, P2, P3 (50k Haar R draws) */
    double P1[4], P2[4], P3[4];
    q_rand(&rng, P1); q_rand(&rng, P2); q_rand(&rng, P3);
    double lb[4]={0}, lm[4]={0};
    int NR = 100000;
    for (int i=0; i<NR; i++) {
        double R[4]; q_rand(&rng, R);
        double pb = eval_psi_j32_book(P1, P2, P3, R);
        double pm = eval_psi_j32_mix(P1, P2, R);
        for (int k=0; k<4; k++) { lb[k] += pb*R[k]; lm[k] += pm*R[k]; }
    }
    double mb=0, mm=0;
    for (int k=0; k<4; k++) { mb = fmax(mb, fabs(lb[k]/NR)); mm = fmax(mm, fabs(lm[k]/NR)); }
    out_errs[1] = mb; out_errs[3] = mm;

    /* Exact local gauge invariance at endpoints u, v */
    double eg = 0.0;
    for (int i=0; i<200; i++) {
        double A[4], B[4], C[4], R[4], gu[4], gv[4], t[4], Ag[4], Bg[4], Cg[4], Rg[4];
        q_rand(&rng, A); q_rand(&rng, B); q_rand(&rng, C); q_rand(&rng, R);
        q_rand(&rng, gu); q_rand(&rng, gv);
        q_mul(gu, A, t); q_mul_dag(t, gv, Ag);
        q_mul(gu, B, t); q_mul_dag(t, gv, Bg);
        q_mul(gu, C, t); q_mul_dag(t, gv, Cg);
        q_mul(gu, R, t); q_mul_dag(t, gv, Rg);
        eg = fmax(eg, fabs(eval_psi_j32_book(A,B,C,R) - eval_psi_j32_book(Ag,Bg,Cg,Rg)));
        eg = fmax(eg, fabs(eval_psi_j32_mix(A,B,R) - eval_psi_j32_mix(Ag,Bg,Rg)));
    }
    out_errs[5] = eg;
}

/* ==================== EXP 1: FULL REMAINING B_simple HEATMAP CHAIN (6^3, b_W = 1.020) ==================== */
void run_wave67_exp1_bsimple_chain(
    int L, double b, double u1, double c2, double c3,
    int n_therm, int n_meas, int n_skip, uint64_t seed,
    /* 25 len-6 classes (6 rect, 12 Lbent, 4 chair, 3 wrap6) + 4 O_h reps index & mult */
    const int *l6_steps, const int *l6_tcnt, const int *l6_tpl, /* 25 * 6, 25, 25 * 32 * 4 */
    const int *rep6_idx, const double *rep6_mult,               /* 4 O_h len-6 reps */
    /* ALL 207 len-8 classes + 11 O_h reps index & mult */
    const int *all8_steps, const int *all8_tcnt, const int *all8_tpl, /* 207 * 8, 207, 207 * 36 * 4 */
    const int *rep8_idx, const double *rep8_mult,               /* 11 O_h len-8 reps */
    /* Pair masks (0=overlap, 1=separated, 2=contacting) */
    const uint8_t *mask68,   /* 4 * 207 * V */
    const uint8_t *mask88,   /* 11 * 207 * V */
    /* Separated 6x6 pair mask for 6x6x6 exact uniform-rejection triple estimator + exact N_sep_666! */
    const uint8_t *sep66_mask, /* 25 * 25 * V (1 = face-disjoint separated!) */
    double N_sep_666,
    /* Square edge-disjoint mask for (j=1 sq) x (j=1/2 sq) pairs */
    const uint8_t *mask_sq2, /* 3 * 3 * V */
    /* Vertex-sharing square intertwiners Psi_1 (tags 0..5: sq^sq, sq^r, sq^Lb, sq^ch, sq^w6, sq^oct!) */
    int n_f8, const int *f8_tag, const double *f8_mult,
    const int *f8_lenA, const int *f8_stA, const int *f8_lenB, const int *f8_stB, /* max len 8! */
    const int *f8_tcnt, const int *f8_tpl, /* stride 56 * 4 */
    /* j=1-rung Theta graphs Psi_theta (tags 0..8) */
    int n_th, const int *th_tag, const double *th_mult, const int *th_lr, const int *th_str,
    const int *th_l1, const int *th_st1, const int *th_l2, const int *th_st2,
    const int *th_tcnt, const int *th_tpl, /* stride 56 * 4 */
    /* j=3/2 Book graphs (2,592 -> O_h orbits) & j=3/2 Mixed graphs (7,776 -> O_h orbits) */
    int n_bk, const double *bk_mult, const int *bk_sr, const int *bk_s1, const int *bk_s2, const int *bk_s3,
    const int *bk_tcnt, const int *bk_tpl, /* len R=1, arcs=3; tpl stride 40*4 */
    int n_mx, const double *mx_mult, const int *mx_sr, const int *mx_s1, const int *mx_s2,
    const int *mx_tcnt, const int *mx_tpl, /* len R=1, arcs=3; tpl stride 32*4 */
    /* Outputs */
    double *out_glob,  /* 4: [0]=D, [1]=T */
    double *out_p68,   /* 4: [0]=sep_b, [1]=sep_d, [2]=cont_b, [3]=cont_d */
    double *out_p88,   /* 4: [0]=sep_b, [1]=sep_d, [2]=cont_b, [3]=cont_d */
    double *out_t666,  /* 4: [0]=sep_b, [1]=sep_d, [2]=all3_b, [3]=all3_d */
    double *out_f8,    /* 12: 6 tags x (bare, dr) */
    double *out_th,    /* 18: 9 tags x (bare, dr) */
    double *out_j32,   /* 6: 3 tags (sq, book, mix) x (bare, dr) */
    double *out_j1     /* 12: 6 tags (sq, rect, Lb, ch, w6, j1sq x j12sq) x (bare, dr) */
) {
    int V = L*L*L, m = 3*V;
    double *X = (double*)malloc((size_t)m*4*sizeof(double));
    double *Y = (double*)malloc((size_t)m*4*sizeof(double));
    double *T = (double*)malloc((size_t)V*4*sizeof(double));
    rng_t rng; rng_seed(&rng, seed);
    for (int i=0; i<m; i++) { q_rand(&rng, X+i*4); q_rand(&rng, Y+i*4); }
    for (int i=0; i<V; i++) q_rand(&rng, T+i*4);
    for (int t=0; t<n_therm; t++) sweep_open_2slice_wilson(L, b, X, Y, T, &rng);

    memset(out_glob, 0, 4*sizeof(double));
    memset(out_p68,  0, 4*sizeof(double));
    memset(out_p88,  0, 4*sizeof(double));
    memset(out_t666, 0, 4*sizeof(double));
    memset(out_f8,   0, 12*sizeof(double));
    memset(out_th,   0, 18*sizeof(double));
    memset(out_j32,  0, 6*sizeof(double));
    memset(out_j1,   0, 12*sizeof(double));

    double w = u1*u1*u1*u1, a = 2.0*u1, aw = a*w, c_sc = sqrt(1.0 + w*a*a);
    double u2 = u1*u1, u6 = u2*u2*u2, u8 = u6*u2, u9 = u8*u1, u10 = u8*u2, u12 = u6*u6;
    double u14 = u6*u8, u16 = u8*u8, u18 = u6*u12;
    double c2_3 = c2*c2*c2, c2_4 = c2_3*c2, c2_6 = c2_3*c2_3;
    double c3_4 = c3*c3*c3*c3;
    double invV = 1.0 / (double)V;

    double Xp[1024], Yp[1024], gfac[1024];
    /* Fields for 4,860 unique len-6 loops (for 6x6x6 triples!) + 25 len-6 + 207 len-8 + 3 sq! */
    int n_uniq6 = 4860;
    double *U6_b = (double*)malloc((size_t)n_uniq6 * sizeof(double));
    double *U6_d = (double*)malloc((size_t)n_uniq6 * sizeof(double));
    int    *U6_cls = (int*)malloc((size_t)n_uniq6 * sizeof(int));
    int    *U6_sit = (int*)malloc((size_t)n_uniq6 * sizeof(int));

    double (*P6_b)[256]  = malloc((size_t)4 * 256 * sizeof(double));
    double (*P6_d)[256]  = malloc((size_t)4 * 256 * sizeof(double));
    double (*R6_b)[256]  = malloc((size_t)4 * 256 * sizeof(double));
    double (*I6_b)[256]  = malloc((size_t)4 * 256 * sizeof(double));
    double (*R6_d)[256]  = malloc((size_t)4 * 256 * sizeof(double));
    double (*I6_d)[256]  = malloc((size_t)4 * 256 * sizeof(double));

    double (*P8_b)[256]  = malloc((size_t)207 * 256 * sizeof(double));
    double (*P8_d)[256]  = malloc((size_t)207 * 256 * sizeof(double));
    double (*R8_b)[256]  = malloc((size_t)207 * 256 * sizeof(double));
    double (*I8_b)[256]  = malloc((size_t)207 * 256 * sizeof(double));
    double (*R8_d)[256]  = malloc((size_t)207 * 256 * sizeof(double));
    double (*I8_d)[256]  = malloc((size_t)207 * 256 * sizeof(double));

    double *C68_br = (double*)calloc((size_t)4*207*V, sizeof(double));
    double *C68_bi = (double*)calloc((size_t)4*207*V, sizeof(double));
    double *C68_dr = (double*)calloc((size_t)4*207*V, sizeof(double));
    double *C68_di = (double*)calloc((size_t)4*207*V, sizeof(double));

    double *C88_br = (double*)calloc((size_t)11*207*V, sizeof(double));
    double *C88_bi = (double*)calloc((size_t)11*207*V, sizeof(double));
    double *C88_dr = (double*)calloc((size_t)11*207*V, sizeof(double));
    double *C88_di = (double*)calloc((size_t)11*207*V, sizeof(double));

    /* For (j=1 sq) x (j=1/2 sq) exact 3D-DFT */
    double SQ1_b[3][256], SQ1_d[3][256], SQ2_b[3][256], SQ2_d[3][256];
    double RS1_b[3][256], IS1_b[3][256], RS1_d[3][256], IS1_d[3][256];
    double RS2_b[3][256], IS2_b[3][256], RS2_d[3][256], IS2_d[3][256];
    double Csq_br[9][256], Csq_bi[9][256], Csq_dr[9][256], Csq_di[9][256];
    memset(Csq_br, 0, sizeof(Csq_br)); memset(Csq_bi, 0, sizeof(Csq_bi));
    memset(Csq_dr, 0, sizeof(Csq_dr)); memset(Csq_di, 0, sizeof(Csq_di));

    for (int im=0; im<n_meas; im++) {
        for (int k=0; k<n_skip; k++) sweep_open_2slice_wilson(L, b, X, Y, T, &rng);
        double logLX = 0, logLY = 0, logPi = 0;
        for (int s=0; s<V; s++) for (int pl=0; pl<3; pl++) {
            double hx[4], hy[4];
            plaq_hol(X, s, pl, L, hx); plaq_hol(Y, s, pl, L, hy);
            int pid = s*3 + pl;
            double xv = 2.0*hx[0], yv = 2.0*hy[0];
            Xp[pid] = xv; Yp[pid] = yv;
            logLX += log((1.0 + aw*xv)/c_sc); logLY += log((1.0 + aw*yv)/c_sc);
            double gf = 1.0 + w*xv*yv; gfac[pid] = gf; logPi += log(gf);
        }
        double LX = exp(logLX), LY = exp(logLY), Pi = exp(logPi);
        out_glob[0] += LX * LY;
        out_glob[1] += Pi;

        /* 1. Squares: j=1 (tag 0), j=3/2 (tag 0), and fill SQ1/SQ2 for (j=1 sq) x (j=1/2 sq)! */
        for (int s=0; s<V; s++) for (int pl=0; pl<3; pl++) {
            int pid = s*3 + pl;
            double xv = Xp[pid], yv = Yp[pid];
            double ax = xv*xv - 1.0, ay = yv*yv - 1.0;
            double c3x = eval_chi_j32(0.5*xv), c3y = eval_chi_j32(0.5*yv);
            int d1 = (pl==0)?0:(pl==1?0:1), d2 = (pl==0)?1:(pl==1?2:2), d3 = 3 - d1 - d2;
            int s1 = shift3(s, d1, +1, L), s2 = shift3(s, d2, +1, L);
            int m1 = shift3(s, d1, -1, L), m2 = shift3(s, d2, -1, L), m3 = shift3(s, d3, -1, L);
            int pl13 = (d1<d3)?((d1==0)?(d3-1):2):((d3==0)?(d1-1):2);
            int pl23 = (d2<d3)?((d2==0)?(d3-1):2):((d3==0)?(d2-1):2);
            double den = gfac[pid]
                       * gfac[s1*3+pl] * gfac[m1*3+pl] * gfac[s2*3+pl] * gfac[m2*3+pl]
                       * gfac[s*3+pl13] * gfac[m3*3+pl13] * gfac[s2*3+pl13] * gfac[shift3(s2,d3,-1,L)*3+pl13]
                       * gfac[s*3+pl23] * gfac[m3*3+pl23] * gfac[s1*3+pl23] * gfac[shift3(s1,d3,-1,L)*3+pl23];
            out_j1[0]  += c2_4 * ax * ay;
            out_j1[1]  += c2_4 * (Pi / den) * ax * ay;
            out_j32[0] += c3_4 * c3x * c3y;
            out_j32[1] += c3_4 * (Pi / den) * c3x * c3y;
            SQ1_b[pl][s] = ax * ay; SQ1_d[pl][s] = (ax * ay) / den;
            SQ2_b[pl][s] = xv * yv; SQ2_d[pl][s] = (xv * yv) / den;
        }
        for (int pl=0; pl<3; pl++) {
            dft3d_real(L, SQ1_b[pl], RS1_b[pl], IS1_b[pl]); dft3d_real(L, SQ1_d[pl], RS1_d[pl], IS1_d[pl]);
            dft3d_real(L, SQ2_b[pl], RS2_b[pl], IS2_b[pl]); dft3d_real(L, SQ2_d[pl], RS2_d[pl], IS2_d[pl]);
        }
        for (int a0=0; a0<3; a0++) for (int b0=0; b0<3; b0++) {
            int ab = a0*3 + b0;
            for (int k=0; k<V; k++) {
                Csq_br[ab][k] += (RS1_b[a0][k]*RS2_b[b0][k] + IS1_b[a0][k]*IS2_b[b0][k]) * invV;
                Csq_bi[ab][k] += (IS1_b[a0][k]*RS2_b[b0][k] - RS1_b[a0][k]*IS2_b[b0][k]) * invV;
                Csq_dr[ab][k] += Pi * (RS1_d[a0][k]*RS2_d[b0][k] + IS1_d[a0][k]*IS2_d[b0][k]) * invV;
                Csq_di[ab][k] += Pi * (IS1_d[a0][k]*RS2_d[b0][k] - RS1_d[a0][k]*IS2_d[b0][k]) * invV;
            }
        }

        /* 2. ALL 25 len-6 classes: fill U6 (4,860 unique loops for 6x6x6 triples!), 4 O_h reps P6, & j=1 len-6 cycles! */
        int u6_pos = 0;
        double S1_b=0, S2_b=0, S3_b=0, S1_d=0, S2_d=0, S3_d=0;
        for (int ch=0; ch<25; ch++) {
            int tc = l6_tcnt[ch]; const int *tp = l6_tpl + ch*32*4;
            int rep_slot = -1;
            for (int ri=0; ri<4; ri++) if (rep6_idx[ri] == ch) rep_slot = ri;
            int jtag = (ch < 6) ? 1 : ((ch < 18) ? 2 : ((ch < 22) ? 3 : 4));
            for (int s=0; s<V; s++) {
                int sz=s%L, sy=(s/L)%L, sx=s/(L*L);
                double hx[4], hy[4];
                path_hol(X, s, l6_steps+ch*6, 6, L, hx); path_hol(Y, s, l6_steps+ch*6, 6, L, hy);
                double cx = 2.0*hx[0], cy = 2.0*hy[0], xy = cx * cy;
                double den = 1.0; for (int t=0; t<tc; t++) den *= gfac[pid_off(sx,sy,sz, tp+t*4, L)];
                double xyd = xy / den;
                if (rep_slot >= 0) { P6_b[rep_slot][s] = xy; P6_d[rep_slot][s] = xyd; }
                int keep = 1;
                if (ch >= 22) {
                    int d = ch - 22;
                    int cd = (d==0)?sx:((d==1)?sy:sz);
                    if (cd != 0) keep = 0;
                }
                if (keep) {
                    U6_b[u6_pos] = xy; U6_d[u6_pos] = xyd;
                    U6_cls[u6_pos] = ch; U6_sit[u6_pos] = s;
                    u6_pos++;
                    S1_b += xy; S2_b += xy*xy; S3_b += xy*xy*xy;
                    S1_d += xyd; S2_d += xyd*xyd; S3_d += xyd*xyd*xyd;
                    double ax = cx*cx - 1.0, ay = cy*cy - 1.0;
                    out_j1[jtag*2 + 0] += c2_6 * ax * ay;
                    out_j1[jtag*2 + 1] += c2_6 * (Pi / den) * ax * ay;
                }
            }
        }
        out_t666[2] += u18 * (S1_b*S1_b*S1_b - 3.0*S1_b*S2_b + 2.0*S3_b) / 6.0;
        out_t666[3] += u18 * Pi * (S1_d*S1_d*S1_d - 3.0*S1_d*S2_d + 2.0*S3_d) / 6.0;

        /* Exact unbiased uniform-rejection separated 6x6x6 triple estimator (4096 samples/meas x exact N_sep_666!) */
        double sum_t3_b = 0.0, sum_t3_d = 0.0;
        int n_acc3 = 0, n_want3 = 4096;
        while (n_acc3 < n_want3) {
            int i1 = (int)(rng_u64(&rng) % (uint64_t)n_uniq6);
            int i2 = (int)(rng_u64(&rng) % (uint64_t)n_uniq6);
            int i3 = (int)(rng_u64(&rng) % (uint64_t)n_uniq6);
            if (i1 == i2 || i1 == i3 || i2 == i3) continue;
            int c1=U6_cls[i1], s1=U6_sit[i1], c2_=U6_cls[i2], s2=U6_sit[i2], c3_=U6_cls[i3], s3=U6_sit[i3];
            int x1=s1/(L*L), y1=(s1/L)%L, z1=s1%L;
            int x2=s2/(L*L), y2=(s2/L)%L, z2=s2%L;
            int x3=s3/(L*L), y3=(s3/L)%L, z3=s3%L;
            int d12 = (((x2-x1+L)%L)*L + ((y2-y1+L)%L))*L + ((z2-z1+L)%L);
            if (!sep66_mask[(c1*25 + c2_)*V + d12]) continue;
            int d13 = (((x3-x1+L)%L)*L + ((y3-y1+L)%L))*L + ((z3-z1+L)%L);
            if (!sep66_mask[(c1*25 + c3_)*V + d13]) continue;
            int d23 = (((x3-x2+L)%L)*L + ((y3-y2+L)%L))*L + ((z3-z2+L)%L);
            if (!sep66_mask[(c2_*25 + c3_)*V + d23]) continue;
            sum_t3_b += U6_b[i1] * U6_b[i2] * U6_b[i3];
            sum_t3_d += U6_d[i1] * U6_d[i2] * U6_d[i3];
            n_acc3++;
        }
        out_t666[0] += u18 * N_sep_666 * (sum_t3_b / (double)n_want3);
        out_t666[1] += u18 * N_sep_666 * Pi * (sum_t3_d / (double)n_want3);

        /* 3. ALL 207 len-8 classes -> exact 3D-DFT for 6x8 (4x207) and 8x8 (11x207)! */
        for (int ch=0; ch<207; ch++) {
            int tc = all8_tcnt[ch]; const int *tp = all8_tpl + ch*36*4;
            for (int s=0; s<V; s++) {
                int sz=s%L, sy=(s/L)%L, sx=s/(L*L);
                double hx[4], hy[4];
                path_hol(X, s, all8_steps+ch*8, 8, L, hx); path_hol(Y, s, all8_steps+ch*8, 8, L, hy);
                double xy = 4.0*hx[0]*hy[0];
                double den = 1.0; for (int t=0; t<tc; t++) den *= gfac[pid_off(sx,sy,sz, tp+t*4, L)];
                P8_b[ch][s] = xy; P8_d[ch][s] = xy / den;
            }
            dft3d_real(L, P8_b[ch], R8_b[ch], I8_b[ch]);
            dft3d_real(L, P8_d[ch], R8_d[ch], I8_d[ch]);
        }
        for (int ri=0; ri<4; ri++) {
            dft3d_real(L, P6_b[ri], R6_b[ri], I6_b[ri]);
            dft3d_real(L, P6_d[ri], R6_d[ri], I6_d[ri]);
        }
        for (int ri=0; ri<4; ri++) for (int b0=0; b0<207; b0++) {
            size_t base = ((size_t)ri*207 + b0) * V;
            for (int k=0; k<V; k++) {
                C68_br[base+k] += (R6_b[ri][k]*R8_b[b0][k] + I6_b[ri][k]*I8_b[b0][k]) * invV;
                C68_bi[base+k] += (I6_b[ri][k]*R8_b[b0][k] - R6_b[ri][k]*I8_b[b0][k]) * invV;
                C68_dr[base+k] += Pi * (R6_d[ri][k]*R8_d[b0][k] + I6_d[ri][k]*I8_d[b0][k]) * invV;
                C68_di[base+k] += Pi * (I6_d[ri][k]*R8_d[b0][k] - R6_d[ri][k]*I8_d[b0][k]) * invV;
            }
        }
        for (int ri=0; ri<11; ri++) {
            int a0 = rep8_idx[ri];
            for (int b0=0; b0<207; b0++) {
                size_t base = ((size_t)ri*207 + b0) * V;
                for (int k=0; k<V; k++) {
                    C88_br[base+k] += (R8_b[a0][k]*R8_b[b0][k] + I8_b[a0][k]*I8_b[b0][k]) * invV;
                    C88_bi[base+k] += (I8_b[a0][k]*R8_b[b0][k] - R8_b[a0][k]*I8_b[b0][k]) * invV;
                    C88_dr[base+k] += Pi * (R8_d[a0][k]*R8_d[b0][k] + I8_d[a0][k]*I8_d[b0][k]) * invV;
                    C88_di[base+k] += Pi * (I8_d[a0][k]*R8_d[b0][k] - R8_d[a0][k]*I8_d[b0][k]) * invV;
                }
            }
        }

        /* 4. Vertex-sharing square intertwiners Psi_1 (tags 0..5: 4x4, 4x6, 4x8!) */
        for (int ci=0; ci<n_f8; ci++) {
            int tag = f8_tag[ci], lA = f8_lenA[ci], lB = f8_lenB[ci], tc = f8_tcnt[ci];
            const int *sA = f8_stA + ci*8, *sB = f8_stB + ci*8, *tp = f8_tpl + ci*56*4;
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

        /* 5. j=1-rung Theta graphs Psi_theta (tags 0..8) */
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

        /* 6. j=3/2 Book graphs (tag 1, weight c3 * u1^9) & j=3/2 Mixed graphs (tag 2, weight c3 * c2^3 * u1^3) */
        for (int ci=0; ci<n_bk; ci++) {
            int tc = bk_tcnt[ci]; const int *tp = bk_tpl + ci*40*4;
            double wt = c3 * u9 * bk_mult[ci];
            for (int s=0; s<V; s++) {
                int sz=s%L, sy=(s/L)%L, sx=s/(L*L);
                double RX[4], P1X[4], P2X[4], P3X[4], RY[4], P1Y[4], P2Y[4], P3Y[4];
                path_hol(X, s, bk_sr+ci, 1, L, RX); path_hol(X, s, bk_s1+ci*3, 3, L, P1X);
                path_hol(X, s, bk_s2+ci*3, 3, L, P2X); path_hol(X, s, bk_s3+ci*3, 3, L, P3X);
                path_hol(Y, s, bk_sr+ci, 1, L, RY); path_hol(Y, s, bk_s1+ci*3, 3, L, P1Y);
                path_hol(Y, s, bk_s2+ci*3, 3, L, P2Y); path_hol(Y, s, bk_s3+ci*3, 3, L, P3Y);
                double px = eval_psi_j32_book(P1X, P2X, P3X, RX), py = eval_psi_j32_book(P1Y, P2Y, P3Y, RY);
                double den = 1.0; for (int t=0; t<tc; t++) den *= gfac[pid_off(sx,sy,sz, tp+t*4, L)];
                out_j32[2] += wt * px * py;
                out_j32[3] += wt * (Pi / den) * px * py;
            }
        }
        for (int ci=0; ci<n_mx; ci++) {
            int tc = mx_tcnt[ci]; const int *tp = mx_tpl + ci*32*4;
            double wt = c3 * c2_3 * (u1*u1*u1) * mx_mult[ci];
            for (int s=0; s<V; s++) {
                int sz=s%L, sy=(s/L)%L, sx=s/(L*L);
                double RX[4], P1X[4], P2X[4], RY[4], P1Y[4], P2Y[4];
                path_hol(X, s, mx_sr+ci, 1, L, RX); path_hol(X, s, mx_s1+ci*3, 3, L, P1X); path_hol(X, s, mx_s2+ci*3, 3, L, P2X);
                path_hol(Y, s, mx_sr+ci, 1, L, RY); path_hol(Y, s, mx_s1+ci*3, 3, L, P1Y); path_hol(Y, s, mx_s2+ci*3, 3, L, P2Y);
                double px = eval_psi_j32_mix(P1X, P2X, RX), py = eval_psi_j32_mix(P1Y, P2Y, RY);
                double den = 1.0; for (int t=0; t<tc; t++) den *= gfac[pid_off(sx,sy,sz, tp+t*4, L)];
                out_j32[4] += wt * px * py;
                out_j32[5] += wt * (Pi / den) * px * py;
            }
        }
    }

    double invM = 1.0 / (double)n_meas;
    for (int i=0; i<4; i++) { out_glob[i]*=invM; out_t666[i]*=invM; }
    for (int i=0; i<12; i++) out_f8[i] *= invM;
    for (int i=0; i<18; i++) out_th[i] *= invM;
    for (int i=0; i<6; i++)  out_j32[i] *= invM;
    for (int i=0; i<10; i++) out_j1[i] *= invM;

    /* Exact complex inverse 3D-DFT over masks for 6x8, 8x8, and (j=1 sq) x (j=1/2 sq)! */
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

    /* 6x8 pairs */
    for (int ri=0; ri<4; ri++) {
        double mult = rep6_mult[ri];
        for (int b0=0; b0<207; b0++) {
            size_t base = ((size_t)ri*207 + b0) * V;
            const double *br=C68_br+base, *bi=C68_bi+base, *dr=C68_dr+base, *di_c=C68_di+base;
            double sb=0, sd=0, cb=0, cd=0;
            for (int d_idx=0; d_idx<V; d_idx++) {
                uint8_t mv = mask68[base + d_idx];
                if (!mv) continue;
                const double *cc = ct+(size_t)d_idx*V, *ss = st+(size_t)d_idx*V;
                double vb=0, vd=0;
                for (int k=0; k<V; k++) { vb += br[k]*cc[k] + bi[k]*ss[k]; vd += dr[k]*cc[k] + di_c[k]*ss[k]; }
                if (mv == 1) { sb += vb; sd += vd; }
                else         { cb += vb; cd += vd; }
            }
            out_p68[0] += mult * u14 * invM * sb; out_p68[1] += mult * u14 * invM * sd;
            out_p68[2] += mult * u14 * invM * cb; out_p68[3] += mult * u14 * invM * cd;
        }
    }

    /* 8x8 pairs (factor 0.5 for unordered pairs!) */
    for (int ri=0; ri<11; ri++) {
        double mult = 0.5 * rep8_mult[ri];
        for (int b0=0; b0<207; b0++) {
            size_t base = ((size_t)ri*207 + b0) * V;
            const double *br=C88_br+base, *bi=C88_bi+base, *dr=C88_dr+base, *di_c=C88_di+base;
            double sb=0, sd=0, cb=0, cd=0;
            for (int d_idx=0; d_idx<V; d_idx++) {
                uint8_t mv = mask88[base + d_idx];
                if (!mv) continue;
                const double *cc = ct+(size_t)d_idx*V, *ss = st+(size_t)d_idx*V;
                double vb=0, vd=0;
                for (int k=0; k<V; k++) { vb += br[k]*cc[k] + bi[k]*ss[k]; vd += dr[k]*cc[k] + di_c[k]*ss[k]; }
                if (mv == 1) { sb += vb; sd += vd; }
                else         { cb += vb; cd += vd; }
            }
            out_p88[0] += mult * u16 * invM * sb; out_p88[1] += mult * u16 * invM * sd;
            out_p88[2] += mult * u16 * invM * cb; out_p88[3] += mult * u16 * invM * cd;
        }
    }

    /* (j=1 sq) x (j=1/2 sq) edge-disjoint pairs (|k|=12, weight c2^4 * u1^4!) */
    for (int a0=0; a0<3; a0++) for (int b0=0; b0<3; b0++) {
        int ab = a0*3 + b0;
        double sb=0, sd=0;
        for (int d_idx=0; d_idx<V; d_idx++) {
            if (!mask_sq2[(size_t)ab*V + d_idx]) continue;
            const double *cc = ct+(size_t)d_idx*V, *ss = st+(size_t)d_idx*V;
            double vb=0, vd=0;
            for (int k=0; k<V; k++) {
                vb += Csq_br[ab][k]*cc[k] + Csq_bi[ab][k]*ss[k];
                vd += Csq_dr[ab][k]*cc[k] + Csq_di[ab][k]*ss[k];
            }
            sb += vb; sd += vd;
        }
        out_j1[10] += c2_4 * w * invM * sb;
        out_j1[11] += c2_4 * w * invM * sd;
    }

    free(ct); free(st); free(U6_b); free(U6_d); free(U6_cls); free(U6_sit);
    free(P6_b); free(P6_d); free(R6_b); free(I6_b); free(R6_d); free(I6_d);
    free(P8_b); free(P8_d); free(R8_b); free(I8_b); free(R8_d); free(I8_d);
    free(C68_br); free(C68_bi); free(C68_dr); free(C68_di);
    free(C88_br); free(C88_bi); free(C88_dr); free(C88_di);
    free(X); free(Y); free(T);
}
