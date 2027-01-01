/*
 * _wave68_branch_targets_kernel.c
 * ===============================
 * Wave 68 EXP 1 (Route F — Agent 6): Exact 6^3 b_W = 1.020 `B_branch` (#227) Closeout Targets!
 *
 *   1. EXP 1.1 — Single-Slice #208 Tilted Magnetic Law nu (L^2 dmu, F_nu = 1/0.97796^2 = 1.045581348):
 *        - Built-in Z_p 3-ch calibration across all 216 momenta (asserts beta_op ~ 0.0033 at b = 1.020);
 *        - (i)   Theta10 (`72,576` total = `336` ch: `324` neutral `69,984` + `12` odd-flux `2,592`),
 *                exact `336 x 336` Hermitian Gram at all 20 O_h-rep momenta + exact O_h-orbit real-space
 *                cross-correlation (for zero-bias split-half CV spectral norm & Gershgorin row sum!);
 *        - (ii)  Sq6_Psi1 (`127,008` total = `588` ch: `576` neutral `124,416` + `12` odd-flux `2,592`),
 *                exact `588 x 588` Hermitian Gram at all 20 O_h-rep momenta + exact O_h-orbit real-space
 *                cross-correlation;
 *        - (iii) Y0_6x8 (`172,431,504` separated 6x8 pairs):
 *                  * Exact `25 x 25` G^(6)(k) at all 216 momenta & `207 x 207` G^(8)(k) at 20 O_h-rep momenta
 *                    + `11 x 207 x 216` R^(8) (giving exact tensor product ||G6||*||G8|| and row-sum product!);
 *                  * Exact non-factorized `44 x 44` O_h-orbit-pair Gram (4 len-6 x 11 len-8 orbits) at all 20
 *                    O_h-rep total momenta k AND exact `132 x 132` distance-binned (d_inf = 1, 2, 3) Gram at k=0;
 *                  * Exact `4 x 207 x 216` pair means for zero-bias CV rank-1 mean norm ||m^(6x8)||_2^2!
 *   2. EXP 1.2 — Exact 2-Slice Open-Law Dressed MC Norms (b_W = 1.020, #220 lambda = 1.67219):
 *        - ALL `6 x Theta10` (`|k|=16`, 352.7M pairs) & ALL `6 x Sq6_Psi1` (`|k|=16`, 617.3M pairs)
 *          edge-disjoint pairs (SEPARATED vs CONTACTING, neutral vs odd-flux) via exact O_h + 3D-DFT!
 *        - 8 representative `n = 20` connected branching families spanning ALL #227 §5.1–§5.3 topologies
 *          (4x16 planar/3D Psi_1, 4x8x8 & 6x6x8 2-vertex double/single Psi, Theta20 (1,3,15) & (1,9,9),
 *           and 1-edge j=1 bridge 6--e--12)!
 *   3. Phase 0 exact Haar-orthonormality & local gauge-invariance self-tests for all #227 §5.1–§5.3 states!
 *
 * STRICTLY INSIDE /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp/
 * Compile:
 *   cc -O3 -march=native -shared -fPIC -Wall -Wextra -Werror \
 *      -o _wave68_branch_targets_kernel.so _wave68_branch_targets_kernel.c -lm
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

/* Exact Kennedy-Pendleton heatbath for exp(kappa * dot(U, S)) */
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
static inline int path_hol_end(const double *U, int s0, const int *steps, int len, int L, double out[4]) {
    int s = s0; q_id(out);
    for (int i=0; i<len; i++) {
        int st = steps[i], d = st >> 1, rev = st & 1;
        double tmp[4];
        if (!rev) { q_mul(out, U + (s*3 + d)*4, tmp); s = shift3(s, d, +1, L); }
        else      { s = shift3(s, d, -1, L); q_mul_dag(out, U + (s*3 + d)*4, tmp); }
        out[0]=tmp[0]; out[1]=tmp[1]; out[2]=tmp[2]; out[3]=tmp[3];
    }
    return s;
}
static inline void path_hol(const double *U, int s0, const int *steps, int len, int L, double out[4]) {
    (void)path_hol_end(U, s0, steps, len, L, out);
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

/* Exact single-slice #208 tilted magnetic law nu prop L(X)^2 dmu(X) (pure Wilson) */
static double sweep_mag_nu_w(int L, double b, double aw, double *U, rng_t *r) {
    int V = L*L*L, acc = 0, tot = 0;
    double b_prop = b + 4.0*aw;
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
            log_rat += b*(tn - to) + 2.0*(log(1.0 + 2.0*aw*tn) - log(1.0 + 2.0*aw*to)) - b_prop*(tn - to);
        }
        tot++;
        if (log_rat >= 0.0 || rng_dbl(r) < exp(log_rat)) { memcpy(U+(s*3+mu)*4, Unew, 4*sizeof(double)); acc++; }
    }
    return (double)acc / (double)tot;
}

/* Exact 2-slice open-boundary Wilson heatbath sweep */
static void sweep_open_2slice_w(int L, double b, double *X, double *Y, double *T, rng_t *r) {
    int V = L*L*L;
    for (int s=0; s<V; s++) for (int mu=0; mu<3; mu++) {
        int smu = shift3(s, mu, +1, L);
        double S_list[4][4], Sp[4], t1[4], t2[4], S[4];
        staples_3d_list(X, s, mu, L, S_list, Sp);
        q_mul(T+s*4, Y+(s*3+mu)*4, t1); q_mul_dag(t1, T+smu*4, t2);
        for (int k=0;k<4;k++) S[k] = Sp[k] + t2[k];
        su2_heatbath(b, S, r, X+(s*3+mu)*4);
    }
    for (int s=0; s<V; s++) for (int mu=0; mu<3; mu++) {
        int smu = shift3(s, mu, +1, L);
        double S_list[4][4], Sp[4], t1[4], t2[4], S[4];
        staples_3d_list(Y, s, mu, L, S_list, Sp);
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

/* ==================== Exact 3D DFT & IFFT on 6^3 ==================== */
static double CTAB6[6][6], STAB6[6][6];
static int dft6_ready = 0;
static void init_dft6(void) {
    if (dft6_ready) return;
    double ang = 2.0 * M_PI / 6.0;
    for (int k=0;k<6;k++) for (int n=0;n<6;n++) { CTAB6[k][n]=cos(ang*k*n); STAB6[k][n]=-sin(ang*k*n); }
    dft6_ready = 1;
}
static void dft3d_real6(const double *in, double *re, double *im) {
    init_dft6();
    double t1r[216], t1i[216], t2r[216], t2i[216];
    for (int x=0;x<6;x++) for (int y=0;y<6;y++) {
        int base=(x*6+y)*6;
        for (int kz=0;kz<6;kz++) {
            double sr=0, si=0;
            for (int z=0;z<6;z++) { double v=in[base+z]; sr+=v*CTAB6[kz][z]; si+=v*STAB6[kz][z]; }
            t1r[base+kz]=sr; t1i[base+kz]=si;
        }
    }
    for (int x=0;x<6;x++) for (int kz=0;kz<6;kz++) for (int ky=0;ky<6;ky++) {
        double sr=0, si=0;
        for (int y=0;y<6;y++) {
            int idx=(x*6+y)*6+kz; double vr=t1r[idx], vi=t1i[idx], c=CTAB6[ky][y], s=STAB6[ky][y];
            sr += vr*c - vi*s; si += vr*s + vi*c;
        }
        int o=(x*6+ky)*6+kz; t2r[o]=sr; t2i[o]=si;
    }
    for (int ky=0;ky<6;ky++) for (int kz=0;kz<6;kz++) for (int kx=0;kx<6;kx++) {
        double sr=0, si=0;
        for (int x=0;x<6;x++) {
            int idx=(x*6+ky)*6+kz; double vr=t2r[idx], vi=t2i[idx], c=CTAB6[kx][x], s=STAB6[kx][x];
            sr += vr*c - vi*s; si += vr*s + vi*c;
        }
        int o=(kx*6+ky)*6+kz; re[o]=sr; im[o]=si;
    }
}
/* Real part of exact 3D inverse DFT: out[x] = (1/216) Re sum_k (re[k] + i im[k]) exp(+2pi i k.x / 6) */
static void idft3d_to_real6(const double *re, const double *im, double *out) {
    init_dft6();
    double t1r[216], t1i[216], t2r[216], t2i[216];
    for (int kx=0;kx<6;kx++) for (int ky=0;ky<6;ky++) {
        int base=(kx*6+ky)*6;
        for (int z=0;z<6;z++) {
            double sr=0, si=0;
            for (int kz=0;kz<6;kz++) {
                double vr=re[base+kz], vi=im[base+kz], c=CTAB6[kz][z], s=-STAB6[kz][z];
                sr += vr*c - vi*s; si += vr*s + vi*c;
            }
            t1r[base+z]=sr; t1i[base+z]=si;
        }
    }
    for (int kx=0;kx<6;kx++) for (int z=0;z<6;z++) for (int y=0;y<6;y++) {
        double sr=0, si=0;
        for (int ky=0;ky<6;ky++) {
            int idx=(kx*6+ky)*6+z; double vr=t1r[idx], vi=t1i[idx], c=CTAB6[ky][y], s=-STAB6[ky][y];
            sr += vr*c - vi*s; si += vr*s + vi*c;
        }
        int o=(kx*6+y)*6+z; t2r[o]=sr; t2i[o]=si;
    }
    double invV = 1.0 / 216.0;
    for (int y=0;y<6;y++) for (int z=0;z<6;z++) for (int x=0;x<6;x++) {
        double sr=0;
        for (int kx=0;kx<6;kx++) {
            int idx=(kx*6+y)*6+z; double vr=t2r[idx], vi=t2i[idx], c=CTAB6[kx][x], s=-STAB6[kx][x];
            sr += vr*c - vi*s;
        }
        out[(x*6+y)*6+z] = sr * invV;
    }
}

/* ==================== Exact Haar-Orthonormal #227 §5.1–§5.3 Branching States ==================== */
/* #227 §5.1: Single 4-valent vertex Psi_1(U, Q) = (2/sqrt(3)) Tr(U' Q) = (-4/sqrt(3)) (u_vec . q_vec) */
static inline double eval_psi_fig8(const double A[4], const double B[4]) {
    return (-4.0 / sqrt(3.0)) * (A[1]*B[1] + A[2]*B[2] + A[3]*B[3]);
}
/* #227 §5.3 case 2: One doubled edge R + two paths P1, P2: (2/sqrt(3))*(3xy - u.v) */
static inline double eval_psi_theta(const double P1[4], const double P2[4], const double R[4]) {
    double A[4], B[4], C[4];
    q_mul_dag(P1, R, A); q_mul_dag(P2, R, B); q_mul_dag(P1, P2, C);
    return (1.0 / sqrt(3.0)) * (8.0*A[0]*B[0] - 2.0*C[0]);
}
/* #227 §5.3 case 1: One doubled edge H bridging loops U, V: (2/sqrt(3)) Tr(U' H V' H*) */
static inline double eval_psi_bridge(const double U[4], const double V[4], const double H[4]) {
    double Up[4] = {0.0, U[1], U[2], U[3]};
    double Vp[4] = {0.0, V[1], V[2], V[3]};
    double t1[4], t2[4], t3[4];
    q_mul(Up, H, t1);
    q_mul(t1, Vp, t2);
    q_mul_dag(t2, H, t3);
    return (4.0 / sqrt(3.0)) * t3[0];
}
/* #227 §5.2 Eq. (97): Two 4-valent vertices double replacement (4/3) Tr(U' A V' B) */
static inline double eval_psi_2v_double(const double U[4], const double A[4], const double V[4], const double B[4]) {
    double Up[4] = {0.0, U[1], U[2], U[3]};
    double Vp[4] = {0.0, V[1], V[2], V[3]};
    double t1[4], t2[4], t3[4];
    q_mul(Up, A, t1);
    q_mul(t1, Vp, t2);
    q_mul(t2, B, t3);
    return (8.0 / 3.0) * t3[0];
}
/* #227 §5.2 Eq. (95): Two 4-valent vertices single replacement (2/sqrt(3)) Tr(U' A B) Tr(V) */
static inline double eval_psi_2v_single(const double U[4], const double A[4], const double V[4], const double B[4]) {
    double AB[4]; q_mul(A, B, AB);
    return eval_psi_fig8(U, AB) * (2.0 * V[0]);
}

/* ==================== PHASE 0 SELF-TESTS ==================== */
void test_wave68_exp1_states(uint64_t seed, double out_errs[11]) {
    /*
     * [0]=psi2v_norm, [1]=psi2v_orth_prod, [2]=psi2v_orth_sing,
     * [3]=psi1v_norm, [4]=br_norm, [5]=br_orth_prod,
     * [6]=gauge_inv_all, [7]=dft_idft_roundtrip, [8]=theta_eq118_match,
     * [9]=xcorr_plus_dx_err, [10]=conv_mask_err
     */
    rng_t rng; rng_seed(&rng, seed);
    int N = 250000;
    double n2v=0, o2p=0, o2s1=0, o2s2=0, n1v=0, nbr=0, obrp=0, max_th=0;
    for (int i=0; i<N; i++) {
        double U[4], A[4], V[4], B[4], H[4], AB[4];
        q_rand(&rng, U); q_rand(&rng, A); q_rand(&rng, V); q_rand(&rng, B); q_rand(&rng, H);
        q_mul(A, B, AB);
        double prod = (2.0*U[0])*(2.0*AB[0])*(2.0*V[0]);
        double s1 = eval_psi_2v_single(U, A, V, B);
        double s2 = eval_psi_2v_single(V, B, U, A);
        double d2 = eval_psi_2v_double(U, A, V, B);
        n2v += d2*d2; o2p += d2*prod; o2s1 += d2*s1; o2s2 += d2*s2;
        n1v += s1*s1;
        double br = eval_psi_bridge(U, V, H);
        nbr += br*br; obrp += br*(4.0*U[0]*V[0]);
        /* Check #227 Eq. (118) exact algebraic match with eval_psi_theta */
        double th1 = eval_psi_theta(U, V, H);
        double a1[4], b1[4]; q_mul_dag(U, H, a1); q_mul_dag(V, H, b1);
        double th2 = (2.0 / sqrt(3.0)) * (3.0*a1[0]*b1[0] - (a1[1]*b1[1] + a1[2]*b1[2] + a1[3]*b1[3]));
        double dth = fabs(th1 - th2);
        if (dth > max_th) max_th = dth;
    }
    out_errs[0] = fabs(n2v/N - 1.0);
    out_errs[1] = fabs(o2p/N);
    out_errs[2] = fmax(fabs(o2s1/N), fabs(o2s2/N));
    out_errs[3] = fabs(n1v/N - 1.0);
    out_errs[4] = fabs(nbr/N - 1.0);
    out_errs[5] = fabs(obrp/N);
    out_errs[8] = max_th;

    /* Local gauge invariance at both vertices (gu, gv) */
    double eg = 0.0;
    for (int i=0; i<300; i++) {
        double U[4], A[4], V[4], B[4], H[4], gu[4], gv[4], t[4];
        double Ug[4], Ag[4], Vg[4], Bg[4], Hg[4];
        q_rand(&rng, U); q_rand(&rng, A); q_rand(&rng, V); q_rand(&rng, B); q_rand(&rng, H);
        q_rand(&rng, gu); q_rand(&rng, gv);
        /* U at v1: gu U gu^-1; A from v1->v2: gu A gv^-1; V at v2: gv V gv^-1; B from v2->v1: gv B gu^-1; H from v1->v2: gu H gv^-1 */
        q_mul(gu, U, t); q_mul_dag(t, gu, Ug);
        q_mul(gu, A, t); q_mul_dag(t, gv, Ag);
        q_mul(gv, V, t); q_mul_dag(t, gv, Vg);
        q_mul(gv, B, t); q_mul_dag(t, gu, Bg);
        q_mul(gu, H, t); q_mul_dag(t, gv, Hg);
        double e1 = fabs(eval_psi_2v_double(U, A, V, B) - eval_psi_2v_double(Ug, Ag, Vg, Bg));
        double e2 = fabs(eval_psi_2v_single(U, A, V, B) - eval_psi_2v_single(Ug, Ag, Vg, Bg));
        double e3 = fabs(eval_psi_bridge(U, V, H)       - eval_psi_bridge(Ug, Vg, Hg));
        if (e1 > eg) eg = e1; if (e2 > eg) eg = e2; if (e3 > eg) eg = e3;
    }
    out_errs[6] = eg;

    /* 3D DFT -> IDFT roundtrip + exact +dx cross-correlation & mask-shift convolution check! */
    double fa[216], fb[216], fm[216], ra[216], ia[216], rb[216], ib[216], rm[216], im[216];
    double pr[216], pi[216], out_rt[216], out_xc[216], out_cv[216];
    for (int i=0;i<216;i++) {
        fa[i] = 2.0*rng_dbl(&rng)-1.0;
        fb[i] = 2.0*rng_dbl(&rng)-1.0;
        fm[i] = (rng_dbl(&rng) < 0.7) ? 1.0 : 0.0;
    }
    dft3d_real6(fa, ra, ia); dft3d_real6(fb, rb, ib); dft3d_real6(fm, rm, im);
    idft3d_to_real6(ra, ia, out_rt);
    double md = 0.0;
    for (int i=0;i<216;i++) { double d = fabs(fa[i]-out_rt[i]); if (d > md) md = d; }
    out_errs[7] = md;

    /* Check idft3d(conj(F)*G / V)[dx] == (1/V) sum_x fa[x] fb[x+dx] */
    for (int k=0;k<216;k++) {
        pr[k] = (ra[k]*rb[k] + ia[k]*ib[k]) / 216.0;
        pi[k] = (ra[k]*ib[k] - ia[k]*rb[k]) / 216.0;
    }
    idft3d_to_real6(pr, pi, out_xc);
    double mxc = 0.0;
    for (int dx=0;dx<6;dx++) for (int dy=0;dy<6;dy++) for (int dz=0;dz<6;dz++) {
        double br = 0.0;
        for (int sx=0;sx<6;sx++) for (int sy=0;sy<6;sy++) for (int sz=0;sz<6;sz++)
            br += fa[(sx*6+sy)*6+sz] * fb[(((sx+dx)%6)*6+((sy+dy)%6))*6+((sz+dz)%6)];
        double d = fabs(out_xc[(dx*6+dy)*6+dz] - br / 216.0);
        if (d > mxc) mxc = d;
    }
    out_errs[9] = mxc;

    /* Check idft3d(conj(M_hat)*G_hat)[x] == sum_{dx} fm[dx] fb[x+dx] */
    for (int k=0;k<216;k++) {
        double mr = rm[k], mi = -im[k]; /* conj(M_hat) */
        pr[k] = mr*rb[k] - mi*ib[k];
        pi[k] = mr*ib[k] + mi*rb[k];
    }
    idft3d_to_real6(pr, pi, out_cv);
    double mcv = 0.0;
    for (int sx=0;sx<6;sx++) for (int sy=0;sy<6;sy++) for (int sz=0;sz<6;sz++) {
        double br = 0.0;
        for (int dx=0;dx<6;dx++) for (int dy=0;dy<6;dy++) for (int dz=0;dz<6;dz++)
            br += fm[(dx*6+dy)*6+dz] * fb[(((sx+dx)%6)*6+((sy+dy)%6))*6+((sz+dz)%6)];
        double d = fabs(out_cv[(sx*6+sy)*6+sz] - br);
        if (d > mcv) mcv = d;
    }
    out_errs[10] = mcv;
}

/* ==================== EXP 1.1: SINGLE-SLICE #208 MAGNETIC nu BRANCH TARGETS GRAM ==================== */
void run_wave68_exp1_mag_nu_branch_chain(
    double b, double u1, int n_therm, int n_meas, int n_skip, uint64_t seed,
    /* 20 O_h-rep momentum indices in [0..215] */
    const int k20_idx[20],
    /* Theta10: n_th (336) channels + n_th_orb O_h-orbit representative indices */
    int n_th, const int *th_lr, const int *th_str, const int *th_l1, const int *th_st1,
    const int *th_l2, const int *th_st2, const int *th_tcnt, const int *th_tpl,
    int n_th_orb, const int *th_orb_rep,
    /* Sq6_Psi1: n_sq6 (588) channels + n_sq6_orb O_h-orbit representative indices */
    int n_sq6, const int *sq6_stA, const int *sq6_stB, const int *sq6_tcnt, const int *sq6_tpl,
    int n_sq6_orb, const int *sq6_orb_rep,
    /* 25 len-6 + 207 len-8 + 4 len-6 O_h reps & orbit id + 11 len-8 O_h reps & orbit id + exact mask68_full (25*207*216) */
    const int *l6_steps, const int *l6_tcnt, const int *l6_tpl,
    const int *l6_orb_of, const int *rep6_idx,
    const int *l8_steps, const int *l8_tcnt, const int *l8_tpl,
    const int *l8_orb_of, const int *rep8_idx,
    const double *M68_hat_re, const double *M68_hat_im, /* (25, 207, 216): conj(DFT(mask68==1)) */
    const double *M68d1_hat_re, const double *M68d1_hat_im, /* (25, 207, 216): conj(DFT(mask68==1 & dinf==1)) */
    const double *M68d2_hat_re, const double *M68d2_hat_im, /* (25, 207, 216): conj(DFT(mask68==1 & dinf==2)) */
    /* Outputs */
    double *GZ_re, double *GZ_im,           /* (216, 3, 3) */
    double *Gth_re, double *Gth_im,         /* (20, n_th, n_th) */
    double *Rth_out,                         /* (n_th_orb, n_th, 216) */
    double *Gsq6_re, double *Gsq6_im,       /* (20, n_sq6, n_sq6) */
    double *Rsq6_out,                        /* (n_sq6_orb, n_sq6, 216) */
    double *G6_re, double *G6_im,           /* (216, 25, 25) */
    double *G8_re, double *G8_im,           /* (20, 207, 207) */
    double *R8_out,                          /* (11, 207, 216) */
    double *Gy68_re, double *Gy68_im,       /* (20, 44, 44) */
    double *Gy68d_k0,                        /* (132, 132) real */
    double *M68_mean_out,                    /* (4, 207, 216) exact pair means */
    double *diag_out
) {
    const int L = 6, V = 216, m = 3*V;
    double *U = (double*)malloc((size_t)m * 4 * sizeof(double));
    rng_t rng; rng_seed(&rng, seed);
    for (int i=0; i<m; i++) q_rand(&rng, U+i*4);

    double w = u1*u1*u1*u1, a = 2.0*u1, aw = a*w, sw = sqrt(w), c_sc = sqrt(1.0 + w*a*a);
    for (int t=0; t<n_therm; t++) sweep_mag_nu_w(L, b, aw, U, &rng);

    memset(GZ_re,   0, (size_t)V*9*sizeof(double));
    memset(GZ_im,   0, (size_t)V*9*sizeof(double));
    memset(Gth_re,  0, (size_t)20*n_th*n_th*sizeof(double));
    memset(Gth_im,  0, (size_t)20*n_th*n_th*sizeof(double));
    memset(Rth_out, 0, (size_t)n_th_orb*n_th*V*sizeof(double));
    memset(Gsq6_re, 0, (size_t)20*n_sq6*n_sq6*sizeof(double));
    memset(Gsq6_im, 0, (size_t)20*n_sq6*n_sq6*sizeof(double));
    memset(Rsq6_out,0, (size_t)n_sq6_orb*n_sq6*V*sizeof(double));
    memset(G6_re,   0, (size_t)V*25*25*sizeof(double));
    memset(G6_im,   0, (size_t)V*25*25*sizeof(double));
    memset(G8_re,   0, (size_t)20*207*207*sizeof(double));
    memset(G8_im,   0, (size_t)20*207*207*sizeof(double));
    memset(R8_out,  0, (size_t)11*207*V*sizeof(double));
    memset(Gy68_re, 0, (size_t)20*44*44*sizeof(double));
    memset(Gy68_im, 0, (size_t)20*44*44*sizeof(double));
    memset(Gy68d_k0,0, (size_t)132*132*sizeof(double));
    memset(M68_mean_out, 0, (size_t)4*207*V*sizeof(double));

    double fInv[648], Zv[3][216], Zr[3][216], Zi[3][216];
    double (*Rth)[216]  = malloc((size_t)n_th  * 216 * sizeof(double));
    double (*Ith)[216]  = malloc((size_t)n_th  * 216 * sizeof(double));
    double (*Rsq)[216]  = malloc((size_t)n_sq6 * 216 * sizeof(double));
    double (*Isq)[216]  = malloc((size_t)n_sq6 * 216 * sizeof(double));
    double (*F6)[216]   = malloc((size_t)25    * 216 * sizeof(double));
    double (*R6)[216]   = malloc((size_t)25    * 216 * sizeof(double));
    double (*I6)[216]   = malloc((size_t)25    * 216 * sizeof(double));
    double (*R8)[216]   = malloc((size_t)207   * 216 * sizeof(double));
    double (*I8)[216]   = malloc((size_t)207   * 216 * sizeof(double));
    double (*Y68)[216]  = malloc((size_t)44    * 216 * sizeof(double));
    double (*Ry68)[216] = malloc((size_t)44    * 216 * sizeof(double));
    double (*Iy68)[216] = malloc((size_t)44    * 216 * sizeof(double));
    double fbuf[216], pr[216], pi[216], rr[216];
    double wr_all[11][216], wi_all[11][216], wr_d1[11][216], wi_d1[11][216], wr_d2[11][216], wi_d2[11][216];
    double w_all_x[216], w_d1_x[216], w_d2_x[216];
    double y68d_vec[132];

    double acc_sum = 0.0, invV = 1.0 / (double)V;

    for (int im=0; im<n_meas; im++) {
        for (int k=0; k<n_skip; k++) acc_sum += sweep_mag_nu_w(L, b, aw, U, &rng);
        for (int s=0; s<V; s++) for (int pl=0; pl<3; pl++) {
            double h[4]; plaq_hol(U, s, pl, L, h);
            double xv = 2.0*h[0];
            fInv[s*3 + pl] = c_sc / (1.0 + aw*xv);
            Zv[pl][s] = sw * (xv - a) / (1.0 + aw*xv);
        }
        /* 0. Z_p baseline across all 216 momenta */
        for (int pl=0; pl<3; pl++) dft3d_real6(Zv[pl], Zr[pl], Zi[pl]);
        for (int k=0; k<V; k++) for (int i=0;i<3;i++) for (int j=i;j<3;j++) {
            double re = (Zr[i][k]*Zr[j][k] + Zi[i][k]*Zi[j][k]) * invV;
            double ii = (Zi[i][k]*Zr[j][k] - Zr[i][k]*Zi[j][k]) * invV;
            GZ_re[k*9 + i*3 + j] += re; GZ_im[k*9 + i*3 + j] += ii;
            if (j != i) { GZ_re[k*9 + j*3 + i] += re; GZ_im[k*9 + j*3 + i] -= ii; }
        }

        /* 1. Theta10 (`n_th = 336` channels) */
        for (int c=0; c<n_th; c++) {
            int lr = th_lr[c], l1 = th_l1[c], l2 = th_l2[c], tc = th_tcnt[c];
            const int *sr = th_str + c*4, *s1 = th_st1 + c*6, *s2 = th_st2 + c*6, *tp = th_tpl + c*40*4;
            for (int s=0; s<V; s++) {
                int sz=s%6, sy=(s/6)%6, sx=s/36;
                double hR[4], h1[4], h2[4];
                path_hol(U, s, sr, lr, L, hR); path_hol(U, s, s1, l1, L, h1); path_hol(U, s, s2, l2, L, h2);
                double phi = 1.0; for (int t=0; t<tc; t++) phi *= fInv[pid_off(sx,sy,sz, tp+t*4, L)];
                fbuf[s] = eval_psi_theta(h1, h2, hR) * phi;
            }
            dft3d_real6(fbuf, Rth[c], Ith[c]);
        }
        for (int ik=0; ik<20; ik++) {
            int k = k20_idx[ik];
            double *Gr = Gth_re + (size_t)ik * n_th * n_th;
            double *Gi = Gth_im + (size_t)ik * n_th * n_th;
            for (int i=0; i<n_th; i++) {
                double ri = Rth[i][k], ii = Ith[i][k];
                for (int j=i; j<n_th; j++) {
                    double rj = Rth[j][k], ij = Ith[j][k];
                    double re = (ri*rj + ii*ij) * invV;
                    double imv = (ii*rj - ri*ij) * invV;
                    Gr[(size_t)i*n_th + j] += re; Gi[(size_t)i*n_th + j] += imv;
                    if (j != i) { Gr[(size_t)j*n_th + i] += re; Gi[(size_t)j*n_th + i] -= imv; }
                }
            }
        }
        for (int io=0; io<n_th_orb; io++) {
            int a0 = th_orb_rep[io];
            for (int b0=0; b0<n_th; b0++) {
                for (int k=0; k<V; k++) {
                    pr[k] = (Rth[a0][k]*Rth[b0][k] + Ith[a0][k]*Ith[b0][k]) * invV;
                    pi[k] = (Rth[a0][k]*Ith[b0][k] - Ith[a0][k]*Rth[b0][k]) * invV;
                }
                idft3d_to_real6(pr, pi, rr);
                double *dst = Rth_out + ((size_t)io*n_th + b0)*V;
                for (int dx=0; dx<V; dx++) dst[dx] += rr[dx];
            }
        }

        /* 2. Sq6_Psi1 (`n_sq6 = 588` channels) */
        for (int c=0; c<n_sq6; c++) {
            int tc = sq6_tcnt[c];
            const int *sA = sq6_stA + c*4, *sB = sq6_stB + c*6, *tp = sq6_tpl + c*44*4;
            for (int s=0; s<V; s++) {
                int sz=s%6, sy=(s/6)%6, sx=s/36;
                double hA[4], hB[4];
                path_hol(U, s, sA, 4, L, hA); path_hol(U, s, sB, 6, L, hB);
                double phi = 1.0; for (int t=0; t<tc; t++) phi *= fInv[pid_off(sx,sy,sz, tp+t*4, L)];
                fbuf[s] = eval_psi_fig8(hA, hB) * phi;
            }
            dft3d_real6(fbuf, Rsq[c], Isq[c]);
        }
        for (int ik=0; ik<20; ik++) {
            int k = k20_idx[ik];
            double *Gr = Gsq6_re + (size_t)ik * n_sq6 * n_sq6;
            double *Gi = Gsq6_im + (size_t)ik * n_sq6 * n_sq6;
            for (int i=0; i<n_sq6; i++) {
                double ri = Rsq[i][k], ii = Isq[i][k];
                for (int j=i; j<n_sq6; j++) {
                    double rj = Rsq[j][k], ij = Isq[j][k];
                    double re = (ri*rj + ii*ij) * invV;
                    double imv = (ii*rj - ri*ij) * invV;
                    Gr[(size_t)i*n_sq6 + j] += re; Gi[(size_t)i*n_sq6 + j] += imv;
                    if (j != i) { Gr[(size_t)j*n_sq6 + i] += re; Gi[(size_t)j*n_sq6 + i] -= imv; }
                }
            }
        }
        for (int io=0; io<n_sq6_orb; io++) {
            int a0 = sq6_orb_rep[io];
            for (int b0=0; b0<n_sq6; b0++) {
                for (int k=0; k<V; k++) {
                    pr[k] = (Rsq[a0][k]*Rsq[b0][k] + Isq[a0][k]*Isq[b0][k]) * invV;
                    pi[k] = (Rsq[a0][k]*Isq[b0][k] - Isq[a0][k]*Rsq[b0][k]) * invV;
                }
                idft3d_to_real6(pr, pi, rr);
                double *dst = Rsq6_out + ((size_t)io*n_sq6 + b0)*V;
                for (int dx=0; dx<V; dx++) dst[dx] += rr[dx];
            }
        }

        /* 3. Exact G6 (25 ch), G8 (207 ch), AND non-factorized Y0_6x8 (44 orb-pairs + 132 d_inf + pair means!) */
        for (int a0=0; a0<25; a0++) {
            int tc = l6_tcnt[a0]; const int *st = l6_steps + a0*6, *tp = l6_tpl + a0*32*4;
            for (int s=0; s<V; s++) {
                int sz=s%6, sy=(s/6)%6, sx=s/36;
                double h[4]; path_hol(U, s, st, 6, L, h);
                double phi = 1.0; for (int t=0; t<tc; t++) phi *= fInv[pid_off(sx,sy,sz, tp+t*4, L)];
                F6[a0][s] = 2.0*h[0] * phi;
            }
            dft3d_real6(F6[a0], R6[a0], I6[a0]);
        }
        for (int k=0; k<V; k++) {
            double *Gr = G6_re + (size_t)k*25*25, *Gi = G6_im + (size_t)k*25*25;
            for (int i=0;i<25;i++) {
                double ri=R6[i][k], ii=I6[i][k];
                for (int j=i;j<25;j++) {
                    double rj=R6[j][k], ij=I6[j][k];
                    double re=(ri*rj+ii*ij)*invV, imv=(ii*rj-ri*ij)*invV;
                    Gr[i*25+j]+=re; Gi[i*25+j]+=imv;
                    if (j!=i) { Gr[j*25+i]+=re; Gi[j*25+i]-=imv; }
                }
            }
        }
        for (int b0=0; b0<207; b0++) {
            int tc = l8_tcnt[b0]; const int *st = l8_steps + b0*8, *tp = l8_tpl + b0*36*4;
            for (int s=0; s<V; s++) {
                int sz=s%6, sy=(s/6)%6, sx=s/36;
                double h[4]; path_hol(U, s, st, 8, L, h);
                double phi = 1.0; for (int t=0; t<tc; t++) phi *= fInv[pid_off(sx,sy,sz, tp+t*4, L)];
                fbuf[s] = 2.0*h[0] * phi;
            }
            dft3d_real6(fbuf, R8[b0], I8[b0]);
        }
        for (int ik=0; ik<20; ik++) {
            int k = k20_idx[ik];
            double *Gr = G8_re + (size_t)ik*207*207, *Gi = G8_im + (size_t)ik*207*207;
            for (int i=0;i<207;i++) {
                double ri=R8[i][k], ii=I8[i][k];
                for (int j=i;j<207;j++) {
                    double rj=R8[j][k], ij=I8[j][k];
                    double re=(ri*rj+ii*ij)*invV, imv=(ii*rj-ri*ij)*invV;
                    Gr[i*207+j]+=re; Gi[i*207+j]+=imv;
                    if (j!=i) { Gr[j*207+i]+=re; Gi[j*207+i]-=imv; }
                }
            }
        }
        for (int io=0; io<11; io++) {
            int a0 = rep8_idx[io];
            for (int b0=0; b0<207; b0++) {
                for (int k=0; k<V; k++) {
                    pr[k] = (R8[a0][k]*R8[b0][k] + I8[a0][k]*I8[b0][k]) * invV;
                    pi[k] = (R8[a0][k]*I8[b0][k] - I8[a0][k]*R8[b0][k]) * invV;
                }
                idft3d_to_real6(pr, pi, rr);
                double *dst = R8_out + ((size_t)io*207 + b0)*V;
                for (int dx=0; dx<V; dx++) dst[dx] += rr[dx];
            }
        }

        /* Exact pair means (4 len-6 O_h reps x 207 len-8 x 216 shifts) for CV rank-1 mean norm ||m^(6x8)||_2^2! */
        for (int o6=0; o6<4; o6++) {
            int a0 = rep6_idx[o6];
            for (int b0=0; b0<207; b0++) {
                for (int k=0; k<V; k++) {
                    pr[k] = (R6[a0][k]*R8[b0][k] + I6[a0][k]*I8[b0][k]) * invV;
                    pi[k] = (R6[a0][k]*I8[b0][k] - I6[a0][k]*R8[b0][k]) * invV;
                }
                idft3d_to_real6(pr, pi, rr);
                double *dst = M68_mean_out + ((size_t)o6*207 + b0)*V;
                for (int dx=0; dx<V; dx++) dst[dx] += rr[dx];
            }
        }

        /* Exact non-factorized 44-ch O_h-orbit-pair fields Y_{o6, o8}(x) + 132-ch d_inf-binned k=0 vector! */
        memset(Y68, 0, (size_t)44 * 216 * sizeof(double));
        memset(y68d_vec, 0, 132 * sizeof(double));
        for (int a0=0; a0<25; a0++) {
            int o6 = l6_orb_of[a0];
            memset(wr_all, 0, sizeof(wr_all)); memset(wi_all, 0, sizeof(wi_all));
            memset(wr_d1,  0, sizeof(wr_d1));  memset(wi_d1,  0, sizeof(wi_d1));
            memset(wr_d2,  0, sizeof(wr_d2));  memset(wi_d2,  0, sizeof(wi_d2));
            for (int b0=0; b0<207; b0++) {
                int o8 = l8_orb_of[b0];
                size_t off = ((size_t)a0*207 + b0)*V;
                const double *m_r  = M68_hat_re   + off, *m_i  = M68_hat_im   + off;
                const double *m1_r = M68d1_hat_re + off, *m1_i = M68d1_hat_im + off;
                const double *m2_r = M68d2_hat_re + off, *m2_i = M68d2_hat_im + off;
                const double *gr = R8[b0], *gi = I8[b0];
                double *war = wr_all[o8], *wai = wi_all[o8];
                double *w1r = wr_d1[o8],  *w1i = wi_d1[o8];
                double *w2r = wr_d2[o8],  *w2i = wi_d2[o8];
                for (int k=0; k<V; k++) {
                    double vr = gr[k], vi = gi[k];
                    war[k] += m_r[k]*vr  - m_i[k]*vi;   wai[k] += m_r[k]*vi  + m_i[k]*vr;
                    w1r[k] += m1_r[k]*vr - m1_i[k]*vi;  w1i[k] += m1_r[k]*vi + m1_i[k]*vr;
                    w2r[k] += m2_r[k]*vr - m2_i[k]*vi;  w2i[k] += m2_r[k]*vi + m2_i[k]*vr;
                }
            }
            const double *fa = F6[a0];
            for (int o8=0; o8<11; o8++) {
                idft3d_to_real6(wr_all[o8], wi_all[o8], w_all_x);
                idft3d_to_real6(wr_d1[o8],  wi_d1[o8],  w_d1_x);
                idft3d_to_real6(wr_d2[o8],  wi_d2[o8],  w_d2_x);
                int ch44 = o6*11 + o8;
                double s_all=0, s_d1=0, s_d2=0;
                for (int s=0; s<V; s++) {
                    double fv = fa[s];
                    double va = fv * w_all_x[s];
                    double v1 = fv * w_d1_x[s];
                    double v2 = fv * w_d2_x[s];
                    Y68[ch44][s] += va;
                    s_all += va; s_d1 += v1; s_d2 += v2;
                }
                y68d_vec[ch44*3 + 0] += s_d1;
                y68d_vec[ch44*3 + 1] += s_d2;
                y68d_vec[ch44*3 + 2] += (s_all - s_d1 - s_d2);
            }
        }
        for (int ch=0; ch<44; ch++) dft3d_real6(Y68[ch], Ry68[ch], Iy68[ch]);
        for (int ik=0; ik<20; ik++) {
            int k = k20_idx[ik];
            double *Gr = Gy68_re + (size_t)ik*44*44, *Gi = Gy68_im + (size_t)ik*44*44;
            for (int i=0;i<44;i++) {
                double ri=Ry68[i][k], ii=Iy68[i][k];
                for (int j=i;j<44;j++) {
                    double rj=Ry68[j][k], ij=Iy68[j][k];
                    double re=(ri*rj+ii*ij)*invV, imv=(ii*rj-ri*ij)*invV;
                    Gr[i*44+j]+=re; Gi[i*44+j]+=imv;
                    if (j!=i) { Gr[j*44+i]+=re; Gi[j*44+i]-=imv; }
                }
            }
        }
        for (int i=0;i<132;i++) for (int j=i;j<132;j++) {
            double v = y68d_vec[i] * y68d_vec[j] * invV;
            Gy68d_k0[i*132+j] += v;
            if (j!=i) Gy68d_k0[j*132+i] += v;
        }
    }

    double invM = 1.0 / (double)n_meas;
    for (size_t i=0; i<(size_t)V*9; i++) { GZ_re[i]*=invM; GZ_im[i]*=invM; }
    for (size_t i=0; i<(size_t)20*n_th*n_th; i++) { Gth_re[i]*=invM; Gth_im[i]*=invM; }
    for (size_t i=0; i<(size_t)n_th_orb*n_th*V; i++) Rth_out[i]*=invM;
    for (size_t i=0; i<(size_t)20*n_sq6*n_sq6; i++) { Gsq6_re[i]*=invM; Gsq6_im[i]*=invM; }
    for (size_t i=0; i<(size_t)n_sq6_orb*n_sq6*V; i++) Rsq6_out[i]*=invM;
    for (size_t i=0; i<(size_t)V*25*25; i++) { G6_re[i]*=invM; G6_im[i]*=invM; }
    for (size_t i=0; i<(size_t)20*207*207; i++) { G8_re[i]*=invM; G8_im[i]*=invM; }
    for (size_t i=0; i<(size_t)11*207*V; i++) R8_out[i]*=invM;
    for (size_t i=0; i<(size_t)20*44*44; i++) { Gy68_re[i]*=invM; Gy68_im[i]*=invM; }
    for (size_t i=0; i<132*132; i++) Gy68d_k0[i]*=invM;
    for (size_t i=0; i<(size_t)4*207*V; i++) M68_mean_out[i]*=invM;
    diag_out[0] = acc_sum / (double)(n_meas * n_skip);

    free(U); free(Rth); free(Ith); free(Rsq); free(Isq);
    free(F6); free(R6); free(I6); free(R8); free(I8);
    free(Y68); free(Ry68); free(Iy68);
}

/* ==================== EXP 1.2: 2-SLICE OPEN-LAW `6 x (branch-10)` & SAMPLE `n = 20` BRANCHING ==================== */
void run_wave68_exp1_2slice_branch_chain(
    double b, double u1, double c2, int n_therm, int n_meas, int n_skip, uint64_t seed,
    /* 4 len-6 O_h reps */
    const int rep6_steps[24], const int rep6_tcnt[4], const int rep6_tpl[4*32*4], const double rep6_mult[4],
    /* Theta10 (`n_th = 336`: 0..323 neutral, 324..335 odd-flux) */
    int n_th, const int *th_lr, const int *th_str, const int *th_l1, const int *th_st1,
    const int *th_l2, const int *th_st2, const int *th_tcnt, const int *th_tpl,
    const uint8_t *mask_6_th, /* (4, n_th, 216): 0=edge-ov, 1=sep, 2=cont */
    /* Sq6_Psi1 (`n_sq6 = 588`: 0..575 neutral, 576..587 odd-flux) */
    int n_sq6, const int *sq6_stA, const int *sq6_stB, const int *sq6_tcnt, const int *sq6_tpl,
    const uint8_t *mask_6_sq6, /* (4, n_sq6, 216): 0=edge-ov, 1=sep, 2=cont */
    /* 8 sample n = 20 connected branching templates:
     *   kind: 0=Psi_1 (lenA,lenB), 1=Psi_2v_double (lenU,lenA,lenV,lenB),
     *         2=Psi_2v_single (lenU,lenA,lenV,lenB), 3=Psi_theta (lr,l1,l2), 4=Psi_bridge (lenU,lenH,lenV)
     */
    int n_b20, const int *b20_kind, const int *b20_lens, const int *b20_steps,
    const int *b20_tcnt, const int *b20_tpl,
    /* Outputs */
    double out_glob[4],     /* [0]=D, [1]=T */
    double out_6th[12],     /* [0..3]: ALL sep(bare,dr), cont(bare,dr); [4..7]: NEUT sep,cont; [8..11]: ODD sep,cont */
    double out_6sq6[12],    /* same for 6 x Sq6_Psi1 */
    double out_b20[32]      /* per-graph [bare, dressed] for each of 8 templates (with weight applied!) */
) {
    const int L = 6, V = 216, m = 3*V;
    double *X = (double*)malloc((size_t)m*4*sizeof(double));
    double *Y = (double*)malloc((size_t)m*4*sizeof(double));
    double *T = (double*)malloc((size_t)V*4*sizeof(double));
    rng_t rng; rng_seed(&rng, seed);
    for (int i=0;i<m;i++) { q_rand(&rng, X+i*4); q_rand(&rng, Y+i*4); }
    for (int i=0;i<V;i++) q_rand(&rng, T+i*4);

    for (int t=0; t<n_therm; t++) sweep_open_2slice_w(L, b, X, Y, T, &rng);

    double w = u1*u1*u1*u1, a = 2.0*u1, aw = a*w, c_sc = sqrt(1.0 + w*a*a);
    double inv_csc = 1.0 / c_sc;
    double u6 = pow(u1, 6), u8 = u6*u1*u1, u10 = u8*u1*u1, u16 = u10*u6, u18 = u16*u1*u1, u20 = u18*u1*u1;
    double w_6th = u6 * c2 * u8; /* c2 * u1^14 */
    double w_6sq = u16;          /* u1^16 */

    memset(out_glob, 0, 4*sizeof(double));
    memset(out_6th,  0, 12*sizeof(double));
    memset(out_6sq6, 0, 12*sizeof(double));
    memset(out_b20,  0, 32*sizeof(double));

    double fInvX[648], fInvY[648];
    double (*r6_br)[216] = malloc(4*216*sizeof(double)), (*i6_br)[216] = malloc(4*216*sizeof(double));
    double (*r6_dr)[216] = malloc(4*216*sizeof(double)), (*i6_dr)[216] = malloc(4*216*sizeof(double));
    double (*rth_br)[216]= malloc((size_t)n_th*216*sizeof(double)),  (*ith_br)[216]= malloc((size_t)n_th*216*sizeof(double));
    double (*rth_dr)[216]= malloc((size_t)n_th*216*sizeof(double)),  (*ith_dr)[216]= malloc((size_t)n_th*216*sizeof(double));
    double (*rsq_br)[216]= malloc((size_t)n_sq6*216*sizeof(double)), (*isq_br)[216]= malloc((size_t)n_sq6*216*sizeof(double));
    double (*rsq_dr)[216]= malloc((size_t)n_sq6*216*sizeof(double)), (*isq_dr)[216]= malloc((size_t)n_sq6*216*sizeof(double));
    double fb_br[216], fb_dr[216], pr[216], pi[216], xr_br[216], xr_dr[216];
    double invV = 1.0 / (double)V;

    for (int im=0; im<n_meas; im++) {
        for (int k=0; k<n_skip; k++) sweep_open_2slice_w(L, b, X, Y, T, &rng);
        double logLX = 0.0, logLY = 0.0;
        for (int s=0; s<V; s++) for (int pl=0; pl<3; pl++) {
            double hx[4], hy[4]; plaq_hol(X, s, pl, L, hx); plaq_hol(Y, s, pl, L, hy);
            double fx = (1.0 + aw*2.0*hx[0])*inv_csc, fy = (1.0 + aw*2.0*hy[0])*inv_csc;
            int pid = s*3 + pl;
            fInvX[pid] = 1.0 / fx; fInvY[pid] = 1.0 / fy;
            logLX += log(fx); logLY += log(fy);
        }
        double LX = exp(logLX), LY = exp(logLY), LXY = LX * LY;
        out_glob[0] += LXY;
        out_glob[1] += 0.5*(LX*LX + LY*LY);

        /* 4 len-6 O_h reps */
        for (int o6=0; o6<4; o6++) {
            int tc = rep6_tcnt[o6]; const int *st = rep6_steps + o6*6, *tp = rep6_tpl + o6*32*4;
            for (int s=0; s<V; s++) {
                int sz=s%6, sy=(s/6)%6, sx=s/36;
                double hx[4], hy[4]; path_hol(X, s, st, 6, L, hx); path_hol(Y, s, st, 6, L, hy);
                double px = 1.0, py = 1.0;
                for (int t=0; t<tc; t++) { int id = pid_off(sx,sy,sz, tp+t*4, L); px *= fInvX[id]; py *= fInvY[id]; }
                double bx = 2.0*hx[0], by = 2.0*hy[0];
                fb_br[s] = bx * by;
                fb_dr[s] = (bx*px) * (by*py);
            }
            dft3d_real6(fb_br, r6_br[o6], i6_br[o6]);
            dft3d_real6(fb_dr, r6_dr[o6], i6_dr[o6]);
        }

        /* Theta10 (`n_th = 336`) & exact 3D-DFT 6 x Theta10 */
        for (int c=0; c<n_th; c++) {
            int lr=th_lr[c], l1=th_l1[c], l2=th_l2[c], tc=th_tcnt[c];
            const int *sr=th_str+c*4, *s1=th_st1+c*6, *s2=th_st2+c*6, *tp=th_tpl+c*40*4;
            for (int s=0; s<V; s++) {
                int sz=s%6, sy=(s/6)%6, sx=s/36;
                double rx[4], a1x[4], a2x[4], ry[4], a1y[4], a2y[4];
                path_hol(X,s,sr,lr,L,rx); path_hol(X,s,s1,l1,L,a1x); path_hol(X,s,s2,l2,L,a2x);
                path_hol(Y,s,sr,lr,L,ry); path_hol(Y,s,s1,l1,L,a1y); path_hol(Y,s,s2,l2,L,a2y);
                double vx = eval_psi_theta(a1x, a2x, rx), vy = eval_psi_theta(a1y, a2y, ry);
                double px=1.0, py=1.0;
                for (int t=0; t<tc; t++) { int id = pid_off(sx,sy,sz, tp+t*4, L); px*=fInvX[id]; py*=fInvY[id]; }
                fb_br[s] = vx * vy;
                fb_dr[s] = (vx*px) * (vy*py);
            }
            dft3d_real6(fb_br, rth_br[c], ith_br[c]);
            dft3d_real6(fb_dr, rth_dr[c], ith_dr[c]);
        }
        double s_th[12] = {0};
        for (int o6=0; o6<4; o6++) {
            double mul = rep6_mult[o6];
            int odd6 = (o6 == 3) ? 1 : 0;
            for (int c=0; c<n_th; c++) {
                int odd_th = (c >= 324) ? 1 : 0;
                int is_odd = odd6 ^ odd_th;
                for (int k=0; k<V; k++) {
                    pr[k] = (r6_br[o6][k]*rth_br[c][k] + i6_br[o6][k]*ith_br[c][k]) * invV;
                    pi[k] = (r6_br[o6][k]*ith_br[c][k] - i6_br[o6][k]*rth_br[c][k]) * invV;
                }
                idft3d_to_real6(pr, pi, xr_br);
                for (int k=0; k<V; k++) {
                    pr[k] = (r6_dr[o6][k]*rth_dr[c][k] + i6_dr[o6][k]*ith_dr[c][k]) * invV;
                    pi[k] = (r6_dr[o6][k]*ith_dr[c][k] - i6_dr[o6][k]*rth_dr[c][k]) * invV;
                }
                idft3d_to_real6(pr, pi, xr_dr);
                const uint8_t *mk = mask_6_th + ((size_t)o6*n_th + c)*V;
                double sb=0, sd=0, cb=0, cd=0;
                for (int dx=0; dx<V; dx++) {
                    if (mk[dx] == 1)      { sb += xr_br[dx]; sd += xr_dr[dx]; }
                    else if (mk[dx] == 2) { cb += xr_br[dx]; cd += xr_dr[dx]; }
                }
                double mV = mul * (double)V; /* Note: idft3d already has /V, whereas sum_{x} f(x)g(x+dx) = V * idft(conj(F)*G / V) = idft(conj(F)*G)! Wait: pr has *invV so idft gives (1/V) sum_x f(x) g(x+dx) -> multiply by V! */
                s_th[0] += mV*sb; s_th[1] += mV*sd; s_th[2] += mV*cb; s_th[3] += mV*cd;
                int off = is_odd ? 8 : 4;
                s_th[off+0] += mV*sb; s_th[off+1] += mV*sd; s_th[off+2] += mV*cb; s_th[off+3] += mV*cd;
            }
        }
        for (int i=0; i<12; i+=2) { out_6th[i] += w_6th * s_th[i]; out_6th[i+1] += w_6th * LXY * s_th[i+1]; }

        /* Sq6_Psi1 (`n_sq6 = 588`) & exact 3D-DFT 6 x Sq6_Psi1 */
        for (int c=0; c<n_sq6; c++) {
            int tc=sq6_tcnt[c]; const int *sA=sq6_stA+c*4, *sB=sq6_stB+c*6, *tp=sq6_tpl+c*44*4;
            for (int s=0; s<V; s++) {
                int sz=s%6, sy=(s/6)%6, sx=s/36;
                double ax[4], bx[4], ay[4], by[4];
                path_hol(X,s,sA,4,L,ax); path_hol(X,s,sB,6,L,bx);
                path_hol(Y,s,sA,4,L,ay); path_hol(Y,s,sB,6,L,by);
                double vx = eval_psi_fig8(ax, bx), vy = eval_psi_fig8(ay, by);
                double px=1.0, py=1.0;
                for (int t=0; t<tc; t++) { int id = pid_off(sx,sy,sz, tp+t*4, L); px*=fInvX[id]; py*=fInvY[id]; }
                fb_br[s] = vx * vy;
                fb_dr[s] = (vx*px) * (vy*py);
            }
            dft3d_real6(fb_br, rsq_br[c], isq_br[c]);
            dft3d_real6(fb_dr, rsq_dr[c], isq_dr[c]);
        }
        double s_sq[12] = {0};
        for (int o6=0; o6<4; o6++) {
            double mul = rep6_mult[o6];
            int odd6 = (o6 == 3) ? 1 : 0;
            for (int c=0; c<n_sq6; c++) {
                int odd_sq = (c >= 576) ? 1 : 0;
                int is_odd = odd6 ^ odd_sq;
                for (int k=0; k<V; k++) {
                    pr[k] = (r6_br[o6][k]*rsq_br[c][k] + i6_br[o6][k]*isq_br[c][k]) * invV;
                    pi[k] = (r6_br[o6][k]*isq_br[c][k] - i6_br[o6][k]*rsq_br[c][k]) * invV;
                }
                idft3d_to_real6(pr, pi, xr_br);
                for (int k=0; k<V; k++) {
                    pr[k] = (r6_dr[o6][k]*rsq_dr[c][k] + i6_dr[o6][k]*isq_dr[c][k]) * invV;
                    pi[k] = (r6_dr[o6][k]*isq_dr[c][k] - i6_dr[o6][k]*rsq_dr[c][k]) * invV;
                }
                idft3d_to_real6(pr, pi, xr_dr);
                const uint8_t *mk = mask_6_sq6 + ((size_t)o6*n_sq6 + c)*V;
                double sb=0, sd=0, cb=0, cd=0;
                for (int dx=0; dx<V; dx++) {
                    if (mk[dx] == 1)      { sb += xr_br[dx]; sd += xr_dr[dx]; }
                    else if (mk[dx] == 2) { cb += xr_br[dx]; cd += xr_dr[dx]; }
                }
                double mV = mul * (double)V;
                s_sq[0] += mV*sb; s_sq[1] += mV*sd; s_sq[2] += mV*cb; s_sq[3] += mV*cd;
                int off = is_odd ? 8 : 4;
                s_sq[off+0] += mV*sb; s_sq[off+1] += mV*sd; s_sq[off+2] += mV*cb; s_sq[off+3] += mV*cd;
            }
        }
        for (int i=0; i<12; i+=2) { out_6sq6[i] += w_6sq * s_sq[i]; out_6sq6[i+1] += w_6sq * LXY * s_sq[i+1]; }

        /* 8 Sample n = 20 connected branching families (exact per-graph avg over all 216 sites!) */
        for (int ib=0; ib<n_b20; ib++) {
            int kind = b20_kind[ib], tc = b20_tcnt[ib];
            const int *ls = b20_lens + ib*4, *st = b20_steps + ib*32, *tp = b20_tpl + ib*80*4;
            double wt = (kind <= 2) ? u20 : (c2 * u18);
            double sb = 0.0, sd = 0.0;
            for (int s=0; s<V; s++) {
                int sz=s%6, sy=(s/6)%6, sx=s/36;
                double vx = 0.0, vy = 0.0;
                if (kind == 0) {
                    double ax[4], bx[4], ay[4], by[4];
                    path_hol(X, s, st, ls[0], L, ax); path_hol(X, s, st+ls[0], ls[1], L, bx);
                    path_hol(Y, s, st, ls[0], L, ay); path_hol(Y, s, st+ls[0], ls[1], L, by);
                    vx = eval_psi_fig8(ax, bx); vy = eval_psi_fig8(ay, by);
                } else if (kind == 1 || kind == 2) {
                    /* U at s, A: s -> s2, V at s2, B: s2 -> s */
                    double ux[4], ax[4], vx4[4], bx[4], uy[4], ay[4], vy4[4], by[4];
                    path_hol(X, s, st, ls[0], L, ux);
                    int s2 = path_hol_end(X, s, st+ls[0], ls[1], L, ax);
                    path_hol(X, s2, st+ls[0]+ls[1], ls[2], L, vx4);
                    path_hol(X, s2, st+ls[0]+ls[1]+ls[2], ls[3], L, bx);
                    path_hol(Y, s, st, ls[0], L, uy);
                    (void)path_hol_end(Y, s, st+ls[0], ls[1], L, ay);
                    path_hol(Y, s2, st+ls[0]+ls[1], ls[2], L, vy4);
                    path_hol(Y, s2, st+ls[0]+ls[1]+ls[2], ls[3], L, by);
                    if (kind == 1) { vx = eval_psi_2v_double(ux, ax, vx4, bx); vy = eval_psi_2v_double(uy, ay, vy4, by); }
                    else           { vx = eval_psi_2v_single(ux, ax, vx4, bx); vy = eval_psi_2v_single(uy, ay, vy4, by); }
                } else if (kind == 3) {
                    double rx[4], p1x[4], p2x[4], ry[4], p1y[4], p2y[4];
                    path_hol(X, s, st, ls[0], L, rx); path_hol(X, s, st+ls[0], ls[1], L, p1x); path_hol(X, s, st+ls[0]+ls[1], ls[2], L, p2x);
                    path_hol(Y, s, st, ls[0], L, ry); path_hol(Y, s, st+ls[0], ls[1], L, p1y); path_hol(Y, s, st+ls[0]+ls[1], ls[2], L, p2y);
                    vx = eval_psi_theta(p1x, p2x, rx); vy = eval_psi_theta(p1y, p2y, ry);
                } else {
                    /* Bridge: U at s, H: s -> s2, V at s2 */
                    double ux[4], hx[4], vx4[4], uy[4], hy[4], vy4[4];
                    path_hol(X, s, st, ls[0], L, ux);
                    int s2 = path_hol_end(X, s, st+ls[0], ls[1], L, hx);
                    path_hol(X, s2, st+ls[0]+ls[1], ls[2], L, vx4);
                    path_hol(Y, s, st, ls[0], L, uy);
                    (void)path_hol_end(Y, s, st+ls[0], ls[1], L, hy);
                    path_hol(Y, s2, st+ls[0]+ls[1], ls[2], L, vy4);
                    vx = eval_psi_bridge(ux, vx4, hx); vy = eval_psi_bridge(uy, vy4, hy);
                }
                double px=1.0, py=1.0;
                for (int t=0; t<tc; t++) { int id = pid_off(sx,sy,sz, tp+t*4, L); px*=fInvX[id]; py*=fInvY[id]; }
                sb += vx * vy;
                sd += (vx*px) * (vy*py);
            }
            out_b20[2*ib+0] += wt * sb * invV;
            out_b20[2*ib+1] += wt * LXY * sd * invV;
        }
    }

    double invM = 1.0 / (double)n_meas;
    for (int i=0;i<4;i++)  out_glob[i] *= invM;
    for (int i=0;i<12;i++) { out_6th[i] *= invM; out_6sq6[i] *= invM; }
    for (int i=0;i<32;i++) out_b20[i] *= invM;

    free(X); free(Y); free(T);
    free(r6_br); free(i6_br); free(r6_dr); free(i6_dr);
    free(rth_br); free(ith_br); free(rth_dr); free(ith_dr);
    free(rsq_br); free(isq_br); free(rsq_dr); free(isq_dr);
}
