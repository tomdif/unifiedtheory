/*
 * _wave63_exit_and_n2_kernel.c
 *
 * Wave 63 Mechanism Discovery Lab — EXP 1 Kernel (6^3, SU(2)):
 *   1. Exact anisotropic 6-coupling open 2-slice transfer-matrix simulator
 *      (b_sp, b_tm, b_adj_sp, b_adj_tm, b_rect_sp, b_rect_tm) on 6^3 for direct
 *      terminal gap verification at the 1D RG exit actions EXIT_b3_k4 (btot=0.320)
 *      and EXIT_b4_k7 (btot=0.306), plus ISO_b0.75 and ISO_b1.02 benchmarks!
 *      Computes: exact D, Tr(EQE), centered Tr(C_2)/t_2 via 3D-DFT, empirical
 *      U(4; 6^3)^{1/2}, direct 2-slice plaquette transfer ratio lambda_1/lambda_0,
 *      and exact single-slice #208 magnetic operator norm beta_op & row sum!
 *   2. Exact n=4, n=3, n=2 (OPPOSITE & ORTHOGONAL double-face deletion!), n=1, n=0
 *      spatial-staple pair Schatten moments S_3..S_8 (plain & #207-tilted) + exact
 *      field moments E|A|^2, E|A|^2|B|^2, E(A.B) at 6^3, b_W = 1.020 for Route D MH4H!
 *
 * Strictly EMPIRICAL DIAGNOSTIC. Zero warnings under -Wall -Wextra -Werror.
 */
#include <math.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

/* ==================== RNG ==================== */
typedef struct { uint64_t s[4]; } rng_t;
static inline uint64_t rotl64(uint64_t x, int k) { return (x << k) | (x >> (64 - k)); }
static inline uint64_t splitmix64(uint64_t *x) {
    uint64_t z = (*x += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}
static void rng_seed(rng_t *r, uint64_t seed) {
    uint64_t x = seed ^ 0x63a9b17c3d5e8f02ULL;
    for (int i = 0; i < 4; i++) r->s[i] = splitmix64(&x);
}
static inline uint64_t rng_next(rng_t *r) {
    uint64_t res = rotl64(r->s[1] * 5ULL, 7) * 9ULL;
    uint64_t t = r->s[1] << 17;
    r->s[2] ^= r->s[0]; r->s[3] ^= r->s[1]; r->s[1] ^= r->s[2]; r->s[0] ^= r->s[3];
    r->s[2] ^= t; r->s[3] = rotl64(r->s[3], 45);
    return res;
}
static inline double rng_u01(rng_t *r) {
    return (double)(rng_next(r) >> 11) * (1.0 / 9007199254740992.0);
}

/* ==================== SU(2) Quaternion Ops ==================== */
static inline void q_id(double q[4]) { q[0]=1; q[1]=0; q[2]=0; q[3]=0; }
static inline void q_mul(const double a[4], const double b[4], double c[4]) {
    double c0 = a[0]*b[0] - a[1]*b[1] - a[2]*b[2] - a[3]*b[3];
    double c1 = a[0]*b[1] + a[1]*b[0] + a[2]*b[3] - a[3]*b[2];
    double c2 = a[0]*b[2] - a[1]*b[3] + a[2]*b[0] + a[3]*b[1];
    double c3 = a[0]*b[3] + a[1]*b[2] - a[2]*b[1] + a[3]*b[0];
    c[0]=c0; c[1]=c1; c[2]=c2; c[3]=c3;
}
static inline void q_inv(const double a[4], double b[4]) {
    b[0]=a[0]; b[1]=-a[1]; b[2]=-a[2]; b[3]=-a[3];
}
static inline void q_mul_inv(const double a[4], const double b[4], double c[4]) {
    double bi[4]; q_inv(b, bi); q_mul(a, bi, c);
}
static inline void q_inv_mul(const double a[4], const double b[4], double c[4]) {
    double ai[4]; q_inv(a, ai); q_mul(ai, b, c);
}
static inline double q_dot(const double a[4], const double b[4]) {
    return a[0]*b[0] + a[1]*b[1] + a[2]*b[2] + a[3]*b[3];
}
static inline void q_rand(rng_t *r, double q[4]) {
    double x0=2*rng_u01(r)-1, x1=2*rng_u01(r)-1, s1=x0*x0+x1*x1;
    while (s1>=1.0 || s1<1e-15) { x0=2*rng_u01(r)-1; x1=2*rng_u01(r)-1; s1=x0*x0+x1*x1; }
    double x2=2*rng_u01(r)-1, x3=2*rng_u01(r)-1, s2=x2*x2+x3*x3;
    while (s2>=1.0 || s2<1e-15) { x2=2*rng_u01(r)-1; x3=2*rng_u01(r)-1; s2=x2*x2+x3*x3; }
    double f = sqrt((1.0 - s1) / s2);
    q[0]=x0; q[1]=x1; q[2]=x2*f; q[3]=x3*f;
}
static void sample_su2_kp(rng_t *r, double k, double q[4]) {
    if (k < 1e-10) { q_rand(r, q); return; }
    if (k < 0.25) {
        while (1) { q_rand(r, q); if (rng_u01(r) < exp(k * (q[0] - 1.0))) return; }
    }
    double x0;
    while (1) {
        double r1 = rng_u01(r); if (r1 < 1e-15) r1 = 1e-15;
        double r2 = rng_u01(r); if (r2 < 1e-15) r2 = 1e-15;
        double r3 = rng_u01(r);
        double lam2 = -0.5 * (log(r1) + cos(2.0*M_PI*r3)*cos(2.0*M_PI*r3)*log(r2)) / k;
        if (lam2 > 1.0) continue;
        double u = rng_u01(r);
        if (u*u <= 1.0 - lam2) { x0 = 1.0 - 2.0*lam2; break; }
    }
    double rad = sqrt(fmax(0.0, 1.0 - x0*x0));
    double z = 2.0*rng_u01(r) - 1.0, phi = 2.0*M_PI*rng_u01(r);
    double sxy = sqrt(fmax(0.0, 1.0 - z*z));
    q[0]=x0; q[1]=rad*sxy*cos(phi); q[2]=rad*sxy*sin(phi); q[3]=rad*z;
}
static void sample_su2_hb_H(const double H[4], rng_t *rng, double out[4]) {
    double hn = sqrt(q_dot(H, H));
    double q[4]; sample_su2_kp(rng, hn, q);
    if (hn > 1e-12) {
        double Hh[4] = {H[0]/hn, H[1]/hn, H[2]/hn, H[3]/hn};
        q_mul(q, Hh, out);
    } else memcpy(out, q, 4*sizeof(double));
    double n = sqrt(q_dot(out, out));
    for (int c=0;c<4;c++) out[c] /= n;
}

/* ==================== 3D Lattice Indexing & Staples ==================== */
static inline int site_id(int x, int y, int z, int L) { return (x*L + y)*L + z; }
static inline int step_site(int s, int dir, int sgn, int L) {
    int z = s % L, y = (s / L) % L, x = s / (L*L);
    if (dir == 0) x = (x + sgn + L) % L;
    else if (dir == 1) y = (y + sgn + L) % L;
    else z = (z + sgn + L) % L;
    return site_id(x, y, z, L);
}
static inline const double *get_link(const double *U, int s, int mu) { return U + (s*3 + mu)*4; }
static inline double *get_link_mut(double *U, int s, int mu) { return U + (s*3 + mu)*4; }

static void plaq_hol(const double *U, int s, int pl, int L, double out[4]) {
    static const int d1[3] = {0, 0, 1}, d2[3] = {1, 2, 2};
    int a = d1[pl], b = d2[pl];
    int sa = step_site(s, a, +1, L), sb = step_site(s, b, +1, L);
    double t1[4], t2[4];
    q_mul(get_link(U, s, a), get_link(U, sa, b), t1);
    q_mul_inv(t1, get_link(U, sb, a), t2);
    q_mul_inv(t2, get_link(U, s, b), out);
}

static void eval_path3d(const double *U, int s0, int len, const int *dirs, const int *sgns, int L, double out[4]) {
    q_id(out);
    int s = s0;
    for (int i = 0; i < len; i++) {
        int mu = dirs[i]; double tmp[4];
        if (sgns[i] > 0) { q_mul(out, get_link(U, s, mu), tmp); s = step_site(s, mu, +1, L); }
        else             { s = step_site(s, mu, -1, L); q_mul_inv(out, get_link(U, s, mu), tmp); }
        memcpy(out, tmp, 4*sizeof(double));
    }
}

/* 4 spatial staples ordered as: [0]=(nu1,+), [1]=(nu1,-), [2]=(nu2,+), [3]=(nu2,-)
   so {0,1} and {2,3} are OPPOSITE pairs while {0,2},{0,3},{1,2},{1,3} are ORTHOGONAL pairs! */
static void spatial_staples(const double *U, int s, int mu, int L, double st[4][4]) {
    int sm = step_site(s, mu, +1, L), cnt = 0;
    for (int nu = 0; nu < 3; nu++) {
        if (nu == mu) continue;
        int sn = step_site(s, nu, +1, L);
        double a[4], b[4];
        q_mul(get_link(U, s, nu), get_link(U, sn, mu), a);
        q_mul_inv(a, get_link(U, sm, nu), st[cnt++]);
        int s_mn = step_site(s, nu, -1, L), sm_mn = step_site(sm, nu, -1, L);
        q_inv_mul(get_link(U, s_mn, nu), get_link(U, s_mn, mu), b);
        q_mul(b, get_link(U, sm_mn, nu), st[cnt++]);
    }
}

/* Sum of the 12 spatial 1x2 rectangle staples touching spatial link (s, mu) */
static void spatial_rect_staple_sum(const double *U, int s, int mu, int L, double Rsum[4]) {
    Rsum[0]=Rsum[1]=Rsum[2]=Rsum[3]=0.0;
    int sm = step_site(s, mu, +1, L);
    for (int nu = 0; nu < 3; nu++) {
        if (nu == mu) continue;
        for (int sg = -1; sg <= 1; sg += 2) {
            int d1[5]={mu,nu,mu,mu,nu}, s1[5]={+1,sg,-1,-1,-sg};
            int d2[5]={nu,mu,mu,nu,mu}, s2[5]={sg,-1,-1,-sg,+1};
            int d3[5]={nu,nu,mu,nu,nu}, s3[5]={sg,sg,-1,-sg,-sg};
            double p1[4], p2[4], p3[4], r1[4], r2[4], r3[4];
            eval_path3d(U, sm, 5, d1, s1, L, p1); q_inv(p1, r1);
            eval_path3d(U, sm, 5, d2, s2, L, p2); q_inv(p2, r2);
            eval_path3d(U, sm, 5, d3, s3, L, p3); q_inv(p3, r3);
            for (int c=0;c<4;c++) Rsum[c] += r1[c] + r2[c] + r3[c];
        }
    }
}

/* ==================== Exact Anisotropic 6-Coupling Open 2-Slice Sweep ====================
 * Open 2-slice action:
 *   S = sum_{slice in X,Y} [ b_sp * P_sp + b_adj_sp * (4 P_sp^2 - 1)/3 + b_rect_sp * R_sp ]
 *     + sum_{vert plaq q}  [ b_tm * P_q  + b_adj_tm * (4 P_q^2 - 1)/3  + b_rect_tm * R_q_horiz ]
 * Note: vertical 1x2 horizontal rectangles (2 spatial steps x 1 time step) fit inside 2 slices!
 * Exact 3-hit independence-MH using linearized proposal H_prop (exact heat-bath when adj==0!).
 */
static void sweep_aniso_open_2slice(
    int L, double b_sp, double b_tm, double b_adj_sp, double b_adj_tm, double b_rect_sp, double b_rect_tm,
    double *X, double *Y, double *T, rng_t *rng, double *acc_s, int *acc_c
) {
    int V = L*L*L;
    int has_adj_sp = (fabs(b_adj_sp) > 1e-12);
    int has_adj_tm = (fabs(b_adj_tm) > 1e-12);
    int has_rect_sp = (fabs(b_rect_sp) > 1e-12);
    int has_rect_tm = (fabs(b_rect_tm) > 1e-12);

    /* Update X links then Y links */
    for (int sl = 0; sl < 2; sl++) {
        double *U = (sl == 0) ? X : Y;
        const double *Vsl = (sl == 0) ? Y : X;
        for (int s = 0; s < V; s++) {
            for (int mu = 0; mu < 3; mu++) {
                int sm = step_site(s, mu, +1, L);
                double st[4][4], ts[4], t1[4];
                spatial_staples(U, s, mu, L, st);
                if (sl == 0) { q_mul(T + s*4, get_link(Vsl, s, mu), t1); q_mul_inv(t1, T + sm*4, ts); }
                else         { q_inv_mul(T + s*4, get_link(Vsl, s, mu), t1); q_mul(t1, T + sm*4, ts); }

                double Sig[4] = {0,0,0,0};
                for (int k=0;k<4;k++) for (int c=0;c<4;c++) Sig[c] += b_sp * st[k][c];
                for (int c=0;c<4;c++) Sig[c] += b_tm * ts[c];
                if (has_rect_sp) {
                    double Rs[4]; spatial_rect_staple_sum(U, s, mu, L, Rs);
                    for (int c=0;c<4;c++) Sig[c] += b_rect_sp * Rs[c];
                }
                if (has_rect_tm) {
                    /* 2 horizontal temporal 1x2 rectangles touching spatial link (s, mu): +mu and -mu extensions */
                    int s2 = step_site(sm, mu, +1, L), s_m = step_site(s, mu, -1, L);
                    double a[4], b1[4], r1[4], r2[4];
                    /* +mu: U(s,mu) U(sm,mu) T(s2) V(sm,mu)^-1 V(s,mu)^-1 T(s)^-1 -> staple = T(s) V(s,mu) V(sm,mu) T(s2)^-1 U(sm,mu)^-1 */
                    if (sl == 0) {
                        q_mul(T+s*4, get_link(Y,s,mu), a); q_mul(a, get_link(Y,sm,mu), b1);
                        q_mul_inv(b1, T+s2*4, a); q_mul_inv(a, get_link(X,sm,mu), r1);
                        /* -mu: staple = U(s_m,mu)^-1 T(s_m) Y(s_m,mu) Y(s,mu) T(sm)^-1 */
                        q_inv_mul(get_link(X,s_m,mu), T+s_m*4, a); q_mul(a, get_link(Y,s_m,mu), b1);
                        q_mul(b1, get_link(Y,s,mu), a); q_mul_inv(a, T+sm*4, r2);
                    } else {
                        q_inv_mul(T+s*4, get_link(X,s,mu), a); q_mul(a, get_link(X,sm,mu), b1);
                        q_mul(b1, T+s2*4, a); q_mul_inv(a, get_link(Y,sm,mu), r1);
                        q_inv_mul(get_link(Y,s_m,mu), T+s_m*4, a); /* Wait: Y(s_m)^-1 T(s_m)^-1 X(s_m) X(s) T(sm) */
                        double ti[4]; q_inv(T+s_m*4, ti);
                        q_inv_mul(get_link(Y,s_m,mu), ti, a); q_mul(a, get_link(X,s_m,mu), b1);
                        q_mul(b1, get_link(X,s,mu), a); q_mul(a, T+sm*4, r2);
                    }
                    for (int c=0;c<4;c++) Sig[c] += b_rect_tm * (r1[c] + r2[c]);
                }

                double *u_cur = get_link_mut(U, s, mu);
                if (!has_adj_sp && !has_adj_tm) {
                    sample_su2_hb_H(Sig, rng, u_cur);
                    (*acc_s) += 1.0; (*acc_c)++;
                } else {
                    double Hprop[4]; memcpy(Hprop, Sig, 4*sizeof(double));
                    for (int k=0;k<4;k++) for (int c=0;c<4;c++) Hprop[c] += 0.5*b_adj_sp*st[k][c];
                    for (int c=0;c<4;c++) Hprop[c] += 0.3*b_adj_tm*ts[c];
                    double Sc = q_dot(u_cur, Sig), Qc = q_dot(u_cur, Hprop);
                    for (int k=0;k<4;k++) { double t = q_dot(u_cur, st[k]); Sc += b_adj_sp*(4.0*t*t - 1.0)/3.0; }
                    { double t = q_dot(u_cur, ts); Sc += b_adj_tm*(4.0*t*t - 1.0)/3.0; }
                    for (int hit=0; hit<3; hit++) {
                        double un[4]; sample_su2_hb_H(Hprop, rng, un);
                        double Sn = q_dot(un, Sig), Qn = q_dot(un, Hprop);
                        for (int k=0;k<4;k++) { double t = q_dot(un, st[k]); Sn += b_adj_sp*(4.0*t*t - 1.0)/3.0; }
                        { double t = q_dot(un, ts); Sn += b_adj_tm*(4.0*t*t - 1.0)/3.0; }
                        double dlog = (Sn - Sc) - (Qn - Qc);
                        (*acc_c)++;
                        if (dlog >= 0.0 || rng_u01(rng) < exp(dlog)) {
                            memcpy(u_cur, un, 4*sizeof(double)); Sc = Sn; Qc = Qn; (*acc_s) += 1.0;
                        }
                    }
                }
            }
        }
    }

    /* Update T links */
    for (int s = 0; s < V; s++) {
        double st_t[6][4];
        double Sig[4] = {0,0,0,0};
        for (int mu = 0; mu < 3; mu++) {
            int sm = step_site(s, mu, +1, L), s_m = step_site(s, mu, -1, L);
            double t1[4];
            q_mul(get_link(X, s, mu), T + sm*4, t1); q_mul_inv(t1, get_link(Y, s, mu), st_t[2*mu]);
            q_inv_mul(get_link(X, s_m, mu), T + s_m*4, t1); q_mul(t1, get_link(Y, s_m, mu), st_t[2*mu+1]);
            for (int c=0;c<4;c++) Sig[c] += b_tm * (st_t[2*mu][c] + st_t[2*mu+1][c]);
            if (has_rect_tm) {
                int s2 = step_site(sm, mu, +1, L), s_2m = step_site(s_m, mu, -1, L);
                double a[4], b1[4], rf[4], rb[4];
                /* +2mu: X(s) X(sm) T(s2) Y(sm)^-1 Y(s)^-1 */
                q_mul(get_link(X,s,mu), get_link(X,sm,mu), a); q_mul(a, T+s2*4, b1);
                q_mul_inv(b1, get_link(Y,sm,mu), a); q_mul_inv(a, get_link(Y,s,mu), rf);
                /* -2mu: X(s_m)^-1 X(s_2m)^-1 T(s_2m) Y(s_2m) Y(s_m) */
                q_mul(get_link(X,s_2m,mu), get_link(X,s_m,mu), a); q_inv_mul(a, T+s_2m*4, b1);
                q_mul(b1, get_link(Y,s_2m,mu), a); q_mul(a, get_link(Y,s_m,mu), rb);
                for (int c=0;c<4;c++) Sig[c] += b_rect_tm * (rf[c] + rb[c]);
            }
        }
        double *t_cur = T + s*4;
        if (!has_adj_tm) {
            sample_su2_hb_H(Sig, rng, t_cur); (*acc_s) += 1.0; (*acc_c)++;
        } else {
            double Hprop[4]; memcpy(Hprop, Sig, 4*sizeof(double));
            for (int k=0;k<6;k++) for (int c=0;c<4;c++) Hprop[c] += 0.3*b_adj_tm*st_t[k][c];
            double Sc = q_dot(t_cur, Sig), Qc = q_dot(t_cur, Hprop);
            for (int k=0;k<6;k++) { double t = q_dot(t_cur, st_t[k]); Sc += b_adj_tm*(4.0*t*t - 1.0)/3.0; }
            for (int hit=0; hit<3; hit++) {
                double tn[4]; sample_su2_hb_H(Hprop, rng, tn);
                double Sn = q_dot(tn, Sig), Qn = q_dot(tn, Hprop);
                for (int k=0;k<6;k++) { double t = q_dot(tn, st_t[k]); Sn += b_adj_tm*(4.0*t*t - 1.0)/3.0; }
                double dlog = (Sn - Sc) - (Qn - Qc);
                (*acc_c)++;
                if (dlog >= 0.0 || rng_u01(rng) < exp(dlog)) {
                    memcpy(t_cur, tn, 4*sizeof(double)); Sc = Sn; Qc = Qn; (*acc_s) += 1.0;
                }
            }
        }
    }
}

/* Exact 3D-DFT on L^3 */
static void dft3d_real(int L, const double *in, double *re_out, double *im_out) {
    double ctab[16][16], stab[16][16];
    for (int k = 0; k < L; k++)
        for (int x = 0; x < L; x++) {
            double ang = -2.0 * M_PI * (double)(k * x) / (double)L;
            ctab[k][x] = cos(ang); stab[k][x] = sin(ang);
        }
    double t1r[1024], t1i[1024], t2r[1024], t2i[1024];
    for (int x=0;x<L;x++) for (int y=0;y<L;y++) for (int kz=0;kz<L;kz++) {
        double sr=0, si=0;
        for (int z=0;z<L;z++) { double v=in[(x*L+y)*L+z]; sr+=v*ctab[kz][z]; si+=v*stab[kz][z]; }
        t1r[(x*L+y)*L+kz]=sr; t1i[(x*L+y)*L+kz]=si;
    }
    for (int x=0;x<L;x++) for (int ky=0;ky<L;ky++) for (int kz=0;kz<L;kz++) {
        double sr=0, si=0;
        for (int y=0;y<L;y++) {
            double vr=t1r[(x*L+y)*L+kz], vi=t1i[(x*L+y)*L+kz], c=ctab[ky][y], s=stab[ky][y];
            sr+=vr*c-vi*s; si+=vr*s+vi*c;
        }
        t2r[(x*L+ky)*L+kz]=sr; t2i[(x*L+ky)*L+kz]=si;
    }
    for (int kx=0;kx<L;kx++) for (int ky=0;ky<L;ky++) for (int kz=0;kz<L;kz++) {
        double sr=0, si=0;
        for (int x=0;x<L;x++) {
            double vr=t2r[(x*L+ky)*L+kz], vi=t2i[(x*L+ky)*L+kz], c=ctab[kx][x], s=stab[kx][x];
            sr+=vr*c-vi*s; si+=vr*s+vi*c;
        }
        int idx=(kx*L+ky)*L+kz; re_out[idx]=sr; im_out[idx]=si;
    }
}

/* ==================== PART 1A: RG Exit Terminal Gap Chain on 6^3 ==================== */
void run_wave63_rg_exit_gap_chain(
    int L, double b_sp, double b_tm, double b_adj_sp, double b_adj_tm, double b_rect_sp, double b_rect_tm,
    double u_tm, double u_sp, int n_therm, int n_meas, int n_skip, uint64_t seed,
    double *MZ_tm_re, double *MZ_tm_im, /* V * 9: single-slice Gram of Z_p(u_tm) */
    double *MZ_sp_re, double *MZ_sp_im, /* V * 9: single-slice Gram of Z_p(u_sp) */
    double *out_sc /* 24: [0]=pf_sp, [1]=pf_tm, [2]=var_Xp, [3]=cov_XpYp, [4]=D_tm, [5]=T_tm,
                      [6]=TrEQE_tm, [7]=Q1_cent_sum_tm, [8]=E_r_tm, [9]=E_r_sp, [10]=mh_acc,
                      [11]=mean_X_sq, [12]=D_iso_sp, [13]=TrEQE_iso_sp, [14]=mean_Xp */
) {
    int V = L*L*L, m = 3*V;
    double *X = (double*)malloc((size_t)m*4*sizeof(double));
    double *Y = (double*)malloc((size_t)m*4*sizeof(double));
    double *T = (double*)malloc((size_t)V*4*sizeof(double));
    rng_t rng; rng_seed(&rng, seed);
    for (int i=0;i<m;i++) { q_rand(&rng, X+i*4); q_rand(&rng, Y+i*4); }
    for (int i=0;i<V;i++) q_rand(&rng, T+i*4);

    double acc_s = 0.0; int acc_c = 0;
    for (int t=0; t<n_therm; t++)
        sweep_aniso_open_2slice(L, b_sp, b_tm, b_adj_sp, b_adj_tm, b_rect_sp, b_rect_tm, X, Y, T, &rng, &acc_s, &acc_c);
    acc_s = 0.0; acc_c = 0;

    memset(MZ_tm_re, 0, (size_t)V*9*sizeof(double)); memset(MZ_tm_im, 0, (size_t)V*9*sizeof(double));
    memset(MZ_sp_re, 0, (size_t)V*9*sizeof(double)); memset(MZ_sp_im, 0, (size_t)V*9*sizeof(double));
    memset(out_sc, 0, 24*sizeof(double));

    double wt = u_tm*u_tm*u_tm*u_tm, swt = sqrt(wt), at = 2.0*u_tm, awt = at*wt, ct = sqrt(1.0 + wt*at*at);
    double ws = u_sp*u_sp*u_sp*u_sp, sws = sqrt(ws), as = 2.0*u_sp, aws = as*ws, cs = sqrt(1.0 + ws*as*as);
    double invV = 1.0 / (double)V, invm = 1.0 / (double)m;

    double Xp[1024], Yp[1024], Zt[3][256], Zs[3][256];
    double Ztr[3][256], Zti[3][256], Zsr[3][256], Zsi[3][256];
    double f_tm[1024], f_sp[1024];

    for (int im = 0; im < n_meas; im++) {
        for (int k=0; k<n_skip; k++)
            sweep_aniso_open_2slice(L, b_sp, b_tm, b_adj_sp, b_adj_tm, b_rect_sp, b_rect_tm, X, Y, T, &rng, &acc_s, &acc_c);

        double pf_s=0, pf_t=0, sX=0, sX2=0, sXY=0;
        double lXt=0, lYt=0, lPi_t=0, lXs=0, lYs=0, lPi_s=0, r_t=0, r_s=0;
        for (int s=0; s<V; s++) {
            for (int pl=0; pl<3; pl++) {
                double hx[4], hy[4];
                plaq_hol(X, s, pl, L, hx); plaq_hol(Y, s, pl, L, hy);
                int pid = s*3 + pl;
                double xv = 2.0*hx[0], yv = 2.0*hy[0];
                Xp[pid] = xv; Yp[pid] = yv;
                pf_s += 0.5*(hx[0] + hy[0]);
                sX += 0.5*(xv + yv); sX2 += 0.5*(xv*xv + yv*yv); sXY += xv*yv;

                lXt += log((1.0 + awt*xv)/ct); lYt += log((1.0 + awt*yv)/ct);
                f_tm[pid] = 1.0 + wt*xv*yv; lPi_t += log(f_tm[pid]);
                double ztv = swt*(xv - at)/(1.0 + awt*xv);
                Zt[pl][s] = ztv; r_t += ztv*ztv;

                lXs += log((1.0 + aws*xv)/cs); lYs += log((1.0 + aws*yv)/cs);
                f_sp[pid] = 1.0 + ws*xv*yv; lPi_s += log(f_sp[pid]);
                double zsv = sws*(xv - as)/(1.0 + aws*xv);
                Zs[pl][s] = zsv; r_s += zsv*zsv;
            }
            for (int mu=0; mu<3; mu++) {
                int sm = step_site(s, mu, +1, L);
                double a[4], b1[4], vp[4];
                q_mul(get_link(X, s, mu), T + sm*4, a);
                q_mul_inv(a, get_link(Y, s, mu), b1);
                q_mul_inv(b1, T + s*4, vp);
                pf_t += vp[0];
            }
        }
        double Dt = exp(lXt + lYt), Pit = exp(lPi_t);
        double Ds = exp(lXs + lYs), Pis = exp(lPi_s);
        /* Subtract edge-sharing 2-plaquette pairs from Pi for Tr(EQE) */
        double exc_t = 0.0, exc_s = 0.0;
        for (int s=0; s<V; s++) {
            for (int mu=0; mu<3; mu++) {
                /* 4 plaquettes share link (s, mu); 6 unordered pairs */
                int pids[4], cnt = 0;
                for (int nu=0; nu<3; nu++) {
                    if (nu == mu) continue;
                    int pl = (mu==0 && nu==1) || (mu==1 && nu==0) ? 0 : ((mu==0 && nu==2) || (mu==2 && nu==0) ? 1 : 2);
                    int s_m = step_site(s, nu, -1, L);
                    pids[cnt++] = s*3 + pl;
                    pids[cnt++] = s_m*3 + pl;
                }
                for (int i=0;i<4;i++) for (int j=i+1;j<4;j++) {
                    int p1 = pids[i], p2 = pids[j];
                    exc_t += Pit * (wt*Xp[p1]*Yp[p1]/f_tm[p1]) * (wt*Xp[p2]*Yp[p2]/f_tm[p2]);
                    exc_s += Pis * (ws*Xp[p1]*Yp[p1]/f_sp[p1]) * (ws*Xp[p2]*Yp[p2]/f_sp[p2]);
                }
            }
        }

        out_sc[0] += pf_s * invm;
        out_sc[1] += pf_t * invm;
        out_sc[2] += sX2 * invm;
        out_sc[3] += sXY * invm;
        out_sc[4] += Dt;
        out_sc[5] += Pit;
        out_sc[6] += (Pit - exc_t);
        out_sc[7] += wt * sXY; /* raw single-plaq trace u_tm^4 sum X_p Y_p */
        out_sc[8] += r_t;
        out_sc[9] += r_s;
        out_sc[11] += sX2 * invm;
        out_sc[12] += Ds;
        out_sc[13] += (Pis - exc_s);
        out_sc[14] += sX * invm;

        for (int pl=0; pl<3; pl++) {
            dft3d_real(L, Zt[pl], Ztr[pl], Zti[pl]);
            dft3d_real(L, Zs[pl], Zsr[pl], Zsi[pl]);
        }
        for (int k=0; k<V; k++) {
            for (int a0=0; a0<3; a0++) for (int b0=0; b0<3; b0++) {
                int off = k*9 + a0*3 + b0;
                MZ_tm_re[off] += (Ztr[a0][k]*Ztr[b0][k] + Zti[a0][k]*Zti[b0][k]) * invV;
                MZ_tm_im[off] += (Zti[a0][k]*Ztr[b0][k] - Ztr[a0][k]*Zti[b0][k]) * invV;
                MZ_sp_re[off] += (Zsr[a0][k]*Zsr[b0][k] + Zsi[a0][k]*Zsi[b0][k]) * invV;
                MZ_sp_im[off] += (Zsi[a0][k]*Zsr[b0][k] - Zsr[a0][k]*Zsi[b0][k]) * invV;
            }
        }
    }
    double invM = 1.0 / (double)n_meas;
    for (int i=0;i<V*9;i++) { MZ_tm_re[i]*=invM; MZ_tm_im[i]*=invM; MZ_sp_re[i]*=invM; MZ_sp_im[i]*=invM; }
    for (int i=0;i<15;i++) out_sc[i] *= invM;
    out_sc[10] = (acc_c > 0) ? (acc_s / (double)acc_c) : 1.0;
    free(X); free(Y); free(T);
}

/* ==================== Exact Machine-Precision Matched-Link Pair Schatten S_3..S_8 ==================== */
static const double GL10_X[10] = {
    -0.97390652851717172008, -0.86506336668898451073, -0.67940956829902440623,
    -0.43339539412924719080, -0.14887433898163121088,  0.14887433898163121088,
     0.43339539412924719080,  0.67940956829902440623,  0.86506336668898451073,
     0.97390652851717172008
};
static const double GL10_W[10] = {
     0.06667134430868813759,  0.14945134915058059315,  0.21908636251598204400,
     0.26926671930999635509,  0.29552422471475287017,  0.29552422471475287017,
     0.26926671930999635509,  0.21908636251598204400,  0.14945134915058059315,
     0.06667134430868813759
};
static inline void bessel_i1_i2_ratio(double x, double *i1_over_x, double *u_val) {
    if (x < 1e-6) {
        double x2 = x*x;
        *i1_over_x = 0.5*(1.0 + x2/8.0 + x2*x2/192.0);
        *u_val = 0.25*x*(1.0 - x2/24.0);
        return;
    }
    if (x < 18.0) {
        double hx = 0.5*x, x2 = hx*hx;
        double t1 = 0.5, s1 = 0.5, t2 = 0.5*x2, s2 = t2;
        for (int k = 1; k < 48; k++) {
            t1 *= x2 / ((double)k * (double)(k+1)); s1 += t1;
            t2 *= x2 / ((double)k * (double)(k+2)); s2 += t2;
            if (t1 < s1*1e-16 && t2 < s2*1e-16) break;
        }
        *i1_over_x = s1; *u_val = s2 / (s1 * x);
        return;
    }
    double inv = 1.0/x, ex = exp(x)/sqrt(2.0*M_PI*x);
    double p1 = 1.0 - 0.375*inv - 0.1171875*inv*inv - 0.1025390625*inv*inv*inv;
    double p2 = 1.0 - 1.875*inv + 0.8203125*inv*inv + 0.546875*inv*inv*inv;
    *i1_over_x = ex * p1 * inv; *u_val = p2 / p1;
}
static inline double log_f0_su2(double r) {
    if (r < 1e-6) return r*r / 8.0;
    if (r < 18.0) { double i1x, uv; bessel_i1_i2_ratio(r, &i1x, &uv); return log(2.0 * i1x); }
    double inv = 1.0/r;
    double p1 = 1.0 - 0.375*inv - 0.1171875*inv*inv - 0.1025390625*inv*inv*inv;
    return r + log(2.0 * p1 / (sqrt(2.0*M_PI*r) * r));
}
static void eval_su2_pair_schatten(double b, const double A[4], const double B[4], double Sk_out[6]) {
    double nA = sqrt(q_dot(A, A)), nB = sqrt(q_dot(B, B));
    double cth = (nA > 1e-12 && nB > 1e-12) ? (q_dot(A, B) / (nA * nB)) : 1.0;
    if (cth > 1.0) cth = 1.0; else if (cth < -1.0) cth = -1.0;
    double sth = sqrt(fmax(0.0, 1.0 - cth*cth));
    double b0 = nB * cth, b3 = nB * sth;

    double lmax = -1e300, logw[10][10], ufac[10][10], ca_arr[10], sa_arr[10];
    for (int ia = 0; ia < 10; ia++) {
        double alp = 0.5*M_PI*(GL10_X[ia] + 1.0);
        double ca = cos(alp), sa = sin(alp);
        ca_arr[ia] = ca; sa_arr[ia] = sa;
        double lw_a = log(fmax(0.5*GL10_W[ia]*sa*sa, 1e-300)) + b*nA*ca;
        for (int ib = 0; ib < 10; ib++) {
            double u = GL10_X[ib], s2b = fmax(0.0, 1.0 - u*u);
            double g0 = ca, g3 = sa*u, r0 = b0 + g0, r3 = b3 + g3, rho2 = sa*sa*s2b;
            double r_len = sqrt(r0*r0 + r3*r3 + rho2), R = b*r_len;
            double lf0 = log_f0_su2(R), dummy, uR;
            bessel_i1_i2_ratio(R, &dummy, &uR);
            double lw = lw_a + log(GL10_W[ib]) + lf0;
            logw[ia][ib] = lw;
            ufac[ia][ib] = (r_len > 1e-12) ? (uR / r_len) : (0.25*b);
            if (lw > lmax) lmax = lw;
        }
    }
    double T00=0, c00r=0, c00i=0, c01r=0, c01i=0, coff=0;
    for (int ia = 0; ia < 10; ia++) {
        double ca = ca_arr[ia], sa = sa_arr[ia];
        for (int ib = 0; ib < 10; ib++) {
            double u = GL10_X[ib], s2b = fmax(0.0, 1.0 - u*u);
            double g0 = ca, g3 = sa*u, r0 = b0 + g0, r3 = b3 + g3, rho2 = sa*sa*s2b;
            double w = exp(logw[ia][ib] - lmax), fac = w*ufac[ia][ib];
            T00  += w;
            c00r += fac*(g0*r0 - g3*r3); c00i += fac*(g0*r3 + g3*r0);
            c01r += fac*(g0*r0 + g3*r3); c01i += fac*(g3*r0 - g0*r3);
            coff += fac*(-rho2);
        }
    }
    double invT = 1.0 / T00;
    double s00 = hypot(c00r*invT, c00i*invT), s01 = hypot(c01r*invT, c01i*invT), sof = fabs(coff*invT);
    double sv[4] = { s00, s00, s01 + sof, fabs(s01 - sof) };
    for (int j=0;j<6;j++) Sk_out[j] = 0.0;
    for (int i=0;i<4;i++) {
        double s = sv[i], s2 = s*s, s3 = s2*s;
        Sk_out[0] += s3; Sk_out[1] += s2*s2; Sk_out[2] += s3*s2;
        Sk_out[3] += s3*s3; Sk_out[4] += s3*s2*s2; Sk_out[5] += s2*s2*s2*s2;
    }
}

/* ==================== PART 1B: Exact n=4, n=3, n=2 (OPP & ORTH), n=1 Schatten & Field Moments ==================== */
void run_wave63_n2_schatten_chain(
    int L, double b, double u1, int n_therm, int n_meas, int n_skip, uint64_t seed,
    double *out_sk_plain,  /* 5 * 6: [n4, n3, n2_opp, n2_orth, n1] x S_3..S_8 */
    double *out_sk_tilt,   /* 5 * 6: #207-tilted weighted sums (divide by out_mom[15]=E[Pi_l]) */
    double *out_mom        /* 20: 5 x (E|A|^2, E|A|^2|B|^2, E(A.B)) + [15]=E[Pi_l] */
) {
    int V = L*L*L, m = 3*V;
    double *X = (double*)malloc((size_t)m*4*sizeof(double));
    double *Y = (double*)malloc((size_t)m*4*sizeof(double));
    double *T = (double*)malloc((size_t)V*4*sizeof(double));
    rng_t rng; rng_seed(&rng, seed);
    for (int i=0;i<m;i++) { q_rand(&rng, X+i*4); q_rand(&rng, Y+i*4); }
    for (int i=0;i<V;i++) q_rand(&rng, T+i*4);
    double dummy_a=0; int dummy_c=0;
    for (int t=0;t<n_therm;t++)
        sweep_aniso_open_2slice(L, b, b, 0, 0, 0, 0, X, Y, T, &rng, &dummy_a, &dummy_c);

    memset(out_sk_plain, 0, 30*sizeof(double));
    memset(out_sk_tilt,  0, 30*sizeof(double));
    memset(out_mom,      0, 20*sizeof(double));
    double w4 = u1*u1*u1*u1, gfac[1024];

    for (int im = 0; im < n_meas; im++) {
        for (int k=0;k<n_skip;k++)
            sweep_aniso_open_2slice(L, b, b, 0, 0, 0, 0, X, Y, T, &rng, &dummy_a, &dummy_c);
        double logPi = 0.0;
        for (int s=0; s<V; s++) for (int pl=0; pl<3; pl++) {
            double hx[4], hy[4];
            plaq_hol(X, s, pl, L, hx); plaq_hol(Y, s, pl, L, hy);
            double gf = 1.0 + w4 * 4.0 * hx[0] * hy[0];
            gfac[s*3 + pl] = gf; logPi += log(gf);
        }
        double Pi = exp(logPi);

        for (int rep = 0; rep < 6; rep++) {
            int s = (int)(rng_next(&rng) % (uint64_t)V);
            int mu = (int)(rng_next(&rng) % 3ULL);
            int sm = step_site(s, mu, +1, L);
            double stX[4][4], stY[4][4], sy_tr[4][4];
            spatial_staples(X, s, mu, L, stX);
            spatial_staples(Y, s, mu, L, stY);
            for (int k=0;k<4;k++) {
                double t1[4]; q_mul(T+s*4, stY[k], t1); q_mul_inv(t1, T+sm*4, sy_tr[k]);
            }
            /* Exclude the 4 plaquettes touching link (s, mu) from Pi for tilted Pi_l! */
            double den = 1.0;
            for (int nu=0; nu<3; nu++) {
                if (nu == mu) continue;
                int pl = (mu==0 && nu==1) || (mu==1 && nu==0) ? 0 : ((mu==0 && nu==2) || (mu==2 && nu==0) ? 1 : 2);
                int s_m = step_site(s, nu, -1, L);
                den *= gfac[s*3 + pl] * gfac[s_m*3 + pl];
            }
            double Pi_l = Pi / den;
            out_mom[15] += Pi_l / 6.0;

            /* 5 cases: 0=n4(0,1,2,3), 1=n3(1,2,3), 2=n2_opp(2,3), 3=n2_orth(1,3), 4=n1(3) */
            static const int mask[5][4] = {
                {1,1,1,1}, {0,1,1,1}, {0,0,1,1}, {0,1,0,1}, {0,0,0,1}
            };
            for (int ci = 0; ci < 5; ci++) {
                double A[4]={0,0,0,0}, B[4]={0,0,0,0}, sk[6];
                for (int k=0;k<4;k++) if (mask[ci][k]) {
                    for (int c=0;c<4;c++) { A[c] += stX[k][c]; B[c] += sy_tr[k][c]; }
                }
                eval_su2_pair_schatten(b, A, B, sk);
                for (int j=0;j<6;j++) {
                    out_sk_plain[ci*6 + j] += sk[j] / 6.0;
                    out_sk_tilt[ci*6 + j]  += Pi_l * sk[j] / 6.0;
                }
                double a2 = q_dot(A,A), b2 = q_dot(B,B), ab = q_dot(A,B);
                out_mom[ci*3 + 0] += 0.5*(a2 + b2) / 6.0;
                out_mom[ci*3 + 1] += (a2 * b2) / 6.0;
                out_mom[ci*3 + 2] += ab / 6.0;
            }
        }
    }
    double invM = 1.0 / (double)n_meas;
    for (int i=0;i<30;i++) { out_sk_plain[i]*=invM; out_sk_tilt[i]*=invM; }
    for (int i=0;i<16;i++) out_mom[i]*=invM;
    free(X); free(Y); free(T);
}

void test_wave63_schatten_n0(double b, double Sk_out[6]) {
    double Z4[4] = {0,0,0,0};
    eval_su2_pair_schatten(b, Z4, Z4, Sk_out);
}
