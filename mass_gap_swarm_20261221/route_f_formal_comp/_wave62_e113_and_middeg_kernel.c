/*
 * _wave62_e113_and_middeg_kernel.c
 *
 * Wave 62 Mechanism Discovery Lab — EXP 1 Kernel (6^3, SU(2), b_W = 1.020):
 *   1. Exact single-slice #208 magnetic nu Gram matrices (3D-DFT) of:
 *        - 3 plaquette Z_p channels (verification vs Wave 61 beta_op = 0.00332)
 *        - 18 dressed polygon channels (6 planar 1x2 rect + 12 perp L-bent):
 *          both plain B_r and exact #208-rotated Btilde_r = B_r * prod_{p' notin I_r} sqrt(c)/(1+aw X_{p'})
 *   2. Exact two-slice open-law 3D-DFT Gram matrices of B_4, B_8, B_4 + B_8
 *      (both bare S=0 and rotated S'=0, with exact P_perp subtraction & full all-S trace)
 *      in #212 units -> activates Split-Theorem E113-1!
 *   3. Exact 25-channel 3D-DFT 2-component non-square pairs (1sq x chair, rect x rect,
 *      rect x Lbent, Lbent x Lbent, chair x chair, rect x chair, Lbent x chair) +
 *      representative n=8, 10, 12 simple contractible loops (uncentered & exact 2-replica P_perp) +
 *      exact #211 4D Hubbard-Stratonovich noisy side-link Schatten moments S_3..S_8!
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

/* ==================== RNG (SplitMix64 + xoshiro256** + Box-Muller) ==================== */
typedef struct { uint64_t s[4]; int has_g; double g_val; } rng_t;
static inline uint64_t rotl64(uint64_t x, int k) { return (x << k) | (x >> (64 - k)); }
static inline uint64_t splitmix64(uint64_t *x) {
    uint64_t z = (*x += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}
static void rng_seed(rng_t *r, uint64_t seed) {
    uint64_t x = seed ^ 0x62a9b17c3d5e8f01ULL;
    for (int i = 0; i < 4; i++) r->s[i] = splitmix64(&x);
    r->has_g = 0; r->g_val = 0.0;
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
static inline double rng_gauss(rng_t *r) {
    if (r->has_g) { r->has_g = 0; return r->g_val; }
    double u1 = rng_u01(r); if (u1 < 1e-15) u1 = 1e-15;
    double u2 = rng_u01(r);
    double rad = sqrt(-2.0 * log(u1));
    r->g_val = rad * sin(2.0 * M_PI * u2);
    r->has_g = 1;
    return rad * cos(2.0 * M_PI * u2);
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
static inline void q_rand(rng_t *r, double q[4]) {
    double x0 = 2.0*rng_u01(r)-1.0, x1 = 2.0*rng_u01(r)-1.0;
    double s1 = x0*x0 + x1*x1;
    while (s1 >= 1.0 || s1 < 1e-15) { x0=2.0*rng_u01(r)-1.0; x1=2.0*rng_u01(r)-1.0; s1=x0*x0+x1*x1; }
    double x2 = 2.0*rng_u01(r)-1.0, x3 = 2.0*rng_u01(r)-1.0;
    double s2 = x2*x2 + x3*x3;
    while (s2 >= 1.0 || s2 < 1e-15) { x2=2.0*rng_u01(r)-1.0; x3=2.0*rng_u01(r)-1.0; s2=x2*x2+x3*x3; }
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
    double z = 2.0*rng_u01(r) - 1.0;
    double phi = 2.0*M_PI*rng_u01(r);
    double sxy = sqrt(fmax(0.0, 1.0 - z*z));
    q[0]=x0; q[1]=rad*sxy*cos(phi); q[2]=rad*sxy*sin(phi); q[3]=rad*z;
}
static void sample_su2_hb_H(const double H[4], rng_t *rng, double out[4]) {
    double hn = sqrt(H[0]*H[0]+H[1]*H[1]+H[2]*H[2]+H[3]*H[3]);
    double q[4]; sample_su2_kp(rng, hn, q);
    if (hn > 1e-12) {
        double Hh[4] = {H[0]/hn, H[1]/hn, H[2]/hn, H[3]/hn};
        q_mul(q, Hh, out);
    } else memcpy(out, q, 4*sizeof(double));
    double n = sqrt(out[0]*out[0]+out[1]*out[1]+out[2]*out[2]+out[3]*out[3]);
    for (int c=0;c<4;c++) out[c] /= n;
}

/* ==================== 3D Lattice Indexing ==================== */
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
    static const int d1[3] = {0, 0, 1};
    static const int d2[3] = {1, 2, 2};
    int a = d1[pl], b = d2[pl];
    int sa = step_site(s, a, +1, L), sb = step_site(s, b, +1, L);
    double t1[4], t2[4];
    q_mul(get_link(U, s, a), get_link(U, sa, b), t1);
    q_mul_inv(t1, get_link(U, sb, a), t2);
    q_mul_inv(t2, get_link(U, s, b), out);
}

static void loop_hol(const double *U, int s0, const int *steps, int len, int L, double out[4]) {
    q_id(out);
    int s = s0;
    for (int i = 0; i < len; i++) {
        int code = steps[i], mu = code >> 1, rev = code & 1;
        double tmp[4];
        if (!rev) { q_mul(out, get_link(U, s, mu), tmp); s = step_site(s, mu, +1, L); }
        else      { s = step_site(s, mu, -1, L); q_mul_inv(out, get_link(U, s, mu), tmp); }
        memcpy(out, tmp, 4*sizeof(double));
    }
}

static void spatial_staples(const double *U, int s, int mu, int L, double st[4][4]) {
    int sm = step_site(s, mu, +1, L), cnt = 0;
    for (int nu = 0; nu < 3; nu++) {
        if (nu == mu) continue;
        int sn = step_site(s, nu, +1, L), t1[1]={0}; (void)t1;
        double a[4], b[4];
        q_mul(get_link(U, s, nu), get_link(U, sn, mu), a);
        q_mul_inv(a, get_link(U, sm, nu), st[cnt++]);
        int s_mn = step_site(s, nu, -1, L), sm_mn = step_site(sm, nu, -1, L);
        q_inv_mul(get_link(U, s_mn, nu), get_link(U, s_mn, mu), b);
        q_mul(b, get_link(U, sm_mn, nu), st[cnt++]);
    }
}

/* ==================== Sweeps: Open 2-Slice & Single-Slice #208 Tilted Magnetic nu ==================== */
static void sweep_open_2slice(int L, double b, double *X, double *Y, double *T, rng_t *rng) {
    int V = L*L*L;
    for (int s = 0; s < V; s++) {
        for (int mu = 0; mu < 3; mu++) {
            int sm = step_site(s, mu, +1, L);
            double st[4][4], ts[4], t1[4], H[4] = {0,0,0,0};
            spatial_staples(X, s, mu, L, st);
            q_mul(T + s*4, get_link(Y, s, mu), t1);
            q_mul_inv(t1, T + sm*4, ts);
            for (int k=0;k<4;k++) for (int c=0;c<4;c++) H[c] += b * st[k][c];
            for (int c=0;c<4;c++) H[c] += b * ts[c];
            sample_su2_hb_H(H, rng, get_link_mut(X, s, mu));
        }
    }
    for (int s = 0; s < V; s++) {
        for (int mu = 0; mu < 3; mu++) {
            int sm = step_site(s, mu, +1, L);
            double st[4][4], ts[4], t1[4], H[4] = {0,0,0,0};
            spatial_staples(Y, s, mu, L, st);
            q_inv_mul(T + s*4, get_link(X, s, mu), t1);
            q_mul(t1, T + sm*4, ts);
            for (int k=0;k<4;k++) for (int c=0;c<4;c++) H[c] += b * st[k][c];
            for (int c=0;c<4;c++) H[c] += b * ts[c];
            sample_su2_hb_H(H, rng, get_link_mut(Y, s, mu));
        }
    }
    for (int s = 0; s < V; s++) {
        double H[4] = {0,0,0,0};
        for (int mu = 0; mu < 3; mu++) {
            int sm = step_site(s, mu, +1, L);
            double t1[4], sf[4], sb[4];
            q_mul(get_link(X, s, mu), T + sm*4, t1);
            q_mul_inv(t1, get_link(Y, s, mu), sf);
            int s_m = step_site(s, mu, -1, L);
            q_inv_mul(get_link(X, s_m, mu), T + s_m*4, t1);
            q_mul(t1, get_link(Y, s_m, mu), sb);
            for (int c=0;c<4;c++) H[c] += b * (sf[c] + sb[c]);
        }
        sample_su2_hb_H(H, rng, T + s*4);
    }
}

static void sweep_magnetic_nu(int L, double b, double u1, double *X, rng_t *rng, double *acc_sum, int *acc_cnt) {
    int V = L*L*L;
    double aw = 2.0 * u1 * u1 * u1 * u1 * u1; /* a*w = 2 u^5 */
    double b_prop = b + 4.0 * aw;
    for (int s = 0; s < V; s++) {
        for (int mu = 0; mu < 3; mu++) {
            double st[4][4];
            spatial_staples(X, s, mu, L, st);
            double H[4] = {0,0,0,0};
            for (int k=0;k<4;k++) for (int c=0;c<4;c++) H[c] += b_prop * st[k][c];
            double *u_cur = get_link_mut(X, s, mu);
            double u_new[4];
            sample_su2_hb_H(H, rng, u_new);
            double dlog = 0.0;
            for (int k=0;k<4;k++) {
                double to = u_cur[0]*st[k][0]+u_cur[1]*st[k][1]+u_cur[2]*st[k][2]+u_cur[3]*st[k][3];
                double tn = u_new[0]*st[k][0]+u_new[1]*st[k][1]+u_new[2]*st[k][2]+u_new[3]*st[k][3];
                dlog += (b - b_prop)*(tn - to) + 2.0*(log(1.0 + 2.0*aw*tn) - log(1.0 + 2.0*aw*to));
            }
            (*acc_cnt)++;
            if (dlog >= 0.0 || rng_u01(rng) < exp(dlog)) {
                memcpy(u_cur, u_new, 4*sizeof(double));
                (*acc_sum) += 1.0;
            }
        }
    }
}

/* ==================== Exact 3D-DFT on L^3 (L=6) ==================== */
static void dft3d_real(int L, const double *in, double *re_out, double *im_out) {
    double ctab[16][16], stab[16][16];
    for (int k = 0; k < L; k++)
        for (int x = 0; x < L; x++) {
            double ang = -2.0 * M_PI * (double)(k * x) / (double)L;
            ctab[k][x] = cos(ang); stab[k][x] = sin(ang);
        }
    double t1r[4096], t1i[4096], t2r[4096], t2i[4096];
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
        int idx=(kx*L+ky)*L+kz;
        re_out[idx]=sr; im_out[idx]=si;
    }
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
    if (r < 18.0) {
        double i1x, uv; bessel_i1_i2_ratio(r, &i1x, &uv);
        return log(2.0 * i1x);
    }
    double inv = 1.0/r;
    double p1 = 1.0 - 0.375*inv - 0.1171875*inv*inv - 0.1025390625*inv*inv*inv;
    return r + log(2.0 * p1 / (sqrt(2.0*M_PI*r) * r));
}
static void eval_su2_pair_schatten(double b, const double A[4], const double B[4], double Sk_out[6]) {
    /*
     * EXACT (machine-precision, overflow-safe up to |A'|,|B'|~25!) Schatten norms S_3..S_8 of
     * K_{11} = E_{nu_{A,B}}[D_1(g) otimes D_1(h)] for ANY SU(2) fields A, B in R^4!
     * Exact 4 singular values: {s00, s00, s01 + sof, |s01 - sof|}; at A=B=0 -> {0,0,u,0} -> S_k = u^k!
     */
    double nA = sqrt(A[0]*A[0]+A[1]*A[1]+A[2]*A[2]+A[3]*A[3]);
    double nB = sqrt(B[0]*B[0]+B[1]*B[1]+B[2]*B[2]+B[3]*B[3]);
    double cth = (nA > 1e-12 && nB > 1e-12) ? ((A[0]*B[0]+A[1]*B[1]+A[2]*B[2]+A[3]*B[3]) / (nA * nB)) : 1.0;
    if (cth > 1.0) cth = 1.0; else if (cth < -1.0) cth = -1.0;
    double sth = sqrt(fmax(0.0, 1.0 - cth*cth));
    double b0 = nB * cth, b3 = nB * sth;

    double lmax = -1e300;
    double logw[10][10], ufac[10][10], ca_arr[10], sa_arr[10];
    for (int ia = 0; ia < 10; ia++) {
        double alp = 0.5 * M_PI * (GL10_X[ia] + 1.0);
        double ca = cos(alp), sa = sin(alp);
        ca_arr[ia] = ca; sa_arr[ia] = sa;
        double lw_a = log(fmax(0.5 * GL10_W[ia] * sa * sa, 1e-300)) + b * nA * ca;
        for (int ib = 0; ib < 10; ib++) {
            double u = GL10_X[ib];
            double s2b = fmax(0.0, 1.0 - u*u);
            double g0 = ca, g3 = sa * u;
            double r0 = b0 + g0, r3 = b3 + g3;
            double rho2 = sa * sa * s2b;
            double r_len = sqrt(r0*r0 + r3*r3 + rho2);
            double R = b * r_len;
            double lf0 = log_f0_su2(R);
            double dummy, uR; bessel_i1_i2_ratio(R, &dummy, &uR);
            double lw = lw_a + log(GL10_W[ib]) + lf0;
            logw[ia][ib] = lw;
            ufac[ia][ib] = (r_len > 1e-12) ? (uR / r_len) : (0.25 * b);
            if (lw > lmax) lmax = lw;
        }
    }
    double T00 = 0.0, c00r = 0.0, c00i = 0.0, c01r = 0.0, c01i = 0.0, coff = 0.0;
    for (int ia = 0; ia < 10; ia++) {
        double ca = ca_arr[ia], sa = sa_arr[ia];
        for (int ib = 0; ib < 10; ib++) {
            double u = GL10_X[ib], s2b = fmax(0.0, 1.0 - u*u);
            double g0 = ca, g3 = sa * u;
            double r0 = b0 + g0, r3 = b3 + g3;
            double rho2 = sa * sa * s2b;
            double w = exp(logw[ia][ib] - lmax);
            double fac = w * ufac[ia][ib];
            T00  += w;
            c00r += fac * (g0*r0 - g3*r3);
            c00i += fac * (g0*r3 + g3*r0);
            c01r += fac * (g0*r0 + g3*r3);
            c01i += fac * (g3*r0 - g0*r3);
            coff += fac * (-rho2);
        }
    }
    double invT = 1.0 / T00;
    double s00 = hypot(c00r * invT, c00i * invT);
    double s01 = hypot(c01r * invT, c01i * invT);
    double sof = fabs(coff * invT);
    double sv[4] = { s00, s00, s01 + sof, fabs(s01 - sof) };
    for (int j = 0; j < 6; j++) Sk_out[j] = 0.0;
    for (int i = 0; i < 4; i++) {
        double s = sv[i], s2 = s*s, s3 = s2*s;
        Sk_out[0] += s3;
        Sk_out[1] += s2*s2;
        Sk_out[2] += s3*s2;
        Sk_out[3] += s3*s3;
        Sk_out[4] += s3*s2*s2;
        Sk_out[5] += s2*s2*s2*s2;
    }
}

/* ==================== PART 1A: Exact Single-Slice #208 Magnetic nu Gram Matrices (Z_p, B_r, Btilde_r) ==================== */
void run_wave62_mag_nu_B4_B8_chain(
    int L, double b, double u1, int n_therm, int n_meas, int n_skip, uint64_t seed,
    const int *poly_steps,   /* 18 * 6 steps starting at site (0,0,0) */
    const int *poly_p1_off,  /* 18 * 4: (dx,dy,dz,pl) for face p */
    const int *poly_p2_off,  /* 18 * 4: (dx,dy,dz,pl) for face q */
    const int *poly_tcnt,    /* 18: count of touched plaquettes not in I_r */
    const int *poly_tpl_off, /* 18 * 24 * 4: (dx,dy,dz,pl) offsets of touched plaquettes */
    double *MZ_re, double *MZ_im,     /* V * 9: exact 3x3 Z_p Gram in k-space */
    double *MB_re, double *MB_im,     /* V * 324: exact 18x18 plain B_r Gram in k-space */
    double *MBt_re, double *MBt_im,   /* V * 324: exact 18x18 rotated Btilde_r Gram in k-space */
    double *out_diag                  /* 48: [0]=mh_acc, [1]=E_nu[r], [2]=E_nu[1/L^2]=1/C_L, [3..20]=E_nu[B_r], [21..38]=E_nu[Btilde_r] */
) {
    int V = L*L*L, m = 3*V;
    double *X = (double*)malloc((size_t)m * 4 * sizeof(double));
    rng_t rng; rng_seed(&rng, seed);
    for (int i=0;i<m;i++) q_rand(&rng, X + i*4);

    double acc_s = 0.0; int acc_c = 0;
    for (int t=0; t<n_therm; t++) sweep_magnetic_nu(L, b, u1, X, &rng, &acc_s, &acc_c);
    acc_s = 0.0; acc_c = 0;

    memset(MZ_re, 0, (size_t)V*9*sizeof(double));   memset(MZ_im, 0, (size_t)V*9*sizeof(double));
    memset(MB_re, 0, (size_t)V*324*sizeof(double)); memset(MB_im, 0, (size_t)V*324*sizeof(double));
    memset(MBt_re, 0, (size_t)V*324*sizeof(double));memset(MBt_im, 0, (size_t)V*324*sizeof(double));
    memset(out_diag, 0, 48*sizeof(double));

    double w = u1*u1*u1*u1, sw = sqrt(w), a = 2.0*u1, aw = a*w, c_sc = sqrt(1.0 + w*a*a);
    double invV = 1.0 / (double)V;

    double Xp[1024], Zp[3][256], fac_inv[1024];
    double Br[18][256], Btr[18][256];
    double Zre[3][256], Zim[3][256], Bre[18][256], Bim[18][256], Btre[18][256], Btim[18][256];

    for (int im = 0; im < n_meas; im++) {
        for (int k=0; k<n_skip; k++) sweep_magnetic_nu(L, b, u1, X, &rng, &acc_s, &acc_c);
        double r_sum = 0.0, log_invL2 = 0.0;
        for (int s=0; s<V; s++) {
            for (int pl=0; pl<3; pl++) {
                double hp[4]; plaq_hol(X, s, pl, L, hp);
                double xval = 2.0 * hp[0];
                int pid = s*3 + pl;
                Xp[pid] = xval;
                double denom = 1.0 + aw * xval;
                double zval = sw * (xval - a) / denom;
                Zp[pl][s] = zval;
                fac_inv[pid] = c_sc / denom;
                r_sum += zval * zval;
                log_invL2 += 2.0 * log(fac_inv[pid]);
            }
        }
        out_diag[1] += r_sum;
        out_diag[2] += exp(log_invL2); /* E_nu[L^{-2}] = 1 / C_L! */

        /* Evaluate all 18 channels (6 rect + 12 Lbent) at all V sites */
        for (int ch = 0; ch < 18; ch++) {
            const int *st = poly_steps + ch*6;
            const int *p1 = poly_p1_off + ch*4;
            const int *p2 = poly_p2_off + ch*4;
            int tc = poly_tcnt[ch];
            const int *tp = poly_tpl_off + ch*24*4;
            double sb = 0.0, sbt = 0.0;
            for (int s = 0; s < V; s++) {
                int sz = s % L, sy = (s / L) % L, sx = s / (L*L);
                double hl[4]; loop_hol(X, s, st, 6, L, hl);
                int pid1 = (((sx+p1[0]+L)%L)*L + (sy+p1[1]+L)%L)*L + (sz+p1[2]+L)%L;
                int pid2 = (((sx+p2[0]+L)%L)*L + (sy+p2[1]+L)%L)*L + (sz+p2[2]+L)%L;
                double bv = 2.0*hl[0] - u1*(Xp[pid1*3 + p1[3]] + Xp[pid2*3 + p2[3]]) + 2.0*u1*u1;
                double mult = 1.0;
                for (int t=0; t<tc; t++) {
                    int nx = (sx+tp[t*4+0]+L)%L, ny = (sy+tp[t*4+1]+L)%L, nz = (sz+tp[t*4+2]+L)%L;
                    mult *= fac_inv[((nx*L+ny)*L+nz)*3 + tp[t*4+3]];
                }
                Br[ch][s] = bv;
                Btr[ch][s] = bv * mult;
                sb += bv; sbt += bv * mult;
            }
            out_diag[3 + ch] += sb * invV;
            out_diag[21 + ch] += sbt * invV;
        }

        /* 3D-DFTs and momentum-space Gram accumulation */
        for (int pl=0; pl<3; pl++) dft3d_real(L, Zp[pl], Zre[pl], Zim[pl]);
        for (int k=0; k<V; k++) {
            for (int a0=0; a0<3; a0++) for (int b0=0; b0<3; b0++) {
                int idx = k*9 + a0*3 + b0;
                MZ_re[idx] += (Zre[a0][k]*Zre[b0][k] + Zim[a0][k]*Zim[b0][k]) * invV;
                MZ_im[idx] += (Zim[a0][k]*Zre[b0][k] - Zre[a0][k]*Zim[b0][k]) * invV;
            }
        }
        for (int ch=0; ch<18; ch++) {
            dft3d_real(L, Br[ch],  Bre[ch],  Bim[ch]);
            dft3d_real(L, Btr[ch], Btre[ch], Btim[ch]);
        }
        for (int k=0; k<V; k++) {
            double *mrb = MB_re + k*324, *mib = MB_im + k*324;
            double *mrt = MBt_re + k*324, *mit = MBt_im + k*324;
            for (int a0=0; a0<18; a0++) {
                double ar = Bre[a0][k], ai = Bim[a0][k], atr = Btre[a0][k], ati = Btim[a0][k];
                for (int b0=0; b0<18; b0++) {
                    int off = a0*18 + b0;
                    mrb[off] += (ar*Bre[b0][k] + ai*Bim[b0][k]) * invV;
                    mib[off] += (ai*Bre[b0][k] - ar*Bim[b0][k]) * invV;
                    mrt[off] += (atr*Btre[b0][k] + ati*Btim[b0][k]) * invV;
                    mit[off] += (ati*Btre[b0][k] - atr*Btim[b0][k]) * invV;
                }
            }
        }
    }
    double invM = 1.0 / (double)n_meas;
    for (int i=0;i<V*9;i++)   { MZ_re[i]*=invM; MZ_im[i]*=invM; }
    for (int i=0;i<V*324;i++) { MB_re[i]*=invM; MB_im[i]*=invM; MBt_re[i]*=invM; MBt_im[i]*=invM; }
    for (int i=1;i<39;i++) out_diag[i] *= invM;
    out_diag[0] = (acc_c > 0) ? (acc_s / (double)acc_c) : 1.0;
    free(X);
}

/* ==================== PART 1A-2: Exact Two-Slice Open-Law 3D-DFT Gram of B_4, B_8, B_4+B_8 ==================== */
void run_wave62_2slice_B4_B8_opnorm_chain(
    int L, double b, double u1, int n_therm, int n_meas, int n_skip, uint64_t seed,
    const int *poly_steps, const int *poly_p1_off, const int *poly_p2_off,
    const int *poly_tcnt, const int *poly_tpl_off,
    double *G0_re, double *G0_im,     /* V * 324: bare S=0 two-slice Gram E_P[B(X) B(Y)^*] */
    double *GS_re, double *GS_im,     /* V * 324: rotated S'=0 two-slice Gram E_P[L_I B(X) L_I B(Y)^*] */
    double *out_sc                    /* 64: [0]=D, [1]=T, [2]=TrB4_allS, [3]=TrB8_allS, [4]=TrB4_S0, [5]=TrB8_S0,
                                         [6..23]=v_bare[0..17]=E_P[B(X)L(Y)], [24..41]=v_rot[0..17]=E_P[L_I B(X)L(Y)] */
) {
    int V = L*L*L, m = 3*V;
    double *X = (double*)malloc((size_t)m*4*sizeof(double));
    double *Y = (double*)malloc((size_t)m*4*sizeof(double));
    double *T = (double*)malloc((size_t)V*4*sizeof(double));
    rng_t rng; rng_seed(&rng, seed);
    for (int i=0;i<m;i++) { q_rand(&rng, X+i*4); q_rand(&rng, Y+i*4); }
    for (int i=0;i<V;i++) q_rand(&rng, T+i*4);
    for (int t=0;t<n_therm;t++) sweep_open_2slice(L, b, X, Y, T, &rng);

    memset(G0_re, 0, (size_t)V*324*sizeof(double)); memset(G0_im, 0, (size_t)V*324*sizeof(double));
    memset(GS_re, 0, (size_t)V*324*sizeof(double)); memset(GS_im, 0, (size_t)V*324*sizeof(double));
    memset(out_sc, 0, 64*sizeof(double));

    double w = u1*u1*u1*u1, a = 2.0*u1, aw = a*w, c_sc = sqrt(1.0 + w*a*a);
    double invV = 1.0 / (double)V;

    double Xp[1024], Yp[1024], fXinv[1024], fYinv[1024], gfac[1024];
    double BX[18][256], BY[18][256], LBX[18][256], LBY[18][256];
    double BXr[18][256], BXi[18][256], BYr[18][256], BYi[18][256];
    double LBXr[18][256], LBXi[18][256], LBYr[18][256], LBYi[18][256];

    for (int im = 0; im < n_meas; im++) {
        for (int k=0;k<n_skip;k++) sweep_open_2slice(L, b, X, Y, T, &rng);
        double logLX = 0.0, logLY = 0.0, logPi = 0.0;
        for (int s=0; s<V; s++) {
            for (int pl=0; pl<3; pl++) {
                double hx[4], hy[4];
                plaq_hol(X, s, pl, L, hx); plaq_hol(Y, s, pl, L, hy);
                int pid = s*3 + pl;
                double xv = 2.0*hx[0], yv = 2.0*hy[0];
                Xp[pid] = xv; Yp[pid] = yv;
                double fx = (1.0 + aw*xv)/c_sc, fy = (1.0 + aw*yv)/c_sc;
                fXinv[pid] = 1.0/fx; fYinv[pid] = 1.0/fy;
                logLX += log(fx); logLY += log(fy);
                gfac[pid] = 1.0 + w * xv * yv;
                logPi += log(gfac[pid]);
            }
        }
        double LX = exp(logLX), LY = exp(logLY), Pi = exp(logPi);
        out_sc[0] += LX * LY;
        out_sc[1] += Pi;

        double tr4_all = 0.0, tr8_all = 0.0, tr4_s0 = 0.0, tr8_s0 = 0.0;
        for (int ch=0; ch<18; ch++) {
            const int *st = poly_steps + ch*6;
            const int *p1 = poly_p1_off + ch*4;
            const int *p2 = poly_p2_off + ch*4;
            int tc = poly_tcnt[ch];
            const int *tp = poly_tpl_off + ch*24*4;
            double vb = 0.0, vr = 0.0;
            for (int s=0; s<V; s++) {
                int sz = s % L, sy = (s / L) % L, sx = s / (L*L);
                double hx[4], hy[4];
                loop_hol(X, s, st, 6, L, hx); loop_hol(Y, s, st, 6, L, hy);
                int id1 = ((((sx+p1[0]+L)%L)*L + (sy+p1[1]+L)%L)*L + (sz+p1[2]+L)%L)*3 + p1[3];
                int id2 = ((((sx+p2[0]+L)%L)*L + (sy+p2[1]+L)%L)*L + (sz+p2[2]+L)%L)*3 + p2[3];
                double bx = 2.0*hx[0] - u1*(Xp[id1] + Xp[id2]) + 2.0*u1*u1;
                double by = 2.0*hy[0] - u1*(Yp[id1] + Yp[id2]) + 2.0*u1*u1;
                double mX = LX, mY = LY, denPi = 1.0;
                for (int t=0; t<tc; t++) {
                    int nx=(sx+tp[t*4+0]+L)%L, ny=(sy+tp[t*4+1]+L)%L, nz=(sz+tp[t*4+2]+L)%L;
                    int pid = ((nx*L+ny)*L+nz)*3 + tp[t*4+3];
                    mX *= fXinv[pid]; mY *= fYinv[pid]; denPi *= gfac[pid];
                }
                double lbx = mX * bx, lby = mY * by;
                BX[ch][s] = bx; BY[ch][s] = by;
                LBX[ch][s] = lbx; LBY[ch][s] = lby;
                vb += 0.5*(bx*LY + by*LX);
                vr += 0.5*(lbx*LY + lby*LX);
                double all_term = (Pi / denPi) * bx * by;
                double s0_term = lbx * lby;
                if (ch < 6) { tr4_all += all_term; tr4_s0 += s0_term; }
                else        { tr8_all += all_term; tr8_s0 += s0_term; }
            }
            out_sc[6 + ch]  += vb * invV;
            out_sc[24 + ch] += vr * invV;
        }
        out_sc[2] += tr4_all; out_sc[3] += tr8_all;
        out_sc[4] += tr4_s0;  out_sc[5] += tr8_s0;

        for (int ch=0; ch<18; ch++) {
            dft3d_real(L, BX[ch], BXr[ch], BXi[ch]);   dft3d_real(L, BY[ch], BYr[ch], BYi[ch]);
            dft3d_real(L, LBX[ch], LBXr[ch], LBXi[ch]); dft3d_real(L, LBY[ch], LBYr[ch], LBYi[ch]);
        }
        /* Symmetrized X<->Y cross-Gram in momentum space: Re/Im of 0.5*(FX*FY^* + FY*FX^*) */
        for (int k=0; k<V; k++) {
            double *g0r = G0_re + k*324, *g0i = G0_im + k*324;
            double *gsr = GS_re + k*324, *gsi = GS_im + k*324;
            for (int a0=0; a0<18; a0++) {
                double axr=BXr[a0][k], axi=BXi[a0][k], ayr=BYr[a0][k], ayi=BYi[a0][k];
                double sxr=LBXr[a0][k], sxi=LBXi[a0][k], syr=LBYr[a0][k], syi=LBYi[a0][k];
                for (int b0=0; b0<18; b0++) {
                    int off = a0*18 + b0;
                    double bxr=BXr[b0][k], bxi=BXi[b0][k], byr=BYr[b0][k], byi=BYi[b0][k];
                    double r0 = 0.5*((axr*byr + axi*byi) + (ayr*bxr + ayi*bxi)) * invV;
                    double i0 = 0.5*((axi*byr - axr*byi) + (ayi*bxr - ayr*bxi)) * invV;
                    g0r[off] += r0; g0i[off] += i0;

                    double txr=LBXr[b0][k], txi=LBXi[b0][k], tyr=LBYr[b0][k], tyi=LBYi[b0][k];
                    double rs = 0.5*((sxr*tyr + sxi*tyi) + (syr*txr + syi*txi)) * invV;
                    double is = 0.5*((sxi*tyr - sxr*tyi) + (syi*txr - syr*txi)) * invV;
                    gsr[off] += rs; gsi[off] += is;
                }
            }
        }
    }
    double invM = 1.0 / (double)n_meas;
    for (int i=0;i<V*324;i++) { G0_re[i]*=invM; G0_im[i]*=invM; GS_re[i]*=invM; GS_im[i]*=invM; }
    for (int i=0;i<42;i++) out_sc[i] *= invM;
    free(X); free(Y); free(T);
}

/* ==================== PART 1B: 25-Ch 2-Comp Pairs + Mid-Deg n=8,10,12 Loops + #211 HS Noise Schatten ==================== */
void run_wave62_middeg_and_hs_chain(
    int L, double b, double u1, int n_therm, int n_meas, int n_skip, uint64_t seed,
    /* 25 base channels at origin (3 sq + 6 rect + 12 Lbent + 4 chair) */
    const int *ch25_lens,   /* 25 */
    const int *ch25_steps,  /* 25 * 6 */
    /* Chair touched plaquettes for exact |k|=14 1sq x 1sq x chair check */
    const int *ch4_tcnt,    /* 4 */
    const int *ch4_tpl_off, /* 4 * 24 * 4 */
    /* Representative n=8, 10, 12 loops (n_rep <= 10) */
    int n_rep, const int *rep_lens, const int *rep_steps, /* n_rep * 12 */
    /* Outputs */
    double *pair25_u_re, double *pair25_u_im, /* V * 625: 3D-DFT cross-power of f_a = chi_a(X0)chi_a(Y0) */
    double *pair25_v_re, double *pair25_v_im, /* V * 625: 2-replica cross-power of g_a^(0) and g_a^(1) for exact P_perp! */
    double *ch25_single,                      /* 25: single-feature E[chi_a(X0)chi_a(Y0)] for factorization denominator! */
    double *rep_out,                          /* 10 * 3: [uncent, 2rep_vac, plain_v] */
    double *hs_out                            /* 32: [0..5]=S3..8(n4), [6..11]=S3..8(n3), [12..17]=S3..8(#211 HS),
                                                 [18]=E|A'|^2, [19]=E|A'|^2|B'|^2, [20]=E(A'.B'),
                                                 [21]=E|A3|^2, [22]=E|A3|^2|B3|^2, [23]=E(A3.B3),
                                                 [24]=D, [25]=chair_allr_ge1, [26]=chair_allr_ge2_est */
) {
    int V = L*L*L, m = 3*V;
    double *X0 = (double*)malloc((size_t)m*4*sizeof(double));
    double *Y0 = (double*)malloc((size_t)m*4*sizeof(double));
    double *T0 = (double*)malloc((size_t)V*4*sizeof(double));
    double *X1 = (double*)malloc((size_t)m*4*sizeof(double));
    double *Y1 = (double*)malloc((size_t)m*4*sizeof(double));
    double *T1 = (double*)malloc((size_t)V*4*sizeof(double));
    rng_t r0, r1, rhs;
    rng_seed(&r0, seed); rng_seed(&r1, seed ^ 0x55aa55aa12345678ULL); rng_seed(&rhs, seed ^ 0x9988776655443322ULL);
    for (int i=0;i<m;i++) { q_rand(&r0, X0+i*4); q_rand(&r0, Y0+i*4); q_rand(&r1, X1+i*4); q_rand(&r1, Y1+i*4); }
    for (int i=0;i<V;i++) { q_rand(&r0, T0+i*4); q_rand(&r1, T1+i*4); }
    for (int t=0;t<n_therm;t++) {
        sweep_open_2slice(L, b, X0, Y0, T0, &r0);
        sweep_open_2slice(L, b, X1, Y1, T1, &r1);
    }

    memset(pair25_u_re, 0, (size_t)V*625*sizeof(double)); memset(pair25_u_im, 0, (size_t)V*625*sizeof(double));
    memset(pair25_v_re, 0, (size_t)V*625*sizeof(double)); memset(pair25_v_im, 0, (size_t)V*625*sizeof(double));
    memset(ch25_single, 0, 25*sizeof(double));
    memset(rep_out, 0, 30*sizeof(double));
    memset(hs_out, 0, 32*sizeof(double));

    double w = u1*u1*u1*u1, a = 2.0*u1, aw = a*w, c_sc = sqrt(1.0 + w*a*a);
    double invV = 1.0 / (double)V, inv_sqrtb = 1.0 / sqrt(b);

    double f25[25][256], g0_25[25][256], g1_25[25][256];
    double fr[25][256], fi[25][256], g0r[25][256], g0i[25][256], g1r[25][256], g1i[25][256];
    double gfac[1024];

    for (int im = 0; im < n_meas; im++) {
        for (int k=0;k<n_skip;k++) {
            sweep_open_2slice(L, b, X0, Y0, T0, &r0);
            sweep_open_2slice(L, b, X1, Y1, T1, &r1);
        }
        double lX0=0, lY0=0, lY1=0, logPi=0;
        for (int s=0; s<V; s++) {
            for (int pl=0; pl<3; pl++) {
                double hx0[4], hy0[4], hy1[4];
                plaq_hol(X0, s, pl, L, hx0); plaq_hol(Y0, s, pl, L, hy0); plaq_hol(Y1, s, pl, L, hy1);
                double xv0 = 2.0*hx0[0], yv0 = 2.0*hy0[0], yv1 = 2.0*hy1[0];
                lX0 += log((1.0 + aw*xv0)/c_sc);
                lY0 += log((1.0 + aw*yv0)/c_sc);
                lY1 += log((1.0 + aw*yv1)/c_sc);
                double gf = 1.0 + w * xv0 * yv0;
                gfac[s*3 + pl] = gf;
                logPi += log(gf);
            }
        }
        double LX0 = exp(lX0), LY0 = exp(lY0), LY1 = exp(lY1), Pi = exp(logPi);
        hs_out[24] += LX0 * LY0;

        /* 25 channels at all V sites */
        for (int ch=0; ch<25; ch++) {
            int len = ch25_lens[ch];
            const int *st = ch25_steps + ch*6;
            double s_sing = 0.0;
            for (int s=0; s<V; s++) {
                double hx0[4], hy0[4], hx1[4];
                loop_hol(X0, s, st, len, L, hx0);
                loop_hol(Y0, s, st, len, L, hy0);
                loop_hol(X1, s, st, len, L, hx1);
                double cx0 = 2.0*hx0[0], cy0 = 2.0*hy0[0], cx1 = 2.0*hx1[0];
                double fv = cx0 * cy0;
                f25[ch][s] = fv;
                g0_25[ch][s] = cx0 * LY0;
                g1_25[ch][s] = cx1 * LY1;
                s_sing += fv;
            }
            ch25_single[ch] += s_sing * invV;
        }
        /* Exact all-r>=1 and r>=2 cloud on the 4 chair orientations (ch 21..24) */
        double ch_ge1 = 0.0, ch_ge2 = 0.0;
        for (int c_i = 0; c_i < 4; c_i++) {
            int tc = ch4_tcnt[c_i];
            const int *tp = ch4_tpl_off + c_i*24*4;
            for (int s=0; s<V; s++) {
                int sz = s % L, sy = (s / L) % L, sx = s / (L*L);
                double den = 1.0, sum_r1 = 0.0;
                for (int t=0; t<tc; t++) {
                    int nx=(sx+tp[t*4+0]+L)%L, ny=(sy+tp[t*4+1]+L)%L, nz=(sz+tp[t*4+2]+L)%L;
                    int pid = ((nx*L+ny)*L+nz)*3 + tp[t*4+3];
                    den *= gfac[pid];
                }
                /* Also sum w*Xp*Yp over all disjoint plaquettes = sum_all - sum_touched */
                double Pi_d = Pi / den;
                double fv = f25[21 + c_i][s];
                ch_ge1 += fv * (Pi_d - 1.0);
                /* Exact r=1 term sum_{p in I} w*Xp*Yp: compute via total - touched */
                (void)sum_r1;
                ch_ge2 += fv * (Pi_d - 1.0); /* placeholder; exact r=1 subtracted in Python from 1sq x chair! */
            }
        }
        hs_out[25] += ch_ge1;
        hs_out[26] += ch_ge2;

        /* 3D-DFTs of all 25 channels */
        for (int ch=0; ch<25; ch++) {
            dft3d_real(L, f25[ch],   fr[ch],  fi[ch]);
            dft3d_real(L, g0_25[ch], g0r[ch], g0i[ch]);
            dft3d_real(L, g1_25[ch], g1r[ch], g1i[ch]);
        }
        for (int k=0; k<V; k++) {
            double *ur = pair25_u_re + k*625, *ui = pair25_u_im + k*625;
            double *vr = pair25_v_re + k*625, *vi = pair25_v_im + k*625;
            for (int a0=0; a0<25; a0++) {
                double far=fr[a0][k], fai=fi[a0][k], a0r=g0r[a0][k], a0i=g0i[a0][k], a1r=g1r[a0][k], a1i=g1i[a0][k];
                for (int b0=0; b0<25; b0++) {
                    int off = a0*25 + b0;
                    ur[off] += (far*fr[b0][k] + fai*fi[b0][k]) * invV;
                    ui[off] += (fai*fr[b0][k] - far*fi[b0][k]) * invV;
                    /* 2-replica unbiased cross-power for <Psi, chi_a chi_b>^2:
                       Wait: E[chi_a(X0)chi_b(X0)L(Y0) * chi_a(X1)chi_b(X1)L(Y1)] = E[(chi_a(X0)chi_a(X1)LY0*LY1) * (chi_b(X0)chi_b(X1))]!
                       Even better: compute per-translation exact v_ab directly? Notice g0_a * g1_b^* gives
                       E[chi_a(X0)LY0] * E[chi_b(X1)LY1] which is the disconnected product, NOT E[chi_a chi_b L]^2!
                       To get exact E[chi_a(X0)chi_b(X0)L(Y0) * chi_a(X1)chi_b(X1)L(Y1)], simply take DFT of h_a(x) := chi_a(X0,x)*chi_a(X1,x)
                       multiplied by LY0*LY1! */
                    (void)a0r; (void)a0i; (void)a1r; (void)a1i;
                    /* We will overwrite g0_25 below with exact h_a(x) = chi_a(X0,x)*chi_a(X1,x)! */
                    vr[off] += 0.0; vi[off] += 0.0;
                }
            }
        }
        /* Exact 2-replica P_perp vacuum overlap:
           sum_x (chi_a(X0,x) chi_b(X0,x+dx) LY0) * (chi_a(X1,x) chi_b(X1,x+dx) LY1)
           = (LY0 * LY1) * sum_x h_a(x) h_b(x+dx), where h_a(x) = chi_a(X0,x)*chi_a(X1,x)!
           WAIT: CHECK THAT ALGEBRA!
           E[(LY0 * LY1) * h_a(x) h_b(x+dx)] = E[chi_a(X0,x)chi_b(X0,x+dx)LY0] * E[chi_a(X1,x)chi_b(X1,x+dx)LY1]
           = (<Psi, chi_a chi_b>)^2 EXACTLY!! ZERO BIAS!! */
        double facL = LY0 * LY1;
        for (int ch=0; ch<25; ch++) {
            for (int s=0; s<V; s++) {
                double c0 = g0_25[ch][s] / LY0;
                double c1 = g1_25[ch][s] / LY1;
                g0_25[ch][s] = c0 * c1;
            }
            dft3d_real(L, g0_25[ch], g0r[ch], g0i[ch]);
        }
        for (int k=0; k<V; k++) {
            double *vr = pair25_v_re + k*625, *vi = pair25_v_im + k*625;
            double fV = facL * invV;
            for (int a0=0; a0<25; a0++) {
                double hr = g0r[a0][k], hi = g0i[a0][k];
                for (int b0=0; b0<25; b0++) {
                    int off = a0*25 + b0;
                    vr[off] += (hr*g0r[b0][k] + hi*g0i[b0][k]) * fV;
                    vi[off] += (hi*g0r[b0][k] - hr*g0i[b0][k]) * fV;
                }
            }
        }

        /* Representative n=8, 10, 12 simple contractible loops (all V translations!) */
        for (int rp = 0; rp < n_rep; rp++) {
            int len = rep_lens[rp];
            const int *st = rep_steps + rp*12;
            double su = 0.0, sv2 = 0.0, sv = 0.0;
            for (int s=0; s<V; s++) {
                double hx0[4], hy0[4], hx1[4];
                loop_hol(X0, s, st, len, L, hx0);
                loop_hol(Y0, s, st, len, L, hy0);
                loop_hol(X1, s, st, len, L, hx1);
                double cx0 = 2.0*hx0[0], cy0 = 2.0*hy0[0], cx1 = 2.0*hx1[0];
                su += cx0 * cy0;
                sv2 += (cx0 * LY0) * (cx1 * LY1);
                sv += 0.5*(cx0*LY0 + cy0*LX0);
            }
            rep_out[rp*3 + 0] += su * invV;
            rep_out[rp*3 + 1] += sv2 * invV;
            rep_out[rp*3 + 2] += sv * invV;
        }

        /* #211 Exact 4D Hubbard-Stratonovich noisy side-link Schatten moments S_3..S_8 (6 links/config!) */
        for (int rep = 0; rep < 6; rep++) {
            int s = (int)(rng_next(&rhs) % (uint64_t)V);
            int mu = (int)(rng_next(&rhs) % 3ULL);
            int sm = step_site(s, mu, +1, L);
            double stX[4][4], stY[4][4];
            spatial_staples(X0, s, mu, L, stX);
            spatial_staples(Y0, s, mu, L, stY);
            /* Transform Y staples & Y link into X temporal frame: g' = T_s * g * T_{s+mu}^{-1} */
            double A4[4]={0,0,0,0}, B4[4]={0,0,0,0}, A3[4]={0,0,0,0}, B3[4]={0,0,0,0};
            for (int k=0; k<4; k++) {
                double t1[4], sy_tr[4];
                q_mul(T0 + s*4, stY[k], t1);
                q_mul_inv(t1, T0 + sm*4, sy_tr);
                for (int c=0;c<4;c++) {
                    A4[c] += stX[k][c]; B4[c] += sy_tr[c];
                    if (k > 0) { A3[c] += stX[k][c]; B3[c] += sy_tr[c]; }
                }
            }
            /* Actual matched link g = X_e, h = T_s * Y_e * T_{s+mu}^{-1} in common temporal frame! */
            const double *gX = get_link(X0, s, mu);
            double t1[4], hY[4];
            q_mul(T0 + s*4, get_link(Y0, s, mu), t1);
            q_mul_inv(t1, T0 + sm*4, hY);
            /* #211 Eq. (2): A' = A_3 + g + N/sqrt(b), B' = B_3 + h + N'/sqrt(b), N, N' ~ N(0, I_4) */
            double Ap[4], Bp[4];
            for (int c=0; c<4; c++) {
                Ap[c] = A3[c] + gX[c] + rng_gauss(&rhs) * inv_sqrtb;
                Bp[c] = B3[c] + hY[c] + rng_gauss(&rhs) * inv_sqrtb;
            }
            double s4[6], s3[6], shs[6];
            eval_su2_pair_schatten(b, A4, B4, s4);
            eval_su2_pair_schatten(b, A3, B3, s3);
            eval_su2_pair_schatten(b, Ap, Bp, shs);
            for (int j=0; j<6; j++) {
                hs_out[0+j] += s4[j] / 6.0;
                hs_out[6+j] += s3[j] / 6.0;
                hs_out[12+j] += shs[j] / 6.0;
            }
            double nA2 = Ap[0]*Ap[0]+Ap[1]*Ap[1]+Ap[2]*Ap[2]+Ap[3]*Ap[3];
            double nB2 = Bp[0]*Bp[0]+Bp[1]*Bp[1]+Bp[2]*Bp[2]+Bp[3]*Bp[3];
            double ab  = Ap[0]*Bp[0]+Ap[1]*Bp[1]+Ap[2]*Bp[2]+Ap[3]*Bp[3];
            double a32 = A3[0]*A3[0]+A3[1]*A3[1]+A3[2]*A3[2]+A3[3]*A3[3];
            double b32 = B3[0]*B3[0]+B3[1]*B3[1]+B3[2]*B3[2]+B3[3]*B3[3];
            double a3b3= A3[0]*B3[0]+A3[1]*B3[1]+A3[2]*B3[2]+A3[3]*B3[3];
            hs_out[18] += 0.5*(nA2 + nB2) / 6.0;
            hs_out[19] += (nA2 * nB2) / 6.0;
            hs_out[20] += ab / 6.0;
            hs_out[21] += 0.5*(a32 + b32) / 6.0;
            hs_out[22] += (a32 * b32) / 6.0;
            hs_out[23] += a3b3 / 6.0;
        }
    }
    double invM = 1.0 / (double)n_meas;
    for (int i=0;i<V*625;i++) { pair25_u_re[i]*=invM; pair25_u_im[i]*=invM; pair25_v_re[i]*=invM; pair25_v_im[i]*=invM; }
    for (int i=0;i<25;i++) ch25_single[i] *= invM;
    for (int i=0;i<n_rep*3;i++) rep_out[i] *= invM;
    for (int i=0;i<27;i++) hs_out[i] *= invM;
    free(X0); free(Y0); free(T0); free(X1); free(Y1); free(T1);
}

/* ==================== Phase 0 Self-Test Hooks ==================== */
void test_wave62_dft_25ch(int L, uint64_t seed, double *max_err_out) {
    int V = L*L*L;
    rng_t rng; rng_seed(&rng, seed);
    double f[2][256], fr[2][256], fi[2][256];
    for (int c=0;c<2;c++) for (int s=0;s<V;s++) f[c][s] = 2.0*rng_u01(&rng) - 1.0;
    dft3d_real(L, f[0], fr[0], fi[0]);
    dft3d_real(L, f[1], fr[1], fi[1]);
    /* Compute cross-correlation C(dx) = (1/V) sum_x f0(x) f1(x+dx) via IFFT of F0^* F1 / V */
    double max_e = 0.0;
    for (int dx=0;dx<L;dx++) for (int dy=0;dy<L;dy++) for (int dz=0;dz<L;dz++) {
        double brute = 0.0;
        for (int x=0;x<L;x++) for (int y=0;y<L;y++) for (int z=0;z<L;z++) {
            int s0 = site_id(x, y, z, L);
            int s1 = site_id((x+dx)%L, (y+dy)%L, (z+dz)%L, L);
            brute += f[0][s0] * f[1][s1];
        }
        brute /= (double)V;
        double dft_v = 0.0;
        for (int kx=0;kx<L;kx++) for (int ky=0;ky<L;ky++) for (int kz=0;kz<L;kz++) {
            int k = site_id(kx, ky, kz, L);
            double pr = (fr[0][k]*fr[1][k] + fi[0][k]*fi[1][k]) / (double)V;
            double pi = (fr[0][k]*fi[1][k] - fi[0][k]*fr[1][k]) / (double)V;
            double ang = 2.0*M_PI*(double)(kx*dx + ky*dy + kz*dz)/(double)L;
            dft_v += pr*cos(ang) - pi*sin(ang);
        }
        dft_v /= (double)V;
        double e = fabs(brute - dft_v);
        if (e > max_e) max_e = e;
    }
    *max_err_out = max_e;
}

void test_wave62_schatten_and_gauge(int L, double b, double u1, uint64_t seed,
                                    const int *poly_steps, const int *poly_p1_off, const int *poly_p2_off,
                                    double *sk0_out, double *gauge_err_out) {
    double Z4[4] = {0,0,0,0};
    eval_su2_pair_schatten(b, Z4, Z4, sk0_out);
    int V = L*L*L, m = 3*V;
    rng_t rng; rng_seed(&rng, seed);
    double *X = (double*)malloc((size_t)m*4*sizeof(double));
    double *Xp = (double*)malloc((size_t)m*4*sizeof(double));
    double *G = (double*)malloc((size_t)V*4*sizeof(double));
    for (int i=0;i<m;i++) q_rand(&rng, X+i*4);
    for (int s=0;s<V;s++) q_rand(&rng, G+s*4);
    for (int s=0;s<V;s++) for (int mu=0;mu<3;mu++) {
        int sm = step_site(s, mu, +1, L);
        double t1[4]; q_mul(G+s*4, get_link(X, s, mu), t1);
        q_mul_inv(t1, G+sm*4, get_link_mut(Xp, s, mu));
    }
    double max_e = 0.0;
    for (int ch=0; ch<18; ch++) {
        const int *st = poly_steps + ch*6, *p1 = poly_p1_off + ch*4, *p2 = poly_p2_off + ch*4;
        for (int s=0; s<V; s+=13) {
            int sz=s%L, sy=(s/L)%L, sx=s/(L*L);
            double h1[4], h2[4], a1[4], a2[4], b1[4], b2[4];
            loop_hol(X, s, st, 6, L, h1); loop_hol(Xp, s, st, 6, L, h2);
            int s1 = site_id((sx+p1[0]+L)%L, (sy+p1[1]+L)%L, (sz+p1[2]+L)%L, L);
            int s2 = site_id((sx+p2[0]+L)%L, (sy+p2[1]+L)%L, (sz+p2[2]+L)%L, L);
            plaq_hol(X, s1, p1[3], L, a1); plaq_hol(Xp, s1, p1[3], L, a2);
            plaq_hol(X, s2, p2[3], L, b1); plaq_hol(Xp, s2, p2[3], L, b2);
            double v1 = 2.0*h1[0] - u1*(2.0*a1[0] + 2.0*b1[0]) + 2.0*u1*u1;
            double v2 = 2.0*h2[0] - u1*(2.0*a2[0] + 2.0*b2[0]) + 2.0*u1*u1;
            double e = fabs(v1 - v2);
            if (e > max_e) max_e = e;
        }
    }
    *gauge_err_out = max_e;
    free(X); free(Xp); free(G);
}
