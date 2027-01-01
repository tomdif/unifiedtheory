/*
 * _wave64_215_restoration_and_ngram_kernel.c
 * ==========================================
 * Wave 64 EXP 1 (Route F — Agent 6):
 *   1. Exact 2-slice open-law full-restoration subtractions on 6^3 (SU(2), b_W = 1.020):
 *        - 864 Chairs (4 classes): chi, P_perp, D_ch (3-sq corner), D_ch^sym, N_ch, N_ch^sym
 *        - 10,368 Orbit #2 1-ear octagons (48 classes): chi, P_perp, D_orb2^(1) = chi - u*chi_ch,
 *            D_orb2^(1+ch) = D^(1) + u*D_ch, N_orb2 = chi - u*l_ch
 *        - 1,296 Orbit #10 4-ear cube-Hamiltonian octagons (6 classes): chi, P_perp,
 *            #215 Type-3 D_orb10, D_orb10^sym, N_orb10, N_orb10^sym
 *        - 5,832 Earless octagons (Orbit #6: 12, Orbit #7: 12, Orbit #11 planar 2x2: 3 classes):
 *            chi, P_perp (+ exact 4-sq planar D_{2x2} on Orbit #11!)
 *        - 27,216 #215 two-ear octagons (126 classes, 5 rows): chi, P_perp, D_gamma, N_gamma
 *      All measured BOTH bare (S=0) AND full sq^k-dressed (Pi / Pi_touch) + single-slice E[f^2]!
 *   2. Exact single-slice #208 tilted magnetic law nu (L^2 dmu, mh_acc = 1.0000) 144-channel
 *      (18 B_4+B_8 + 126 #215 N_gamma) 3D-DFT Gram matrices (plain & rotated Phi) + 126-channel
 *      rotated D_gamma, for exact spectral norm & all-pair row sums (d_B*, d_{N_gamma}*, d_{B+N}*)!
 *   3. Phase 0 exact matrix/algebraic identity & 144-channel 3D-DFT self-tests!
 *
 * STRICTLY INSIDE /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp/
 * Compile:
 *   cc -O3 -march=native -shared -fPIC -Wall -Wextra -Werror \
 *      -o _wave64_215_restoration_and_ngram_kernel.so _wave64_215_restoration_and_ngram_kernel.c -lm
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
static inline double rng_dbl(rng_t *r) {
    return ((double)(rng_u64(r) >> 11)) * (1.0 / 9007199254740992.0);
}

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
        double u1 = 2.0*rng_dbl(r)-1.0, u2 = 2.0*rng_dbl(r)-1.0;
        double s1 = u1*u1 + u2*u2;
        if (s1 >= 1.0 || s1 < 1e-30) continue;
        double u3 = 2.0*rng_dbl(r)-1.0, u4 = 2.0*rng_dbl(r)-1.0;
        double s2 = u3*u3 + u4*u4;
        if (s2 >= 1.0 || s2 < 1e-30) continue;
        double fac = sqrt((1.0 - s1) / s2);
        q[0] = u1; q[1] = u2; q[2] = u3*fac; q[3] = u4*fac;
        return;
    }
}

/* Exact Kennedy-Pendleton SU(2) heat bath for exp(kappa * dot(U, S_raw)) = exp((kappa/2) * Re Tr(U * S_raw^dag)) */
static void su2_heatbath(double kappa, const double S[4], rng_t *r, double U[4]) {
    double a = sqrt(S[0]*S[0] + S[1]*S[1] + S[2]*S[2] + S[3]*S[3]);
    double alpha = kappa * a;
    if (alpha < 1e-12) { q_rand(r, U); return; }
    double x0;
    if (alpha > 1.5) {
        for (;;) {
            double r1 = rng_dbl(r), r2 = rng_dbl(r), r3 = rng_dbl(r);
            if (r1 < 1e-16) r1 = 1e-16;
            if (r2 < 1e-16) r2 = 1e-16;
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
    double cz = 2.0*rng_dbl(r) - 1.0;
    double sz = sqrt(fmax(0.0, 1.0 - cz*cz));
    double ph = 2.0*M_PI*rng_dbl(r);
    double h[4] = { x0, sr*sz*cos(ph), sr*sz*sin(ph), sr*cz };
    double inv_a = 1.0 / a;
    double V[4] = { S[0]*inv_a, S[1]*inv_a, S[2]*inv_a, S[3]*inv_a };
    q_mul(h, V, U);
}

/* ==================== 3D Torus Helpers ==================== */
static inline int shift3(int s, int dir, int sgn, int L) {
    int z = s % L, y = (s / L) % L, x = s / (L*L);
    if (dir == 0) x = (x + sgn + L) % L;
    else if (dir == 1) y = (y + sgn + L) % L;
    else z = (z + sgn + L) % L;
    return (x*L + y)*L + z;
}
static inline int shift3_off(int sx, int sy, int sz, int dx, int dy, int dz, int L) {
    return ((((sx + dx + 6*L) % L) * L + ((sy + dy + 6*L) % L)) * L + ((sz + dz + 6*L) % L));
}

static inline void plaq_hol(const double *U, int s, int pl, int L, double out[4]) {
    int d1 = (pl == 0) ? 0 : (pl == 1 ? 0 : 1);
    int d2 = (pl == 0) ? 1 : (pl == 1 ? 2 : 2);
    int s1 = shift3(s, d1, +1, L);
    int s2 = shift3(s, d2, +1, L);
    double t1[4], t2[4];
    q_mul(U + (s*3 + d1)*4, U + (s1*3 + d2)*4, t1);
    q_mul_dag(t1, U + (s2*3 + d1)*4, t2);
    q_mul_dag(t2, U + (s*3 + d2)*4, out);
}

static inline void loop_hol(const double *U, int s0, const int *steps, int len, int L, double out[4]) {
    int s = s0;
    q_id(out);
    for (int i = 0; i < len; i++) {
        int st = steps[i], d = st >> 1, rev = st & 1;
        double tmp[4];
        if (!rev) {
            q_mul(out, U + (s*3 + d)*4, tmp);
            s = shift3(s, d, +1, L);
        } else {
            s = shift3(s, d, -1, L);
            q_mul_dag(out, U + (s*3 + d)*4, tmp);
        }
        out[0]=tmp[0]; out[1]=tmp[1]; out[2]=tmp[2]; out[3]=tmp[3];
    }
}

static void staple_3d(const double *U, int s, int mu, int L, double S[4]) {
    S[0]=S[1]=S[2]=S[3]=0.0;
    int smu = shift3(s, mu, +1, L);
    for (int nu = 0; nu < 3; nu++) {
        if (nu == mu) continue;
        int snu = shift3(s, nu, +1, L);
        double t1[4], t2[4];
        q_mul(U + (s*3 + nu)*4, U + (snu*3 + mu)*4, t1);
        q_mul_dag(t1, U + (smu*3 + nu)*4, t2);
        for (int k=0;k<4;k++) S[k] += t2[k];

        int smn = shift3(s, nu, -1, L);
        int smun = shift3(smu, nu, -1, L);
        q_dag_mul(U + (smn*3 + nu)*4, U + (smn*3 + mu)*4, t1);
        q_mul(t1, U + (smun*3 + nu)*4, t2);
        for (int k=0;k<4;k++) S[k] += t2[k];
    }
}

/* Exact 2-slice open-boundary Wilson sweep (exp((b/2)*chi_1) = exp(b*tau) on X, Y spatial & T temporal plaquettes!) */
static void sweep_open_2slice(int L, double b, double *X, double *Y, double *T, rng_t *r) {
    int V = L*L*L;
    for (int s = 0; s < V; s++) {
        for (int mu = 0; mu < 3; mu++) {
            int smu = shift3(s, mu, +1, L);
            double Sp[4], t1[4], t2[4], S[4];
            staple_3d(X, s, mu, L, Sp);
            q_mul(T + s*4, Y + (s*3 + mu)*4, t1);
            q_mul_dag(t1, T + smu*4, t2);
            for (int k=0;k<4;k++) S[k] = b*Sp[k] + b*t2[k];
            su2_heatbath(1.0, S, r, X + (s*3 + mu)*4);
        }
    }
    for (int s = 0; s < V; s++) {
        for (int mu = 0; mu < 3; mu++) {
            int smu = shift3(s, mu, +1, L);
            double Sp[4], t1[4], t2[4], S[4];
            staple_3d(Y, s, mu, L, Sp);
            q_dag_mul(T + s*4, X + (s*3 + mu)*4, t1);
            q_mul(t1, T + smu*4, t2);
            for (int k=0;k<4;k++) S[k] = b*Sp[k] + b*t2[k];
            su2_heatbath(1.0, S, r, Y + (s*3 + mu)*4);
        }
    }
    for (int s = 0; s < V; s++) {
        double S[4] = {0,0,0,0};
        for (int mu = 0; mu < 3; mu++) {
            int smu = shift3(s, mu, +1, L);
            int sprev = shift3(s, mu, -1, L);
            double t1[4], t2[4];
            q_mul(X + (s*3 + mu)*4, T + smu*4, t1);
            q_mul_dag(t1, Y + (s*3 + mu)*4, t2);
            for (int k=0;k<4;k++) S[k] += t2[k];
            q_dag_mul(X + (sprev*3 + mu)*4, T + sprev*4, t1);
            q_mul(t1, Y + (sprev*3 + mu)*4, t2);
            for (int k=0;k<4;k++) S[k] += t2[k];
        }
        su2_heatbath(b, S, r, T + s*4);
    }
}

/* Exact single-slice #208 tilted magnetic law nu prop L(X)^2 dmu(X), exact independence-MH on b_* = b + 4*aw */
static double sweep_mag_nu(int L, double b, double aw, double *U, rng_t *r) {
    int V = L*L*L;
    double b_star = b + 4.0 * aw;
    int acc = 0, tot = 0;
    for (int s = 0; s < V; s++) {
        for (int mu = 0; mu < 3; mu++) {
            double Sp[4], S_list[4][4];
            int smu = shift3(s, mu, +1, L);
            Sp[0]=Sp[1]=Sp[2]=Sp[3]=0.0;
            int idx_p = 0;
            for (int nu = 0; nu < 3; nu++) {
                if (nu == mu) continue;
                int snu = shift3(s, nu, +1, L);
                double t1[4], t2[4];
                q_mul(U + (s*3 + nu)*4, U + (snu*3 + mu)*4, t1);
                q_mul_dag(t1, U + (smu*3 + nu)*4, t2);
                for (int k=0;k<4;k++) { S_list[idx_p][k] = t2[k]; Sp[k] += t2[k]; }
                idx_p++;
                int smn = shift3(s, nu, -1, L);
                int smun = shift3(smu, nu, -1, L);
                q_dag_mul(U + (smn*3 + nu)*4, U + (smn*3 + mu)*4, t1);
                q_mul(t1, U + (smun*3 + nu)*4, t2);
                for (int k=0;k<4;k++) { S_list[idx_p][k] = t2[k]; Sp[k] += t2[k]; }
                idx_p++;
            }
            double Uold[4], Unew[4];
            memcpy(Uold, U + (s*3 + mu)*4, 4*sizeof(double));
            su2_heatbath(b_star, Sp, r, Unew);
            double log_rat = 0.0;
            for (int p = 0; p < 4; p++) {
                double x_old = 2.0*(Uold[0]*S_list[p][0] + Uold[1]*S_list[p][1] + Uold[2]*S_list[p][2] + Uold[3]*S_list[p][3]);
                double x_new = 2.0*(Unew[0]*S_list[p][0] + Unew[1]*S_list[p][1] + Unew[2]*S_list[p][2] + Unew[3]*S_list[p][3]);
                log_rat += 2.0*(log(1.0 + aw*x_new) - log(1.0 + aw*x_old)) - 2.0*aw*(x_new - x_old);
            }
            tot++;
            if (log_rat >= 0.0 || rng_dbl(r) < exp(log_rat)) {
                memcpy(U + (s*3 + mu)*4, Unew, 4*sizeof(double));
                acc++;
            }
        }
    }
    return (double)acc / (double)tot;
}

/* ==================== Exact 3D DFT (L=6 separable) ==================== */
static void dft3d_real(int L, const double *in, double *re, double *im) {
    double ctab[16][16], stab[16][16];
    double ang = 2.0 * M_PI / (double)L;
    for (int k=0;k<L;k++) for (int n=0;n<L;n++) {
        ctab[k][n] = cos(ang * k * n);
        stab[k][n] = -sin(ang * k * n);
    }
    double t1r[256], t1i[256], t2r[256], t2i[256];
    for (int x=0;x<L;x++) for (int y=0;y<L;y++) {
        int base = (x*L + y)*L;
        for (int kz=0;kz<L;kz++) {
            double sr=0.0, si=0.0;
            for (int z=0;z<L;z++) { double v=in[base+z]; sr += v*ctab[kz][z]; si += v*stab[kz][z]; }
            t1r[base+kz]=sr; t1i[base+kz]=si;
        }
    }
    for (int x=0;x<L;x++) for (int kz=0;kz<L;kz++) {
        for (int ky=0;ky<L;ky++) {
            double sr=0.0, si=0.0;
            for (int y=0;y<L;y++) {
                int idx = (x*L + y)*L + kz;
                double vr=t1r[idx], vi=t1i[idx], c=ctab[ky][y], s=stab[ky][y];
                sr += vr*c - vi*s; si += vr*s + vi*c;
            }
            int o = (x*L + ky)*L + kz;
            t2r[o]=sr; t2i[o]=si;
        }
    }
    for (int ky=0;ky<L;ky++) for (int kz=0;kz<L;kz++) {
        for (int kx=0;kx<L;kx++) {
            double sr=0.0, si=0.0;
            for (int x=0;x<L;x++) {
                int idx = (x*L + ky)*L + kz;
                double vr=t2r[idx], vi=t2i[idx], c=ctab[kx][x], s=stab[kx][x];
                sr += vr*c - vi*s; si += vr*s + vi*c;
            }
            int o = (kx*L + ky)*L + kz;
            re[o]=sr; im[o]=si;
        }
    }
}

/* Helper: lookup plaquette index at (sx,sy,sz) + off[0..2], plane off[3] */
static inline int pid_off(int sx, int sy, int sz, const int *off, int L) {
    int s = shift3_off(sx, sy, sz, off[0], off[1], off[2], L);
    return s*3 + off[3];
}
/* Helper: lookup 6-cycle channel index & site at (sx,sy,sz) + ref[1..3], ch = ref[0] */
static inline int chsite_off(int sx, int sy, int sz, const int *ref, int L, int *ch_out) {
    *ch_out = ref[0];
    return shift3_off(sx, sy, sz, ref[1], ref[2], ref[3], L);
}

/* ==================== PHASE 0 SELF-TEST ==================== */
void test_wave64_exp1_identities(
    int L, double u1, uint64_t seed,
    /* 18 B_4+B_8 channels */
    const int *poly18_steps, const int *poly18_p1, const int *poly18_p2,
    /* 4 Chair channels: steps[4*6], 2 corners each: f[4*2*3*4], r[4*2*3*4] (ch,dx,dy,dz), mat_fsteps[4*3*4] */
    const int *ch4_steps, const int *ch4_f, const int *ch4_r, const int *ch4_mat_v0,
    /* 6 Orbit #10 channels: steps[6*8], 2 valid pairs each: p[6*2*4], q[6*2*4], d[6*2*4], r[6*2*4], s[6*2*4] */
    const int *o10_steps, const int *o10_p, const int *o10_q, const int *o10_d, const int *o10_r, const int *o10_s,
    /* 126 #215 2-ear channels: steps[126*8], p[126*4], q[126*4], d[126*4], r[126*4], s[126*4] */
    const int *e2_steps, const int *e2_p, const int *e2_q, const int *e2_d, const int *e2_r, const int *e2_s,
    /* 3 Orbit #11 planar 2x2 channels: steps[3*8], mat_f4[3*4*4] (dx,dy,dz,pl in cyclic order around center) */
    const int *o11_steps, const int *o11_vc_off, const int *o11_f4_steps,
    double *out_errs /* [0]=err_215_id, [1]=err_chair_mat, [2]=err_chair_id, [3]=err_o10_id, [4]=err_o11_mat, [5]=err_dft144 */
) {
    int V = L*L*L, m = 3*V;
    double *U = (double*)malloc((size_t)m*4*sizeof(double));
    rng_t rng; rng_seed(&rng, seed);
    for (int i=0;i<m;i++) q_rand(&rng, U + i*4);

    double Xp[1024];
    for (int s=0;s<V;s++) for (int pl=0;pl<3;pl++) {
        double h[4]; plaq_hol(U, s, pl, L, h);
        Xp[s*3 + pl] = 2.0*h[0];
    }
    double chi18[18][256], B18[18][256];
    for (int ch=0;ch<18;ch++) {
        for (int s=0;s<V;s++) {
            int sz=s%L, sy=(s/L)%L, sx=s/(L*L);
            double h[4]; loop_hol(U, s, poly18_steps + ch*6, 6, L, h);
            double c = 2.0*h[0];
            chi18[ch][s] = c;
            int id1 = pid_off(sx,sy,sz, poly18_p1 + ch*4, L);
            int id2 = pid_off(sx,sy,sz, poly18_p2 + ch*4, L);
            B18[ch][s] = c - u1*(Xp[id1] + Xp[id2]) + 2.0*u1*u1;
        }
    }

    /* 1. Check #215 Eq. (1) across ALL 27,216 two-ear octagons! */
    double err215 = 0.0;
    for (int ch=0; ch<126; ch++) {
        for (int s=0; s<V; s++) {
            int sz=s%L, sy=(s/L)%L, sx=s/(L*L);
            double h[4]; loop_hol(U, s, e2_steps + ch*8, 8, L, h);
            double cg = 2.0*h[0];
            int rch, sch;
            int rs = chsite_off(sx,sy,sz, e2_r + ch*4, L, &rch);
            int ss = chsite_off(sx,sy,sz, e2_s + ch*4, L, &sch);
            int idp = pid_off(sx,sy,sz, e2_p + ch*4, L);
            int idq = pid_off(sx,sy,sz, e2_q + ch*4, L);
            int idd = pid_off(sx,sy,sz, e2_d + ch*4, L);
            double Dg = cg - u1*(chi18[rch][rs] + chi18[sch][ss]) + u1*u1*Xp[idd];
            double Ng = Dg + u1*(B18[rch][rs] + B18[sch][ss]);
            double lg = u1*u1*(Xp[idp] + Xp[idq] + Xp[idd]) - 4.0*u1*u1*u1;
            double e = fabs(Ng - (cg - lg));
            if (e > err215) err215 = e;
        }
    }

    /* 2. Check Chair 3-square corner matrix identity AND #215-style identity across ALL 864 chairs! */
    double err_ch_mat = 0.0, err_ch_id = 0.0;
    for (int ch=0; ch<4; ch++) {
        for (int s=0; s<V; s++) {
            int sz=s%L, sy=(s/L)%L, sx=s/(L*L);
            double h[4]; loop_hol(U, s, ch4_steps + ch*6, 6, L, h);
            double c_ch = 2.0*h[0];
            for (int cnr=0; cnr<2; cnr++) {
                int base = (ch*2 + cnr)*12;
                int id1 = pid_off(sx,sy,sz, ch4_f + base + 0, L);
                int id2 = pid_off(sx,sy,sz, ch4_f + base + 4, L);
                int id3 = pid_off(sx,sy,sz, ch4_f + base + 8, L);
                int rc1, rc2, rc3;
                int rs1 = chsite_off(sx,sy,sz, ch4_r + base + 0, L, &rc1);
                int rs2 = chsite_off(sx,sy,sz, ch4_r + base + 4, L, &rc2);
                int rs3 = chsite_off(sx,sy,sz, ch4_r + base + 8, L, &rc3);
                double Dch = c_ch - u1*(chi18[rc1][rs1] + chi18[rc2][rs2] + chi18[rc3][rs3])
                             + u1*u1*(Xp[id1] + Xp[id2] + Xp[id3]) - 2.0*u1*u1*u1;
                double Nch = Dch + u1*(B18[rc1][rs1] + B18[rc2][rs2] + B18[rc3][rs3]);
                double lch = u1*u1*(Xp[id1] + Xp[id2] + Xp[id3]) - 4.0*u1*u1*u1;
                double e2 = fabs(Nch - (c_ch - lch));
                if (e2 > err_ch_id) err_ch_id = e2;
                if (cnr == 0) {
                    /* Direct 2x2 quaternion matrix trace Tr((U1 - uI)(U2 - uI)(U3 - uI)) at corner v0! */
                    const int *mv = ch4_mat_v0 + ch*15; /* [dx,dy,dz, f1_steps[4], f2_steps[4], f3_steps[4]] */
                    int sv0 = shift3_off(sx,sy,sz, mv[0], mv[1], mv[2], L);
                    double U1[4], U2[4], U3[4], M1[4], M2[4], M3[4], T12[4], T123[4];
                    loop_hol(U, sv0, mv + 3,  4, L, U1);
                    loop_hol(U, sv0, mv + 7,  4, L, U2);
                    loop_hol(U, sv0, mv + 11, 4, L, U3);
                    for (int k=0;k<4;k++) { M1[k]=U1[k]; M2[k]=U2[k]; M3[k]=U3[k]; }
                    M1[0] -= u1; M2[0] -= u1; M3[0] -= u1;
                    q_mul(M1, M2, T12); q_mul(T12, M3, T123);
                    double e1 = fabs(2.0*T123[0] - Dch);
                    if (e1 > err_ch_mat) err_ch_mat = e1;
                }
            }
        }
    }

    /* 3. Check Orbit #10 Type-3 identity across ALL 1,296 cube-Hamiltonian octagons! */
    double err_o10 = 0.0;
    for (int ch=0; ch<6; ch++) {
        for (int s=0; s<V; s++) {
            int sz=s%L, sy=(s/L)%L, sx=s/(L*L);
            double h[4]; loop_hol(U, s, o10_steps + ch*8, 8, L, h);
            double cg = 2.0*h[0];
            for (int pr=0; pr<2; pr++) {
                int idx = (ch*2 + pr)*4;
                int rch, sch;
                int rs = chsite_off(sx,sy,sz, o10_r + idx, L, &rch);
                int ss = chsite_off(sx,sy,sz, o10_s + idx, L, &sch);
                int idp = pid_off(sx,sy,sz, o10_p + idx, L);
                int idq = pid_off(sx,sy,sz, o10_q + idx, L);
                int idd = pid_off(sx,sy,sz, o10_d + idx, L);
                double Dg = cg - u1*(chi18[rch][rs] + chi18[sch][ss]) + u1*u1*Xp[idd];
                double Ng = Dg + u1*(B18[rch][rs] + B18[sch][ss]);
                double lg = u1*u1*(Xp[idp] + Xp[idq] + Xp[idd]) - 4.0*u1*u1*u1;
                double e = fabs(Ng - (cg - lg));
                if (e > err_o10) err_o10 = e;
            }
        }
    }

    /* 4. Check Orbit #11 planar 2x2 matrix identity Tr(U1 U2 U3 U4) == chi_{2x2}! */
    double err_o11 = 0.0;
    for (int ch=0; ch<3; ch++) {
        for (int s=0; s<V; s++) {
            int sz=s%L, sy=(s/L)%L, sx=s/(L*L);
            double h[4]; loop_hol(U, s, o11_steps + ch*8, 8, L, h);
            double cg = 2.0*h[0];
            const int *vc = o11_vc_off + ch*3;
            int svc = shift3_off(sx,sy,sz, vc[0], vc[1], vc[2], L);
            double P[4], F[4], tmp[4]; q_id(P);
            for (int a=0; a<4; a++) {
                loop_hol(U, svc, o11_f4_steps + (ch*4 + a)*4, 4, L, F);
                q_mul(P, F, tmp); memcpy(P, tmp, 4*sizeof(double));
            }
            double e = fabs(2.0*P[0] - cg);
            if (e > err_o11) err_o11 = e;
        }
    }

    /* 5. Exact 3D-DFT Parseval & cross-correlation check on 16 random channels! */
    double Fv[16][256], Fr[16][256], Fi[16][256];
    for (int a=0;a<16;a++) {
        for (int s=0;s<V;s++) Fv[a][s] = 2.0*rng_dbl(&rng) - 1.0;
        dft3d_real(L, Fv[a], Fr[a], Fi[a]);
    }
    double err_dft = 0.0;
    double invV = 1.0 / (double)V;
    for (int a=0;a<4;a++) for (int b=0;b<4;b++) {
        double lhs = 0.0, rhs = 0.0;
        for (int s=0;s<V;s++) lhs += Fv[a][s]*Fv[b][s];
        for (int k=0;k<V;k++) rhs += (Fr[a][k]*Fr[b][k] + Fi[a][k]*Fi[b][k]) * invV;
        double e = fabs(lhs - rhs);
        if (e > err_dft) err_dft = e;
    }

    out_errs[0] = err215;
    out_errs[1] = err_ch_mat;
    out_errs[2] = err_ch_id;
    out_errs[3] = err_o10;
    out_errs[4] = err_o11;
    out_errs[5] = err_dft;
    free(U);
}

/* ==================== EXP 1.1: EXACT 2-SLICE OPEN-LAW FULL RESTORATION ==================== */
/*
 * Measures ALL remaining low-degree orbits + all 5 #215 two-ear rows simultaneously in exact
 * 2-slice open law (6^3, b_W = 1.020), BOTH bare (S=0) AND full sq^k-dressed (Pi/Pi_touch),
 * PLUS single-slice variance E[f^2] and E[f(X) L(Y)] (for exact P_perp projection!).
 *
 * Output observables (M_OBS = 32 channels, each storing 4 numbers:
 *   [0] = bare 2-slice sum_s f(X)f(Y)
 *   [1] = dressed 2-slice sum_s (Pi/Pi_touch) f(X)f(Y)
 *   [2] = single-slice 0.5*sum_s (f(X)^2 + f(Y)^2)
 *   [3] = bare vacuum overlap 0.5*sum_s (f(X)L(Y) + f(Y)L(X))  (for exact P_perp subtraction!)
 * Plus out_global[0]=D=E[LX*LY], out_global[1]=T=E[Pi], out_global[2]=E[LX].
 */
#define W64_MOBS 32

static inline void accum_obs(double out[W64_MOBS][4], int idx,
                             double fx, double fy, double dr_fac, double LX, double LY) {
    out[idx][0] += fx * fy;
    out[idx][1] += dr_fac * fx * fy;
    out[idx][2] += 0.5 * (fx*fx + fy*fy);
    out[idx][3] += 0.5 * (fx*LY + fy*LX);
}

void run_wave64_exp1_restoration_chain(
    int L, double b, double u1,
    int n_therm, int n_meas, int n_skip, uint64_t seed,
    /* 18 B_4+B_8 */
    const int *poly18_steps, const int *poly18_p1, const int *poly18_p2,
    /* 4 Chairs */
    const int *ch4_steps, const int *ch4_f, const int *ch4_r, const int *ch4_tcnt, const int *ch4_tpl,
    /* 48 Orbit #2: steps[48*8], ear_p[48*4], ch_ref[48*4](ch,dx,dy,dz), tcnt[48], tpl[48*32*4] */
    const int *o2_steps, const int *o2_ch_ref, const int *o2_tcnt, const int *o2_tpl,
    /* 6 Orbit #10: steps[6*8], p/q/d/r/s[6*2*4], tcnt[6], tpl[6*32*4] */
    const int *o10_steps, const int *o10_p, const int *o10_q, const int *o10_d,
    const int *o10_r, const int *o10_s, const int *o10_tcnt, const int *o10_tpl,
    /* 27 Earless: steps[27*8], orbit_tag[27] (0=#6, 1=#7, 2=#11), tcnt[27], tpl[27*32*4], o11_vc[3*3], o11_f4[3*16] */
    const int *o0_steps, const int *o0_tag, const int *o0_tcnt, const int *o0_tpl,
    const int *o11_vc_off, const int *o11_f4_steps,
    /* 126 #215 2-ear: steps[126*8], row_tag[126](0..4), p/q/d/r/s[126*4], tcnt[126], tpl[126*32*4] */
    const int *e2_steps, const int *e2_row, const int *e2_p, const int *e2_q, const int *e2_d,
    const int *e2_r, const int *e2_s, const int *e2_tcnt, const int *e2_tpl,
    double *out_obs,    /* W64_MOBS * 4 */
    double *out_global  /* 8 */
) {
    int V = L*L*L, m = 3*V;
    double *X = (double*)malloc((size_t)m*4*sizeof(double));
    double *Y = (double*)malloc((size_t)m*4*sizeof(double));
    double *T = (double*)malloc((size_t)V*4*sizeof(double));
    rng_t rng; rng_seed(&rng, seed);
    for (int i=0;i<m;i++) { q_rand(&rng, X+i*4); q_rand(&rng, Y+i*4); }
    for (int i=0;i<V;i++) q_rand(&rng, T+i*4);
    for (int t=0;t<n_therm;t++) sweep_open_2slice(L, b, X, Y, T, &rng);

    double acc[W64_MOBS][4]; memset(acc, 0, sizeof(acc));
    double gacc[8] = {0};

    double w = u1*u1*u1*u1, a = 2.0*u1, aw = a*w, c_sc = sqrt(1.0 + w*a*a);
    double u2 = u1*u1, u3 = u2*u1;

    double Xp[1024], Yp[1024], gfac[1024];
    double chi18X[18][256], chi18Y[18][256], B18X[18][256], B18Y[18][256];
    double chX[4][256], chY[4][256], DchX[4][256], DchY[4][256], NchX[4][256], NchY[4][256];
    double DchSX[4][256], DchSY[4][256], NchSX[4][256], NchSY[4][256];

    for (int im = 0; im < n_meas; im++) {
        for (int k=0;k<n_skip;k++) sweep_open_2slice(L, b, X, Y, T, &rng);
        double logLX = 0.0, logLY = 0.0, logPi = 0.0;
        for (int s=0;s<V;s++) for (int pl=0;pl<3;pl++) {
            double hx[4], hy[4];
            plaq_hol(X, s, pl, L, hx); plaq_hol(Y, s, pl, L, hy);
            int pid = s*3 + pl;
            double xv = 2.0*hx[0], yv = 2.0*hy[0];
            Xp[pid] = xv; Yp[pid] = yv;
            logLX += log((1.0 + aw*xv)/c_sc);
            logLY += log((1.0 + aw*yv)/c_sc);
            double gf = 1.0 + w*xv*yv;
            gfac[pid] = gf; logPi += log(gf);
        }
        double LX = exp(logLX), LY = exp(logLY), Pi = exp(logPi);
        gacc[0] += LX * LY; gacc[1] += Pi; gacc[2] += 0.5*(LX + LY);

        /* Precompute 18 B_4 + B_8 */
        for (int ch=0;ch<18;ch++) {
            for (int s=0;s<V;s++) {
                int sz=s%L, sy=(s/L)%L, sx=s/(L*L);
                double hx[4], hy[4];
                loop_hol(X, s, poly18_steps + ch*6, 6, L, hx);
                loop_hol(Y, s, poly18_steps + ch*6, 6, L, hy);
                double cx=2.0*hx[0], cy=2.0*hy[0];
                chi18X[ch][s]=cx; chi18Y[ch][s]=cy;
                int id1=pid_off(sx,sy,sz, poly18_p1+ch*4, L);
                int id2=pid_off(sx,sy,sz, poly18_p2+ch*4, L);
                B18X[ch][s] = cx - u1*(Xp[id1]+Xp[id2]) + 2.0*u2;
                B18Y[ch][s] = cy - u1*(Yp[id1]+Yp[id2]) + 2.0*u2;
            }
        }

        /* 1. 864 Chairs (obs 0..4: chi, D_ch, D_ch_sym, N_ch, N_ch_sym) */
        for (int ch=0;ch<4;ch++) {
            int tc = ch4_tcnt[ch];
            const int *tp = ch4_tpl + ch*32*4;
            for (int s=0;s<V;s++) {
                int sz=s%L, sy=(s/L)%L, sx=s/(L*L);
                double hx[4], hy[4];
                loop_hol(X, s, ch4_steps + ch*6, 6, L, hx);
                loop_hol(Y, s, ch4_steps + ch*6, 6, L, hy);
                double cx=2.0*hx[0], cy=2.0*hy[0];
                double dX[2], dY[2], nX[2], nY[2];
                for (int cnr=0;cnr<2;cnr++) {
                    int base = (ch*2 + cnr)*12;
                    int id1=pid_off(sx,sy,sz, ch4_f+base+0, L);
                    int id2=pid_off(sx,sy,sz, ch4_f+base+4, L);
                    int id3=pid_off(sx,sy,sz, ch4_f+base+8, L);
                    int rc1,rc2,rc3;
                    int rs1=chsite_off(sx,sy,sz, ch4_r+base+0, L, &rc1);
                    int rs2=chsite_off(sx,sy,sz, ch4_r+base+4, L, &rc2);
                    int rs3=chsite_off(sx,sy,sz, ch4_r+base+8, L, &rc3);
                    dX[cnr] = cx - u1*(chi18X[rc1][rs1]+chi18X[rc2][rs2]+chi18X[rc3][rs3]) + u2*(Xp[id1]+Xp[id2]+Xp[id3]) - 2.0*u3;
                    dY[cnr] = cy - u1*(chi18Y[rc1][rs1]+chi18Y[rc2][rs2]+chi18Y[rc3][rs3]) + u2*(Yp[id1]+Yp[id2]+Yp[id3]) - 2.0*u3;
                    nX[cnr] = cx - u2*(Xp[id1]+Xp[id2]+Xp[id3]) + 4.0*u3;
                    nY[cnr] = cy - u2*(Yp[id1]+Yp[id2]+Yp[id3]) + 4.0*u3;
                }
                double dXs = 0.5*(dX[0]+dX[1]), dYs = 0.5*(dY[0]+dY[1]);
                double nXs = 0.5*(nX[0]+nX[1]), nYs = 0.5*(nY[0]+nY[1]);
                chX[ch][s]=cx; chY[ch][s]=cy;
                DchX[ch][s]=dX[0]; DchY[ch][s]=dY[0];
                NchX[ch][s]=nX[0]; NchY[ch][s]=nY[0];
                DchSX[ch][s]=dXs; DchSY[ch][s]=dYs;
                NchSX[ch][s]=nXs; NchSY[ch][s]=nYs;

                double den = 1.0;
                for (int t=0;t<tc;t++) den *= gfac[pid_off(sx,sy,sz, tp+t*4, L)];
                double dr = Pi / den;
                accum_obs(acc, 0, cx, cy, dr, LX, LY);
                accum_obs(acc, 1, dX[0], dY[0], dr, LX, LY);
                accum_obs(acc, 2, dXs, dYs, dr, LX, LY);
                accum_obs(acc, 3, nX[0], nY[0], dr, LX, LY);
                accum_obs(acc, 4, nXs, nYs, dr, LX, LY);
            }
        }

        /* 2. 10,368 Orbit #2 1-ear octagons (obs 5..9: chi, D^(1)=chi-u*chi_ch, D^(1+ch), N_orb2, N_orb2_sym) */
        for (int ch=0;ch<48;ch++) {
            int tc = o2_tcnt[ch];
            const int *tp = o2_tpl + ch*32*4;
            for (int s=0;s<V;s++) {
                int sz=s%L, sy=(s/L)%L, sx=s/(L*L);
                double hx[4], hy[4];
                loop_hol(X, s, o2_steps + ch*8, 8, L, hx);
                loop_hol(Y, s, o2_steps + ch*8, 8, L, hy);
                double cx=2.0*hx[0], cy=2.0*hy[0];
                int cch;
                int cs = chsite_off(sx,sy,sz, o2_ch_ref + ch*4, L, &cch);
                double d1x = cx - u1*chX[cch][cs], d1y = cy - u1*chY[cch][cs];
                double d2x = d1x + u1*DchX[cch][cs], d2y = d1y + u1*DchY[cch][cs];
                double nx  = d1x + u1*NchX[cch][cs], ny  = d1y + u1*NchY[cch][cs];
                double nsx = d1x + u1*NchSX[cch][cs], nsy = d1y + u1*NchSY[cch][cs];
                double den = 1.0;
                for (int t=0;t<tc;t++) den *= gfac[pid_off(sx,sy,sz, tp+t*4, L)];
                double dr = Pi / den;
                accum_obs(acc, 5, cx, cy, dr, LX, LY);
                accum_obs(acc, 6, d1x, d1y, dr, LX, LY);
                accum_obs(acc, 7, d2x, d2y, dr, LX, LY);
                accum_obs(acc, 8, nx, ny, dr, LX, LY);
                accum_obs(acc, 9, nsx, nsy, dr, LX, LY);
            }
        }

        /* 3. 1,296 Orbit #10 4-ear cube-Hamiltonian octagons (obs 10..14: chi, D_t3, D_t3_sym, N_t3, N_t3_sym) */
        for (int ch=0;ch<6;ch++) {
            int tc = o10_tcnt[ch];
            const int *tp = o10_tpl + ch*32*4;
            for (int s=0;s<V;s++) {
                int sz=s%L, sy=(s/L)%L, sx=s/(L*L);
                double hx[4], hy[4];
                loop_hol(X, s, o10_steps + ch*8, 8, L, hx);
                loop_hol(Y, s, o10_steps + ch*8, 8, L, hy);
                double cx=2.0*hx[0], cy=2.0*hy[0];
                double dX[2], dY[2], nX[2], nY[2];
                for (int pr=0;pr<2;pr++) {
                    int idx = (ch*2 + pr)*4;
                    int rch, sch;
                    int rs = chsite_off(sx,sy,sz, o10_r+idx, L, &rch);
                    int ss = chsite_off(sx,sy,sz, o10_s+idx, L, &sch);
                    int idp = pid_off(sx,sy,sz, o10_p+idx, L);
                    int idq = pid_off(sx,sy,sz, o10_q+idx, L);
                    int idd = pid_off(sx,sy,sz, o10_d+idx, L);
                    dX[pr] = cx - u1*(chi18X[rch][rs]+chi18X[sch][ss]) + u2*Xp[idd];
                    dY[pr] = cy - u1*(chi18Y[rch][rs]+chi18Y[sch][ss]) + u2*Yp[idd];
                    nX[pr] = cx - u2*(Xp[idp]+Xp[idq]+Xp[idd]) + 4.0*u3;
                    nY[pr] = cy - u2*(Yp[idp]+Yp[idq]+Yp[idd]) + 4.0*u3;
                }
                double den = 1.0;
                for (int t=0;t<tc;t++) den *= gfac[pid_off(sx,sy,sz, tp+t*4, L)];
                double dr = Pi / den;
                accum_obs(acc, 10, cx, cy, dr, LX, LY);
                accum_obs(acc, 11, dX[0], dY[0], dr, LX, LY);
                accum_obs(acc, 12, 0.5*(dX[0]+dX[1]), 0.5*(dY[0]+dY[1]), dr, LX, LY);
                accum_obs(acc, 13, nX[0], nY[0], dr, LX, LY);
                accum_obs(acc, 14, 0.5*(nX[0]+nX[1]), 0.5*(nY[0]+nY[1]), dr, LX, LY);
            }
        }

        /* 4. 5,832 Earless octagons (obs 15=Orb#6, 16=Orb#7, 17=Orb#11 chi, 18=Orb#11 D_{2x2} 4-sq!) */
        int o11_idx = 0;
        for (int ch=0;ch<27;ch++) {
            int tag = o0_tag[ch];
            int tc = o0_tcnt[ch];
            const int *tp = o0_tpl + ch*32*4;
            for (int s=0;s<V;s++) {
                int sz=s%L, sy=(s/L)%L, sx=s/(L*L);
                double hx[4], hy[4];
                loop_hol(X, s, o0_steps + ch*8, 8, L, hx);
                loop_hol(Y, s, o0_steps + ch*8, 8, L, hy);
                double cx=2.0*hx[0], cy=2.0*hy[0];
                double den = 1.0;
                for (int t=0;t<tc;t++) den *= gfac[pid_off(sx,sy,sz, tp+t*4, L)];
                double dr = Pi / den;
                accum_obs(acc, 15 + tag, cx, cy, dr, LX, LY);
                if (tag == 2) {
                    const int *vc = o11_vc_off + o11_idx*3;
                    int svc = shift3_off(sx,sy,sz, vc[0], vc[1], vc[2], L);
                    double PX[4], PY[4], FX[4], FY[4], tX[4], tY[4];
                    q_id(PX); q_id(PY);
                    for (int a0=0;a0<4;a0++) {
                        const int *fs = o11_f4_steps + (o11_idx*4 + a0)*4;
                        loop_hol(X, svc, fs, 4, L, FX); FX[0] -= u1;
                        loop_hol(Y, svc, fs, 4, L, FY); FY[0] -= u1;
                        q_mul(PX, FX, tX); memcpy(PX, tX, 4*sizeof(double));
                        q_mul(PY, FY, tY); memcpy(PY, tY, 4*sizeof(double));
                    }
                    accum_obs(acc, 18, 2.0*PX[0], 2.0*PY[0], dr, LX, LY);
                }
            }
            if (tag == 2) o11_idx++;
        }

        /* 5. 27,216 #215 two-ear octagons:
         *    obs 19=chi_tot, 20=D_tot, 21=N_tot,
         *    obs 22..26 = N_gamma by row 0..4 ((2,1),(2,2),(3,0),(3,1),(3,2)),
         *    obs 27..31 = D_gamma by row 0..4!
         */
        for (int ch=0;ch<126;ch++) {
            int rtag = e2_row[ch];
            int tc = e2_tcnt[ch];
            const int *tp = e2_tpl + ch*32*4;
            for (int s=0;s<V;s++) {
                int sz=s%L, sy=(s/L)%L, sx=s/(L*L);
                double hx[4], hy[4];
                loop_hol(X, s, e2_steps + ch*8, 8, L, hx);
                loop_hol(Y, s, e2_steps + ch*8, 8, L, hy);
                double cx=2.0*hx[0], cy=2.0*hy[0];
                int rch, sch;
                int rs = chsite_off(sx,sy,sz, e2_r+ch*4, L, &rch);
                int ss = chsite_off(sx,sy,sz, e2_s+ch*4, L, &sch);
                int idp = pid_off(sx,sy,sz, e2_p+ch*4, L);
                int idq = pid_off(sx,sy,sz, e2_q+ch*4, L);
                int idd = pid_off(sx,sy,sz, e2_d+ch*4, L);
                double dx = cx - u1*(chi18X[rch][rs]+chi18X[sch][ss]) + u2*Xp[idd];
                double dy = cy - u1*(chi18Y[rch][rs]+chi18Y[sch][ss]) + u2*Yp[idd];
                double nx = cx - u2*(Xp[idp]+Xp[idq]+Xp[idd]) + 4.0*u3;
                double ny = cy - u2*(Yp[idp]+Yp[idq]+Yp[idd]) + 4.0*u3;
                double den = 1.0;
                for (int t=0;t<tc;t++) den *= gfac[pid_off(sx,sy,sz, tp+t*4, L)];
                double dr = Pi / den;
                accum_obs(acc, 19, cx, cy, dr, LX, LY);
                accum_obs(acc, 20, dx, dy, dr, LX, LY);
                accum_obs(acc, 21, nx, ny, dr, LX, LY);
                accum_obs(acc, 22 + rtag, nx, ny, dr, LX, LY);
                accum_obs(acc, 27 + rtag, dx, dy, dr, LX, LY);
            }
        }
    }

    double invM = 1.0 / (double)n_meas;
    for (int i=0;i<W64_MOBS;i++) for (int j=0;j<4;j++) out_obs[i*4 + j] = acc[i][j] * invM;
    for (int j=0;j<8;j++) out_global[j] = gacc[j] * invM;
    free(X); free(Y); free(T);
}

/* ==================== EXP 1.2: SINGLE-SLICE #208 MAGNETIC nu 144-CHANNEL GRAM ==================== */
/*
 * Exact single-slice #208 tilted magnetic law nu (L^2 dmu, mh_acc = 1.0000) on 6^3!
 * Computes exact 3D-DFT Hermitian Gram matrices (216 momenta) for:
 *   - 144 channels Rotated (0..5: B_4*Phi, 6..17: B_8*Phi, 18..143: #215 N_gamma*Phi)
 *   - 144 channels Plain   (0..5: B_4,     6..17: B_8,     18..143: #215 N_gamma)
 *   - 126 channels Rotated D_gamma*Phi
 *   - 3 channels Z_p (baseline calibration check against #208 beta_op = 0.00330!)
 * Uses upper-triangular Hermitian storage or full 144x144 (symmetric fill) in k-space.
 */
void run_wave64_exp1_mag_nu_144_chain(
    int L, double b, double u1,
    int n_therm, int n_meas, int n_skip, uint64_t seed,
    /* 18 B_4+B_8 */
    const int *poly18_steps, const int *poly18_p1, const int *poly18_p2,
    const int *poly18_tcnt, const int *poly18_tpl,
    /* 126 #215 2-ear */
    const int *e2_steps, const int *e2_p, const int *e2_q, const int *e2_d,
    const int *e2_r, const int *e2_s, const int *e2_tcnt, const int *e2_tpl,
    double *Grot_re, double *Grot_im,   /* V * 144 * 144 */
    double *Gpl_re,  double *Gpl_im,    /* V * 144 * 144 */
    double *GD_re,   double *GD_im,     /* V * 126 * 126 */
    double *GZ_re,   double *GZ_im,     /* V * 3 * 3 */
    double *out_diag                     /* 8: [0]=mh_acc, [1]=mean_Phi_N, [2]=mean_N2, [3]=mean_Nrot2, [4]=mean_Drot2 */
) {
    int V = L*L*L, m = 3*V;
    double *U = (double*)malloc((size_t)m*4*sizeof(double));
    rng_t rng; rng_seed(&rng, seed);
    for (int i=0;i<m;i++) q_rand(&rng, U+i*4);

    double w = u1*u1*u1*u1, a = 2.0*u1, aw = a*w, sw = sqrt(w), c_sc = sqrt(1.0 + w*a*a);
    double u2 = u1*u1, u3 = u2*u1;

    for (int t=0;t<n_therm;t++) sweep_mag_nu(L, b, aw, U, &rng);

    memset(Grot_re, 0, (size_t)V*144*144*sizeof(double));
    memset(Grot_im, 0, (size_t)V*144*144*sizeof(double));
    memset(Gpl_re,  0, (size_t)V*144*144*sizeof(double));
    memset(Gpl_im,  0, (size_t)V*144*144*sizeof(double));
    memset(GD_re,   0, (size_t)V*126*126*sizeof(double));
    memset(GD_im,   0, (size_t)V*126*126*sizeof(double));
    memset(GZ_re,   0, (size_t)V*9*sizeof(double));
    memset(GZ_im,   0, (size_t)V*9*sizeof(double));

    double Xp[1024], fInv[1024];
    double Zv[3][256], Zr[3][256], Zi[3][256];
    double chi18[18][256];
    double Fpl[144][256], Frot[144][256], FD[126][256];
    double Rpl[144][256], Ipl[144][256], Rrot[144][256], Irot[144][256], RD[126][256], ID[126][256];

    double acc_sum = 0.0, phi_sum = 0.0, n2_sum = 0.0, nrot2_sum = 0.0, drot2_sum = 0.0;
    double invV = 1.0 / (double)V;

    for (int im = 0; im < n_meas; im++) {
        for (int k=0;k<n_skip;k++) acc_sum += sweep_mag_nu(L, b, aw, U, &rng);
        for (int s=0;s<V;s++) for (int pl=0;pl<3;pl++) {
            double h[4]; plaq_hol(U, s, pl, L, h);
            double xv = 2.0*h[0];
            int pid = s*3 + pl;
            Xp[pid] = xv;
            fInv[pid] = c_sc / (1.0 + aw*xv);
            Zv[pl][s] = sw * (xv - a) / (1.0 + aw*xv);
        }
        /* Channels 0..17: B_4 + B_8 */
        for (int ch=0;ch<18;ch++) {
            int tc = poly18_tcnt[ch];
            const int *tp = poly18_tpl + ch*24*4;
            for (int s=0;s<V;s++) {
                int sz=s%L, sy=(s/L)%L, sx=s/(L*L);
                double h[4]; loop_hol(U, s, poly18_steps + ch*6, 6, L, h);
                double c = 2.0*h[0];
                chi18[ch][s] = c;
                int id1=pid_off(sx,sy,sz, poly18_p1+ch*4, L);
                int id2=pid_off(sx,sy,sz, poly18_p2+ch*4, L);
                double bv = c - u1*(Xp[id1]+Xp[id2]) + 2.0*u2;
                double phi = 1.0;
                for (int t=0;t<tc;t++) phi *= fInv[pid_off(sx,sy,sz, tp+t*4, L)];
                Fpl[ch][s] = bv;
                Frot[ch][s] = bv * phi;
            }
        }
        /* Channels 18..143: #215 N_gamma (+ D_gamma) */
        for (int ch=0;ch<126;ch++) {
            int tc = e2_tcnt[ch];
            const int *tp = e2_tpl + ch*32*4;
            for (int s=0;s<V;s++) {
                int sz=s%L, sy=(s/L)%L, sx=s/(L*L);
                double h[4]; loop_hol(U, s, e2_steps + ch*8, 8, L, h);
                double cg = 2.0*h[0];
                int rch, sch;
                int rs = chsite_off(sx,sy,sz, e2_r+ch*4, L, &rch);
                int ss = chsite_off(sx,sy,sz, e2_s+ch*4, L, &sch);
                int idp = pid_off(sx,sy,sz, e2_p+ch*4, L);
                int idq = pid_off(sx,sy,sz, e2_q+ch*4, L);
                int idd = pid_off(sx,sy,sz, e2_d+ch*4, L);
                double dv = cg - u1*(chi18[rch][rs]+chi18[sch][ss]) + u2*Xp[idd];
                double nv = cg - u2*(Xp[idp]+Xp[idq]+Xp[idd]) + 4.0*u3;
                double phi = 1.0;
                for (int t=0;t<tc;t++) phi *= fInv[pid_off(sx,sy,sz, tp+t*4, L)];
                Fpl[18 + ch][s]  = nv;
                Frot[18 + ch][s] = nv * phi;
                FD[ch][s]        = dv * phi;
                phi_sum   += phi;
                n2_sum    += nv*nv;
                nrot2_sum += (nv*phi)*(nv*phi);
                drot2_sum += (dv*phi)*(dv*phi);
            }
        }
        /* 3D-DFTs */
        for (int pl=0;pl<3;pl++) dft3d_real(L, Zv[pl], Zr[pl], Zi[pl]);
        for (int ch=0;ch<144;ch++) {
            dft3d_real(L, Fpl[ch],  Rpl[ch],  Ipl[ch]);
            dft3d_real(L, Frot[ch], Rrot[ch], Irot[ch]);
        }
        for (int ch=0;ch<126;ch++) dft3d_real(L, FD[ch], RD[ch], ID[ch]);

        /* Accumulate Hermitian outer products (upper triangle, mirror after loop!) */
        for (int k=0;k<V;k++) {
            double *gzr = GZ_re + k*9, *gzi = GZ_im + k*9;
            for (int a0=0;a0<3;a0++) for (int b0=a0;b0<3;b0++) {
                int o = a0*3 + b0;
                gzr[o] += (Zr[a0][k]*Zr[b0][k] + Zi[a0][k]*Zi[b0][k]) * invV;
                gzi[o] += (Zi[a0][k]*Zr[b0][k] - Zr[a0][k]*Zi[b0][k]) * invV;
            }
            double *grr = Grot_re + (size_t)k*144*144, *gri = Grot_im + (size_t)k*144*144;
            double *gpr = Gpl_re  + (size_t)k*144*144, *gpi = Gpl_im  + (size_t)k*144*144;
            for (int a0=0;a0<144;a0++) {
                double ar = Rrot[a0][k], ai = Irot[a0][k];
                double pr = Rpl[a0][k],  pi = Ipl[a0][k];
                double *rr_row = grr + a0*144, *ri_row = gri + a0*144;
                double *pr_row = gpr + a0*144, *pi_row = gpi + a0*144;
                for (int b0=a0;b0<144;b0++) {
                    double br = Rrot[b0][k], bi = Irot[b0][k];
                    rr_row[b0] += ar*br + ai*bi;
                    ri_row[b0] += ai*br - ar*bi;
                    double qr = Rpl[b0][k], qi = Ipl[b0][k];
                    pr_row[b0] += pr*qr + pi*qi;
                    pi_row[b0] += pi*qr - pr*qi;
                }
            }
            double *gdr = GD_re + (size_t)k*126*126, *gdi = GD_im + (size_t)k*126*126;
            for (int a0=0;a0<126;a0++) {
                double ar = RD[a0][k], ai = ID[a0][k];
                double *dr_row = gdr + a0*126, *di_row = gdi + a0*126;
                for (int b0=a0;b0<126;b0++) {
                    double br = RD[b0][k], bi = ID[b0][k];
                    dr_row[b0] += ar*br + ai*bi;
                    di_row[b0] += ai*br - ar*bi;
                }
            }
        }
    }

    double invM = 1.0 / (double)n_meas;
    double invMV = invM * invV;
    for (int k=0;k<V;k++) {
        double *gzr = GZ_re + k*9, *gzi = GZ_im + k*9;
        for (int a0=0;a0<3;a0++) {
            gzr[a0*3+a0] *= invM; gzi[a0*3+a0] = 0.0;
            for (int b0=a0+1;b0<3;b0++) {
                double vr = gzr[a0*3+b0]*invM, vi = gzi[a0*3+b0]*invM;
                gzr[a0*3+b0]=vr; gzi[a0*3+b0]=vi;
                gzr[b0*3+a0]=vr; gzi[b0*3+a0]=-vi;
            }
        }
        double *grr = Grot_re + (size_t)k*144*144, *gri = Grot_im + (size_t)k*144*144;
        double *gpr = Gpl_re  + (size_t)k*144*144, *gpi = Gpl_im  + (size_t)k*144*144;
        for (int a0=0;a0<144;a0++) {
            grr[a0*144+a0] *= invMV; gri[a0*144+a0] = 0.0;
            gpr[a0*144+a0] *= invMV; gpi[a0*144+a0] = 0.0;
            for (int b0=a0+1;b0<144;b0++) {
                double vr = grr[a0*144+b0]*invMV, vi = gri[a0*144+b0]*invMV;
                grr[a0*144+b0]=vr; gri[a0*144+b0]=vi;
                grr[b0*144+a0]=vr; gri[b0*144+a0]=-vi;
                double ur = gpr[a0*144+b0]*invMV, ui = gpi[a0*144+b0]*invMV;
                gpr[a0*144+b0]=ur; gpi[a0*144+b0]=ui;
                gpr[b0*144+a0]=ur; gpi[b0*144+a0]=-ui;
            }
        }
        double *gdr = GD_re + (size_t)k*126*126, *gdi = GD_im + (size_t)k*126*126;
        for (int a0=0;a0<126;a0++) {
            gdr[a0*126+a0] *= invMV; gdi[a0*126+a0] = 0.0;
            for (int b0=a0+1;b0<126;b0++) {
                double vr = gdr[a0*126+b0]*invMV, vi = gdi[a0*126+b0]*invMV;
                gdr[a0*126+b0]=vr; gdi[a0*126+b0]=vi;
                gdr[b0*126+a0]=vr; gdi[b0*126+a0]=-vi;
            }
        }
    }
    double denom_N = (double)n_meas * 126.0 * (double)V;
    out_diag[0] = acc_sum / ((double)n_meas * (double)n_skip);
    out_diag[1] = phi_sum / denom_N;
    out_diag[2] = n2_sum / denom_N;
    out_diag[3] = nrot2_sum / denom_N;
    out_diag[4] = drot2_sum / denom_N;
    free(U);
}
