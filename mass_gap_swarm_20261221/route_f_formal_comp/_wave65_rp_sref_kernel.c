/*
 * _wave65_rp_sref_kernel.c
 * ========================
 * Wave 65 Mechanism Discovery Lab (Route F — Agent 6):
 *   Theorem E120-1 / E122-3 Globally-Positive, Unit-IR-Stiffness, Exact Time-Site-RP
 *   `RP-S_ref` 4D RG Bridge Kernel (SU(2) vs KT-1 U(1) vs KT-2 TRUE O(2))!
 *
 *   7-Coupling `RP-S_ref` Action (negative log density, pi(U) prop exp(-S_RP(U))):
 *     S_RP = c[0] * sum_{p in s} y_p + c[1] * sum_{p in t} y_p
 *          + c[2] * sum_{G1}  D_{p,i}^bot
 *          + c[3] * sum_{G2a} 0.5*(D_{p,i}^bot + D_{p,i}^top)   [top/bot symmetrized!]
 *          + c[4] * sum_{G3}  D_{p,i}^bot
 *          + c[5] * sum_{G4}  D_{p,0}^bot
 *          + c[6] * sum_{G5}  0.5*(D_{p,i}^bot + D_{p,i}^top)   [top/bot symmetrized!]
 *     with c_{2b} === 0 identically -> EXACT time-site RP (T_1 = T_1^*, T_1^2 >= 0)!
 *
 *   15-Column Exact Haar-IBP Schwinger-Dyson Basis:
 *     0..6 : [y_s, y_t, D_G1, D_G2a, D_G3, D_G4, D_G5]  (exact RP-S_ref!)
 *     7    : D_G2b (OOB time-site-RP-breaking test!)
 *     8..9 : adj_sp, adj_tm
 *    10..11: rect_sp, rect_tm
 *    12..13: Lbent, chair
 *    14    : nl_d1 (centered perpendicular d=1 2-plaq product)
 *
 * STRICTLY INSIDE /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp/
 * Compile:
 *   cc -O3 -march=native -shared -fPIC -Wall -Wextra -Werror \
 *      -o _wave65_rp_sref_kernel.so _wave65_rp_sref_kernel.c -lm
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
static inline uint64_t rotl64(const uint64_t x, int k) { return (x << k) | (x >> (64 - k)); }
static inline uint64_t splitmix64(uint64_t *x) {
    uint64_t z = (*x += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}
static void rng_seed(rng_t *rng, uint64_t seed) {
    uint64_t x = seed;
    for (int i = 0; i < 4; i++) rng->s[i] = splitmix64(&x);
}
static inline uint64_t rng_next(rng_t *rng) {
    const uint64_t res = rotl64(rng->s[1] * 5ULL, 7) * 9ULL;
    const uint64_t t = rng->s[1] << 17;
    rng->s[2] ^= rng->s[0]; rng->s[3] ^= rng->s[1];
    rng->s[1] ^= rng->s[2]; rng->s[0] ^= rng->s[3];
    rng->s[2] ^= t; rng->s[3] = rotl64(rng->s[3], 45);
    return res;
}
static inline double rng_uniform(rng_t *rng) { return (double)(rng_next(rng) >> 11) * (1.0 / 9007199254740992.0); }
static inline double rng_u01_open(rng_t *rng) { double u = rng_uniform(rng); return (u < 1e-16) ? 1e-16 : u; }

static double bessel_i0_scaled(double x) {
    if (x < 0.0) x = -x;
    if (x < 12.0) {
        double term = 1.0, sum = 1.0, halfx2 = 0.25 * x * x;
        for (int k = 1; k < 60; k++) {
            term *= halfx2 / ((double)k * (double)k);
            sum += term;
            if (term < 1e-16 * sum) break;
        }
        return sum * exp(-x);
    }
    double inv = 1.0 / x;
    double poly = 1.0 + 0.125*inv + 0.0703125*inv*inv + 0.0732421875*inv*inv*inv;
    return poly / sqrt(2.0 * M_PI * x);
}
static inline double wrap_pi(double x) {
    while (x > M_PI) x -= 2.0 * M_PI;
    while (x <= -M_PI) x += 2.0 * M_PI;
    return x;
}
static double sample_vonmises(rng_t *rng, double kappa) {
    if (kappa < 1e-10) return (2.0 * rng_uniform(rng) - 1.0) * M_PI;
    double tau = 1.0 + sqrt(1.0 + 4.0 * kappa * kappa);
    double rho = (tau - sqrt(2.0 * tau)) / (2.0 * kappa);
    double r = (1.0 + rho * rho) / (2.0 * rho);
    for (;;) {
        double u1 = rng_uniform(rng), u2 = rng_uniform(rng), u3 = rng_uniform(rng);
        double z = cos(M_PI * u1), f = (1.0 + r * z) / (r + z), c = kappa * (r - f);
        if (u2 < c * (2.0 - c) || log(c / fmax(u2, 1e-300)) + 1.0 - c >= 0.0) {
            if (f > 1.0) f = 1.0; if (f < -1.0) f = -1.0;
            double th = acos(f);
            return (u3 < 0.5) ? th : -th;
        }
    }
}

/* ==================== Group Algebra: 0=SU(2), 1=U(1), 2=TRUE O(2) ==================== */
typedef struct { double w, x, y, z; } G4;
static inline G4 g_id(void) { return (G4){1.0, 0.0, 0.0, 0.0}; }
static inline G4 g_mul(int grp, G4 a, G4 b) {
    if (grp == 0) {
        return (G4){
            a.w*b.w - a.x*b.x - a.y*b.y - a.z*b.z,
            a.w*b.x + a.x*b.w + a.y*b.z - a.z*b.y,
            a.w*b.y - a.x*b.z + a.y*b.w + a.z*b.x,
            a.w*b.z + a.x*b.y - a.y*b.x + a.z*b.w
        };
    } else if (grp == 1) {
        return (G4){a.w*b.w - a.x*b.x, a.w*b.x + a.x*b.w, 0.0, 0.0};
    } else {
        return (G4){
            a.w*b.w - a.x*b.x + a.y*b.y + a.z*b.z,
            a.w*b.x + a.x*b.w + a.y*b.z - a.z*b.y,
            a.w*b.y + a.x*b.z + a.y*b.w - a.z*b.x,
            a.w*b.z - a.x*b.y + a.y*b.x + a.z*b.w
        };
    }
}
static inline G4 g_inv(int grp, G4 a) {
    if (grp == 0) return (G4){a.w, -a.x, -a.y, -a.z};
    if (grp == 1) return (G4){a.w, -a.x, 0.0, 0.0};
    return (G4){a.w, -a.x, a.y, a.z};
}
static inline G4 g_norm(int grp, G4 a) {
    if (grp == 0) {
        double n = sqrt(a.w*a.w + a.x*a.x + a.y*a.y + a.z*a.z);
        if (n > 0.0) { double inv = 1.0/n; return (G4){a.w*inv, a.x*inv, a.y*inv, a.z*inv}; }
        return g_id();
    } else if (grp == 1) {
        double n = hypot(a.w, a.x);
        return (n > 0.0) ? (G4){a.w/n, a.x/n, 0.0, 0.0} : g_id();
    } else {
        double n0 = hypot(a.w, a.x), n1 = hypot(a.y, a.z);
        if (n0 >= n1) return (n0 > 0.0) ? (G4){a.w/n0, a.x/n0, 0.0, 0.0} : g_id();
        return (G4){0.0, 0.0, a.y/n1, a.z/n1};
    }
}
static inline G4 g_sample_haar(int grp, rng_t *rng) {
    if (grp == 0) {
        for (;;) {
            double u1=2.0*rng_uniform(rng)-1.0, u2=2.0*rng_uniform(rng)-1.0;
            double s1=u1*u1+u2*u2; if (s1>=1.0 || s1<1e-30) continue;
            double u3=2.0*rng_uniform(rng)-1.0, u4=2.0*rng_uniform(rng)-1.0;
            double s2=u3*u3+u4*u4; if (s2>=1.0 || s2<1e-30) continue;
            double fac=sqrt((1.0-s1)/s2);
            return (G4){u1, u2, u3*fac, u4*fac};
        }
    }
    double th = (2.0*rng_uniform(rng) - 1.0) * M_PI;
    if (grp == 1) return (G4){cos(th), sin(th), 0.0, 0.0};
    return (rng_uniform(rng) < 0.5) ? (G4){cos(th), sin(th), 0.0, 0.0} : (G4){0.0, 0.0, cos(th), sin(th)};
}
static G4 g_sample_hb(int grp, rng_t *rng, G4 K) {
    if (grp == 0) {
        double r = sqrt(K.w*K.w + K.x*K.x + K.y*K.y + K.z*K.z);
        if (r < 1e-12) return g_sample_haar(0, rng);
        G4 Khat = {K.w/r, K.x/r, K.y/r, K.z/r};
        double x0;
        if (r >= 0.8) {
            double lam;
            for (;;) {
                double r1=rng_u01_open(rng), r2=rng_u01_open(rng), r3=rng_u01_open(rng), r4=rng_uniform(rng);
                double c2 = cos(2.0*M_PI*r2);
                lam = -(log(r1) + c2*c2*log(r3)) / (2.0*r);
                if (lam > 1.0) continue;
                if (r4*r4 <= 1.0 - lam) break;
            }
            x0 = 1.0 - 2.0*lam;
        } else {
            double em2r = exp(-2.0*r);
            for (;;) {
                double u1=rng_uniform(rng), u2=rng_uniform(rng);
                x0 = 1.0 + log(1.0 - u1*(1.0 - em2r)) / r;
                if (x0 < -1.0) x0 = -1.0; if (x0 > 1.0) x0 = 1.0;
                if (u2*u2 <= 1.0 - x0*x0) break;
            }
        }
        double rad = sqrt(fmax(0.0, 1.0 - x0*x0));
        double phi = 2.0*M_PI*rng_uniform(rng), cz = 2.0*rng_uniform(rng)-1.0, sz = sqrt(fmax(0.0, 1.0-cz*cz));
        G4 V = {x0, rad*sz*cos(phi), rad*sz*sin(phi), rad*cz};
        return g_norm(0, g_mul(0, V, Khat));
    } else if (grp == 1) {
        double r = hypot(K.w, K.x), th0 = (r > 1e-14) ? atan2(K.x, K.w) : 0.0;
        double th = wrap_pi(th0 + sample_vonmises(rng, r));
        return (G4){cos(th), sin(th), 0.0, 0.0};
    } else {
        double r0 = hypot(K.w, K.x), r1 = hypot(K.y, K.z);
        double w0 = bessel_i0_scaled(r0)*exp(r0 - fmax(r0,r1));
        double w1 = bessel_i0_scaled(r1)*exp(r1 - fmax(r0,r1));
        if (rng_uniform(rng) < w0 / (w0 + w1)) {
            double th = wrap_pi(((r0 > 1e-14) ? atan2(K.x, K.w) : 0.0) + sample_vonmises(rng, r0));
            return (G4){cos(th), sin(th), 0.0, 0.0};
        } else {
            double th = wrap_pi(((r1 > 1e-14) ? atan2(K.z, K.y) : 0.0) + sample_vonmises(rng, r1));
            return (G4){0.0, 0.0, cos(th), sin(th)};
        }
    }
}
static G4 g_propose_rw(int grp, G4 u, double eps, rng_t *rng) {
    if (grp == 0) {
        double a = eps*(2.0*rng_uniform(rng)-1.0);
        double b = eps*(2.0*rng_uniform(rng)-1.0);
        double c = eps*(2.0*rng_uniform(rng)-1.0);
        double nr = sqrt(a*a + b*b + c*c);
        G4 dq = (nr > 1e-14) ? (G4){cos(nr), sin(nr)*a/nr, sin(nr)*b/nr, sin(nr)*c/nr} : g_id();
        return g_norm(0, g_mul(0, dq, u));
    } else if (grp == 1) {
        double dth = eps*(2.0*rng_uniform(rng)-1.0);
        return g_norm(1, g_mul(1, (G4){cos(dth), sin(dth), 0.0, 0.0}, u));
    } else {
        if (rng_uniform(rng) < 0.08) {
            /* Symmetric reflection flip: multiply by F(0) = (0,0,1,0) after random small angle */
            double dth = eps*(2.0*rng_uniform(rng)-1.0);
            G4 fl = {0.0, 0.0, cos(dth), sin(dth)};
            return g_norm(2, g_mul(2, fl, u));
        }
        double dth = eps*(2.0*rng_uniform(rng)-1.0);
        return g_norm(2, g_mul(2, (G4){cos(dth), sin(dth), 0.0, 0.0}, u));
    }
}

/* ==================== 4D Periodic Box & Plane Tables ==================== */
typedef struct { int L, N, E; int *nbr_p; int *nbr_m; } box_t;
static inline int box_site(int L, int t, int x, int y, int z) { return ((t*L + x)*L + y)*L + z; }
static void box_init(box_t *B, int L) {
    B->L = L; B->N = L*L*L*L; B->E = 4*B->N;
    B->nbr_p = (int*)malloc((size_t)B->E * sizeof(int));
    B->nbr_m = (int*)malloc((size_t)B->E * sizeof(int));
    for (int t=0;t<L;t++) for (int x=0;x<L;x++) for (int y=0;y<L;y++) for (int z=0;z<L;z++) {
        int s = box_site(L, t, x, y, z), c[4] = {t,x,y,z};
        for (int d=0;d<4;d++) {
            int cp[4]={t,x,y,z}, cm[4]={t,x,y,z};
            cp[d] = (c[d] + 1) % L; cm[d] = (c[d] + L - 1) % L;
            B->nbr_p[4*s+d] = box_site(L, cp[0], cp[1], cp[2], cp[3]);
            B->nbr_m[4*s+d] = box_site(L, cm[0], cm[1], cm[2], cm[3]);
        }
    }
}
static void box_free(box_t *B) { free(B->nbr_p); free(B->nbr_m); }
static inline int box_shift_vec(const box_t *B, int s, int dt, int dx, int dy, int dz) {
    int L = B->L;
    int z = s % L, y = (s/L) % L, x = (s/(L*L)) % L, t = s/(L*L*L);
    t = (t + dt + 4*L) % L; x = (x + dx + 4*L) % L;
    y = (y + dy + 4*L) % L; z = (z + dz + 4*L) % L;
    return box_site(L, t, x, y, z);
}

static const int PL_AX[6][2] = {{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}};
static const int PL_TR[6][2] = {{2,3},{1,3},{1,2},{0,3},{0,2},{0,1}};

static inline G4 eval_plaq(const box_t *B, int grp, const G4 *U, int s, int pk) {
    int mu = PL_AX[pk][0], nu = PL_AX[pk][1];
    int sm = B->nbr_p[4*s + mu], sn = B->nbr_p[4*s + nu];
    return g_mul(grp, g_mul(grp, U[4*s+mu], U[4*sm+nu]), g_mul(grp, g_inv(grp, U[4*sn+mu]), g_inv(grp, U[4*s+nu])));
}
static void init_pl_cache(const box_t *B, int grp, const G4 *U, G4 *P) {
    for (int s=0; s<B->N; s++)
        for (int pk=0; pk<6; pk++)
            P[s*6 + pk] = eval_plaq(B, grp, U, s, pk);
}

/* ==================== Exact 79-Path sym27_plane Blocking ==================== */
typedef struct { int len; int dirs[3]; int sgns[3]; double weight; } path79_t;
static path79_t SYM79[79];
static int sym79_ready = 0;
static void init_sym79(void) {
    if (sym79_ready) return;
    int idx = 0;
    SYM79[idx++] = (path79_t){0, {0,0,0}, {0,0,0}, 1.0/8.0};
    for (int d=1; d<=3; d++) for (int s=-1; s<=1; s+=2)
        SYM79[idx++] = (path79_t){1, {d,0,0}, {s,0,0}, 1.0/16.0};
    for (int d1=1; d1<=3; d1++) for (int d2=1; d2<=3; d2++) {
        if (d1 == d2) continue;
        for (int s1=-1; s1<=1; s1+=2) for (int s2=-1; s2<=1; s2+=2)
            SYM79[idx++] = (path79_t){2, {d1,d2,0}, {s1,s2,0}, 1.0/64.0};
    }
    static const int perms[6][3] = {{1,2,3},{1,3,2},{2,1,3},{2,3,1},{3,1,2},{3,2,1}};
    for (int p=0; p<6; p++)
        for (int s1=-1; s1<=1; s1+=2) for (int s2=-1; s2<=1; s2+=2) for (int s3=-1; s3<=1; s3+=2)
            SYM79[idx++] = (path79_t){3, {perms[p][0], perms[p][1], perms[p][2]}, {s1,s2,s3}, 1.0/384.0};
    sym79_ready = 1;
}
static inline G4 eval_path_step(const box_t *B, int grp, const G4 *U, int x0, int len, const int *dirs, const int *sgns, int *end_site) {
    G4 acc = g_id(); int cur = x0;
    for (int k=0; k<len; k++) {
        int d = dirs[k];
        if (sgns[k] > 0) { acc = g_mul(grp, acc, U[4*cur + d]); cur = B->nbr_p[4*cur + d]; }
        else { cur = B->nbr_m[4*cur + d]; acc = g_mul(grp, acc, g_inv(grp, U[4*cur + d])); }
    }
    if (end_site) *end_site = cur;
    return acc;
}
static void block_sym27_plane_pin(const box_t *Bf, const box_t *Bc, int grp, double kp_sp, double kp_tm, const G4 *Uf, G4 *Uc, rng_t *rng) {
    init_sym79();
    int Lf = Bf->L, Lc = Bc->L;
    G4 *W_out = (G4*)malloc((size_t)(Bc->N * 79) * sizeof(G4));
    int *End_s = (int*)malloc((size_t)(Bc->N * 79) * sizeof(int));
    for (int t=0; t<Lc; t++) for (int x=0; x<Lc; x++) for (int y=0; y<Lc; y++) for (int z=0; z<Lc; z++) {
        int cs = box_site(Lc, t, x, y, z);
        int x0 = box_site(Lf, 2*t, 2*x, 2*y, 2*z);
        for (int r=0; r<79; r++) {
            int es = x0;
            W_out[cs*79 + r] = eval_path_step(Bf, grp, Uf, x0, SYM79[r].len, SYM79[r].dirs, SYM79[r].sgns, &es);
            End_s[cs*79 + r] = es;
        }
    }
    for (int cs=0; cs<Bc->N; cs++) {
        for (int mu=0; mu<4; mu++) {
            int cs_p = Bc->nbr_p[4*cs + mu];
            G4 M = {0,0,0,0}, straight = g_id();
            for (int r=0; r<79; r++) {
                int s1 = End_s[cs*79 + r], s2 = Bf->nbr_p[4*s1 + mu];
                G4 mid = g_mul(grp, Uf[4*s1 + mu], Uf[4*s2 + mu]);
                G4 path = g_mul(grp, g_mul(grp, W_out[cs*79 + r], mid), g_inv(grp, W_out[cs_p*79 + r]));
                if (r == 0) straight = path;
                double w = SYM79[r].weight;
                M.w += w*path.w; M.x += w*path.x; M.y += w*path.y; M.z += w*path.z;
            }
            double nrm = (grp == 0) ? sqrt(M.w*M.w+M.x*M.x+M.y*M.y+M.z*M.z)
                                    : ((grp == 2) ? fmax(hypot(M.w,M.x), hypot(M.y,M.z)) : hypot(M.w,M.x));
            G4 B_det = (nrm > 1e-12) ? g_norm(grp, M) : straight;
            double kp = (mu == 0) ? kp_tm : kp_sp;
            G4 K = {kp*B_det.w, kp*B_det.x, kp*B_det.y, kp*B_det.z};
            Uc[4*cs + mu] = g_sample_hb(grp, rng, K);
        }
    }
    free(W_out); free(End_s);
}

/* ==================== Exact RP-S_ref Term Definitions & Link Stencils ==================== */
/* Group mapping for (pk, shift_i):
 *   c[0]=bs (spatial plaq), c[1]=bt (temporal plaq),
 *   c[2]=G1 (sp, in-plane), c[3]=G2a (tm, spatial in-plane, sym),
 *   c[4]=G3 (sp, perp sp),  c[5]=G4 (sp, time shift 0),
 *   c[6]=G5 (tm, perp sp, sym).
 *   G2b (tm, time shift 0) has col=7 (OOB test only, strictly 0 in RP-S_ref!).
 */
static int d_term_col(int pk, int i) {
    int mu = PL_AX[pk][0], nu = PL_AX[pk][1];
    if (mu != 0) {
        if (i == mu || i == nu) return 2; /* G1 */
        if (i == 0) return 5;             /* G4 */
        return 4;                         /* G3 */
    } else {
        if (i == 0) return 7;             /* G2b (OOB only!) */
        if (i == nu) return 3;            /* G2a */
        return 6;                         /* G5 */
    }
}

/* Evaluate D_{p,i}^{bot/top}(s) using live plaquette cache P (only 3-5 group multiplies!) */
static inline double eval_D_cached(const box_t *B, int grp, const G4 *U, const G4 *P, int s, int pk, int i, int is_top) {
    int si = B->nbr_p[4*s + i];
    if (!is_top) {
        G4 Pp = P[s*6 + pk], Ppi = P[si*6 + pk], Ui = U[4*s + i];
        G4 W = g_mul(grp, g_mul(grp, Pp, Ui), g_mul(grp, g_inv(grp, Ppi), g_inv(grp, Ui)));
        return 1.0 - W.w;
    } else {
        int st = B->nbr_p[4*s + 0];
        G4 U0  = U[4*s  + 0], U0i = U[4*si + 0], Uit = U[4*st + i];
        G4 Pt  = g_mul(grp, g_mul(grp, g_inv(grp, U0),  P[s*6  + pk]), U0);
        G4 Pti = g_mul(grp, g_mul(grp, g_inv(grp, U0i), P[si*6 + pk]), U0i);
        G4 W   = g_mul(grp, g_mul(grp, Pt, Uit), g_mul(grp, g_inv(grp, Pti), g_inv(grp, Uit)));
        return 1.0 - W.w;
    }
}

/* Trace exact closed-walk edges (up to length 10) for D_{p,i}^{bot/top}(s) on arbitrary box B!
 * Note: For is_top=1, P_top(s) = U_0(s)^-1 P_{0,nu}(s) U_0(s) = U_nu(s+0) U_0(s+nu)^-1 U_nu(s)^-1 U_0(s)
 *       which is ALREADY an exact 4-link plaquette starting at (s+0)! So W_top is ALSO a 10-link walk!
 */
static int trace_D_walk(const box_t *B, int s, int pk, int i, int is_top, int edges[12], int sgns[12]) {
    int mu = PL_AX[pk][0], nu = PL_AX[pk][1];
    int n = 0;
    if (!is_top) {
        int sm = B->nbr_p[4*s + mu], sn = B->nbr_p[4*s + nu];
        /* P(s): +mu(s), +nu(sm), -mu(sn), -nu(s) */
        edges[n]=4*s+mu;  sgns[n]=+1; n++;
        edges[n]=4*sm+nu; sgns[n]=+1; n++;
        edges[n]=4*sn+mu; sgns[n]=-1; n++;
        edges[n]=4*s+nu;  sgns[n]=-1; n++;
        /* +i(s) */
        edges[n]=4*s+i;   sgns[n]=+1; n++;
        /* P(s+i)^-1: +nu(si), +mu(sin), -nu(sim), -mu(si) */
        int si = B->nbr_p[4*s + i];
        int sim = B->nbr_p[4*si + mu], sin = B->nbr_p[4*si + nu];
        edges[n]=4*si+nu;  sgns[n]=+1; n++;
        edges[n]=4*sin+mu; sgns[n]=+1; n++;
        edges[n]=4*sim+nu; sgns[n]=-1; n++;
        edges[n]=4*si+mu;  sgns[n]=-1; n++;
        /* -i(s) */
        edges[n]=4*s+i;   sgns[n]=-1; n++;
    } else {
        /* Temporal pk=(0, nu), base at top corner st = s+0!
         * P_top(s) = +nu(st), -0(sn), -nu(s), +0(s)  [exact check: U_0(s)^-1 (U_0(s) U_nu(st) U_0(sn)^-1 U_nu(s)^-1) U_0(s)!] */
        int st = B->nbr_p[4*s + 0], sn = B->nbr_p[4*s + nu];
        edges[n]=4*st+nu; sgns[n]=+1; n++;
        edges[n]=4*sn+0;  sgns[n]=-1; n++;
        edges[n]=4*s+nu;  sgns[n]=-1; n++;
        edges[n]=4*s+0;   sgns[n]=+1; n++;
        /* +i(st) */
        edges[n]=4*st+i;  sgns[n]=+1; n++;
        /* P_top(s+i)^-1: -0(si), +nu(si), +0(sin), -nu(sit) */
        int si = B->nbr_p[4*s + i];
        int sit = B->nbr_p[4*si + 0], sin = B->nbr_p[4*si + nu];
        edges[n]=4*si+0;   sgns[n]=-1; n++;
        edges[n]=4*si+nu;  sgns[n]=+1; n++;
        edges[n]=4*sin+0;  sgns[n]=+1; n++;
        edges[n]=4*sit+nu; sgns[n]=-1; n++;
        /* -i(st) */
        edges[n]=4*st+i;  sgns[n]=-1; n++;
    }
    return n;
}

/* Precomputed unique-term stencil touching link (0,0,0,0, mu) for fast O(1) Metropolis updates */
typedef struct { int dt, dx, dy, dz, pk, i, is_top, col; double wt; } d_sten_t;
static d_sten_t TOUCH_D[4][128];
static int N_TOUCH_D[4] = {0};
static int stencil_ready = 0;

static void build_link_d_stencil(void) {
    if (stencil_ready) return;
    box_t B; box_init(&B, 6); /* L=6 >= 5 guarantees zero wrap ambiguity for offsets in [-2..+2]^4 */
    int s0 = box_site(6, 2, 2, 2, 2);
    for (int mu = 0; mu < 4; mu++) {
        int e0 = 4*s0 + mu;
        int cnt = 0;
        for (int dt=-2; dt<=2; dt++) for (int dx=-2; dx<=2; dx++)
         for (int dy=-2; dy<=2; dy++) for (int dz=-2; dz<=2; dz++) {
            int s = box_site(6, 2+dt, 2+dx, 2+dy, 2+dz);
            for (int pk=0; pk<6; pk++) {
                for (int i=0; i<4; i++) {
                    int col = d_term_col(pk, i);
                    if (col == 7) continue; /* G2b === 0 identically in RP-S_ref! */
                    int sym = (col == 3 || col == 6);
                    int n_tb = sym ? 2 : 1;
                    double wt = sym ? 0.5 : 1.0;
                    for (int tb=0; tb<n_tb; tb++) {
                        int ed[12], sg[12];
                        int m = trace_D_walk(&B, s, pk, i, tb, ed, sg);
                        int hit = 0;
                        for (int k=0; k<m; k++) if (ed[k] == e0) { hit = 1; break; }
                        if (hit) {
                            TOUCH_D[mu][cnt++] = (d_sten_t){dt, dx, dy, dz, pk, i, tb, col, wt};
                        }
                    }
                }
            }
        }
        N_TOUCH_D[mu] = cnt;
    }
    box_free(&B);
    stencil_ready = 1;
}

/* Full-lattice RP-S_ref action evaluation (+ optional exact half-split for time-site RP check!) */
static double eval_rp_sref_total(
    const box_t *B, int grp, const double c7[7], const G4 *U, int sym_tb,
    double *S_pos_out, double *S_neg_out, double *ys_out, double *yt_out
) {
    int L = B->L, half = L / 2;
    G4 *P = (G4*)malloc((size_t)(6 * B->N) * sizeof(G4));
    init_pl_cache(B, grp, U, P);
    double Stot = 0.0, Spos = 0.0, Sneg = 0.0, ys = 0.0, yt = 0.0;

    for (int t=0; t<L; t++) {
        double wsp = (t == 0 || t == half) ? 0.5 : ((t < half) ? 1.0 : 0.0);
        double wsn = 1.0 - wsp;
        double wtp = (t < half) ? 1.0 : 0.0;
        double wtn = 1.0 - wtp;
        for (int x=0; x<L; x++) for (int y=0; y<L; y++) for (int z=0; z<L; z++) {
            int s = box_site(L, t, x, y, z);
            for (int pk=0; pk<6; pk++) {
                double yp = 1.0 - P[s*6 + pk].w;
                if (pk < 3) {
                    yt += yp; Stot += c7[1]*yp; Spos += c7[1]*yp*wtp; Sneg += c7[1]*yp*wtn;
                } else {
                    ys += yp; Stot += c7[0]*yp; Spos += c7[0]*yp*wsp; Sneg += c7[0]*yp*wsn;
                }
                for (int i=0; i<4; i++) {
                    int col = d_term_col(pk, i);
                    if (col == 7) continue;
                    double cf = c7[col];
                    if (fabs(cf) < 1e-15) continue;
                    double dv;
                    if ((col == 3 || col == 6) && sym_tb) {
                        dv = 0.5 * (eval_D_cached(B, grp, U, P, s, pk, i, 0)
                                  + eval_D_cached(B, grp, U, P, s, pk, i, 1));
                    } else {
                        dv = eval_D_cached(B, grp, U, P, s, pk, i, 0);
                    }
                    Stot += cf * dv;
                    if (pk < 3 || col == 5) { Spos += cf*dv*wtp; Sneg += cf*dv*wtn; }
                    else                    { Spos += cf*dv*wsp; Sneg += cf*dv*wsn; }
                }
            }
        }
    }
    free(P);
    if (S_pos_out) *S_pos_out = Spos;
    if (S_neg_out) *S_neg_out = Sneg;
    if (ys_out) *ys_out = ys;
    if (yt_out) *yt_out = yt;
    return Stot;
}

/* Local energy of all RP-S_ref terms touching link (s, mu) using live P cache */
static inline double eval_local_rp_sref(
    const box_t *B, int grp, const double c7[7], const G4 *U, const G4 *P,
    int s, int mu, int pl_sites[6], int pl_pks[6], int use_D
) {
    double E = 0.0;
    for (int a=0; a<6; a++) {
        int pk = pl_pks[a];
        double cf = (pk < 3) ? c7[1] : c7[0];
        E += cf * (1.0 - P[pl_sites[a]*6 + pk].w);
    }
    if (use_D) {
        int cnt = N_TOUCH_D[mu];
        const d_sten_t *st = TOUCH_D[mu];
        for (int k=0; k<cnt; k++) {
            double cf = c7[st[k].col];
            if (fabs(cf) < 1e-15) continue;
            int sd = box_shift_vec(B, s, st[k].dt, st[k].dx, st[k].dy, st[k].dz);
            E += cf * st[k].wt * eval_D_cached(B, grp, U, P, sd, st[k].pk, st[k].i, st[k].is_top);
        }
    }
    return E;
}

/* Exact multi-hit RW-Metropolis sweep of pi(U) prop exp(-S_RP(U)) with live O(1) plaquette cache! */
static double sweep_rp_sref_box(
    const box_t *B, int grp, const double c7[7], G4 *U, G4 *P, double eps, int n_hit, rng_t *rng
) {
    build_link_d_stencil();
    int use_D = 0;
    for (int k=2; k<7; k++) if (fabs(c7[k]) > 1e-14) use_D = 1;
    double acc = 0.0; int tot = 0;

    for (int s=0; s<B->N; s++) {
        for (int mu=0; mu<4; mu++) {
            int pl_sites[6], pl_pks[6], np = 0;
            for (int nu=0; nu<4; nu++) {
                if (nu == mu) continue;
                int lo = (mu < nu) ? mu : nu, hi = (mu < nu) ? nu : mu;
                int pk = (lo == 0) ? (hi - 1) : ((lo == 1) ? ((hi == 2) ? 3 : 4) : 5);
                pl_sites[np] = s; pl_pks[np] = pk; np++;
                pl_sites[np] = B->nbr_m[4*s + nu]; pl_pks[np] = pk; np++;
            }
            double E_cur = eval_local_rp_sref(B, grp, c7, U, P, s, mu, pl_sites, pl_pks, use_D);
            for (int h=0; h<n_hit; h++) {
                G4 u_old = U[4*s + mu];
                G4 old_pl[6];
                for (int a=0; a<6; a++) old_pl[a] = P[pl_sites[a]*6 + pl_pks[a]];

                G4 u_new = g_propose_rw(grp, u_old, eps, rng);
                U[4*s + mu] = u_new;
                for (int a=0; a<6; a++) P[pl_sites[a]*6 + pl_pks[a]] = eval_plaq(B, grp, U, pl_sites[a], pl_pks[a]);
                double E_new = eval_local_rp_sref(B, grp, c7, U, P, s, mu, pl_sites, pl_pks, use_D);
                double dS = E_new - E_cur; /* pi prop exp(-S), so accept if dS <= 0 or u < exp(-dS) */
                tot++;
                if (dS <= 0.0 || rng_uniform(rng) < exp(-dS)) {
                    E_cur = E_new;
                    acc += 1.0;
                } else {
                    U[4*s + mu] = u_old;
                    for (int a=0; a<6; a++) P[pl_sites[a]*6 + pl_pks[a]] = old_pl[a];
                }
            }
        }
    }
    return acc / (double)tot;
}

/* Standard pure Wilson heatbath + over-relaxation sweep (for fast exact k=0 Wilson thermalization!) */
static void sweep_wilson_hb(const box_t *B, int grp, double b, G4 *U, rng_t *rng, int do_or) {
    for (int s=0; s<B->N; s++) {
        for (int mu=0; mu<4; mu++) {
            int sp = B->nbr_p[4*s + mu], idx = 4*s + mu;
            G4 K = {0,0,0,0};
            for (int nu=0; nu<4; nu++) {
                if (nu == mu) continue;
                int snu = B->nbr_p[4*s + nu];
                G4 sf = g_mul(grp, g_mul(grp, U[4*s+nu], U[4*snu+mu]), g_inv(grp, U[4*sp+nu]));
                int sm = B->nbr_m[4*s + nu], spm = B->nbr_m[4*sp + nu];
                G4 sb = g_mul(grp, g_mul(grp, g_inv(grp, U[4*sm+nu]), U[4*sm+mu]), U[4*spm+nu]);
                K.w += sf.w + sb.w; K.x += sf.x + sb.x; K.y += sf.y + sb.y; K.z += sf.z + sb.z;
            }
            if (do_or && (grp == 0 || grp == 1)) {
                double r = (grp == 0) ? sqrt(K.w*K.w+K.x*K.x+K.y*K.y+K.z*K.z) : hypot(K.w, K.x);
                if (r > 1e-12) {
                    G4 Kh = {K.w/r, K.x/r, K.y/r, K.z/r};
                    U[idx] = g_norm(grp, g_mul(grp, g_mul(grp, Kh, g_inv(grp, U[idx])), Kh));
                }
            } else {
                K.w *= b; K.x *= b; K.y *= b; K.z *= b;
                U[idx] = g_sample_hb(grp, rng, K);
            }
        }
    }
}

/* ==================== Exact General Closed-Walk SD15 Accumulator ==================== */
static const G4 T_GEN[3] = {
    {0.0, 1.0, 0.0, 0.0},
    {0.0, 0.0, 1.0, 0.0},
    {0.0, 0.0, 0.0, 1.0}
};

/* Accumulate exact Lie gradient & Laplacian of `scale * (1 - tau(W))` = `-scale * tau(W)` for ANY closed walk! */
static void accum_walk_sd(
    int grp, const G4 *U, int m, const int *edges, const int *sgns,
    double scale, int col, int n_gen, int E, double *grad_buf, double *lap_buf
) {
    G4 g[12], L[13], R[13];
    L[0] = g_id();
    for (int k=0; k<m; k++) {
        g[k] = (sgns[k] > 0) ? U[edges[k]] : g_inv(grp, U[edges[k]]);
        L[k+1] = g_mul(grp, L[k], g[k]);
    }
    R[m] = g_id();
    for (int k=m-1; k>=0; k--) R[k] = g_mul(grp, g[k], R[k+1]);
    G4 W = L[m];

    /* First derivative + diagonal Laplacian (note: d/de [scale*(1 - tau(W))] = -scale * d/de tau(W)!) */
    double c_neg = -scale;
    double *gcol = grad_buf + (size_t)col * (size_t)(E * n_gen);
    for (int k=0; k<m; k++) {
        G4 Mk = (sgns[k] > 0) ? g_mul(grp, g_mul(grp, g[k], R[k+1]), L[k])
                              : g_mul(grp, g_mul(grp, R[k+1], L[k]), g[k]);
        double coeff = c_neg * (double)sgns[k];
        int base = edges[k] * n_gen;
        if (grp == 0) {
            gcol[base + 0] += coeff * (-Mk.x);
            gcol[base + 1] += coeff * (-Mk.y);
            gcol[base + 2] += coeff * (-Mk.z);
        } else {
            gcol[base + 0] += coeff * (-Mk.x);
        }
        lap_buf[col] += c_neg * (-(double)n_gen * W.w);
    }

    /* Exact cross-derivative Laplacian for any repeated link (k1 < k2 with edges[k1] == edges[k2])! */
    for (int k1=0; k1<m; k1++) {
        for (int k2=k1+1; k2<m; k2++) {
            if (edges[k1] != edges[k2]) continue;
            G4 mid = g_id();
            for (int j=k1+1; j<k2; j++) mid = g_mul(grp, mid, g[j]);
            double s_prod = 2.0 * c_neg * (double)(sgns[k1] * sgns[k2]);
            double sum_a = 0.0;
            for (int a=0; a<n_gen; a++) {
                G4 Ta = T_GEN[a];
                G4 A1 = (sgns[k1] > 0) ? g_mul(grp, Ta, g[k1]) : g_mul(grp, g[k1], Ta);
                G4 A2 = (sgns[k2] > 0) ? g_mul(grp, Ta, g[k2]) : g_mul(grp, g[k2], Ta);
                G4 Wc = g_mul(grp, g_mul(grp, g_mul(grp, L[k1], A1), mid), g_mul(grp, A2, R[k2+1]));
                sum_a += Wc.w;
            }
            lap_buf[col] += s_prod * sum_a;
        }
    }
}

/* Compute full grad_buf[15][E*n_gen] and lap_buf[15] for ALL 15 columns on box B */
static void compute_sd15_fields(
    const box_t *B, int grp, const G4 *U, double tb_sp, double tb_tm,
    double *grad_buf, double *lap_buf
) {
    int n_gen = (grp == 0) ? 3 : 1;
    int E = B->E, N = B->N;
    memset(grad_buf, 0, (size_t)(15 * E * n_gen) * sizeof(double));
    memset(lap_buf,  0, 15 * sizeof(double));

    double *Y_pl = (double*)malloc((size_t)(6 * N) * sizeof(double));
    double *P_w  = (double*)malloc((size_t)(6 * N) * sizeof(double));
    int    *P_rot= (int*)   malloc((size_t)(6 * N) * sizeof(int));

    /* Precompute plaquette defects y_p = 1 - tau_p */
    for (int s=0; s<N; s++) for (int pk=0; pk<6; pk++) {
        G4 P = eval_plaq(B, grp, U, s, pk);
        P_w[s*6 + pk] = P.w;
        Y_pl[s*6 + pk] = 1.0 - P.w;
        P_rot[s*6 + pk] = (grp == 2 && (P.y*P.y + P.z*P.z > 0.5)) ? 0 : 1;
    }

    double yb_sp = 1.0 - tb_sp, yb_tm = 1.0 - tb_tm;

    for (int s=0; s<N; s++) {
        /* 1. Plaquettes (cols 0,1), Adjoint (cols 8,9), nl_d1 (col 14), and all D_{p,i} (cols 2..7) */
        for (int pk=0; pk<6; pk++) {
            int mu = PL_AX[pk][0], nu = PL_AX[pk][1];
            int sm = B->nbr_p[4*s + mu], sn = B->nbr_p[4*s + nu];
            int ed4[4] = {4*s+mu, 4*sm+nu, 4*sn+mu, 4*s+nu};
            int sg4[4] = {+1, +1, -1, -1};
            int col_p = (pk < 3) ? 1 : 0;
            accum_walk_sd(grp, U, 4, ed4, sg4, 1.0, col_p, n_gen, E, grad_buf, lap_buf);

            /* Adjoint cols 8 (sp), 9 (tm): f(tau) = 1 - chi_adj(P) */
            int col_adj = (pk < 3) ? 9 : 8;
            if (P_rot[s*6 + pk]) {
                double tau = P_w[s*6 + pk];
                double fp = (grp == 0) ? (-8.0/3.0 * tau) : (-4.0 * tau);
                /* grad(f(tau)) = fp * grad(tau) = (-fp) * grad(1 - tau) */
                /* Accumulate gradient directly using exact plaquette derivative! */
                double *gadj = grad_buf + (size_t)col_adj * (size_t)(E * n_gen);
                G4 g4[4], L4[5], R4[5];
                L4[0] = g_id();
                for (int k=0;k<4;k++) { g4[k]=(sg4[k]>0)?U[ed4[k]]:g_inv(grp,U[ed4[k]]); L4[k+1]=g_mul(grp,L4[k],g4[k]); }
                R4[4] = g_id();
                for (int k=3;k>=0;k--) R4[k]=g_mul(grp,g4[k],R4[k+1]);
                for (int k=0;k<4;k++) {
                    G4 Mk = (sg4[k]>0) ? g_mul(grp,g_mul(grp,g4[k],R4[k+1]),L4[k]) : g_mul(grp,g_mul(grp,R4[k+1],L4[k]),g4[k]);
                    double cf = fp * (double)sg4[k];
                    int base = ed4[k] * n_gen;
                    if (grp == 0) {
                        gadj[base+0] += cf*(-Mk.x); gadj[base+1] += cf*(-Mk.y); gadj[base+2] += cf*(-Mk.z);
                    } else {
                        gadj[base+0] += cf*(-Mk.x);
                    }
                    double lap_link = (grp == 0) ? (8.0 * (4.0*tau*tau - 1.0) / 3.0) : (4.0 * (2.0*tau*tau - 1.0));
                    lap_buf[col_adj] += lap_link;
                }
            }

            /* nl_d1 (col 14): 0.5 * sum_{q ~ p} (y_p - yb)(y_q - yb) -> each link in p sees sum_{q ~ p}(y_q - yb) * grad(y_p) */
            double yb = (pk < 3) ? yb_tm : yb_sp;
            int r1 = PL_TR[pk][0], r2 = PL_TR[pk][1];
            double s_nbr = (Y_pl[B->nbr_p[4*s+r1]*6 + pk] - yb)
                         + (Y_pl[B->nbr_m[4*s+r1]*6 + pk] - yb)
                         + (Y_pl[B->nbr_p[4*s+r2]*6 + pk] - yb)
                         + (Y_pl[B->nbr_m[4*s+r2]*6 + pk] - yb);
            accum_walk_sd(grp, U, 4, ed4, sg4, s_nbr, 14, n_gen, E, grad_buf, lap_buf);

            /* All D_{p,i} terms (cols 2..7) */
            for (int i=0; i<4; i++) {
                int col_d = d_term_col(pk, i);
                int ed10[12], sg10[12];
                if (col_d == 3 || col_d == 6) {
                    int m0 = trace_D_walk(B, s, pk, i, 0, ed10, sg10);
                    accum_walk_sd(grp, U, m0, ed10, sg10, 0.5, col_d, n_gen, E, grad_buf, lap_buf);
                    int m1 = trace_D_walk(B, s, pk, i, 1, ed10, sg10);
                    accum_walk_sd(grp, U, m1, ed10, sg10, 0.5, col_d, n_gen, E, grad_buf, lap_buf);
                } else {
                    int m0 = trace_D_walk(B, s, pk, i, 0, ed10, sg10);
                    accum_walk_sd(grp, U, m0, ed10, sg10, 1.0, col_d, n_gen, E, grad_buf, lap_buf);
                }
            }

            /* 2x1 Rectangles (cols 10=sp, 11=tm): 2 orientations per plane */
            int col_r = (pk < 3) ? 11 : 10;
            /* 2 along mu, 1 along nu */
            int sm2 = B->nbr_p[4*sm + mu], snm = B->nbr_p[4*sn + mu];
            int er1[6] = {4*s+mu, 4*sm+mu, 4*sm2+nu, 4*snm+mu, 4*sn+mu, 4*s+nu};
            int sr1[6] = {+1, +1, +1, -1, -1, -1};
            accum_walk_sd(grp, U, 6, er1, sr1, 1.0, col_r, n_gen, E, grad_buf, lap_buf);
            /* 1 along mu, 2 along nu */
            int sn2 = B->nbr_p[4*sn + nu], smn = B->nbr_p[4*sm + nu];
            int er2[6] = {4*s+mu, 4*sm+nu, 4*smn+nu, 4*sn2+mu, 4*sn+nu, 4*s+nu};
            int sr2[6] = {+1, +1, +1, -1, -1, -1};
            accum_walk_sd(grp, U, 6, er2, sr2, 1.0, col_r, n_gen, E, grad_buf, lap_buf);
        }

        /* 2. L-bent 6-cycles (col 12): for each edge (s, mu) and unordered pair nu1 < nu2 != mu, 4 sign combos */
        for (int mu=0; mu<4; mu++) {
            int sm = B->nbr_p[4*s + mu];
            for (int nu1=0; nu1<4; nu1++) {
                if (nu1 == mu) continue;
                for (int nu2=nu1+1; nu2<4; nu2++) {
                    if (nu2 == mu) continue;
                    for (int s1=-1; s1<=1; s1+=2) for (int s2=-1; s2<=1; s2+=2) {
                        /* Walk: +s1*nu1 from s -> +mu -> -s1*nu1 -> +s2*nu2 -> -mu -> -s2*nu2 */
                        int cur = s, el[6], sl[6], ds[6]={nu1,mu,nu1,nu2,mu,nu2}, ss[6]={s1,+1,-s1,s2,-1,-s2};
                        (void)sm;
                        for (int k=0; k<6; k++) {
                            if (ss[k] > 0) { el[k] = 4*cur + ds[k]; sl[k] = +1; cur = B->nbr_p[4*cur + ds[k]]; }
                            else           { cur = B->nbr_m[4*cur + ds[k]]; el[k] = 4*cur + ds[k]; sl[k] = -1; }
                        }
                        accum_walk_sd(grp, U, 6, el, sl, 1.0, 12, n_gen, E, grad_buf, lap_buf);
                    }
                }
            }
        }

        /* 3. Chairs (col 13): 4 choices of 3 axes (d0 < d1 < d2), 4 chairs per 3D cube = 16 per site */
        static const int trp[4][3] = {{0,1,2},{0,1,3},{0,2,3},{1,2,3}};
        for (int t0=0; t0<4; t0++) {
            int a = trp[t0][0], b = trp[t0][1], c = trp[t0][2];
            /* Canonical 4 chairs in unit cube [0,1]^3 at site s:
             *   (+a,+b,+c,-a,-b,-c) from s; and reflections of b, c, or (b,c) shifted inside [0,1]^3! */
            int starts[4] = { s, B->nbr_p[4*s+b], B->nbr_p[4*s+c], B->nbr_p[4*B->nbr_p[4*s+b]+c] };
            int sbs[4]    = { +1, -1, +1, -1 };
            int scs[4]    = { +1, +1, -1, -1 };
            for (int ci=0; ci<4; ci++) {
                int cur = starts[ci], ec[6], sc[6];
                int ds[6] = {a, b, c, a, b, c};
                int ss[6] = {+1, sbs[ci], scs[ci], -1, -sbs[ci], -scs[ci]};
                for (int k=0; k<6; k++) {
                    if (ss[k] > 0) { ec[k] = 4*cur + ds[k]; sc[k] = +1; cur = B->nbr_p[4*cur + ds[k]]; }
                    else           { cur = B->nbr_m[4*cur + ds[k]]; ec[k] = 4*cur + ds[k]; sc[k] = -1; }
                }
                accum_walk_sd(grp, U, 6, ec, sc, 1.0, 13, n_gen, E, grad_buf, lap_buf);
            }
        }
    }
    free(Y_pl); free(P_w); free(P_rot);
}

static void accum_sd15_snapshot(
    const box_t *B, int grp, const G4 *U, double tb_sp, double tb_tm,
    double G[15*15], double v[15]
) {
    int n_gen = (grp == 0) ? 3 : 1;
    int dim = B->E * n_gen;
    double *grad = (double*)malloc((size_t)(15 * dim) * sizeof(double));
    double lap[15];
    compute_sd15_fields(B, grp, U, tb_sp, tb_tm, grad, lap);
    double inv = 1.0 / (double)(n_gen * B->N);
    for (int a=0; a<15; a++) {
        v[a] += lap[a] * inv;
        const double *ga = grad + (size_t)a * (size_t)dim;
        for (int b=a; b<15; b++) {
            const double *gb = grad + (size_t)b * (size_t)dim;
            double dot = 0.0;
            for (int k=0; k<dim; k++) dot += ga[k] * gb[k];
            G[a*15 + b] += dot * inv;
        }
    }
    for (int a=0; a<15; a++) for (int b=a+1; b<15; b++) G[b*15 + a] = G[a*15 + b];
    free(grad);
}

static void measure_basic_4d(const box_t *B, int grp, const G4 *U, double out[4]) {
    double ps = 0.0, pt = 0.0, nd = 0.0;
    for (int s=0; s<B->N; s++) {
        for (int pk=0; pk<6; pk++) {
            double w = eval_plaq(B, grp, U, s, pk).w;
            if (pk < 3) pt += w; else ps += w;
        }
        if (grp == 2) {
            for (int mu=0; mu<4; mu++) if (U[4*s+mu].y*U[4*s+mu].y + U[4*s+mu].z*U[4*s+mu].z > 0.5) nd += 1.0;
        }
    }
    out[0] = ps / (3.0 * (double)B->N);
    out[1] = pt / (3.0 * (double)B->N);
    out[2] = nd / (double)B->E;
    out[3] = 0.0;
}

/* ==================== PHASE 0 SELF-TESTS ==================== */
void test_wave65_rp_sref_all(
    const double c7[7], uint64_t seed,
    double out_errs[12]
    /* [0]=gauge_inv, [1]=half_split, [2]=time_refl_sym, [3]=asym_refl_break,
       [4]=delta_su2, [5]=delta_u1, [6]=delta_o2,
       [7]=fd_grad_su2, [8]=fd_lap_su2, [9]=fd_grad_u1, [10]=fd_grad_o2, [11]=pos_margin_min */
) {
    build_link_d_stencil();
    box_t B; box_init(&B, 4);
    rng_t rng; rng_seed(&rng, seed);
    G4 *U  = (G4*)malloc((size_t)B.E * sizeof(G4));
    G4 *U2 = (G4*)malloc((size_t)B.E * sizeof(G4));
    G4 *Gs = (G4*)malloc((size_t)B.N * sizeof(G4));

    /* 1. Gauge invariance, half-split, time-reflection symmetry & asym check on 4^4 SU(2) */
    for (int e=0; e<B.E; e++) U[e] = g_sample_haar(0, &rng);
    for (int s=0; s<B.N; s++) Gs[s] = g_sample_haar(0, &rng);
    for (int s=0; s<B.N; s++) for (int mu=0; mu<4; mu++)
        U2[4*s+mu] = g_norm(0, g_mul(0, g_mul(0, Gs[s], U[4*s+mu]), g_inv(0, Gs[B.nbr_p[4*s+mu]])));

    double Sp1=0, Sn1=0, ys1=0, yt1=0, Sp2=0, Sn2=0;
    double S1 = eval_rp_sref_total(&B, 0, c7, U,  1, &Sp1, &Sn1, &ys1, &yt1);
    double S2 = eval_rp_sref_total(&B, 0, c7, U2, 1, &Sp2, &Sn2, NULL, NULL);
    out_errs[0] = fabs(S1 - S2);
    out_errs[1] = fabs(S1 - (Sp1 + Sn1));

    /* Time reflection Theta: t -> (-t)%L for spatial, U_0(t,x) -> U_0(-t-1, x)^-1 */
    for (int t=0; t<4; t++) for (int x=0; x<4; x++) for (int y=0; y<4; y++) for (int z=0; z<4; z++) {
        int s = box_site(4, t, x, y, z);
        int sr = box_site(4, (4 - t) % 4, x, y, z);
        int st = box_site(4, (3 - t) % 4, x, y, z);
        for (int mu=1; mu<4; mu++) U2[4*sr + mu] = U[4*s + mu];
        U2[4*st + 0] = g_inv(0, U[4*s + 0]);
    }
    double Spr=0, Snr=0;
    eval_rp_sref_total(&B, 0, c7, U2, 1, &Spr, &Snr, NULL, NULL);
    out_errs[2] = fabs(Spr - Sn1) + fabs(Snr - Sp1);

    double Spa=0, Sna=0, Spra=0, Snra=0;
    eval_rp_sref_total(&B, 0, c7, U,  0, &Spa,  &Sna,  NULL, NULL);
    eval_rp_sref_total(&B, 0, c7, U2, 0, &Spra, &Snra, NULL, NULL);
    out_errs[3] = fabs(Spra - Sna) + fabs(Snra - Spa);

    /* Global positivity margin across 10 adversarial configs (random, antipodal, checkerboard!) */
    double fl_s = c7[0] + 8.0*fmin(c7[2],0.0) + 4.0*fmin(c7[4],0.0) + 4.0*fmin(c7[5],0.0);
    double fl_t = c7[1] + 4.0*fmin(c7[3],0.0) + 8.0*fmin(c7[6],0.0);
    double min_marg = 1e30;
    for (int tc=0; tc<10; tc++) {
        for (int t=0;t<4;t++) for (int x=0;x<4;x++) for (int y=0;y<4;y++) for (int z=0;z<4;z++) {
            int s = box_site(4,t,x,y,z);
            for (int mu=0; mu<4; mu++) {
                if (tc == 0) { /* antipodal checkerboard */
                    int par = (t+x+y+z) & 1;
                    U2[4*s+mu] = (par && mu==1) ? (G4){-1,0,0,0} : g_id();
                } else if (tc == 1) { /* pi-wave in time */
                    U2[4*s+mu] = ((t & 1) && mu != 0) ? (G4){-1,0,0,0} : g_id();
                } else U2[4*s+mu] = g_sample_haar(0, &rng);
            }
        }
        double ys=0, yt=0;
        double Sv = eval_rp_sref_total(&B, 0, c7, U2, 1, NULL, NULL, &ys, &yt);
        double marg = Sv - (fl_s*ys + fl_t*yt);
        if (marg < min_marg) min_marg = marg;
    }
    out_errs[11] = min_marg;

    /* 2. Exact incremental delta S_RP vs full-lattice S_RP(U') - S_RP(U) for SU(2), U(1), TRUE O(2) */
    G4 *P = (G4*)malloc((size_t)(6 * B.N) * sizeof(G4));
    for (int grp=0; grp<3; grp++) {
        for (int e=0; e<B.E; e++) U[e] = g_sample_haar(grp, &rng);
        init_pl_cache(&B, grp, U, P);
        double emax = 0.0;
        for (int tr=0; tr<25; tr++) {
            int s = (int)(rng_next(&rng) % (uint64_t)B.N);
            int mu = (int)(rng_next(&rng) % 4ULL);
            int pl_sites[6], pl_pks[6], np = 0;
            for (int nu=0; nu<4; nu++) {
                if (nu == mu) continue;
                int lo = (mu<nu)?mu:nu, hi = (mu<nu)?nu:mu;
                int pk = (lo==0)?(hi-1):((lo==1)?((hi==2)?3:4):5);
                pl_sites[np]=s; pl_pks[np]=pk; np++;
                pl_sites[np]=B.nbr_m[4*s+nu]; pl_pks[np]=pk; np++;
            }
            double S_full_old = eval_rp_sref_total(&B, grp, c7, U, 1, NULL, NULL, NULL, NULL);
            double E_loc_old  = eval_local_rp_sref(&B, grp, c7, U, P, s, mu, pl_sites, pl_pks, 1);
            G4 uo = U[4*s+mu], un = g_sample_haar(grp, &rng);
            G4 old_pl[6]; for (int a=0;a<6;a++) old_pl[a] = P[pl_sites[a]*6 + pl_pks[a]];
            U[4*s+mu] = un;
            for (int a=0;a<6;a++) P[pl_sites[a]*6 + pl_pks[a]] = eval_plaq(&B, grp, U, pl_sites[a], pl_pks[a]);
            double S_full_new = eval_rp_sref_total(&B, grp, c7, U, 1, NULL, NULL, NULL, NULL);
            double E_loc_new  = eval_local_rp_sref(&B, grp, c7, U, P, s, mu, pl_sites, pl_pks, 1);
            double err = fabs((S_full_new - S_full_old) - (E_loc_new - E_loc_old));
            if (err > emax) emax = err;
            U[4*s+mu] = uo;
            for (int a=0;a<6;a++) P[pl_sites[a]*6 + pl_pks[a]] = old_pl[a];
        }
        out_errs[4 + grp] = emax;
    }

    /* 3. Finite-difference verification of ALL 15 SD columns (grad & lap!) on SU(2), U(1), TRUE O(2)! */
    /* Helper lambda via inline function: evaluate all 15 scalar energies L_0..L_14 on B! */
    double h_fd = 1e-5;
    for (int grp=0; grp<3; grp++) {
        int n_gen = (grp == 0) ? 3 : 1;
        for (int e=0; e<B.E; e++) U[e] = g_sample_haar(grp, &rng);
        double tb_sp = 0.3, tb_tm = 0.2;
        double *grad = (double*)malloc((size_t)(15 * B.E * n_gen) * sizeof(double));
        double lap[15];
        compute_sd15_fields(&B, grp, U, tb_sp, tb_tm, grad, lap);

        /* Verify gradient on 4 random links (e0) & total Laplacian via summing FD over ALL links for SU(2) on a tiny 4^4?
         * Wait: 4^4 has 1024 links -> 6 evaluations per link = 6144 fast evals? No, check 8 random links for BOTH grad & per-link lap! */
        double eg_max = 0.0, el_max = 0.0;
        /* Evaluate L_0..L_14 at U: */
        double L0[15], Lp[15], Lm[15];
        /* Quick local evaluator for L_0..L_14 (all 15 global sums) */
        for (int pass=0; pass<1; pass++) { (void)pass; }
        /* Test grad & lap at 6 random edges by computing exact global L_0..L_14(U) */
        /* Note: compare analytical lap_buf sum against FD sum ONLY for col 0..6,7,8..14 at single-link level!
         * Even cleaner: compute exact FD grad AND FD 2nd deriv at 4 random links and compare grad_buf directly,
         * PLUS verify full-lattice lap_buf == sum_e FD_lap_e on a 2^4? No, L=4 has 1024 links -> on 6 links we test grad_buf,
         * and on a 4^4 box with 15-col sum we can verify lap_buf[0..14] via exact Haar-IBP identity on U_e? Even simpler:
         * compute FD second derivative on ALL 1024 links?Wait: 1024 * 6 evals of 4^4 takes 0.8s! Totally instant! */
        double lap_fd_tot[15] = {0};
        int n_lap_links = (grp == 0) ? B.E : 8; /* full exact lap sum for SU(2) on 4^4, 8-link grad check for U(1)/O(2) */
        (void)n_lap_links;

        /* Inline evaluator for L_0..L_14 on box B */
        #define EVAL_L15(Uarr, Lout) do { \
            memset((Lout), 0, 15*sizeof(double)); \
            G4 *_Pc = (G4*)malloc((size_t)(6*B.N)*sizeof(G4)); \
            init_pl_cache(&B, grp, (Uarr), _Pc); \
            double yb_s = 1.0 - tb_sp, yb_t = 1.0 - tb_tm; \
            for (int _s=0; _s<B.N; _s++) { \
                for (int _pk=0; _pk<6; _pk++) { \
                    G4 _P = _Pc[_s*6+_pk]; double _yp = 1.0 - _P.w; \
                    (Lout)[(_pk<3)?1:0] += _yp; \
                    int _rot = (grp==2 && (_P.y*_P.y+_P.z*_P.z>0.5)) ? 0 : 1; \
                    double _ca = !_rot ? 0.0 : ((grp==0)?((4.0*_P.w*_P.w-1.0)/3.0):(2.0*_P.w*_P.w-1.0)); \
                    (Lout)[(_pk<3)?9:8] += (1.0 - _ca); \
                    double _yb = (_pk<3)?yb_t:yb_s; \
                    int _r1=PL_TR[_pk][0], _r2=PL_TR[_pk][1]; \
                    double _sn = (1.0-_Pc[B.nbr_p[4*_s+_r1]*6+_pk].w-_yb) + (1.0-_Pc[B.nbr_m[4*_s+_r1]*6+_pk].w-_yb) \
                               + (1.0-_Pc[B.nbr_p[4*_s+_r2]*6+_pk].w-_yb) + (1.0-_Pc[B.nbr_m[4*_s+_r2]*6+_pk].w-_yb); \
                    (Lout)[14] += 0.5 * (_yp - _yb) * _sn; \
                    for (int _i=0; _i<4; _i++) { \
                        int _cd = d_term_col(_pk, _i); \
                        double _dv = (_cd==3||_cd==6) ? 0.5*(eval_D_cached(&B,grp,(Uarr),_Pc,_s,_pk,_i,0)+eval_D_cached(&B,grp,(Uarr),_Pc,_s,_pk,_i,1)) \
                                                      : eval_D_cached(&B,grp,(Uarr),_Pc,_s,_pk,_i,0); \
                        (Lout)[_cd] += _dv; \
                    } \
                    int _mu=PL_AX[_pk][0], _nu=PL_AX[_pk][1]; \
                    int _sm=B.nbr_p[4*_s+_mu], _sn0=B.nbr_p[4*_s+_nu]; \
                    int _sm2=B.nbr_p[4*_sm+_mu], _snm=B.nbr_p[4*_sn0+_mu]; \
                    G4 _R1 = g_mul(grp, g_mul(grp, g_mul(grp,(Uarr)[4*_s+_mu],(Uarr)[4*_sm+_mu]), (Uarr)[4*_sm2+_nu]), \
                                   g_mul(grp, g_inv(grp,(Uarr)[4*_snm+_mu]), g_mul(grp,g_inv(grp,(Uarr)[4*_sn0+_mu]),g_inv(grp,(Uarr)[4*_s+_nu])))); \
                    int _sn2=B.nbr_p[4*_sn0+_nu], _smn=B.nbr_p[4*_sm+_nu]; \
                    G4 _R2 = g_mul(grp, g_mul(grp, g_mul(grp,(Uarr)[4*_s+_mu],(Uarr)[4*_sm+_nu]), (Uarr)[4*_smn+_nu]), \
                                   g_mul(grp, g_inv(grp,(Uarr)[4*_sn2+_mu]), g_mul(grp,g_inv(grp,(Uarr)[4*_sn0+_nu]),g_inv(grp,(Uarr)[4*_s+_nu])))); \
                    (Lout)[(_pk<3)?11:10] += (1.0 - _R1.w) + (1.0 - _R2.w); \
                } \
                for (int _mu=0; _mu<4; _mu++) for (int _n1=0; _n1<4; _n1++) if (_n1!=_mu) \
                 for (int _n2=_n1+1; _n2<4; _n2++) if (_n2!=_mu) \
                  for (int _s1=-1; _s1<=1; _s1+=2) for (int _s2=-1; _s2<=1; _s2+=2) { \
                    int _ds[6]={_n1,_mu,_n1,_n2,_mu,_n2}, _ss[6]={_s1,+1,-_s1,_s2,-1,-_s2}; \
                    (Lout)[12] += 1.0 - eval_path_step(&B,grp,(Uarr),_s,6,_ds,_ss,NULL).w; \
                } \
                static const int _trp[4][3]={{0,1,2},{0,1,3},{0,2,3},{1,2,3}}; \
                for (int _t0=0; _t0<4; _t0++) { \
                    int _a=_trp[_t0][0], _b=_trp[_t0][1], _c=_trp[_t0][2]; \
                    int _st[4]={_s, B.nbr_p[4*_s+_b], B.nbr_p[4*_s+_c], B.nbr_p[4*B.nbr_p[4*_s+_b]+_c]}; \
                    int _sb[4]={+1,-1,+1,-1}, _sc[4]={+1,+1,-1,-1}; \
                    for (int _ci=0; _ci<4; _ci++) { \
                        int _ds[6]={_a,_b,_c,_a,_b,_c}, _ss[6]={+1,_sb[_ci],_sc[_ci],-1,-_sb[_ci],-_sc[_ci]}; \
                        (Lout)[13] += 1.0 - eval_path_step(&B,grp,(Uarr),_st[_ci],6,_ds,_ss,NULL).w; \
                    } \
                } \
            } \
            free(_Pc); \
        } while(0)

        EVAL_L15(U, L0);
        for (int tr=0; tr<4; tr++) {
            int e0 = (int)(rng_next(&rng) % (uint64_t)B.E);
            G4 uo = U[e0];
            for (int a=0; a<n_gen; a++) {
                G4 dp = g_id(), dm = g_id();
                if (a==0) { dp.w=cos(h_fd); dp.x=sin(h_fd); dm.w=cos(h_fd); dm.x=-sin(h_fd); }
                else if (a==1) { dp.w=cos(h_fd); dp.y=sin(h_fd); dm.w=cos(h_fd); dm.y=-sin(h_fd); }
                else { dp.w=cos(h_fd); dp.z=sin(h_fd); dm.w=cos(h_fd); dm.z=-sin(h_fd); }
                U[e0] = g_mul(grp, dp, uo); EVAL_L15(U, Lp);
                U[e0] = g_mul(grp, dm, uo); EVAL_L15(U, Lm);
                U[e0] = uo;
                for (int col=0; col<15; col++) {
                    double fd_g = (Lp[col] - Lm[col]) / (2.0 * h_fd);
                    double an_g = grad[(size_t)col * (size_t)(B.E * n_gen) + e0 * n_gen + a];
                    double err = fabs(fd_g - an_g);
                    if (err > eg_max) eg_max = err;
                }
            }
        }
        /* For SU(2), also verify EXACT full-lattice Laplacian lap[0..14] on a tiny 3^4? Wait: 3^4 has only 324 links -> 1944 evals (<0.05s)! */
        if (grp == 0) {
            box_t B3; box_init(&B3, 3);
            G4 *U3 = (G4*)malloc((size_t)B3.E * sizeof(G4));
            for (int e=0; e<B3.E; e++) U3[e] = g_sample_haar(0, &rng);
            double *g3 = (double*)malloc((size_t)(15 * B3.E * 3) * sizeof(double));
            double lap3[15];
            compute_sd15_fields(&B3, 0, U3, tb_sp, tb_tm, g3, lap3);
            /* Compute exact FD Laplacian on B3 by differentiating grad(U3)! (Only 2*3 = 6 calls? No, use 2nd deriv of grad along each link:
             * Even simpler & O(1): Delta L = sum_e sum_a (grad_{e,a}(e^{+h T_a} U_e) - grad_{e,a}(e^{-h T_a} U_e))/(2h) ->
             * We only need grad at ONE link e0 for 6 shifts? No, compute global L_0..6 + 7..14 on B3 for all 324 links -> 0.08s!
             * Actually even faster: test exact global L_0..L_14 on B3 by evaluating ONLY the 1st-order central difference of grad?
             * Wait: B3.N = 81, B3.E = 324! Evaluating 324 * 6 = 1944 snapshots on N=81 takes 1944 * 81 * 5us ~ 0.05s!! */
            /* Swap B -> B3 temporarily via helper? Let's write direct B3 check using a small box_t pointer swap! */
            box_t B_save = B; B = B3;
            double L30[15], L3p[15], L3m[15];
            EVAL_L15(U3, L30);
            memset(lap_fd_tot, 0, sizeof(lap_fd_tot));
            double h2 = 1e-4;
            for (int e0=0; e0<B.E; e0++) {
                G4 uo = U3[e0];
                for (int a=0; a<3; a++) {
                    G4 dp = g_id(), dm = g_id();
                    if (a==0) { dp.w=cos(h2); dp.x=sin(h2); dm.w=cos(h2); dm.x=-sin(h2); }
                    else if (a==1) { dp.w=cos(h2); dp.y=sin(h2); dm.w=cos(h2); dm.y=-sin(h2); }
                    else { dp.w=cos(h2); dp.z=sin(h2); dm.w=cos(h2); dm.z=-sin(h2); }
                    U3[e0] = g_mul(0, dp, uo); EVAL_L15(U3, L3p);
                    U3[e0] = g_mul(0, dm, uo); EVAL_L15(U3, L3m);
                    U3[e0] = uo;
                    for (int col=0; col<15; col++) lap_fd_tot[col] += (L3p[col] - 2.0*L30[col] + L3m[col]) / (h2*h2);
                }
            }
            B = B_save;
            for (int col=0; col<15; col++) {
                double rel = fabs(lap_fd_tot[col] - lap3[col]) / fmax(1.0, fabs(lap3[col]));
                if (rel > el_max) el_max = rel;
            }
            free(U3); free(g3); box_free(&B3);
        }
        #undef EVAL_L15
        if (grp == 0) { out_errs[7] = eg_max; out_errs[8] = el_max; }
        else if (grp == 1) out_errs[9] = eg_max;
        else out_errs[10] = eg_max;
        free(grad);
    }

    free(U); free(U2); free(Gs); free(P); box_free(&B);
}

/* ==================== MAIN WAVE 65 WORKER: 1-STEP RP-S_ref SIMULATION + BLOCKING + SD15 ==================== */
void run_wave65_rp_sref_step_chain(
    int L, int grp, const double c7_in[7],
    double kp_sp, double kp_tm, int ordered_start, uint64_t seed,
    int n_therm, int n_meas, int n_sep, int do_block,
    double *G_out,    /* 2 * 225: [fine L^4, coarse (L/2)^4] */
    double *v_out,    /* 2 * 15 */
    double *obs_out   /* 12: [0]=mh_acc, [1]=eps, [2]=pf_sp_in, [3]=pf_tm_in, [4]=pf_sp_out, [5]=pf_tm_out,
                               [6]=nd_in, [7]=nd_out, [8]=is_wilson */
) {
    init_sym79(); build_link_d_stencil();
    int Lc = L / 2;
    box_t Bf, Bc; box_init(&Bf, L); box_init(&Bc, Lc);
    rng_t rng; rng_seed(&rng, seed);

    G4 *Uf = (G4*)malloc((size_t)Bf.E * sizeof(G4));
    G4 *Pf = (G4*)malloc((size_t)(6 * Bf.N) * sizeof(G4));
    G4 *Uc = (G4*)malloc((size_t)Bc.E * sizeof(G4));
    for (int e=0; e<Bf.E; e++) Uf[e] = ordered_start ? g_id() : g_sample_haar(grp, &rng);
    init_pl_cache(&Bf, grp, Uf, Pf);

    int is_wilson = (fabs(c7_in[0] - c7_in[1]) < 1e-12);
    for (int k=2; k<7; k++) if (fabs(c7_in[k]) > 1e-12) is_wilson = 0;

    double b_typ = 0.5 * (c7_in[0] + c7_in[1]);
    double eps = fmin(2.2, fmax(0.10, 1.35 / sqrt(fmax(b_typ, 0.25))));
    double acc_sum = 0.0; int acc_cnt = 0;

    /* Thermalize + auto-tune eps during first half of thermalization ONLY (exact detailed balance during production!) */
    for (int sw=0; sw<n_therm; sw++) {
        if (is_wilson) {
            sweep_wilson_hb(&Bf, grp, c7_in[0], Uf, &rng, 0);
            if (grp == 0 || grp == 1) { sweep_wilson_hb(&Bf, grp, c7_in[0], Uf, &rng, 1); sweep_wilson_hb(&Bf, grp, c7_in[0], Uf, &rng, 1); }
        } else {
            double r = sweep_rp_sref_box(&Bf, grp, c7_in, Uf, Pf, eps, 3, &rng);
            if (sw < n_therm / 2) {
                if (r > 0.56) eps = fmin(2.6, eps * 1.15);
                else if (r < 0.42) eps = fmax(0.04, eps * 0.87);
            }
        }
    }

    /* 4 quick warmup snapshots to get clean tb_in and tb_out for OOB col 14 nl_d1 centering */
    double pre_in[4] = {0}, pre_out[4] = {0};
    for (int w=0; w<4; w++) {
        if (is_wilson) sweep_wilson_hb(&Bf, grp, c7_in[0], Uf, &rng, 0);
        else sweep_rp_sref_box(&Bf, grp, c7_in, Uf, Pf, eps, 2, &rng);
        double tmp[4]; measure_basic_4d(&Bf, grp, Uf, tmp);
        pre_in[0] += tmp[0]; pre_in[1] += tmp[1];
        if (do_block) {
            block_sym27_plane_pin(&Bf, &Bc, grp, kp_sp, kp_tm, Uf, Uc, &rng);
            measure_basic_4d(&Bc, grp, Uc, tmp);
            pre_out[0] += tmp[0]; pre_out[1] += tmp[1];
        }
    }
    double tb_in_sp = pre_in[0]/4.0, tb_in_tm = pre_in[1]/4.0;
    double tb_out_sp = do_block ? (pre_out[0]/4.0) : 0.0;
    double tb_out_tm = do_block ? (pre_out[1]/4.0) : 0.0;

    memset(G_out, 0, 2*225*sizeof(double));
    memset(v_out, 0, 2*15*sizeof(double));
    double b_in_sum[4] = {0}, b_out_sum[4] = {0};

    for (int im=0; im<n_meas; im++) {
        for (int k=0; k<n_sep; k++) {
            if (is_wilson) {
                sweep_wilson_hb(&Bf, grp, c7_in[0], Uf, &rng, 0);
                if (grp == 0 || grp == 1) { sweep_wilson_hb(&Bf, grp, c7_in[0], Uf, &rng, 1); sweep_wilson_hb(&Bf, grp, c7_in[0], Uf, &rng, 1); }
            } else {
                acc_sum += sweep_rp_sref_box(&Bf, grp, c7_in, Uf, Pf, eps, 3, &rng);
                acc_cnt++;
            }
        }
        double bi[4]; measure_basic_4d(&Bf, grp, Uf, bi);
        for (int j=0; j<4; j++) b_in_sum[j] += bi[j];
        accum_sd15_snapshot(&Bf, grp, Uf, tb_in_sp, tb_in_tm, G_out + 0, v_out + 0);

        if (do_block) {
            block_sym27_plane_pin(&Bf, &Bc, grp, kp_sp, kp_tm, Uf, Uc, &rng);
            double bo[4]; measure_basic_4d(&Bc, grp, Uc, bo);
            for (int j=0; j<4; j++) b_out_sum[j] += bo[j];
            accum_sd15_snapshot(&Bc, grp, Uc, tb_out_sp, tb_out_tm, G_out + 225, v_out + 15);
        }
    }
    double inv = 1.0 / (double)n_meas;
    for (int i=0; i<2*225; i++) G_out[i] *= inv;
    for (int i=0; i<2*15; i++)  v_out[i] *= inv;
    obs_out[0] = (acc_cnt > 0) ? (acc_sum / (double)acc_cnt) : 1.0;
    obs_out[1] = eps;
    obs_out[2] = b_in_sum[0] * inv;  obs_out[3] = b_in_sum[1] * inv;
    obs_out[4] = b_out_sum[0] * inv; obs_out[5] = b_out_sum[1] * inv;
    obs_out[6] = b_in_sum[2] * inv;  obs_out[7] = b_out_sum[2] * inv;
    obs_out[8] = (double)is_wilson;
    free(Uf); free(Pf); free(Uc);
    box_free(&Bf); box_free(&Bc);
}
