/*
 * _wave56_smeared_maxwell_kernel.c
 *
 * Wave 56 Experiment 2: 4D 12^4 APE-Smeared #193 WILSON_MAXWELL_WINDOW.md
 * Maxwell-to-Glueball IR Breakaway Engine.
 *
 * Keeps measured (1, 2) plaquettes U_{(t,x),12} 100% BARE (preserving exact
 * finite-volume free-Maxwell reference G_n^{free}, C_n^{free,loc}, C_n^{free,P=0}),
 * while applying APE smearing (alpha_APE = 0.5) ONLY to transport-path links U_{P_x}!
 *
 * Evaluates 6 paired transport-path variants simultaneously on EVERY measured snapshot:
 *   v = 0: Bare straight paths (n_smear = 0)
 *   v = 1: 3D spatial APE n_smear = 2  (100% reflection-positive, ZERO temporal overlap!)
 *   v = 2: 3D spatial APE n_smear = 5  (100% reflection-positive, ZERO temporal overlap!)
 *   v = 3: 3D spatial APE n_smear = 10 (100% reflection-positive, ZERO temporal overlap!)
 *   v = 4: 4D isotropic APE n_smear = 2 (direct comparison vs 3D-RP to diagnose temporal overlap!)
 *   v = 5: 4D isotropic APE n_smear = 5 (direct comparison vs 3D-RP to diagnose temporal overlap!)
 *
 * Supports grp=0 (SU(2)), grp=1 (KT-1 U(1)), grp=2 (KT-2 TRUE O(2), Pin(2)-free).
 * Strictly inside mass_gap_swarm_20261221/route_f_formal_comp/.
 */

#include <math.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

#define N_VAR 6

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

static double log_bessel_i0(double x) {
    if (x < 0.0) x = -x;
    if (x < 18.0) {
        double sum = 1.0, term = 1.0, xh2 = 0.25 * x * x;
        for (int k = 1; k <= 50; k++) {
            term *= xh2 / ((double)k * (double)k);
            sum += term;
            if (term < 1e-17 * sum) break;
        }
        return log(sum);
    }
    double inv8x = 1.0 / (8.0 * x), s = 1.0, term = 1.0;
    for (int k = 1; k <= 10; k++) {
        double m = (double)(2 * k - 1);
        term *= (m * m) * inv8x / (double)k;
        s += term;
    }
    return x - 0.5 * log(2.0 * M_PI * x) + log(s);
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

static inline int sidx4(int t, int x, int y, int z, int Ls) {
    return ((t * Ls + x) * Ls + y) * Ls + z;
}

static inline int shift4(int t, int x, int y, int z, int mu, int step, int Ls, int Lt) {
    if (mu == 0) t = (t + step + Lt) % Lt;
    else if (mu == 1) x = (x + step + Ls) % Ls;
    else if (mu == 2) y = (y + step + Ls) % Ls;
    else z = (z + step + Ls) % Ls;
    return sidx4(t, x, y, z, Ls);
}

static void sweep_4d(int grp, G4 *U, int Ls, int Lt, double b, rng_t *rng, int do_or) {
    for (int t = 0; t < Lt; t++) {
        for (int x = 0; x < Ls; x++) {
            for (int y = 0; y < Ls; y++) {
                for (int z = 0; z < Ls; z++) {
                    int s = sidx4(t, x, y, z, Ls);
                    for (int mu = 0; mu < 4; mu++) {
                        int sp = shift4(t, x, y, z, mu, +1, Ls, Lt);
                        int ei = s * 4 + mu;
                        G4 st[6];
                        int idx = 0;
                        for (int nu = 0; nu < 4; nu++) {
                            if (nu == mu) continue;
                            int sn = shift4(t, x, y, z, nu, +1, Ls, Lt);
                            G4 a = g_mul(grp, U[sp * 4 + nu], g_inv(grp, U[sn * 4 + mu]));
                            st[idx++] = g_mul(grp, a, g_inv(grp, U[s * 4 + nu]));

                            int sm = shift4(t, x, y, z, nu, -1, Ls, Lt);
                            int t2=t, x2=x, y2=y, z2=z;
                            if (mu == 0) t2 = (t2 + 1) % Lt;
                            else if (mu == 1) x2 = (x2 + 1) % Ls;
                            else if (mu == 2) y2 = (y2 + 1) % Ls;
                            else z2 = (z2 + 1) % Ls;
                            int spm = shift4(t2, x2, y2, z2, nu, -1, Ls, Lt);
                            G4 b1 = g_mul(grp, g_inv(grp, U[spm * 4 + nu]), g_inv(grp, U[sm * 4 + mu]));
                            st[idx++] = g_mul(grp, b1, U[sm * 4 + nu]);
                        }
                        if (grp == 0) {
                            double v0=0,v1=0,v2=0,v3=0;
                            for (int i=0;i<6;i++) { v0+=st[i].q[0]; v1-=st[i].q[1]; v2-=st[i].q[2]; v3-=st[i].q[3]; }
                            double vn = sqrt(v0*v0+v1*v1+v2*v2+v3*v3);
                            if (vn < 1e-14) U[ei] = g_haar(0, rng);
                            else {
                                G4 vh = {{v0/vn, v1/vn, v2/vn, v3/vn}};
                                if (do_or) {
                                    G4 u = U[ei];
                                    double dot = u.q[0]*vh.q[0]+u.q[1]*vh.q[1]+u.q[2]*vh.q[2]+u.q[3]*vh.q[3];
                                    G4 un; for (int k=0;k<4;k++) un.q[k] = 2.0*dot*vh.q[k] - u.q[k];
                                    U[ei] = g_norm(0, un);
                                } else {
                                    double a0 = sample_kp_a0(b * vn, rng);
                                    double sr = sqrt(fmax(0.0, 1.0 - a0*a0));
                                    double x1=rng_norm(rng), x2=rng_norm(rng), x3=rng_norm(rng);
                                    double rinv = sr / sqrt(x1*x1+x2*x2+x3*x3+1e-30);
                                    G4 a = {{a0, x1*rinv, x2*rinv, x3*rinv}};
                                    U[ei] = g_norm(0, g_mul(0, a, vh));
                                }
                            }
                        } else if (grp == 1) {
                            double cx=0, sy=0;
                            for (int i=0;i<6;i++) { cx+=st[i].q[0]; sy-=st[i].q[1]; }
                            double r = sqrt(cx*cx+sy*sy);
                            if (r < 1e-14) U[ei] = g_haar(1, rng);
                            else {
                                double phi = atan2(sy, cx);
                                if (do_or) {
                                    double th = atan2(U[ei].q[1], U[ei].q[0]);
                                    double thn = 2.0*phi - th;
                                    U[ei].q[0]=cos(thn); U[ei].q[1]=sin(thn);
                                } else {
                                    double thn = phi + sample_von_mises(b * r, rng);
                                    U[ei].q[0]=cos(thn); U[ei].q[1]=sin(thn);
                                }
                            }
                        } else {
                            double cxp=0,syp=0,cxm=0,sym=0;
                            for (int i=0;i<6;i++) {
                                if (st[i].q[2] > 0.0) { cxp+=st[i].q[0]; syp-=st[i].q[1]; }
                                else { cxm+=st[i].q[0]; sym+=st[i].q[1]; }
                            }
                            if (do_or) {
                                double cx = (U[ei].q[2]>0.0)?cxp:cxm;
                                double sy = (U[ei].q[2]>0.0)?syp:sym;
                                double r = sqrt(cx*cx+sy*sy);
                                if (r > 1e-14) {
                                    double phi = atan2(sy, cx);
                                    double th = atan2(U[ei].q[1], U[ei].q[0]);
                                    double thn = 2.0*phi - th;
                                    U[ei].q[0]=cos(thn); U[ei].q[1]=sin(thn);
                                }
                            } else {
                                double rp = sqrt(cxp*cxp+syp*syp), rm = sqrt(cxm*cxm+sym*sym);
                                double lp = log_bessel_i0(b*rp), lm = log_bessel_i0(b*rm);
                                double p_plus = 1.0 / (1.0 + exp(fmin(700.0, fmax(-700.0, lm - lp))));
                                if (rng_u01(rng) < p_plus) {
                                    double phi = (rp>1e-14)?atan2(syp, cxp):0.0;
                                    double th = phi + sample_von_mises(b*rp, rng);
                                    U[ei].q[0]=cos(th); U[ei].q[1]=sin(th); U[ei].q[2]=1.0; U[ei].q[3]=0.0;
                                } else {
                                    double phi = (rm>1e-14)?atan2(sym, cxm):0.0;
                                    double th = phi + sample_von_mises(b*rm, rng);
                                    U[ei].q[0]=cos(th); U[ei].q[1]=sin(th); U[ei].q[2]=-1.0; U[ei].q[3]=0.0;
                                }
                            }
                        }
                    }
                }
            }
        }
    }
}

/* Exact 2x2 matrix sum + Frobenius polar projection onto O(2) (100% gauge-covariant!)
 * For O(2): rot(+1, t) = [[c, -s], [s, c]], ref(-1, t) = S*R(t) = [[c, -s], [-s, -c]]?
 * WAIT! Check our O(2) multiplication convention!
 * Earlier: (+1, a)*(-1, b) = (-1, b - a) and (-1, a)*(+1, b) = (-1, a + b).
 * In 2x2 matrices: R(a) = [[c,-s],[s,c]], S = [[1,0],[0,-1]]:
 *   S * R(b) = [[cos b, -sin b], [-sin b, -cos b]]!
 *   Check: R(a) * (S * R(b)) = S * R(-a) * R(b) = S * R(b - a)! EXACT!
 *   Check: (S * R(a)) * R(b) = S * R(a + b)! EXACT!
 *   Check: (S * R(a)) * (S * R(b)) = R(b - a)! EXACT!
 * So matrix M(s, c, sn):
 *   M00 = c, M01 = -sn, M10 = s * sn, M11 = s * c!
 * Let's verify Frobenius inner product Tr(Q^T M):
 *   For Q = R(t) = [[ct, -st], [st, ct]]:
 *     Tr(Q^T M) = ct*(M00 + M11) + st*(M10 - M01)
 *   For Q = S*R(t) = [[ct, -st], [-st, -ct]]:
 *     Tr(Q^T M) = ct*(M00 - M11) + st*(-M01 - M10)!!
 *   Check for M = S*R(a) = [[ca,-sa],[-sa,-ca]]:
 *     M00+M11 = 0, M10-M01 = 0 -> r_+ = 0!
 *     M00-M11 = 2 ca, -M01-M10 = 2 sa -> r_- = 2, angle = atan2(2 sa, 2 ca) = a! EXACT!
 *   Check for M = R(a) = [[ca,-sa],[sa,ca]]:
 *     M00+M11 = 2 ca, M10-M01 = 2 sa -> r_+ = 2, angle = a!
 *     M00-M11 = 0, -M01-M10 = 0 -> r_- = 0! EXACT!
 */
static void o2_add_mat(G4 g, double w, double M[4]) {
    double c = g.q[0], sn = g.q[1], s = g.q[2];
    M[0] += w * c;          /* M00 */
    M[1] += w * (-sn);      /* M01 */
    M[2] += w * (s * sn);   /* M10 */
    M[3] += w * (s * c);    /* M11 */
}

static G4 o2_polar_proj(const double M[4], G4 fallback) {
    double ap = M[0] + M[3], bp = M[2] - M[1];
    double am = M[0] - M[3], bm = -M[1] - M[2];
    double rp = sqrt(ap*ap + bp*bp);
    double rm = sqrt(am*am + bm*bm);
    G4 r;
    if (rp < 1e-14 && rm < 1e-14) return fallback;
    if (rp >= rm) {
        r.q[0] = ap / rp; r.q[1] = bp / rp; r.q[2] = 1.0; r.q[3] = 0.0;
    } else {
        r.q[0] = am / rm; r.q[1] = bm / rm; r.q[2] = -1.0; r.q[3] = 0.0;
    }
    return r;
}

/* Single APE smearing step:
 *   is_4d == 0: 3D spatial-only APE on mu in {1,2,3} using 4 spatial staples nu in {1,2,3}\{mu}
 *               (preserves exact reflection positivity across time slices!)
 *   is_4d == 1: 4D isotropic APE on all mu in {0,1,2,3} using 6 spacetime staples nu != mu
 */
static void ape_smear_step(int grp, const G4 *U_in, G4 *U_out, int Ls, int Lt, double alpha, int is_4d) {
    const int mu_start = is_4d ? 0 : 1;
    const int nu_start = is_4d ? 0 : 1;
    const double n_st = is_4d ? 6.0 : 4.0;
    const double w0 = 1.0 - alpha;
    const double ws = alpha / n_st;

    if (!is_4d) {
        /* Copy temporal links untouched */
        int V4 = Lt * Ls * Ls * Ls;
        for (int s = 0; s < V4; s++) U_out[s * 4 + 0] = U_in[s * 4 + 0];
    }

    for (int t = 0; t < Lt; t++) {
        for (int x = 0; x < Ls; x++) {
            for (int y = 0; y < Ls; y++) {
                for (int z = 0; z < Ls; z++) {
                    int s = sidx4(t, x, y, z, Ls);
                    for (int mu = mu_start; mu < 4; mu++) {
                        int sp = shift4(t, x, y, z, mu, +1, Ls, Lt);
                        G4 u0 = U_in[s * 4 + mu];
                        double acc[4] = {0, 0, 0, 0};
                        if (grp == 2) o2_add_mat(u0, w0, acc);
                        else for (int k = 0; k < 4; k++) acc[k] = w0 * u0.q[k];

                        for (int nu = nu_start; nu < 4; nu++) {
                            if (nu == mu) continue;
                            /* Forward parallel staple: U(s,nu) U(s+nu,mu) U(s+mu,nu)^-1 */
                            int sn = shift4(t, x, y, z, nu, +1, Ls, Lt);
                            G4 sf = g_mul(grp, g_mul(grp, U_in[s*4+nu], U_in[sn*4+mu]), g_inv(grp, U_in[sp*4+nu]));
                            /* Backward parallel staple: U(s-nu,nu)^-1 U(s-nu,mu) U(s+mu-nu,nu) */
                            int sm = shift4(t, x, y, z, nu, -1, Ls, Lt);
                            int t2=t, x2=x, y2=y, z2=z;
                            if (mu == 0) t2 = (t2 + 1) % Lt;
                            else if (mu == 1) x2 = (x2 + 1) % Ls;
                            else if (mu == 2) y2 = (y2 + 1) % Ls;
                            else z2 = (z2 + 1) % Ls;
                            int spm = shift4(t2, x2, y2, z2, nu, -1, Ls, Lt);
                            G4 sb = g_mul(grp, g_mul(grp, g_inv(grp, U_in[sm*4+nu]), U_in[sm*4+mu]), U_in[spm*4+nu]);

                            if (grp == 2) {
                                o2_add_mat(sf, ws, acc);
                                o2_add_mat(sb, ws, acc);
                            } else {
                                for (int k = 0; k < 4; k++) acc[k] += ws * (sf.q[k] + sb.q[k]);
                            }
                        }

                        if (grp == 2) {
                            U_out[s * 4 + mu] = o2_polar_proj(acc, u0);
                        } else {
                            G4 v = {{acc[0], acc[1], acc[2], acc[3]}};
                            U_out[s * 4 + mu] = g_norm(grp, v);
                        }
                    }
                }
            }
        }
    }
}

/* Measure #193 Eq. (2) using BARE P12 plaquettes and TRANSPORT links U_tr */
static void measure_maxwell_with_transport(
    int grp, const G4 *P12_bare, const G4 *U_tr, int Ls, int Lt, double b,
    int n_cnt, const int *n_list,
    double *mean_Q_out, double *loc_corr_out, double *p0_corr_out,
    double *Q_field_buf, double *Qbar_buf
) {
    const int Vs = Ls * Ls * Ls;
    const int n_max = n_list[n_cnt - 1];
    const double B = sqrt(b);

    memset(Qbar_buf, 0, (size_t)n_cnt * (size_t)Lt * sizeof(double));
    double inv_n3[8];
    for (int i = 0; i < n_cnt; i++) {
        double nn = (double)n_list[i];
        inv_n3[i] = 1.0 / (nn * nn * nn);
    }

    for (int t = 0; t < Lt; t++) {
        for (int x0 = 0; x0 < Ls; x0++) {
            for (int y0 = 0; y0 < Ls; y0++) {
                for (int z0 = 0; z0 < Ls; z0++) {
                    int s0 = sidx4(t, x0, y0, z0, Ls);
                    double sh[8][3];
                    memset(sh, 0, sizeof(sh));

                    G4 Hx = g_id(grp);
                    for (int u = 0; u < n_max; u++) {
                        int xu = (x0 + u) % Ls;
                        G4 Hxy = Hx;
                        for (int v = 0; v < n_max; v++) {
                            int yv = (y0 + v) % Ls;
                            int m_uv = (u > v) ? u : v;
                            G4 Hxyz = Hxy;
                            for (int w = 0; w < n_max; w++) {
                                int zw = (z0 + w) % Ls;
                                int m = (m_uv > w) ? m_uv : w;
                                int sc = sidx4(t, xu, yv, zw, Ls);
                                G4 pl = P12_bare[sc];
                                if (grp == 0) {
                                    G4 cp = g_mul(0, g_mul(0, Hxyz, pl), g_inv(0, Hxyz));
                                    sh[m][0] += B * cp.q[1];
                                    sh[m][1] += B * cp.q[2];
                                    sh[m][2] += B * cp.q[3];
                                } else if (grp == 1) {
                                    sh[m][0] += B * pl.q[1];
                                } else {
                                    if (pl.q[2] > 0.0) sh[m][0] += B * Hxyz.q[2] * pl.q[1];
                                }
                                if (w + 1 < n_max) Hxyz = g_mul(grp, Hxyz, U_tr[sc * 4 + 3]);
                            }
                            if (v + 1 < n_max) {
                                int sy = sidx4(t, xu, yv, z0, Ls);
                                Hxy = g_mul(grp, Hxy, U_tr[sy * 4 + 2]);
                            }
                        }
                        if (u + 1 < n_max) {
                            int sx = sidx4(t, xu, y0, z0, Ls);
                            Hx = g_mul(grp, Hx, U_tr[sx * 4 + 1]);
                        }
                    }

                    double pf0=0, pf1=0, pf2=0;
                    int cur_m = 0;
                    for (int in = 0; in < n_cnt; in++) {
                        int nn = n_list[in];
                        while (cur_m < nn) {
                            pf0 += sh[cur_m][0]; pf1 += sh[cur_m][1]; pf2 += sh[cur_m][2];
                            cur_m++;
                        }
                        double qval = (pf0*pf0 + pf1*pf1 + pf2*pf2) * inv_n3[in];
                        Q_field_buf[(size_t)in * (size_t)Lt * (size_t)Vs + (size_t)s0] = qval;
                        Qbar_buf[in * Lt + t] += qval;
                    }
                }
            }
        }
        for (int in = 0; in < n_cnt; in++) Qbar_buf[in * Lt + t] /= (double)Vs;
    }

    const double inv_V4 = 1.0 / ((double)Lt * (double)Vs);
    const double inv_Lt = 1.0 / (double)Lt;
    for (int in = 0; in < n_cnt; in++) {
        const double *qf = Q_field_buf + (size_t)in * (size_t)Lt * (size_t)Vs;
        const double *qb = Qbar_buf + in * Lt;
        double mq = 0.0;
        for (int t = 0; t < Lt; t++) mq += qb[t];
        mean_Q_out[in] = mq * inv_Lt;
        for (int k = 0; k < 5; k++) {
            double sloc = 0.0, sp0 = 0.0;
            for (int t = 0; t < Lt; t++) {
                int tk = (t + k) % Lt;
                sp0 += qb[t] * qb[tk];
                const double *qt1 = qf + (size_t)t * (size_t)Vs;
                const double *qt2 = qf + (size_t)tk * (size_t)Vs;
                for (int x = 0; x < Vs; x++) sloc += qt1[x] * qt2[x];
            }
            loc_corr_out[in * 5 + k] = sloc * inv_V4;
            p0_corr_out[in * 5 + k] = sp0 * inv_Lt;
        }
    }
}

/* Precompute bare P12 + global plaq stats */
static void compute_bare_p12(int grp, const G4 *U, int Ls, int Lt, G4 *P12, double plaq_stats[2]) {
    double re_s = 0.0, fn_s = 0.0, ntot = 0.0;
    for (int t = 0; t < Lt; t++)
        for (int x = 0; x < Ls; x++)
            for (int y = 0; y < Ls; y++)
                for (int z = 0; z < Ls; z++) {
                    int s = sidx4(t, x, y, z, Ls);
                    for (int mu = 0; mu < 4; mu++) {
                        for (int nu = mu + 1; nu < 4; nu++) {
                            int s1 = shift4(t, x, y, z, mu, +1, Ls, Lt);
                            int s2 = shift4(t, x, y, z, nu, +1, Ls, Lt);
                            G4 a = g_mul(grp, U[s*4+mu], U[s1*4+nu]);
                            G4 c = g_mul(grp, g_inv(grp, U[s2*4+mu]), g_inv(grp, U[s*4+nu]));
                            G4 p = g_mul(grp, a, c);
                            if (mu == 1 && nu == 2) P12[s] = p;
                            if (grp == 2) {
                                if (p.q[2] < 0.0) fn_s += 1.0;
                                else re_s += p.q[0];
                            } else re_s += p.q[0];
                            ntot += 1.0;
                        }
                    }
                }
    plaq_stats[0] = re_s / ntot;
    plaq_stats[1] = fn_s / ntot;
}

/* Measure all 6 transport variants on ONE configuration */
static void measure_all_6_variants(
    int grp, const G4 *U, int Ls, int Lt, double b, double alpha_ape,
    int n_cnt, const int *n_list,
    double *mq_6, double *lc_6, double *p0_6, double plaq_stats[2],
    G4 *P12_buf, G4 *U_a, G4 *U_b, double *Qf_buf, double *Qb_buf
) {
    int V4 = Lt * Ls * Ls * Ls;
    compute_bare_p12(grp, U, Ls, Lt, P12_buf, plaq_stats);

    /* v = 0: bare */
    measure_maxwell_with_transport(grp, P12_buf, U, Ls, Lt, b, n_cnt, n_list,
                                   mq_6, lc_6, p0_6, Qf_buf, Qb_buf);
    if (grp == 1) {
        /* U(1): transport cancels identically; copy v=0 to v=1..5 (verified in ST2!) */
        for (int v = 1; v < N_VAR; v++) {
            memcpy(mq_6 + v * n_cnt, mq_6, (size_t)n_cnt * sizeof(double));
            memcpy(lc_6 + v * n_cnt * 5, lc_6, (size_t)n_cnt * 5 * sizeof(double));
            memcpy(p0_6 + v * n_cnt * 5, p0_6, (size_t)n_cnt * 5 * sizeof(double));
        }
        return;
    }

    /* 3D spatial APE chain: 2, 5, 10 steps (v = 1, 2, 3) */
    memcpy(U_a, U, (size_t)V4 * 4 * sizeof(G4));
    const G4 *src = U_a; G4 *dst = U_b;
    for (int step = 1; step <= 10; step++) {
        ape_smear_step(grp, src, dst, Ls, Lt, alpha_ape, 0);
        const G4 *tmp = src; src = dst; dst = (G4 *)tmp;
        int v_idx = (step == 2) ? 1 : ((step == 5) ? 2 : ((step == 10) ? 3 : -1));
        if (v_idx > 0) {
            measure_maxwell_with_transport(grp, P12_buf, src, Ls, Lt, b, n_cnt, n_list,
                                           mq_6 + v_idx * n_cnt,
                                           lc_6 + v_idx * n_cnt * 5,
                                           p0_6 + v_idx * n_cnt * 5, Qf_buf, Qb_buf);
        }
    }

    /* 4D isotropic APE chain: 2, 5 steps (v = 4, 5) */
    memcpy(U_a, U, (size_t)V4 * 4 * sizeof(G4));
    src = U_a; dst = U_b;
    for (int step = 1; step <= 5; step++) {
        ape_smear_step(grp, src, dst, Ls, Lt, alpha_ape, 1);
        const G4 *tmp = src; src = dst; dst = (G4 *)tmp;
        int v_idx = (step == 2) ? 4 : ((step == 5) ? 5 : -1);
        if (v_idx > 0) {
            measure_maxwell_with_transport(grp, P12_buf, src, Ls, Lt, b, n_cnt, n_list,
                                           mq_6 + v_idx * n_cnt,
                                           lc_6 + v_idx * n_cnt * 5,
                                           p0_6 + v_idx * n_cnt * 5, Qf_buf, Qb_buf);
        }
    }
}

/* Self-test ST2: Gauge invariance of ALL 6 smeared-transport variants + U(1) exact path-invariance! */
void st2_smeared_gauge_check(
    int grp, int Ls, int Lt, double b, double alpha_ape, uint64_t seed,
    int n_cnt, const int *n_list, double *max_diff_out, double *u1_smear_diff_out
) {
    rng_t rng;
    rng_seed(&rng, seed);
    int V4 = Lt * Ls * Ls * Ls;
    G4 *U = (G4 *)malloc((size_t)V4 * 4 * sizeof(G4));
    G4 *Ug = (G4 *)malloc((size_t)V4 * 4 * sizeof(G4));
    G4 *Gv = (G4 *)malloc((size_t)V4 * sizeof(G4));
    G4 *P12 = (G4 *)malloc((size_t)V4 * sizeof(G4));
    G4 *Ua = (G4 *)malloc((size_t)V4 * 4 * sizeof(G4));
    G4 *Ub = (G4 *)malloc((size_t)V4 * 4 * sizeof(G4));
    double *Qf = (double *)malloc((size_t)n_cnt * (size_t)V4 * sizeof(double));
    double *Qb = (double *)malloc((size_t)n_cnt * (size_t)Lt * sizeof(double));

    for (int i = 0; i < V4 * 4; i++) U[i] = g_haar(grp, &rng);
    for (int sw = 0; sw < 5; sw++) sweep_4d(grp, U, Ls, Lt, b, &rng, 0);

    double mq1[N_VAR * 8], lc1[N_VAR * 40], p01[N_VAR * 40], ps1[2];
    double mq2[N_VAR * 8], lc2[N_VAR * 40], p02[N_VAR * 40], ps2[2];
    measure_all_6_variants(grp, U, Ls, Lt, b, alpha_ape, n_cnt, n_list, mq1, lc1, p01, ps1, P12, Ua, Ub, Qf, Qb);

    /* Explicit check for U(1) that actual 3D-APE smearing changes nothing */
    double u1d = 0.0;
    if (grp == 1) {
        ape_smear_step(1, U, Ua, Ls, Lt, alpha_ape, 0);
        double mqt[8], lct[40], p0t[40];
        measure_maxwell_with_transport(1, P12, Ua, Ls, Lt, b, n_cnt, n_list, mqt, lct, p0t, Qf, Qb);
        for (int i = 0; i < n_cnt; i++) {
            double d = fabs(mqt[i] - mq1[i]); if (d > u1d) u1d = d;
            for (int k = 0; k < 5; k++) {
                double d1 = fabs(lct[i*5+k] - lc1[i*5+k]); if (d1 > u1d) u1d = d1;
            }
        }
    }
    *u1_smear_diff_out = u1d;

    for (int s = 0; s < V4; s++) Gv[s] = g_haar(grp, &rng);
    for (int t = 0; t < Lt; t++)
        for (int x = 0; x < Ls; x++)
            for (int y = 0; y < Ls; y++)
                for (int z = 0; z < Ls; z++) {
                    int s = sidx4(t, x, y, z, Ls);
                    for (int mu = 0; mu < 4; mu++) {
                        int sn = shift4(t, x, y, z, mu, +1, Ls, Lt);
                        Ug[s*4+mu] = g_mul(grp, g_mul(grp, Gv[s], U[s*4+mu]), g_inv(grp, Gv[sn]));
                    }
                }
    measure_all_6_variants(grp, Ug, Ls, Lt, b, alpha_ape, n_cnt, n_list, mq2, lc2, p02, ps2, P12, Ua, Ub, Qf, Qb);

    double md = 0.0;
    for (int v = 0; v < N_VAR; v++) {
        for (int i = 0; i < n_cnt; i++) {
            double d = fabs(mq1[v*n_cnt+i] - mq2[v*n_cnt+i]); if (d > md) md = d;
            for (int k = 0; k < 5; k++) {
                double d1 = fabs(lc1[(v*n_cnt+i)*5+k] - lc2[(v*n_cnt+i)*5+k]); if (d1 > md) md = d1;
                double d2 = fabs(p01[(v*n_cnt+i)*5+k] - p02[(v*n_cnt+i)*5+k]); if (d2 > md) md = d2;
            }
        }
    }
    *max_diff_out = md;
    free(U); free(Ug); free(Gv); free(P12); free(Ua); free(Ub); free(Qf); free(Qb);
}

/* Main Production 4D Chain Runner for Exp 2 */
void run_smeared_maxwell_chain(
    int grp, int Ls, int Lt, double b, double alpha_ape, uint64_t seed, int start_cold,
    int n_therm, int n_meas, int n_sep, int n_or,
    int n_cnt, const int *n_list,
    double *mean_Q_out,       /* [6 * n_cnt] */
    double *loc_corr_out,     /* [6 * n_cnt * 5] */
    double *p0_corr_out,      /* [6 * n_cnt * 5] */
    double *plaq_stats_out    /* [2] */
) {
    rng_t rng;
    rng_seed(&rng, seed);
    int V4 = Lt * Ls * Ls * Ls;
    G4 *U = (G4 *)malloc((size_t)V4 * 4 * sizeof(G4));
    G4 *P12 = (G4 *)malloc((size_t)V4 * sizeof(G4));
    G4 *Ua = (G4 *)malloc((size_t)V4 * 4 * sizeof(G4));
    G4 *Ub = (G4 *)malloc((size_t)V4 * 4 * sizeof(G4));
    double *Qf = (double *)malloc((size_t)n_cnt * (size_t)V4 * sizeof(double));
    double *Qb = (double *)malloc((size_t)n_cnt * (size_t)Lt * sizeof(double));

    for (int i = 0; i < V4 * 4; i++) U[i] = start_cold ? g_id(grp) : g_haar(grp, &rng);
    for (int sw = 0; sw < n_therm; sw++) {
        sweep_4d(grp, U, Ls, Lt, b, &rng, 0);
        for (int r = 0; r < n_or; r++) sweep_4d(grp, U, Ls, Lt, b, &rng, 1);
    }

    memset(mean_Q_out, 0, (size_t)N_VAR * (size_t)n_cnt * sizeof(double));
    memset(loc_corr_out, 0, (size_t)N_VAR * (size_t)n_cnt * 5 * sizeof(double));
    memset(p0_corr_out, 0, (size_t)N_VAR * (size_t)n_cnt * 5 * sizeof(double));
    plaq_stats_out[0] = 0.0; plaq_stats_out[1] = 0.0;

    double mq[N_VAR * 8], lc[N_VAR * 40], p0[N_VAR * 40], ps[2];
    for (int im = 0; im < n_meas; im++) {
        for (int sp = 0; sp < n_sep; sp++) {
            sweep_4d(grp, U, Ls, Lt, b, &rng, 0);
            for (int r = 0; r < n_or; r++) sweep_4d(grp, U, Ls, Lt, b, &rng, 1);
        }
        measure_all_6_variants(grp, U, Ls, Lt, b, alpha_ape, n_cnt, n_list, mq, lc, p0, ps, P12, Ua, Ub, Qf, Qb);
        for (int i = 0; i < N_VAR * n_cnt; i++) mean_Q_out[i] += mq[i];
        for (int i = 0; i < N_VAR * n_cnt * 5; i++) {
            loc_corr_out[i] += lc[i];
            p0_corr_out[i] += p0[i];
        }
        plaq_stats_out[0] += ps[0];
        plaq_stats_out[1] += ps[1];
    }

    double inv_m = 1.0 / (double)n_meas;
    for (int i = 0; i < N_VAR * n_cnt; i++) mean_Q_out[i] *= inv_m;
    for (int i = 0; i < N_VAR * n_cnt * 5; i++) {
        loc_corr_out[i] *= inv_m;
        p0_corr_out[i] *= inv_m;
    }
    plaq_stats_out[0] *= inv_m;
    plaq_stats_out[1] *= inv_m;

    free(U); free(P12); free(Ua); free(Ub); free(Qf); free(Qb);
}
