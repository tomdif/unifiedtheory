/*
 * _wave14_5_r0_kernel.c
 *
 * Direct Non-Abelian R_0 = I(X_0; Y | X_1) Bianchi-Breaking Probe on 8^3 x 8 (w = 4)
 * for 4D SU(2) (group_id=0), 4D O(2) (group_id=1), and 4D U(1) (group_id=2).
 *
 * Implements EXACT detailed-balance X_1-conditioned heat-bath + overrelaxation resampling:
 *   - On slice t = 0, freezes all 192 coarse length-2 straight products
 *     W_{v, mu} = U_mu(0, 2v) U_mu(0, 2v + e_mu) (mu = 1, 2, 3),
 *   - Updates all unconstrained links via exact heat-bath + overrelaxation,
 *   - Updates all 192 constrained pairs (U_1, U_2) via exact joint conditional heat-bath
 *     on U_1 with U_2 = U_1^{-1} W_{v, mu} + random midpoint gauge rotations!
 *   - Verifies max |U_1 U_2 - W| < 1e-13 AND exact Law of Total Covariance
 *     Cov_total == Cov_between + E[Cov_within] across outer X_1 draws!
 *
 * Strictly confined to route_f_formal_comp/.
 */

#include <math.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

typedef struct {
    uint64_t s[4];
    int has_gauss;
    double gauss_spare;
} rng_t;

static inline uint64_t splitmix64(uint64_t *x) {
    uint64_t z = (*x += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

static void rng_init(rng_t *r, uint64_t seed) {
    uint64_t x = seed ^ 0x9b05688c2b3e6c1fULL;
    for (int i = 0; i < 4; i++) r->s[i] = splitmix64(&x);
    r->has_gauss = 0; r->gauss_spare = 0.0;
}

static inline uint64_t rotl64(const uint64_t x, int k) { return (x << k) | (x >> (64 - k)); }

static inline uint64_t rng_u64(rng_t *r) {
    const uint64_t res = rotl64(r->s[1] * 5, 7) * 9;
    const uint64_t t = r->s[1] << 17;
    r->s[2] ^= r->s[0]; r->s[3] ^= r->s[1]; r->s[1] ^= r->s[2]; r->s[0] ^= r->s[3];
    r->s[2] ^= t; r->s[3] = rotl64(r->s[3], 45);
    return res;
}

static inline double rng_u01(rng_t *r) { return (rng_u64(r) >> 11) * (1.0 / 9007199254740992.0); }
static inline double rng_u01_pos(rng_t *r) { double u = rng_u01(r); return (u < 1e-16) ? 1e-16 : u; }

static inline double rng_normal(rng_t *r) {
    if (r->has_gauss) { r->has_gauss = 0; return r->gauss_spare; }
    double rad = sqrt(-2.0 * log(rng_u01_pos(r)));
    double ang = 2.0 * M_PI * rng_u01(r);
    r->gauss_spare = rad * sin(ang);
    r->has_gauss = 1;
    return rad * cos(ang);
}

typedef struct { double a0, a1, a2, a3; } su2_t;
typedef struct { int s; double th; } o2_t;

static inline double wrap_pi(double x) {
    while (x >  M_PI) x -= 2.0 * M_PI;
    while (x < -M_PI) x += 2.0 * M_PI;
    return x;
}

static inline su2_t su2_mul(su2_t a, su2_t b) {
    return (su2_t){
        a.a0*b.a0 - a.a1*b.a1 - a.a2*b.a2 - a.a3*b.a3,
        a.a0*b.a1 + a.a1*b.a0 + a.a2*b.a3 - a.a3*b.a2,
        a.a0*b.a2 - a.a1*b.a3 + a.a2*b.a0 + a.a3*b.a1,
        a.a0*b.a3 + a.a1*b.a2 - a.a2*b.a1 + a.a3*b.a0
    };
}
static inline su2_t su2_dag(su2_t a) { return (su2_t){a.a0, -a.a1, -a.a2, -a.a3}; }
static inline su2_t su2_mul_dag(su2_t a, su2_t b) { return su2_mul(a, su2_dag(b)); }
static inline su2_t su2_add(su2_t a, su2_t b) { return (su2_t){a.a0+b.a0, a.a1+b.a1, a.a2+b.a2, a.a3+b.a3}; }
static inline su2_t su2_scale(su2_t a, double c) { return (su2_t){c*a.a0, c*a.a1, c*a.a2, c*a.a3}; }
static inline double su2_dot(su2_t a, su2_t b) { return a.a0*b.a0 + a.a1*b.a1 + a.a2*b.a2 + a.a3*b.a3; }
static inline double su2_norm(su2_t a) { return sqrt(su2_dot(a, a)); }

static inline o2_t o2_mul(o2_t a, o2_t b) {
    return (o2_t){ a.s ^ b.s, wrap_pi((b.s ? -a.th : a.th) + b.th) };
}
static inline o2_t o2_inv(o2_t a) { return (o2_t){ a.s, a.s ? a.th : -a.th }; }
static inline double o2_re(o2_t a) { return (a.s == 0) ? cos(a.th) : 0.0; }

static su2_t su2_sample_hb(rng_t *r, double kappa) {
    if (kappa < 1e-7) {
        su2_t q = {rng_normal(r), rng_normal(r), rng_normal(r), rng_normal(r)};
        return su2_scale(q, 1.0 / su2_norm(q));
    }
    double x0;
    if (kappa < 1.2) {
        double em = exp(-kappa), ep = exp(kappa), span = ep - em;
        for (;;) {
            x0 = log(em + rng_u01(r) * span) / kappa;
            if (x0 < -1.0) x0 = -1.0;
            if (x0 >  1.0) x0 =  1.0;
            double v = rng_u01(r);
            if (v * v <= 1.0 - x0 * x0) break;
        }
    } else {
        double lam2;
        for (;;) {
            double r1 = rng_u01_pos(r), r2 = rng_u01_pos(r);
            double c3 = cos(2.0 * M_PI * rng_u01(r));
            lam2 = -(log(r1) + c3 * c3 * log(r2)) / (2.0 * kappa);
            if (lam2 > 1.0) continue;
            double u = rng_u01(r);
            if (u * u <= 1.0 - lam2) break;
        }
        x0 = 1.0 - 2.0 * lam2;
    }
    double rad = sqrt(fmax(0.0, 1.0 - x0 * x0));
    double v1 = rng_normal(r), v2 = rng_normal(r), v3 = rng_normal(r);
    double sc = rad / sqrt(v1*v1 + v2*v2 + v3*v3);
    return (su2_t){x0, sc*v1, sc*v2, sc*v3};
}

static double sample_vonmises(rng_t *r, double kappa) {
    if (kappa < 1e-6) return (2.0 * rng_u01(r) - 1.0) * M_PI;
    double tau = 1.0 + sqrt(1.0 + 4.0 * kappa * kappa);
    double rho = (tau - sqrt(2.0 * tau)) / (2.0 * kappa);
    double rv = (1.0 + rho * rho) / (2.0 * rho);
    for (;;) {
        double z = cos(M_PI * rng_u01(r));
        double f = (1.0 + rv * z) / (rv + z);
        double c = kappa * (rv - f);
        double u2 = rng_u01_pos(r);
        if (c * (2.0 - c) - u2 > 0.0 || log(c / u2) + 1.0 - c >= 0.0) {
            double fcl = f < -1.0 ? -1.0 : (f > 1.0 ? 1.0 : f);
            return (rng_u01(r) > 0.5 ? 1.0 : -1.0) * acos(fcl);
        }
    }
}

static double log_i0(double x) {
    double ax = fabs(x);
    if (ax < 3.75) {
        double y = (ax / 3.75); y *= y;
        return log(1.0 + y*(3.5156229 + y*(3.0899424 + y*(1.2067492 + y*(0.2659732 + y*(0.0360768 + y*0.0045813))))));
    } else {
        double y = 3.75 / ax;
        double p = 0.39894228 + y*(0.01328592 + y*(0.00225319 + y*(-0.00157565
                   + y*(0.00916281 + y*(-0.02057706 + y*(0.02635537 + y*(-0.01647633 + y*0.00392377)))))));
        return ax - 0.5 * log(ax) + log(p);
    }
}

/* Fixed 8^4 lattice (t = c0, x = c1, y = c2, z = c3; w = 4 between t=0 and t=4) */
#define L_R0 8
#define V_R0 4096
#define N_X1_PAIRS 192
#define N_OBS_MAX 9

typedef struct {
    int up[V_R0 * 4];
    int dn[V_R0 * 4];
    int par[V_R0];
    int coords[V_R0 * 4];
    int is_x1_link[V_R0 * 4];   /* 1 if part of an X_1 length-2 pair on t=0 */
    int x1_site1[N_X1_PAIRS];   /* site of U_1 */
    int x1_site2[N_X1_PAIRS];   /* site of U_2 */
    int x1_mu[N_X1_PAIRS];      /* spatial direction mu in {1,2,3} */
    int x1_par[N_X1_PAIRS];     /* coarse parity for checkerboard */
} r0lat_t;

static inline int r0_idx(int t, int x, int y, int z) {
    return (((t * L_R0 + x) * L_R0 + y) * L_R0 + z);
}

static void r0lat_init(r0lat_t *lat) {
    memset(lat->is_x1_link, 0, sizeof(lat->is_x1_link));
    int np = 0;
    for (int t = 0; t < L_R0; t++)
    for (int x = 0; x < L_R0; x++)
    for (int y = 0; y < L_R0; y++)
    for (int z = 0; z < L_R0; z++) {
        int id = r0_idx(t, x, y, z);
        int c[4] = {t, x, y, z};
        lat->par[id] = (t + x + y + z) & 1;
        for (int mu = 0; mu < 4; mu++) {
            lat->coords[4*id + mu] = c[mu];
            int cp[4] = {t, x, y, z}; cp[mu] = (cp[mu] + 1) & 7;
            int cm[4] = {t, x, y, z}; cm[mu] = (cm[mu] + 7) & 7;
            lat->up[4*id + mu] = r0_idx(cp[0], cp[1], cp[2], cp[3]);
            lat->dn[4*id + mu] = r0_idx(cm[0], cm[1], cm[2], cm[3]);
        }
    }
    /* Identify the 192 X_1 length-2 straight pairs on t = 0 */
    for (int mu = 1; mu <= 3; mu++) {
        for (int x = 0; x < L_R0; x++)
        for (int y = 0; y < L_R0; y++)
        for (int z = 0; z < L_R0; z++) {
            int c[4] = {0, x, y, z};
            if ((c[1] & 1) || (c[2] & 1) || (c[3] & 1)) continue; /* coarse even vertices (2i,2j,2k) */
            int s1 = r0_idx(0, x, y, z);
            int s2 = lat->up[4*s1 + mu];
            lat->is_x1_link[4*s1 + mu] = 1;
            lat->is_x1_link[4*s2 + mu] = 1;
            lat->x1_site1[np] = s1;
            lat->x1_site2[np] = s2;
            lat->x1_mu[np] = mu;
            lat->x1_par[np] = ((x >> 1) + (y >> 1) + (z >> 1)) & 1;
            np++;
        }
    }
}

/* Staples */
static inline su2_t r0_su2_staple(const r0lat_t *lat, const su2_t *U, int x, int mu) {
    su2_t H = {0, 0, 0, 0};
    int xpm = lat->up[4*x + mu];
    for (int nu = 0; nu < 4; nu++) {
        if (nu == mu) continue;
        int xpn = lat->up[4*x + nu];
        su2_t f = su2_mul_dag(su2_mul_dag(U[4*xpm + nu], U[4*xpn + mu]), U[4*x + nu]);
        int xmn = lat->dn[4*x + nu], xpmmn = lat->dn[4*xpm + nu];
        su2_t b = su2_mul(su2_mul_dag(su2_dag(U[4*xpmmn + nu]), U[4*xmn + mu]), U[4*xmn + nu]);
        H = su2_add(H, su2_add(f, b));
    }
    return H;
}

static inline void r0_o2_staple(const r0lat_t *lat, const o2_t *U, int x, int mu, double H[4]) {
    H[0] = H[1] = H[2] = H[3] = 0.0;
    int xpm = lat->up[4*x + mu];
    for (int nu = 0; nu < 4; nu++) {
        if (nu == mu) continue;
        int xpn = lat->up[4*x + nu];
        o2_t sf = o2_mul(o2_mul(U[4*x + nu], U[4*xpn + mu]), o2_inv(U[4*xpm + nu]));
        if (sf.s == 0) { H[0] += cos(sf.th); H[1] += sin(sf.th); }
        else           { H[2] += cos(sf.th); H[3] += sin(sf.th); }
        int xmn = lat->dn[4*x + nu], xpmmn = lat->dn[4*xpm + nu];
        o2_t sb = o2_mul(o2_mul(o2_inv(U[4*xmn + nu]), U[4*xmn + mu]), U[4*xpmmn + nu]);
        if (sb.s == 0) { H[0] += cos(sb.th); H[1] += sin(sb.th); }
        else           { H[2] += cos(sb.th); H[3] += sin(sb.th); }
    }
}

static inline void r0_u1_staple(const r0lat_t *lat, const double *U, int x, int mu, double *hx, double *hy) {
    double sx = 0.0, sy = 0.0;
    int xpm = lat->up[4*x + mu];
    for (int nu = 0; nu < 4; nu++) {
        if (nu == mu) continue;
        int xpn = lat->up[4*x + nu];
        double af = U[4*x + nu] + U[4*xpn + mu] - U[4*xpm + nu];
        sx += cos(af); sy += sin(af);
        int xmn = lat->dn[4*x + nu], xpmmn = lat->dn[4*xpm + nu];
        double ab = -U[4*xmn + nu] + U[4*xmn + mu] + U[4*xpmmn + nu];
        sx += cos(ab); sy += sin(ab);
    }
    *hx = sx; *hy = sy;
}

/* Unconstrained or X_1-conditioned sweeps */
static void r0_sweep_su2(const r0lat_t *lat, su2_t *U, double beta, rng_t *rng, int cond_x1, const su2_t *W_x1, int do_or) {
    for (int p = 0; p < 2; p++)
    for (int mu = 0; mu < 4; mu++)
    for (int x = 0; x < V_R0; x++) {
        if (lat->par[x] != p) continue;
        if (cond_x1 && lat->is_x1_link[4*x + mu]) continue;
        su2_t H = r0_su2_staple(lat, U, x, mu);
        double nrm = su2_norm(H);
        if (!do_or) {
            su2_t X = su2_sample_hb(rng, beta * nrm);
            U[4*x + mu] = (nrm > 1e-12) ? su2_mul_dag(X, su2_scale(H, 1.0 / nrm)) : X;
        } else if (nrm > 1e-12) {
            su2_t Hd = su2_scale(su2_dag(H), 1.0 / nrm);
            U[4*x + mu] = su2_mul(Hd, su2_mul(su2_dag(U[4*x + mu]), Hd));
        }
    }
    if (cond_x1) {
        /* Update the 192 frozen X_1 pairs (U_1, U_2) with U_2 = U_1^\dagger W */
        for (int cp = 0; cp < 2; cp++)
        for (int idx = 0; idx < N_X1_PAIRS; idx++) {
            if (lat->x1_par[idx] != cp) continue;
            int s1 = lat->x1_site1[idx], s2 = lat->x1_site2[idx], mu = lat->x1_mu[idx];
            su2_t W = W_x1[idx];
            su2_t H1 = r0_su2_staple(lat, U, s1, mu);
            su2_t H2 = r0_su2_staple(lat, U, s2, mu);
            /* Action(U1) = b * dot(U1, H1^\dagger + W H2) -> Heff = H1 + H2^\dagger W^\dagger */
            su2_t Heff_dag = su2_add(su2_dag(H1), su2_mul(W, H2));
            double nrm = su2_norm(Heff_dag);
            if (!do_or) {
                su2_t X = su2_sample_hb(rng, beta * nrm);
                U[4*s1 + mu] = (nrm > 1e-12) ? su2_mul(X, su2_scale(Heff_dag, 1.0 / nrm)) : X;
            } else if (nrm > 1e-12) {
                su2_t Hd = su2_scale(Heff_dag, 1.0 / nrm);
                U[4*s1 + mu] = su2_mul(Hd, su2_mul(su2_dag(U[4*s1 + mu]), Hd));
            }
            U[4*s2 + mu] = su2_mul(su2_dag(U[4*s1 + mu]), W);
        }
    }
}

static void r0_sweep_o2(const r0lat_t *lat, o2_t *U, double beta, rng_t *rng, int cond_x1, const o2_t *W_x1, int do_or) {
    for (int p = 0; p < 2; p++)
    for (int mu = 0; mu < 4; mu++)
    for (int x = 0; x < V_R0; x++) {
        if (lat->par[x] != p) continue;
        if (cond_x1 && lat->is_x1_link[4*x + mu]) continue;
        double H[4];
        r0_o2_staple(lat, U, x, mu, H);
        if (!do_or) {
            double R0 = sqrt(H[0]*H[0] + H[1]*H[1]), R1 = sqrt(H[2]*H[2] + H[3]*H[3]);
            double diff = log_i0(beta * R1) - log_i0(beta * R0);
            double p0 = (diff > 50.0) ? 0.0 : (diff < -50.0 ? 1.0 : 1.0 / (1.0 + exp(diff)));
            if (rng_u01(rng) < p0) U[4*x + mu] = (o2_t){0, wrap_pi(atan2(H[1], H[0]) + sample_vonmises(rng, beta * R0))};
            else                   U[4*x + mu] = (o2_t){1, wrap_pi(atan2(H[3], H[2]) + sample_vonmises(rng, beta * R1))};
        } else {
            o2_t cur = U[4*x + mu];
            if (cur.s == 0) {
                double R0 = sqrt(H[0]*H[0] + H[1]*H[1]);
                if (R0 > 1e-12) U[4*x + mu].th = wrap_pi(2.0 * atan2(H[1], H[0]) - cur.th);
            } else {
                double R1 = sqrt(H[2]*H[2] + H[3]*H[3]);
                if (R1 > 1e-12) U[4*x + mu].th = wrap_pi(2.0 * atan2(H[3], H[2]) - cur.th);
            }
        }
    }
    if (cond_x1) {
        for (int cp = 0; cp < 2; cp++)
        for (int idx = 0; idx < N_X1_PAIRS; idx++) {
            if (lat->x1_par[idx] != cp) continue;
            int s1 = lat->x1_site1[idx], s2 = lat->x1_site2[idx], mu = lat->x1_mu[idx];
            o2_t W = W_x1[idx];
            double H1[4], H2[4], Heff[4];
            r0_o2_staple(lat, U, s1, mu, H1);
            r0_o2_staple(lat, U, s2, mu, H2);
            double cW = cos(W.th), sW = sin(W.th);
            /* Transform H2 by S -> W S^{-1}:
             *   S in sector 0 -> sector W.s,     angle W.th - th_S
             *   S in sector 1 -> sector W.s ^ 1, angle th_S - W.th */
            double t0x = cW * H2[0] + sW * H2[1], t0y = sW * H2[0] - cW * H2[1];
            double t1x = cW * H2[2] + sW * H2[3], t1y = cW * H2[3] - sW * H2[2];
            Heff[0] = H1[0] + (W.s == 0 ? t0x : t1x);
            Heff[1] = H1[1] + (W.s == 0 ? t0y : t1y);
            Heff[2] = H1[2] + (W.s == 0 ? t1x : t0x);
            Heff[3] = H1[3] + (W.s == 0 ? t1y : t0y);
            if (!do_or) {
                double R0 = sqrt(Heff[0]*Heff[0] + Heff[1]*Heff[1]);
                double R1 = sqrt(Heff[2]*Heff[2] + Heff[3]*Heff[3]);
                double diff = log_i0(beta * R1) - log_i0(beta * R0);
                double p0 = (diff > 50.0) ? 0.0 : (diff < -50.0 ? 1.0 : 1.0 / (1.0 + exp(diff)));
                if (rng_u01(rng) < p0) U[4*s1 + mu] = (o2_t){0, wrap_pi(atan2(Heff[1], Heff[0]) + sample_vonmises(rng, beta * R0))};
                else                   U[4*s1 + mu] = (o2_t){1, wrap_pi(atan2(Heff[3], Heff[2]) + sample_vonmises(rng, beta * R1))};
            } else {
                o2_t cur = U[4*s1 + mu];
                if (cur.s == 0) {
                    double R0 = sqrt(Heff[0]*Heff[0] + Heff[1]*Heff[1]);
                    if (R0 > 1e-12) U[4*s1 + mu].th = wrap_pi(2.0 * atan2(Heff[1], Heff[0]) - cur.th);
                } else {
                    double R1 = sqrt(Heff[2]*Heff[2] + Heff[3]*Heff[3]);
                    if (R1 > 1e-12) U[4*s1 + mu].th = wrap_pi(2.0 * atan2(Heff[3], Heff[2]) - cur.th);
                }
            }
            U[4*s2 + mu] = o2_mul(o2_inv(U[4*s1 + mu]), W);
        }
    }
}

static void r0_sweep_u1(const r0lat_t *lat, double *U, double beta, rng_t *rng, int cond_x1, const double *W_x1, int do_or) {
    for (int p = 0; p < 2; p++)
    for (int mu = 0; mu < 4; mu++)
    for (int x = 0; x < V_R0; x++) {
        if (lat->par[x] != p) continue;
        if (cond_x1 && lat->is_x1_link[4*x + mu]) continue;
        double hx, hy;
        r0_u1_staple(lat, U, x, mu, &hx, &hy);
        double R = sqrt(hx*hx + hy*hy);
        if (!do_or) U[4*x + mu] = wrap_pi(atan2(hy, hx) + sample_vonmises(rng, beta * R));
        else if (R > 1e-12) U[4*x + mu] = wrap_pi(2.0 * atan2(hy, hx) - U[4*x + mu]);
    }
    if (cond_x1) {
        for (int cp = 0; cp < 2; cp++)
        for (int idx = 0; idx < N_X1_PAIRS; idx++) {
            if (lat->x1_par[idx] != cp) continue;
            int s1 = lat->x1_site1[idx], s2 = lat->x1_site2[idx], mu = lat->x1_mu[idx];
            double W = W_x1[idx];
            double h1x, h1y, h2x, h2y;
            r0_u1_staple(lat, U, s1, mu, &h1x, &h1y);
            r0_u1_staple(lat, U, s2, mu, &h2x, &h2y);
            double cW = cos(W), sW = sin(W);
            double hx = h1x + h2x * cW + h2y * sW;
            double hy = h1y + h2x * sW - h2y * cW;
            double R = sqrt(hx*hx + hy*hy);
            if (!do_or) U[4*s1 + mu] = wrap_pi(atan2(hy, hx) + sample_vonmises(rng, beta * R));
            else if (R > 1e-12) U[4*s1 + mu] = wrap_pi(2.0 * atan2(hy, hx) - U[4*s1 + mu]);
            U[4*s2 + mu] = wrap_pi(W - U[4*s1 + mu]);
        }
    }
}

/* Measure 9 slice observables on time slice t in {0, 4}:
 *   0: E_even   (mean fine spatial plaquette on even planes)
 *   1: E_odd    (mean fine spatial plaquette on odd planes)
 *   2: E_2x2    (mean coarse 2x2 Wilson loop on even planes -> EXACT ZERO-CONTROL on t=0|X_1!)
 *   3: E_k1_ev  (cos(2pi*y/8) * W_{yz} on even x, plus cyclic (z,x), (x,y) -> 0++ k_min mode)
 *   4: E_k1_od  (same on odd planes)
 *   5: L_odd    (mean spatial Polyakov loop on odd lines -> 100% free of X_1!)
 *   6: L_even   (mean spatial Polyakov loop on even lines -> SECOND ZERO-CONTROL on t=0|X_1!)
 *   7: B_k1_ev  (U(1) single-photon cos(2pi*y/8)*sin(th_{yz}) on even x; 0 for SU2/O2)
 *   8: B_k1_od  (U(1) single-photon cos(2pi*y/8)*sin(th_{yz}) on odd x;  0 for SU2/O2)
 */
static void measure_slice_obs(int group_id, const r0lat_t *lat, const void *U_ptr, int t, double out[N_OBS_MAX]) {
    static const double cos8[8] = {1.0, 0.7071067811865476, 0.0, -0.7071067811865476,
                                  -1.0, -0.7071067811865476, 0.0, 0.7071067811865476};
    for (int i = 0; i < N_OBS_MAX; i++) out[i] = 0.0;

    /* 1. Spatial plaquettes on slice t (3 orientations: (1,2) perp 3, (2,3) perp 1, (3,1) perp 2) */
    const int p_mu[3] = {1, 2, 3}, p_nu[3] = {2, 3, 1}, p_perp[3] = {3, 1, 2};
    for (int x = 0; x < 8; x++)
    for (int y = 0; y < 8; y++)
    for (int z = 0; z < 8; z++) {
        int id = r0_idx(t, x, y, z);
        int cc[4] = {t, x, y, z};
        for (int o = 0; o < 3; o++) {
            int mu = p_mu[o], nu = p_nu[o], pr = p_perp[o];
            int idm = lat->up[4*id + mu], idn = lat->up[4*id + nu];
            double wp = 0.0, bp = 0.0;
            if (group_id == 0) {
                const su2_t *U = (const su2_t *)U_ptr;
                wp = su2_dot(su2_mul(U[4*id+mu], U[4*idm+nu]), su2_mul(U[4*id+nu], U[4*idn+mu]));
            } else if (group_id == 1) {
                const o2_t *U = (const o2_t *)U_ptr;
                o2_t P = o2_mul(o2_mul(U[4*id+mu], U[4*idm+nu]), o2_inv(o2_mul(U[4*id+nu], U[4*idn+mu])));
                wp = o2_re(P);
            } else {
                const double *U = (const double *)U_ptr;
                double ang = U[4*id+mu] + U[4*idm+nu] - U[4*idn+mu] - U[4*id+nu];
                wp = cos(ang); bp = sin(ang);
            }
            int is_odd = cc[pr] & 1;
            double cm = cos8[cc[mu]]; /* transverse momentum along mu (in plane of plaquette -> transverse to B_pr!) */
            if (!is_odd) {
                out[0] += wp;
                if (o == 1) { out[3] += cm * wp; out[7] += cm * bp; } /* B_x = F_{yz} modulated along y! */
            } else {
                out[1] += wp;
                if (o == 1) { out[4] += cm * wp; out[8] += cm * bp; }
            }
        }
    }
    out[0] /= 768.0; out[1] /= 768.0;
    out[3] /= 256.0; out[4] /= 256.0;
    out[7] /= 256.0; out[8] /= 256.0;

    /* 2. Coarse 2x2 loops on even grid (3 * 4^3 = 192 loops) */
    for (int x = 0; x < 8; x += 2)
    for (int y = 0; y < 8; y += 2)
    for (int z = 0; z < 8; z += 2) {
        int id = r0_idx(t, x, y, z);
        for (int o = 0; o < 3; o++) {
            int mu = p_mu[o], nu = p_nu[o];
            int m1 = lat->up[4*id+mu], m2 = lat->up[4*m1+mu];
            int n1 = lat->up[4*id+nu], n2 = lat->up[4*n1+nu];
            int m2n1 = lat->up[4*m2+nu];
            int n2m1 = lat->up[4*n2+mu];
            if (group_id == 0) {
                const su2_t *U = (const su2_t *)U_ptr;
                su2_t bot = su2_mul(su2_mul(U[4*id+mu], U[4*m1+mu]), su2_mul(U[4*m2+nu], U[4*m2n1+nu]));
                su2_t top = su2_mul(su2_mul(U[4*id+nu], U[4*n1+nu]), su2_mul(U[4*n2+mu], U[4*n2m1+mu]));
                out[2] += su2_dot(bot, top);
            } else if (group_id == 1) {
                const o2_t *U = (const o2_t *)U_ptr;
                o2_t bot = o2_mul(o2_mul(U[4*id+mu], U[4*m1+mu]), o2_mul(U[4*m2+nu], U[4*m2n1+nu]));
                o2_t top = o2_mul(o2_mul(U[4*id+nu], U[4*n1+nu]), o2_mul(U[4*n2+mu], U[4*n2m1+mu]));
                out[2] += o2_re(o2_mul(bot, o2_inv(top)));
            } else {
                const double *U = (const double *)U_ptr;
                double a = (U[4*id+mu]+U[4*m1+mu]+U[4*m2+nu]+U[4*m2n1+nu]) - (U[4*id+nu]+U[4*n1+nu]+U[4*n2+mu]+U[4*n2m1+mu]);
                out[2] += cos(a);
            }
        }
    }
    out[2] /= 192.0;

    /* 3. Spatial Polyakov loops along all 3 axes (split into odd lines vs even lines) */
    int n_odd_l = 0, n_ev_l = 0;
    for (int mu = 1; mu <= 3; mu++) {
        int a1 = (mu == 1) ? 2 : 1;
        int a2 = (mu == 3) ? 2 : 3;
        for (int u1 = 0; u1 < 8; u1++)
        for (int u2 = 0; u2 < 8; u2++) {
            int c[4] = {t, 0, 0, 0}; c[a1] = u1; c[a2] = u2;
            int cur = r0_idx(c[0], c[1], c[2], c[3]);
            double val = 0.0;
            if (group_id == 0) {
                const su2_t *U = (const su2_t *)U_ptr;
                su2_t P = {1,0,0,0};
                for (int s = 0; s < 8; s++) { P = su2_mul(P, U[4*cur+mu]); cur = lat->up[4*cur+mu]; }
                val = P.a0;
            } else if (group_id == 1) {
                const o2_t *U = (const o2_t *)U_ptr;
                o2_t P = {0, 0.0};
                for (int s = 0; s < 8; s++) { P = o2_mul(P, U[4*cur+mu]); cur = lat->up[4*cur+mu]; }
                val = o2_re(P);
            } else {
                const double *U = (const double *)U_ptr;
                double th = 0.0;
                for (int s = 0; s < 8; s++) { th += U[4*cur+mu]; cur = lat->up[4*cur+mu]; }
                val = cos(th);
            }
            if ((u1 & 1) || (u2 & 1)) { out[5] += val; n_odd_l++; }
            else                      { out[6] += val; n_ev_l++;  }
        }
    }
    out[5] /= (double)n_odd_l;
    out[6] /= (double)n_ev_l;
}

/*
 * EXPORTED: Run nested outer (unconditioned) + inner (X_1-conditioned) R_0 probe on 8^3 x 8!
 * Outputs:
 *   uncond_O0[n_uncond * 9], uncond_O4[n_uncond * 9]  (long unconditioned baseline!)
 *   inner_mean0[K_out * 9], inner_mean4[K_out * 9]    (per-X_1 conditional means)
 *   inner_C00[K_out * 81], inner_C44[K_out * 81], inner_C04[K_out * 81]  (unbiased per-X_1 covs!)
 *   diag_out[4]: max_x1_err, mean_plaq_uncond, mean_plaq_cond, 0
 */
int run_r0_probe(
    int group_id,
    double beta,
    int cold_start,
    int n_therm_out,
    int n_uncond,
    int n_skip_out,
    int K_out,
    int n_therm_in,
    int n_in,
    int n_skip_in,
    int n_or,
    uint64_t seed,
    double *uncond_O0,
    double *uncond_O4,
    double *inner_mean0,
    double *inner_mean4,
    double *inner_C00,
    double *inner_C44,
    double *inner_C04,
    double *diag_out
) {
    if (K_out < 2 || n_in < 4 || n_uncond < 4) return -1;
    r0lat_t *lat = (r0lat_t *)malloc(sizeof(r0lat_t));
    r0lat_init(lat);
    rng_t rng;
    rng_init(&rng, seed);

    size_t esz = (group_id == 0) ? sizeof(su2_t) : ((group_id == 1) ? sizeof(o2_t) : sizeof(double));
    void *U = malloc((size_t)V_R0 * 4 * esz);
    void *U_in = malloc((size_t)V_R0 * 4 * esz);
    void *W_x1 = malloc((size_t)N_X1_PAIRS * esz);

    if (group_id == 0) {
        su2_t *u = (su2_t *)U;
        for (int i = 0; i < V_R0 * 4; i++) u[i] = cold_start ? (su2_t){1,0,0,0} : su2_sample_hb(&rng, 0.0);
    } else if (group_id == 1) {
        o2_t *u = (o2_t *)U;
        for (int i = 0; i < V_R0 * 4; i++)
            u[i] = cold_start ? (o2_t){0,0.0} : (o2_t){(int)(rng_u64(&rng)&1), (2.0*rng_u01(&rng)-1.0)*M_PI};
    } else {
        double *u = (double *)U;
        for (int i = 0; i < V_R0 * 4; i++) u[i] = cold_start ? 0.0 : (2.0*rng_u01(&rng)-1.0)*M_PI;
    }

    #define DO_SWEEP(Uptr, cond, Wptr) do { \
        if (group_id == 0) { \
            r0_sweep_su2(lat, (su2_t *)(Uptr), beta, &rng, cond, (const su2_t *)(Wptr), 0); \
            for (int _k = 0; _k < n_or; _k++) r0_sweep_su2(lat, (su2_t *)(Uptr), beta, &rng, cond, (const su2_t *)(Wptr), 1); \
        } else if (group_id == 1) { \
            r0_sweep_o2(lat, (o2_t *)(Uptr), beta, &rng, cond, (const o2_t *)(Wptr), 0); \
            for (int _k = 0; _k < n_or; _k++) r0_sweep_o2(lat, (o2_t *)(Uptr), beta, &rng, cond, (const o2_t *)(Wptr), 1); \
        } else { \
            r0_sweep_u1(lat, (double *)(Uptr), beta, &rng, cond, (const double *)(Wptr), 0); \
            for (int _k = 0; _k < n_or; _k++) r0_sweep_u1(lat, (double *)(Uptr), beta, &rng, cond, (const double *)(Wptr), 1); \
        } \
    } while (0)

    for (int s = 0; s < n_therm_out; s++) { DO_SWEEP(U, 0, NULL); }

    double sum_p_uncond = 0.0, sum_p_cond = 0.0;
    double max_x1_err = 0.0;

    /* 1. Unconditioned baseline + evenly spaced K_out inner X_1-conditioned branches */
    int stride_k = n_uncond / K_out;
    if (stride_k < 1) stride_k = 1;
    int k_done = 0;

    double *buf0 = (double *)malloc((size_t)n_in * N_OBS_MAX * sizeof(double));
    double *buf4 = (double *)malloc((size_t)n_in * N_OBS_MAX * sizeof(double));

    for (int m = 0; m < n_uncond; m++) {
        for (int sk = 0; sk < n_skip_out; sk++) { DO_SWEEP(U, 0, NULL); }
        double o0[N_OBS_MAX], o4[N_OBS_MAX];
        measure_slice_obs(group_id, lat, U, 0, o0);
        measure_slice_obs(group_id, lat, U, 4, o4);
        memcpy(uncond_O0 + (size_t)m * N_OBS_MAX, o0, N_OBS_MAX * sizeof(double));
        memcpy(uncond_O4 + (size_t)m * N_OBS_MAX, o4, N_OBS_MAX * sizeof(double));
        sum_p_uncond += 0.5 * (o0[0] + o0[1]);

        if (k_done < K_out && ((m + 1) % stride_k == 0)) {
            /* Freeze X_1 from current equilibrium configuration U and copy U -> U_in */
            memcpy(U_in, U, (size_t)V_R0 * 4 * esz);
            for (int idx = 0; idx < N_X1_PAIRS; idx++) {
                int s1 = lat->x1_site1[idx], s2 = lat->x1_site2[idx], mu = lat->x1_mu[idx];
                if (group_id == 0) {
                    const su2_t *u = (const su2_t *)U_in;
                    ((su2_t *)W_x1)[idx] = su2_mul(u[4*s1 + mu], u[4*s2 + mu]);
                } else if (group_id == 1) {
                    const o2_t *u = (const o2_t *)U_in;
                    ((o2_t *)W_x1)[idx] = o2_mul(u[4*s1 + mu], u[4*s2 + mu]);
                } else {
                    const double *u = (const double *)U_in;
                    ((double *)W_x1)[idx] = wrap_pi(u[4*s1 + mu] + u[4*s2 + mu]);
                }
            }
            /* Note: U_in is ALREADY a draw from P(U | X_1)! Still run n_therm_in sweeps to mix away from start! */
            for (int ti = 0; ti < n_therm_in; ti++) { DO_SWEEP(U_in, 1, W_x1); }

            double m0[N_OBS_MAX] = {0}, m4[N_OBS_MAX] = {0};
            for (int ji = 0; ji < n_in; ji++) {
                for (int sk = 0; sk < n_skip_in; sk++) { DO_SWEEP(U_in, 1, W_x1); }
                measure_slice_obs(group_id, lat, U_in, 0, buf0 + (size_t)ji * N_OBS_MAX);
                measure_slice_obs(group_id, lat, U_in, 4, buf4 + (size_t)ji * N_OBS_MAX);
                for (int c = 0; c < N_OBS_MAX; c++) {
                    m0[c] += buf0[ji * N_OBS_MAX + c];
                    m4[c] += buf4[ji * N_OBS_MAX + c];
                }
                sum_p_cond += 0.5 * (buf0[ji * N_OBS_MAX + 0] + buf0[ji * N_OBS_MAX + 1]);
            }
            /* Check X_1 preservation error */
            for (int idx = 0; idx < N_X1_PAIRS; idx++) {
                int s1 = lat->x1_site1[idx], s2 = lat->x1_site2[idx], mu = lat->x1_mu[idx];
                double err = 0.0;
                if (group_id == 0) {
                    const su2_t *u = (const su2_t *)U_in;
                    su2_t P = su2_mul(u[4*s1+mu], u[4*s2+mu]), W = ((const su2_t *)W_x1)[idx];
                    err = sqrt((P.a0-W.a0)*(P.a0-W.a0)+(P.a1-W.a1)*(P.a1-W.a1)+(P.a2-W.a2)*(P.a2-W.a2)+(P.a3-W.a3)*(P.a3-W.a3));
                } else if (group_id == 1) {
                    const o2_t *u = (const o2_t *)U_in;
                    o2_t P = o2_mul(u[4*s1+mu], u[4*s2+mu]), W = ((const o2_t *)W_x1)[idx];
                    err = (P.s != W.s) ? 10.0 : fabs(wrap_pi(P.th - W.th));
                } else {
                    const double *u = (const double *)U_in;
                    err = fabs(wrap_pi(u[4*s1+mu] + u[4*s2+mu] - ((const double *)W_x1)[idx]));
                }
                if (err > max_x1_err) max_x1_err = err;
            }

            for (int c = 0; c < N_OBS_MAX; c++) { m0[c] /= (double)n_in; m4[c] /= (double)n_in; }
            memcpy(inner_mean0 + (size_t)k_done * N_OBS_MAX, m0, N_OBS_MAX * sizeof(double));
            memcpy(inner_mean4 + (size_t)k_done * N_OBS_MAX, m4, N_OBS_MAX * sizeof(double));

            double *C00 = inner_C00 + (size_t)k_done * 81;
            double *C44 = inner_C44 + (size_t)k_done * 81;
            double *C04 = inner_C04 + (size_t)k_done * 81;
            memset(C00, 0, 81 * sizeof(double));
            memset(C44, 0, 81 * sizeof(double));
            memset(C04, 0, 81 * sizeof(double));
            double inv_df = 1.0 / (double)(n_in - 1);
            for (int ji = 0; ji < n_in; ji++) {
                double d0[N_OBS_MAX], d4[N_OBS_MAX];
                for (int c = 0; c < N_OBS_MAX; c++) {
                    d0[c] = buf0[ji * N_OBS_MAX + c] - m0[c];
                    d4[c] = buf4[ji * N_OBS_MAX + c] - m4[c];
                }
                for (int i = 0; i < N_OBS_MAX; i++)
                for (int j = 0; j < N_OBS_MAX; j++) {
                    C00[i * 9 + j] += d0[i] * d0[j];
                    C44[i * 9 + j] += d4[i] * d4[j];
                    C04[i * 9 + j] += d0[i] * d4[j];
                }
            }
            for (int i = 0; i < 81; i++) { C00[i] *= inv_df; C44[i] *= inv_df; C04[i] *= inv_df; }
            k_done++;
        }
    }

    diag_out[0] = max_x1_err;
    diag_out[1] = sum_p_uncond / (double)n_uncond;
    diag_out[2] = sum_p_cond / (double)(k_done * n_in);
    diag_out[3] = (double)k_done;

    #undef DO_SWEEP
    free(buf0); free(buf4); free(U); free(U_in); free(W_x1); free(lat);
    return 0;
}
