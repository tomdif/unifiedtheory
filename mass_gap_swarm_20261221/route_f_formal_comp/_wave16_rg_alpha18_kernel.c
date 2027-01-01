/*
 * _wave14_5_rg_kernel.c
 *
 * Canonical Route D Binomial (1/4, 1/2, 1/4)^3 79-Path 4D sym27 Polar RG Flow Kernel:
 *   - Supports n_steps = 1 (e.g. 8^4 -> 4^4), 2, OR 3 (e.g. 16^4 -> 8^4 -> 4^4 -> 2^4)!
 *   - Supports ALL THREE gauge groups:
 *       group_id = 0: 4D SU(2)
 *       group_id = 1: 4D O(2) = U(1) \rtimes Z_2
 *       group_id = 2: 4D U(1)
 *   - Exact Schwinger-Dyson effective coupling b_SD at every level (exact even on L=2!)
 *   - Exact polar regularity <Re(P^{-1} B)>, <|B|>, bad link/vertex/plaquette fractions
 *   - Bare finite-volume plaquette calibration curve on L = 2, 4, 8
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
    uint64_t x = seed ^ 0x3c6ef372fe94f82bULL;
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

typedef struct {
    int L, V;
    int *up;
    int *dn;
    int *par;
    int *coords;
} plat_t;

static inline int p_idx(int L, int x0, int x1, int x2, int x3) {
    return ((x0 * L + x1) * L + x2) * L + x3;
}

static void plat_init(plat_t *lat, int L) {
    lat->L = L;
    lat->V = L * L * L * L;
    lat->up = (int *)malloc((size_t)lat->V * 4 * sizeof(int));
    lat->dn = (int *)malloc((size_t)lat->V * 4 * sizeof(int));
    lat->par = (int *)malloc((size_t)lat->V * sizeof(int));
    lat->coords = (int *)malloc((size_t)lat->V * 4 * sizeof(int));
    for (int x0 = 0; x0 < L; x0++)
    for (int x1 = 0; x1 < L; x1++)
    for (int x2 = 0; x2 < L; x2++)
    for (int x3 = 0; x3 < L; x3++) {
        int id = p_idx(L, x0, x1, x2, x3);
        int c[4] = {x0, x1, x2, x3};
        lat->par[id] = (x0 + x1 + x2 + x3) & 1;
        for (int mu = 0; mu < 4; mu++) {
            lat->coords[4*id + mu] = c[mu];
            int cp[4] = {c[0], c[1], c[2], c[3]}; cp[mu] = (cp[mu] + 1) % L;
            int cm[4] = {c[0], c[1], c[2], c[3]}; cm[mu] = (cm[mu] + L - 1) % L;
            lat->up[4*id + mu] = p_idx(L, cp[0], cp[1], cp[2], cp[3]);
            lat->dn[4*id + mu] = p_idx(L, cm[0], cm[1], cm[2], cm[3]);
        }
    }
}

static void plat_free(plat_t *lat) {
    free(lat->up); free(lat->dn); free(lat->par); free(lat->coords);
}

/* Exact Route D Binomial (1/4, 1/2, 1/4)^3 79-path 4D sym27 stencil! */
typedef struct { int len; int ax[8]; int sg[8]; double w; } sym27_path_t;
static sym27_path_t g_sym27[4][79];
static int g_sym27_ready = 0;

static void init_sym27_binomial(void) {
    if (g_sym27_ready) return;
    static const int perms[6][3] = {
        {0,1,2},{0,2,1},{1,0,2},{1,2,0},{2,0,1},{2,1,0}
    };
    static const int p_idx_h2[2] = {0, 2}; /* {0,1} and {1,0} */
    for (int mu = 0; mu < 4; mu++) {
        int tr[3], ti = 0;
        for (int a = 0; a < 4; a++) if (a != mu) tr[ti++] = a;
        int cnt = 0;
        for (int d0 = -1; d0 <= 1; d0++)
        for (int d1 = -1; d1 <= 1; d1++)
        for (int d2 = -1; d2 <= 1; d2++) {
            int ds[3] = {d0, d1, d2};
            double w_off = 1.0;
            int nz_ax[3], nz_sg[3], h = 0;
            for (int k = 0; k < 3; k++) {
                w_off *= (ds[k] == 0) ? 0.5 : 0.25;
                if (ds[k] != 0) { nz_ax[h] = tr[k]; nz_sg[h] = ds[k]; h++; }
            }
            int nperm = (h == 0) ? 1 : ((h == 1) ? 1 : ((h == 2) ? 2 : 6));
            double w = w_off / (double)nperm;
            for (int pi = 0; pi < nperm; pi++) {
                int pp = (h == 2) ? p_idx_h2[pi] : pi;
                sym27_path_t *p = &g_sym27[mu][cnt++];
                p->w = w;
                int L = 0;
                for (int k = 0; k < h; k++) { p->ax[L] = nz_ax[perms[pp][k]]; p->sg[L] = nz_sg[perms[pp][k]]; L++; }
                p->ax[L] = mu; p->sg[L] = 1; L++;
                p->ax[L] = mu; p->sg[L] = 1; L++;
                for (int k = h - 1; k >= 0; k--) { p->ax[L] = nz_ax[perms[pp][k]]; p->sg[L] = -nz_sg[perms[pp][k]]; L++; }
                p->len = L;
            }
        }
    }
    g_sym27_ready = 1;
}

/* Staples & Sweeps: SU(2), O(2), U(1) */
static inline su2_t p_su2_staple(const plat_t *lat, const su2_t *U, int x, int mu) {
    su2_t H = {0, 0, 0, 0};
    int xpm = lat->up[4*x + mu];
    for (int nu = 0; nu < 4; nu++) {
        if (nu == mu) continue;
        int xpn = lat->up[4*x + nu];
        su2_t f = su2_mul_dag(su2_mul_dag(U[4*xpm + nu], U[4*xpn + mu]), U[4*x + nu]);
        int xmn = lat->dn[4*x + nu];
        int xpmmn = lat->dn[4*xpm + nu];
        su2_t b = su2_mul(su2_mul_dag(su2_dag(U[4*xpmmn + nu]), U[4*xmn + mu]), U[4*xmn + nu]);
        H = su2_add(H, su2_add(f, b));
    }
    return H;
}

static void p_su2_sweep_hb(const plat_t *lat, su2_t *U, double beta, rng_t *rng) {
    for (int p = 0; p < 2; p++)
    for (int mu = 0; mu < 4; mu++)
    for (int x = 0; x < lat->V; x++) {
        if (lat->par[x] != p) continue;
        su2_t H = p_su2_staple(lat, U, x, mu);
        double nrm = su2_norm(H);
        su2_t X = su2_sample_hb(rng, beta * nrm);
        if (nrm > 1e-12) U[4*x + mu] = su2_mul_dag(X, su2_scale(H, 1.0 / nrm));
        else U[4*x + mu] = X;
    }
}

static void p_su2_sweep_or(const plat_t *lat, su2_t *U) {
    for (int p = 0; p < 2; p++)
    for (int mu = 0; mu < 4; mu++)
    for (int x = 0; x < lat->V; x++) {
        if (lat->par[x] != p) continue;
        su2_t H = p_su2_staple(lat, U, x, mu);
        double nrm = su2_norm(H);
        if (nrm > 1e-12) {
            su2_t Hd = su2_scale(su2_dag(H), 1.0 / nrm);
            U[4*x + mu] = su2_mul(Hd, su2_mul(su2_dag(U[4*x + mu]), Hd));
        }
    }
}

static inline void p_o2_staple_vec(const plat_t *lat, const o2_t *U, int x, int mu, double H[4]) {
    H[0] = H[1] = H[2] = H[3] = 0.0;
    int xpm = lat->up[4*x + mu];
    for (int nu = 0; nu < 4; nu++) {
        if (nu == mu) continue;
        int xpn = lat->up[4*x + nu];
        o2_t sf = o2_mul(o2_mul(U[4*x + nu], U[4*xpn + mu]), o2_inv(U[4*xpm + nu]));
        if (sf.s == 0) { H[0] += cos(sf.th); H[1] += sin(sf.th); }
        else           { H[2] += cos(sf.th); H[3] += sin(sf.th); }
        int xmn = lat->dn[4*x + nu];
        int xpmmn = lat->dn[4*xpm + nu];
        o2_t sb = o2_mul(o2_mul(o2_inv(U[4*xmn + nu]), U[4*xmn + mu]), U[4*xpmmn + nu]);
        if (sb.s == 0) { H[0] += cos(sb.th); H[1] += sin(sb.th); }
        else           { H[2] += cos(sb.th); H[3] += sin(sb.th); }
    }
}

static void p_o2_sweep_hb(const plat_t *lat, o2_t *U, double beta, rng_t *rng) {
    for (int p = 0; p < 2; p++)
    for (int mu = 0; mu < 4; mu++)
    for (int x = 0; x < lat->V; x++) {
        if (lat->par[x] != p) continue;
        double H[4];
        p_o2_staple_vec(lat, U, x, mu, H);
        double R0 = sqrt(H[0]*H[0] + H[1]*H[1]);
        double R1 = sqrt(H[2]*H[2] + H[3]*H[3]);
        double diff = log_i0(beta * R1) - log_i0(beta * R0);
        double p0 = (diff > 50.0) ? 0.0 : (diff < -50.0 ? 1.0 : 1.0 / (1.0 + exp(diff)));
        if (rng_u01(rng) < p0) U[4*x + mu] = (o2_t){0, wrap_pi(atan2(H[1], H[0]) + sample_vonmises(rng, beta * R0))};
        else                   U[4*x + mu] = (o2_t){1, wrap_pi(atan2(H[3], H[2]) + sample_vonmises(rng, beta * R1))};
    }
}

static void p_o2_sweep_or(const plat_t *lat, o2_t *U) {
    for (int p = 0; p < 2; p++)
    for (int mu = 0; mu < 4; mu++)
    for (int x = 0; x < lat->V; x++) {
        if (lat->par[x] != p) continue;
        double H[4];
        p_o2_staple_vec(lat, U, x, mu, H);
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

static inline void p_u1_staple(const plat_t *lat, const double *U, int x, int mu, double *hx, double *hy) {
    double sx = 0.0, sy = 0.0;
    int xpm = lat->up[4*x + mu];
    for (int nu = 0; nu < 4; nu++) {
        if (nu == mu) continue;
        int xpn = lat->up[4*x + nu];
        double af = U[4*x + nu] + U[4*xpn + mu] - U[4*xpm + nu];
        sx += cos(af); sy += sin(af);
        int xmn = lat->dn[4*x + nu];
        int xpmmn = lat->dn[4*xpm + nu];
        double ab = -U[4*xmn + nu] + U[4*xmn + mu] + U[4*xpmmn + nu];
        sx += cos(ab); sy += sin(ab);
    }
    *hx = sx; *hy = sy;
}

static void p_u1_sweep_hb(const plat_t *lat, double *U, double beta, rng_t *rng) {
    for (int p = 0; p < 2; p++)
    for (int mu = 0; mu < 4; mu++)
    for (int x = 0; x < lat->V; x++) {
        if (lat->par[x] != p) continue;
        double hx, hy;
        p_u1_staple(lat, U, x, mu, &hx, &hy);
        double R = sqrt(hx*hx + hy*hy);
        U[4*x + mu] = wrap_pi(atan2(hy, hx) + sample_vonmises(rng, beta * R));
    }
}

static void p_u1_sweep_or(const plat_t *lat, double *U) {
    for (int p = 0; p < 2; p++)
    for (int mu = 0; mu < 4; mu++)
    for (int x = 0; x < lat->V; x++) {
        if (lat->par[x] != p) continue;
        double hx, hy;
        p_u1_staple(lat, U, x, mu, &hx, &hy);
        double R = sqrt(hx*hx + hy*hy);
        if (R > 1e-12) U[4*x + mu] = wrap_pi(2.0 * atan2(hy, hx) - U[4*x + mu]);
    }
}

static void measure_level(
    int group_id, const plat_t *lat, const void *U_ptr,
    double *out_plaq, double *out_bad_p50, double *out_rect,
    double *out_sd_num, double *out_sd_den
) {
    double sp = 0.0, bp50 = 0.0, sr = 0.0, sdn = 0.0, sdd = 0.0;
    int n_plaq = 6 * lat->V, n_rect = 12 * lat->V, n_links = 4 * lat->V;
    if (group_id == 0) {
        const su2_t *U = (const su2_t *)U_ptr;
        for (int x = 0; x < lat->V; x++) {
            for (int mu = 0; mu < 4; mu++)
            for (int nu = mu + 1; nu < 4; nu++) {
                int xpm = lat->up[4*x + mu], xpn = lat->up[4*x + nu];
                double wp = su2_dot(su2_mul(U[4*x+mu], U[4*xpm+nu]), su2_mul(U[4*x+nu], U[4*xpn+mu]));
                sp += wp;
                if (wp < 0.5) bp50 += 1.0;
            }
            for (int mu = 0; mu < 4; mu++)
            for (int nu = 0; nu < 4; nu++) {
                if (mu == nu) continue;
                int x1 = lat->up[4*x+mu], x2 = lat->up[4*x1+mu];
                int y0 = lat->up[4*x+nu], y1 = lat->up[4*y0+mu];
                su2_t bot = su2_mul(su2_mul(U[4*x+mu], U[4*x1+mu]), U[4*x2+nu]);
                su2_t top = su2_mul(U[4*x+nu], su2_mul(U[4*y0+mu], U[4*y1+mu]));
                sr += su2_dot(bot, top);
            }
            for (int mu = 0; mu < 4; mu++) {
                su2_t Hd = su2_dag(p_su2_staple(lat, U, x, mu));
                double d = su2_dot(U[4*x+mu], Hd);
                double h2 = su2_dot(Hd, Hd);
                sdn += 3.0 * d;
                sdd += (h2 - d * d);
            }
        }
    } else if (group_id == 1) {
        const o2_t *U = (const o2_t *)U_ptr;
        for (int x = 0; x < lat->V; x++) {
            for (int mu = 0; mu < 4; mu++)
            for (int nu = mu + 1; nu < 4; nu++) {
                int xpm = lat->up[4*x + mu], xpn = lat->up[4*x + nu];
                o2_t p = o2_mul(o2_mul(U[4*x+mu], U[4*xpm+nu]), o2_inv(o2_mul(U[4*x+nu], U[4*xpn+mu])));
                double wp = o2_re(p);
                sp += wp;
                if (wp < 0.5) bp50 += 1.0;
            }
            for (int mu = 0; mu < 4; mu++)
            for (int nu = 0; nu < 4; nu++) {
                if (mu == nu) continue;
                int x1 = lat->up[4*x+mu], x2 = lat->up[4*x1+mu];
                int y0 = lat->up[4*x+nu], y1 = lat->up[4*y0+mu];
                o2_t bot = o2_mul(o2_mul(U[4*x+mu], U[4*x1+mu]), U[4*x2+nu]);
                o2_t top = o2_mul(U[4*x+nu], o2_mul(U[4*y0+mu], U[4*y1+mu]));
                sr += o2_re(o2_mul(bot, o2_inv(top)));
            }
            for (int mu = 0; mu < 4; mu++) {
                double H[4];
                p_o2_staple_vec(lat, U, x, mu, H);
                o2_t cur = U[4*x+mu];
                double R, ang;
                if (cur.s == 0) { R = sqrt(H[0]*H[0] + H[1]*H[1]); ang = cur.th - atan2(H[1], H[0]); }
                else            { R = sqrt(H[2]*H[2] + H[3]*H[3]); ang = cur.th - atan2(H[3], H[2]); }
                double s = R * sin(ang);
                sdn += R * cos(ang);
                sdd += s * s;
            }
        }
    } else {
        const double *U = (const double *)U_ptr;
        for (int x = 0; x < lat->V; x++) {
            for (int mu = 0; mu < 4; mu++)
            for (int nu = mu + 1; nu < 4; nu++) {
                int xpm = lat->up[4*x + mu], xpn = lat->up[4*x + nu];
                double wp = cos(U[4*x+mu] + U[4*xpm+nu] - U[4*xpn+mu] - U[4*x+nu]);
                sp += wp;
                if (wp < 0.5) bp50 += 1.0;
            }
            for (int mu = 0; mu < 4; mu++)
            for (int nu = 0; nu < 4; nu++) {
                if (mu == nu) continue;
                int x1 = lat->up[4*x+mu], x2 = lat->up[4*x1+mu];
                int y0 = lat->up[4*x+nu], y1 = lat->up[4*y0+mu];
                double th = (U[4*x+mu] + U[4*x1+mu] + U[4*x2+nu]) - (U[4*x+nu] + U[4*y0+mu] + U[4*y1+mu]);
                sr += cos(th);
            }
            for (int mu = 0; mu < 4; mu++) {
                double hx, hy;
                p_u1_staple(lat, U, x, mu, &hx, &hy);
                double R = sqrt(hx*hx + hy*hy);
                double ang = U[4*x+mu] - atan2(hy, hx);
                double s = R * sin(ang);
                sdn += R * cos(ang);
                sdd += s * s;
            }
        }
    }
    *out_plaq = sp / (double)n_plaq;
    *out_bad_p50 = bp50 / (double)n_plaq;
    *out_rect = sr / (double)n_rect;
    *out_sd_num = sdn / (double)n_links;
    *out_sd_den = sdd / (double)n_links;
}

static void sym27_block_step_soft(
    int group_id, const plat_t *fine, const void *U_ptr,
    const plat_t *coarse, void *V_ptr,
    double alpha_kappa, rng_t *rng,
    double *out_bn, double *out_repb, double *out_bad_l75, double *out_bad_v75,
    double *out_pin_cost
) {
    init_sym27_binomial();
    double sum_bn = 0.0, sum_repb = 0.0, bad_l75 = 0.0, sum_pin = 0.0;
    int *v_bad = (int *)calloc((size_t)coarse->V, sizeof(int));
    int n_clinks = 4 * coarse->V;

    for (int cx = 0; cx < coarse->V; cx++) {
        int fx0 = 2 * coarse->coords[4*cx+0], fx1 = 2 * coarse->coords[4*cx+1];
        int fx2 = 2 * coarse->coords[4*cx+2], fx3 = 2 * coarse->coords[4*cx+3];
        int fbase = p_idx(fine->L, fx0, fx1, fx2, fx3);

        for (int mu = 0; mu < 4; mu++) {
            double bn = 0.0, repb = 0.0, pcost = 0.0;
            if (group_id == 0) {
                const su2_t *U = (const su2_t *)U_ptr;
                su2_t B = {0, 0, 0, 0};
                su2_t P = su2_mul(U[4*fbase + mu], U[4*fine->up[4*fbase + mu] + mu]);
                for (int pi = 0; pi < 79; pi++) {
                    const sym27_path_t *path = &g_sym27[mu][pi];
                    int cur = fbase;
                    su2_t prod = {1, 0, 0, 0};
                    for (int s = 0; s < path->len; s++) {
                        int ax = path->ax[s];
                        if (path->sg[s] == 1) { prod = su2_mul(prod, U[4*cur + ax]); cur = fine->up[4*cur + ax]; }
                        else { cur = fine->dn[4*cur + ax]; prod = su2_mul_dag(prod, U[4*cur + ax]); }
                    }
                    B = su2_add(B, su2_scale(prod, path->w));
                }
                bn = su2_norm(B);
                repb = su2_dot(P, B);
                su2_t Vpol = (bn > 1e-15) ? su2_scale(B, 1.0 / bn) : P;
                if (alpha_kappa > 0.0) {
                    su2_t Z = su2_sample_hb(rng, alpha_kappa);
                    pcost = 1.0 - Z.a0;
                    ((su2_t *)V_ptr)[4*cx + mu] = su2_mul(Z, Vpol);
                } else {
                    ((su2_t *)V_ptr)[4*cx + mu] = Vpol;
                }
            } else if (group_id == 1) {
                const o2_t *U = (const o2_t *)U_ptr;
                double b00 = 0, b01 = 0, b10 = 0, b11 = 0;
                o2_t P = o2_mul(U[4*fbase + mu], U[4*fine->up[4*fbase + mu] + mu]);
                for (int pi = 0; pi < 79; pi++) {
                    const sym27_path_t *path = &g_sym27[mu][pi];
                    int cur = fbase;
                    o2_t prod = {0, 0.0};
                    for (int s = 0; s < path->len; s++) {
                        int ax = path->ax[s];
                        if (path->sg[s] == 1) { prod = o2_mul(prod, U[4*cur + ax]); cur = fine->up[4*cur + ax]; }
                        else { cur = fine->dn[4*cur + ax]; prod = o2_mul(prod, o2_inv(U[4*cur + ax])); }
                    }
                    double c = cos(prod.th), sn = sin(prod.th);
                    if (prod.s == 0) { b00 += path->w*c; b01 -= path->w*sn; b10 += path->w*sn; b11 += path->w*c; }
                    else             { b00 += path->w*c; b01 -= path->w*sn; b10 -= path->w*sn; b11 -= path->w*c; }
                }
                double r0x = b00 + b11, r0y = b10 - b01;
                double r1x = b00 - b11, r1y = -(b01 + b10);
                double r0 = 0.5 * sqrt(r0x*r0x + r0y*r0y);
                double r1 = 0.5 * sqrt(r1x*r1x + r1y*r1y);
                o2_t Vpol;
                if (r0 >= r1) { bn = r0; Vpol = (r0 > 1e-15) ? (o2_t){0, atan2(r0y, r0x)} : P; }
                else          { bn = r1; Vpol = (r1 > 1e-15) ? (o2_t){1, atan2(r1y, r1x)} : P; }
                double cp = cos(P.th), sp = sin(P.th);
                repb = (P.s == 0) ? 0.5*(cp*(b00+b11) + sp*(b10-b01)) : 0.5*(cp*(b00-b11) - sp*(b01+b10));
                if (alpha_kappa > 0.0) {
                    /* Exact O(2) soft-pinning: p(V|Vpol) \propto exp(alpha_kappa * Re(V^T Vpol)/2) */
                    double l0 = log_i0(alpha_kappa);
                    double p_flip = 1.0 / (1.0 + exp(l0));
                    if (rng_u01(rng) < p_flip) {
                        pcost = 1.0;
                        ((o2_t *)V_ptr)[4*cx + mu] = (o2_t){Vpol.s ^ 1, (2.0 * rng_u01(rng) - 1.0) * M_PI};
                    } else {
                        double dth = sample_vonmises(rng, alpha_kappa);
                        pcost = 1.0 - cos(dth);
                        ((o2_t *)V_ptr)[4*cx + mu] = (o2_t){Vpol.s, wrap_pi(Vpol.th + dth)};
                    }
                } else {
                    ((o2_t *)V_ptr)[4*cx + mu] = Vpol;
                }
            } else {
                const double *U = (const double *)U_ptr;
                double bx = 0.0, by = 0.0;
                double thP = U[4*fbase + mu] + U[4*fine->up[4*fbase + mu] + mu];
                for (int pi = 0; pi < 79; pi++) {
                    const sym27_path_t *path = &g_sym27[mu][pi];
                    int cur = fbase;
                    double th = 0.0;
                    for (int s = 0; s < path->len; s++) {
                        int ax = path->ax[s];
                        if (path->sg[s] == 1) { th += U[4*cur + ax]; cur = fine->up[4*cur + ax]; }
                        else { cur = fine->dn[4*cur + ax]; th -= U[4*cur + ax]; }
                    }
                    bx += path->w * cos(th);
                    by += path->w * sin(th);
                }
                bn = sqrt(bx*bx + by*by);
                repb = cos(thP) * bx + sin(thP) * by;
                double th_pol = (bn > 1e-15) ? atan2(by, bx) : wrap_pi(thP);
                if (alpha_kappa > 0.0) {
                    double dth = sample_vonmises(rng, alpha_kappa);
                    pcost = 1.0 - cos(dth);
                    ((double *)V_ptr)[4*cx + mu] = wrap_pi(th_pol + dth);
                } else {
                    ((double *)V_ptr)[4*cx + mu] = th_pol;
                }
            }
            sum_bn += bn; sum_repb += repb; sum_pin += pcost;
            if (repb < 0.75) {
                bad_l75 += 1.0;
                v_bad[cx] = 1;
                v_bad[coarse->up[4*cx + mu]] = 1;
            }
        }
    }
    int nbv = 0;
    for (int cx = 0; cx < coarse->V; cx++) nbv += v_bad[cx];
    free(v_bad);

    *out_bn = sum_bn / (double)n_clinks;
    *out_repb = sum_repb / (double)n_clinks;
    *out_bad_l75 = bad_l75 / (double)n_clinks;
    *out_bad_v75 = (double)nbv / (double)coarse->V;
    *out_pin_cost = sum_pin / (double)n_clinks;
}

/*
 * EXPORTED: Run n_steps (1, 2, or 3) canonical binomial sym27 RG flow with exact soft pinning!
 *   alpha_pin <= 0.0: hard polar projection (alpha = +inf)
 *   alpha_pin >  0.0: exact soft-pinned Gibbs draw V_e ~ exp(alpha_pin * beta * Re(V_e P_e(U)^{-1}))
 * Per level lev = 0..n_steps (up to 4 levels), outputs 9 pairs (mean, se) = 18 doubles/level:
 *   0: plaq, 1: b_SD, 2: rect, 3: bad_p50, 4: Bnorm, 5: RePB, 6: bad_l75, 7: bad_v75, 8: pin_cost
 * Total out_stats size: (n_steps + 1) * 18 doubles (up to 72 doubles).
 */
int run_sym27_multistep_soft(
    int group_id, int L0, int n_steps, double beta, double alpha_pin, int cold_start,
    int n_therm, int n_meas, int n_skip, int n_or, int n_blocks,
    uint64_t seed, double *out_stats
) {
    if (n_steps < 1 || n_steps > 3) return -1;
    if ((L0 >> n_steps) < 2 || (L0 % (1 << n_steps)) != 0) return -1;
    plat_t lats[4];
    void *Us[4] = {NULL, NULL, NULL, NULL};
    size_t elem_sz = (group_id == 0) ? sizeof(su2_t) : ((group_id == 1) ? sizeof(o2_t) : sizeof(double));
    for (int lev = 0; lev <= n_steps; lev++) {
        plat_init(&lats[lev], L0 >> lev);
        Us[lev] = malloc((size_t)lats[lev].V * 4 * elem_sz);
    }

    rng_t rng;
    rng_init(&rng, seed);
    if (group_id == 0) {
        su2_t *U = (su2_t *)Us[0];
        for (int i = 0; i < lats[0].V * 4; i++) U[i] = cold_start ? (su2_t){1,0,0,0} : su2_sample_hb(&rng, 0.0);
    } else if (group_id == 1) {
        o2_t *U = (o2_t *)Us[0];
        for (int i = 0; i < lats[0].V * 4; i++)
            U[i] = cold_start ? (o2_t){0,0.0} : (o2_t){(int)(rng_u64(&rng)&1), (2.0*rng_u01(&rng)-1.0)*M_PI};
    } else {
        double *U = (double *)Us[0];
        for (int i = 0; i < lats[0].V * 4; i++) U[i] = cold_start ? 0.0 : (2.0*rng_u01(&rng)-1.0)*M_PI;
    }

    for (int s = 0; s < n_therm; s++) {
        if (group_id == 0) {
            p_su2_sweep_hb(&lats[0], (su2_t *)Us[0], beta, &rng);
            for (int k = 0; k < n_or; k++) p_su2_sweep_or(&lats[0], (su2_t *)Us[0]);
        } else if (group_id == 1) {
            p_o2_sweep_hb(&lats[0], (o2_t *)Us[0], beta, &rng);
            for (int k = 0; k < n_or; k++) p_o2_sweep_or(&lats[0], (o2_t *)Us[0]);
        } else {
            p_u1_sweep_hb(&lats[0], (double *)Us[0], beta, &rng);
            for (int k = 0; k < n_or; k++) p_u1_sweep_or(&lats[0], (double *)Us[0]);
        }
    }

    if (n_blocks < 2) n_blocks = 2;
    int bs = n_meas / n_blocks;
    if (bs < 1) bs = 1;
    int tot_m = bs * n_blocks;

    /* 10 raw channels per level: 0:plaq, 1:sd_num, 2:sd_den, 3:rect, 4:bad_p50, 5:bn, 6:repb, 7:bad_l75, 8:bad_v75, 9:pin_cost */
    const int n_lev = n_steps + 1;
    const int n_raw = 10 * n_lev;
    double *blk = (double *)calloc((size_t)n_blocks * (size_t)n_raw, sizeof(double));
    const double alpha_kappa = (alpha_pin > 0.0) ? (alpha_pin * beta) : 0.0;

    for (int m = 0; m < tot_m; m++) {
        for (int sk = 0; sk < n_skip; sk++) {
            if (group_id == 0) {
                p_su2_sweep_hb(&lats[0], (su2_t *)Us[0], beta, &rng);
                for (int k = 0; k < n_or; k++) p_su2_sweep_or(&lats[0], (su2_t *)Us[0]);
            } else if (group_id == 1) {
                p_o2_sweep_hb(&lats[0], (o2_t *)Us[0], beta, &rng);
                for (int k = 0; k < n_or; k++) p_o2_sweep_or(&lats[0], (o2_t *)Us[0]);
            } else {
                p_u1_sweep_hb(&lats[0], (double *)Us[0], beta, &rng);
                for (int k = 0; k < n_or; k++) p_u1_sweep_or(&lats[0], (double *)Us[0]);
            }
        }
        int bid = m / bs;
        double *row = blk + (size_t)bid * (size_t)n_raw;
        double pl, bp50, rc, sdn, sdd;
        measure_level(group_id, &lats[0], Us[0], &pl, &bp50, &rc, &sdn, &sdd);
        row[0] += pl; row[1] += sdn; row[2] += sdd; row[3] += rc; row[4] += bp50;

        for (int lev = 1; lev <= n_steps; lev++) {
            double bn, repb, bl75, bv75, pcost;
            sym27_block_step_soft(group_id, &lats[lev-1], Us[lev-1], &lats[lev], Us[lev],
                                  alpha_kappa, &rng, &bn, &repb, &bl75, &bv75, &pcost);
            measure_level(group_id, &lats[lev], Us[lev], &pl, &bp50, &rc, &sdn, &sdd);
            double *rl = row + 10 * lev;
            rl[0] += pl; rl[1] += sdn; rl[2] += sdd; rl[3] += rc; rl[4] += bp50;
            rl[5] += bn; rl[6] += repb; rl[7] += bl75; rl[8] += bv75; rl[9] += pcost;
        }
    }

    double mean_raw[40] = {0};
    for (int b = 0; b < n_blocks; b++)
        for (int c = 0; c < n_raw; c++) {
            blk[b * n_raw + c] /= (double)bs;
            mean_raw[c] += blk[b * n_raw + c];
        }
    for (int c = 0; c < n_raw; c++) mean_raw[c] /= (double)n_blocks;

    const int is_ratio[9] = {0, 1, 0, 0, 0, 0, 0, 0, 0};
    const int idx1[9]     = {0, 1, 3, 4, 5, 6, 7, 8, 9};
    const int idx2[9]     = {0, 2, 0, 0, 0, 0, 0, 0, 0};

    for (int lev = 0; lev < n_lev; lev++) {
        for (int s = 0; s < 9; s++) {
            int c1 = 10 * lev + idx1[s];
            int c2 = 10 * lev + idx2[s];
            double full_val = is_ratio[s] ? (mean_raw[c1] / fmax(mean_raw[c2], 1e-12)) : mean_raw[c1];
            double jvals[64];
            double jmean = 0.0;
            for (int b = 0; b < n_blocks; b++) {
                double v1 = (mean_raw[c1] * n_blocks - blk[b * n_raw + c1]) / (double)(n_blocks - 1);
                if (is_ratio[s]) {
                    double v2 = (mean_raw[c2] * n_blocks - blk[b * n_raw + c2]) / (double)(n_blocks - 1);
                    jvals[b] = v1 / fmax(v2, 1e-12);
                } else jvals[b] = v1;
                jmean += jvals[b];
            }
            jmean /= (double)n_blocks;
            double var = 0.0;
            for (int b = 0; b < n_blocks; b++) var += (jvals[b] - jmean) * (jvals[b] - jmean);
            double se = sqrt(((double)(n_blocks - 1) / (double)n_blocks) * var);
            out_stats[(lev * 9 + s) * 2 + 0] = full_val;
            out_stats[(lev * 9 + s) * 2 + 1] = se;
        }
    }

    free(blk);
    for (int lev = 0; lev <= n_steps; lev++) { free(Us[lev]); plat_free(&lats[lev]); }
    return 0;
}

/* Bare finite-volume plaquette calibration on L^4 for SU(2), O(2), U(1) */
int bare_plaq_calib(int group_id, int L, double beta, int cold_start, int n_therm, int n_meas, uint64_t seed, double *out_plaq) {
    plat_t lat;
    plat_init(&lat, L);
    rng_t rng;
    rng_init(&rng, seed);
    double sum_p = 0.0;
    if (group_id == 0) {
        su2_t *U = (su2_t *)malloc((size_t)lat.V * 4 * sizeof(su2_t));
        for (int i = 0; i < lat.V * 4; i++) U[i] = cold_start ? (su2_t){1,0,0,0} : su2_sample_hb(&rng, 0.0);
        for (int s = 0; s < n_therm; s++) { p_su2_sweep_hb(&lat, U, beta, &rng); p_su2_sweep_or(&lat, U); }
        for (int m = 0; m < n_meas; m++) {
            p_su2_sweep_hb(&lat, U, beta, &rng); p_su2_sweep_or(&lat, U);
            double p, d1, d2, d3, d4;
            measure_level(0, &lat, U, &p, &d1, &d2, &d3, &d4);
            sum_p += p;
        }
        free(U);
    } else if (group_id == 1) {
        o2_t *U = (o2_t *)malloc((size_t)lat.V * 4 * sizeof(o2_t));
        for (int i = 0; i < lat.V * 4; i++)
            U[i] = cold_start ? (o2_t){0,0.0} : (o2_t){(int)(rng_u64(&rng)&1), (2.0*rng_u01(&rng)-1.0)*M_PI};
        for (int s = 0; s < n_therm; s++) { p_o2_sweep_hb(&lat, U, beta, &rng); p_o2_sweep_or(&lat, U); }
        for (int m = 0; m < n_meas; m++) {
            p_o2_sweep_hb(&lat, U, beta, &rng); p_o2_sweep_or(&lat, U);
            double p, d1, d2, d3, d4;
            measure_level(1, &lat, U, &p, &d1, &d2, &d3, &d4);
            sum_p += p;
        }
        free(U);
    } else {
        double *U = (double *)malloc((size_t)lat.V * 4 * sizeof(double));
        for (int i = 0; i < lat.V * 4; i++) U[i] = cold_start ? 0.0 : (2.0*rng_u01(&rng)-1.0)*M_PI;
        for (int s = 0; s < n_therm; s++) { p_u1_sweep_hb(&lat, U, beta, &rng); p_u1_sweep_or(&lat, U); }
        for (int m = 0; m < n_meas; m++) {
            p_u1_sweep_hb(&lat, U, beta, &rng); p_u1_sweep_or(&lat, U);
            double p, d1, d2, d3, d4;
            measure_level(2, &lat, U, &p, &d1, &d2, &d3, &d4);
            sum_p += p;
        }
        free(U);
    }
    *out_plaq = sum_p / (double)n_meas;
    plat_free(&lat);
    return 0;
}
