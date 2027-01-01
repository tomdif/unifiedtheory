/*
 * _wave28_fisher_zeros_kernel.c
 *
 * Wave 28 Exp B — High-Statistics 4D Lattice Plaquette-Sum Histogram Engine
 * for Multi-Histogram (WHAM) Complex-Coupling Fisher-Zero & |Z_{2n}/Z_n^2| Diagnostics
 * (`WILSON_FISHER_SPECTRUM.md`).
 *
 * Supports:
 *   group_id = 0 : 4D SU(2) Wilson (exact Kennedy-Pendleton HB + 2 OR sweeps)
 *   group_id = 1 : TRUE 4D O(2) = U(1) rtimes Z_2 (s in {0,1}, sigma^2 = +1,
 *                  reflection trace == 0; NEVER Pin(2)! Exact conditional VMF+Z2 HB)
 *   group_id = 2 : 4D U(1) Wilson (exact Best-Fisher von Mises HB + 2 OR sweeps)
 *
 * Also exports exact single-plaquette (N_p = 1) sampler for exact Bessel-zero calibration!
 *
 * Compile:
 *   clang -O3 -Wall -Wextra -Werror -shared -fPIC _wave28_fisher_zeros_kernel.c -o _wave28_fisher_zeros_kernel.so -lm
 */

#include <math.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

typedef struct { uint64_t s[4]; } rng_t;

static inline uint64_t rotl64(const uint64_t x, int k) { return (x << k) | (x >> (64 - k)); }

static inline uint64_t splitmix64(uint64_t *x) {
    uint64_t z = (*x += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

static void rng_init(rng_t *r, uint64_t seed) {
    uint64_t x = seed ^ 0x3c6ef372fe94f82bULL;
    for (int i = 0; i < 4; i++) r->s[i] = splitmix64(&x);
}

static inline uint64_t rng_u64(rng_t *r) {
    const uint64_t res = rotl64(r->s[1] * 5ULL, 7) * 9ULL;
    const uint64_t t = r->s[1] << 17;
    r->s[2] ^= r->s[0]; r->s[3] ^= r->s[1]; r->s[1] ^= r->s[2]; r->s[0] ^= r->s[3];
    r->s[2] ^= t; r->s[3] = rotl64(r->s[3], 45);
    return res;
}

static inline double rng_u01(rng_t *r) { return (rng_u64(r) >> 11) * (1.0 / 9007199254740992.0); }
static inline double rng_u01_pos(rng_t *r) { double u = rng_u01(r); return u < 1e-15 ? 1e-15 : u; }
static inline double rng_normal(rng_t *r) {
    double u1 = rng_u01_pos(r), u2 = rng_u01(r);
    return sqrt(-2.0 * log(u1)) * cos(2.0 * M_PI * u2);
}

static inline double wrap_pi(double x) {
    while (x >  M_PI) x -= 2.0 * M_PI;
    while (x < -M_PI) x += 2.0 * M_PI;
    return x;
}

/* ---- SU(2) ---- */
typedef struct { double a0, a1, a2, a3; } su2_t;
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
static inline su2_t su2_sub(su2_t a, su2_t b) { return (su2_t){a.a0-b.a0, a.a1-b.a1, a.a2-b.a2, a.a3-b.a3}; }
static inline su2_t su2_scale(su2_t a, double c) { return (su2_t){c*a.a0, c*a.a1, c*a.a2, c*a.a3}; }
static inline double su2_dot(su2_t a, su2_t b) { return a.a0*b.a0 + a.a1*b.a1 + a.a2*b.a2 + a.a3*b.a3; }
static inline double su2_norm(su2_t a) { return sqrt(su2_dot(a, a)); }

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
    double vn = sqrt(v1*v1 + v2*v2 + v3*v3);
    if (vn < 1e-15) return (su2_t){x0, rad, 0.0, 0.0};
    double sc = rad / vn;
    return (su2_t){x0, sc*v1, sc*v2, sc*v3};
}

/* ---- TRUE O(2) = U(1) rtimes Z_2: s=0 => det=+1 (rot), s=1 => det=-1 (refl, trace=0) ---- */
typedef struct { int s; double th; } o2_t;

static inline o2_t o2_mul(o2_t a, o2_t b) {
    double th = (a.s == 0) ? (a.th + b.th) : (a.th - b.th);
    return (o2_t){a.s ^ b.s, wrap_pi(th)};
}
static inline o2_t o2_inv(o2_t a) {
    return (a.s == 0) ? (o2_t){0, -a.th} : (o2_t){1, a.th};
}
static inline void o2_add_field(double H[4], o2_t W, double b) {
    if (W.s == 0) { H[0] += b * cos(W.th); H[1] -= b * sin(W.th); }
    else          { H[2] += b * cos(W.th); H[3] += b * sin(W.th); }
}

static double sample_vonmises(rng_t *r, double kappa) {
    if (kappa < 1e-2) {
        for (;;) {
            double th = (2.0 * rng_u01(r) - 1.0) * M_PI;
            if (rng_u01(r) <= exp(kappa * (cos(th) - 1.0))) return th;
        }
    }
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

static o2_t o2_sample_vec(rng_t *r, const double H[4]) {
    double kp = sqrt(H[0]*H[0] + H[1]*H[1]);
    double km = sqrt(H[2]*H[2] + H[3]*H[3]);
    double lp = log_i0(kp), lm = log_i0(km);
    double mx = (lp > lm) ? lp : lm;
    double wp = exp(lp - mx), wm = exp(lm - mx);
    if (rng_u01(r) < wp / (wp + wm)) {
        double phi0 = (kp > 1e-14) ? atan2(H[1], H[0]) : 0.0;
        return (o2_t){0, wrap_pi(phi0 + sample_vonmises(r, kp))};
    } else {
        double phi1 = (km > 1e-14) ? atan2(H[3], H[2]) : 0.0;
        return (o2_t){1, wrap_pi(phi1 + sample_vonmises(r, km))};
    }
}

/* ---- Anisotropic 4D Lattice (Ls x Ls x Ls x Lt) ---- */
typedef struct {
    int L[4], V;
    int *up, *dn, *par;
} flat_t;

static inline int f_idx(const int L[4], int x0, int x1, int x2, int x3) {
    return ((x0 * L[1] + x1) * L[2] + x2) * L[3] + x3;
}

static void flat_init(flat_t *lat, int Ls, int Lt) {
    lat->L[0] = Ls; lat->L[1] = Ls; lat->L[2] = Ls; lat->L[3] = Lt;
    lat->V = Ls * Ls * Ls * Lt;
    lat->up = (int *)malloc((size_t)lat->V * 4 * sizeof(int));
    lat->dn = (int *)malloc((size_t)lat->V * 4 * sizeof(int));
    lat->par = (int *)malloc((size_t)lat->V * sizeof(int));
    for (int x0 = 0; x0 < Ls; x0++)
    for (int x1 = 0; x1 < Ls; x1++)
    for (int x2 = 0; x2 < Ls; x2++)
    for (int x3 = 0; x3 < Lt; x3++) {
        int id = f_idx(lat->L, x0, x1, x2, x3);
        int c[4] = {x0, x1, x2, x3};
        lat->par[id] = (x0 + x1 + x2 + x3) & 1;
        for (int mu = 0; mu < 4; mu++) {
            int cp[4] = {c[0], c[1], c[2], c[3]}; cp[mu] = (cp[mu] + 1) % lat->L[mu];
            int cm[4] = {c[0], c[1], c[2], c[3]}; cm[mu] = (cm[mu] + lat->L[mu] - 1) % lat->L[mu];
            lat->up[4*id + mu] = f_idx(lat->L, cp[0], cp[1], cp[2], cp[3]);
            lat->dn[4*id + mu] = f_idx(lat->L, cm[0], cm[1], cm[2], cm[3]);
        }
    }
}

static void flat_free(flat_t *lat) { free(lat->up); free(lat->dn); free(lat->par); }

static void sweep_su2(const flat_t *lat, su2_t *U, double b, int do_or, rng_t *rng) {
    for (int p = 0; p < 2; p++)
    for (int mu = 0; mu < 4; mu++)
    for (int x = 0; x < lat->V; x++) {
        if (lat->par[x] != p) continue;
        int u = 4 * x + mu;
        su2_t H = {0.0, 0.0, 0.0, 0.0};
        if (b > 0.0) {
            int xpm = lat->up[4*x + mu];
            for (int nu = 0; nu < 4; nu++) {
                if (nu == mu) continue;
                int xpn = lat->up[4*x + nu];
                su2_t Wf = su2_mul_dag(su2_mul_dag(U[4*xpm + nu], U[4*xpn + mu]), U[4*x + nu]);
                int xmn = lat->dn[4*x + nu], xpmmn = lat->dn[4*xpm + nu];
                su2_t Wb = su2_mul(su2_mul_dag(su2_dag(U[4*xpmmn + nu]), U[4*xmn + mu]), U[4*xmn + nu]);
                H = su2_add(H, su2_add(su2_dag(Wf), su2_dag(Wb)));
            }
            H = su2_scale(H, b);
        }
        double nrm = su2_norm(H);
        if (do_or) {
            if (nrm > 1e-12) {
                su2_t Hhat = su2_scale(H, 1.0 / nrm);
                double d = su2_dot(U[u], Hhat);
                U[u] = su2_sub(su2_scale(Hhat, 2.0 * d), U[u]);
                double un = su2_norm(U[u]);
                if (un > 1e-12) U[u] = su2_scale(U[u], 1.0 / un);
            }
        } else {
            su2_t X = su2_sample_hb(rng, nrm);
            U[u] = (nrm > 1e-12) ? su2_mul(X, su2_scale(H, 1.0 / nrm)) : X;
        }
    }
}

static void sweep_u1(const flat_t *lat, double *U, double b, int do_or, rng_t *rng) {
    for (int p = 0; p < 2; p++)
    for (int mu = 0; mu < 4; mu++)
    for (int x = 0; x < lat->V; x++) {
        if (lat->par[x] != p) continue;
        int u = 4 * x + mu;
        double Hc = 0.0, Hs = 0.0;
        if (b > 0.0) {
            int xpm = lat->up[4*x + mu];
            for (int nu = 0; nu < 4; nu++) {
                if (nu == mu) continue;
                int xpn = lat->up[4*x + nu];
                double af = U[4*xpm + nu] - U[4*xpn + mu] - U[4*x + nu];
                Hc += cos(af); Hs -= sin(af);
                int xmn = lat->dn[4*x + nu], xpmmn = lat->dn[4*xpm + nu];
                double ab = -U[4*xpmmn + nu] - U[4*xmn + mu] + U[4*xmn + nu];
                Hc += cos(ab); Hs -= sin(ab);
            }
            Hc *= b; Hs *= b;
        }
        double kap = sqrt(Hc*Hc + Hs*Hs);
        double phi0 = (kap > 1e-14) ? atan2(Hs, Hc) : 0.0;
        if (do_or) { if (kap > 1e-14) U[u] = wrap_pi(2.0 * phi0 - U[u]); }
        else       { U[u] = wrap_pi(phi0 + sample_vonmises(rng, kap)); }
    }
}

static void sweep_o2(const flat_t *lat, o2_t *U, double b, rng_t *rng) {
    for (int p = 0; p < 2; p++)
    for (int mu = 0; mu < 4; mu++)
    for (int x = 0; x < lat->V; x++) {
        if (lat->par[x] != p) continue;
        int u = 4 * x + mu;
        double H[4] = {0.0, 0.0, 0.0, 0.0};
        if (b > 0.0) {
            int xpm = lat->up[4*x + mu];
            for (int nu = 0; nu < 4; nu++) {
                if (nu == mu) continue;
                int xpn = lat->up[4*x + nu];
                o2_t Wf = o2_mul(o2_mul(U[4*xpm + nu], o2_inv(U[4*xpn + mu])), o2_inv(U[4*x + nu]));
                int xmn = lat->dn[4*x + nu], xpmmn = lat->dn[4*xpm + nu];
                o2_t Wb = o2_mul(o2_mul(o2_inv(U[4*xpmmn + nu]), o2_inv(U[4*xmn + mu])), U[4*xmn + nu]);
                o2_add_field(H, Wf, b);
                o2_add_field(H, Wb, b);
            }
        }
        U[u] = o2_sample_vec(rng, H);
    }
}

static double total_plaq_sum(const flat_t *lat, int group_id, const su2_t *U0, const o2_t *U1, const double *U2) {
    double sp = 0.0;
    for (int x = 0; x < lat->V; x++)
    for (int mu = 0; mu < 4; mu++)
    for (int nu = mu + 1; nu < 4; nu++) {
        int xpm = lat->up[4*x + mu], xpn = lat->up[4*x + nu];
        if (group_id == 0) {
            sp += su2_mul_dag(su2_mul_dag(su2_mul(U0[4*x+mu], U0[4*xpm+nu]), U0[4*xpn+mu]), U0[4*x+nu]).a0;
        } else if (group_id == 2) {
            sp += cos(U2[4*x+mu] + U2[4*xpm+nu] - U2[4*xpn+mu] - U2[4*x+nu]);
        } else {
            o2_t P = o2_mul(o2_mul(o2_mul(U1[4*x+mu], U1[4*xpm+nu]), o2_inv(U1[4*xpn+mu])), o2_inv(U1[4*x+nu]));
            if (P.s == 0) sp += cos(P.th);
        }
    }
    return sp;
}

/*
 * Exact 1-plaquette calibration histogram (S in [-1, 1], binned into n_bins).
 * Tests WHAM complex-beta zero finding against exact analytic zeros:
 *   SU(2): j_{1,1} = 3.83170597 i
 *   U(1) : j_{0,1} = 2.40482556 i
 *   O(2) : I_0(z) = -1 -> z_* = +-1.32664 +- 3.16273 i
 */
void sample_one_plaq_hist(
    int group_id,
    double b,
    int n_samples,
    int n_bins,
    double s_min,
    double s_max,
    uint64_t seed,
    double *hist_out
) {
    memset(hist_out, 0, (size_t)n_bins * sizeof(double));
    rng_t rng; rng_init(&rng, seed);
    double inv_w = (double)n_bins / (s_max - s_min);
    for (int i = 0; i < n_samples; i++) {
        double s = 0.0;
        if (group_id == 0) {
            su2_t U = su2_sample_hb(&rng, b);
            s = U.a0;
        } else if (group_id == 2) {
            double th = sample_vonmises(&rng, b);
            s = cos(th);
        } else {
            double H[4] = {b, 0.0, 0.0, 0.0};
            o2_t U = o2_sample_vec(&rng, H);
            s = (U.s == 0) ? cos(U.th) : 0.0;
        }
        int bi = (int)floor((s - s_min) * inv_w);
        if (bi < 0) bi = 0;
        if (bi >= n_bins) bi = n_bins - 1;
        hist_out[bi] += 1.0;
    }
}

/*
 * Collect high-statistics plaquette-sum histogram S = sum_p Re(U_p) on Ls^3 x Lt
 * at coupling b (for exact WHAM multi-histogram complex-beta reweighting).
 * Also returns [mean_S, var_S] in stats_out[2].
 */
void run_fisher_hist_chain(
    int group_id,
    int Ls,
    int Lt,
    double b,
    int n_therm,
    int n_meas,
    int n_skip,
    int n_bins,
    double s_min,
    double s_max,
    uint64_t seed,
    double *hist_out,   /* length n_bins */
    double *stats_out   /* length 2: [mean_S, var_S] */
) {
    memset(hist_out, 0, (size_t)n_bins * sizeof(double));
    flat_t lat; flat_init(&lat, Ls, Lt);
    int Nl = 4 * lat.V;
    rng_t rng; rng_init(&rng, seed);

    su2_t *U0 = NULL; o2_t *U1 = NULL; double *U2 = NULL;
    if (group_id == 0) {
        U0 = (su2_t *)malloc((size_t)Nl * sizeof(su2_t));
        for (int i = 0; i < Nl; i++) U0[i] = su2_sample_hb(&rng, 0.0);
    } else if (group_id == 2) {
        U2 = (double *)malloc((size_t)Nl * sizeof(double));
        for (int i = 0; i < Nl; i++) U2[i] = (2.0 * rng_u01(&rng) - 1.0) * M_PI;
    } else {
        U1 = (o2_t *)malloc((size_t)Nl * sizeof(o2_t));
        for (int i = 0; i < Nl; i++) U1[i] = (o2_t){(rng_u01(&rng) < 0.5) ? 0 : 1, (2.0 * rng_u01(&rng) - 1.0) * M_PI};
    }

    for (int t = 0; t < n_therm; t++) {
        if (group_id == 0)      { sweep_su2(&lat, U0, b, 0, &rng); sweep_su2(&lat, U0, b, 1, &rng); }
        else if (group_id == 2) { sweep_u1(&lat, U2, b, 0, &rng);  sweep_u1(&lat, U2, b, 1, &rng);  }
        else                    { sweep_o2(&lat, U1, b, &rng);     sweep_o2(&lat, U1, b, &rng);     }
    }

    double inv_w = (double)n_bins / (s_max - s_min);
    double sum1 = 0.0, sum2 = 0.0;
    for (int m = 0; m < n_meas; m++) {
        for (int sk = 0; sk < n_skip; sk++) {
            if (group_id == 0)      { sweep_su2(&lat, U0, b, 0, &rng); sweep_su2(&lat, U0, b, 1, &rng); }
            else if (group_id == 2) { sweep_u1(&lat, U2, b, 0, &rng);  sweep_u1(&lat, U2, b, 1, &rng);  }
            else                    { sweep_o2(&lat, U1, b, &rng);     sweep_o2(&lat, U1, b, &rng);     }
        }
        double s = total_plaq_sum(&lat, group_id, U0, U1, U2);
        sum1 += s; sum2 += s * s;
        int bi = (int)floor((s - s_min) * inv_w);
        if (bi < 0) bi = 0;
        if (bi >= n_bins) bi = n_bins - 1;
        hist_out[bi] += 1.0;
    }

    double mu = sum1 / (double)n_meas;
    stats_out[0] = mu;
    stats_out[1] = fmax(0.0, sum2 / (double)n_meas - mu * mu);

    if (U0) free(U0);
    if (U1) free(U1);
    if (U2) free(U2);
    flat_free(&lat);
}
