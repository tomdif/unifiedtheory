/*
 * _wave34_binary_cube_and_oneill3_kernel.c
 *
 * Wave 34 12-Core Outside-the-Box Pillar-4 C Kernel:
 *   - ST1: Exact single-link staple vs full-action check (< 1e-13) on rectangular torus
 *          for SU(2), U(1), TRUE O(2) with Alice-plaquette penalty gamma >= 0,
 *          plus exact SU(2) microcanonical over-relaxation conservation (< 1e-14)!
 *   - Exp A (#58 WILSON_BINARY_CUBE E(N,b)/A(N,b)):
 *       * run_rect_plaq_chain: exact heat-bath (+ OR for SU(2)) plaquette & Alice density
 *         on arbitrary rectangular torus (L0, L1, L2, L3) with explicit init_hot & gamma!
 *       * run_cube_0pp_gap_chain: zero-momentum reflection-even electric-neutral 0++
 *         spatial cube correlators on (N, N, N, Lt) (3-level & 6-level 3D APE smeared for SU(2);
 *         unsmeared + adjoint Polyakov + smeared for U(1) and ordered TRUE O(2)).
 *   - Exp C (Track Omega-1 3^4 Lott-O'Neill Volume Scaling):
 *       * sample_Lto4_configs: thermalized L^4 configs for SU(2) and U(1) (arbitrary L).
 *
 * Strictly confined to mass_gap_swarm_20261221/route_f_formal_comp/.
 * Compile: clang -O3 -Wall -Wextra -Werror -shared -fPIC ... -lm
 */

#include <math.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

/* ======================= RNG (xoshiro256**) ======================= */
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
    uint64_t x = seed ^ 0x34a8c1f7e50b291dULL;
    for (int i = 0; i < 4; i++) r->s[i] = splitmix64(&x);
    r->has_gauss = 0;
    r->gauss_spare = 0.0;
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

/* ======================= Group Algebra (SU(2), U(1), TRUE O(2)) ======================= */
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
static inline su2_t su2_proj(su2_t m) {
    double n = su2_norm(m);
    return (n > 1e-14) ? su2_scale(m, 1.0 / n) : (su2_t){1.0, 0.0, 0.0, 0.0};
}

static inline o2_t o2_mul(o2_t a, o2_t b) {
    return (o2_t){ a.s ^ b.s, wrap_pi((b.s ? -a.th : a.th) + b.th) };
}
static inline o2_t o2_inv(o2_t a) { return (o2_t){ a.s, a.s ? a.th : -a.th }; }

static inline void o2_add_field(double H[4], o2_t W, double coeff) {
    if (W.s == 0) { H[0] += coeff * cos(W.th); H[1] -= coeff * sin(W.th); }
    else          { H[2] += coeff * cos(W.th); H[3] += coeff * sin(W.th); }
}

/* ======================= Exact Heat-Bath Samplers ======================= */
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

static o2_t o2_sample_from_vec_gamma(rng_t *r, const double H[4], double gamma, int n_even, int n_odd) {
    double kp = sqrt(H[0]*H[0] + H[1]*H[1]);
    double km = sqrt(H[2]*H[2] + H[3]*H[3]);
    /* If u.s == 0, odd staples (W.s==1) give Alice plaquettes (-gamma * n_odd);
     * if u.s == 1, even staples (W.s==0) give Alice plaquettes (-gamma * n_even). */
    double lp = log_i0(kp) - gamma * (double)n_odd;
    double lm = log_i0(km) - gamma * (double)n_even;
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

/* ======================= Anisotropic 4D Torus ======================= */
typedef struct {
    int L[4], V;
    int *up, *dn, *par, *coords;
} lat4_t;

static inline int l4_idx(const int L[4], int x0, int x1, int x2, int x3) {
    return (((x0 % L[0] + L[0]) % L[0]) * L[1] + ((x1 % L[1] + L[1]) % L[1])) * L[2] * L[3]
         + ((x2 % L[2] + L[2]) % L[2]) * L[3] + ((x3 % L[3] + L[3]) % L[3]);
}

static void lat4_init(lat4_t *lat, int L0, int L1, int L2, int L3) {
    lat->L[0] = L0; lat->L[1] = L1; lat->L[2] = L2; lat->L[3] = L3;
    lat->V = L0 * L1 * L2 * L3;
    lat->up = (int *)malloc((size_t)4 * lat->V * sizeof(int));
    lat->dn = (int *)malloc((size_t)4 * lat->V * sizeof(int));
    lat->par = (int *)malloc((size_t)lat->V * sizeof(int));
    lat->coords = (int *)malloc((size_t)4 * lat->V * sizeof(int));
    for (int x0 = 0; x0 < L0; x0++)
    for (int x1 = 0; x1 < L1; x1++)
    for (int x2 = 0; x2 < L2; x2++)
    for (int x3 = 0; x3 < L3; x3++) {
        int id = l4_idx(lat->L, x0, x1, x2, x3);
        lat->coords[4*id+0] = x0; lat->coords[4*id+1] = x1;
        lat->coords[4*id+2] = x2; lat->coords[4*id+3] = x3;
        lat->par[id] = (x0 + x1 + x2 + x3) & 1;
        int c[4] = {x0, x1, x2, x3};
        for (int mu = 0; mu < 4; mu++) {
            int cp[4] = {c[0], c[1], c[2], c[3]};
            int cm[4] = {c[0], c[1], c[2], c[3]};
            cp[mu] = (cp[mu] + 1) % lat->L[mu];
            cm[mu] = (cm[mu] + lat->L[mu] - 1) % lat->L[mu];
            lat->up[4*id + mu] = l4_idx(lat->L, cp[0], cp[1], cp[2], cp[3]);
            lat->dn[4*id + mu] = l4_idx(lat->L, cm[0], cm[1], cm[2], cm[3]);
        }
    }
}

static void lat4_free(lat4_t *lat) {
    free(lat->up); free(lat->dn); free(lat->par); free(lat->coords);
}

static void measure_o2_det_lines(const lat4_t *lat, const o2_t *U, double det_avg[4]) {
    for (int mu = 0; mu < 4; mu++) {
        double sum = 0.0;
        int cnt = 0, Lmu = lat->L[mu];
        for (int x = 0; x < lat->V; x++) {
            if (lat->coords[4*x + mu] != 0) continue;
            int s = 0, cur = x;
            for (int k = 0; k < Lmu; k++) { s ^= U[4*cur + mu].s; cur = lat->up[4*cur + mu]; }
            sum += (s == 0) ? 1.0 : -1.0;
            cnt++;
        }
        det_avg[mu] = sum / (double)cnt;
    }
}

/* ======================= Exact Sweeps ======================= */
static inline su2_t su2_staple_sum(const lat4_t *lat, const su2_t *U, int x, int mu) {
    int xpm = lat->up[4*x + mu];
    su2_t H = {0.0, 0.0, 0.0, 0.0};
    for (int nu = 0; nu < 4; nu++) {
        if (nu == mu) continue;
        int xpn = lat->up[4*x + nu];
        su2_t Wf = su2_dag(su2_mul_dag(su2_mul_dag(U[4*xpm + nu], U[4*xpn + mu]), U[4*x + nu]));
        int xmn = lat->dn[4*x + nu], xpmmn = lat->dn[4*xpm + nu];
        su2_t Wb = su2_dag(su2_mul(su2_mul_dag(su2_dag(U[4*xpmmn + nu]), U[4*xmn + mu]), U[4*xmn + nu]));
        H = su2_add(H, su2_add(Wf, Wb));
    }
    return H;
}

static void sweep_su2_hb(const lat4_t *lat, su2_t *U, double b, rng_t *rng) {
    for (int p = 0; p < 2; p++)
    for (int mu = 0; mu < 4; mu++)
    for (int x = 0; x < lat->V; x++) {
        if (lat->par[x] != p) continue;
        int u = 4 * x + mu;
        su2_t H = su2_staple_sum(lat, U, x, mu);
        double n = su2_norm(H);
        if (n < 1e-14 || b < 1e-12) U[u] = su2_sample_hb(rng, 0.0);
        else U[u] = su2_mul(su2_sample_hb(rng, b * n), su2_scale(H, 1.0 / n));
    }
}

static void sweep_su2_or(const lat4_t *lat, su2_t *U) {
    for (int p = 0; p < 2; p++)
    for (int mu = 0; mu < 4; mu++)
    for (int x = 0; x < lat->V; x++) {
        if (lat->par[x] != p) continue;
        int u = 4 * x + mu;
        su2_t H = su2_staple_sum(lat, U, x, mu);
        double n = su2_norm(H);
        if (n < 1e-14) continue;
        su2_t Hhat = su2_scale(H, 1.0 / n);
        /* Exact microcanonical reflection: U' = 2 <U, Hhat> Hhat - U */
        double c = 2.0 * su2_dot(U[u], Hhat);
        su2_t Un = { c*Hhat.a0 - U[u].a0, c*Hhat.a1 - U[u].a1, c*Hhat.a2 - U[u].a2, c*Hhat.a3 - U[u].a3 };
        U[u] = su2_proj(Un);
    }
}

static void sweep_u1_hb(const lat4_t *lat, double *U, double b, rng_t *rng) {
    for (int p = 0; p < 2; p++)
    for (int mu = 0; mu < 4; mu++)
    for (int x = 0; x < lat->V; x++) {
        if (lat->par[x] != p) continue;
        int u = 4 * x + mu;
        int xpm = lat->up[4*x + mu];
        double Hc = 0.0, Hs = 0.0;
        for (int nu = 0; nu < 4; nu++) {
            if (nu == mu) continue;
            int xpn = lat->up[4*x + nu];
            int xmn = lat->dn[4*x + nu], xpmmn = lat->dn[4*xpm + nu];
            double wf = U[4*xpm + nu] - U[4*xpn + mu] - U[4*x + nu];
            double wb = -U[4*xpmmn + nu] - U[4*xmn + mu] + U[4*xmn + nu];
            Hc += cos(-wf) + cos(-wb);
            Hs += sin(-wf) + sin(-wb);
        }
        double kap = b * sqrt(Hc * Hc + Hs * Hs);
        double ang = (kap > 1e-14) ? atan2(Hs, Hc) : 0.0;
        U[u] = wrap_pi(ang + sample_vonmises(rng, kap));
    }
}

static void sweep_o2_hb_gamma(const lat4_t *lat, o2_t *U, double b, double gamma, rng_t *rng) {
    for (int p = 0; p < 2; p++)
    for (int mu = 0; mu < 4; mu++)
    for (int x = 0; x < lat->V; x++) {
        if (lat->par[x] != p) continue;
        int u = 4 * x + mu;
        int xpm = lat->up[4*x + mu];
        double H[4] = {0.0, 0.0, 0.0, 0.0};
        int n_even = 0, n_odd = 0;
        for (int nu = 0; nu < 4; nu++) {
            if (nu == mu) continue;
            int xpn = lat->up[4*x + nu];
            int xmn = lat->dn[4*x + nu], xpmmn = lat->dn[4*xpm + nu];
            o2_t Wf = o2_mul(o2_mul(U[4*xpm + nu], o2_inv(U[4*xpn + mu])), o2_inv(U[4*x + nu]));
            o2_t Wb = o2_mul(o2_mul(o2_inv(U[4*xpmmn + nu]), o2_inv(U[4*xmn + mu])), U[4*xmn + nu]);
            if (Wf.s == 0) n_even++; else n_odd++;
            if (Wb.s == 0) n_even++; else n_odd++;
            o2_add_field(H, Wf, b);
            o2_add_field(H, Wb, b);
        }
        U[u] = o2_sample_from_vec_gamma(rng, H, gamma, n_even, n_odd);
    }
}

/* ======================= ST1: MANDATORY EXACT SELF-TEST ======================= */
void test_wave34_exact(uint64_t seed, double *out_errs /* [4] */) {
    lat4_t lat;
    lat4_init(&lat, 4, 2, 4, 4);
    rng_t rng; rng_init(&rng, seed);
    double b = 1.75, gamma = 1.35;

    /* 1. SU(2) staple & OR energy conservation */
    su2_t *Us = (su2_t *)malloc((size_t)4 * lat.V * sizeof(su2_t));
    for (int u = 0; u < 4 * lat.V; u++) Us[u] = su2_sample_hb(&rng, 0.0);
    double err_su2 = 0.0, err_or = 0.0;
    for (int tr = 0; tr < 20; tr++) {
        int x = (int)(rng_u64(&rng) % (uint64_t)lat.V);
        int mu = tr & 3;
        int u = 4 * x + mu;
        su2_t u_old = Us[u], u_new = su2_sample_hb(&rng, 0.0);
        double S1 = 0.0, S2 = 0.0;
        for (int pass = 0; pass < 2; pass++) {
            Us[u] = (pass == 0) ? u_old : u_new;
            double S = 0.0;
            for (int y = 0; y < lat.V; y++)
            for (int a = 0; a < 4; a++)
            for (int c = a + 1; c < 4; c++) {
                int ypa = lat.up[4*y + a], ypc = lat.up[4*y + c];
                su2_t P = su2_mul_dag(su2_mul_dag(su2_mul(Us[4*y+a], Us[4*ypa+c]), Us[4*ypc+a]), Us[4*y+c]);
                S += b * P.a0;
            }
            if (pass == 0) S1 = S; else S2 = S;
        }
        Us[u] = u_old;
        su2_t H = su2_staple_sum(&lat, Us, x, mu);
        double dS = b * (su2_dot(u_new, H) - su2_dot(u_old, H));
        double e = fabs((S2 - S1) - dS);
        if (e > err_su2) err_su2 = e;

        /* Check microcanonical OR conservation */
        double n = su2_norm(H);
        if (n > 1e-12) {
            su2_t Hhat = su2_scale(H, 1.0 / n);
            double c = 2.0 * su2_dot(u_old, Hhat);
            su2_t u_or = su2_proj((su2_t){c*Hhat.a0 - u_old.a0, c*Hhat.a1 - u_old.a1, c*Hhat.a2 - u_old.a2, c*Hhat.a3 - u_old.a3});
            Us[u] = u_or;
            double S_or = 0.0;
            for (int y = 0; y < lat.V; y++)
            for (int a = 0; a < 4; a++)
            for (int c2 = a + 1; c2 < 4; c2++) {
                int ypa = lat.up[4*y + a], ypc = lat.up[4*y + c2];
                su2_t P = su2_mul_dag(su2_mul_dag(su2_mul(Us[4*y+a], Us[4*ypa+c2]), Us[4*ypc+a]), Us[4*y+c2]);
                S_or += b * P.a0;
            }
            Us[u] = u_old;
            double eor = fabs(S_or - S1);
            if (eor > err_or) err_or = eor;
        }
    }

    /* 2. U(1) staple check */
    double *Uu = (double *)malloc((size_t)4 * lat.V * sizeof(double));
    for (int u = 0; u < 4 * lat.V; u++) Uu[u] = (2.0 * rng_u01(&rng) - 1.0) * M_PI;
    double err_u1 = 0.0;
    for (int tr = 0; tr < 20; tr++) {
        int x = (int)(rng_u64(&rng) % (uint64_t)lat.V);
        int mu = tr & 3;
        int u = 4 * x + mu;
        double u_old = Uu[u], u_new = (2.0 * rng_u01(&rng) - 1.0) * M_PI;
        double S1 = 0.0, S2 = 0.0;
        for (int pass = 0; pass < 2; pass++) {
            Uu[u] = (pass == 0) ? u_old : u_new;
            double S = 0.0;
            for (int y = 0; y < lat.V; y++)
            for (int a = 0; a < 4; a++)
            for (int c = a + 1; c < 4; c++) {
                int ypa = lat.up[4*y + a], ypc = lat.up[4*y + c];
                S += b * cos(Uu[4*y+a] + Uu[4*ypa+c] - Uu[4*ypc+a] - Uu[4*y+c]);
            }
            if (pass == 0) S1 = S; else S2 = S;
        }
        Uu[u] = u_old;
        int xpm = lat.up[4*x + mu];
        double Hc = 0.0, Hs = 0.0;
        for (int nu = 0; nu < 4; nu++) {
            if (nu == mu) continue;
            int xpn = lat.up[4*x + nu], xmn = lat.dn[4*x + nu], xpmmn = lat.dn[4*xpm + nu];
            double wf = Uu[4*xpm + nu] - Uu[4*xpn + mu] - Uu[4*x + nu];
            double wb = -Uu[4*xpmmn + nu] - Uu[4*xmn + mu] + Uu[4*xmn + nu];
            Hc += cos(-wf) + cos(-wb); Hs += sin(-wf) + sin(-wb);
        }
        double dS = b * ((Hc * cos(u_new) + Hs * sin(u_new)) - (Hc * cos(u_old) + Hs * sin(u_old)));
        double e = fabs((S2 - S1) - dS);
        if (e > err_u1) err_u1 = e;
    }

    /* 3. TRUE O(2) with Alice-plaquette penalty gamma > 0 */
    o2_t *Uo = (o2_t *)malloc((size_t)4 * lat.V * sizeof(o2_t));
    for (int u = 0; u < 4 * lat.V; u++) Uo[u] = (o2_t){ (rng_u01(&rng) < 0.5) ? 0 : 1, (2.0*rng_u01(&rng) - 1.0)*M_PI };
    double err_o2 = 0.0;
    for (int tr = 0; tr < 20; tr++) {
        int x = (int)(rng_u64(&rng) % (uint64_t)lat.V);
        int mu = tr & 3;
        int u = 4 * x + mu;
        o2_t u_old = Uo[u];
        o2_t u_new = (o2_t){ (rng_u01(&rng) < 0.5) ? 0 : 1, (2.0*rng_u01(&rng) - 1.0)*M_PI };
        double S1 = 0.0, S2 = 0.0;
        for (int pass = 0; pass < 2; pass++) {
            Uo[u] = (pass == 0) ? u_old : u_new;
            double S = 0.0;
            for (int y = 0; y < lat.V; y++)
            for (int a = 0; a < 4; a++)
            for (int c = a + 1; c < 4; c++) {
                int ypa = lat.up[4*y + a], ypc = lat.up[4*y + c];
                o2_t P = o2_mul(o2_mul(o2_mul(Uo[4*y+a], Uo[4*ypa+c]), o2_inv(Uo[4*ypc+a])), o2_inv(Uo[4*y+c]));
                S += (P.s == 0) ? (b * cos(P.th)) : (-gamma);
            }
            if (pass == 0) S1 = S; else S2 = S;
        }
        Uo[u] = u_old;
        int xpm = lat.up[4*x + mu];
        double H[4] = {0,0,0,0};
        int n_even = 0, n_odd = 0;
        for (int nu = 0; nu < 4; nu++) {
            if (nu == mu) continue;
            int xpn = lat.up[4*x + nu], xmn = lat.dn[4*x + nu], xpmmn = lat.dn[4*xpm + nu];
            o2_t Wf = o2_mul(o2_mul(Uo[4*xpm + nu], o2_inv(Uo[4*xpn + mu])), o2_inv(Uo[4*x + nu]));
            o2_t Wb = o2_mul(o2_mul(o2_inv(Uo[4*xpmmn + nu]), o2_inv(Uo[4*xmn + mu])), Uo[4*xmn + nu]);
            if (Wf.s == 0) n_even++; else n_odd++;
            if (Wb.s == 0) n_even++; else n_odd++;
            o2_add_field(H, Wf, b);
            o2_add_field(H, Wb, b);
        }
        double d_old = (u_old.s == 0) ? (H[0]*cos(u_old.th) + H[1]*sin(u_old.th) - gamma * n_odd)
                                      : (H[2]*cos(u_old.th) + H[3]*sin(u_old.th) - gamma * n_even);
        double d_new = (u_new.s == 0) ? (H[0]*cos(u_new.th) + H[1]*sin(u_new.th) - gamma * n_odd)
                                      : (H[2]*cos(u_new.th) + H[3]*sin(u_new.th) - gamma * n_even);
        double e = fabs((S2 - S1) - (d_new - d_old));
        if (e > err_o2) err_o2 = e;
    }

    out_errs[0] = err_su2;
    out_errs[1] = err_u1;
    out_errs[2] = err_o2;
    out_errs[3] = err_or;
    free(Us); free(Uu); free(Uo); lat4_free(&lat);
}

/* ======================= EXP A1: RECTANGULAR-TORUS PLAQUETTE & ALICE CHAIN ======================= */
void run_rect_plaq_chain(
    int group_id, int L0, int L1, int L2, int L3, double b, double gamma, int init_hot,
    int n_therm, int n_meas, int n_skip, uint64_t seed, double *out_res /* [5] */
) {
    lat4_t lat;
    lat4_init(&lat, L0, L1, L2, L3);
    rng_t rng; rng_init(&rng, seed);
    double sp = 0.0, sp2 = 0.0, triv_sum = 0.0, alice_sum = 0.0, det0_sum = 0.0;
    int total = n_therm + n_meas * n_skip;
    double inv_Np = 1.0 / (6.0 * (double)lat.V);

    if (group_id == 0) {
        su2_t *U = (su2_t *)malloc((size_t)4 * lat.V * sizeof(su2_t));
        for (int u = 0; u < 4 * lat.V; u++)
            U[u] = init_hot ? su2_sample_hb(&rng, 0.0) : (su2_t){1.0, 0.0, 0.0, 0.0};
        for (int sw = 0; sw < total; sw++) {
            sweep_su2_hb(&lat, U, b, &rng);
            if (b > 0.8) sweep_su2_or(&lat, U);
            if (sw >= n_therm && ((sw - n_therm) % n_skip == 0)) {
                double p = 0.0;
                for (int x = 0; x < lat.V; x++)
                for (int a = 0; a < 4; a++)
                for (int c = a + 1; c < 4; c++) {
                    int ypa = lat.up[4*x + a], ypc = lat.up[4*x + c];
                    su2_t P = su2_mul_dag(su2_mul_dag(su2_mul(U[4*x+a], U[4*ypa+c]), U[4*ypc+a]), U[4*x+c]);
                    p += P.a0;
                }
                p *= inv_Np;
                sp += p; sp2 += p * p;
            }
        }
        free(U);
    } else if (group_id == 1) {
        double *U = (double *)calloc((size_t)4 * lat.V, sizeof(double));
        if (init_hot) {
            for (int u = 0; u < 4 * lat.V; u++) U[u] = (2.0 * rng_u01(&rng) - 1.0) * M_PI;
        }
        for (int sw = 0; sw < total; sw++) {
            sweep_u1_hb(&lat, U, b, &rng);
            if (sw >= n_therm && ((sw - n_therm) % n_skip == 0)) {
                double p = 0.0;
                for (int x = 0; x < lat.V; x++)
                for (int a = 0; a < 4; a++)
                for (int c = a + 1; c < 4; c++) {
                    int ypa = lat.up[4*x + a], ypc = lat.up[4*x + c];
                    p += cos(U[4*x+a] + U[4*ypa+c] - U[4*ypc+a] - U[4*x+c]);
                }
                p *= inv_Np;
                sp += p; sp2 += p * p;
            }
        }
        free(U);
    } else {
        o2_t *U = (o2_t *)calloc((size_t)4 * lat.V, sizeof(o2_t));
        if (init_hot) {
            for (int u = 0; u < 4 * lat.V; u++)
                U[u] = (o2_t){ (rng_u01(&rng) < 0.5) ? 0 : 1, (2.0 * rng_u01(&rng) - 1.0) * M_PI };
        }
        for (int sw = 0; sw < total; sw++) {
            sweep_o2_hb_gamma(&lat, U, b, gamma, &rng);
            if (sw >= n_therm && ((sw - n_therm) % n_skip == 0)) {
                double p = 0.0, al = 0.0;
                for (int x = 0; x < lat.V; x++)
                for (int a = 0; a < 4; a++)
                for (int c = a + 1; c < 4; c++) {
                    int ypa = lat.up[4*x + a], ypc = lat.up[4*x + c];
                    o2_t P = o2_mul(o2_mul(o2_mul(U[4*x+a], U[4*ypa+c]), o2_inv(U[4*ypc+a])), o2_inv(U[4*x+c]));
                    if (P.s == 0) p += cos(P.th); else al += 1.0;
                }
                p *= inv_Np; al *= inv_Np;
                sp += p; sp2 += p * p; alice_sum += al;
                double dl[4];
                measure_o2_det_lines(&lat, U, dl);
                det0_sum += fabs(dl[0]);
                if (dl[0] > 0.5 && dl[1] > 0.5 && dl[2] > 0.5 && dl[3] > 0.5) triv_sum += 1.0;
            }
        }
        free(U);
    }

    double inv = 1.0 / (double)n_meas;
    out_res[0] = sp * inv;
    out_res[1] = sp2 * inv;
    out_res[2] = triv_sum * inv;
    out_res[3] = alice_sum * inv;
    out_res[4] = det0_sum * inv;
    lat4_free(&lat);
}

/* ======================= EXP A2: 0++ ZERO-MOMENTUM CUBE GAP CORRELATOR ======================= */
static void ape_smear_3d_su2(const lat4_t *lat, const su2_t *U_in, su2_t *U_out, int n_sm) {
    int Nf = 4 * lat->V;
    su2_t *cur = (su2_t *)malloc((size_t)Nf * sizeof(su2_t));
    su2_t *nxt = (su2_t *)malloc((size_t)Nf * sizeof(su2_t));
    memcpy(cur, U_in, (size_t)Nf * sizeof(su2_t));
    for (int st = 0; st < n_sm; st++) {
        memcpy(nxt, cur, (size_t)Nf * sizeof(su2_t));
        for (int x = 0; x < lat->V; x++)
        for (int mu = 0; mu < 3; mu++) {
            int xpm = lat->up[4*x + mu];
            su2_t M = cur[4*x + mu];
            for (int nu = 0; nu < 3; nu++) {
                if (nu == mu) continue;
                int xpn = lat->up[4*x + nu], xmn = lat->dn[4*x + nu], xpmmn = lat->dn[4*xpm + nu];
                su2_t Sf = su2_mul_dag(su2_mul(cur[4*x + nu], cur[4*xpn + mu]), cur[4*xpm + nu]);
                su2_t Sb = su2_mul(su2_mul(su2_dag(cur[4*xmn + nu]), cur[4*xmn + mu]), cur[4*xpmmn + nu]);
                M = su2_add(M, su2_scale(su2_add(Sf, Sb), 0.5));
            }
            nxt[4*x + mu] = su2_proj(M);
        }
        su2_t *tmp = cur; cur = nxt; nxt = tmp;
    }
    memcpy(U_out, cur, (size_t)Nf * sizeof(su2_t));
    free(cur); free(nxt);
}

void run_cube_0pp_gap_chain(
    int group_id, int N, int Lt, double b,
    int n_therm, int n_meas, int n_skip, uint64_t seed,
    double *out_means /* [3] */, double *out_corrs /* [3*(Lt/2+1)] */, double *out_diag /* [3] */
) {
    int half = Lt / 2 + 1;
    lat4_t lat;
    lat4_init(&lat, N, N, N, Lt);
    rng_t rng; rng_init(&rng, seed);
    memset(out_means, 0, 3 * sizeof(double));
    memset(out_corrs, 0, (size_t)3 * half * sizeof(double));
    double sp = 0.0, triv_sum = 0.0;
    double *ops = (double *)malloc((size_t)3 * Lt * sizeof(double));
    double inv_V3 = 1.0 / (double)(N * N * N);
    double inv_A2 = 1.0 / (double)(N * N);
    int total = n_therm + n_meas * n_skip;

    if (group_id == 0) {
        su2_t *U   = (su2_t *)malloc((size_t)4 * lat.V * sizeof(su2_t));
        su2_t *Us3 = (su2_t *)malloc((size_t)4 * lat.V * sizeof(su2_t));
        su2_t *Us6 = (su2_t *)malloc((size_t)4 * lat.V * sizeof(su2_t));
        for (int u = 0; u < 4 * lat.V; u++) U[u] = (su2_t){1.0, 0.0, 0.0, 0.0};
        for (int sw = 0; sw < total; sw++) {
            sweep_su2_hb(&lat, U, b, &rng);
            if (b > 0.8) sweep_su2_or(&lat, U);
            if (sw >= n_therm && ((sw - n_therm) % n_skip == 0)) {
                double p = 0.0;
                for (int x = 0; x < lat.V; x++)
                for (int a = 0; a < 4; a++)
                for (int c = a + 1; c < 4; c++) {
                    int ypa = lat.up[4*x + a], ypc = lat.up[4*x + c];
                    p += su2_mul_dag(su2_mul_dag(su2_mul(U[4*x+a], U[4*ypa+c]), U[4*ypc+a]), U[4*x+c]).a0;
                }
                sp += p / (6.0 * (double)lat.V);
                ape_smear_3d_su2(&lat, U, Us3, 3);
                ape_smear_3d_su2(&lat, Us3, Us6, 3);
                for (int t = 0; t < Lt; t++) {
                    double o0 = 0.0, o1 = 0.0, o2 = 0.0;
                    for (int u = 0; u < N; u++)
                    for (int v = 0; v < N; v++)
                    for (int y = 0; y < N; y++) {
                        int x = l4_idx(lat.L, u, v, y, t);
                        for (int a = 0; a < 3; a++)
                        for (int c = a + 1; c < 3; c++) {
                            int xpa = lat.up[4*x+a], xpc = lat.up[4*x+c];
                            o0 += su2_mul_dag(su2_mul_dag(su2_mul(Us3[4*x+a], Us3[4*xpa+c]), Us3[4*xpc+a]), Us3[4*x+c]).a0;
                            o2 += su2_mul_dag(su2_mul_dag(su2_mul(Us6[4*x+a], Us6[4*xpa+c]), Us6[4*xpc+a]), Us6[4*x+c]).a0;
                        }
                    }
                    for (int dir = 0; dir < 3; dir++)
                    for (int a = 0; a < N; a++)
                    for (int c = 0; c < N; c++) {
                        su2_t Pl = {1,0,0,0};
                        for (int k = 0; k < N; k++) {
                            int x = (dir == 0) ? l4_idx(lat.L, k, a, c, t)
                                  : (dir == 1) ? l4_idx(lat.L, a, k, c, t)
                                               : l4_idx(lat.L, a, c, k, t);
                            Pl = su2_mul(Pl, Us3[4*x + dir]);
                        }
                        o1 += 4.0 * Pl.a0 * Pl.a0 - 1.0;
                    }
                    ops[0*Lt + t] = o0 * (inv_V3 / 3.0);
                    ops[1*Lt + t] = o1 * (inv_A2 / 3.0);
                    ops[2*Lt + t] = o2 * (inv_V3 / 3.0);
                }
                for (int ch = 0; ch < 3; ch++) {
                    double m = 0.0;
                    for (int t = 0; t < Lt; t++) m += ops[ch*Lt + t];
                    out_means[ch] += m / (double)Lt;
                    for (int dt = 0; dt < half; dt++) {
                        double cc = 0.0;
                        for (int t = 0; t < Lt; t++) cc += ops[ch*Lt + t] * ops[ch*Lt + (t + dt) % Lt];
                        out_corrs[ch*half + dt] += cc / (double)Lt;
                    }
                }
            }
        }
        free(U); free(Us3); free(Us6);
    } else if (group_id == 1) {
        double *U = (double *)calloc((size_t)4 * lat.V, sizeof(double));
        for (int sw = 0; sw < total; sw++) {
            sweep_u1_hb(&lat, U, b, &rng);
            if (sw >= n_therm && ((sw - n_therm) % n_skip == 0)) {
                double p = 0.0;
                for (int x = 0; x < lat.V; x++)
                for (int a = 0; a < 4; a++)
                for (int c = a + 1; c < 4; c++) {
                    int ypa = lat.up[4*x + a], ypc = lat.up[4*x + c];
                    p += cos(U[4*x+a] + U[4*ypa+c] - U[4*ypc+a] - U[4*x+c]);
                }
                sp += p / (6.0 * (double)lat.V);
                for (int t = 0; t < Lt; t++) {
                    double o0 = 0.0, o1 = 0.0, o2 = 0.0;
                    for (int u = 0; u < N; u++)
                    for (int v = 0; v < N; v++)
                    for (int y = 0; y < N; y++) {
                        int x = l4_idx(lat.L, u, v, y, t);
                        for (int a = 0; a < 3; a++)
                        for (int c = a + 1; c < 3; c++) {
                            int xpa = lat.up[4*x+a], xpc = lat.up[4*x+c];
                            double thp = U[4*x+a] + U[4*xpa+c] - U[4*xpc+a] - U[4*x+c];
                            o0 += cos(thp);
                            o2 += cos(2.0 * thp);
                        }
                    }
                    for (int dir = 0; dir < 3; dir++)
                    for (int a = 0; a < N; a++)
                    for (int c = 0; c < N; c++) {
                        double th = 0.0;
                        for (int k = 0; k < N; k++) {
                            int x = (dir == 0) ? l4_idx(lat.L, k, a, c, t)
                                  : (dir == 1) ? l4_idx(lat.L, a, k, c, t)
                                               : l4_idx(lat.L, a, c, k, t);
                            th += U[4*x + dir];
                        }
                        o1 += cos(2.0 * th);
                    }
                    ops[0*Lt + t] = o0 * (inv_V3 / 3.0);
                    ops[1*Lt + t] = o1 * (inv_A2 / 3.0);
                    ops[2*Lt + t] = o2 * (inv_V3 / 3.0);
                }
                for (int ch = 0; ch < 3; ch++) {
                    double m = 0.0;
                    for (int t = 0; t < Lt; t++) m += ops[ch*Lt + t];
                    out_means[ch] += m / (double)Lt;
                    for (int dt = 0; dt < half; dt++) {
                        double cc = 0.0;
                        for (int t = 0; t < Lt; t++) cc += ops[ch*Lt + t] * ops[ch*Lt + (t + dt) % Lt];
                        out_corrs[ch*half + dt] += cc / (double)Lt;
                    }
                }
            }
        }
        free(U);
    } else {
        o2_t *U = (o2_t *)calloc((size_t)4 * lat.V, sizeof(o2_t));
        for (int sw = 0; sw < total; sw++) {
            sweep_o2_hb_gamma(&lat, U, b, 0.0, &rng);
            if (sw >= n_therm && ((sw - n_therm) % n_skip == 0)) {
                double p = 0.0;
                for (int x = 0; x < lat.V; x++)
                for (int a = 0; a < 4; a++)
                for (int c = a + 1; c < 4; c++) {
                    int ypa = lat.up[4*x + a], ypc = lat.up[4*x + c];
                    o2_t P = o2_mul(o2_mul(o2_mul(U[4*x+a], U[4*ypa+c]), o2_inv(U[4*ypc+a])), o2_inv(U[4*x+c]));
                    if (P.s == 0) p += cos(P.th);
                }
                sp += p / (6.0 * (double)lat.V);
                double dl[4]; measure_o2_det_lines(&lat, U, dl);
                if (dl[0] > 0.5 && dl[1] > 0.5 && dl[2] > 0.5 && dl[3] > 0.5) triv_sum += 1.0;
                for (int t = 0; t < Lt; t++) {
                    double o0 = 0.0, o1 = 0.0, o2 = 0.0;
                    for (int u = 0; u < N; u++)
                    for (int v = 0; v < N; v++)
                    for (int y = 0; y < N; y++) {
                        int x = l4_idx(lat.L, u, v, y, t);
                        for (int a = 0; a < 3; a++)
                        for (int c = a + 1; c < 3; c++) {
                            int xpa = lat.up[4*x+a], xpc = lat.up[4*x+c];
                            o2_t P = o2_mul(o2_mul(o2_mul(U[4*x+a], U[4*xpa+c]), o2_inv(U[4*xpc+a])), o2_inv(U[4*x+c]));
                            if (P.s == 0) { o0 += cos(P.th); o2 += cos(2.0 * P.th); }
                        }
                    }
                    for (int dir = 0; dir < 3; dir++)
                    for (int a = 0; a < N; a++)
                    for (int c = 0; c < N; c++) {
                        o2_t Pl = {0, 0.0};
                        for (int k = 0; k < N; k++) {
                            int x = (dir == 0) ? l4_idx(lat.L, k, a, c, t)
                                  : (dir == 1) ? l4_idx(lat.L, a, k, c, t)
                                               : l4_idx(lat.L, a, c, k, t);
                            Pl = o2_mul(Pl, U[4*x + dir]);
                        }
                        o1 += (Pl.s == 0) ? (2.0 * cos(Pl.th) * cos(Pl.th) - 1.0) : -1.0;
                    }
                    ops[0*Lt + t] = o0 * (inv_V3 / 3.0);
                    ops[1*Lt + t] = o1 * (inv_A2 / 3.0);
                    ops[2*Lt + t] = o2 * (inv_V3 / 3.0);
                }
                for (int ch = 0; ch < 3; ch++) {
                    double m = 0.0;
                    for (int t = 0; t < Lt; t++) m += ops[ch*Lt + t];
                    out_means[ch] += m / (double)Lt;
                    for (int dt = 0; dt < half; dt++) {
                        double cc = 0.0;
                        for (int t = 0; t < Lt; t++) cc += ops[ch*Lt + t] * ops[ch*Lt + (t + dt) % Lt];
                        out_corrs[ch*half + dt] += cc / (double)Lt;
                    }
                }
            }
        }
        free(U);
    }

    double inv = 1.0 / (double)n_meas;
    for (int ch = 0; ch < 3; ch++) {
        out_means[ch] *= inv;
        for (int dt = 0; dt < half; dt++) out_corrs[ch*half + dt] *= inv;
    }
    out_diag[0] = sp * inv;
    out_diag[1] = triv_sum * inv;
    out_diag[2] = (double)n_meas;
    free(ops);
    lat4_free(&lat);
}

/* ======================= EXP C: ARBITRARY L^4 CONFIG SAMPLER ======================= */
void sample_Lto4_configs(
    int group_id, int L, double b,
    int n_therm, int n_configs, int n_skip, uint64_t seed,
    double *out_U
) {
    lat4_t lat;
    lat4_init(&lat, L, L, L, L);
    rng_t rng; rng_init(&rng, seed);
    int E = 4 * lat.V;
    int total = n_therm + n_configs * n_skip;
    int cfg = 0;

    if (group_id == 0) {
        su2_t *U = (su2_t *)malloc((size_t)E * sizeof(su2_t));
        for (int u = 0; u < E; u++) U[u] = su2_sample_hb(&rng, 0.0);
        for (int sw = 0; sw < total; sw++) {
            sweep_su2_hb(&lat, U, b, &rng);
            if (b > 0.8) sweep_su2_or(&lat, U);
            if (sw >= n_therm && ((sw - n_therm) % n_skip == 0) && cfg < n_configs) {
                double *dst = out_U + (size_t)cfg * E * 4;
                for (int u = 0; u < E; u++) {
                    dst[4*u + 0] = U[u].a0;
                    dst[4*u + 1] = U[u].a1;
                    dst[4*u + 2] = U[u].a2;
                    dst[4*u + 3] = U[u].a3;
                }
                cfg++;
            }
        }
        free(U);
    } else {
        double *U = (double *)calloc((size_t)E, sizeof(double));
        for (int u = 0; u < E; u++) U[u] = (2.0 * rng_u01(&rng) - 1.0) * M_PI;
        for (int sw = 0; sw < total; sw++) {
            sweep_u1_hb(&lat, U, b, &rng);
            if (sw >= n_therm && ((sw - n_therm) % n_skip == 0) && cfg < n_configs) {
                memcpy(out_U + (size_t)cfg * E, U, (size_t)E * sizeof(double));
                cfg++;
            }
        }
        free(U);
    }
    lat4_free(&lat);
}
