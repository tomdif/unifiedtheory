/*
 * _wave44_seam_percolation_kernel.c
 *
 * Wave 44 Part 2 Exp A — 3D Seam Covariant-Laplacian Frustration mu_O^2 &
 * Flat-Pocket Percolation Kernel (Testing Route D Wave 50 Thm W50-1C & Lifshitz Percolation!)
 *
 * Features:
 *   - Exact anisotropic Nt x Ls^3 4D heat-bath (+ over-relaxation for SU(2)) samplers for:
 *       * grp = 0: SU(2)
 *       * grp = 1: U(1)
 *       * grp = 2: TRUE O(2) = U(1) rtimes Z_2 (exact Alice & det-line tracking!)
 *   - Exact 1-step 3D-smeared polar ape2(1/4) 2x RG blocking on 8x8^3 -> 4x4^3 for SU(2) & U(1)!
 *   - Exact 3D temporal-seam bond matrices O_e in SO(d) (d=4 for SU(2), d=2 for U(1),
 *     exact 4x4 M(L_e) otimes M(R_e) in O(4) for arbitrary mixed-s TRUE O(2), plus 2x2 SO(2) sector!),
 *     exact 3D covariant Laplacian -Delta_O, and exact 3D plaquette holonomy frustrations
 *     f_p = 1 - (1/d) Tr(H_p) AND single-slice spatial plaquette frustrations f_p^{(0)} = 1 - chi(P_p^{(0)})!
 *   - Exact periodic-torus universal-cover BFS flat-pocket percolation analyzer across
 *     arbitrary delta_0 thresholds: flat_site_frac, max_cluster_frac, wrapping_prob, mean_cluster_sz!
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
    uint64_t x = seed ^ 0x44f1a29b7c83051dULL;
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

/* Exact Heat-Bath Samplers */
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

static o2_t o2_sample_from_vec(rng_t *r, const double H[4]) {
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

/* ======================= Anisotropic Nt x Ls^3 Torus ======================= */
typedef struct {
    int Nt, Ls, V, V3;
    int *up, *dn, *par, *coords;
} lat4a_t;

static inline int l4a_idx(int Nt, int Ls, int t, int x, int y, int z) {
    int a0 = (t % Nt + Nt) % Nt;
    int a1 = (x % Ls + Ls) % Ls;
    int a2 = (y % Ls + Ls) % Ls;
    int a3 = (z % Ls + Ls) % Ls;
    return (((a0 * Ls + a1) * Ls + a2) * Ls + a3);
}

static void lat4a_init(lat4a_t *lat, int Nt, int Ls) {
    lat->Nt = Nt; lat->Ls = Ls; lat->V3 = Ls * Ls * Ls; lat->V = Nt * lat->V3;
    lat->up = (int *)malloc((size_t)4 * lat->V * sizeof(int));
    lat->dn = (int *)malloc((size_t)4 * lat->V * sizeof(int));
    lat->par = (int *)malloc((size_t)lat->V * sizeof(int));
    lat->coords = (int *)malloc((size_t)4 * lat->V * sizeof(int));
    int dims[4] = {Nt, Ls, Ls, Ls};
    for (int t = 0; t < Nt; t++)
    for (int x = 0; x < Ls; x++)
    for (int y = 0; y < Ls; y++)
    for (int z = 0; z < Ls; z++) {
        int id = l4a_idx(Nt, Ls, t, x, y, z);
        lat->coords[4*id+0] = t; lat->coords[4*id+1] = x;
        lat->coords[4*id+2] = y; lat->coords[4*id+3] = z;
        lat->par[id] = (t + x + y + z) & 1;
        int c[4] = {t, x, y, z};
        for (int mu = 0; mu < 4; mu++) {
            int cp[4] = {c[0], c[1], c[2], c[3]};
            int cm[4] = {c[0], c[1], c[2], c[3]};
            cp[mu] = (cp[mu] + 1) % dims[mu];
            cm[mu] = (cm[mu] + dims[mu] - 1) % dims[mu];
            lat->up[4*id + mu] = l4a_idx(Nt, Ls, cp[0], cp[1], cp[2], cp[3]);
            lat->dn[4*id + mu] = l4a_idx(Nt, Ls, cm[0], cm[1], cm[2], cm[3]);
        }
    }
}
static void lat4a_free(lat4a_t *lat) {
    free(lat->up); free(lat->dn); free(lat->par); free(lat->coords);
}

static inline su2_t su2_staple_sum(const lat4a_t *lat, const su2_t *U, int x, int mu) {
    int xpm = lat->up[4*x + mu];
    su2_t H = {0,0,0,0};
    for (int nu = 0; nu < 4; nu++) {
        if (nu == mu) continue;
        int xpn = lat->up[4*x + nu], xmn = lat->dn[4*x + nu], xpmmn = lat->dn[4*xpm + nu];
        su2_t Wf = su2_dag(su2_mul_dag(su2_mul_dag(U[4*xpm + nu], U[4*xpn + mu]), U[4*x + nu]));
        su2_t Wb = su2_dag(su2_mul(su2_mul_dag(su2_dag(U[4*xpmmn + nu]), U[4*xmn + mu]), U[4*xmn + nu]));
        H = su2_add(H, su2_add(Wf, Wb));
    }
    return H;
}

static void sweep_su2_hb(const lat4a_t *lat, su2_t *U, double b, rng_t *rng) {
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

static void sweep_su2_or(const lat4a_t *lat, su2_t *U) {
    for (int p = 0; p < 2; p++)
    for (int mu = 0; mu < 4; mu++)
    for (int x = 0; x < lat->V; x++) {
        if (lat->par[x] != p) continue;
        int u = 4 * x + mu;
        su2_t H = su2_staple_sum(lat, U, x, mu);
        double n = su2_norm(H);
        if (n < 1e-14) continue;
        su2_t Hhat = su2_scale(H, 1.0 / n);
        double c = 2.0 * su2_dot(U[u], Hhat);
        U[u] = su2_proj((su2_t){c*Hhat.a0 - U[u].a0, c*Hhat.a1 - U[u].a1, c*Hhat.a2 - U[u].a2, c*Hhat.a3 - U[u].a3});
    }
}

static void sweep_u1_hb(const lat4a_t *lat, double *U, double b, rng_t *rng) {
    for (int p = 0; p < 2; p++)
    for (int mu = 0; mu < 4; mu++)
    for (int x = 0; x < lat->V; x++) {
        if (lat->par[x] != p) continue;
        int u = 4 * x + mu, xpm = lat->up[4*x + mu];
        double Hc = 0.0, Hs = 0.0;
        for (int nu = 0; nu < 4; nu++) {
            if (nu == mu) continue;
            int xpn = lat->up[4*x + nu], xmn = lat->dn[4*x + nu], xpmmn = lat->dn[4*xpm + nu];
            double wf = U[4*xpm + nu] - U[4*xpn + mu] - U[4*x + nu];
            double wb = -U[4*xpmmn + nu] - U[4*xmn + mu] + U[4*xmn + nu];
            Hc += cos(-wf) + cos(-wb); Hs += sin(-wf) + sin(-wb);
        }
        double kap = b * sqrt(Hc*Hc + Hs*Hs);
        double ang = (kap > 1e-14) ? atan2(Hs, Hc) : 0.0;
        U[u] = wrap_pi(ang + sample_vonmises(rng, kap));
    }
}

static void sweep_o2_hb(const lat4a_t *lat, o2_t *U, double b, rng_t *rng) {
    for (int p = 0; p < 2; p++)
    for (int mu = 0; mu < 4; mu++)
    for (int x = 0; x < lat->V; x++) {
        if (lat->par[x] != p) continue;
        int u = 4 * x + mu, xpm = lat->up[4*x + mu];
        double H[4] = {0,0,0,0};
        for (int nu = 0; nu < 4; nu++) {
            if (nu == mu) continue;
            int xpn = lat->up[4*x + nu], xmn = lat->dn[4*x + nu], xpmmn = lat->dn[4*xpm + nu];
            o2_t Wf = o2_mul(o2_mul(U[4*xpm + nu], o2_inv(U[4*xpn + mu])), o2_inv(U[4*x + nu]));
            o2_t Wb = o2_mul(o2_mul(o2_inv(U[4*xpmmn + nu]), o2_inv(U[4*xmn + mu])), U[4*xmn + nu]);
            o2_add_field(H, Wf, b);
            o2_add_field(H, Wb, b);
        }
        U[u] = o2_sample_from_vec(rng, H);
    }
}

/* Sample n_configs thermalized Nt x Ls^3 configs for grp in {0=SU(2), 1=U(1), 2=TRUE O(2)} */
void sample_aniso4d_configs(
    int grp, int Nt, int Ls, double b,
    int n_therm, int n_configs, int n_skip, uint64_t seed,
    double *out_U, double *out_diag /* [3]: plaq, triv_det, alice */
) {
    lat4a_t lat; lat4a_init(&lat, Nt, Ls);
    rng_t rng; rng_init(&rng, seed);
    int E = 4 * lat.V, total = n_therm + n_configs * n_skip, cfg = 0;
    double pl_sum = 0.0, triv_sum = 0.0, alice_sum = 0.0;

    if (grp == 0) {
        su2_t *U = (su2_t *)malloc((size_t)E * sizeof(su2_t));
        for (int u = 0; u < E; u++) U[u] = (su2_t){1.0, 0.0, 0.0, 0.0};
        for (int sw = 0; sw < total; sw++) {
            sweep_su2_hb(&lat, U, b, &rng);
            if (b > 0.8) sweep_su2_or(&lat, U);
            if (sw >= n_therm && ((sw - n_therm) % n_skip == 0) && cfg < n_configs) {
                double *dst = out_U + (size_t)cfg * E * 4;
                for (int u = 0; u < E; u++) {
                    dst[4*u+0] = U[u].a0; dst[4*u+1] = U[u].a1;
                    dst[4*u+2] = U[u].a2; dst[4*u+3] = U[u].a3;
                }
                double sp = 0.0;
                for (int x = 0; x < lat.V; x++)
                for (int a = 0; a < 4; a++)
                for (int c = a + 1; c < 4; c++) {
                    int xpa = lat.up[4*x+a], xpc = lat.up[4*x+c];
                    sp += su2_mul_dag(su2_mul_dag(su2_mul(U[4*x+a], U[4*xpa+c]), U[4*xpc+a]), U[4*x+c]).a0;
                }
                pl_sum += sp / (6.0 * (double)lat.V);
                triv_sum += 1.0;
                cfg++;
            }
        }
        free(U);
    } else if (grp == 1) {
        double *U = (double *)calloc((size_t)E, sizeof(double));
        for (int sw = 0; sw < total; sw++) {
            sweep_u1_hb(&lat, U, b, &rng);
            if (sw >= n_therm && ((sw - n_therm) % n_skip == 0) && cfg < n_configs) {
                memcpy(out_U + (size_t)cfg * E, U, (size_t)E * sizeof(double));
                double sp = 0.0;
                for (int x = 0; x < lat.V; x++)
                for (int a = 0; a < 4; a++)
                for (int c = a + 1; c < 4; c++) {
                    int xpa = lat.up[4*x+a], xpc = lat.up[4*x+c];
                    sp += cos(U[4*x+a] + U[4*xpa+c] - U[4*xpc+a] - U[4*x+c]);
                }
                pl_sum += sp / (6.0 * (double)lat.V);
                triv_sum += 1.0;
                cfg++;
            }
        }
        free(U);
    } else {
        o2_t *U = (o2_t *)calloc((size_t)E, sizeof(o2_t));
        int dims[4] = {Nt, Ls, Ls, Ls};
        for (int sw = 0; sw < total; sw++) {
            sweep_o2_hb(&lat, U, b, &rng);
            if (sw >= n_therm && ((sw - n_therm) % n_skip == 0) && cfg < n_configs) {
                double *dst = out_U + (size_t)cfg * E * 2;
                for (int u = 0; u < E; u++) { dst[2*u+0] = (double)U[u].s; dst[2*u+1] = U[u].th; }
                double sp = 0.0, al = 0.0;
                for (int x = 0; x < lat.V; x++)
                for (int a = 0; a < 4; a++)
                for (int c = a + 1; c < 4; c++) {
                    int xpa = lat.up[4*x+a], xpc = lat.up[4*x+c];
                    o2_t P = o2_mul(o2_mul(o2_mul(U[4*x+a], U[4*xpa+c]), o2_inv(U[4*xpc+a])), o2_inv(U[4*x+c]));
                    if (P.s == 0) sp += cos(P.th); else al += 1.0;
                }
                pl_sum += sp / (6.0 * (double)lat.V);
                alice_sum += al / (6.0 * (double)lat.V);
                int is_triv = 1;
                for (int mu = 0; mu < 4; mu++) {
                    double dsum = 0.0; int cnt = 0;
                    for (int x = 0; x < lat.V; x++) {
                        if (lat.coords[4*x + mu] != 0) continue;
                        int s = 0, cur = x;
                        for (int k = 0; k < dims[mu]; k++) { s ^= U[4*cur + mu].s; cur = lat.up[4*cur + mu]; }
                        dsum += (s == 0) ? 1.0 : -1.0; cnt++;
                    }
                    if (dsum / (double)cnt <= 0.5) is_triv = 0;
                }
                if (is_triv) triv_sum += 1.0;
                cfg++;
            }
        }
        free(U);
    }
    double inv = 1.0 / (double)n_configs;
    out_diag[0] = pl_sum * inv;
    out_diag[1] = triv_sum * inv;
    out_diag[2] = alice_sum * inv;
    lat4a_free(&lat);
}

/* ======================= Exact 1-Step 2x Polar ape2(1/4) Blocking (2Nt x 2Ls^3 -> Nt x Ls^3) ======================= */
void block_ape2_su2_c(int Nt_f, int Ls_f, const double *U_in, double *Uc_out) {
    lat4a_t lat; lat4a_init(&lat, Nt_f, Ls_f);
    int E_f = 4 * lat.V;
    su2_t *U = (su2_t *)malloc((size_t)E_f * sizeof(su2_t));
    for (int u = 0; u < E_f; u++) U[u] = (su2_t){U_in[4*u+0], U_in[4*u+1], U_in[4*u+2], U_in[4*u+3]};
    int Nt_c = Nt_f / 2, Ls_c = Ls_f / 2;
    for (int tc = 0; tc < Nt_c; tc++)
    for (int xc = 0; xc < Ls_c; xc++)
    for (int yc = 0; yc < Ls_c; yc++)
    for (int zc = 0; zc < Ls_c; zc++) {
        int idc = l4a_idx(Nt_c, Ls_c, tc, xc, yc, zc);
        int xf = l4a_idx(Nt_f, Ls_f, 2*tc, 2*xc, 2*yc, 2*zc);
        for (int mu = 0; mu < 4; mu++) {
            int xm = lat.up[4*xf + mu];
            int x2 = lat.up[4*xm + mu];
            su2_t M = su2_mul(U[4*xf + mu], U[4*xm + mu]); /* weight 1.0 */
            for (int nu = 0; nu < 4; nu++) {
                if (nu == mu) continue;
                /* +nu staple of length 2 */
                int xf_pn = lat.up[4*xf + nu];
                int xm_pn = lat.up[4*xm + nu];
                su2_t Pp = su2_mul_dag(su2_mul(su2_mul(U[4*xf + nu], U[4*xf_pn + mu]), U[4*xm_pn + mu]), U[4*x2 + nu]);
                /* -nu staple of length 2 */
                int xf_mn = lat.dn[4*xf + nu];
                int xm_mn = lat.dn[4*xm + nu];
                int x2_mn = lat.dn[4*x2 + nu];
                su2_t Pm = su2_mul(su2_mul(su2_mul(su2_dag(U[4*xf_mn + nu]), U[4*xf_mn + mu]), U[4*xm_mn + mu]), U[4*x2_mn + nu]);
                M = su2_add(M, su2_scale(su2_add(Pp, Pm), 0.25));
            }
            su2_t V = su2_proj(M);
            int uc = 4 * idc + mu;
            Uc_out[4*uc+0] = V.a0; Uc_out[4*uc+1] = V.a1; Uc_out[4*uc+2] = V.a2; Uc_out[4*uc+3] = V.a3;
        }
    }
    free(U); lat4a_free(&lat);
}

void block_ape2_u1_c(int Nt_f, int Ls_f, const double *U_in, double *Uc_out) {
    lat4a_t lat; lat4a_init(&lat, Nt_f, Ls_f);
    int Nt_c = Nt_f / 2, Ls_c = Ls_f / 2;
    for (int tc = 0; tc < Nt_c; tc++)
    for (int xc = 0; xc < Ls_c; xc++)
    for (int yc = 0; yc < Ls_c; yc++)
    for (int zc = 0; zc < Ls_c; zc++) {
        int idc = l4a_idx(Nt_c, Ls_c, tc, xc, yc, zc);
        int xf = l4a_idx(Nt_f, Ls_f, 2*tc, 2*xc, 2*yc, 2*zc);
        for (int mu = 0; mu < 4; mu++) {
            int xm = lat.up[4*xf + mu], x2 = lat.up[4*xm + mu];
            double th0 = U_in[4*xf + mu] + U_in[4*xm + mu];
            double rx = cos(th0), ry = sin(th0);
            for (int nu = 0; nu < 4; nu++) {
                if (nu == mu) continue;
                int xf_pn = lat.up[4*xf + nu], xm_pn = lat.up[4*xm + nu];
                double tp = U_in[4*xf + nu] + U_in[4*xf_pn + mu] + U_in[4*xm_pn + mu] - U_in[4*x2 + nu];
                int xf_mn = lat.dn[4*xf + nu], xm_mn = lat.dn[4*xm + nu], x2_mn = lat.dn[4*x2 + nu];
                double tm = -U_in[4*xf_mn + nu] + U_in[4*xf_mn + mu] + U_in[4*xm_mn + mu] + U_in[4*x2_mn + nu];
                rx += 0.25 * (cos(tp) + cos(tm));
                ry += 0.25 * (sin(tp) + sin(tm));
            }
            Uc_out[4*idc + mu] = atan2(ry, rx);
        }
    }
    lat4a_free(&lat);
}

/* ======================= Exact 3D Seam Covariant Laplacian & Frustration Builder ======================= */
static inline int idx3(int Ls, int x, int y, int z) {
    int a = (x % Ls + Ls) % Ls, b = (y % Ls + Ls) % Ls, c = (z % Ls + Ls) % Ls;
    return (a * Ls + b) * Ls + c;
}

/* Build 4x4 SO(4) matrix of q -> L * q * R^{-1} */
static void su2_lr_mat4(su2_t L, su2_t R, double O[4][4]) {
    su2_t Ri = su2_dag(R);
    static const su2_t E[4] = {{1,0,0,0}, {0,1,0,0}, {0,0,1,0}, {0,0,0,1}};
    for (int col = 0; col < 4; col++) {
        su2_t y = su2_mul(su2_mul(L, E[col]), Ri);
        O[0][col] = y.a0; O[1][col] = y.a1; O[2][col] = y.a2; O[3][col] = y.a3;
    }
}

/* Build 2x2 matrix M(s, th) in O(2) */
static void o2_mat2(o2_t g, double M[2][2]) {
    double c = cos(g.th), s = sin(g.th);
    if (g.s == 0) { M[0][0] = c; M[0][1] = -s; M[1][0] = s; M[1][1] = c; }
    else          { M[0][0] = c; M[0][1] = -s; M[1][0] = -s; M[1][1] = -c; }
}

/* Build 4x4 orthogonal matrix O_e = M(L_e) otimes M(R_e) acting on vec(X) = [X00, X01, X10, X11] */
static void o2_lr_mat4(o2_t L, o2_t R, double O[4][4]) {
    double ML[2][2], MR[2][2];
    o2_mat2(L, ML); o2_mat2(R, MR);
    for (int r0 = 0; r0 < 2; r0++)
    for (int r1 = 0; r1 < 2; r1++)
    for (int c0 = 0; c0 < 2; c0++)
    for (int c1 = 0; c1 < 2; c1++) {
        O[2*r0 + r1][2*c0 + c1] = ML[r0][c0] * MR[r1][c1];
    }
}

/*
 * Build exact 3D covariant Laplacian -Delta_O (dim = d_mat * V3) and
 * per-site max 12-plaquette frustration (for both seam-holonomy H_p and slice-0 P_p^{(0)}):
 *   - grp = 0 (SU(2)): d_mat = 4 (exact SO(4) O_e)
 *   - grp = 1 (U(1)):  d_mat = 2 (exact SO(2) O_e)
 *   - grp = 2 (O(2)):  d_mat = 4 (exact O(4) M(L_e) otimes M(R_e), 100% O(2)^V gauge invariant!)
 */
void build_3d_seam_laplacian_and_frust(
    int grp, int Nt, int Ls, const double *U_in,
    double *out_Lap /* [(d_mat*V3)^2] */,
    double *out_site_max_Hp /* [V3] */,
    double *out_site_max_P0 /* [V3] */,
    double *out_diamag_lb /* [1] */
) {
    int V3 = Ls * Ls * Ls;
    int d_mat = (grp == 1) ? 2 : 4;
    int N = d_mat * V3;
    memset(out_Lap, 0, (size_t)N * (size_t)N * sizeof(double));
    for (int i = 0; i < N; i++) out_Lap[(size_t)i * N + i] = 6.0;

    /* 1. Assemble exact off-diagonal -O_e and -O_e^T */
    for (int x = 0; x < Ls; x++)
    for (int y = 0; y < Ls; y++)
    for (int z = 0; z < Ls; z++) {
        int v = idx3(Ls, x, y, z);
        int id0 = l4a_idx(Nt, Ls, 0, x, y, z);
        int id1 = l4a_idx(Nt, Ls, 1, x, y, z);
        int c[3] = {x, y, z};
        for (int dir = 0; dir < 3; dir++) {
            int cp[3] = {c[0], c[1], c[2]};
            cp[dir] = (cp[dir] + 1) % Ls;
            int w = idx3(Ls, cp[0], cp[1], cp[2]);
            int mu = dir + 1; /* spatial mu in {1,2,3} */
            double O[4][4];
            if (grp == 0) {
                int u0 = 4*id0 + mu, u1 = 4*id1 + mu;
                su2_t L = {U_in[4*u0], U_in[4*u0+1], U_in[4*u0+2], U_in[4*u0+3]};
                su2_t R = {U_in[4*u1], U_in[4*u1+1], U_in[4*u1+2], U_in[4*u1+3]};
                su2_lr_mat4(L, R, O);
            } else if (grp == 1) {
                double dth = U_in[4*id0 + mu] - U_in[4*id1 + mu];
                double cs = cos(dth), sn = sin(dth);
                O[0][0] = cs; O[0][1] = -sn; O[1][0] = sn; O[1][1] = cs;
            } else {
                int u0 = 4*id0 + mu, u1 = 4*id1 + mu;
                o2_t L = {(U_in[2*u0] > 0.5) ? 1 : 0, U_in[2*u0+1]};
                o2_t R = {(U_in[2*u1] > 0.5) ? 1 : 0, U_in[2*u1+1]};
                o2_lr_mat4(L, R, O);
            }
            for (int r = 0; r < d_mat; r++)
            for (int col = 0; col < d_mat; col++) {
                out_Lap[(size_t)(d_mat*v + r) * N + (d_mat*w + col)] -= O[r][col];
                out_Lap[(size_t)(d_mat*w + col) * N + (d_mat*v + r)] -= O[r][col];
            }
        }
    }

    /* 2. Compute exact 3D spatial plaquette frustrations (both seam holonomy H_p and slice-0 P_p^(0)) */
    for (int v = 0; v < V3; v++) { out_site_max_Hp[v] = 0.0; out_site_max_P0[v] = 0.0; }
    double *site_tr_sum = (double *)calloc((size_t)V3, sizeof(double));

    for (int x = 0; x < Ls; x++)
    for (int y = 0; y < Ls; y++)
    for (int z = 0; z < Ls; z++) {
        int c[3] = {x, y, z};
        for (int d1 = 0; d1 < 3; d1++)
        for (int d2 = d1 + 1; d2 < 3; d2++) {
            int c1[3] = {c[0], c[1], c[2]}; c1[d1] = (c1[d1] + 1) % Ls;
            int c2[3] = {c[0], c[1], c[2]}; c2[d2] = (c2[d2] + 1) % Ls;
            int c12[3] = {c1[0], c1[1], c1[2]}; c12[d2] = (c12[d2] + 1) % Ls;
            int corners[4] = {
                idx3(Ls, c[0], c[1], c[2]),
                idx3(Ls, c1[0], c1[1], c1[2]),
                idx3(Ls, c12[0], c12[1], c12[2]),
                idx3(Ls, c2[0], c2[1], c2[2])
            };
            int m1 = d1 + 1, m2 = d2 + 1;
            int id0_0  = l4a_idx(Nt, Ls, 0, c[0], c[1], c[2]);
            int id0_1  = l4a_idx(Nt, Ls, 0, c1[0], c1[1], c1[2]);
            int id0_2  = l4a_idx(Nt, Ls, 0, c2[0], c2[1], c2[2]);
            int id1_0  = l4a_idx(Nt, Ls, 1, c[0], c[1], c[2]);
            int id1_1  = l4a_idx(Nt, Ls, 1, c1[0], c1[1], c1[2]);
            int id1_2  = l4a_idx(Nt, Ls, 1, c2[0], c2[1], c2[2]);

            double f_Hp = 0.0, f_P0 = 0.0;
            if (grp == 0) {
                #define RD_SU2(id, m) ((su2_t){U_in[4*(4*(id)+(m))], U_in[4*(4*(id)+(m))+1], U_in[4*(4*(id)+(m))+2], U_in[4*(4*(id)+(m))+3]})
                su2_t P0 = su2_mul_dag(su2_mul_dag(su2_mul(RD_SU2(id0_0, m1), RD_SU2(id0_1, m2)), RD_SU2(id0_2, m1)), RD_SU2(id0_0, m2));
                su2_t P1 = su2_mul_dag(su2_mul_dag(su2_mul(RD_SU2(id1_0, m1), RD_SU2(id1_1, m2)), RD_SU2(id1_2, m1)), RD_SU2(id1_0, m2));
                #undef RD_SU2
                f_P0 = 1.0 - P0.a0;
                f_Hp = 1.0 - P0.a0 * P1.a0; /* exact 1 - (1/4) Tr(H_p)! */
            } else if (grp == 1) {
                double ph0 = U_in[4*id0_0 + m1] + U_in[4*id0_1 + m2] - U_in[4*id0_2 + m1] - U_in[4*id0_0 + m2];
                double ph1 = U_in[4*id1_0 + m1] + U_in[4*id1_1 + m2] - U_in[4*id1_2 + m1] - U_in[4*id1_0 + m2];
                f_P0 = 1.0 - cos(ph0);
                f_Hp = 1.0 - cos(ph0 - ph1);
            } else {
                #define RD_O2(id, m) ((o2_t){(U_in[2*(4*(id)+(m))] > 0.5) ? 1 : 0, U_in[2*(4*(id)+(m))+1]})
                o2_t P0 = o2_mul(o2_mul(o2_mul(RD_O2(id0_0, m1), RD_O2(id0_1, m2)), o2_inv(RD_O2(id0_2, m1))), o2_inv(RD_O2(id0_0, m2)));
                o2_t P1 = o2_mul(o2_mul(o2_mul(RD_O2(id1_0, m1), RD_O2(id1_1, m2)), o2_inv(RD_O2(id1_2, m1))), o2_inv(RD_O2(id1_0, m2)));
                #undef RD_O2
                double chi0 = (P0.s == 0) ? cos(P0.th) : 0.0;
                double chi1 = (P1.s == 0) ? cos(P1.th) : 0.0;
                f_P0 = 1.0 - chi0;
                f_Hp = 1.0 - chi0 * chi1; /* exact O(2)^V4 gauge-invariant 1 - (1/4) Tr(M(P0) otimes M(P1))! */
            }
            for (int k = 0; k < 4; k++) {
                int cv = corners[k];
                if (f_Hp > out_site_max_Hp[cv]) out_site_max_Hp[cv] = f_Hp;
                if (f_P0 > out_site_max_P0[cv]) out_site_max_P0[cv] = f_P0;
                site_tr_sum[cv] += 2.0 * f_Hp; /* (1/d) Tr((I - H_p)^T (I - H_p)) = 2 * f_Hp */
            }
        }
    }
    double min_tr = 1e30;
    for (int v = 0; v < V3; v++) if (site_tr_sum[v] < min_tr) min_tr = site_tr_sum[v];
    *out_diamag_lb = min_tr / 64.0;
    free(site_tr_sum);
}

/* Exact 3D Periodic-Torus Flat-Pocket Percolation via Universal-Cover BFS */
void analyze_3d_percolation(
    int Ls, const double *site_max_f /* [V3] */, double delta0,
    double *out_stats /* [4]: flat_frac, max_clust_frac, wraps (0/1), weighted_mean_clust_sz */
) {
    int V3 = Ls * Ls * Ls;
    int *is_flat = (int *)malloc((size_t)V3 * sizeof(int));
    int *vis     = (int *)calloc((size_t)V3, sizeof(int));
    int *qx      = (int *)malloc((size_t)V3 * sizeof(int));
    int *qy      = (int *)malloc((size_t)V3 * sizeof(int));
    int *qz      = (int *)malloc((size_t)V3 * sizeof(int));
    int *lx      = (int *)malloc((size_t)V3 * sizeof(int));
    int *ly      = (int *)malloc((size_t)V3 * sizeof(int));
    int *lz      = (int *)malloc((size_t)V3 * sizeof(int));

    int n_flat = 0;
    for (int v = 0; v < V3; v++) {
        is_flat[v] = (site_max_f[v] <= delta0) ? 1 : 0;
        n_flat += is_flat[v];
    }

    int max_sz = 0, wraps = 0;
    double sum_sz2 = 0.0;
    static const int DX[6] = {1, -1, 0, 0, 0, 0};
    static const int DY[6] = {0, 0, 1, -1, 0, 0};
    static const int DZ[6] = {0, 0, 0, 0, 1, -1};

    for (int x = 0; x < Ls; x++)
    for (int y = 0; y < Ls; y++)
    for (int z = 0; z < Ls; z++) {
        int s = idx3(Ls, x, y, z);
        if (!is_flat[s] || vis[s]) continue;
        int head = 0, tail = 0;
        vis[s] = 1;
        lx[s] = x; ly[s] = y; lz[s] = z;
        qx[tail] = x; qy[tail] = y; qz[tail] = z; tail++;
        while (head < tail) {
            int cx = qx[head], cy = qy[head], cz = qz[head];
            int cv = idx3(Ls, cx, cy, cz);
            int clx = lx[cv], cly = ly[cv], clz = lz[cv];
            head++;
            for (int d = 0; d < 6; d++) {
                int nx = (cx + DX[d] + Ls) % Ls;
                int ny = (cy + DY[d] + Ls) % Ls;
                int nz = (cz + DZ[d] + Ls) % Ls;
                int nv = idx3(Ls, nx, ny, nz);
                if (!is_flat[nv]) continue;
                int nlx = clx + DX[d], nly = cly + DY[d], nlz = clz + DZ[d];
                if (!vis[nv]) {
                    vis[nv] = 1;
                    lx[nv] = nlx; ly[nv] = nly; lz[nv] = nlz;
                    qx[tail] = nx; qy[tail] = ny; qz[tail] = nz; tail++;
                } else if (lx[nv] != nlx || ly[nv] != nly || lz[nv] != nlz) {
                    wraps = 1;
                }
            }
        }
        if (tail > max_sz) max_sz = tail;
        sum_sz2 += (double)tail * (double)tail;
    }

    out_stats[0] = (double)n_flat / (double)V3;
    out_stats[1] = (double)max_sz / (double)V3;
    out_stats[2] = (double)wraps;
    out_stats[3] = (n_flat > 0) ? (sum_sz2 / (double)n_flat) : 0.0;

    free(is_flat); free(vis); free(qx); free(qy); free(qz); free(lx); free(ly); free(lz);
}
