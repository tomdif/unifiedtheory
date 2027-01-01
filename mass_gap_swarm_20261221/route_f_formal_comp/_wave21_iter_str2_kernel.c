/*
 * _wave21_iter_str2_kernel.c
 *
 * Wave 21 Experiment B: Exact 2-Step Iterated str2 -> str2 Conditional Lattice Kernel
 * on L_0^4 -> L_1^4 -> L_2^4 (12^4 -> 6^4 -> 3^4) for 4D SU(2), U(1), and O(2).
 *
 * Exact joint conditional measure P(U, V_1 | V_2) with ZERO normalization bias (since
 * |B_{e_1}^{(1)}(U)| == 1 and |B_{e_2}^{(2)}(V_1)| == 1 identically on SU(2), U(1), O(2)):
 *   S(U, V_1; V_2) = b_0 sum_{p in L_0^4} tau(U_p)
 *                  + kappa_1 sum_{e_1 in E(L_1^4)} <V_{1, e_1}, B_{e_1}^{(1)}(U)>
 *                  + kappa_2 sum_{e_2 in E(L_2^4)} <V_{2, e_2}, B_{e_2}^{(2)}(V_1)>.
 *
 * Exact Gibbs + overrelaxation alternating sweep:
 *   1. U   | V_1       : exact checkerboard heatbath + OR on L_0^4 (SU(2), U(1), O(2))
 *   2. V_1 | (U, V_2)  : exact checkerboard heatbath + OR on L_1^4 (each V_1 link receives
 *                        kappa_1 B_{e_1}^{(1)}(U) + optional Step-2 str2 pin from V_2 & partner!)
 *
 * Outputs exact Level-2 WILSON_SCORE_WARD signed Hessian row for rho_2(V_2), PLUS:
 *   - out_diag[0] = h_2(V_2)      (Level-2 score-Hessian diagonal!)
 *   - out_diag[1] = E[<V_2, B_2>] (Level-2 pin alignment!)
 *   - out_diag[2] = <P(U)>        (fine L_0^4 plaquette!)
 *   - out_diag[3] = <P(V_1)>      (intermediate L_1^4 marginal plaquette!)
 *   - out_diag[4] = <V_1 . B_1(U)>(Step-1 pin alignment!)
 *
 * Strictly confined to mass_gap_swarm_20261221/route_f_formal_comp/.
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
    uint64_t x = seed ^ 0x510e527fade682d1ULL;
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

/* ======================= Group Algebra & Exact Samplers ======================= */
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
static inline su2_t su2_dag_mul(su2_t a, su2_t b) { return su2_mul(su2_dag(a), b); }
static inline su2_t su2_add(su2_t a, su2_t b) { return (su2_t){a.a0+b.a0, a.a1+b.a1, a.a2+b.a2, a.a3+b.a3}; }
static inline su2_t su2_sub(su2_t a, su2_t b) { return (su2_t){a.a0-b.a0, a.a1-b.a1, a.a2-b.a2, a.a3-b.a3}; }
static inline su2_t su2_scale(su2_t a, double c) { return (su2_t){c*a.a0, c*a.a1, c*a.a2, c*a.a3}; }
static inline double su2_dot(su2_t a, su2_t b) { return a.a0*b.a0 + a.a1*b.a1 + a.a2*b.a2 + a.a3*b.a3; }
static inline double su2_norm(su2_t a) { return sqrt(su2_dot(a, a)); }

static inline o2_t o2_mul(o2_t a, o2_t b) {
    return (o2_t){ a.s ^ b.s, wrap_pi((b.s ? -a.th : a.th) + b.th) };
}
static inline o2_t o2_inv(o2_t a) { return (o2_t){ a.s, a.s ? a.th : -a.th }; }

static inline void o2_add_field(double H[4], o2_t W, double coeff) {
    /* Adds coeff * (1/2) Tr(U * W) into H[0..3] */
    if (W.s == 0) {
        H[0] += coeff * cos(W.th);
        H[1] -= coeff * sin(W.th);
    } else {
        H[2] += coeff * cos(W.th);
        H[3] += coeff * sin(W.th);
    }
}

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

/* ======================= Periodic 4D Lattice & str2 Map ======================= */
typedef struct {
    int L, V;
    int *up;
    int *dn;
    int *par;
    int *coords;
} lat_t;

static inline int l_idx(int L, int x0, int x1, int x2, int x3) {
    return ((x0 * L + x1) * L + x2) * L + x3;
}

static void lat_init(lat_t *lat, int L) {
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
        int id = l_idx(L, x0, x1, x2, x3);
        int c[4] = {x0, x1, x2, x3};
        lat->par[id] = (x0 + x1 + x2 + x3) & 1;
        for (int mu = 0; mu < 4; mu++) {
            lat->coords[4*id + mu] = c[mu];
            int cp[4] = {c[0], c[1], c[2], c[3]}; cp[mu] = (cp[mu] + 1) % L;
            int cm[4] = {c[0], c[1], c[2], c[3]}; cm[mu] = (cm[mu] + L - 1) % L;
            lat->up[4*id + mu] = l_idx(L, cp[0], cp[1], cp[2], cp[3]);
            lat->dn[4*id + mu] = l_idx(L, cm[0], cm[1], cm[2], cm[3]);
        }
    }
}

static void lat_free(lat_t *lat) {
    free(lat->up); free(lat->dn); free(lat->par); free(lat->coords);
}

typedef struct {
    int Nc, Nf;
    int *pin_e;
    int *pin_pos;
    int *pin_partner;
    int *ce_links; /* Nc * 2 */
} str2_t;

static void build_str2(const lat_t *flat, const lat_t *clat, str2_t *m) {
    m->Nf = 4 * flat->V;
    m->Nc = 4 * clat->V;
    m->pin_e = (int *)malloc((size_t)m->Nf * sizeof(int));
    m->pin_pos = (int *)malloc((size_t)m->Nf * sizeof(int));
    m->pin_partner = (int *)malloc((size_t)m->Nf * sizeof(int));
    m->ce_links = (int *)malloc((size_t)m->Nc * 2 * sizeof(int));
    for (int u = 0; u < m->Nf; u++) { m->pin_e[u] = -1; m->pin_pos[u] = -1; m->pin_partner[u] = -1; }
    for (int X = 0; X < clat->V; X++) {
        int x0 = l_idx(flat->L, 2*clat->coords[4*X+0], 2*clat->coords[4*X+1],
                       2*clat->coords[4*X+2], 2*clat->coords[4*X+3]);
        for (int mu = 0; mu < 4; mu++) {
            int e = 4 * X + mu;
            int x1 = flat->up[4 * x0 + mu];
            int u0 = 4 * x0 + mu, u1 = 4 * x1 + mu;
            m->ce_links[2*e + 0] = u0;
            m->ce_links[2*e + 1] = u1;
            m->pin_e[u0] = e; m->pin_pos[u0] = 0; m->pin_partner[u0] = u1;
            m->pin_e[u1] = e; m->pin_pos[u1] = 1; m->pin_partner[u1] = u0;
        }
    }
}

static void free_str2(str2_t *m) {
    free(m->pin_e); free(m->pin_pos); free(m->pin_partner); free(m->ce_links);
}

/* ======================= Staples & Exact 2-Level Conditional Gibbs Sweeps ======================= */
static inline su2_t su2_plaq_staple(const lat_t *lat, const su2_t *U, int x, int mu) {
    su2_t H = {0, 0, 0, 0};
    int xpm = lat->up[4*x + mu];
    for (int nu = 0; nu < 4; nu++) {
        if (nu == mu) continue;
        int xpn = lat->up[4*x + nu];
        su2_t Wf = su2_mul_dag(su2_mul_dag(U[4*xpm + nu], U[4*xpn + mu]), U[4*x + nu]);
        int xmn = lat->dn[4*x + nu];
        int xpmmn = lat->dn[4*xpm + nu];
        su2_t Wb = su2_mul(su2_mul_dag(su2_dag(U[4*xpmmn + nu]), U[4*xmn + mu]), U[4*xmn + nu]);
        H = su2_add(H, su2_add(su2_dag(Wf), su2_dag(Wb)));
    }
    return H;
}

static inline void u1_plaq_staple(const lat_t *lat, const double *th, int x, int mu, double *Hc, double *Hs) {
    double c = 0.0, s = 0.0;
    int xpm = lat->up[4*x + mu];
    for (int nu = 0; nu < 4; nu++) {
        if (nu == mu) continue;
        int xpn = lat->up[4*x + nu];
        double af = th[4*xpm + nu] - th[4*xpn + mu] - th[4*x + nu];
        c += cos(af); s -= sin(af);
        int xmn = lat->dn[4*x + nu];
        int xpmmn = lat->dn[4*xpm + nu];
        double ab = -th[4*xpmmn + nu] - th[4*xmn + mu] + th[4*xmn + nu];
        c += cos(ab); s -= sin(ab);
    }
    *Hc = c; *Hs = s;
}

static inline void o2_plaq_staple(const lat_t *lat, const o2_t *U, int x, int mu, double H[4]) {
    H[0] = H[1] = H[2] = H[3] = 0.0;
    int xpm = lat->up[4*x + mu];
    for (int nu = 0; nu < 4; nu++) {
        if (nu == mu) continue;
        int xpn = lat->up[4*x + nu];
        o2_t Wf = o2_mul(o2_mul(U[4*xpm + nu], o2_inv(U[4*xpn + mu])), o2_inv(U[4*x + nu]));
        int xmn = lat->dn[4*x + nu];
        int xpmmn = lat->dn[4*xpm + nu];
        o2_t Wb = o2_mul(o2_mul(o2_inv(U[4*xpmmn + nu]), o2_inv(U[4*xmn + mu])), U[4*xmn + nu]);
        o2_add_field(H, Wf, 1.0);
        o2_add_field(H, Wb, 1.0);
    }
}

/* ---- SU(2) Level 0 (U | V1) and Level 1 (V1 | U, V2) ---- */
static void sweep_su2_U_given_V1(const lat_t *lat0, const str2_t *m1,
                                 su2_t *U, const su2_t *V1, double b0, double k1,
                                 int do_or, rng_t *rng) {
    for (int p = 0; p < 2; p++)
    for (int mu = 0; mu < 4; mu++)
    for (int x = 0; x < lat0->V; x++) {
        if (lat0->par[x] != p) continue;
        int u = 4 * x + mu;
        su2_t H = (b0 > 0.0) ? su2_scale(su2_plaq_staple(lat0, U, x, mu), b0)
                             : (su2_t){0.0, 0.0, 0.0, 0.0};
        int e1 = m1->pin_e[u];
        if (e1 >= 0 && k1 > 0.0) {
            su2_t partner = U[m1->pin_partner[u]];
            su2_t pin_f = (m1->pin_pos[u] == 0)
                ? su2_mul_dag(V1[e1], partner)  /* <U_0, V1 U_1^dag> = <U_0 U_1, V1> */
                : su2_dag_mul(partner, V1[e1]); /* <U_1, U_0^dag V1> = <U_0 U_1, V1> */
            H = su2_add(H, su2_scale(pin_f, k1));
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

static void sweep_su2_V1_given_U_V2(const lat_t *lat1, const str2_t *m1, const str2_t *m2,
                                    const su2_t *U, su2_t *V1, const double *V2_sgn,
                                    double k1, double k2, int do_or, rng_t *rng) {
    for (int p = 0; p < 2; p++)
    for (int mu = 0; mu < 4; mu++)
    for (int x = 0; x < lat1->V; x++) {
        if (lat1->par[x] != p) continue;
        int e1 = 4 * x + mu;
        su2_t B1 = su2_mul(U[m1->ce_links[2*e1 + 0]], U[m1->ce_links[2*e1 + 1]]);
        su2_t H = su2_scale(B1, k1);
        int e2 = m2->pin_e[e1];
        if (e2 >= 0 && k2 > 0.0) {
            su2_t partner_dag = su2_dag(V1[m2->pin_partner[e1]]);
            H = su2_add(H, su2_scale(partner_dag, k2 * V2_sgn[e2]));
        }
        double nrm = su2_norm(H);
        if (do_or) {
            if (nrm > 1e-12) {
                su2_t Hhat = su2_scale(H, 1.0 / nrm);
                double d = su2_dot(V1[e1], Hhat);
                V1[e1] = su2_sub(su2_scale(Hhat, 2.0 * d), V1[e1]);
                double un = su2_norm(V1[e1]);
                if (un > 1e-12) V1[e1] = su2_scale(V1[e1], 1.0 / un);
            }
        } else {
            su2_t X = su2_sample_hb(rng, nrm);
            V1[e1] = (nrm > 1e-12) ? su2_mul(X, su2_scale(H, 1.0 / nrm)) : X;
        }
    }
}

/* ---- U(1) Level 0 (U | V1) and Level 1 (V1 | U, V2) ---- */
static void sweep_u1_U_given_V1(const lat_t *lat0, const str2_t *m1,
                                double *U, const double *V1, double b0, double k1,
                                int do_or, rng_t *rng) {
    for (int p = 0; p < 2; p++)
    for (int mu = 0; mu < 4; mu++)
    for (int x = 0; x < lat0->V; x++) {
        if (lat0->par[x] != p) continue;
        int u = 4 * x + mu;
        double Hc = 0.0, Hs = 0.0;
        if (b0 > 0.0) {
            u1_plaq_staple(lat0, U, x, mu, &Hc, &Hs);
            Hc *= b0; Hs *= b0;
        }
        int e1 = m1->pin_e[u];
        if (e1 >= 0 && k1 > 0.0) {
            double ang = V1[e1] - U[m1->pin_partner[u]];
            Hc += k1 * cos(ang);
            Hs += k1 * sin(ang);
        }
        double kap = sqrt(Hc*Hc + Hs*Hs);
        double phi0 = (kap > 1e-14) ? atan2(Hs, Hc) : 0.0;
        if (do_or) {
            if (kap > 1e-14) U[u] = wrap_pi(2.0 * phi0 - U[u]);
        } else {
            U[u] = wrap_pi(phi0 + sample_vonmises(rng, kap));
        }
    }
}

static void sweep_u1_V1_given_U_V2(const lat_t *lat1, const str2_t *m1, const str2_t *m2,
                                   const double *U, double *V1, const double *V2_sgn,
                                   double k1, double k2, int do_or, rng_t *rng) {
    for (int p = 0; p < 2; p++)
    for (int mu = 0; mu < 4; mu++)
    for (int x = 0; x < lat1->V; x++) {
        if (lat1->par[x] != p) continue;
        int e1 = 4 * x + mu;
        double b1 = U[m1->ce_links[2*e1 + 0]] + U[m1->ce_links[2*e1 + 1]];
        double Hc = k1 * cos(b1), Hs = k1 * sin(b1);
        int e2 = m2->pin_e[e1];
        if (e2 >= 0 && k2 > 0.0) {
            double kv = k2 * V2_sgn[e2];
            double pth = V1[m2->pin_partner[e1]];
            Hc += kv * cos(pth);
            Hs -= kv * sin(pth);
        }
        double kap = sqrt(Hc*Hc + Hs*Hs);
        double phi0 = (kap > 1e-14) ? atan2(Hs, Hc) : 0.0;
        if (do_or) {
            if (kap > 1e-14) V1[e1] = wrap_pi(2.0 * phi0 - V1[e1]);
        } else {
            V1[e1] = wrap_pi(phi0 + sample_vonmises(rng, kap));
        }
    }
}

/* ---- O(2) Level 0 (U | V1) and Level 1 (V1 | U, V2) ---- */
static void sweep_o2_U_given_V1(const lat_t *lat0, const str2_t *m1,
                                o2_t *U, const o2_t *V1, double b0, double k1, rng_t *rng) {
    for (int p = 0; p < 2; p++)
    for (int mu = 0; mu < 4; mu++)
    for (int x = 0; x < lat0->V; x++) {
        if (lat0->par[x] != p) continue;
        int u = 4 * x + mu;
        double H[4] = {0.0, 0.0, 0.0, 0.0};
        if (b0 > 0.0) {
            o2_plaq_staple(lat0, U, x, mu, H);
            for (int k = 0; k < 4; k++) H[k] *= b0;
        }
        int e1 = m1->pin_e[u];
        if (e1 >= 0 && k1 > 0.0) {
            o2_t partner = U[m1->pin_partner[u]];
            o2_t v1_inv = o2_inv(V1[e1]);
            o2_t W = (m1->pin_pos[u] == 0) ? o2_mul(partner, v1_inv) : o2_mul(v1_inv, partner);
            o2_add_field(H, W, k1);
        }
        U[u] = o2_sample_from_vec(rng, H);
    }
}

static void sweep_o2_V1_given_U_V2(const lat_t *lat1, const str2_t *m1, const str2_t *m2,
                                   const o2_t *U, o2_t *V1, const double *V2_sgn,
                                   double k1, double k2, rng_t *rng) {
    for (int p = 0; p < 2; p++)
    for (int mu = 0; mu < 4; mu++)
    for (int x = 0; x < lat1->V; x++) {
        if (lat1->par[x] != p) continue;
        int e1 = 4 * x + mu;
        double H[4] = {0.0, 0.0, 0.0, 0.0};
        o2_t B1 = o2_mul(U[m1->ce_links[2*e1 + 0]], U[m1->ce_links[2*e1 + 1]]);
        o2_add_field(H, o2_inv(B1), k1);
        int e2 = m2->pin_e[e1];
        if (e2 >= 0 && k2 > 0.0) {
            o2_t partner = V1[m2->pin_partner[e1]];
            o2_add_field(H, partner, k2 * V2_sgn[e2]);
        }
        V1[e1] = o2_sample_from_vec(rng, H);
    }
}

/* ======================= Exported 2-Step Iterated str2 -> str2 Runner ======================= */
void run_iter_str2_ward_chain(
    int group_id,      /* 0 = SU(2), 1 = O(2), 2 = U(1) */
    int L2,            /* coarsest side (e.g. 3 -> L1 = 6, L0 = 12!) */
    int bg_mode,       /* 0 = V_2 = I, 1 = V_2 = V_flip */
    double b0,
    double kappa1,     /* Step-1 pin strength (e.g. alpha_1 * b0) */
    double kappa2,     /* Step-2 pin strength (e.g. alpha_2 * b0) */
    int n_therm,
    int n_meas,
    int n_skip,
    uint64_t seed,
    double *out_diag,  /* length 5: [h_2, mdot_2, <P(U)>, <P(V_1)>, <V_1 . B_1(U)>] */
    double *out_A_row  /* length 4 * L2^4 */
) {
    int L1 = 2 * L2, L0 = 4 * L2;
    lat_t lat0, lat1, lat2;
    lat_init(&lat0, L0);
    lat_init(&lat1, L1);
    lat_init(&lat2, L2);
    str2_t m1, m2;
    build_str2(&lat0, &lat1, &m1);
    build_str2(&lat1, &lat2, &m2);

    int N0 = m1.Nf, N1 = m1.Nc, N2 = m2.Nc, V2 = lat2.V;
    int d = (group_id == 0) ? 3 : 1;

    double *V2_sgn = (double *)malloc((size_t)N2 * sizeof(double));
    for (int e = 0; e < N2; e++) V2_sgn[e] = 1.0;
    if (bg_mode == 1) V2_sgn[0] = -1.0;

    int *shift_tab = NULL;
    if (bg_mode == 0) {
        shift_tab = (int *)malloc((size_t)V2 * (size_t)V2 * sizeof(int));
        for (int X = 0; X < V2; X++) {
            int x0 = lat2.coords[4*X+0], x1 = lat2.coords[4*X+1],
                x2 = lat2.coords[4*X+2], x3 = lat2.coords[4*X+3];
            for (int dX = 0; dX < V2; dX++) {
                int y0 = (x0 + lat2.coords[4*dX+0]) % L2;
                int y1 = (x1 + lat2.coords[4*dX+1]) % L2;
                int y2 = (x2 + lat2.coords[4*dX+2]) % L2;
                int y3 = (x3 + lat2.coords[4*dX+3]) % L2;
                shift_tab[X * V2 + dX] = l_idx(L2, y0, y1, y2, y3);
            }
        }
    }

    rng_t rng;
    rng_init(&rng, seed);

    su2_t *U_su2 = NULL, *V1_su2 = NULL;
    double *U_u1 = NULL, *V1_u1 = NULL;
    o2_t *U_o2 = NULL, *V1_o2 = NULL;
    if (group_id == 0) {
        U_su2 = (su2_t *)malloc((size_t)N0 * sizeof(su2_t));
        V1_su2 = (su2_t *)malloc((size_t)N1 * sizeof(su2_t));
        for (int i = 0; i < N0; i++) U_su2[i] = (su2_t){1.0, 0.0, 0.0, 0.0};
        for (int i = 0; i < N1; i++) V1_su2[i] = (su2_t){1.0, 0.0, 0.0, 0.0};
        if (bg_mode == 1) {
            int e1_0 = m2.ce_links[0];
            V1_su2[e1_0] = (su2_t){-1.0, 0.0, 0.0, 0.0};
            U_su2[m1.ce_links[2*e1_0]] = (su2_t){-1.0, 0.0, 0.0, 0.0};
        }
    } else if (group_id == 2) {
        U_u1 = (double *)calloc((size_t)N0, sizeof(double));
        V1_u1 = (double *)calloc((size_t)N1, sizeof(double));
        if (bg_mode == 1) {
            int e1_0 = m2.ce_links[0];
            V1_u1[e1_0] = M_PI;
            U_u1[m1.ce_links[2*e1_0]] = M_PI;
        }
    } else {
        U_o2 = (o2_t *)malloc((size_t)N0 * sizeof(o2_t));
        V1_o2 = (o2_t *)malloc((size_t)N1 * sizeof(o2_t));
        for (int i = 0; i < N0; i++) U_o2[i] = (o2_t){0, 0.0};
        for (int i = 0; i < N1; i++) V1_o2[i] = (o2_t){0, 0.0};
        if (bg_mode == 1) {
            int e1_0 = m2.ce_links[0];
            V1_o2[e1_0] = (o2_t){0, M_PI};
            U_o2[m1.ce_links[2*e1_0]] = (o2_t){0, M_PI};
        }
    }

    for (int t = 0; t < n_therm; t++) {
        if (group_id == 0) {
            sweep_su2_U_given_V1(&lat0, &m1, U_su2, V1_su2, b0, kappa1, 0, &rng);
            sweep_su2_U_given_V1(&lat0, &m1, U_su2, V1_su2, b0, kappa1, 1, &rng);
            sweep_su2_V1_given_U_V2(&lat1, &m1, &m2, U_su2, V1_su2, V2_sgn, kappa1, kappa2, 0, &rng);
            sweep_su2_V1_given_U_V2(&lat1, &m1, &m2, U_su2, V1_su2, V2_sgn, kappa1, kappa2, 1, &rng);
        } else if (group_id == 2) {
            sweep_u1_U_given_V1(&lat0, &m1, U_u1, V1_u1, b0, kappa1, 0, &rng);
            sweep_u1_U_given_V1(&lat0, &m1, U_u1, V1_u1, b0, kappa1, 1, &rng);
            sweep_u1_V1_given_U_V2(&lat1, &m1, &m2, U_u1, V1_u1, V2_sgn, kappa1, kappa2, 0, &rng);
            sweep_u1_V1_given_U_V2(&lat1, &m1, &m2, U_u1, V1_u1, V2_sgn, kappa1, kappa2, 1, &rng);
        } else {
            sweep_o2_U_given_V1(&lat0, &m1, U_o2, V1_o2, b0, kappa1, &rng);
            sweep_o2_V1_given_U_V2(&lat1, &m1, &m2, U_o2, V1_o2, V2_sgn, kappa1, kappa2, &rng);
        }
    }

    double *b_dot = (double *)malloc((size_t)N2 * sizeof(double));
    double *b_t = (double *)malloc((size_t)N2 * (size_t)d * sizeof(double));
    memset(out_A_row, 0, (size_t)N2 * sizeof(double));
    double sum_dot = 0.0, sum_t2 = 0.0, sum_p0 = 0.0, sum_p1 = 0.0, sum_al1 = 0.0;
    int diag_cnt = 0;

    for (int m = 0; m < n_meas; m++) {
        for (int sk = 0; sk < n_skip; sk++) {
            if (group_id == 0) {
                sweep_su2_U_given_V1(&lat0, &m1, U_su2, V1_su2, b0, kappa1, 0, &rng);
                sweep_su2_U_given_V1(&lat0, &m1, U_su2, V1_su2, b0, kappa1, 1, &rng);
                sweep_su2_V1_given_U_V2(&lat1, &m1, &m2, U_su2, V1_su2, V2_sgn, kappa1, kappa2, 0, &rng);
                sweep_su2_V1_given_U_V2(&lat1, &m1, &m2, U_su2, V1_su2, V2_sgn, kappa1, kappa2, 1, &rng);
            } else if (group_id == 2) {
                sweep_u1_U_given_V1(&lat0, &m1, U_u1, V1_u1, b0, kappa1, 0, &rng);
                sweep_u1_U_given_V1(&lat0, &m1, U_u1, V1_u1, b0, kappa1, 1, &rng);
                sweep_u1_V1_given_U_V2(&lat1, &m1, &m2, U_u1, V1_u1, V2_sgn, kappa1, kappa2, 0, &rng);
                sweep_u1_V1_given_U_V2(&lat1, &m1, &m2, U_u1, V1_u1, V2_sgn, kappa1, kappa2, 1, &rng);
            } else {
                sweep_o2_U_given_V1(&lat0, &m1, U_o2, V1_o2, b0, kappa1, &rng);
                sweep_o2_V1_given_U_V2(&lat1, &m1, &m2, U_o2, V1_o2, V2_sgn, kappa1, kappa2, &rng);
            }
        }

        /* Compute Level-2 block links B_e2^{(2)}(V_1) */
        for (int e2 = 0; e2 < N2; e2++) {
            int l0 = m2.ce_links[2*e2 + 0], l1 = m2.ce_links[2*e2 + 1];
            double sg = V2_sgn[e2];
            if (group_id == 0) {
                su2_t B = su2_mul(V1_su2[l0], V1_su2[l1]);
                b_dot[e2] = sg * B.a0;
                b_t[3*e2 + 0] = sg * B.a1;
                b_t[3*e2 + 1] = sg * B.a2;
                b_t[3*e2 + 2] = sg * B.a3;
            } else if (group_id == 2) {
                double ang = V1_u1[l0] + V1_u1[l1];
                b_dot[e2] = sg * cos(ang);
                b_t[e2] = sg * sin(ang);
            } else {
                o2_t B = o2_mul(V1_o2[l0], V1_o2[l1]);
                if (B.s == 0) { b_dot[e2] = sg * cos(B.th); b_t[e2] = sg * sin(B.th); }
                else          { b_dot[e2] = 0.0;            b_t[e2] = 0.0; }
            }
        }

        if (bg_mode == 0) {
            for (int e = 0; e < N2; e++) {
                sum_dot += b_dot[e];
                for (int a = 0; a < d; a++) { double v = b_t[e * d + a]; sum_t2 += v * v; }
            }
            for (int X = 0; X < V2; X++) {
                int e = 4 * X + 0;
                const int *sh = shift_tab + X * V2;
                if (d == 3) {
                    double t0 = b_t[3*e + 0], t1 = b_t[3*e + 1], t2 = b_t[3*e + 2];
                    for (int dX = 0; dX < V2; dX++) {
                        int Y = sh[dX];
                        for (int nu = 0; nu < 4; nu++) {
                            int f = 4 * Y + nu;
                            out_A_row[4 * dX + nu] += t0 * b_t[3*f + 0] + t1 * b_t[3*f + 1] + t2 * b_t[3*f + 2];
                        }
                    }
                } else {
                    double t0 = b_t[e];
                    for (int dX = 0; dX < V2; dX++) {
                        int Y = sh[dX];
                        for (int nu = 0; nu < 4; nu++) {
                            int f = 4 * Y + nu;
                            out_A_row[4 * dX + nu] += t0 * b_t[f];
                        }
                    }
                }
            }
        } else {
            sum_dot += b_dot[0];
            for (int a = 0; a < d; a++) { double v = b_t[a]; sum_t2 += v * v; }
            if (d == 3) {
                double t0 = b_t[0], t1 = b_t[1], t2 = b_t[2];
                for (int f = 0; f < N2; f++)
                    out_A_row[f] += t0 * b_t[3*f + 0] + t1 * b_t[3*f + 1] + t2 * b_t[3*f + 2];
            } else {
                double t0 = b_t[0];
                for (int f = 0; f < N2; f++) out_A_row[f] += t0 * b_t[f];
            }
        }

        if ((m & 7) == 0) {
            /* Measure <P(U)>, <P(V_1)>, and <V_1 . B_1(U)> */
            double p0 = 0.0, p1 = 0.0, al1 = 0.0;
            for (int x = 0; x < lat0.V; x++)
            for (int mu = 0; mu < 4; mu++)
            for (int nu = mu + 1; nu < 4; nu++) {
                int xpm = lat0.up[4*x + mu], xpn = lat0.up[4*x + nu];
                if (group_id == 0) {
                    su2_t P = su2_mul_dag(su2_mul_dag(su2_mul(U_su2[4*x+mu], U_su2[4*xpm+nu]),
                                                      U_su2[4*xpn+mu]), U_su2[4*x+nu]);
                    p0 += P.a0;
                } else if (group_id == 2) {
                    p0 += cos(U_u1[4*x+mu] + U_u1[4*xpm+nu] - U_u1[4*xpn+mu] - U_u1[4*x+nu]);
                } else {
                    o2_t P = o2_mul(o2_mul(o2_mul(U_o2[4*x+mu], U_o2[4*xpm+nu]),
                                           o2_inv(U_o2[4*xpn+mu])), o2_inv(U_o2[4*x+nu]));
                    p0 += (P.s == 0) ? cos(P.th) : 0.0;
                }
            }
            for (int x = 0; x < lat1.V; x++)
            for (int mu = 0; mu < 4; mu++)
            for (int nu = mu + 1; nu < 4; nu++) {
                int xpm = lat1.up[4*x + mu], xpn = lat1.up[4*x + nu];
                if (group_id == 0) {
                    su2_t P = su2_mul_dag(su2_mul_dag(su2_mul(V1_su2[4*x+mu], V1_su2[4*xpm+nu]),
                                                      V1_su2[4*xpn+mu]), V1_su2[4*x+nu]);
                    p1 += P.a0;
                } else if (group_id == 2) {
                    p1 += cos(V1_u1[4*x+mu] + V1_u1[4*xpm+nu] - V1_u1[4*xpn+mu] - V1_u1[4*x+nu]);
                } else {
                    o2_t P = o2_mul(o2_mul(o2_mul(V1_o2[4*x+mu], V1_o2[4*xpm+nu]),
                                           o2_inv(V1_o2[4*xpn+mu])), o2_inv(V1_o2[4*x+nu]));
                    p1 += (P.s == 0) ? cos(P.th) : 0.0;
                }
            }
            for (int e1 = 0; e1 < N1; e1++) {
                int u0 = m1.ce_links[2*e1 + 0], u1 = m1.ce_links[2*e1 + 1];
                if (group_id == 0) {
                    al1 += su2_dot(V1_su2[e1], su2_mul(U_su2[u0], U_su2[u1]));
                } else if (group_id == 2) {
                    al1 += cos(V1_u1[e1] - (U_u1[u0] + U_u1[u1]));
                } else {
                    o2_t prod = o2_mul(o2_inv(V1_o2[e1]), o2_mul(U_o2[u0], U_o2[u1]));
                    al1 += (prod.s == 0) ? cos(prod.th) : 0.0;
                }
            }
            sum_p0 += p0 / (6.0 * (double)lat0.V);
            sum_p1 += p1 / (6.0 * (double)lat1.V);
            sum_al1 += al1 / (double)N1;
            diag_cnt++;
        }
    }

    double k2_over_d = (kappa2 * kappa2) / (double)d;
    if (bg_mode == 0) {
        double inv_all = 1.0 / ((double)n_meas * (double)N2);
        double mdot = sum_dot * inv_all;
        double mt2 = sum_t2 * inv_all / (double)d;
        out_diag[0] = kappa2 * mdot - kappa2 * kappa2 * mt2;
        out_diag[1] = mdot;
        double scale_row = -k2_over_d / ((double)n_meas * (double)V2);
        for (int f = 0; f < N2; f++) out_A_row[f] *= scale_row;
    } else {
        double invM = 1.0 / (double)n_meas;
        double mdot = sum_dot * invM;
        double mt2 = sum_t2 * invM / (double)d;
        out_diag[0] = kappa2 * mdot - kappa2 * kappa2 * mt2;
        out_diag[1] = mdot;
        double scale_row = -k2_over_d * invM;
        for (int f = 0; f < N2; f++) out_A_row[f] *= scale_row;
    }
    out_diag[2] = (diag_cnt > 0) ? (sum_p0 / (double)diag_cnt) : 0.0;
    out_diag[3] = (diag_cnt > 0) ? (sum_p1 / (double)diag_cnt) : 0.0;
    out_diag[4] = (diag_cnt > 0) ? (sum_al1 / (double)diag_cnt) : 0.0;

    free(b_dot); free(b_t);
    if (shift_tab) free(shift_tab);
    free(V2_sgn);
    if (U_su2) { free(U_su2); free(V1_su2); }
    if (U_u1)  { free(U_u1);  free(V1_u1);  }
    if (U_o2)  { free(U_o2);  free(V1_o2);  }
    free_str2(&m1); free_str2(&m2);
    lat_free(&lat0); lat_free(&lat1); lat_free(&lat2);
}
