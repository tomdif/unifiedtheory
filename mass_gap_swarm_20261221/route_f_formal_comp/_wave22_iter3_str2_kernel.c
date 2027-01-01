/*
 * _wave22_iter3_str2_kernel.c
 *
 * Wave 22 Experiment 2: FIRST-EVER Exact 3-Step Iterated str2 -> str2 -> str2 (str2^3)
 * Conditional Lattice Kernel on 16^4 -> 8^4 -> 4^4 -> 2^4 for 4D SU(2), U(1), and O(2)!
 *
 * Exact joint conditional measure P(U, V_1, V_2 | V_3) with ZERO normalization bias
 * (since |B^{(1)}(U)| == |B^{(2)}(V_1)| == |B^{(3)}(V_2)| == 1 identically on SU(2), U(1), O(2)):
 *   S(U, V_1, V_2; V_3) = b_0 sum_{p in 16^4} tau(U_p)
 *                       + kappa_1 sum_{e_1 in E(8^4)} <V_{1, e_1}, B_{e_1}^{(1)}(U)>
 *                       + kappa_2 sum_{e_2 in E(4^4)} <V_{2, e_2}, B_{e_2}^{(2)}(V_1)>
 *                       + kappa_3 sum_{e_3 in E(2^4)} <V_{3, e_3}, B_{e_3}^{(3)}(V_2)>.
 *
 * Exact 3-level alternating checkerboard Gibbs + overrelaxation sweep:
 *   1. U   | V_1       on 16^4 (Wilson b_0 + Step-1 pin kappa_1)
 *   2. V_1 | (U, V_2)  on  8^4 (Step-1 field kappa_1 + Step-2 pin kappa_2)
 *   3. V_2 | (V_1, V_3)on  4^4 (Step-2 field kappa_2 + Step-3 pin kappa_3)
 *
 * Outputs exact Level-3 WILSON_SCORE_WARD signed Hessian row for rho_3(V_3) + full RG flow:
 *   out_diag[7] = [h_3, mdot_3, <P(U)>, <P(V_1)>, <P(V_2)>, <V_1.B_1>, <V_2.B_2>]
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
    uint64_t x = seed ^ 0x1f83d9abfb41bd6bULL;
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
    if (W.s == 0) { H[0] += coeff * cos(W.th); H[1] -= coeff * sin(W.th); }
    else          { H[2] += coeff * cos(W.th); H[3] += coeff * sin(W.th); }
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

/* ======================= Lattice & str2 Map ======================= */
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
    int *ce_links;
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

/* ======================= Plaquette Staples & 3-Level Sweeps ======================= */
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

/* ---- SU(2): U | V1, V_mid | (V_below, V_above), V_top | (V_below, V_sgn) ---- */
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
                ? su2_mul_dag(V1[e1], partner)
                : su2_dag_mul(partner, V1[e1]);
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

static void sweep_su2_Vmid(const lat_t *latM, const str2_t *m_dn, const str2_t *m_up,
                           const su2_t *V_dn, su2_t *V_mid, const su2_t *V_up,
                           double k_dn, double k_up, int do_or, rng_t *rng) {
    for (int p = 0; p < 2; p++)
    for (int mu = 0; mu < 4; mu++)
    for (int x = 0; x < latM->V; x++) {
        if (latM->par[x] != p) continue;
        int e = 4 * x + mu;
        su2_t B_dn = su2_mul(V_dn[m_dn->ce_links[2*e + 0]], V_dn[m_dn->ce_links[2*e + 1]]);
        su2_t H = su2_scale(B_dn, k_dn);
        int e_up = m_up->pin_e[e];
        if (e_up >= 0 && k_up > 0.0) {
            su2_t partner = V_mid[m_up->pin_partner[e]];
            su2_t pin_f = (m_up->pin_pos[e] == 0)
                ? su2_mul_dag(V_up[e_up], partner)
                : su2_dag_mul(partner, V_up[e_up]);
            H = su2_add(H, su2_scale(pin_f, k_up));
        }
        double nrm = su2_norm(H);
        if (do_or) {
            if (nrm > 1e-12) {
                su2_t Hhat = su2_scale(H, 1.0 / nrm);
                double d = su2_dot(V_mid[e], Hhat);
                V_mid[e] = su2_sub(su2_scale(Hhat, 2.0 * d), V_mid[e]);
                double un = su2_norm(V_mid[e]);
                if (un > 1e-12) V_mid[e] = su2_scale(V_mid[e], 1.0 / un);
            }
        } else {
            su2_t X = su2_sample_hb(rng, nrm);
            V_mid[e] = (nrm > 1e-12) ? su2_mul(X, su2_scale(H, 1.0 / nrm)) : X;
        }
    }
}

static void sweep_su2_Vtop(const lat_t *latT, const str2_t *m_dn, const str2_t *m_up,
                           const su2_t *V_dn, su2_t *V_top, const double *V_sgn,
                           double k_dn, double k_up, int do_or, rng_t *rng) {
    for (int p = 0; p < 2; p++)
    for (int mu = 0; mu < 4; mu++)
    for (int x = 0; x < latT->V; x++) {
        if (latT->par[x] != p) continue;
        int e = 4 * x + mu;
        su2_t B_dn = su2_mul(V_dn[m_dn->ce_links[2*e + 0]], V_dn[m_dn->ce_links[2*e + 1]]);
        su2_t H = su2_scale(B_dn, k_dn);
        int e_up = m_up->pin_e[e];
        if (e_up >= 0 && k_up > 0.0) {
            su2_t partner_dag = su2_dag(V_top[m_up->pin_partner[e]]);
            H = su2_add(H, su2_scale(partner_dag, k_up * V_sgn[e_up]));
        }
        double nrm = su2_norm(H);
        if (do_or) {
            if (nrm > 1e-12) {
                su2_t Hhat = su2_scale(H, 1.0 / nrm);
                double d = su2_dot(V_top[e], Hhat);
                V_top[e] = su2_sub(su2_scale(Hhat, 2.0 * d), V_top[e]);
                double un = su2_norm(V_top[e]);
                if (un > 1e-12) V_top[e] = su2_scale(V_top[e], 1.0 / un);
            }
        } else {
            su2_t X = su2_sample_hb(rng, nrm);
            V_top[e] = (nrm > 1e-12) ? su2_mul(X, su2_scale(H, 1.0 / nrm)) : X;
        }
    }
}

/* ---- U(1) 3-Level Sweeps ---- */
static void sweep_u1_U_given_V1(const lat_t *lat0, const str2_t *m1,
                                double *U, const double *V1, double b0, double k1,
                                int do_or, rng_t *rng) {
    for (int p = 0; p < 2; p++)
    for (int mu = 0; mu < 4; mu++)
    for (int x = 0; x < lat0->V; x++) {
        if (lat0->par[x] != p) continue;
        int u = 4 * x + mu;
        double Hc = 0.0, Hs = 0.0;
        if (b0 > 0.0) { u1_plaq_staple(lat0, U, x, mu, &Hc, &Hs); Hc *= b0; Hs *= b0; }
        int e1 = m1->pin_e[u];
        if (e1 >= 0 && k1 > 0.0) {
            double ang = V1[e1] - U[m1->pin_partner[u]];
            Hc += k1 * cos(ang); Hs += k1 * sin(ang);
        }
        double kap = sqrt(Hc*Hc + Hs*Hs);
        double phi0 = (kap > 1e-14) ? atan2(Hs, Hc) : 0.0;
        if (do_or) { if (kap > 1e-14) U[u] = wrap_pi(2.0 * phi0 - U[u]); }
        else       { U[u] = wrap_pi(phi0 + sample_vonmises(rng, kap)); }
    }
}

static void sweep_u1_Vmid(const lat_t *latM, const str2_t *m_dn, const str2_t *m_up,
                          const double *V_dn, double *V_mid, const double *V_up,
                          double k_dn, double k_up, int do_or, rng_t *rng) {
    for (int p = 0; p < 2; p++)
    for (int mu = 0; mu < 4; mu++)
    for (int x = 0; x < latM->V; x++) {
        if (latM->par[x] != p) continue;
        int e = 4 * x + mu;
        double b_dn = V_dn[m_dn->ce_links[2*e + 0]] + V_dn[m_dn->ce_links[2*e + 1]];
        double Hc = k_dn * cos(b_dn), Hs = k_dn * sin(b_dn);
        int e_up = m_up->pin_e[e];
        if (e_up >= 0 && k_up > 0.0) {
            double ang = V_up[e_up] - V_mid[m_up->pin_partner[e]];
            Hc += k_up * cos(ang); Hs += k_up * sin(ang);
        }
        double kap = sqrt(Hc*Hc + Hs*Hs);
        double phi0 = (kap > 1e-14) ? atan2(Hs, Hc) : 0.0;
        if (do_or) { if (kap > 1e-14) V_mid[e] = wrap_pi(2.0 * phi0 - V_mid[e]); }
        else       { V_mid[e] = wrap_pi(phi0 + sample_vonmises(rng, kap)); }
    }
}

static void sweep_u1_Vtop(const lat_t *latT, const str2_t *m_dn, const str2_t *m_up,
                          const double *V_dn, double *V_top, const double *V_sgn,
                          double k_dn, double k_up, int do_or, rng_t *rng) {
    for (int p = 0; p < 2; p++)
    for (int mu = 0; mu < 4; mu++)
    for (int x = 0; x < latT->V; x++) {
        if (latT->par[x] != p) continue;
        int e = 4 * x + mu;
        double b_dn = V_dn[m_dn->ce_links[2*e + 0]] + V_dn[m_dn->ce_links[2*e + 1]];
        double Hc = k_dn * cos(b_dn), Hs = k_dn * sin(b_dn);
        int e_up = m_up->pin_e[e];
        if (e_up >= 0 && k_up > 0.0) {
            double kv = k_up * V_sgn[e_up];
            double pth = V_top[m_up->pin_partner[e]];
            Hc += kv * cos(pth); Hs -= kv * sin(pth);
        }
        double kap = sqrt(Hc*Hc + Hs*Hs);
        double phi0 = (kap > 1e-14) ? atan2(Hs, Hc) : 0.0;
        if (do_or) { if (kap > 1e-14) V_top[e] = wrap_pi(2.0 * phi0 - V_top[e]); }
        else       { V_top[e] = wrap_pi(phi0 + sample_vonmises(rng, kap)); }
    }
}

/* ---- O(2) 3-Level Sweeps ---- */
static void sweep_o2_U_given_V1(const lat_t *lat0, const str2_t *m1,
                                o2_t *U, const o2_t *V1, double b0, double k1, rng_t *rng) {
    for (int p = 0; p < 2; p++)
    for (int mu = 0; mu < 4; mu++)
    for (int x = 0; x < lat0->V; x++) {
        if (lat0->par[x] != p) continue;
        int u = 4 * x + mu;
        double H[4] = {0.0, 0.0, 0.0, 0.0};
        if (b0 > 0.0) { o2_plaq_staple(lat0, U, x, mu, H); for (int k = 0; k < 4; k++) H[k] *= b0; }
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

static void sweep_o2_Vmid(const lat_t *latM, const str2_t *m_dn, const str2_t *m_up,
                          const o2_t *V_dn, o2_t *V_mid, const o2_t *V_up,
                          double k_dn, double k_up, rng_t *rng) {
    for (int p = 0; p < 2; p++)
    for (int mu = 0; mu < 4; mu++)
    for (int x = 0; x < latM->V; x++) {
        if (latM->par[x] != p) continue;
        int e = 4 * x + mu;
        double H[4] = {0.0, 0.0, 0.0, 0.0};
        o2_t B_dn = o2_mul(V_dn[m_dn->ce_links[2*e + 0]], V_dn[m_dn->ce_links[2*e + 1]]);
        o2_add_field(H, o2_inv(B_dn), k_dn);
        int e_up = m_up->pin_e[e];
        if (e_up >= 0 && k_up > 0.0) {
            o2_t partner = V_mid[m_up->pin_partner[e]];
            o2_t vup_inv = o2_inv(V_up[e_up]);
            o2_t W = (m_up->pin_pos[e] == 0) ? o2_mul(partner, vup_inv) : o2_mul(vup_inv, partner);
            o2_add_field(H, W, k_up);
        }
        V_mid[e] = o2_sample_from_vec(rng, H);
    }
}

static void sweep_o2_Vtop(const lat_t *latT, const str2_t *m_dn, const str2_t *m_up,
                          const o2_t *V_dn, o2_t *V_top, const double *V_sgn,
                          double k_dn, double k_up, rng_t *rng) {
    for (int p = 0; p < 2; p++)
    for (int mu = 0; mu < 4; mu++)
    for (int x = 0; x < latT->V; x++) {
        if (latT->par[x] != p) continue;
        int e = 4 * x + mu;
        double H[4] = {0.0, 0.0, 0.0, 0.0};
        o2_t B_dn = o2_mul(V_dn[m_dn->ce_links[2*e + 0]], V_dn[m_dn->ce_links[2*e + 1]]);
        o2_add_field(H, o2_inv(B_dn), k_dn);
        int e_up = m_up->pin_e[e];
        if (e_up >= 0 && k_up > 0.0) {
            o2_t partner = V_top[m_up->pin_partner[e]];
            o2_add_field(H, partner, k_up * V_sgn[e_up]);
        }
        V_top[e] = o2_sample_from_vec(rng, H);
    }
}

/* Helper: average plaquette on any lattice */
static double avg_plaq_su2(const lat_t *lat, const su2_t *U) {
    double s = 0.0;
    for (int x = 0; x < lat->V; x++)
    for (int mu = 0; mu < 4; mu++)
    for (int nu = mu + 1; nu < 4; nu++) {
        int xpm = lat->up[4*x + mu], xpn = lat->up[4*x + nu];
        su2_t P = su2_mul_dag(su2_mul_dag(su2_mul(U[4*x+mu], U[4*xpm+nu]), U[4*xpn+mu]), U[4*x+nu]);
        s += P.a0;
    }
    return s / (6.0 * (double)lat->V);
}

static double avg_plaq_u1(const lat_t *lat, const double *U) {
    double s = 0.0;
    for (int x = 0; x < lat->V; x++)
    for (int mu = 0; mu < 4; mu++)
    for (int nu = mu + 1; nu < 4; nu++) {
        int xpm = lat->up[4*x + mu], xpn = lat->up[4*x + nu];
        s += cos(U[4*x+mu] + U[4*xpm+nu] - U[4*xpn+mu] - U[4*x+nu]);
    }
    return s / (6.0 * (double)lat->V);
}

static double avg_plaq_o2(const lat_t *lat, const o2_t *U) {
    double s = 0.0;
    for (int x = 0; x < lat->V; x++)
    for (int mu = 0; mu < 4; mu++)
    for (int nu = mu + 1; nu < 4; nu++) {
        int xpm = lat->up[4*x + mu], xpn = lat->up[4*x + nu];
        o2_t P = o2_mul(o2_mul(o2_mul(U[4*x+mu], U[4*xpm+nu]), o2_inv(U[4*xpn+mu])), o2_inv(U[4*x+nu]));
        s += (P.s == 0) ? cos(P.th) : 0.0;
    }
    return s / (6.0 * (double)lat->V);
}

static double avg_align_su2(const str2_t *m, const su2_t *V_dn, const su2_t *V_up) {
    double s = 0.0;
    for (int e = 0; e < m->Nc; e++)
        s += su2_dot(V_up[e], su2_mul(V_dn[m->ce_links[2*e]], V_dn[m->ce_links[2*e+1]]));
    return s / (double)m->Nc;
}

static double avg_align_u1(const str2_t *m, const double *V_dn, const double *V_up) {
    double s = 0.0;
    for (int e = 0; e < m->Nc; e++)
        s += cos(V_up[e] - (V_dn[m->ce_links[2*e]] + V_dn[m->ce_links[2*e+1]]));
    return s / (double)m->Nc;
}

static double avg_align_o2(const str2_t *m, const o2_t *V_dn, const o2_t *V_up) {
    double s = 0.0;
    for (int e = 0; e < m->Nc; e++) {
        o2_t prod = o2_mul(o2_inv(V_up[e]), o2_mul(V_dn[m->ce_links[2*e]], V_dn[m->ce_links[2*e+1]]));
        s += (prod.s == 0) ? cos(prod.th) : 0.0;
    }
    return s / (double)m->Nc;
}

/* ======================= Exported 3-Step Iterated str2^3 Runner ======================= */
void run_iter3_str2_ward_chain(
    int group_id,      /* 0 = SU(2), 1 = O(2), 2 = U(1) */
    int L3,            /* coarsest side (2 -> L2=4, L1=8, L0=16!) */
    int bg_mode,       /* 0 = V_3 = I, 1 = V_3 = V_flip */
    double b0,
    double kappa1,
    double kappa2,
    double kappa3,
    int n_therm,
    int n_meas,
    int n_skip,
    uint64_t seed,
    double *out_diag,  /* length 7: [h_3, mdot_3, <P_U>, <P_V1>, <P_V2>, <V1.B1>, <V2.B2>] */
    double *out_A_row  /* length 4 * L3^4 */
) {
    int L2 = 2 * L3, L1 = 4 * L3, L0 = 8 * L3;
    lat_t lat0, lat1, lat2, lat3;
    lat_init(&lat0, L0); lat_init(&lat1, L1); lat_init(&lat2, L2); lat_init(&lat3, L3);
    str2_t m1, m2, m3;
    build_str2(&lat0, &lat1, &m1);
    build_str2(&lat1, &lat2, &m2);
    build_str2(&lat2, &lat3, &m3);

    int N0 = m1.Nf, N1 = m1.Nc, N2 = m2.Nc, N3 = m3.Nc, V3 = lat3.V;
    int d = (group_id == 0) ? 3 : 1;

    double *V3_sgn = (double *)malloc((size_t)N3 * sizeof(double));
    for (int e = 0; e < N3; e++) V3_sgn[e] = 1.0;
    if (bg_mode == 1) V3_sgn[0] = -1.0;

    int *shift_tab = NULL;
    if (bg_mode == 0) {
        shift_tab = (int *)malloc((size_t)V3 * (size_t)V3 * sizeof(int));
        for (int X = 0; X < V3; X++) {
            int x0 = lat3.coords[4*X+0], x1 = lat3.coords[4*X+1],
                x2 = lat3.coords[4*X+2], x3 = lat3.coords[4*X+3];
            for (int dX = 0; dX < V3; dX++) {
                int y0 = (x0 + lat3.coords[4*dX+0]) % L3;
                int y1 = (x1 + lat3.coords[4*dX+1]) % L3;
                int y2 = (x2 + lat3.coords[4*dX+2]) % L3;
                int y3 = (x3 + lat3.coords[4*dX+3]) % L3;
                shift_tab[X * V3 + dX] = l_idx(L3, y0, y1, y2, y3);
            }
        }
    }

    rng_t rng;
    rng_init(&rng, seed);

    su2_t *U_su2 = NULL, *V1_su2 = NULL, *V2_su2 = NULL;
    double *U_u1 = NULL, *V1_u1 = NULL, *V2_u1 = NULL;
    o2_t *U_o2 = NULL, *V1_o2 = NULL, *V2_o2 = NULL;

    if (group_id == 0) {
        U_su2  = (su2_t *)malloc((size_t)N0 * sizeof(su2_t));
        V1_su2 = (su2_t *)malloc((size_t)N1 * sizeof(su2_t));
        V2_su2 = (su2_t *)malloc((size_t)N2 * sizeof(su2_t));
        for (int i = 0; i < N0; i++) U_su2[i]  = (su2_t){1.0, 0.0, 0.0, 0.0};
        for (int i = 0; i < N1; i++) V1_su2[i] = (su2_t){1.0, 0.0, 0.0, 0.0};
        for (int i = 0; i < N2; i++) V2_su2[i] = (su2_t){1.0, 0.0, 0.0, 0.0};
        if (bg_mode == 1) {
            int e2_0 = m3.ce_links[0];
            int e1_0 = m2.ce_links[2*e2_0];
            int u0   = m1.ce_links[2*e1_0];
            V2_su2[e2_0] = (su2_t){-1.0, 0.0, 0.0, 0.0};
            V1_su2[e1_0] = (su2_t){-1.0, 0.0, 0.0, 0.0};
            U_su2[u0]    = (su2_t){-1.0, 0.0, 0.0, 0.0};
        }
    } else if (group_id == 2) {
        U_u1  = (double *)calloc((size_t)N0, sizeof(double));
        V1_u1 = (double *)calloc((size_t)N1, sizeof(double));
        V2_u1 = (double *)calloc((size_t)N2, sizeof(double));
        if (bg_mode == 1) {
            int e2_0 = m3.ce_links[0];
            int e1_0 = m2.ce_links[2*e2_0];
            int u0   = m1.ce_links[2*e1_0];
            V2_u1[e2_0] = M_PI; V1_u1[e1_0] = M_PI; U_u1[u0] = M_PI;
        }
    } else {
        U_o2  = (o2_t *)malloc((size_t)N0 * sizeof(o2_t));
        V1_o2 = (o2_t *)malloc((size_t)N1 * sizeof(o2_t));
        V2_o2 = (o2_t *)malloc((size_t)N2 * sizeof(o2_t));
        for (int i = 0; i < N0; i++) U_o2[i]  = (o2_t){0, 0.0};
        for (int i = 0; i < N1; i++) V1_o2[i] = (o2_t){0, 0.0};
        for (int i = 0; i < N2; i++) V2_o2[i] = (o2_t){0, 0.0};
        if (bg_mode == 1) {
            int e2_0 = m3.ce_links[0];
            int e1_0 = m2.ce_links[2*e2_0];
            int u0   = m1.ce_links[2*e1_0];
            V2_o2[e2_0] = (o2_t){0, M_PI}; V1_o2[e1_0] = (o2_t){0, M_PI}; U_o2[u0] = (o2_t){0, M_PI};
        }
    }

    for (int t = 0; t < n_therm; t++) {
        if (group_id == 0) {
            sweep_su2_U_given_V1(&lat0, &m1, U_su2, V1_su2, b0, kappa1, 0, &rng);
            sweep_su2_U_given_V1(&lat0, &m1, U_su2, V1_su2, b0, kappa1, 1, &rng);
            sweep_su2_Vmid(&lat1, &m1, &m2, U_su2, V1_su2, V2_su2, kappa1, kappa2, 0, &rng);
            sweep_su2_Vmid(&lat1, &m1, &m2, U_su2, V1_su2, V2_su2, kappa1, kappa2, 1, &rng);
            sweep_su2_Vtop(&lat2, &m2, &m3, V1_su2, V2_su2, V3_sgn, kappa2, kappa3, 0, &rng);
            sweep_su2_Vtop(&lat2, &m2, &m3, V1_su2, V2_su2, V3_sgn, kappa2, kappa3, 1, &rng);
        } else if (group_id == 2) {
            sweep_u1_U_given_V1(&lat0, &m1, U_u1, V1_u1, b0, kappa1, 0, &rng);
            sweep_u1_U_given_V1(&lat0, &m1, U_u1, V1_u1, b0, kappa1, 1, &rng);
            sweep_u1_Vmid(&lat1, &m1, &m2, U_u1, V1_u1, V2_u1, kappa1, kappa2, 0, &rng);
            sweep_u1_Vmid(&lat1, &m1, &m2, U_u1, V1_u1, V2_u1, kappa1, kappa2, 1, &rng);
            sweep_u1_Vtop(&lat2, &m2, &m3, V1_u1, V2_u1, V3_sgn, kappa2, kappa3, 0, &rng);
            sweep_u1_Vtop(&lat2, &m2, &m3, V1_u1, V2_u1, V3_sgn, kappa2, kappa3, 1, &rng);
        } else {
            sweep_o2_U_given_V1(&lat0, &m1, U_o2, V1_o2, b0, kappa1, &rng);
            sweep_o2_Vmid(&lat1, &m1, &m2, U_o2, V1_o2, V2_o2, kappa1, kappa2, &rng);
            sweep_o2_Vtop(&lat2, &m2, &m3, V1_o2, V2_o2, V3_sgn, kappa2, kappa3, &rng);
        }
    }

    double *b_dot = (double *)malloc((size_t)N3 * sizeof(double));
    double *b_t = (double *)malloc((size_t)N3 * (size_t)d * sizeof(double));
    memset(out_A_row, 0, (size_t)N3 * sizeof(double));
    double sum_dot = 0.0, sum_t2 = 0.0;
    double sum_p0 = 0.0, sum_p1 = 0.0, sum_p2 = 0.0, sum_al1 = 0.0, sum_al2 = 0.0;
    int diag_cnt = 0;

    for (int m = 0; m < n_meas; m++) {
        for (int sk = 0; sk < n_skip; sk++) {
            if (group_id == 0) {
                sweep_su2_U_given_V1(&lat0, &m1, U_su2, V1_su2, b0, kappa1, 0, &rng);
                sweep_su2_U_given_V1(&lat0, &m1, U_su2, V1_su2, b0, kappa1, 1, &rng);
                sweep_su2_Vmid(&lat1, &m1, &m2, U_su2, V1_su2, V2_su2, kappa1, kappa2, 0, &rng);
                sweep_su2_Vmid(&lat1, &m1, &m2, U_su2, V1_su2, V2_su2, kappa1, kappa2, 1, &rng);
                sweep_su2_Vtop(&lat2, &m2, &m3, V1_su2, V2_su2, V3_sgn, kappa2, kappa3, 0, &rng);
                sweep_su2_Vtop(&lat2, &m2, &m3, V1_su2, V2_su2, V3_sgn, kappa2, kappa3, 1, &rng);
            } else if (group_id == 2) {
                sweep_u1_U_given_V1(&lat0, &m1, U_u1, V1_u1, b0, kappa1, 0, &rng);
                sweep_u1_U_given_V1(&lat0, &m1, U_u1, V1_u1, b0, kappa1, 1, &rng);
                sweep_u1_Vmid(&lat1, &m1, &m2, U_u1, V1_u1, V2_u1, kappa1, kappa2, 0, &rng);
                sweep_u1_Vmid(&lat1, &m1, &m2, U_u1, V1_u1, V2_u1, kappa1, kappa2, 1, &rng);
                sweep_u1_Vtop(&lat2, &m2, &m3, V1_u1, V2_u1, V3_sgn, kappa2, kappa3, 0, &rng);
                sweep_u1_Vtop(&lat2, &m2, &m3, V1_u1, V2_u1, V3_sgn, kappa2, kappa3, 1, &rng);
            } else {
                sweep_o2_U_given_V1(&lat0, &m1, U_o2, V1_o2, b0, kappa1, &rng);
                sweep_o2_Vmid(&lat1, &m1, &m2, U_o2, V1_o2, V2_o2, kappa1, kappa2, &rng);
                sweep_o2_Vtop(&lat2, &m2, &m3, V1_o2, V2_o2, V3_sgn, kappa2, kappa3, &rng);
            }
        }

        for (int e3 = 0; e3 < N3; e3++) {
            int l0 = m3.ce_links[2*e3 + 0], l1 = m3.ce_links[2*e3 + 1];
            double sg = V3_sgn[e3];
            if (group_id == 0) {
                su2_t B = su2_mul(V2_su2[l0], V2_su2[l1]);
                b_dot[e3] = sg * B.a0;
                b_t[3*e3 + 0] = sg * B.a1;
                b_t[3*e3 + 1] = sg * B.a2;
                b_t[3*e3 + 2] = sg * B.a3;
            } else if (group_id == 2) {
                double ang = V2_u1[l0] + V2_u1[l1];
                b_dot[e3] = sg * cos(ang);
                b_t[e3] = sg * sin(ang);
            } else {
                o2_t B = o2_mul(V2_o2[l0], V2_o2[l1]);
                if (B.s == 0) { b_dot[e3] = sg * cos(B.th); b_t[e3] = sg * sin(B.th); }
                else          { b_dot[e3] = 0.0;            b_t[e3] = 0.0; }
            }
        }

        if (bg_mode == 0) {
            for (int e = 0; e < N3; e++) {
                sum_dot += b_dot[e];
                for (int a = 0; a < d; a++) { double v = b_t[e * d + a]; sum_t2 += v * v; }
            }
            for (int X = 0; X < V3; X++) {
                int e = 4 * X + 0;
                const int *sh = shift_tab + X * V3;
                if (d == 3) {
                    double t0 = b_t[3*e + 0], t1 = b_t[3*e + 1], t2 = b_t[3*e + 2];
                    for (int dX = 0; dX < V3; dX++) {
                        int Y = sh[dX];
                        for (int nu = 0; nu < 4; nu++) {
                            int f = 4 * Y + nu;
                            out_A_row[4 * dX + nu] += t0 * b_t[3*f + 0] + t1 * b_t[3*f + 1] + t2 * b_t[3*f + 2];
                        }
                    }
                } else {
                    double t0 = b_t[e];
                    for (int dX = 0; dX < V3; dX++) {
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
                for (int f = 0; f < N3; f++)
                    out_A_row[f] += t0 * b_t[3*f + 0] + t1 * b_t[3*f + 1] + t2 * b_t[3*f + 2];
            } else {
                double t0 = b_t[0];
                for (int f = 0; f < N3; f++) out_A_row[f] += t0 * b_t[f];
            }
        }

        if ((m & 7) == 0) {
            if (group_id == 0) {
                sum_p0 += avg_plaq_su2(&lat0, U_su2);
                sum_p1 += avg_plaq_su2(&lat1, V1_su2);
                sum_p2 += avg_plaq_su2(&lat2, V2_su2);
                sum_al1 += avg_align_su2(&m1, U_su2, V1_su2);
                sum_al2 += avg_align_su2(&m2, V1_su2, V2_su2);
            } else if (group_id == 2) {
                sum_p0 += avg_plaq_u1(&lat0, U_u1);
                sum_p1 += avg_plaq_u1(&lat1, V1_u1);
                sum_p2 += avg_plaq_u1(&lat2, V2_u1);
                sum_al1 += avg_align_u1(&m1, U_u1, V1_u1);
                sum_al2 += avg_align_u1(&m2, V1_u1, V2_u1);
            } else {
                sum_p0 += avg_plaq_o2(&lat0, U_o2);
                sum_p1 += avg_plaq_o2(&lat1, V1_o2);
                sum_p2 += avg_plaq_o2(&lat2, V2_o2);
                sum_al1 += avg_align_o2(&m1, U_o2, V1_o2);
                sum_al2 += avg_align_o2(&m2, V1_o2, V2_o2);
            }
            diag_cnt++;
        }
    }

    double k3_over_d = (kappa3 * kappa3) / (double)d;
    if (bg_mode == 0) {
        double inv_all = 1.0 / ((double)n_meas * (double)N3);
        double mdot = sum_dot * inv_all;
        double mt2 = sum_t2 * inv_all / (double)d;
        out_diag[0] = kappa3 * mdot - kappa3 * kappa3 * mt2;
        out_diag[1] = mdot;
        double scale_row = -k3_over_d / ((double)n_meas * (double)V3);
        for (int f = 0; f < N3; f++) out_A_row[f] *= scale_row;
    } else {
        double invM = 1.0 / (double)n_meas;
        double mdot = sum_dot * invM;
        double mt2 = sum_t2 * invM / (double)d;
        out_diag[0] = kappa3 * mdot - kappa3 * kappa3 * mt2;
        out_diag[1] = mdot;
        double scale_row = -k3_over_d * invM;
        for (int f = 0; f < N3; f++) out_A_row[f] *= scale_row;
    }
    out_diag[2] = (diag_cnt > 0) ? (sum_p0 / (double)diag_cnt) : 0.0;
    out_diag[3] = (diag_cnt > 0) ? (sum_p1 / (double)diag_cnt) : 0.0;
    out_diag[4] = (diag_cnt > 0) ? (sum_p2 / (double)diag_cnt) : 0.0;
    out_diag[5] = (diag_cnt > 0) ? (sum_al1 / (double)diag_cnt) : 0.0;
    out_diag[6] = (diag_cnt > 0) ? (sum_al2 / (double)diag_cnt) : 0.0;

    free(b_dot); free(b_t);
    if (shift_tab) free(shift_tab);
    free(V3_sgn);
    if (U_su2) { free(U_su2); free(V1_su2); free(V2_su2); }
    if (U_u1)  { free(U_u1);  free(V1_u1);  free(V2_u1);  }
    if (U_o2)  { free(U_o2);  free(V1_o2);  free(V2_o2);  }
    free_str2(&m1); free_str2(&m2); free_str2(&m3);
    lat_free(&lat0); lat_free(&lat1); lat_free(&lat2); lat_free(&lat3);
}
