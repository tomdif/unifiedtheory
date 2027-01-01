/*
 * _wave23_layer_locality_kernel.c
 *
 * Wave 23 Experiment 2: Decisive Intermediate-Layer Conditional Locality Kernel
 * on the 3-step str2^3 conditional measure P(U, V_1, V_2 | V_3)
 *   16^4 (U) -> 8^4 (V_1) -> 4^4 (V_2) -> 2^4 (V_3, frozen at I or V_flip)
 * for 4D SU(2) and 4D U(1)!
 *
 * Measures 100% EXACTLY GAUGE-INVARIANT conditional correlators INSIDE EACH LAYER
 * (zero Elitzur vanishing, zero str2 parity-modulation artifact, zero V_flip
 * inhomogeneity artifact):
 *   1. C_adj^{(l)}(r)  (l in {U, V1, V2}, r = 0..4 / 0..4 / 0..2):
 *        Parallel-transported adjoint field-strength propagator:
 *          SU(2): <P_tr(x) . (W_{x->x+r*rho} P_tr(x+r*rho) W^dag)> / 3
 *          U(1):  <sin(th_p(x)) * sin(th_p(x+r*rho))>
 *        Exact zero mean by global conjugation / charge-conjugation symmetry on
 *        BOTH V_3 = I and V_3 = V_flip! Directly probes transverse photon vs mass gap.
 *   2. C_plaq^{(l)}(r) (l in {U, V1, V2}, r = 0..4 / 0..4 / 0..2):
 *        Exact per-site connected plaquette-plaquette covariance
 *          (M / (M - 1)) * (1/N_pairs) sum [ <p(x) p(x+r*rho)> - <p(x)><p(x+r*rho)> ]
 *        computed via per-plaquette running sums (eliminating all even/odd str2
 *        parity modulation and V_flip mean inhomogeneity!).
 *        For bg_mode == 1 (V_flip), ALSO outputs the flipped-edge-anchored outward
 *        connected correlators C_adj_flip^{(l)}(r) and C_plaq_flip^{(l)}(r) starting
 *        directly on the flipped coarse block e_3 = 0!
 *   3. C_pin_tr^{(l)}(r) and C_pin_ax^{(l)}(r) (l in {V1 (8^4), V2 (4^4)}):
 *        Exact per-edge connected pin-overlap covariance for
 *          tau_1(e1) = <V_{1,e1}, B_{e1}^{(1)}(U)>, tau_2(e2) = <V_{2,e2}, B_{e2}^{(2)}(V1)>.
 *   4. C_perp^{(l)}(r = 0, 1) on 2^4 (l in {U (str8), V1 (str4), V2 (str2)}):
 *        Exact V_3-anchored transverse block-tangent correlator along V_3 edges.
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
    uint64_t x = seed ^ 0x2a7c19e3f5b48d01ULL;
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

/* Adjoint action: pure-imaginary part of W * q_tr * W^dag, dotted with p_tr */
static inline double su2_adj_transport_dot(su2_t p, su2_t w, su2_t q) {
    su2_t qtr = {0.0, q.a1, q.a2, q.a3};
    su2_t r = su2_mul_dag(su2_mul(w, qtr), w);
    return p.a1 * r.a1 + p.a2 * r.a2 + p.a3 * r.a3;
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

/* ======================= Exact Gauge-Invariant Layer Correlators ======================= */
static const int PLANE_MU[6]   = {0, 0, 0, 1, 1, 2};
static const int PLANE_NU[6]   = {1, 2, 3, 2, 3, 3};
static const int PLANE_RHO0[6] = {2, 1, 1, 0, 0, 0};
static const int PLANE_RHO1[6] = {3, 3, 2, 3, 2, 1};

typedef struct {
    int Rmax;         /* max transverse separation (4 on U, 4 on V1, 2 on V2) */
    int n_plaq;       /* 6 * V */
    double *sum_p;    /* per-plaquette sum of Re Tr(P)/2 (or cos th_p) */
    double sum_prod[5]; /* bulk sum over (x, pl, rho) of p(x) * p(x + r*rho), r = 0..Rmax */
    double sum_adj[5];  /* bulk sum over (x, pl, rho) of adj_dot(x, x + r*rho), r = 0..Rmax */
    /* Flipped-edge-anchored outward observables (planes (0, nu), sites x = (t, 0, 0, 0), t < block_len) */
    double *sum_p_flip; /* n_flip_base * (Rmax + 1), for exact per-site connected subtraction */
    double sum_prod_flip[5];
    double sum_adj_flip[5];
    int block_len;    /* 8 on U, 4 on V1, 2 on V2 */
    int n_flip_pairs; /* block_len * 3 planes * 2 transverse dirs */
} layer_plaq_acc_t;

static void layer_plaq_init(layer_plaq_acc_t *acc, int V, int Rmax, int block_len) {
    acc->Rmax = Rmax;
    acc->n_plaq = 6 * V;
    acc->block_len = block_len;
    acc->n_flip_pairs = block_len * 3 * 2;
    acc->sum_p = (double *)calloc((size_t)acc->n_plaq, sizeof(double));
    acc->sum_p_flip = NULL; /* we reuse acc->sum_p directly! */
    for (int r = 0; r < 5; r++) {
        acc->sum_prod[r] = 0.0;
        acc->sum_adj[r] = 0.0;
        acc->sum_prod_flip[r] = 0.0;
        acc->sum_adj_flip[r] = 0.0;
    }
}

static void layer_plaq_free(layer_plaq_acc_t *acc) {
    free(acc->sum_p);
}

static void accum_layer_plaq_su2(const lat_t *lat, const su2_t *U, layer_plaq_acc_t *acc,
                                 su2_t *Pbuf) {
    int V = lat->V;
    int Rmax = acc->Rmax;
    for (int x = 0; x < V; x++) {
        for (int pl = 0; pl < 6; pl++) {
            int mu = PLANE_MU[pl], nu = PLANE_NU[pl];
            int xpm = lat->up[4*x + mu], xpn = lat->up[4*x + nu];
            su2_t P = su2_mul_dag(su2_mul_dag(su2_mul(U[4*x + mu], U[4*xpm + nu]),
                                              U[4*xpn + mu]), U[4*x + nu]);
            int pid = 6 * x + pl;
            Pbuf[pid] = P;
            acc->sum_p[pid] += P.a0;
        }
    }
    for (int x = 0; x < V; x++) {
        for (int pl = 0; pl < 6; pl++) {
            su2_t P0 = Pbuf[6 * x + pl];
            double p0 = P0.a0;
            double adj0 = (P0.a1*P0.a1 + P0.a2*P0.a2 + P0.a3*P0.a3) / 3.0;
            int rhos[2] = { PLANE_RHO0[pl], PLANE_RHO1[pl] };
            for (int ri = 0; ri < 2; ri++) {
                int rho = rhos[ri];
                acc->sum_prod[0] += p0 * p0;
                acc->sum_adj[0]  += adj0;
                int y = x;
                su2_t W = {1.0, 0.0, 0.0, 0.0};
                for (int r = 1; r <= Rmax; r++) {
                    W = su2_mul(W, U[4 * y + rho]);
                    y = lat->up[4 * y + rho];
                    su2_t Py = Pbuf[6 * y + pl];
                    acc->sum_prod[r] += p0 * Py.a0;
                    acc->sum_adj[r]  += su2_adj_transport_dot(P0, W, Py) / 3.0;
                }
            }
        }
    }
    /* Flipped-edge-anchored outward correlator along e_3 = 0 (x = (t, 0, 0, 0), pl in {0, 1, 2}) */
    for (int t = 0; t < acc->block_len; t++) {
        int x = l_idx(lat->L, t, 0, 0, 0);
        for (int pl = 0; pl < 3; pl++) {
            su2_t P0 = Pbuf[6 * x + pl];
            double p0 = P0.a0;
            double adj0 = (P0.a1*P0.a1 + P0.a2*P0.a2 + P0.a3*P0.a3) / 3.0;
            int rhos[2] = { PLANE_RHO0[pl], PLANE_RHO1[pl] };
            for (int ri = 0; ri < 2; ri++) {
                int rho = rhos[ri];
                acc->sum_prod_flip[0] += p0 * p0;
                acc->sum_adj_flip[0]  += adj0;
                int y = x;
                su2_t W = {1.0, 0.0, 0.0, 0.0};
                for (int r = 1; r <= Rmax; r++) {
                    W = su2_mul(W, U[4 * y + rho]);
                    y = lat->up[4 * y + rho];
                    su2_t Py = Pbuf[6 * y + pl];
                    acc->sum_prod_flip[r] += p0 * Py.a0;
                    acc->sum_adj_flip[r]  += su2_adj_transport_dot(P0, W, Py) / 3.0;
                }
            }
        }
    }
}

static void accum_layer_plaq_u1(const lat_t *lat, const double *U, layer_plaq_acc_t *acc,
                                double *Cbuf, double *Sbuf) {
    int V = lat->V;
    int Rmax = acc->Rmax;
    for (int x = 0; x < V; x++) {
        for (int pl = 0; pl < 6; pl++) {
            int mu = PLANE_MU[pl], nu = PLANE_NU[pl];
            int xpm = lat->up[4*x + mu], xpn = lat->up[4*x + nu];
            double th = U[4*x + mu] + U[4*xpm + nu] - U[4*xpn + mu] - U[4*x + nu];
            int pid = 6 * x + pl;
            double c = cos(th), s = sin(th);
            Cbuf[pid] = c;
            Sbuf[pid] = s;
            acc->sum_p[pid] += c;
        }
    }
    for (int x = 0; x < V; x++) {
        for (int pl = 0; pl < 6; pl++) {
            double c0 = Cbuf[6 * x + pl];
            double s0 = Sbuf[6 * x + pl];
            int rhos[2] = { PLANE_RHO0[pl], PLANE_RHO1[pl] };
            for (int ri = 0; ri < 2; ri++) {
                int rho = rhos[ri];
                acc->sum_prod[0] += c0 * c0;
                acc->sum_adj[0]  += s0 * s0;
                int y = x;
                for (int r = 1; r <= Rmax; r++) {
                    y = lat->up[4 * y + rho];
                    acc->sum_prod[r] += c0 * Cbuf[6 * y + pl];
                    acc->sum_adj[r]  += s0 * Sbuf[6 * y + pl];
                }
            }
        }
    }
    for (int t = 0; t < acc->block_len; t++) {
        int x = l_idx(lat->L, t, 0, 0, 0);
        for (int pl = 0; pl < 3; pl++) {
            double c0 = Cbuf[6 * x + pl];
            double s0 = Sbuf[6 * x + pl];
            int rhos[2] = { PLANE_RHO0[pl], PLANE_RHO1[pl] };
            for (int ri = 0; ri < 2; ri++) {
                int rho = rhos[ri];
                acc->sum_prod_flip[0] += c0 * c0;
                acc->sum_adj_flip[0]  += s0 * s0;
                int y = x;
                for (int r = 1; r <= Rmax; r++) {
                    y = lat->up[4 * y + rho];
                    acc->sum_prod_flip[r] += c0 * Cbuf[6 * y + pl];
                    acc->sum_adj_flip[r]  += s0 * Sbuf[6 * y + pl];
                }
            }
        }
    }
}

static void finalize_layer_plaq(const lat_t *lat, const layer_plaq_acc_t *acc, int n_meas,
                                double *out_plaq_cov, double *out_adj,
                                double *out_plaq_flip_cov, double *out_adj_flip,
                                double *out_avg_plaq) {
    int V = lat->V;
    int Rmax = acc->Rmax;
    double invM = 1.0 / (double)n_meas;
    double bessel_corr = (double)n_meas / (double)(n_meas - 1);
    double inv_bulk = 1.0 / (12.0 * (double)V);
    double inv_flip = 1.0 / (double)acc->n_flip_pairs;

    double sp_all = 0.0;
    for (int i = 0; i < acc->n_plaq; i++) sp_all += acc->sum_p[i];
    *out_avg_plaq = sp_all * invM / (double)acc->n_plaq;

    double mean_prod_bulk[5] = {0, 0, 0, 0, 0};
    for (int x = 0; x < V; x++) {
        for (int pl = 0; pl < 6; pl++) {
            double m0 = acc->sum_p[6 * x + pl] * invM;
            int rhos[2] = { PLANE_RHO0[pl], PLANE_RHO1[pl] };
            for (int ri = 0; ri < 2; ri++) {
                int rho = rhos[ri];
                mean_prod_bulk[0] += m0 * m0;
                int y = x;
                for (int r = 1; r <= Rmax; r++) {
                    y = lat->up[4 * y + rho];
                    mean_prod_bulk[r] += m0 * (acc->sum_p[6 * y + pl] * invM);
                }
            }
        }
    }
    double mean_prod_flip[5] = {0, 0, 0, 0, 0};
    for (int t = 0; t < acc->block_len; t++) {
        int x = l_idx(lat->L, t, 0, 0, 0);
        for (int pl = 0; pl < 3; pl++) {
            double m0 = acc->sum_p[6 * x + pl] * invM;
            int rhos[2] = { PLANE_RHO0[pl], PLANE_RHO1[pl] };
            for (int ri = 0; ri < 2; ri++) {
                int rho = rhos[ri];
                mean_prod_flip[0] += m0 * m0;
                int y = x;
                for (int r = 1; r <= Rmax; r++) {
                    y = lat->up[4 * y + rho];
                    mean_prod_flip[r] += m0 * (acc->sum_p[6 * y + pl] * invM);
                }
            }
        }
    }
    for (int r = 0; r <= Rmax; r++) {
        out_plaq_cov[r]      = bessel_corr * (acc->sum_prod[r] * invM - mean_prod_bulk[r]) * inv_bulk;
        out_adj[r]           = acc->sum_adj[r] * invM * inv_bulk;
        out_plaq_flip_cov[r] = bessel_corr * (acc->sum_prod_flip[r] * invM - mean_prod_flip[r]) * inv_flip;
        out_adj_flip[r]      = acc->sum_adj_flip[r] * invM * inv_flip;
    }
}

/* ---- Connected pin-overlap accumulator on V_1 (8^4) and V_2 (4^4) ---- */
typedef struct {
    int Rmax;
    int Ne;
    double *sum_tau;
    double sum_tr[5];
    double sum_ax[5];
} pin_acc_t;

static void pin_acc_init(pin_acc_t *acc, int V, int Rmax) {
    acc->Rmax = Rmax;
    acc->Ne = 4 * V;
    acc->sum_tau = (double *)calloc((size_t)acc->Ne, sizeof(double));
    for (int r = 0; r < 5; r++) { acc->sum_tr[r] = 0.0; acc->sum_ax[r] = 0.0; }
}

static void pin_acc_free(pin_acc_t *acc) { free(acc->sum_tau); }

static void accum_pin(const lat_t *lat, const double *tau, pin_acc_t *acc) {
    int V = lat->V;
    int Rmax = acc->Rmax;
    for (int e = 0; e < 4 * V; e++) acc->sum_tau[e] += tau[e];
    for (int x = 0; x < V; x++) {
        for (int mu = 0; mu < 4; mu++) {
            double t0 = tau[4 * x + mu];
            acc->sum_tr[0] += 3.0 * t0 * t0;
            acc->sum_ax[0] += t0 * t0;
            for (int rho = 0; rho < 4; rho++) {
                int y = x;
                for (int r = 1; r <= Rmax; r++) {
                    y = lat->up[4 * y + rho];
                    double prod = t0 * tau[4 * y + mu];
                    if (rho == mu) acc->sum_ax[r] += prod;
                    else           acc->sum_tr[r] += prod;
                }
            }
        }
    }
}

static void finalize_pin(const lat_t *lat, const pin_acc_t *acc, int n_meas,
                         double *out_tr_cov, double *out_ax_cov) {
    int V = lat->V;
    int Rmax = acc->Rmax;
    double invM = 1.0 / (double)n_meas;
    double bessel_corr = (double)n_meas / (double)(n_meas - 1);
    double inv_tr = 1.0 / (12.0 * (double)V);
    double inv_ax = 1.0 / (4.0 * (double)V);
    double mtr[5] = {0, 0, 0, 0, 0}, max_p[5] = {0, 0, 0, 0, 0};
    for (int x = 0; x < V; x++) {
        for (int mu = 0; mu < 4; mu++) {
            double m0 = acc->sum_tau[4 * x + mu] * invM;
            mtr[0] += 3.0 * m0 * m0;
            max_p[0] += m0 * m0;
            for (int rho = 0; rho < 4; rho++) {
                int y = x;
                for (int r = 1; r <= Rmax; r++) {
                    y = lat->up[4 * y + rho];
                    double mp = m0 * (acc->sum_tau[4 * y + mu] * invM);
                    if (rho == mu) max_p[r] += mp;
                    else           mtr[r]   += mp;
                }
            }
        }
    }
    for (int r = 0; r <= Rmax; r++) {
        out_tr_cov[r] = bessel_corr * (acc->sum_tr[r] * invM - mtr[r]) * inv_tr;
        out_ax_cov[r] = bessel_corr * (acc->sum_ax[r] * invM - max_p[r]) * inv_ax;
    }
}

/* ======================= Exported Layer-Locality Runner ======================= */
/*
 * Output layout in out_buf (fixed length 96 doubles):
 *   [0..4]   : U  (16^4) C_adj(0..4)      bulk
 *   [5..9]   : U  (16^4) C_plaq(0..4)     bulk connected
 *   [10..14] : U  (16^4) C_adj_flip(0..4) anchored at e_3=0
 *   [15..19] : U  (16^4) C_plaq_flip(0..4) anchored at e_3=0
 *   [20..24] : V1 ( 8^4) C_adj(0..4)      bulk
 *   [25..29] : V1 ( 8^4) C_plaq(0..4)     bulk connected
 *   [30..34] : V1 ( 8^4) C_adj_flip(0..4) anchored at e_3=0
 *   [35..39] : V1 ( 8^4) C_plaq_flip(0..4) anchored at e_3=0
 *   [40..42] : V2 ( 4^4) C_adj(0..2)      bulk
 *   [43..45] : V2 ( 4^4) C_plaq(0..2)     bulk connected
 *   [46..48] : V2 ( 4^4) C_adj_flip(0..2) anchored at e_3=0
 *   [49..51] : V2 ( 4^4) C_plaq_flip(0..2) anchored at e_3=0
 *   [52..56] : V1 ( 8^4) C_pin_tr(0..4)   connected transverse pin-overlap
 *   [57..61] : V1 ( 8^4) C_pin_ax(0..4)   connected axial pin-overlap
 *   [62..64] : V2 ( 4^4) C_pin_tr(0..2)   connected transverse pin-overlap
 *   [65..67] : V2 ( 4^4) C_pin_ax(0..2)   connected axial pin-overlap
 *   [68..69] : V3-anchored U  (str8) C_perp(0, 1)
 *   [70..71] : V3-anchored V1 (str4) C_perp(0, 1)
 *   [72..73] : V3-anchored V2 (str2) C_perp(0, 1)
 *   [74..76] : avg plaq <P_U>, <P_V1>, <P_V2>
 *   [77..78] : h_3, mean_dot_3 (at V_3 = I or e_3 = 0 on V_flip)
 *   [79..95] : reserved (0)
 */
void run_iter3_layer_locality_chain(
    int group_id,   /* 0 = SU(2), 2 = U(1) */
    int L3,         /* 2 -> L2=4, L1=8, L0=16 */
    int bg_mode,    /* 0 = V_3 = I, 1 = V_3 = V_flip */
    double b0,
    double kappa1,
    double kappa2,
    double kappa3,
    int n_therm,
    int n_meas,
    int n_skip,
    uint64_t seed,
    double *out_buf /* length 96 */
) {
    memset(out_buf, 0, 96 * sizeof(double));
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

    rng_t rng;
    rng_init(&rng, seed);

    su2_t *U_su2 = NULL, *V1_su2 = NULL, *V2_su2 = NULL;
    double *U_u1 = NULL, *V1_u1 = NULL, *V2_u1 = NULL;
    su2_t *Pbuf0 = NULL, *Pbuf1 = NULL, *Pbuf2 = NULL;
    double *Cbuf0 = NULL, *Sbuf0 = NULL, *Cbuf1 = NULL, *Sbuf1 = NULL, *Cbuf2 = NULL, *Sbuf2 = NULL;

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
        Pbuf0 = (su2_t *)malloc((size_t)(6 * lat0.V) * sizeof(su2_t));
        Pbuf1 = (su2_t *)malloc((size_t)(6 * lat1.V) * sizeof(su2_t));
        Pbuf2 = (su2_t *)malloc((size_t)(6 * lat2.V) * sizeof(su2_t));
    } else {
        U_u1  = (double *)calloc((size_t)N0, sizeof(double));
        V1_u1 = (double *)calloc((size_t)N1, sizeof(double));
        V2_u1 = (double *)calloc((size_t)N2, sizeof(double));
        if (bg_mode == 1) {
            int e2_0 = m3.ce_links[0];
            int e1_0 = m2.ce_links[2*e2_0];
            int u0   = m1.ce_links[2*e1_0];
            V2_u1[e2_0] = M_PI; V1_u1[e1_0] = M_PI; U_u1[u0] = M_PI;
        }
        Cbuf0 = (double *)malloc((size_t)(6 * lat0.V) * sizeof(double));
        Sbuf0 = (double *)malloc((size_t)(6 * lat0.V) * sizeof(double));
        Cbuf1 = (double *)malloc((size_t)(6 * lat1.V) * sizeof(double));
        Sbuf1 = (double *)malloc((size_t)(6 * lat1.V) * sizeof(double));
        Cbuf2 = (double *)malloc((size_t)(6 * lat2.V) * sizeof(double));
        Sbuf2 = (double *)malloc((size_t)(6 * lat2.V) * sizeof(double));
    }

    for (int t = 0; t < n_therm; t++) {
        if (group_id == 0) {
            sweep_su2_U_given_V1(&lat0, &m1, U_su2, V1_su2, b0, kappa1, 0, &rng);
            sweep_su2_U_given_V1(&lat0, &m1, U_su2, V1_su2, b0, kappa1, 1, &rng);
            sweep_su2_Vmid(&lat1, &m1, &m2, U_su2, V1_su2, V2_su2, kappa1, kappa2, 0, &rng);
            sweep_su2_Vmid(&lat1, &m1, &m2, U_su2, V1_su2, V2_su2, kappa1, kappa2, 1, &rng);
            sweep_su2_Vtop(&lat2, &m2, &m3, V1_su2, V2_su2, V3_sgn, kappa2, kappa3, 0, &rng);
            sweep_su2_Vtop(&lat2, &m2, &m3, V1_su2, V2_su2, V3_sgn, kappa2, kappa3, 1, &rng);
        } else {
            sweep_u1_U_given_V1(&lat0, &m1, U_u1, V1_u1, b0, kappa1, 0, &rng);
            sweep_u1_U_given_V1(&lat0, &m1, U_u1, V1_u1, b0, kappa1, 1, &rng);
            sweep_u1_Vmid(&lat1, &m1, &m2, U_u1, V1_u1, V2_u1, kappa1, kappa2, 0, &rng);
            sweep_u1_Vmid(&lat1, &m1, &m2, U_u1, V1_u1, V2_u1, kappa1, kappa2, 1, &rng);
            sweep_u1_Vtop(&lat2, &m2, &m3, V1_u1, V2_u1, V3_sgn, kappa2, kappa3, 0, &rng);
            sweep_u1_Vtop(&lat2, &m2, &m3, V1_u1, V2_u1, V3_sgn, kappa2, kappa3, 1, &rng);
        }
    }

    layer_plaq_acc_t pa0, pa1, pa2;
    layer_plaq_init(&pa0, lat0.V, 4, 8);
    layer_plaq_init(&pa1, lat1.V, 4, 4);
    layer_plaq_init(&pa2, lat2.V, 2, 2);

    pin_acc_t pin1, pin2;
    pin_acc_init(&pin1, lat1.V, 4);
    pin_acc_init(&pin2, lat2.V, 2);

    double *tau1 = (double *)malloc((size_t)N1 * sizeof(double));
    double *tau2 = (double *)malloc((size_t)N2 * sizeof(double));
    double *bt_U  = (double *)malloc((size_t)(N3 * d) * sizeof(double));
    double *bt_V1 = (double *)malloc((size_t)(N3 * d) * sizeof(double));
    double *bt_V2 = (double *)malloc((size_t)(N3 * d) * sizeof(double));

    double cperp_U[2] = {0.0, 0.0}, cperp_V1[2] = {0.0, 0.0}, cperp_V2[2] = {0.0, 0.0};
    double sum_dot3 = 0.0, sum_t2_3 = 0.0;

    for (int m = 0; m < n_meas; m++) {
        for (int sk = 0; sk < n_skip; sk++) {
            if (group_id == 0) {
                sweep_su2_U_given_V1(&lat0, &m1, U_su2, V1_su2, b0, kappa1, 0, &rng);
                sweep_su2_U_given_V1(&lat0, &m1, U_su2, V1_su2, b0, kappa1, 1, &rng);
                sweep_su2_Vmid(&lat1, &m1, &m2, U_su2, V1_su2, V2_su2, kappa1, kappa2, 0, &rng);
                sweep_su2_Vmid(&lat1, &m1, &m2, U_su2, V1_su2, V2_su2, kappa1, kappa2, 1, &rng);
                sweep_su2_Vtop(&lat2, &m2, &m3, V1_su2, V2_su2, V3_sgn, kappa2, kappa3, 0, &rng);
                sweep_su2_Vtop(&lat2, &m2, &m3, V1_su2, V2_su2, V3_sgn, kappa2, kappa3, 1, &rng);
            } else {
                sweep_u1_U_given_V1(&lat0, &m1, U_u1, V1_u1, b0, kappa1, 0, &rng);
                sweep_u1_U_given_V1(&lat0, &m1, U_u1, V1_u1, b0, kappa1, 1, &rng);
                sweep_u1_Vmid(&lat1, &m1, &m2, U_u1, V1_u1, V2_u1, kappa1, kappa2, 0, &rng);
                sweep_u1_Vmid(&lat1, &m1, &m2, U_u1, V1_u1, V2_u1, kappa1, kappa2, 1, &rng);
                sweep_u1_Vtop(&lat2, &m2, &m3, V1_u1, V2_u1, V3_sgn, kappa2, kappa3, 0, &rng);
                sweep_u1_Vtop(&lat2, &m2, &m3, V1_u1, V2_u1, V3_sgn, kappa2, kappa3, 1, &rng);
            }
        }

        /* 1. Layer plaquettes & parallel-transported adjoint propagators */
        if (group_id == 0) {
            accum_layer_plaq_su2(&lat0, U_su2,  &pa0, Pbuf0);
            accum_layer_plaq_su2(&lat1, V1_su2, &pa1, Pbuf1);
            accum_layer_plaq_su2(&lat2, V2_su2, &pa2, Pbuf2);
        } else {
            accum_layer_plaq_u1(&lat0, U_u1,  &pa0, Cbuf0, Sbuf0);
            accum_layer_plaq_u1(&lat1, V1_u1, &pa1, Cbuf1, Sbuf1);
            accum_layer_plaq_u1(&lat2, V2_u1, &pa2, Cbuf2, Sbuf2);
        }

        /* 2. Connected pin-overlap correlators on V1 (8^4) and V2 (4^4) */
        if (group_id == 0) {
            for (int e = 0; e < N1; e++)
                tau1[e] = su2_dot(V1_su2[e], su2_mul(U_su2[m1.ce_links[2*e]], U_su2[m1.ce_links[2*e+1]]));
            for (int e = 0; e < N2; e++)
                tau2[e] = su2_dot(V2_su2[e], su2_mul(V1_su2[m2.ce_links[2*e]], V1_su2[m2.ce_links[2*e+1]]));
        } else {
            for (int e = 0; e < N1; e++)
                tau1[e] = cos(V1_u1[e] - (U_u1[m1.ce_links[2*e]] + U_u1[m1.ce_links[2*e+1]]));
            for (int e = 0; e < N2; e++)
                tau2[e] = cos(V2_u1[e] - (V1_u1[m2.ce_links[2*e]] + V1_u1[m2.ce_links[2*e+1]]));
        }
        accum_pin(&lat1, tau1, &pin1);
        accum_pin(&lat2, tau2, &pin2);

        /* 3. V_3-anchored block tangents on 2^4 for all 3 layers (str8(U), str4(V1), str2(V2)) */
        for (int X = 0; X < V3; X++) {
            int c0 = lat3.coords[4*X+0], c1 = lat3.coords[4*X+1],
                c2 = lat3.coords[4*X+2], c3 = lat3.coords[4*X+3];
            for (int mu = 0; mu < 4; mu++) {
                int e3 = 4 * X + mu;
                double sg = V3_sgn[e3];
                if (group_id == 0) {
                    /* V2 str2 */
                    su2_t B2 = su2_mul(V2_su2[m3.ce_links[2*e3]], V2_su2[m3.ce_links[2*e3+1]]);
                    bt_V2[3*e3+0] = sg * B2.a1; bt_V2[3*e3+1] = sg * B2.a2; bt_V2[3*e3+2] = sg * B2.a3;
                    if (bg_mode == 0 || e3 == 0) {
                        sum_dot3 += sg * B2.a0;
                        sum_t2_3 += B2.a1*B2.a1 + B2.a2*B2.a2 + B2.a3*B2.a3;
                    }
                    /* V1 str4 */
                    int x1 = l_idx(L1, 4*c0, 4*c1, 4*c2, 4*c3);
                    su2_t B1 = {1.0, 0.0, 0.0, 0.0};
                    for (int s = 0; s < 4; s++) { B1 = su2_mul(B1, V1_su2[4*x1 + mu]); x1 = lat1.up[4*x1 + mu]; }
                    bt_V1[3*e3+0] = sg * B1.a1; bt_V1[3*e3+1] = sg * B1.a2; bt_V1[3*e3+2] = sg * B1.a3;
                    /* U str8 */
                    int x0 = l_idx(L0, 8*c0, 8*c1, 8*c2, 8*c3);
                    su2_t B0 = {1.0, 0.0, 0.0, 0.0};
                    for (int s = 0; s < 8; s++) { B0 = su2_mul(B0, U_su2[4*x0 + mu]); x0 = lat0.up[4*x0 + mu]; }
                    bt_U[3*e3+0] = sg * B0.a1; bt_U[3*e3+1] = sg * B0.a2; bt_U[3*e3+2] = sg * B0.a3;
                } else {
                    double a2 = V2_u1[m3.ce_links[2*e3]] + V2_u1[m3.ce_links[2*e3+1]];
                    bt_V2[e3] = sg * sin(a2);
                    if (bg_mode == 0 || e3 == 0) {
                        sum_dot3 += sg * cos(a2);
                        double sa = sin(a2);
                        sum_t2_3 += sa * sa;
                    }
                    int x1 = l_idx(L1, 4*c0, 4*c1, 4*c2, 4*c3);
                    double a1 = 0.0;
                    for (int s = 0; s < 4; s++) { a1 += V1_u1[4*x1 + mu]; x1 = lat1.up[4*x1 + mu]; }
                    bt_V1[e3] = sg * sin(a1);
                    int x0 = l_idx(L0, 8*c0, 8*c1, 8*c2, 8*c3);
                    double a0 = 0.0;
                    for (int s = 0; s < 8; s++) { a0 += U_u1[4*x0 + mu]; x0 = lat0.up[4*x0 + mu]; }
                    bt_U[e3] = sg * sin(a0);
                }
            }
        }

        if (bg_mode == 0) {
            for (int X = 0; X < V3; X++) {
                for (int mu = 0; mu < 4; mu++) {
                    int e = 4 * X + mu;
                    for (int a = 0; a < d; a++) {
                        double u0 = bt_U[e*d+a], v1 = bt_V1[e*d+a], v2 = bt_V2[e*d+a];
                        cperp_U[0]  += 3.0 * u0 * u0;
                        cperp_V1[0] += 3.0 * v1 * v1;
                        cperp_V2[0] += 3.0 * v2 * v2;
                    }
                    for (int rho = 0; rho < 4; rho++) {
                        if (rho == mu) continue;
                        int Y = lat3.up[4*X + rho];
                        int f = 4 * Y + mu;
                        for (int a = 0; a < d; a++) {
                            cperp_U[1]  += bt_U[e*d+a]  * bt_U[f*d+a];
                            cperp_V1[1] += bt_V1[e*d+a] * bt_V1[f*d+a];
                            cperp_V2[1] += bt_V2[e*d+a] * bt_V2[f*d+a];
                        }
                    }
                }
            }
        } else {
            /* Anchored strictly at flipped edge e_3 = 0 (X = 0, mu = 0) */
            for (int a = 0; a < d; a++) {
                double u0 = bt_U[a], v1 = bt_V1[a], v2 = bt_V2[a];
                cperp_U[0]  += 3.0 * u0 * u0;
                cperp_V1[0] += 3.0 * v1 * v1;
                cperp_V2[0] += 3.0 * v2 * v2;
            }
            for (int rho = 1; rho < 4; rho++) {
                int Y = lat3.up[rho]; /* X = 0 */
                int f = 4 * Y + 0;
                for (int a = 0; a < d; a++) {
                    cperp_U[1]  += bt_U[a]  * bt_U[f*d+a];
                    cperp_V1[1] += bt_V1[a] * bt_V1[f*d+a];
                    cperp_V2[1] += bt_V2[a] * bt_V2[f*d+a];
                }
            }
        }
    }

    finalize_layer_plaq(&lat0, &pa0, n_meas, out_buf + 5,  out_buf + 0,  out_buf + 15, out_buf + 10, out_buf + 74);
    finalize_layer_plaq(&lat1, &pa1, n_meas, out_buf + 25, out_buf + 20, out_buf + 35, out_buf + 30, out_buf + 75);
    finalize_layer_plaq(&lat2, &pa2, n_meas, out_buf + 43, out_buf + 40, out_buf + 49, out_buf + 46, out_buf + 76);

    finalize_pin(&lat1, &pin1, n_meas, out_buf + 52, out_buf + 57);
    finalize_pin(&lat2, &pin2, n_meas, out_buf + 62, out_buf + 65);

    double norm_perp = (bg_mode == 0) ? (12.0 * (double)V3 * (double)n_meas * (double)d)
                                      : (3.0 * (double)n_meas * (double)d);
    out_buf[68] = cperp_U[0]  / norm_perp; out_buf[69] = cperp_U[1]  / norm_perp;
    out_buf[70] = cperp_V1[0] / norm_perp; out_buf[71] = cperp_V1[1] / norm_perp;
    out_buf[72] = cperp_V2[0] / norm_perp; out_buf[73] = cperp_V2[1] / norm_perp;

    double norm3 = (bg_mode == 0) ? ((double)n_meas * (double)N3) : (double)n_meas;
    double mdot3 = sum_dot3 / norm3;
    double mt2_3 = sum_t2_3 / (norm3 * (double)d);
    out_buf[77] = kappa3 * mdot3 - kappa3 * kappa3 * mt2_3;
    out_buf[78] = mdot3;

    free(tau1); free(tau2); free(bt_U); free(bt_V1); free(bt_V2);
    pin_acc_free(&pin1); pin_acc_free(&pin2);
    layer_plaq_free(&pa0); layer_plaq_free(&pa1); layer_plaq_free(&pa2);
    free(V3_sgn);
    if (U_su2) { free(U_su2); free(V1_su2); free(V2_su2); free(Pbuf0); free(Pbuf1); free(Pbuf2); }
    if (U_u1)  { free(U_u1);  free(V1_u1);  free(V2_u1);  free(Cbuf0); free(Sbuf0); free(Cbuf1); free(Sbuf1); free(Cbuf2); free(Sbuf2); }
    free_str2(&m1); free_str2(&m2); free_str2(&m3);
    lat_free(&lat0); lat_free(&lat1); lat_free(&lat2); lat_free(&lat3);
}
