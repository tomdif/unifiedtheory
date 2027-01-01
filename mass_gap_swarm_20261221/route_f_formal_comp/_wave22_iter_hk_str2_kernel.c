/*
 * _wave22_iter_hk_str2_kernel.c
 *
 * Wave 22 Experiment 1b: Exact 2-Step Iterated str2 -> str2 (12^4 -> 6^4 -> 3^4)
 * Hybrid HK+VMF Kernel for 4D SU(2) Heat-Kernel K_b and 4D U(1) Villain!
 *
 * Exact joint conditional measure P(U, V_1 | V_2) with ZERO denominator bias:
 *   - Fine U on L_0^4 (12^4): exact Heat-Kernel K_{b_hk} (SU(2), dynamic kmax_eff Clenshaw)
 *     or exact positive-term Villain (U(1)) plaquette action + Step-1 smooth VMF soft pin
 *     kappa_1 * <V_{1, e_1}, B_{e_1}^{(1)}(U)>.
 *   - Intermediate V_1 on L_1^4 (6^4): exact checkerboard VMF heatbath + OR under
 *     kappa_1 * B_{e_1}^{(1)}(U) + kappa_2 * V_2_sgn[e_2] * V_{1, partner}^dag!
 *   - Outputs exact Level-2 WILSON_SCORE_WARD signed Hessian row + <P(U)>, <P(V_1)>, <V_1 . B_1(U)>,
 *     and KP/MH acceptance diagnostics!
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
    uint64_t x = seed ^ 0x9b05688c2b3e6c1fULL;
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

/* ======================= SU(2) Heat-Kernel & U(1) Villain Weights ======================= */
#define HK_KMAX 40

typedef struct {
    double b;
    int kmax_eff;
    double c[HK_KMAX + 1];
} hk_table_t;

static void hk_init(hk_table_t *t, double b) {
    t->b = b;
    t->kmax_eff = 0;
    if (b <= 1e-12) {
        t->c[0] = 1.0;
        for (int k = 1; k <= HK_KMAX; k++) t->c[k] = 0.0;
        return;
    }
    for (int k = 0; k <= HK_KMAX; k++) {
        double expo = -((double)k * (double)(k + 2)) / (2.0 * b);
        double ck = (expo < -700.0) ? 0.0 : ((double)(k + 1) * exp(expo));
        t->c[k] = ck;
        if (ck > 1e-19) t->kmax_eff = k;
    }
}

static inline double hk_logw_su2(const hk_table_t *t, double tau) {
    if (tau >  1.0) tau =  1.0;
    if (tau < -1.0) tau = -1.0;
    double x2 = 2.0 * tau;
    double b1 = 0.0, b2 = 0.0;
    for (int k = t->kmax_eff; k >= 0; k--) {
        double b0 = t->c[k] + x2 * b1 - b2;
        b2 = b1;
        b1 = b0;
    }
    return (b1 > 1e-300) ? log(b1) : -700.0;
}

static inline double wrap_pi(double x) {
    while (x >  M_PI) x -= 2.0 * M_PI;
    while (x < -M_PI) x += 2.0 * M_PI;
    return x;
}

static inline double vil_logw_u1(double b, double theta) {
    double th = wrap_pi(theta);
    double emax = -0.5 * b * th * th;
    double sum = 1.0;
    for (int m = 1; m <= 8; m++) {
        double tp = th + 2.0 * M_PI * (double)m;
        double tm = th - 2.0 * M_PI * (double)m;
        double ep = -0.5 * b * tp * tp - emax;
        double em = -0.5 * b * tm * tm - emax;
        if (ep > -700.0) sum += exp(ep);
        if (em > -700.0) sum += exp(em);
    }
    return emax + log(sum);
}

/* ======================= Group Algebra & Samplers ======================= */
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
static inline su2_t su2_dag_mul(su2_t a, su2_t b) { return su2_mul(su2_dag(a), b); }
static inline su2_t su2_add(su2_t a, su2_t b) { return (su2_t){a.a0+b.a0, a.a1+b.a1, a.a2+b.a2, a.a3+b.a3}; }
static inline su2_t su2_sub(su2_t a, su2_t b) { return (su2_t){a.a0-b.a0, a.a1-b.a1, a.a2-b.a2, a.a3-b.a3}; }
static inline su2_t su2_scale(su2_t a, double c) { return (su2_t){c*a.a0, c*a.a1, c*a.a2, c*a.a3}; }
static inline double su2_dot(su2_t a, su2_t b) { return a.a0*b.a0 + a.a1*b.a1 + a.a2*b.a2 + a.a3*b.a3; }
static inline double su2_norm(su2_t a) { return sqrt(su2_dot(a, a)); }
static inline su2_t su2_polar(su2_t a) {
    double n = su2_norm(a);
    return (n > 1e-14) ? su2_scale(a, 1.0 / n) : (su2_t){1.0, 0.0, 0.0, 0.0};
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

static su2_t su2_random_step(rng_t *r, double eps) {
    double v1 = rng_normal(r), v2 = rng_normal(r), v3 = rng_normal(r);
    double vn = sqrt(v1*v1 + v2*v2 + v3*v3);
    if (vn < 1e-15) return (su2_t){1.0, 0.0, 0.0, 0.0};
    double ang = eps * (2.0 * rng_u01(r) - 1.0);
    double ca = cos(ang), sa = sin(ang) / vn;
    return (su2_t){ca, sa*v1, sa*v2, sa*v3};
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

/* ======================= Exact HK/Villain U | V1 and VMF V1 | (U, V2) Sweeps ======================= */
static inline void gather_su2_6staples(const lat_t *lat, const su2_t *U, int x, int mu,
                                       su2_t S[6], su2_t *Hsum) {
    int xpm = lat->up[4*x + mu];
    int k = 0;
    su2_t hs = {0.0, 0.0, 0.0, 0.0};
    for (int nu = 0; nu < 4; nu++) {
        if (nu == mu) continue;
        int xpn = lat->up[4*x + nu];
        su2_t Wf = su2_mul_dag(su2_mul_dag(U[4*xpm + nu], U[4*xpn + mu]), U[4*x + nu]);
        su2_t sf = su2_dag(Wf);
        S[k++] = sf; hs = su2_add(hs, sf);
        int xmn = lat->dn[4*x + nu];
        int xpmmn = lat->dn[4*xpm + nu];
        su2_t Wb = su2_mul(su2_mul_dag(su2_dag(U[4*xpmmn + nu]), U[4*xmn + mu]), U[4*xmn + nu]);
        su2_t sb = su2_dag(Wb);
        S[k++] = sb; hs = su2_add(hs, sb);
    }
    *Hsum = hs;
}

static inline double su2_hk_local_plaq_logw(const hk_table_t *hk, su2_t u, const su2_t S[6]) {
    if (hk->b <= 1e-12) return 0.0;
    double s = 0.0;
    for (int k = 0; k < 6; k++) s += hk_logw_su2(hk, su2_dot(u, S[k]));
    return s;
}

static void sweep_su2_hk_U_given_V1(const lat_t *lat0, const str2_t *m1, const hk_table_t *hk,
                                    su2_t *U, const su2_t *V1, double b_hk, double k1,
                                    double eps, int n_mh, rng_t *rng,
                                    double *acc_kp_out, double *acc_mh_out) {
    long kp_acc = 0, kp_tot = 0, mh_acc = 0, mh_tot = 0;
    for (int p = 0; p < 2; p++)
    for (int mu = 0; mu < 4; mu++)
    for (int x = 0; x < lat0->V; x++) {
        if (lat0->par[x] != p) continue;
        int u = 4 * x + mu;
        su2_t S[6], Hsum;
        gather_su2_6staples(lat0, U, x, mu, S, &Hsum);

        int e1 = m1->pin_e[u];
        int has_pin = (e1 >= 0 && k1 > 0.0);
        su2_t hpin = {0.0, 0.0, 0.0, 0.0};
        if (has_pin) {
            su2_t partner = U[m1->pin_partner[u]];
            su2_t pin_f = (m1->pin_pos[u] == 0)
                ? su2_mul_dag(V1[e1], partner)
                : su2_dag_mul(partner, V1[e1]);
            hpin = su2_scale(pin_f, k1);
        }

        su2_t hprop = su2_add(su2_scale(Hsum, b_hk), hpin);
        double hnrm = su2_norm(hprop);
        su2_t hhat = (hnrm > 1e-12) ? su2_scale(hprop, 1.0 / hnrm) : (su2_t){1.0, 0.0, 0.0, 0.0};

        su2_t cur = U[u];
        double e_plaq_cur = su2_hk_local_plaq_logw(hk, cur, S);
        double e_pin_cur = has_pin ? su2_dot(cur, hpin) : 0.0;

        {
            su2_t X = su2_sample_hb(rng, hnrm);
            su2_t prop = (hnrm > 1e-12) ? su2_mul(X, hhat) : X;
            double e_plaq_new = su2_hk_local_plaq_logw(hk, prop, S);
            double e_pin_new = has_pin ? su2_dot(prop, hpin) : 0.0;
            /* Smooth VMF pin cancels identically from dMH! */
            double dMH = (e_plaq_new - e_plaq_cur) - b_hk * (su2_dot(prop, Hsum) - su2_dot(cur, Hsum));
            kp_tot++;
            if (dMH >= 0.0 || rng_u01(rng) < exp(dMH)) {
                cur = prop; e_plaq_cur = e_plaq_new; e_pin_cur = e_pin_new; kp_acc++;
            }
        }

        for (int h = 0; h < n_mh; h++) {
            su2_t prop = su2_polar(su2_mul(su2_random_step(rng, eps), cur));
            double e_plaq_new = su2_hk_local_plaq_logw(hk, prop, S);
            double e_pin_new = has_pin ? su2_dot(prop, hpin) : 0.0;
            double dS = (e_plaq_new + e_pin_new) - (e_plaq_cur + e_pin_cur);
            mh_tot++;
            if (dS >= 0.0 || rng_u01(rng) < exp(dS)) {
                cur = prop; e_plaq_cur = e_plaq_new; e_pin_cur = e_pin_new; mh_acc++;
            }
        }
        U[u] = cur;
    }
    if (acc_kp_out) *acc_kp_out = (kp_tot > 0) ? ((double)kp_acc / (double)kp_tot) : 1.0;
    if (acc_mh_out) *acc_mh_out = (mh_tot > 0) ? ((double)mh_acc / (double)mh_tot) : 1.0;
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

static void sweep_u1_vil_U_given_V1(const lat_t *lat0, const str2_t *m1,
                                    double *U, const double *V1, double b_vil, double k1,
                                    double eps, int n_mh, rng_t *rng,
                                    double *acc_vm_out, double *acc_mh_out) {
    long vm_acc = 0, vm_tot = 0, mh_acc = 0, mh_tot = 0;
    for (int p = 0; p < 2; p++)
    for (int mu = 0; mu < 4; mu++)
    for (int x = 0; x < lat0->V; x++) {
        if (lat0->par[x] != p) continue;
        int u = 4 * x + mu;
        int xpm = lat0->up[4*x + mu];
        double alpha_p[6];
        double Hc = 0.0, Hs = 0.0;
        int k = 0;
        for (int nu = 0; nu < 4; nu++) {
            if (nu == mu) continue;
            int xpn = lat0->up[4*x + nu];
            double af = U[4*xpm + nu] - U[4*xpn + mu] - U[4*x + nu];
            alpha_p[k++] = af; Hc += cos(af); Hs -= sin(af);
            int xmn = lat0->dn[4*x + nu];
            int xpmmn = lat0->dn[4*xpm + nu];
            double ab = -U[4*xpmmn + nu] - U[4*xmn + mu] + U[4*xmn + nu];
            alpha_p[k++] = ab; Hc += cos(ab); Hs -= sin(ab);
        }
        double Hc_p = b_vil * Hc, Hs_p = b_vil * Hs;
        int e1 = m1->pin_e[u];
        int has_pin = (e1 >= 0 && k1 > 0.0);
        double target_ang = 0.0;
        if (has_pin) {
            target_ang = V1[e1] - U[m1->pin_partner[u]];
            Hc_p += k1 * cos(target_ang);
            Hs_p += k1 * sin(target_ang);
        }
        double kprop = sqrt(Hc_p*Hc_p + Hs_p*Hs_p);
        double phi0 = (kprop > 1e-14) ? atan2(Hs_p, Hc_p) : 0.0;

        double cur = U[u];
        double e_plaq_cur = 0.0;
        if (b_vil > 1e-12) {
            for (int i = 0; i < 6; i++) e_plaq_cur += vil_logw_u1(b_vil, cur + alpha_p[i]);
        }
        double e_pin_cur = has_pin ? (k1 * cos(cur - target_ang)) : 0.0;

        {
            double prop = wrap_pi(phi0 + sample_vonmises(rng, kprop));
            double e_plaq_new = 0.0;
            if (b_vil > 1e-12) {
                for (int i = 0; i < 6; i++) e_plaq_new += vil_logw_u1(b_vil, prop + alpha_p[i]);
            }
            double e_pin_new = has_pin ? (k1 * cos(prop - target_ang)) : 0.0;
            double dProp_plaq = b_vil * ((Hc * cos(prop) + Hs * sin(prop)) - (Hc * cos(cur) + Hs * sin(cur)));
            double dMH = (e_plaq_new - e_plaq_cur) - dProp_plaq;
            vm_tot++;
            if (dMH >= 0.0 || rng_u01(rng) < exp(dMH)) {
                cur = prop; e_plaq_cur = e_plaq_new; e_pin_cur = e_pin_new; vm_acc++;
            }
        }

        for (int h = 0; h < n_mh; h++) {
            double prop = wrap_pi(cur + eps * (2.0 * rng_u01(rng) - 1.0));
            double e_plaq_new = 0.0;
            if (b_vil > 1e-12) {
                for (int i = 0; i < 6; i++) e_plaq_new += vil_logw_u1(b_vil, prop + alpha_p[i]);
            }
            double e_pin_new = has_pin ? (k1 * cos(prop - target_ang)) : 0.0;
            double dS = (e_plaq_new + e_pin_new) - (e_plaq_cur + e_pin_cur);
            mh_tot++;
            if (dS >= 0.0 || rng_u01(rng) < exp(dS)) {
                cur = prop; e_plaq_cur = e_plaq_new; e_pin_cur = e_pin_new; mh_acc++;
            }
        }
        U[u] = cur;
    }
    if (acc_vm_out) *acc_vm_out = (vm_tot > 0) ? ((double)vm_acc / (double)vm_tot) : 1.0;
    if (acc_mh_out) *acc_mh_out = (mh_tot > 0) ? ((double)mh_acc / (double)mh_tot) : 1.0;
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

/* ======================= Exported 2-Step HK/Villain Iterated str2 -> str2 Runner ======================= */
void run_iter_hk_str2_ward_chain(
    int group_id,      /* 0 = SU(2) HK+VMF, 2 = U(1) Villain+VMF */
    int L2,            /* coarsest side (3 -> L1=6, L0=12) */
    int bg_mode,       /* 0 = V_2=I, 1 = V_2=V_flip */
    double b_hk,
    double kappa1,
    double kappa2,
    int n_therm,
    int n_meas,
    int n_skip,
    uint64_t seed,
    double *out_diag,  /* length 7: [h_2, mdot_2, <P_U>, <P_V1>, <V1.B1>, acc_global, acc_mh] */
    double *out_A_row  /* length 4 * L2^4 */
) {
    int L1 = 2 * L2, L0 = 4 * L2;
    lat_t lat0, lat1, lat2;
    lat_init(&lat0, L0); lat_init(&lat1, L1); lat_init(&lat2, L2);
    str2_t m1, m2;
    build_str2(&lat0, &lat1, &m1);
    build_str2(&lat1, &lat2, &m2);

    int N0 = m1.Nf, N1 = m1.Nc, N2 = m2.Nc, V2 = lat2.V;
    int d = (group_id == 0) ? 3 : 1;

    hk_table_t hk;
    if (group_id == 0) hk_init(&hk, b_hk);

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
    } else {
        U_u1 = (double *)calloc((size_t)N0, sizeof(double));
        V1_u1 = (double *)calloc((size_t)N1, sizeof(double));
        if (bg_mode == 1) {
            int e1_0 = m2.ce_links[0];
            V1_u1[e1_0] = M_PI;
            U_u1[m1.ce_links[2*e1_0]] = M_PI;
        }
    }

    double eps = fmin(2.2, fmax(0.08, 0.9 / sqrt(1.0 + b_hk)));
    for (int t = 0; t < n_therm; t++) {
        double ag = 0.0, am = 0.0;
        if (group_id == 0) {
            sweep_su2_hk_U_given_V1(&lat0, &m1, &hk, U_su2, V1_su2, b_hk, kappa1, eps, 2, &rng, &ag, &am);
            sweep_su2_V1_given_U_V2(&lat1, &m1, &m2, U_su2, V1_su2, V2_sgn, kappa1, kappa2, 0, &rng);
            sweep_su2_V1_given_U_V2(&lat1, &m1, &m2, U_su2, V1_su2, V2_sgn, kappa1, kappa2, 1, &rng);
        } else {
            sweep_u1_vil_U_given_V1(&lat0, &m1, U_u1, V1_u1, b_hk, kappa1, eps, 2, &rng, &ag, &am);
            sweep_u1_V1_given_U_V2(&lat1, &m1, &m2, U_u1, V1_u1, V2_sgn, kappa1, kappa2, 0, &rng);
            sweep_u1_V1_given_U_V2(&lat1, &m1, &m2, U_u1, V1_u1, V2_sgn, kappa1, kappa2, 1, &rng);
        }
        if (t < n_therm / 2) {
            if (am > 0.55) eps = fmin(M_PI, eps * 1.12);
            else if (am < 0.35) eps = fmax(0.02, eps * 0.88);
        }
    }

    double *b_dot = (double *)malloc((size_t)N2 * sizeof(double));
    double *b_t = (double *)malloc((size_t)N2 * (size_t)d * sizeof(double));
    memset(out_A_row, 0, (size_t)N2 * sizeof(double));
    double sum_dot = 0.0, sum_t2 = 0.0, sum_p0 = 0.0, sum_p1 = 0.0, sum_al1 = 0.0, sum_ag = 0.0, sum_am = 0.0;
    int diag_cnt = 0;

    for (int m = 0; m < n_meas; m++) {
        for (int sk = 0; sk < n_skip; sk++) {
            double ag = 0.0, am = 0.0;
            if (group_id == 0) {
                sweep_su2_hk_U_given_V1(&lat0, &m1, &hk, U_su2, V1_su2, b_hk, kappa1, eps, 2, &rng, &ag, &am);
                sweep_su2_V1_given_U_V2(&lat1, &m1, &m2, U_su2, V1_su2, V2_sgn, kappa1, kappa2, 0, &rng);
                sweep_su2_V1_given_U_V2(&lat1, &m1, &m2, U_su2, V1_su2, V2_sgn, kappa1, kappa2, 1, &rng);
            } else {
                sweep_u1_vil_U_given_V1(&lat0, &m1, U_u1, V1_u1, b_hk, kappa1, eps, 2, &rng, &ag, &am);
                sweep_u1_V1_given_U_V2(&lat1, &m1, &m2, U_u1, V1_u1, V2_sgn, kappa1, kappa2, 0, &rng);
                sweep_u1_V1_given_U_V2(&lat1, &m1, &m2, U_u1, V1_u1, V2_sgn, kappa1, kappa2, 1, &rng);
            }
            sum_ag += ag; sum_am += am;
        }

        for (int e2 = 0; e2 < N2; e2++) {
            int l0 = m2.ce_links[2*e2 + 0], l1 = m2.ce_links[2*e2 + 1];
            double sg = V2_sgn[e2];
            if (group_id == 0) {
                su2_t B = su2_mul(V1_su2[l0], V1_su2[l1]);
                b_dot[e2] = sg * B.a0;
                b_t[3*e2 + 0] = sg * B.a1;
                b_t[3*e2 + 1] = sg * B.a2;
                b_t[3*e2 + 2] = sg * B.a3;
            } else {
                double ang = V1_u1[l0] + V1_u1[l1];
                b_dot[e2] = sg * cos(ang);
                b_t[e2] = sg * sin(ang);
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
            double p0 = 0.0, p1 = 0.0, al1 = 0.0;
            for (int x = 0; x < lat0.V; x++)
            for (int mu = 0; mu < 4; mu++)
            for (int nu = mu + 1; nu < 4; nu++) {
                int xpm = lat0.up[4*x + mu], xpn = lat0.up[4*x + nu];
                if (group_id == 0) {
                    su2_t P = su2_mul_dag(su2_mul_dag(su2_mul(U_su2[4*x+mu], U_su2[4*xpm+nu]),
                                                      U_su2[4*xpn+mu]), U_su2[4*x+nu]);
                    p0 += P.a0;
                } else {
                    p0 += cos(U_u1[4*x+mu] + U_u1[4*xpm+nu] - U_u1[4*xpn+mu] - U_u1[4*x+nu]);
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
                } else {
                    p1 += cos(V1_u1[4*x+mu] + V1_u1[4*xpm+nu] - V1_u1[4*xpn+mu] - V1_u1[4*x+nu]);
                }
            }
            for (int e1 = 0; e1 < N1; e1++) {
                int u0 = m1.ce_links[2*e1 + 0], u1 = m1.ce_links[2*e1 + 1];
                if (group_id == 0) al1 += su2_dot(V1_su2[e1], su2_mul(U_su2[u0], U_su2[u1]));
                else               al1 += cos(V1_u1[e1] - (U_u1[u0] + U_u1[u1]));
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
    out_diag[5] = sum_ag / (double)(n_meas * n_skip);
    out_diag[6] = sum_am / (double)(n_meas * n_skip);

    free(b_dot); free(b_t);
    if (shift_tab) free(shift_tab);
    free(V2_sgn);
    if (U_su2) { free(U_su2); free(V1_su2); }
    if (U_u1)  { free(U_u1);  free(V1_u1);  }
    free_str2(&m1); free_str2(&m2);
    lat_free(&lat0); lat_free(&lat1); lat_free(&lat2);
}
