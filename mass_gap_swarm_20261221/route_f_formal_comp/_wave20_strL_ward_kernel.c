/*
 * _wave20_strL_ward_kernel.c
 *
 * Wave 20 Experiment 1: General str(L_b) (L_b = 2, 4, 8) Zero-Mean + Held-Out Sign
 * Score-Ward Kernel on L_f^4 -> L_c^4 (L_f = L_b * L_c) for 4D SU(2), U(1), and O(2).
 *
 * Follows OpenAI WILSON_SCORE_WARD.md §§6-8 verbatim:
 *   - Exact heatbath + overrelaxation on pinned fine measure U | V (kappa = alpha * b0)
 *   - Central backgrounds bg_mode = 0 (V = I) and bg_mode = 1 (V = V_flip: V_{0,0} = -I, rest +I)
 *   - EXACT ZERO MEAN (E[B_e^\perp | V] == 0 identically by global conjugation / charge conjugation!)
 *   - At V = I: averages signed scalar Hessian entries A_{(X,0), (X+dX, nu)} over ALL L_c^4
 *     coarse translations X (and diagonal h(I) over ALL 4 * L_c^4 coarse links!), giving
 *     ultra-low-variance per-chain signed rows for held-out train/test sign functionals!
 *   - At V = V_flip: measures exact flipped-link diagonal h_Flip = -a_Flip and full signed row
 *     A_{0, f}(V_flip) for all f = 0..Nc-1!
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
    uint64_t x = seed ^ 0x3c6ef372fe94f82bULL;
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

/* ======================= Group Algebra ======================= */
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
static inline su2_t su2_sub(su2_t a, su2_t b) { return (su2_t){a.a0-b.a0, a.a1-b.a1, a.a2-b.a2, a.a3-b.a3}; }
static inline su2_t su2_scale(su2_t a, double c) { return (su2_t){c*a.a0, c*a.a1, c*a.a2, c*a.a3}; }
static inline double su2_dot(su2_t a, su2_t b) { return a.a0*b.a0 + a.a1*b.a1 + a.a2*b.a2 + a.a3*b.a3; }
static inline double su2_norm(su2_t a) { return sqrt(su2_dot(a, a)); }

static inline o2_t o2_mul(o2_t a, o2_t b) {
    return (o2_t){ a.s ^ b.s, wrap_pi((b.s ? -a.th : a.th) + b.th) };
}
static inline o2_t o2_inv(o2_t a) { return (o2_t){ a.s, a.s ? a.th : -a.th }; }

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

/* ======================= Periodic 4D Lattice & str(L_b) Map ======================= */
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
    int Lb, Nc, Nf;
    int *pin_e;      /* length Nf: coarse link e or -1 */
    int *pin_pos;    /* length Nf: 0..Lb-1 or -1 */
    int *ce_links;   /* length Nc * Lb: fine link indices along coarse link e */
} strL_map_t;

static void build_strL_map(const lat_t *flat, const lat_t *clat, int Lb, strL_map_t *m) {
    m->Lb = Lb;
    m->Nf = 4 * flat->V;
    m->Nc = 4 * clat->V;
    m->pin_e = (int *)malloc((size_t)m->Nf * sizeof(int));
    m->pin_pos = (int *)malloc((size_t)m->Nf * sizeof(int));
    m->ce_links = (int *)malloc((size_t)m->Nc * (size_t)Lb * sizeof(int));
    for (int u = 0; u < m->Nf; u++) { m->pin_e[u] = -1; m->pin_pos[u] = -1; }
    for (int X = 0; X < clat->V; X++) {
        int fx0 = Lb * clat->coords[4*X + 0];
        int fx1 = Lb * clat->coords[4*X + 1];
        int fx2 = Lb * clat->coords[4*X + 2];
        int fx3 = Lb * clat->coords[4*X + 3];
        int x_start = l_idx(flat->L, fx0, fx1, fx2, fx3);
        for (int mu = 0; mu < 4; mu++) {
            int e = 4 * X + mu;
            int cur = x_start;
            for (int k = 0; k < Lb; k++) {
                int u = 4 * cur + mu;
                m->ce_links[e * Lb + k] = u;
                m->pin_e[u] = e;
                m->pin_pos[u] = k;
                cur = flat->up[4 * cur + mu];
            }
        }
    }
}

static void free_strL_map(strL_map_t *m) {
    free(m->pin_e); free(m->pin_pos); free(m->ce_links);
}

/* ======================= Wilson Staples & Exact Heatbath/OR Sweeps ======================= */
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
        o2_t Ws[2] = {Wf, Wb};
        for (int k = 0; k < 2; k++) {
            if (Ws[k].s == 0) { H[0] += cos(Ws[k].th); H[1] -= sin(Ws[k].th); }
            else              { H[2] += cos(Ws[k].th); H[3] += sin(Ws[k].th); }
        }
    }
}

static void sweep_su2_strL(const lat_t *flat, const strL_map_t *sm,
                           su2_t *U, const double *V_sgn, double b0, double kappa,
                           int do_or, rng_t *rng) {
    /* Central background V_e = V_sgn[e] * I (+1 or -1)!
       Pin term: kappa * V_sgn[e] * <I, L * U_u * R> = kappa * V_sgn[e] * <L^dag * R^dag, U_u>! */
    int Lb = sm->Lb;
    for (int p = 0; p < 2; p++)
    for (int mu = 0; mu < 4; mu++)
    for (int x = 0; x < flat->V; x++) {
        if (flat->par[x] != p) continue;
        int u = 4 * x + mu;
        su2_t H = su2_scale(su2_plaq_staple(flat, U, x, mu), b0);
        int e = sm->pin_e[u];
        if (e >= 0 && kappa > 0.0) {
            int pos = sm->pin_pos[u];
            const int *el = sm->ce_links + e * Lb;
            su2_t L = {1.0, 0.0, 0.0, 0.0};
            for (int k = 0; k < pos; k++) L = su2_mul(L, U[el[k]]);
            su2_t R = {1.0, 0.0, 0.0, 0.0};
            for (int k = pos + 1; k < Lb; k++) R = su2_mul(R, U[el[k]]);
            su2_t pin_st = su2_dag(su2_mul(R, L)); /* (R L)^dag = L^dag R^dag! Check: <I, L U R> = <I, (R L) U>?
                                                      Re(L U R) = Re(U (R L)) = <U, (R L)^dag>! EXACT! */
            H = su2_add(H, su2_scale(pin_st, kappa * V_sgn[e]));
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
            if (nrm > 1e-12) U[u] = su2_mul(X, su2_scale(H, 1.0 / nrm));
            else U[u] = X;
        }
    }
}

static void sweep_u1_strL(const lat_t *flat, const strL_map_t *sm,
                          double *th, const double *V_sgn, double b0, double kappa,
                          int do_or, rng_t *rng) {
    int Lb = sm->Lb;
    for (int p = 0; p < 2; p++)
    for (int mu = 0; mu < 4; mu++)
    for (int x = 0; x < flat->V; x++) {
        if (flat->par[x] != p) continue;
        int u = 4 * x + mu;
        double Hc, Hs;
        u1_plaq_staple(flat, th, x, mu, &Hc, &Hs);
        Hc *= b0; Hs *= b0;
        int e = sm->pin_e[u];
        if (e >= 0 && kappa > 0.0) {
            int pos = sm->pin_pos[u];
            const int *el = sm->ce_links + e * Lb;
            double rest = 0.0;
            for (int k = 0; k < Lb; k++) if (k != pos) rest += th[el[k]];
            /* kappa * V_sgn[e] * cos(th_u + rest) = kappa * V_sgn[e] * (cos(rest) cos th_u - sin(rest) sin th_u) */
            double kv = kappa * V_sgn[e];
            Hc += kv * cos(rest);
            Hs -= kv * sin(rest);
        }
        double kap = sqrt(Hc*Hc + Hs*Hs);
        double phi0 = (kap > 1e-14) ? atan2(Hs, Hc) : 0.0;
        if (do_or) {
            if (kap > 1e-14) th[u] = wrap_pi(2.0 * phi0 - th[u]);
        } else {
            th[u] = wrap_pi(phi0 + sample_vonmises(rng, kap));
        }
    }
}

static void sweep_o2_strL(const lat_t *flat, const strL_map_t *sm,
                          o2_t *U, const double *V_sgn, double b0, double kappa,
                          rng_t *rng) {
    int Lb = sm->Lb;
    for (int p = 0; p < 2; p++)
    for (int mu = 0; mu < 4; mu++)
    for (int x = 0; x < flat->V; x++) {
        if (flat->par[x] != p) continue;
        int u = 4 * x + mu;
        double H[4];
        o2_plaq_staple(flat, U, x, mu, H);
        for (int k = 0; k < 4; k++) H[k] *= b0;
        int e = sm->pin_e[u];
        if (e >= 0 && kappa > 0.0) {
            int pos = sm->pin_pos[u];
            const int *el = sm->ce_links + e * Lb;
            o2_t L = {0, 0.0};
            for (int k = 0; k < pos; k++) L = o2_mul(L, U[el[k]]);
            o2_t R = {0, 0.0};
            for (int k = pos + 1; k < Lb; k++) R = o2_mul(R, U[el[k]]);
            /* Re(V_e^{-1} L U_u R) = V_sgn[e] * Re(U_u (R L)) */
            o2_t W = o2_mul(R, L);
            double kv = kappa * V_sgn[e];
            if (W.s == 0) { H[0] += kv * cos(W.th); H[1] -= kv * sin(W.th); }
            else          { H[2] += kv * cos(W.th); H[3] += kv * sin(W.th); }
        }
        U[u] = o2_sample_from_vec(rng, H);
    }
}

/* ======================= Exported Single-Chain Runner (Zero-Mean + Translation-Averaged) ======================= */
/*
 * Outputs:
 *   out_diag[2]:
 *     If bg_mode == 0 (V = I):
 *       out_diag[0] = h(I)   (averaged over ALL 4 * Lc^4 coarse links!)
 *       out_diag[1] = E[<I, B_e>] (averaged over ALL 4 * Lc^4 coarse links!)
 *     If bg_mode == 1 (V = V_flip, V_{0,0} = -I, rest +I):
 *       out_diag[0] = h_Flip = -a_Flip (at flipped link e_0 = 0!)
 *       out_diag[1] = E[<-I, B_0>]
 *   out_A_row[Nc]:
 *     Signed scalar action Hessian row A_{0, f} = -(kappa^2 / d) * E[B_0^\perp . B_f^\perp]
 *     (for f = 0, stores -(kappa^2/d) * E[|B_0^\perp|^2] so h = kappa * dot + out_A_row[0]!).
 *     When bg_mode == 0 (V = I), averaged over ALL Lc^4 coarse translations X of reference
 *     direction mu = 0 -> relative offset (dX, nu) mapped to index f = 4 * dX_idx + nu!
 *     When bg_mode == 1 (V = V_flip), exact row for the single flipped link e_0 = 0!
 */
void run_strL_ward_chain(
    int group_id,      /* 0 = SU(2), 1 = O(2), 2 = U(1) */
    int Lc,            /* coarse side: 2, 3, or 4 */
    int Lb,            /* blocking length: 2, 4, or 8 */
    int bg_mode,       /* 0 = V=I, 1 = V_flip */
    double b0,
    double alpha,
    int n_therm,
    int n_meas,
    int n_skip,
    uint64_t seed,
    double *out_diag,  /* length 2 */
    double *out_A_row  /* length 4 * Lc^4 */
) {
    int Lf = Lc * Lb;
    lat_t flat, clat;
    lat_init(&flat, Lf);
    lat_init(&clat, Lc);
    strL_map_t sm;
    build_strL_map(&flat, &clat, Lb, &sm);

    int Nf = sm.Nf;
    int Nc = sm.Nc;
    int Vc = clat.V;
    int d = (group_id == 0) ? 3 : 1;
    double kappa = alpha * b0;

    double *V_sgn = (double *)malloc((size_t)Nc * sizeof(double));
    for (int e = 0; e < Nc; e++) V_sgn[e] = 1.0;
    if (bg_mode == 1) V_sgn[0] = -1.0;

    /* Precompute coarse relative shift table shift_tab[X * Vc + dX] = X + dX (mod Lc) */
    int *shift_tab = NULL;
    if (bg_mode == 0) {
        shift_tab = (int *)malloc((size_t)Vc * (size_t)Vc * sizeof(int));
        for (int X = 0; X < Vc; X++) {
            int x0 = clat.coords[4*X+0], x1 = clat.coords[4*X+1],
                x2 = clat.coords[4*X+2], x3 = clat.coords[4*X+3];
            for (int dX = 0; dX < Vc; dX++) {
                int y0 = (x0 + clat.coords[4*dX+0]) % Lc;
                int y1 = (x1 + clat.coords[4*dX+1]) % Lc;
                int y2 = (x2 + clat.coords[4*dX+2]) % Lc;
                int y3 = (x3 + clat.coords[4*dX+3]) % Lc;
                shift_tab[X * Vc + dX] = l_idx(Lc, y0, y1, y2, y3);
            }
        }
    }

    rng_t rng;
    rng_init(&rng, seed);

    su2_t *U_su2 = NULL;
    double *U_u1 = NULL;
    o2_t *U_o2 = NULL;
    if (group_id == 0) {
        U_su2 = (su2_t *)malloc((size_t)Nf * sizeof(su2_t));
        for (int u = 0; u < Nf; u++) U_su2[u] = (su2_t){1.0, 0.0, 0.0, 0.0};
        if (bg_mode == 1) U_su2[sm.ce_links[0]] = (su2_t){-1.0, 0.0, 0.0, 0.0};
    } else if (group_id == 2) {
        U_u1 = (double *)calloc((size_t)Nf, sizeof(double));
        if (bg_mode == 1) U_u1[sm.ce_links[0]] = M_PI;
    } else {
        U_o2 = (o2_t *)malloc((size_t)Nf * sizeof(o2_t));
        for (int u = 0; u < Nf; u++) U_o2[u] = (o2_t){0, 0.0};
        if (bg_mode == 1) U_o2[sm.ce_links[0]] = (o2_t){0, M_PI};
    }

    for (int t = 0; t < n_therm; t++) {
        if (group_id == 0) {
            sweep_su2_strL(&flat, &sm, U_su2, V_sgn, b0, kappa, 0, &rng);
            sweep_su2_strL(&flat, &sm, U_su2, V_sgn, b0, kappa, 1, &rng);
        } else if (group_id == 2) {
            sweep_u1_strL(&flat, &sm, U_u1, V_sgn, b0, kappa, 0, &rng);
            sweep_u1_strL(&flat, &sm, U_u1, V_sgn, b0, kappa, 1, &rng);
        } else {
            sweep_o2_strL(&flat, &sm, U_o2, V_sgn, b0, kappa, &rng);
        }
    }

    double *b_dot = (double *)malloc((size_t)Nc * sizeof(double));
    double *b_t = (double *)malloc((size_t)Nc * (size_t)d * sizeof(double));
    memset(out_A_row, 0, (size_t)Nc * sizeof(double));
    double sum_dot = 0.0, sum_t2 = 0.0;

    for (int m = 0; m < n_meas; m++) {
        for (int sk = 0; sk < n_skip; sk++) {
            if (group_id == 0) {
                sweep_su2_strL(&flat, &sm, U_su2, V_sgn, b0, kappa, 0, &rng);
                sweep_su2_strL(&flat, &sm, U_su2, V_sgn, b0, kappa, 1, &rng);
            } else if (group_id == 2) {
                sweep_u1_strL(&flat, &sm, U_u1, V_sgn, b0, kappa, 0, &rng);
                sweep_u1_strL(&flat, &sm, U_u1, V_sgn, b0, kappa, 1, &rng);
            } else {
                sweep_o2_strL(&flat, &sm, U_o2, V_sgn, b0, kappa, &rng);
            }
        }

        /* Compute B_e(U) and exact tangent B_e^\perp = (V_e^\dag B_e)_tang */
        for (int e = 0; e < Nc; e++) {
            const int *el = sm.ce_links + e * Lb;
            double sg = V_sgn[e];
            if (group_id == 0) {
                su2_t B = U_su2[el[0]];
                for (int k = 1; k < Lb; k++) B = su2_mul(B, U_su2[el[k]]);
                b_dot[e] = sg * B.a0;
                b_t[3*e + 0] = sg * B.a1;
                b_t[3*e + 1] = sg * B.a2;
                b_t[3*e + 2] = sg * B.a3;
            } else if (group_id == 2) {
                double ang = 0.0;
                for (int k = 0; k < Lb; k++) ang += U_u1[el[k]];
                b_dot[e] = sg * cos(ang);
                b_t[e] = sg * sin(ang);
            } else {
                o2_t B = U_o2[el[0]];
                for (int k = 1; k < Lb; k++) B = o2_mul(B, U_o2[el[k]]);
                if (B.s == 0) {
                    b_dot[e] = sg * cos(B.th);
                    b_t[e] = sg * sin(B.th);
                } else {
                    b_dot[e] = 0.0;
                    b_t[e] = 0.0;
                }
            }
        }

        if (bg_mode == 0) {
            /* Average diagonal over ALL Nc links; average off-diagonal row over ALL Vc translations! */
            for (int e = 0; e < Nc; e++) {
                sum_dot += b_dot[e];
                for (int a = 0; a < d; a++) {
                    double v = b_t[e * d + a];
                    sum_t2 += v * v;
                }
            }
            for (int X = 0; X < Vc; X++) {
                int e = 4 * X + 0;
                const int *sh = shift_tab + X * Vc;
                if (d == 3) {
                    double t0 = b_t[3*e + 0], t1 = b_t[3*e + 1], t2 = b_t[3*e + 2];
                    for (int dX = 0; dX < Vc; dX++) {
                        int Y = sh[dX];
                        for (int nu = 0; nu < 4; nu++) {
                            int f = 4 * Y + nu;
                            out_A_row[4 * dX + nu] += t0 * b_t[3*f + 0] + t1 * b_t[3*f + 1] + t2 * b_t[3*f + 2];
                        }
                    }
                } else {
                    double t0 = b_t[e];
                    for (int dX = 0; dX < Vc; dX++) {
                        int Y = sh[dX];
                        for (int nu = 0; nu < 4; nu++) {
                            int f = 4 * Y + nu;
                            out_A_row[4 * dX + nu] += t0 * b_t[f];
                        }
                    }
                }
            }
        } else {
            /* Single flipped link e = 0 */
            sum_dot += b_dot[0];
            for (int a = 0; a < d; a++) {
                double v = b_t[a];
                sum_t2 += v * v;
            }
            if (d == 3) {
                double t0 = b_t[0], t1 = b_t[1], t2 = b_t[2];
                for (int f = 0; f < Nc; f++) {
                    out_A_row[f] += t0 * b_t[3*f + 0] + t1 * b_t[3*f + 1] + t2 * b_t[3*f + 2];
                }
            } else {
                double t0 = b_t[0];
                for (int f = 0; f < Nc; f++) out_A_row[f] += t0 * b_t[f];
            }
        }
    }

    double k2_over_d = (kappa * kappa) / (double)d;
    if (bg_mode == 0) {
        double inv_all = 1.0 / ((double)n_meas * (double)Nc);
        double mdot = sum_dot * inv_all;
        double mt2 = sum_t2 * inv_all / (double)d;
        out_diag[0] = kappa * mdot - kappa * kappa * mt2;
        out_diag[1] = mdot;
        double scale_row = -k2_over_d / ((double)n_meas * (double)Vc);
        for (int f = 0; f < Nc; f++) out_A_row[f] *= scale_row;
    } else {
        double invM = 1.0 / (double)n_meas;
        double mdot = sum_dot * invM;
        double mt2 = sum_t2 * invM / (double)d;
        out_diag[0] = kappa * mdot - kappa * kappa * mt2; /* h_Flip = -a_Flip! */
        out_diag[1] = mdot;
        double scale_row = -k2_over_d * invM;
        for (int f = 0; f < Nc; f++) out_A_row[f] *= scale_row;
    }

    free(b_dot); free(b_t);
    if (shift_tab) free(shift_tab);
    free(V_sgn);
    if (U_su2) free(U_su2);
    if (U_u1) free(U_u1);
    if (U_o2) free(U_o2);
    free_strL_map(&sm);
    lat_free(&flat);
    lat_free(&clat);
}
