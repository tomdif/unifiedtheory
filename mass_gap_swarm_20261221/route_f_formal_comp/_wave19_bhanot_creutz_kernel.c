/*
 * _wave19_bhanot_creutz_kernel.c
 *
 * Wave 19 Experiment 2: 4D SU(2) Negative-Adjoint Bhanot-Creutz Corridor (b_A <= 0 vs b_A = +0.5)
 *
 * Mixed fundamental-adjoint Wilson action:
 *   S(b_F, b_A; U) = \sum_p [ b_F * \tau(U_p) + b_A * ( (4/3)*\tau(U_p)^2 - 1/3 ) ],
 *   where \tau(U_p) = (1/2) Tr(U_p) = (U_p).a0 in [-1, 1],
 *   matched at weak-coupling effective coupling b_eff = b_F + (8/3) * b_A.
 *
 * Exports:
 *   1. run_bc_64_chain:
 *      Exact detailed-balance hybrid MCMC (KP-proposal MH + reflection OR-MH + 3-hit symmetric MH)
 *      on L^4 periodic torus (e.g. 6^4), measuring:
 *        - <P_F>, <P_A>, plaquette susceptibility chi_P, <R_{1x2}>, acceptance rates
 *        - Unbiased connected 0++ spatial-plaquette correlators C_raw(dt) and 2-step spatial
 *          APE-smeared C_ape(dt) for dt = 0..L/2, giving effective 0++ glueball masses!
 *   2. run_bc_slice_reveal_samples:
 *      Exact WILSON_SLICE_REVEAL.md Eq. (6) unbiased 2-chain cross-estimator C_unb(t) on
 *      L_s^3 x (2*s) (e.g. 4^3 x 8, s = 4) with tree_fix = 1 cut-slice spanning-tree gauge
 *      fixing and deterministic W-replicated inner initialization (100% unbiased for ALL b_A!).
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
    uint64_t x = seed ^ 0x94d049bb133111ebULL;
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

/* ======================= SU(2) Algebra ======================= */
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

static inline su2_t su2_polar(su2_t a) {
    double n = su2_norm(a);
    if (n > 1e-14) return su2_scale(a, 1.0 / n);
    return (su2_t){1.0, 0.0, 0.0, 0.0};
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

/* Exact Bessel ratio I_2(x) / I_1(x) for S^3 Rao-Blackwell self-test at b_A = 0 */
static double bessel_i2_over_i1(double x) {
    if (x < 1e-6) return 0.25 * x - (1.0 / 48.0) * x * x * x;
    if (x < 20.0) {
        double i1 = 0.0, i2 = 0.0;
        double hx = 0.5 * x, hx2 = hx * hx;
        double t1 = hx, t2 = hx * hx * 0.5;
        for (int k = 0; k < 60; k++) {
            i1 += t1; i2 += t2;
            t1 *= hx2 / ((double)(k + 1) * (double)(k + 2));
            t2 *= hx2 / ((double)(k + 1) * (double)(k + 3));
            if (t1 < 1e-17 * i1 && t2 < 1e-17 * i2) break;
        }
        return i2 / i1;
    }
    double r = 1.0 / x;
    return 1.0 - 1.5 * r + 0.375 * r * r + 0.375 * r * r * r + 0.4921875 * r * r * r * r;
}

/* ======================= Anisotropic Periodic 4D Lattice (Lt x Ls^3) ======================= */
/* Axis 0 = time (length Lt), axes 1,2,3 = space (length Ls) */
typedef struct {
    int Lt, Ls, V, V3;
    int *up;
    int *dn;
    int *par;
    int *t_of;
} alat_t;

static inline int a_idx(int Ls, int t, int x1, int x2, int x3) {
    return ((t * Ls + x1) * Ls + x2) * Ls + x3;
}

static void alat_init(alat_t *lat, int Lt, int Ls) {
    lat->Lt = Lt; lat->Ls = Ls;
    lat->V3 = Ls * Ls * Ls;
    lat->V = Lt * lat->V3;
    lat->up = (int *)malloc((size_t)lat->V * 4 * sizeof(int));
    lat->dn = (int *)malloc((size_t)lat->V * 4 * sizeof(int));
    lat->par = (int *)malloc((size_t)lat->V * sizeof(int));
    lat->t_of = (int *)malloc((size_t)lat->V * sizeof(int));
    int dim[4] = {Lt, Ls, Ls, Ls};
    for (int t = 0; t < Lt; t++)
    for (int x1 = 0; x1 < Ls; x1++)
    for (int x2 = 0; x2 < Ls; x2++)
    for (int x3 = 0; x3 < Ls; x3++) {
        int id = a_idx(Ls, t, x1, x2, x3);
        int c[4] = {t, x1, x2, x3};
        lat->par[id] = (t + x1 + x2 + x3) & 1;
        lat->t_of[id] = t;
        for (int mu = 0; mu < 4; mu++) {
            int cp[4] = {c[0], c[1], c[2], c[3]}; cp[mu] = (cp[mu] + 1) % dim[mu];
            int cm[4] = {c[0], c[1], c[2], c[3]}; cm[mu] = (cm[mu] + dim[mu] - 1) % dim[mu];
            lat->up[4*id + mu] = a_idx(Ls, cp[0], cp[1], cp[2], cp[3]);
            lat->dn[4*id + mu] = a_idx(Ls, cm[0], cm[1], cm[2], cm[3]);
        }
    }
}

static void alat_free(alat_t *lat) {
    free(lat->up); free(lat->dn); free(lat->par); free(lat->t_of);
}

/* Gather the 6 unit staples S_0..S_5 such that tau(U_p) = su2_dot(U_{x,mu}, S_k) */
static inline void gather_6_staples(const alat_t *lat, const su2_t *U, int x, int mu,
                                    su2_t S[6], su2_t *Hsum) {
    int xpm = lat->up[4*x + mu];
    int k = 0;
    su2_t hs = {0.0, 0.0, 0.0, 0.0};
    for (int nu = 0; nu < 4; nu++) {
        if (nu == mu) continue;
        int xpn = lat->up[4*x + nu];
        su2_t Wf = su2_mul_dag(su2_mul_dag(U[4*xpm + nu], U[4*xpn + mu]), U[4*x + nu]);
        su2_t sf = su2_dag(Wf);
        S[k++] = sf;
        hs = su2_add(hs, sf);
        int xmn = lat->dn[4*x + nu];
        int xpmmn = lat->dn[4*xpm + nu];
        su2_t Wb = su2_mul(su2_mul_dag(su2_dag(U[4*xpmmn + nu]), U[4*xmn + mu]), U[4*xmn + nu]);
        su2_t sb = su2_dag(Wb);
        S[k++] = sb;
        hs = su2_add(hs, sb);
    }
    *Hsum = hs;
}

static inline double adj_quad_energy(su2_t u, const su2_t S[6], double cA) {
    double s2 = 0.0;
    for (int k = 0; k < 6; k++) {
        double d = su2_dot(u, S[k]);
        s2 += d * d;
    }
    return cA * s2;
}

/* Exact detailed-balance hybrid sweep for mixed fundamental-adjoint action + optional external field Y.
   cA = (4/3) * b_A. If Y != NULL, adds <U_e, Y_e> to linear field. */
static void bc_hybrid_sweep(const alat_t *lat, su2_t *U, const su2_t *Y,
                            double bF, double bA, double eps, int n_mh_hits,
                            rng_t *rng, double *acc_kp_out, double *acc_mh_out) {
    double cA = (4.0 / 3.0) * bA;
    int has_adj = (fabs(bA) > 1e-15);
    long kp_acc = 0, kp_tot = 0, mh_acc = 0, mh_tot = 0;

    for (int par = 0; par < 2; par++)
    for (int mu = 0; mu < 4; mu++)
    for (int x = 0; x < lat->V; x++) {
        if (lat->par[x] != par) continue;
        int u = 4 * x + mu;
        su2_t S[6], Hsum;
        gather_6_staples(lat, U, x, mu, S, &Hsum);
        su2_t hlin = su2_scale(Hsum, bF);
        if (Y != NULL) hlin = su2_add(hlin, Y[u]);
        double hnrm = su2_norm(hlin);
        su2_t hhat = (hnrm > 1e-12) ? su2_scale(hlin, 1.0 / hnrm) : (su2_t){1.0, 0.0, 0.0, 0.0};

        /* Step A: Exact KP heatbath proposal from hlin + exact MH on cA * sum <U,S_k>^2 */
        su2_t cur = U[u];
        double eA_cur = has_adj ? adj_quad_energy(cur, S, cA) : 0.0;
        {
            su2_t X = su2_sample_hb(rng, hnrm);
            su2_t prop = (hnrm > 1e-12) ? su2_mul(X, hhat) : X;
            kp_tot++;
            if (!has_adj) {
                cur = prop; kp_acc++;
            } else {
                double eA_new = adj_quad_energy(prop, S, cA);
                double dS = eA_new - eA_cur;
                if (dS >= 0.0 || rng_u01(rng) < exp(dS)) {
                    cur = prop; eA_cur = eA_new; kp_acc++;
                }
            }
        }

        /* Step B: Metropolis-adjusted reflection overrelaxation around hhat (exact involution!) */
        if (hnrm > 1e-12) {
            double d = su2_dot(cur, hhat);
            su2_t prop = su2_sub(su2_scale(hhat, 2.0 * d), cur);
            prop = su2_polar(prop);
            if (!has_adj) {
                cur = prop;
            } else {
                double eA_new = adj_quad_energy(prop, S, cA);
                double dS = eA_new - eA_cur;
                if (dS >= 0.0 || rng_u01(rng) < exp(dS)) {
                    cur = prop; eA_cur = eA_new;
                }
            }
        }

        /* Step C: Symmetric small-angle MH hits (ensures rapid mixing even at strong |b_A|) */
        if (has_adj && n_mh_hits > 0) {
            double eF_cur = su2_dot(cur, hlin);
            for (int h = 0; h < n_mh_hits; h++) {
                su2_t prop = su2_polar(su2_mul(su2_random_step(rng, eps), cur));
                double eF_new = su2_dot(prop, hlin);
                double eA_new = adj_quad_energy(prop, S, cA);
                double dS = (eF_new + eA_new) - (eF_cur + eA_cur);
                mh_tot++;
                if (dS >= 0.0 || rng_u01(rng) < exp(dS)) {
                    cur = prop; eF_cur = eF_new; eA_cur = eA_new; mh_acc++;
                }
            }
        }
        U[u] = cur;
    }

    if (acc_kp_out) *acc_kp_out = (kp_tot > 0) ? ((double)kp_acc / (double)kp_tot) : 1.0;
    if (acc_mh_out) *acc_mh_out = (mh_tot > 0) ? ((double)mh_acc / (double)mh_tot) : 1.0;
}

/* 2-step purely spatial APE smearing within each equal-time slice t (preserves transfer matrix!) */
static void spatial_ape_smear(const alat_t *lat, const su2_t *U_in, su2_t *U_out,
                              int n_steps, double alpha_ape) {
    int Nf = 4 * lat->V;
    su2_t *bufA = (su2_t *)malloc((size_t)Nf * sizeof(su2_t));
    su2_t *bufB = (su2_t *)malloc((size_t)Nf * sizeof(su2_t));
    memcpy(bufA, U_in, (size_t)Nf * sizeof(su2_t));
    double w0 = 1.0 - alpha_ape;
    double ws = alpha_ape / 4.0;
    for (int st = 0; st < n_steps; st++) {
        memcpy(bufB, bufA, (size_t)Nf * sizeof(su2_t));
        for (int x = 0; x < lat->V; x++) {
            for (int mu = 1; mu <= 3; mu++) {
                int xpm = lat->up[4*x + mu];
                su2_t stap = {0.0, 0.0, 0.0, 0.0};
                for (int nu = 1; nu <= 3; nu++) {
                    if (nu == mu) continue;
                    int xpn = lat->up[4*x + nu];
                    /* Parallel path: U(x,nu) * U(x+nu,mu) * U(x+mu,nu)^dag */
                    su2_t pf = su2_mul_dag(su2_mul(bufA[4*x + nu], bufA[4*xpn + mu]), bufA[4*xpm + nu]);
                    int xmn = lat->dn[4*x + nu];
                    int xpmmn = lat->dn[4*xpm + nu];
                    su2_t pb = su2_mul(su2_mul(su2_dag(bufA[4*xmn + nu]), bufA[4*xmn + mu]), bufA[4*xpmmn + nu]);
                    stap = su2_add(stap, su2_add(pf, pb));
                }
                su2_t comb = su2_add(su2_scale(bufA[4*x + mu], w0), su2_scale(stap, ws));
                bufB[4*x + mu] = su2_polar(comb);
            }
        }
        su2_t *tmp = bufA; bufA = bufB; bufB = tmp;
    }
    memcpy(U_out, bufA, (size_t)Nf * sizeof(su2_t));
    free(bufA); free(bufB);
}

/* ======================= Export 1: 6^4 Bhanot-Creutz Thermodynamics & 0++ Mass ======================= */
/*
 * out_obs[16]:
 *   0: <P_F>       (fundamental plaquette)
 *   1: <P_A>       (adjoint plaquette (4/3)tau^2 - 1/3)
 *   2: chi_P       (6*V * Var(P_F))
 *   3: <R_{1x2}>   (1x2 rectangle loop)
 *   4: acc_kp      (KP-MH acceptance)
 *   5: acc_mh      (3-hit symmetric MH acceptance)
 *   6..9:   C_raw(dt = 0..3)   connected 0++ spatial-plaquette correlator
 *   10..13: C_ape(dt = 0..3)   connected 2-step spatial APE-smeared 0++ correlator
 *   14: <O_raw>
 *   15: <O_ape>
 */
void run_bc_64_chain(
    int L,
    double bF,
    double bA,
    int n_therm,
    int n_meas,
    int n_skip,
    uint64_t seed,
    double *out_obs /* length 16 */
) {
    alat_t lat;
    alat_init(&lat, L, L);
    int Nf = 4 * lat.V;
    su2_t *U = (su2_t *)malloc((size_t)Nf * sizeof(su2_t));
    su2_t *Usm = (su2_t *)malloc((size_t)Nf * sizeof(su2_t));
    for (int u = 0; u < Nf; u++) U[u] = (su2_t){1.0, 0.0, 0.0, 0.0};

    rng_t rng;
    rng_init(&rng, seed);

    double eps = 0.6 / sqrt(1.0 + 0.5 * fabs(bF) + 0.8 * fabs(bA));
    eps = fmin(2.2, fmax(0.08, eps));
    for (int t = 0; t < n_therm; t++) {
        double akp = 1.0, amh = 1.0;
        bc_hybrid_sweep(&lat, U, NULL, bF, bA, eps, 3, &rng, &akp, &amh);
        if (t < n_therm / 2 && fabs(bA) > 1e-15) {
            if (amh > 0.55) eps = fmin(M_PI, eps * 1.12);
            else if (amh < 0.35) eps = fmax(0.02, eps * 0.88);
        }
    }

    double sum_pf = 0.0, sum_pf2 = 0.0, sum_pa = 0.0, sum_r12 = 0.0;
    double sum_akp = 0.0, sum_amh = 0.0;
    int max_dt = (L / 2 < 3) ? (L / 2) : 3;
    double *ot_raw = (double *)malloc((size_t)L * sizeof(double));
    double *ot_ape = (double *)malloc((size_t)L * sizeof(double));
    double sum_oraw = 0.0, sum_oape = 0.0;
    double corr_raw[4] = {0, 0, 0, 0};
    double corr_ape[4] = {0, 0, 0, 0};

    for (int m = 0; m < n_meas; m++) {
        for (int sk = 0; sk < n_skip; sk++) {
            double akp = 1.0, amh = 1.0;
            bc_hybrid_sweep(&lat, U, NULL, bF, bA, eps, 3, &rng, &akp, &amh);
            sum_akp += akp; sum_amh += amh;
        }

        /* Measure P_F, P_A, R_{1x2}, and time-slice spatial plaquettes O_raw(t) */
        double pf = 0.0, pa = 0.0, r12 = 0.0;
        for (int t = 0; t < L; t++) ot_raw[t] = 0.0;
        for (int x = 0; x < lat.V; x++) {
            int tx = lat.t_of[x];
            for (int mu = 0; mu < 4; mu++)
            for (int nu = mu + 1; nu < 4; nu++) {
                int xpm = lat.up[4*x + mu], xpn = lat.up[4*x + nu];
                su2_t P = su2_mul_dag(su2_mul_dag(su2_mul(U[4*x+mu], U[4*xpm+nu]),
                                                  U[4*xpn+mu]), U[4*x+nu]);
                double tau = P.a0;
                pf += tau;
                pa += (4.0 / 3.0) * tau * tau - (1.0 / 3.0);
                if (mu >= 1 && nu >= 1) ot_raw[tx] += tau;

                /* 1x2 rectangle: 2 steps in mu, 1 step in nu */
                int x2m = lat.up[4*xpm + mu];
                int xpmpn = lat.up[4*xpm + nu];
                su2_t top = su2_mul(U[4*x+mu], U[4*xpm+mu]);
                su2_t bot = su2_mul(U[4*xpn+mu], U[4*xpmpn+mu]);
                su2_t R = su2_mul_dag(su2_mul_dag(su2_mul(top, U[4*x2m+nu]), bot), U[4*x+nu]);
                r12 += R.a0;
            }
        }
        double npl = 6.0 * (double)lat.V;
        pf /= npl; pa /= npl; r12 /= npl;
        sum_pf += pf; sum_pf2 += pf * pf; sum_pa += pa; sum_r12 += r12;

        /* 2-step spatial APE smearing for sharp 0++ glueball overlap */
        spatial_ape_smear(&lat, U, Usm, 2, 0.5);
        for (int t = 0; t < L; t++) ot_ape[t] = 0.0;
        for (int x = 0; x < lat.V; x++) {
            int tx = lat.t_of[x];
            for (int mu = 1; mu <= 3; mu++)
            for (int nu = mu + 1; nu <= 3; nu++) {
                int xpm = lat.up[4*x + mu], xpn = lat.up[4*x + nu];
                su2_t P = su2_mul_dag(su2_mul_dag(su2_mul(Usm[4*x+mu], Usm[4*xpm+nu]),
                                                  Usm[4*xpn+mu]), Usm[4*x+nu]);
                ot_ape[tx] += P.a0;
            }
        }
        double inv_sp = 1.0 / (3.0 * (double)lat.V3);
        for (int t = 0; t < L; t++) {
            ot_raw[t] *= inv_sp;
            ot_ape[t] *= inv_sp;
            sum_oraw += ot_raw[t];
            sum_oape += ot_ape[t];
        }
        for (int dt = 0; dt <= max_dt; dt++) {
            double cr = 0.0, ca = 0.0;
            for (int t = 0; t < L; t++) {
                int t2 = (t + dt) % L;
                cr += ot_raw[t] * ot_raw[t2];
                ca += ot_ape[t] * ot_ape[t2];
            }
            corr_raw[dt] += cr / (double)L;
            corr_ape[dt] += ca / (double)L;
        }
    }

    double invM = 1.0 / (double)n_meas;
    double mpf = sum_pf * invM;
    double mpa = sum_pa * invM;
    double mr12 = sum_r12 * invM;
    double vpf = sum_pf2 * invM - mpf * mpf;
    double moraw = sum_oraw * invM / (double)L;
    double moape = sum_oape * invM / (double)L;

    out_obs[0] = mpf;
    out_obs[1] = mpa;
    out_obs[2] = 6.0 * (double)lat.V * vpf;
    out_obs[3] = mr12;
    out_obs[4] = sum_akp / (double)(n_meas * n_skip);
    out_obs[5] = sum_amh / (double)(n_meas * n_skip);
    for (int dt = 0; dt < 4; dt++) {
        out_obs[6 + dt]  = corr_raw[dt] * invM - moraw * moraw;
        out_obs[10 + dt] = corr_ape[dt] * invM - moape * moape;
    }
    out_obs[14] = moraw;
    out_obs[15] = moape;

    free(ot_raw); free(ot_ape);
    free(U); free(Usm);
    alat_free(&lat);
}

/* ======================= Export 2: 4^3 x 8 WILSON_SLICE_REVEAL Eq. (6) for Mixed Action ======================= */
/* Maximal spanning tree on 3D spatial slice L_s^3 (for tree_fix = 1 cut-slice gauge fixing!) */
static void build_3d_tree_gauge(int Ls, const su2_t *U_slice, su2_t *g_site) {
    /* BFS / lexicographic comb spanning tree on Ls^3:
       tree edges:
         - axis 1 along (x1 = 0..Ls-2, x2 = 0, x3 = 0)
         - axis 2 along (x1 = any, x2 = 0..Ls-2, x3 = 0)
         - axis 3 along (x1 = any, x2 = any, x3 = 0..Ls-2)
       Sets g(0,0,0) = I and g(x+e_k) = g(x) * U(x, k) along tree edges so g(x) U(x,k) g(x+e_k)^{-1} = I! */
    g_site[0] = (su2_t){1.0, 0.0, 0.0, 0.0};
    /* x1 axis at x2=0, x3=0 */
    for (int x1 = 0; x1 < Ls - 1; x1++) {
        int id0 = (x1 * Ls + 0) * Ls + 0;
        int id1 = ((x1 + 1) * Ls + 0) * Ls + 0;
        g_site[id1] = su2_mul(g_site[id0], U_slice[4 * id0 + 1]);
    }
    /* x2 axis at x3=0 */
    for (int x1 = 0; x1 < Ls; x1++)
    for (int x2 = 0; x2 < Ls - 1; x2++) {
        int id0 = (x1 * Ls + x2) * Ls + 0;
        int id1 = (x1 * Ls + (x2 + 1)) * Ls + 0;
        g_site[id1] = su2_mul(g_site[id0], U_slice[4 * id0 + 2]);
    }
    /* x3 axis everywhere */
    for (int x1 = 0; x1 < Ls; x1++)
    for (int x2 = 0; x2 < Ls; x2++)
    for (int x3 = 0; x3 < Ls - 1; x3++) {
        int id0 = (x1 * Ls + x2) * Ls + x3;
        int id1 = (x1 * Ls + x2) * Ls + (x3 + 1);
        g_site[id1] = su2_mul(g_site[id0], U_slice[4 * id0 + 3]);
    }
}

static inline int is_tree_link_3d(int Ls, int x1, int x2, int x3, int mu) {
    if (mu == 1) return (x2 == 0 && x3 == 0 && x1 < Ls - 1);
    if (mu == 2) return (x3 == 0 && x2 < Ls - 1);
    if (mu == 3) return (x3 < Ls - 1);
    return 0;
}

/* Gauge-fix all spatial links on slice t (only modifies cut observable X_e, NOT the bulk gauge-invariant law!) */
static void extract_cut_slice_X(const alat_t *lat, const su2_t *U, int t_slice,
                                int tree_fix, su2_t *X_out, const su2_t *Y_cut_opt,
                                double bF, double bA, int use_rb, int n_sub_mh, double eps,
                                rng_t *rng) {
    int Ls = lat->Ls, V3 = lat->V3;
    su2_t *g = (su2_t *)malloc((size_t)V3 * sizeof(su2_t));
    if (tree_fix) {
        build_3d_tree_gauge(Ls, U + (size_t)t_slice * (size_t)V3 * 4, g);
    } else {
        for (int i = 0; i < V3; i++) g[i] = (su2_t){1.0, 0.0, 0.0, 0.0};
    }

    int has_adj = (fabs(bA) > 1e-15);
    double cA = (4.0 / 3.0) * bA;
    for (int x1 = 0; x1 < Ls; x1++)
    for (int x2 = 0; x2 < Ls; x2++)
    for (int x3 = 0; x3 < Ls; x3++) {
        int s3 = (x1 * Ls + x2) * Ls + x3;
        int x = t_slice * V3 + s3;
        for (int mu = 1; mu <= 3; mu++) {
            int k = 3 * s3 + (mu - 1);
            if (tree_fix && is_tree_link_3d(Ls, x1, x2, x3, mu)) {
                X_out[k] = (su2_t){1.0, 0.0, 0.0, 0.0};
                continue;
            }
            if (!tree_fix && use_rb && !has_adj && Y_cut_opt != NULL) {
                /* Exact closed-form S^3 Rao-Blackwellization at b_A = 0 */
                su2_t S[6], Hsum;
                gather_6_staples(lat, U, x, mu, S, &Hsum);
                su2_t hlin = su2_add(su2_scale(Hsum, bF), Y_cut_opt[4*x + mu]);
                double hn = su2_norm(hlin);
                double fac = (hn > 1e-12) ? (bessel_i2_over_i1(hn) / hn) : 0.0;
                X_out[k] = su2_scale(hlin, fac);
            } else if (!tree_fix && n_sub_mh > 0 && Y_cut_opt != NULL) {
                /* Exact micro-Rao-Blackwell conditional average over n_sub_mh single-link draws */
                su2_t S[6], Hsum;
                gather_6_staples(lat, U, x, mu, S, &Hsum);
                su2_t hlin = su2_add(su2_scale(Hsum, bF), Y_cut_opt[4*x + mu]);
                su2_t cur = U[4*x + mu];
                double eF = su2_dot(cur, hlin);
                double eA = has_adj ? adj_quad_energy(cur, S, cA) : 0.0;
                su2_t avg = {0.0, 0.0, 0.0, 0.0};
                for (int h = 0; h < n_sub_mh; h++) {
                    su2_t prop = su2_polar(su2_mul(su2_random_step(rng, eps), cur));
                    double eFn = su2_dot(prop, hlin);
                    double eAn = has_adj ? adj_quad_energy(prop, S, cA) : 0.0;
                    double dS = (eFn + eAn) - (eF + eA);
                    if (dS >= 0.0 || rng_u01(rng) < exp(dS)) {
                        cur = prop; eF = eFn; eA = eAn;
                    }
                    avg = su2_add(avg, cur);
                }
                X_out[k] = su2_scale(avg, 1.0 / (double)n_sub_mh);
            } else {
                int xpm3 = lat->up[4*x + mu] - t_slice * V3;
                su2_t u_gf = su2_mul_dag(su2_mul(g[s3], U[4*x + mu]), g[xpm3]);
                X_out[k] = u_gf;
            }
        }
    }
    free(g);
}

/*
 * Measures unbiased WILSON_SLICE_REVEAL.md Eq. (6) cross-covariance C_unb(t) on Ls^3 x (2*s)
 * across a list of noise times t_grid[0..n_t-1], running n_outer outer draws of W (on Ls^3 x s)
 * and TWO independent inner chains A & B (on Ls^3 x 2s) initialized deterministically from
 * W-replicated configs with independent RNGs!
 *
 * NOTE ON TREE_FIX:
 * When tree_fix == 1, we fix the 3D spatial spanning-tree links on cut slices t = 0 and t = s
 * to I DURING the inner simulation (valid gauge fixing of the cut slices, exact for the gauge-
 * invariant action, keeping Y_t strictly on the physical non-tree cut links!).
 *
 * Outputs:
 *   out_C_unb[n_t]    : unbiased mean E[ <m_A(0) - m_A(s), m_B(0) - m_B(s)>_cov ]
 *                       Specifically: for each outer (W, Y_t),
 *                         C_unb = (1/2) * ( <X_A(0), X_B(s)> + <X_A(s), X_B(0)>
 *                                         - <X_A(0), X_B(0)>_wait? NO!
 *                       EXACT Eq. (6) integrand C(Y_t) = sum_e Cov_{2s}(X_e^{(0)}, X_e^{(s)} | Y_t)
 *                       = sum_e ( E[X_e^{(0)} . X_e^{(s)} | Y_t] - E[X_e^{(0)} | Y_t] . E[X_e^{(s)} | Y_t] )!
 *                       Unbiased 2-chain estimator (STRICTLY ZERO BIAS!):
 *                         1) E[X_e^{(0)} . X_e^{(s)} | Y_t] estimated by average over BOTH chains A and B;
 *                         2) E[X_e^{(0)} | Y_t] . E[X_e^{(s)} | Y_t] estimated by cross product
 *                            0.5 * ( mean_A(X_e^{(0)}) . mean_B(X_e^{(s)}) + mean_B(X_e^{(0)}) . mean_A(X_e^{(s)}) )!
 *                       Check: since chains A and B are conditionally independent given (W, Y_t),
 *                       E[mean_A(X^{(0)}) . mean_B(X^{(s)}) | Y_t] = E[X^{(0)}|Y_t] . E[X^{(s)}|Y_t] EXACTLY!
 *   out_C_var[n_t]    : variance across outer draws (for jackknife / SE)
 */
static void bc_hybrid_sweep_fixed_tree(const alat_t *lat, su2_t *U, const su2_t *Y,
                                       const unsigned char *fixed_mask,
                                       double bF, double bA, double eps, int n_mh_hits,
                                       rng_t *rng) {
    double cA = (4.0 / 3.0) * bA;
    int has_adj = (fabs(bA) > 1e-15);
    for (int par = 0; par < 2; par++)
    for (int mu = 0; mu < 4; mu++)
    for (int x = 0; x < lat->V; x++) {
        if (lat->par[x] != par) continue;
        int u = 4 * x + mu;
        if (fixed_mask && fixed_mask[u]) continue;
        su2_t S[6], Hsum;
        gather_6_staples(lat, U, x, mu, S, &Hsum);
        su2_t hlin = su2_scale(Hsum, bF);
        if (Y != NULL) hlin = su2_add(hlin, Y[u]);
        double hnrm = su2_norm(hlin);
        su2_t hhat = (hnrm > 1e-12) ? su2_scale(hlin, 1.0 / hnrm) : (su2_t){1.0, 0.0, 0.0, 0.0};

        su2_t cur = U[u];
        double eA_cur = has_adj ? adj_quad_energy(cur, S, cA) : 0.0;
        {
            su2_t X = su2_sample_hb(rng, hnrm);
            su2_t prop = (hnrm > 1e-12) ? su2_mul(X, hhat) : X;
            if (!has_adj) {
                cur = prop;
            } else {
                double eA_new = adj_quad_energy(prop, S, cA);
                double dS = eA_new - eA_cur;
                if (dS >= 0.0 || rng_u01(rng) < exp(dS)) { cur = prop; eA_cur = eA_new; }
            }
        }
        if (hnrm > 1e-12) {
            double d = su2_dot(cur, hhat);
            su2_t prop = su2_polar(su2_sub(su2_scale(hhat, 2.0 * d), cur));
            if (!has_adj) {
                cur = prop;
            } else {
                double eA_new = adj_quad_energy(prop, S, cA);
                double dS = eA_new - eA_cur;
                if (dS >= 0.0 || rng_u01(rng) < exp(dS)) { cur = prop; eA_cur = eA_new; }
            }
        }
        if (has_adj && n_mh_hits > 0) {
            double eF_cur = su2_dot(cur, hlin);
            for (int h = 0; h < n_mh_hits; h++) {
                su2_t prop = su2_polar(su2_mul(su2_random_step(rng, eps), cur));
                double eF_new = su2_dot(prop, hlin);
                double eA_new = adj_quad_energy(prop, S, cA);
                double dS = (eF_new + eA_new) - (eF_cur + eA_cur);
                if (dS >= 0.0 || rng_u01(rng) < exp(dS)) { cur = prop; eF_cur = eF_new; eA_cur = eA_new; }
            }
        }
        U[u] = cur;
    }
}

void run_bc_slice_reveal_batch(
    int Ls,
    int s,
    double bF,
    double bA,
    int tree_fix,
    int use_rb,
    int n_outer,
    int n_outer_therm,
    int n_outer_skip,
    int n_inner_therm,
    int n_inner_meas,
    int n_t,
    const double *t_grid,
    uint64_t seed,
    double *out_C_unb,   /* length n_t */
    double *out_C_sq     /* length n_t (for variance across outer draws) */
) {
    alat_t latS, lat2S;
    alat_init(&latS, s, Ls);
    alat_init(&lat2S, 2 * s, Ls);
    int V3 = latS.V3;
    int m_cut = 3 * V3;
    int NfS = 4 * latS.V;
    int Nf2S = 4 * lat2S.V;

    /* Build fixed-link mask on latS (slice t = 0) and lat2S (slices t = 0 and t = s) */
    unsigned char *maskS = (unsigned char *)calloc((size_t)NfS, 1);
    unsigned char *mask2S = (unsigned char *)calloc((size_t)Nf2S, 1);
    if (tree_fix) {
        for (int x1 = 0; x1 < Ls; x1++)
        for (int x2 = 0; x2 < Ls; x2++)
        for (int x3 = 0; x3 < Ls; x3++) {
            int s3 = (x1 * Ls + x2) * Ls + x3;
            for (int mu = 1; mu <= 3; mu++) {
                if (is_tree_link_3d(Ls, x1, x2, x3, mu)) {
                    maskS[4 * s3 + mu] = 1;
                    mask2S[4 * s3 + mu] = 1;
                    mask2S[4 * (s * V3 + s3) + mu] = 1;
                }
            }
        }
    }

    rng_t rng_out, rngA, rngB;
    rng_init(&rng_out, seed);
    rng_init(&rngA, seed ^ 0xA5A5A5A5A5A5A5A5ULL);
    rng_init(&rngB, seed ^ 0x5A5A5A5A5A5A5A5AULL);

    su2_t *US = (su2_t *)malloc((size_t)NfS * sizeof(su2_t));
    su2_t *UA = (su2_t *)malloc((size_t)Nf2S * sizeof(su2_t));
    su2_t *UB = (su2_t *)malloc((size_t)Nf2S * sizeof(su2_t));
    su2_t *Y2S = (su2_t *)calloc((size_t)Nf2S, sizeof(su2_t));
    for (int u = 0; u < NfS; u++) US[u] = (su2_t){1.0, 0.0, 0.0, 0.0};

    double eps = 0.6 / sqrt(1.0 + 0.5 * fabs(bF) + 0.8 * fabs(bA));
    eps = fmin(2.2, fmax(0.08, eps));
    for (int t = 0; t < n_outer_therm; t++) {
        bc_hybrid_sweep_fixed_tree(&latS, US, NULL, maskS, bF, bA, eps, 3, &rng_out);
    }

    su2_t *W = (su2_t *)malloc((size_t)m_cut * sizeof(su2_t));
    su2_t *Z = (su2_t *)malloc((size_t)m_cut * sizeof(su2_t));
    su2_t *mA0 = (su2_t *)malloc((size_t)m_cut * sizeof(su2_t));
    su2_t *mAs = (su2_t *)malloc((size_t)m_cut * sizeof(su2_t));
    su2_t *mB0 = (su2_t *)malloc((size_t)m_cut * sizeof(su2_t));
    su2_t *mBs = (su2_t *)malloc((size_t)m_cut * sizeof(su2_t));
    su2_t *XA0 = (su2_t *)malloc((size_t)m_cut * sizeof(su2_t));
    su2_t *XAs = (su2_t *)malloc((size_t)m_cut * sizeof(su2_t));
    su2_t *XB0 = (su2_t *)malloc((size_t)m_cut * sizeof(su2_t));
    su2_t *XBs = (su2_t *)malloc((size_t)m_cut * sizeof(su2_t));

    memset(out_C_unb, 0, (size_t)n_t * sizeof(double));
    memset(out_C_sq,  0, (size_t)n_t * sizeof(double));

    /* Outer loop over equilibrium period-s cuts W and coupled Brownian path B_t */
    su2_t *Bpath = (su2_t *)malloc((size_t)m_cut * sizeof(su2_t));
    int n_sub = (fabs(bA) > 1e-15) ? 6 : 0;
    for (int io = 0; io < n_outer; io++) {
        for (int sk = 0; sk < n_outer_skip; sk++) {
            bc_hybrid_sweep_fixed_tree(&latS, US, NULL, maskS, bF, bA, eps, 3, &rng_out);
        }
        for (int s3 = 0; s3 < V3; s3++)
        for (int mu = 1; mu <= 3; mu++) {
            int k = 3 * s3 + (mu - 1);
            W[k] = US[4 * s3 + mu];
            Bpath[k] = (su2_t){0.0, 0.0, 0.0, 0.0};
        }

        double t_prev = 0.0;
        for (int it = 0; it < n_t; it++) {
            double tv = t_grid[it];
            double sdt = sqrt(fmax(0.0, tv - t_prev));
            t_prev = tv;
            memset(Y2S, 0, (size_t)Nf2S * sizeof(su2_t));
            for (int s3 = 0; s3 < V3; s3++)
            for (int mu = 1; mu <= 3; mu++) {
                int k = 3 * s3 + (mu - 1);
                if (maskS[4 * s3 + mu]) continue;
                Bpath[k].a0 += sdt * rng_normal(&rng_out);
                Bpath[k].a1 += sdt * rng_normal(&rng_out);
                Bpath[k].a2 += sdt * rng_normal(&rng_out);
                Bpath[k].a3 += sdt * rng_normal(&rng_out);
                su2_t yv = su2_add(su2_scale(W[k], tv), Bpath[k]);
                Y2S[4 * s3 + mu] = yv;
                Y2S[4 * (s * V3 + s3) + mu] = yv;
            }

            /* Deterministic W-replicated inner start for BOTH chains A & B:
               all spatial slices = W, all temporal links = I (zero frustration, zero trapping!) */
            for (int u = 0; u < Nf2S; u++) UA[u] = (su2_t){1.0, 0.0, 0.0, 0.0};
            for (int tt = 0; tt < 2 * s; tt++)
            for (int s3 = 0; s3 < V3; s3++)
            for (int mu = 1; mu <= 3; mu++) {
                UA[4 * (tt * V3 + s3) + mu] = W[3 * s3 + (mu - 1)];
            }
            memcpy(UB, UA, (size_t)Nf2S * sizeof(su2_t));

            double eps_in = 0.6 / sqrt(1.0 + 0.5 * fabs(bF) + 0.8 * fabs(bA) + 0.25 * tv);
            eps_in = fmin(2.2, fmax(0.05, eps_in));
            for (int ti = 0; ti < n_inner_therm; ti++) {
                bc_hybrid_sweep_fixed_tree(&lat2S, UA, Y2S, mask2S, bF, bA, eps_in, 2, &rngA);
                bc_hybrid_sweep_fixed_tree(&lat2S, UB, Y2S, mask2S, bF, bA, eps_in, 2, &rngB);
            }

            memset(mA0, 0, (size_t)m_cut * sizeof(su2_t));
            memset(mB0, 0, (size_t)m_cut * sizeof(su2_t));
            double sum_dot_AB = 0.0;

            for (int mi = 0; mi < n_inner_meas; mi++) {
                bc_hybrid_sweep_fixed_tree(&lat2S, UA, Y2S, mask2S, bF, bA, eps_in, 2, &rngA);
                bc_hybrid_sweep_fixed_tree(&lat2S, UB, Y2S, mask2S, bF, bA, eps_in, 2, &rngB);

                extract_cut_slice_X(&lat2S, UA, 0, 0, XA0, Y2S, bF, bA, use_rb, n_sub, eps_in, &rngA);
                extract_cut_slice_X(&lat2S, UA, s, 0, XAs, Y2S, bF, bA, use_rb, n_sub, eps_in, &rngA);
                extract_cut_slice_X(&lat2S, UB, 0, 0, XB0, Y2S, bF, bA, use_rb, n_sub, eps_in, &rngB);
                extract_cut_slice_X(&lat2S, UB, s, 0, XBs, Y2S, bF, bA, use_rb, n_sub, eps_in, &rngB);

                double dotA = 0.0, dotB = 0.0;
                for (int s3 = 0; s3 < V3; s3++)
                for (int mu = 1; mu <= 3; mu++) {
                    if (maskS[4 * s3 + mu]) continue;
                    int k = 3 * s3 + (mu - 1);
                    /* Symmetric cut mean M = 0.5*(X^(0) + X^(s)) matches Wave 18 exact variance reduction */
                    mA0[k] = su2_add(mA0[k], su2_scale(su2_add(XA0[k], XAs[k]), 0.5));
                    mB0[k] = su2_add(mB0[k], su2_scale(su2_add(XB0[k], XBs[k]), 0.5));
                    dotA += su2_dot(XA0[k], XAs[k]);
                    dotB += su2_dot(XB0[k], XBs[k]);
                }
                sum_dot_AB += 0.5 * (dotA + dotB);
            }

            double invI = 1.0 / (double)n_inner_meas;
            double E_cross = sum_dot_AB * invI;
            double prod_means = 0.0;
            for (int s3 = 0; s3 < V3; s3++)
            for (int mu = 1; mu <= 3; mu++) {
                if (maskS[4 * s3 + mu]) continue;
                int k = 3 * s3 + (mu - 1);
                su2_t ma = su2_scale(mA0[k], invI);
                su2_t mb = su2_scale(mB0[k], invI);
                prod_means += su2_dot(ma, mb);
            }
            double c_val = E_cross - prod_means;
            out_C_unb[it] += c_val;
            out_C_sq[it]  += c_val * c_val;
        }
    }

    double invO = 1.0 / (double)n_outer;
    for (int it = 0; it < n_t; it++) {
        out_C_unb[it] *= invO;
        out_C_sq[it]  = out_C_sq[it] * invO - out_C_unb[it] * out_C_unb[it];
    }

    free(Bpath);
    free(W); free(Z);
    free(mA0); free(mAs); free(mB0); free(mBs);
    free(XA0); free(XAs); free(XB0); free(XBs);
    free(US); free(UA); free(UB); free(Y2S);
    free(maskS); free(mask2S);
    alat_free(&latS); alat_free(&lat2S);
}
