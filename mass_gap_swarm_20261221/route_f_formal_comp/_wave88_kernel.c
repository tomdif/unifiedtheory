/*
 * _wave88_kernel.c
 * ================
 * Wave 88 Unified C Kernel (Route F — Agent 6):
 *   1. Module 1 (EXP 1 — `#383` / `#390` `WILSON_MEAN_CUBE_ENTROPY` Four-Cut Covariance D(P) vs o(P^{-2})):
 *      - Exact separately-gauge-invariant spatial-slice observables on periodic P^4 (P in {4, 8, 12, 16})
 *        for SU(2), KT-1 U(1), KT-2 TRUE O(2): Plaq, W2x2, PolyRe, PolyMod, PolyImU1, Plaq_k1, SinU1_k1_cos/sin!
 *      - High-throughput P^4 MC sampler returning per-slice feature trajectories for zero-bias split-half
 *        symmetric bounded test evaluation f(X_0, X_{P/4}) vs f(X_{P/2}, X_{3P/4})!
 *   2. Module 2 (EXP 2 — `#382` `WILSON_CUBE_CHANNELS` Partially-Pinned Slab Heat-Bath Relaxation L_{J_j}):
 *      - Exact closed-form Hilbert inner product <f_j(K_1), f_j(K_2)>_H in L^2(G, dv) for SU(2), U(1), TRUE O(2)
 *        (ZERO discretization error, overflow-safe scaled Bessel log-form!).
 *      - Exact rate-1 continuous-time Poisson heat-bath generator L_{J_j} = sum_{i not in J_j} D_i on 8^4
 *        (Wilson & V_1 S_3 coarse proxy) with prefix J_j of slab A={t=0} strictly pinned (q in {0,25,50,75,99}%)!
 *      - Tracks BOTH exact `#382` Eq. (2) <f_j(Y(0)), f_j(Y(2t))>_H decay (with exact reversible 2t=32 anchor!)
 *        AND conditional IR relaxation of PolyRe / SinU1_k1 / Plaq under L_{J_j}!
 *   3. Module 3 (EXP 3 — Global Periodic 8^4 -> 4^4 `Exp_fullLG` + Exact Haar-Jacobian `-log J_exp` Hessian):
 *      - Extends Wave 87's exact global SYM79_ISO4D fiber Hessian matvec with `mode_chart == 2`:
 *        adds exact analytically-derived nonlinear Hessian (1/b_0) Hess_A(-2 log(sin|A|/|A|)) v >= (2/(3 b_0)) I!
 *   4. Module 4 (EXP 4 — Open-2-Slice `8+6` 14-Link Factorized Subset + `7x7` SD `S_7 = S_6 + 3D-Chair`):
 *      - (4A) Exact deterministic combinatorial census (`ST4`) & 2x8^3 open 2-slice slab benchmark of exact
 *        `8+6` 14-link `(3,3,2,2)` (0 cross-pair faces!) & asymmetric zero-cross-face subsets on temporal & spatial faces!
 *      - (4B) Exact `7x7` SD `S_7 = (1x1, 1x2, L-bent, 2x2, 1x3, 2x3, 3D-chair)` on 16^4 -> 8^4 (V_1) +
 *        Phase 0 ST5 deterministic quadratic-U(1) symbolic collinearity audit (`MH4P/4Q`)!
 *
 * Strictly inside: /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp/
 * Compile:
 *   cc -O3 -march=native -shared -fPIC -Wall -Wextra -Werror \
 *      -o _wave88_kernel.so _wave88_kernel.c -lm
 */

#include "_wave87_kernel.c"

/* ==================== MODULE 1 (EXP 1): `#383/#390` FOUR-CUT SYMMETRIC COVARIANCE ==================== */

/* Evaluate 8 exact separately-gauge-invariant spatial-slice observables on EVERY slice t = 0..P-1 of P^4:
 *   0: Plaq         (avg spatial plaquette tau(U_p))
 *   1: W2x2         (avg spatial 2x2 Wilson loop tau(W_{2x2}))
 *   2: PolyRe       (avg signed spatial Polyakov loop (1/(3 P^2)) sum_{d,x_perp} tau(W_d))
 *   3: PolyMod      ((1/3) sum_{d=1}^3 | (1/P^2) sum_{x_perp} W_d | : slice-averaged modulus, nontrivial on all 3 grps!)
 *   4: PolyImU1     (U(1) only: (1/(3 P^2)) sum_{d,x_perp} sin(Phi_d); 0 on SU(2)/O(2))
 *   5: Plaq_k1_cos  ((1/P^3) sum_x cos(2*pi*x1/P) tau(U_{p23}(t,x)) : lowest k1=2pi/P C-even mode!)
 *   6: SinU1_k1_cos (U(1) only: (1/P^3) sum_x cos(2*pi*x1/P) sin(theta_{p23}(t,x)) : exact E=2pi/P photon!)
 *   7: SinU1_k1_sin (U(1) only: (1/P^3) sum_x sin(2*pi*x1/P) sin(theta_{p23}(t,x)) : orthogonal phase!) */
static void w88_eval_all_slice_feats(const box_t *B, int grp, const G4 *U, double *out) {
    int P = B->L;
    int P2 = P * P, P3 = P * P * P;
    double invP2 = 1.0 / (double)P2;
    double invP3 = 1.0 / (double)P3;
    double inv3P3 = 1.0 / (double)(3 * P3);

    double *cs = (double*)malloc((size_t)P * sizeof(double));
    double *sn = (double*)malloc((size_t)P * sizeof(double));
    for (int x = 0; x < P; x++) {
        double ang = 2.0 * M_PI * (double)x / (double)P;
        cs[x] = cos(ang);
        sn[x] = sin(ang);
    }

    static const int SPL[3][2] = {{1, 2}, {1, 3}, {2, 3}};

    for (int t = 0; t < P; t++) {
        double sum_p = 0.0, sum_2x2 = 0.0;
        double pk1_c = 0.0, su_c = 0.0, su_s = 0.0;

        for (int x = 0; x < P; x++) {
            double cx = cs[x], sx = sn[x];
            for (int y = 0; y < P; y++) {
                for (int z = 0; z < P; z++) {
                    int s = r4_site(P, t, x, y, z);
                    for (int pk = 0; pk < 3; pk++) {
                        int a = SPL[pk][0], d = SPL[pk][1];
                        int sa = B->nbr_p[4*s + a], sd = B->nbr_p[4*s + d];
                        G4 p = g_mul(grp, g_mul(grp, U[4*s + a], U[4*sa + d]),
                                          g_mul(grp, g_inv(grp, U[4*sd + a]), g_inv(grp, U[4*s + d])));
                        sum_p += p.w;
                        if (pk == 2) { /* plane (2,3) transverse to x1 (axis 1)! */
                            pk1_c += cx * p.w;
                            if (grp == 1) {
                                su_c += cx * p.x;
                                su_s += sx * p.x;
                            }
                        }
                        /* Spatial 2x2 loop in plane (a, d) */
                        int sa2 = B->nbr_p[4*sa + a];
                        int sa2d = B->nbr_p[4*sa2 + d];
                        int sd2 = B->nbr_p[4*sd + d];
                        int sad2 = B->nbr_p[4*sd2 + a];
                        G4 top = g_mul(grp, U[4*s + a], U[4*sa + a]);
                        G4 rgt = g_mul(grp, U[4*sa2 + d], U[4*sa2d + d]);
                        G4 bot = g_mul(grp, g_inv(grp, U[4*sad2 + a]), g_inv(grp, U[4*sd2 + a]));
                        G4 lft = g_mul(grp, g_inv(grp, U[4*sd + d]), g_inv(grp, U[4*s + d]));
                        G4 w22 = g_mul(grp, g_mul(grp, top, rgt), g_mul(grp, bot, lft));
                        sum_2x2 += w22.w;
                    }
                }
            }
        }

        /* Spatial Polyakov loops along d = 1, 2, 3 */
        double poly_re = 0.0, poly_im = 0.0, poly_mod = 0.0;
        for (int dir = 1; dir <= 3; dir++) {
            double acc_re = 0.0, acc_im = 0.0;
            for (int u = 0; u < P; u++) {
                for (int v = 0; v < P; v++) {
                    int s0 = (dir == 1) ? r4_site(P, t, 0, u, v)
                           : (dir == 2) ? r4_site(P, t, u, 0, v)
                                        : r4_site(P, t, u, v, 0);
                    G4 W = g_id();
                    int cur = s0;
                    for (int step = 0; step < P; step++) {
                        W = g_mul(grp, W, U[4*cur + dir]);
                        cur = B->nbr_p[4*cur + dir];
                    }
                    acc_re += W.w;
                    if (grp == 1) acc_im += W.x;
                }
            }
            acc_re *= invP2;
            acc_im *= invP2;
            poly_re += acc_re;
            poly_im += acc_im;
            poly_mod += (grp == 1) ? hypot(acc_re, acc_im) : fabs(acc_re);
        }

        double *row = out + 8 * t;
        row[0] = sum_p * inv3P3;
        row[1] = sum_2x2 * inv3P3;
        row[2] = poly_re / 3.0;
        row[3] = poly_mod / 3.0;
        row[4] = (grp == 1) ? (poly_im / 3.0) : 0.0;
        row[5] = pk1_c * invP3;
        row[6] = su_c * invP3;
        row[7] = su_s * invP3;
    }
    free(cs); free(sn);
}

/* Exported for Phase 0 ST1 independent-cut 4D gauge-invariance verification */
void wave88_exp1_eval_slice_features(int P, int grp, const double *U_in, double *feat_out) {
    box_t B; box_init(&B, P);
    G4 *U = (G4*)malloc((size_t)B.E * sizeof(G4));
    for (int e = 0; e < B.E; e++) U[e] = (G4){U_in[4*e], U_in[4*e+1], U_in[4*e+2], U_in[4*e+3]};
    w88_eval_all_slice_feats(&B, grp, U, feat_out);
    free(U); box_free(&B);
}

/* Sample n_meas equilibrated P^4 configs and output [n_meas * P * 8] slice features */
void run_wave88_exp1_fourcut_chain(
    int P, int grp, double beta, int n_therm, int n_meas, int n_skip, uint64_t seed, double *feats_out
) {
    box_t B; box_init(&B, P);
    G4 *U = (G4*)malloc((size_t)B.E * sizeof(G4));
    rng_t rng; rng_seed(&rng, seed);
    for (int e = 0; e < B.E; e++) U[e] = g_id();
    for (int it = 0; it < n_therm; it++) {
        sweep_wilson_hb(&B, grp, beta, U, &rng, 0);
        if (grp < 2) {
            sweep_wilson_hb(&B, grp, beta, U, &rng, 1);
            sweep_wilson_hb(&B, grp, beta, U, &rng, 1);
        } else {
            sweep_wilson_hb(&B, grp, beta, U, &rng, 0);
        }
    }
    for (int m = 0; m < n_meas; m++) {
        for (int sk = 0; sk < n_skip; sk++) {
            sweep_wilson_hb(&B, grp, beta, U, &rng, 0);
            if (grp < 2) {
                sweep_wilson_hb(&B, grp, beta, U, &rng, 1);
                sweep_wilson_hb(&B, grp, beta, U, &rng, 1);
            } else {
                sweep_wilson_hb(&B, grp, beta, U, &rng, 0);
            }
        }
        w88_eval_all_slice_feats(&B, grp, U, feats_out + (size_t)m * (size_t)(8 * P));
    }
    free(U); box_free(&B);
}

/* ==================== MODULE 2 (EXP 2): `#382` PARTIALLY-PINNED SLAB SINGLE-LINK HEAT BATH ==================== */

static inline double w88_log_z_su2(double r) {
    /* Exact log(2 I_1(r) / r) = r + log(2 * (e^{-r} I_0(r)) * (I_1(r)/I_0(r)) / r), overflow-free! */
    if (r < 1e-4) {
        double r2 = r * r;
        return r2 * (0.125 - r2 / 384.0);
    }
    double i0s = bessel_i0_scaled(r);
    double rat = bessel_ratio_cf(0, r); /* I_1(r) / I_0(r) */
    return r + log(fmax(2.0 * i0s * rat / r, 1e-300));
}

static inline double w88_log_z_u1(double r) {
    /* Exact log(I_0(r)) = r + log(e^{-r} I_0(r)), overflow-free! */
    if (r < 1e-4) {
        double r2 = r * r;
        return r2 * (0.25 - r2 / 64.0);
    }
    return r + log(fmax(bessel_i0_scaled(r), 1e-300));
}

static inline double w88_log_z_o2(double r0, double r1) {
    /* Exact log( 0.5 * (I_0(r0) + I_0(r1)) ) via log-sum-exp! */
    double l0 = w88_log_z_u1(r0), l1 = w88_log_z_u1(r1);
    double lm = fmax(l0, l1);
    return lm + log(0.5 * (exp(l0 - lm) + exp(l1 - lm)));
}

/* Exact closed-form L^2(G, dv) inner product <f_j(K1), f_j(K2)>_H for ALL 3 groups (ZERO discretization error!):
 *   f_j(K)(v) = exp(<K, v>) / Z_G(K)  =>  <f_j(K1), f_j(K2)>_H = Z_G(K1 + K2) / (Z_G(K1) Z_G(K2))! */
static inline double w88_exact_link_density_ip(int grp, G4 K1, G4 K2) {
    G4 Ks = {K1.w + K2.w, K1.x + K2.x, K1.y + K2.y, K1.z + K2.z};
    double lip = 0.0;
    if (grp == 0) {
        double r1 = sqrt(K1.w*K1.w + K1.x*K1.x + K1.y*K1.y + K1.z*K1.z);
        double r2 = sqrt(K2.w*K2.w + K2.x*K2.x + K2.y*K2.y + K2.z*K2.z);
        double rs = sqrt(Ks.w*Ks.w + Ks.x*Ks.x + Ks.y*Ks.y + Ks.z*Ks.z);
        lip = w88_log_z_su2(rs) - w88_log_z_su2(r1) - w88_log_z_su2(r2);
    } else if (grp == 1) {
        double r1 = hypot(K1.w, K1.x);
        double r2 = hypot(K2.w, K2.x);
        double rs = hypot(Ks.w, Ks.x);
        lip = w88_log_z_u1(rs) - w88_log_z_u1(r1) - w88_log_z_u1(r2);
    } else {
        double r10 = hypot(K1.w, K1.x), r11 = hypot(K1.y, K1.z);
        double r20 = hypot(K2.w, K2.x), r21 = hypot(K2.y, K2.z);
        double rs0 = hypot(Ks.w, Ks.x), rs1 = hypot(Ks.y, Ks.z);
        lip = w88_log_z_o2(rs0, rs1) - w88_log_z_o2(r10, r11) - w88_log_z_o2(r20, r21);
    }
    return exp(lip);
}

/* Exported for Phase 0 ST2 verification against scipy.special.iv & direct Haar quadrature! */
double wave88_test_link_density_ip(int grp, const double K1_in[4], const double K2_in[4]) {
    G4 K1 = {K1_in[0], K1_in[1], K1_in[2], K1_in[3]};
    G4 K2 = {K2_in[0], K2_in[1], K2_in[2], K2_in[3]};
    return w88_exact_link_density_ip(grp, K1, K2);
}

/* Advance free links (not in pinned prefix 0..n_pin-1 of slab t=0) under exact rate-1 Poisson HB L_{J_j} for time dt! */
static void w88_advance_pinned_hb(
    const box_t *B, int grp, double c0, double c1, double c2,
    int n_pin, double dt, G4 *U, rng_t *rng
) {
    /* Slab A = {t = 0} occupies exact contiguous edge indices [0, 4*L^3)!
     * So pinning the prefix J_j = {0, 1, ..., n_pin - 1} leaves free edges {n_pin, ..., B->E - 1}! */
    int n_free = B->E - n_pin;
    if (n_free <= 0 || dt <= 0.0) return;
    int K_upd = w86_poisson_exact(rng, (double)n_free * dt);
    for (int k = 0; k < K_upd; k++) {
        int e = n_pin + (int)(rng_next(rng) % (uint64_t)n_free);
        int s = e / 4, mu = e % 4;
        G4 K = w86_single_link_staple_s3(B, grp, c0, c1, c2, U, s, mu);
        U[e] = g_sample_hb_safe(grp, rng, K);
    }
}

/* Evaluate 3 fast IR bulk observables on full L^4 box for conditional gap measurement under L_{J_j}:
 *   obs[0] = avg spatial Polyakov Re on FREE half t in [L/2, L-1] (well separated from pinned slab t=0!)
 *   obs[1] = avg spatial SinU1_k1_cos on FREE half t in [L/2, L-1] (U(1) photon!) or Plaq_k1_cos (SU(2)/O(2))
 *   obs[2] = avg spatial Plaq on FREE half t in [L/2, L-1] */
static void w88_eval_freehalf_ir_obs(const box_t *B, int grp, const G4 *U, double obs[3]) {
    int L = B->L, L2 = L * L, L3 = L * L * L;
    int t_start = L / 2, n_t = L - t_start;
    double sum_poly = 0.0, sum_k1 = 0.0, sum_pl = 0.0;
    double cs[16];
    for (int x = 0; x < L; x++) cs[x] = cos(2.0 * M_PI * (double)x / (double)L);

    for (int t = t_start; t < L; t++) {
        /* Spatial plaquettes & k1 mode */
        for (int x = 0; x < L; x++) {
            double cx = cs[x];
            for (int y = 0; y < L; y++) for (int z = 0; z < L; z++) {
                int s = r4_site(L, t, x, y, z);
                static const int SPL[3][2] = {{1,2}, {1,3}, {2,3}};
                for (int pk = 0; pk < 3; pk++) {
                    int a = SPL[pk][0], d = SPL[pk][1];
                    int sa = B->nbr_p[4*s+a], sd = B->nbr_p[4*s+d];
                    G4 p = g_mul(grp, g_mul(grp, U[4*s+a], U[4*sa+d]),
                                      g_mul(grp, g_inv(grp, U[4*sd+a]), g_inv(grp, U[4*s+d])));
                    sum_pl += p.w;
                    if (pk == 2) sum_k1 += cx * ((grp == 1) ? p.x : p.w);
                }
            }
        }
        /* Spatial Polyakov loops along d=1,2,3 */
        for (int dir = 1; dir <= 3; dir++) {
            for (int u = 0; u < L; u++) for (int v = 0; v < L; v++) {
                int s0 = (dir == 1) ? r4_site(L, t, 0, u, v)
                       : (dir == 2) ? r4_site(L, t, u, 0, v)
                                    : r4_site(L, t, u, v, 0);
                G4 W = g_id();
                int cur = s0;
                for (int step = 0; step < L; step++) {
                    W = g_mul(grp, W, U[4*cur + dir]);
                    cur = B->nbr_p[4*cur + dir];
                }
                sum_poly += W.w;
            }
        }
    }
    obs[0] = sum_poly / (double)(3 * n_t * L2);
    obs[1] = sum_k1   / (double)(n_t * L3);
    obs[2] = sum_pl   / (double)(3 * n_t * L3);
}

/* Phase 0 ST2: Verify L_{J_j} strictly preserves pinned links (pin_diff == 0.0) & b=0 Haar f_j == 1! */
void wave88_test_pinned_hb_st2(int L, int grp, double beta, int n_pin, uint64_t seed, double out[3]) {
    box_t B; box_init(&B, L);
    G4 *U = (G4*)malloc((size_t)B.E * sizeof(G4));
    G4 *U0 = (G4*)malloc((size_t)B.E * sizeof(G4));
    rng_t rng; rng_seed(&rng, seed);
    for (int e = 0; e < B.E; e++) U[e] = g_sample_hb_safe(grp, &rng, (G4){0.4, 0.2, -0.1, 0.15});
    memcpy(U0, U, (size_t)B.E * sizeof(G4));
    w88_advance_pinned_hb(&B, grp, beta, 0.0, 0.0, n_pin, 1.5, U, &rng);
    double pin_diff = 0.0, free_diff = 0.0;
    for (int e = 0; e < n_pin; e++) {
        double d = fabs(U[e].w-U0[e].w) + fabs(U[e].x-U0[e].x) + fabs(U[e].y-U0[e].y) + fabs(U[e].z-U0[e].z);
        if (d > pin_diff) pin_diff = d;
    }
    for (int e = n_pin; e < B.E; e++) {
        double d = fabs(U[e].w-U0[e].w) + fabs(U[e].x-U0[e].x) + fabs(U[e].y-U0[e].y) + fabs(U[e].z-U0[e].z);
        if (d > free_diff) free_diff = d;
    }
    G4 K0 = w86_single_link_staple_s3(&B, grp, 0.0, 0.0, 0.0, U, n_pin/4, n_pin%4);
    out[0] = pin_diff;
    out[1] = free_diff;
    out[2] = w88_exact_link_density_ip(grp, K0, K0); /* MUST be 1.000000000000 at b=0! */
    free(U); free(U0); box_free(&B);
}

/* Run n_outer equilibrium realizations of `#382` L_{J_j} on L^4 (Wilson or S_3) for given n_pin in [0, 4*L^3 - 1]!
 * Exact reversible two-replica evolution from equilibrium Y(0):
 *   Y_a(t) and Y_b(t) evolve independently under L_{J_j} at t in {0, 0.125, 0.25, 0.5, 1.0, 2.0, 4.0, 8.0},
 *   so E<f_j(Y_a(t)), f_j(Y_b(t))>_H == E<f_j(Y(0)), f_j(Y(2t))>_H at 2t in {0, 0.25, 0.5, 1, 2, 4, 8, 16}!
 *   Plus an extra +16.0 evolution of Y_b -> t=24.0 gives exact 2t=32.0 anchor E<f_j(Y_a(8)), f_j(Y_b(24))>_H!
 * out_fj[9]:    E<f_j(0), f_j(2t)>_H at 2t = [0, 0.25, 0.5, 1, 2, 4, 8, 16, 32] (for frontier link j = n_pin)
 * out_fj_avg[9]: same averaged over 8 probe links in slab A at {j, j+4, ..., j+28} (clipped < 4*L^3) for tighter SE!
 * out_ir[3*9]:  uncentered E[O_k(Y_a(t)) O_k(Y_b(t))] for k=0(PolyRe), 1(SinU1_k1/Plaq_k1), 2(Plaq) at the 9 lags
 * out_ir_m[3]:  mean E[O_k] (for exact centering -> conditional autocorrelation C_k(2t)!) */
void run_wave88_exp2_pinned_hb_chain(
    int L, int grp, double c0, double c1, double c2,
    int n_pin, int n_therm, int n_outer, int n_skip, uint64_t seed,
    double out_fj[9], double out_fj_avg[9], double out_ir[27], double out_ir_m[3]
) {
    box_t B; box_init(&B, L);
    int slabA = 4 * L * L * L;
    int j_link = (n_pin < slabA) ? n_pin : (slabA - 1);

    G4 *U  = (G4*)malloc((size_t)B.E * sizeof(G4));
    G4 *Ua = (G4*)malloc((size_t)B.E * sizeof(G4));
    G4 *Ub = (G4*)malloc((size_t)B.E * sizeof(G4));
    rng_t rng; rng_seed(&rng, seed);

    for (int e = 0; e < B.E; e++) U[e] = g_id();
    /* Equilibrate outer law nu (Wilson or S_3) */
    for (int it = 0; it < n_therm; it++) {
        if (fabs(c1) < 1e-15 && fabs(c2) < 1e-15) {
            sweep_wilson_hb(&B, grp, c0, U, &rng, 0);
            if (grp < 2) { sweep_wilson_hb(&B, grp, c0, U, &rng, 1); sweep_wilson_hb(&B, grp, c0, U, &rng, 1); }
            else         { sweep_wilson_hb(&B, grp, c0, U, &rng, 0); }
        } else {
            w88_advance_pinned_hb(&B, grp, c0, c1, c2, 0, 1.5, U, &rng);
        }
    }

    static const double DT_STEPS[8] = {0.0, 0.125, 0.125, 0.25, 0.5, 1.0, 2.0, 4.0};
    /* Cumulative t = 0, 0.125, 0.25, 0.5, 1.0, 2.0, 4.0, 8.0 -> 2t = 0, 0.25, 0.5, 1, 2, 4, 8, 16! */
    for (int i = 0; i < 9; i++) { out_fj[i] = 0.0; out_fj_avg[i] = 0.0; }
    for (int i = 0; i < 27; i++) out_ir[i] = 0.0;
    for (int i = 0; i < 3; i++) out_ir_m[i] = 0.0;

    int probes[8], n_pr = 0;
    for (int p = 0; p < 8; p++) {
        int e_pr = j_link + 4 * p;
        if (e_pr < slabA) probes[n_pr++] = e_pr;
    }

    for (int om = 0; om < n_outer; om++) {
        for (int sk = 0; sk < n_skip; sk++) {
            if (fabs(c1) < 1e-15 && fabs(c2) < 1e-15) {
                sweep_wilson_hb(&B, grp, c0, U, &rng, 0);
                if (grp < 2) { sweep_wilson_hb(&B, grp, c0, U, &rng, 1); sweep_wilson_hb(&B, grp, c0, U, &rng, 1); }
                else         { sweep_wilson_hb(&B, grp, c0, U, &rng, 0); }
            } else {
                w88_advance_pinned_hb(&B, grp, c0, c1, c2, 0, 1.5, U, &rng);
            }
        }
        memcpy(Ua, U, (size_t)B.E * sizeof(G4));
        memcpy(Ub, U, (size_t)B.E * sizeof(G4));

        double oa[3], ob[3];
        for (int s = 0; s < 8; s++) {
            if (s > 0) {
                w88_advance_pinned_hb(&B, grp, c0, c1, c2, n_pin, DT_STEPS[s], Ua, &rng);
                w88_advance_pinned_hb(&B, grp, c0, c1, c2, n_pin, DT_STEPS[s], Ub, &rng);
            }
            G4 Ka = w86_single_link_staple_s3(&B, grp, c0, c1, c2, Ua, j_link/4, j_link%4);
            G4 Kb = w86_single_link_staple_s3(&B, grp, c0, c1, c2, Ub, j_link/4, j_link%4);
            out_fj[s] += w88_exact_link_density_ip(grp, Ka, Kb);

            double acc_pr = 0.0;
            for (int p = 0; p < n_pr; p++) {
                int ep = probes[p];
                G4 Kap = w86_single_link_staple_s3(&B, grp, c0, c1, c2, Ua, ep/4, ep%4);
                G4 Kbp = w86_single_link_staple_s3(&B, grp, c0, c1, c2, Ub, ep/4, ep%4);
                acc_pr += w88_exact_link_density_ip(grp, Kap, Kbp);
            }
            out_fj_avg[s] += acc_pr / (double)n_pr;

            w88_eval_freehalf_ir_obs(&B, grp, Ua, oa);
            w88_eval_freehalf_ir_obs(&B, grp, Ub, ob);
            for (int k = 0; k < 3; k++) {
                out_ir[k*9 + s] += oa[k] * ob[k];
                if (s == 0) out_ir_m[k] += oa[k];
            }
        }
        /* Anchor at 2t = 32.0: advance Ub by an extra +16.0 (so separation from Ua(8) is 8 + 24 = 32.0!) */
        w88_advance_pinned_hb(&B, grp, c0, c1, c2, n_pin, 16.0, Ub, &rng);
        {
            G4 Ka = w86_single_link_staple_s3(&B, grp, c0, c1, c2, Ua, j_link/4, j_link%4);
            G4 Kb = w86_single_link_staple_s3(&B, grp, c0, c1, c2, Ub, j_link/4, j_link%4);
            out_fj[8] += w88_exact_link_density_ip(grp, Ka, Kb);

            double acc_pr = 0.0;
            for (int p = 0; p < n_pr; p++) {
                int ep = probes[p];
                G4 Kap = w86_single_link_staple_s3(&B, grp, c0, c1, c2, Ua, ep/4, ep%4);
                G4 Kbp = w86_single_link_staple_s3(&B, grp, c0, c1, c2, Ub, ep/4, ep%4);
                acc_pr += w88_exact_link_density_ip(grp, Kap, Kbp);
            }
            out_fj_avg[8] += acc_pr / (double)n_pr;

            w88_eval_freehalf_ir_obs(&B, grp, Ub, ob);
            for (int k = 0; k < 3; k++) out_ir[k*9 + 8] += oa[k] * ob[k];
        }
    }

    double invO = 1.0 / (double)n_outer;
    for (int i = 0; i < 9; i++) { out_fj[i] *= invO; out_fj_avg[i] *= invO; }
    for (int i = 0; i < 27; i++) out_ir[i] *= invO;
    for (int i = 0; i < 3; i++) out_ir_m[i] *= invO;
    free(U); free(Ua); free(Ub); box_free(&B);
}

/* ==================== MODULE 3 (EXP 3): GLOBAL `Exp_fullLG` + EXACT HAAR JACOBIAN HESSIAN ==================== */

/* Exact analytic Hessian of Phi_Jac(A) = -2 log(sin|A|/|A|) on SU(2) applied to v in R^3:
 *   Phi_Jac''(A) v = psi(r) v + (psi'(r)/r) (A . v) A,
 *   psi(r) = 2(1/r^2 - cot(r)/r) >= 2/3,  psi'(r)/r = 2(1/(r^2 sin^2 r) + cot(r)/r^3 - 2/r^4) >= 4/45! */
static inline void w88_apply_haar_jac_hess_su2(const double A[3], const double v[3], double out[3]) {
    double r2 = A[0]*A[0] + A[1]*A[1] + A[2]*A[2];
    double psi, psip_over_r;
    if (r2 < 1e-2) {
        /* Exact Bernoulli expansion on r < 0.1 (error < 4e-15, zero 1/r^4 cancellation!) */
        double r4 = r2 * r2, r6 = r4 * r2, r8 = r4 * r4;
        psi         = (2.0/3.0) + (2.0/45.0)*r2 + (4.0/945.0)*r4 + (2.0/4725.0)*r6 + (4.0/93555.0)*r8;
        psip_over_r = (4.0/45.0) + (16.0/945.0)*r2 + (12.0/4725.0)*r4 + (32.0/93555.0)*r6;
    } else {
        double r = sqrt(r2);
        /* Safe clamp away from exact antipodal singularity r = pi */
        if (r > M_PI - 1e-6) r = M_PI - 1e-6;
        double s = sin(r), c = cos(r);
        double cotr = c / s;
        double inv_r2 = 1.0 / (r * r);
        psi = 2.0 * (inv_r2 - cotr / r);
        psip_over_r = 2.0 * (inv_r2 / (s * s) + cotr * inv_r2 / r - 2.0 * inv_r2 * inv_r2);
    }
    double av = A[0]*v[0] + A[1]*v[1] + A[2]*v[2];
    out[0] = psi * v[0] + psip_over_r * av * A[0];
    out[1] = psi * v[1] + psip_over_r * av * A[1];
    out[2] = psi * v[2] + psip_over_r * av * A[2];
}

/* Exported for Phase 0 ST3 exact FD verification of Hess_A(-2 log(sin|A|/|A|))! */
void wave88_test_haar_jac_hess_st3(const double A[3], const double v[3], double out[3]) {
    w88_apply_haar_jac_hess_su2(A, v, out);
}

/* Global periodic L^4 -> (L/2)^4 SYM79_ISO4D + REGPOLAR(eta) fiber Hessian matvec (divided by b0):
 *   mode_chart == 0: Riem (exact gauge-invariant Levi-Civita Hessian)
 *   mode_chart == 1: Exp_fullLG RAW (exact action Hessian d^2 S(Phi(A))/dA^2 / b0)
 *   mode_chart == 2: Exp_fullLG + exact HaarJac (mode 1 + (1/b0) Hess_A(-2 log(sin|A|/|A|)) on SU(2)!) */
void wave88_global_iso4d_hess_matvec(
    int L, int grp, double b0, double kp_iso, double eta, double xi_gf, int mode_chart,
    const double *U_in, const double *V_in, const double *g0_in,
    const double *v_in, double *w_out
) {
    int base_mode = (mode_chart == 2) ? 1 : mode_chart;
    wave87_global_iso4d_hess_matvec(L, grp, b0, kp_iso, eta, xi_gf, base_mode, U_in, V_in, g0_in, v_in, w_out);

    if (mode_chart == 2 && grp == 0) {
        int E = 4 * L * L * L * L;
        double inv_b = 1.0 / b0;
        for (int e = 0; e < E; e++) {
            G4 Ue = {U_in[4*e], U_in[4*e+1], U_in[4*e+2], U_in[4*e+3]};
            double A[3], hv[3];
            w86_log_chart(0, Ue, A);
            w88_apply_haar_jac_hess_su2(A, v_in + 3*e, hv);
            w_out[3*e + 0] += inv_b * hv[0];
            w_out[3*e + 1] += inv_b * hv[1];
            w_out[3*e + 2] += inv_b * hv[2];
        }
    }
}

/* ==================== MODULE 4 (EXP 4): OPEN-2-SLICE `8+6` 14-LINK + `7x7` SD `S_7` ==================== */

/* Helper: build open-2-slice detour arrays for del_type=0 (temporal 5,5,4,4) or del_type=1 (spatial 4,4,4,4) */
static void w88_slab2_build_detours(
    const slab2_t *S, int del_type,
    int X[4], int n_zcf[4], int n_all[4], int n_pair[4], int Y_all[4][5], int Y_pair[4][3]
) {
    int V3 = S->Ls * S->Ls * S->Ls;
    if (del_type == 0) {
        int s0 = 0, s1 = S->sp_p[4*0 + 1], st1 = V3;
        X[0] = 4*s0 + 0; X[1] = 4*s1 + 0; X[2] = 4*s0 + 1; X[3] = 4*st1 + 1;
        n_zcf[0] = 2; n_zcf[1] = 2; n_zcf[2] = 1; n_zcf[3] = 1;
        n_all[0] = 5; n_all[1] = 5; n_all[2] = 4; n_all[3] = 4;
        n_pair[0] = 3; n_pair[1] = 3; n_pair[2] = 2; n_pair[3] = 2;
        /* Side 0 (tm s0): -1, +2, -2, +3, -3 */
        Y_all[0][0] = 4*S->sp_m[4*s0+1] + 0; Y_all[0][1] = 4*S->sp_p[4*s0+2] + 0;
        Y_all[0][2] = 4*S->sp_m[4*s0+2] + 0; Y_all[0][3] = 4*S->sp_p[4*s0+3] + 0; Y_all[0][4] = 4*S->sp_m[4*s0+3] + 0;
        /* Side 1 (tm s1): +1, -2, +2, +3, -3 */
        Y_all[1][0] = 4*S->sp_p[4*s1+1] + 0; Y_all[1][1] = 4*S->sp_m[4*s1+2] + 0;
        Y_all[1][2] = 4*S->sp_p[4*s1+2] + 0; Y_all[1][3] = 4*S->sp_p[4*s1+3] + 0; Y_all[1][4] = 4*S->sp_m[4*s1+3] + 0;
        /* Side 2 (sp s0): +3, -3, +2, -2 */
        Y_all[2][0] = 4*S->sp_p[4*s0+3] + 1; Y_all[2][1] = 4*S->sp_m[4*s0+3] + 1;
        Y_all[2][2] = 4*S->sp_p[4*s0+2] + 1; Y_all[2][3] = 4*S->sp_m[4*s0+2] + 1;
        /* Side 3 (sp st1): -3, +3, +2, -2 */
        Y_all[3][0] = 4*S->sp_m[4*st1+3] + 1; Y_all[3][1] = 4*S->sp_p[4*st1+3] + 1;
        Y_all[3][2] = 4*S->sp_p[4*st1+2] + 1; Y_all[3][3] = 4*S->sp_m[4*st1+2] + 1;
        /* Exact 8+6 (3,3,2,2): Pair A {0,1} gets coplanar + {+2,-2}; Pair B {2,3} gets {+3,-3} -> 0 cross-pair faces! */
        for (int i = 0; i < 4; i++) for (int k = 0; k < n_pair[i]; k++) Y_pair[i][k] = Y_all[i][k];
    } else {
        int s00 = 0, s02 = S->sp_p[4*0 + 2], s01 = S->sp_p[4*0 + 1];
        X[0] = 4*s00 + 1; X[1] = 4*s02 + 1; X[2] = 4*s00 + 2; X[3] = 4*s01 + 2;
        n_zcf[0] = 2; n_zcf[1] = 2; n_zcf[2] = 2; n_zcf[3] = 1;
        n_all[0] = 4; n_all[1] = 4; n_all[2] = 4; n_all[3] = 4;
        n_pair[0] = 3; n_pair[1] = 3; n_pair[2] = 2; n_pair[3] = 2;
        /* Side 0 (s00, mu=1): -2, +3, -3, +0 */
        Y_all[0][0] = 4*S->sp_m[4*s00+2]+1; Y_all[0][1] = 4*S->sp_p[4*s00+3]+1;
        Y_all[0][2] = 4*S->sp_m[4*s00+3]+1; Y_all[0][3] = 4*S->sp_p[4*s00+0]+1;
        /* Side 1 (s02, mu=1): +2, -3, +3, +0 */
        Y_all[1][0] = 4*S->sp_p[4*s02+2]+1; Y_all[1][1] = 4*S->sp_m[4*s02+3]+1;
        Y_all[1][2] = 4*S->sp_p[4*s02+3]+1; Y_all[1][3] = 4*S->sp_p[4*s02+0]+1;
        /* Side 2 (s00, mu=2): -1, +0, +3, -3 */
        Y_all[2][0] = 4*S->sp_m[4*s00+1]+2; Y_all[2][1] = 4*S->sp_p[4*s00+0]+2;
        Y_all[2][2] = 4*S->sp_p[4*s00+3]+2; Y_all[2][3] = 4*S->sp_m[4*s00+3]+2;
        /* Side 3 (s01, mu=2): +1, +0, +3, -3 (put +0 at index 1 so Pair B {2,3} takes coplanar + {+0}!) */
        Y_all[3][0] = 4*S->sp_p[4*s01+1]+2; Y_all[3][1] = 4*S->sp_p[4*s01+0]+2;
        Y_all[3][2] = 4*S->sp_p[4*s01+3]+2; Y_all[3][3] = 4*S->sp_m[4*s01+3]+2;
        /* Exact 8+6 (3,3,2,2): Pair A {0,1} gets coplanar + {+3,-3}; Pair B {2,3} gets coplanar + {+0} -> 0 cross-pair faces! */
        for (int i = 0; i < 4; i++) for (int k = 0; k < n_pair[i]; k++) Y_pair[i][k] = Y_all[i][k];
    }
}

/* Phase 0 ST4: Deterministic combinatorial census on open 2-slice slab (2 x Ls^3) for del_type=0 & 1!
 * counts_out[0..5] for del_type=0 (temporal); counts_out[6..11] for del_type=1 (spatial):
 *   +0: n_links_pair14 (MUST be 14)   +1: f_ge2_pair14   +2: f_crosspair_pair14 (MUST be 0!)
 *   +3: n_links_zcf    (10 or 11)     +4: f_ge2_zcf      +5: f_crossside_zcf (MUST be 0!) */
void wave88_exp4a_open2slice_census_st4(int Ls, int counts_out[12]) {
    slab2_t S; slab2_init(&S, Ls);
    int V3 = Ls * Ls * Ls;
    static const int PL[6][2] = {{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}};

    for (int dt = 0; dt < 2; dt++) {
        int X[4], n_zcf[4], n_all[4], n_pair[4], Y_all[4][5], Y_pair[4][3];
        w88_slab2_build_detours(&S, dt, X, n_zcf, n_all, n_pair, Y_all, Y_pair);

        int *pair14 = (int*)malloc((size_t)S.E * sizeof(int));
        int *zcf_s  = (int*)malloc((size_t)S.E * sizeof(int));
        for (int e = 0; e < S.E; e++) { pair14[e] = -1; zcf_s[e] = -1; }
        int nl_p = 0, nl_z = 0;
        for (int i = 0; i < 4; i++) {
            int pid = (i < 2) ? 0 : 1;
            if (pair14[X[i]] < 0) { pair14[X[i]] = pid; nl_p++; }
            for (int k = 0; k < n_pair[i]; k++) if (pair14[Y_pair[i][k]] < 0) { pair14[Y_pair[i][k]] = pid; nl_p++; }
            if (zcf_s[X[i]] < 0) { zcf_s[X[i]] = i; nl_z++; }
            for (int k = 0; k < n_zcf[i]; k++) if (zcf_s[Y_all[i][k]] < 0) { zcf_s[Y_all[i][k]] = i; nl_z++; }
        }

        int fp_ge2 = 0, fp_cross = 0, fz_ge2 = 0, fz_cross = 0;
        for (int t = 0; t < 2; t++) for (int x = 0; x < Ls; x++) for (int y = 0; y < Ls; y++) for (int z = 0; z < Ls; z++) {
            int s = t * V3 + (x * Ls + y) * Ls + z;
            for (int pk = 0; pk < 6; pk++) {
                int a = PL[pk][0], d = PL[pk][1];
                if (a == 0 && t == 1) continue; /* no temporal plaquette starting at t=1 */
                if (dt == 0 && s == 0 && pk == 0) continue; /* deleted temporal face */
                if (dt == 1 && s == 0 && pk == 3) continue; /* deleted spatial face */
                int sa = S.sp_p[4*s + a], sd = S.sp_p[4*s + d];
                int es[4] = {4*s+a, 4*sa+d, 4*sd+a, 4*s+d};
                int np = 0, p0 = -1, cp = 0;
                int nz = 0, z0 = -1, cz = 0;
                for (int m = 0; m < 4; m++) {
                    int gp = pair14[es[m]];
                    if (gp >= 0) { np++; if (p0 < 0) p0 = gp; else if (gp != p0) cp = 1; }
                    int gz = zcf_s[es[m]];
                    if (gz >= 0) { nz++; if (z0 < 0) z0 = gz; else if (gz != z0) cz = 1; }
                }
                if (np >= 2) { fp_ge2++; if (cp) fp_cross++; }
                if (nz >= 2) { fz_ge2++; if (cz) fz_cross++; }
            }
        }
        counts_out[6*dt + 0] = nl_p;   counts_out[6*dt + 1] = fp_ge2; counts_out[6*dt + 2] = fp_cross;
        counts_out[6*dt + 3] = nl_z;   counts_out[6*dt + 4] = fz_ge2; counts_out[6*dt + 5] = fz_cross;
        free(pair14); free(zcf_s);
    }
    slab2_free(&S);
}

/* Benchmark exact 8+6 (14-link, 0 cross-pair faces!) & asymmetric zero-cross-face subsets on open 2-slice slab 2xLs^3!
 * out[0..9]:
 *   0: zcf_prodM          1: zcf_M4_avg
 *   2: asym_zcf_prodM     3: asym_zcf_M4_side0   4: asym_zcf_M4_avg
 *   5: p14_pair_norm_prod 6: p14_M4_avg          7: p14_trace
 *   8: p14_EPH2_avg       9: p14_cs_ub */
void run_wave88_exp4a_open2slice_subsets_chain(
    int Ls, double beta, int del_type, int n_therm, int n_meas, int n_skip, int n_gibbs, uint64_t seed, double out[10]
) {
    slab2_t S; slab2_init(&S, Ls);
    int X[4], n_zcf[4], n_all[4], n_pair[4], Y_all[4][5], Y_pair[4][3];
    w88_slab2_build_detours(&S, del_type, X, n_zcf, n_all, n_pair, Y_all, Y_pair);

    G4 *U  = (G4*)malloc((size_t)S.E * sizeof(G4));
    G4 *Uw = (G4*)malloc((size_t)S.E * sizeof(G4));
    rng_t rng; rng_seed(&rng, seed);
    for (int e = 0; e < S.E; e++) U[e] = g_id();
    for (int it = 0; it < n_therm; it++) {
        slab2_sweep(&S, beta, U, del_type, &rng, 0);
        slab2_sweep(&S, beta, U, del_type, &rng, 1);
    }

    int pairA[8] = {X[0], X[1], Y_pair[0][0], Y_pair[0][1], Y_pair[0][2], Y_pair[1][0], Y_pair[1][1], Y_pair[1][2]};
    int pairB[6] = {X[2], X[3], Y_pair[2][0], Y_pair[2][1], Y_pair[3][0], Y_pair[3][1]};
    /* Asymmetric maximal zero-cross-face: temporal (5,1,0,0) -> 6 detours; spatial (4,1,1,1) -> 7 detours (side 0 takes all!) */
    int n_asym[4];
    if (del_type == 0) { n_asym[0] = 5; n_asym[1] = 1; n_asym[2] = 0; n_asym[3] = 0; }
    else               { n_asym[0] = 4; n_asym[1] = 1; n_asym[2] = 1; n_asym[3] = 1; }

    for (int i = 0; i < 10; i++) out[i] = 0.0;
    for (int m = 0; m < n_meas; m++) {
        for (int sk = 0; sk < n_skip; sk++) {
            slab2_sweep(&S, beta, U, del_type, &rng, 0);
            slab2_sweep(&S, beta, U, del_type, &rng, 1);
        }
        /* (1) Symmetric zero-cross-face */
        double zm4 = 0.0, zp = 1.0;
        for (int i = 0; i < 4; i++) {
            G4 M; double lm4, lu2, ls, lph;
            slab2_eval_side_gibbs(&S, beta, U, del_type, X[i], Y_all[i], n_zcf[i], 25, n_gibbs, &rng,
                                  &M, &lm4, &lu2, &ls, &lph);
            zm4 += lm4; zp *= pow(fmax(lm4, 0.0), 0.25);
        }
        out[0] += zp; out[1] += 0.25 * zm4;

        /* (2) Asymmetric zero-cross-face (side 0 gets all detours, others coplanar/0) */
        double am4 = 0.0, ap = 1.0, as0 = 0.0;
        for (int i = 0; i < 4; i++) {
            G4 M; double lm4, lu2, ls, lph;
            if (n_asym[i] == 0) {
                G4 H = slab2_staple_del(&S, beta, U, X[i]/4, X[i]%4, del_type);
                double h = sqrt(H.w*H.w+H.x*H.x+H.y*H.y+H.z*H.z);
                double uh = (h > 1e-12) ? bessel_ratio_cf(1, h) : 0.0;
                lm4 = uh*uh*uh*uh;
            } else {
                slab2_eval_side_gibbs(&S, beta, U, del_type, X[i], Y_all[i], n_asym[i], 25, n_gibbs, &rng,
                                      &M, &lm4, &lu2, &ls, &lph);
            }
            if (i == 0) as0 = lm4;
            am4 += lm4; ap *= pow(fmax(lm4, 0.0), 0.25);
        }
        out[2] += ap; out[3] += as0; out[4] += 0.25 * am4;

        /* (3) Exact 8+6 factorized 14-link subset (0 cross-pair faces!) */
        double A_re[16], A_im[16], B_re[16], B_im[16];
        memset(A_re, 0, sizeof(A_re)); memset(A_im, 0, sizeof(A_im));
        memset(B_re, 0, sizeof(B_re)); memset(B_im, 0, sizeof(B_im));
        G4 M14[4] = {{0,0,0,0},{0,0,0,0},{0,0,0,0},{0,0,0,0}};
        G4 *H14[4];
        for (int i = 0; i < 4; i++) H14[i] = (G4*)malloc((size_t)n_gibbs * sizeof(G4));

        /* Pair A (8 links) */
        memcpy(Uw, U, (size_t)S.E * sizeof(G4));
        for (int it = -30; it < n_gibbs; it++) {
            for (int k = 0; k < 8; k++) {
                int ae = pairA[k];
                G4 K = slab2_staple_del(&S, beta, Uw, ae/4, ae%4, del_type);
                Uw[ae] = g_sample_hb_safe(0, &rng, K);
            }
            if (it >= 0) {
                G4 u0 = Uw[X[0]], u1 = g_inv(0, Uw[X[1]]);
                double r0[4] = {u0.w, u0.y, -u0.y, u0.w}, i0[4] = {u0.z, u0.x, u0.x, -u0.z};
                double r1[4] = {u1.w, u1.y, -u1.y, u1.w}, i1[4] = {u1.z, u1.x, u1.x, -u1.z};
                for (int p = 0; p < 4; p++) for (int q = 0; q < 4; q++) {
                    A_re[4*p+q] += r0[p]*r1[q] - i0[p]*i1[q];
                    A_im[4*p+q] += r0[p]*i1[q] + i0[p]*r1[q];
                }
                for (int j = 0; j < 2; j++) {
                    G4 H = slab2_staple_del(&S, beta, Uw, X[j]/4, X[j]%4, del_type);
                    double h = sqrt(H.w*H.w+H.x*H.x+H.y*H.y+H.z*H.z);
                    double vh = (h > 1e-12) ? (bessel_ratio_cf(1, h)/h) : 0.25;
                    M14[j].w += vh*H.w; M14[j].x += vh*H.x; M14[j].y += vh*H.y; M14[j].z += vh*H.z;
                    H14[j][it] = H;
                }
            }
        }
        /* Pair B (6 links) */
        memcpy(Uw, U, (size_t)S.E * sizeof(G4));
        for (int it = -30; it < n_gibbs; it++) {
            for (int k = 0; k < 6; k++) {
                int ae = pairB[k];
                G4 K = slab2_staple_del(&S, beta, Uw, ae/4, ae%4, del_type);
                Uw[ae] = g_sample_hb_safe(0, &rng, K);
            }
            if (it >= 0) {
                G4 u3 = Uw[X[3]], u2 = g_inv(0, Uw[X[2]]);
                double r3[4] = {u3.w, u3.y, -u3.y, u3.w}, i3[4] = {u3.z, u3.x, u3.x, -u3.z};
                double r2[4] = {u2.w, u2.y, -u2.y, u2.w}, i2[4] = {u2.z, u2.x, u2.x, -u2.z};
                for (int p = 0; p < 4; p++) for (int q = 0; q < 4; q++) {
                    B_re[4*p+q] += r3[p]*r2[q] - i3[p]*i2[q];
                    B_im[4*p+q] += r3[p]*i2[q] + i3[p]*r2[q];
                }
                for (int j = 2; j < 4; j++) {
                    G4 H = slab2_staple_del(&S, beta, Uw, X[j]/4, X[j]%4, del_type);
                    double h = sqrt(H.w*H.w+H.x*H.x+H.y*H.y+H.z*H.z);
                    double vh = (h > 1e-12) ? (bessel_ratio_cf(1, h)/h) : 0.25;
                    M14[j].w += vh*H.w; M14[j].x += vh*H.x; M14[j].y += vh*H.y; M14[j].z += vh*H.z;
                    H14[j][it] = H;
                }
            }
        }
        double invG = 1.0 / (double)n_gibbs;
        for (int i = 0; i < 16; i++) { A_re[i]*=invG; A_im[i]*=invG; B_re[i]*=invG; B_im[i]*=invG; }
        double tr14 = 0.0;
        for (int a=0;a<2;a++) for (int b=0;b<2;b++) for (int c=0;c<2;c++) for (int d=0;d<2;d++) {
            int iA = (a*2+b)*4 + (c*2+d), iB = (b*2+c)*4 + (d*2+a);
            tr14 += 0.5 * (A_re[iA]*B_re[iB] - A_im[iA]*B_im[iB]);
        }
        double nA2 = 0.0, nB2 = 0.0;
        for (int i = 0; i < 16; i++) { nA2 += A_re[i]*A_re[i]+A_im[i]*A_im[i]; nB2 += B_re[i]*B_re[i]+B_im[i]*B_im[i]; }
        double m14_4 = 0.0, ph14 = 0.0;
        for (int i = 0; i < 4; i++) {
            M14[i].w*=invG; M14[i].x*=invG; M14[i].y*=invG; M14[i].z*=invG;
            double m2 = M14[i].w*M14[i].w+M14[i].x*M14[i].x+M14[i].y*M14[i].y+M14[i].z*M14[i].z;
            double mn = sqrt(m2);
            G4 mh = (mn > 1e-14) ? (G4){M14[i].w/mn, M14[i].x/mn, M14[i].y/mn, M14[i].z/mn} : (G4){1,0,0,0};
            m14_4 += m2 * m2;
            double s_ph = 0.0;
            for (int it = 0; it < n_gibbs; it++) {
                G4 H = H14[i][it];
                double h2 = H.w*H.w+H.x*H.x+H.y*H.y+H.z*H.z;
                double hp = H.w*mh.w+H.x*mh.x+H.y*mh.y+H.z*mh.z;
                s_ph += fmax(0.0, h2 - hp*hp);
            }
            ph14 += s_ph * invG;
            free(H14[i]);
        }
        out[5] += 0.5 * sqrt(nA2 * nB2);
        out[6] += 0.25 * m14_4;
        out[7] += tr14;
        out[8] += 0.25 * ph14;
        out[9] += 0.25 * (nA2 + nB2);
    }

    double invM = 1.0 / (double)n_meas;
    for (int i = 0; i < 10; i++) out[i] *= invM;
    free(U); free(Uw); slab2_free(&S);
}

/* Exact 7x7 SD S_7 = (1x1, 1x2, L-bent, 2x2, 1x3, 2x3, 3D-chair) accumulator! */
static void accum_sd7_allgrp_w88(
    const box_t *B, int grp, const G4 *U, double G_acc[49], double v_acc[7], double lp_acc[7]
) {
    static const int PL[6][2] = {{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}};
    int dG = g_dim(grp), dim = B->E * dG;
    double *gs[7];
    for (int a = 0; a < 7; a++) gs[a] = (double*)calloc((size_t)dim, sizeof(double));

    double sum_p = 0.0;
    for (int s = 0; s < B->N; s++) for (int pk = 0; pk < 6; pk++) {
        int mu = PL[pk][0], nu = PL[pk][1];
        int sm = B->nbr_p[4*s+mu], sn = B->nbr_p[4*s+nu];
        int es[4] = {4*s+mu, 4*sm+nu, 4*sn+mu, 4*s+nu};
        int iv[4] = {0, 0, 1, 1};
        G4 L[4], pf[5], sf[5];
        for (int k = 0; k < 4; k++) L[k] = iv[k] ? g_inv(grp, U[es[k]]) : U[es[k]];
        pf[0] = g_id(); for (int k = 0; k < 4; k++) pf[k+1] = g_mul(grp, pf[k], L[k]);
        sf[4] = g_id(); for (int k = 3; k >= 0; k--) sf[k] = g_mul(grp, L[k], sf[k+1]);
        sum_p += pf[4].w;
        for (int k = 0; k < 4; k++) {
            int e = es[k];
            for (int a = 0; a < dG; a++) {
                G4 dL = iv[k] ? g_dleft_inv(grp, a, U[e]) : g_dleft(grp, a, U[e]);
                G4 dW = g_mul(grp, g_mul(grp, pf[k], dL), sf[k+1]);
                gs[0][e*dG + a] += -dW.w;
            }
        }
    }
    double E12 = accum_rect1x2_allgrp_w80(B, grp, 1.0, U, gs[1]);
    double Elb = accum_lbent_allgrp_w81(B, grp, 1.0, U, gs[2]);
    double E22 = accum_sq2x2_allgrp_w83(B, grp, 1.0, U, gs[3]);
    double E13 = accum_rect1x3_allgrp_w85(B, grp, 1.0, U, gs[4]);
    double E23 = accum_rect2x3_allgrp_w85(B, grp, 1.0, U, gs[5]);
    double E3c = accum_chair3d_allgrp_w84(B, grp, 1.0, U, gs[6]);

    double sums[7] = {
        sum_p,
        (double)(12 * B->N) - E12,
        (double)(48 * B->N) - Elb,
        (double)(6  * B->N) - E22,
        (double)(12 * B->N) - E13,
        (double)(12 * B->N) - E23,
        (double)(16 * B->N) - E3c,
    };
    static const int LENS[7] = {4, 6, 6, 8, 8, 10, 6};
    static const double MULT[7] = {6.0, 12.0, 48.0, 6.0, 12.0, 12.0, 16.0};
    for (int a = 0; a < 7; a++) {
        for (int d = a; d < 7; d++) {
            double dot = 0.0;
            for (int i = 0; i < dim; i++) dot += gs[a][i] * gs[d][i];
            G_acc[a*7 + d] += dot;
            if (d != a) G_acc[d*7 + a] += dot;
        }
        v_acc[a]  += (double)(LENS[a] * dG) * sums[a];
        lp_acc[a] += sums[a] / (MULT[a] * (double)B->N);
    }
    for (int a = 0; a < 7; a++) free(gs[a]);
}

/* Phase 0 ST5: Deterministic tiny-angle O(eps) Abelian U(1) 7x7 Gram matrix to verify exact symbolic collinearity! */
void wave88_test_sd7_u1_collinearity_st5(int L, double eps, uint64_t seed, double G7_out[49], double G6_err_out[1]) {
    box_t B; box_init(&B, L);
    G4 *U = (G4*)malloc((size_t)B.E * sizeof(G4));
    rng_t rng; rng_seed(&rng, seed);
    for (int e = 0; e < B.E; e++) {
        double th = eps * (2.0 * rng_uniform(&rng) - 1.0);
        U[e] = (G4){cos(th), sin(th), 0.0, 0.0};
    }
    double v7[7] = {0}, lp7[7] = {0};
    double G6[36] = {0}, v6[6] = {0}, lp6[6] = {0};
    for (int i = 0; i < 49; i++) G7_out[i] = 0.0;
    accum_sd7_allgrp_w88(&B, 1, U, G7_out, v7, lp7);
    accum_sd6_allgrp_w85(&B, 1, U, G6, v6, lp6);
    double max_e = 0.0;
    for (int a = 0; a < 6; a++) for (int d = 0; d < 6; d++) {
        double err = fabs(G7_out[a*7 + d] - G6[a*6 + d]);
        if (err > max_e) max_e = err;
    }
    G6_err_out[0] = max_e;
    free(U); box_free(&B);
}

/* Sample 16^4 -> 8^4 (V_1) SYM79_ISO4D + REGPOLAR(0.05) and accumulate exact 7x7 SD S_7 on V_1! */
void run_wave88_step1_sd7_allgrp(
    int grp, double b0, double kp1, double eta,
    int n_therm, int n_meas, int n_skip, uint64_t seed,
    double G1_out[49], double v1_out[7], double lp1_out[7]
) {
    box_t B16, B8;
    box_init(&B16, 16); box_init(&B8, 8);
    G4 *U0 = (G4*)malloc((size_t)B16.E * sizeof(G4));
    G4 *V1 = (G4*)malloc((size_t)B8.E  * sizeof(G4));
    rng_t rng; rng_seed(&rng, seed);
    for (int e = 0; e < B16.E; e++) U0[e] = g_id();
    for (int it = 0; it < n_therm; it++) {
        sweep_wilson_hb(&B16, grp, b0, U0, &rng, 0);
        if (grp < 2) { sweep_wilson_hb(&B16, grp, b0, U0, &rng, 1); sweep_wilson_hb(&B16, grp, b0, U0, &rng, 1); }
    }
    for (int i = 0; i < 49; i++) G1_out[i] = 0.0;
    for (int i = 0; i < 7;  i++) { v1_out[i] = 0.0; lp1_out[i] = 0.0; }
    for (int m = 0; m < n_meas; m++) {
        for (int sk = 0; sk < n_skip; sk++) {
            sweep_wilson_hb(&B16, grp, b0, U0, &rng, 0);
            if (grp < 2) { sweep_wilson_hb(&B16, grp, b0, U0, &rng, 1); sweep_wilson_hb(&B16, grp, b0, U0, &rng, 1); }
        }
        block_sym79_iso4d_regpolar_pin(&B16, &B8, grp, kp1, eta, U0, V1, &rng, NULL, NULL);
        accum_sd7_allgrp_w88(&B8, grp, V1, G1_out, v1_out, lp1_out);
    }
    double invM = 1.0 / (double)n_meas;
    for (int i = 0; i < 49; i++) G1_out[i] *= invM;
    for (int i = 0; i < 7;  i++) { v1_out[i] *= invM; lp1_out[i] *= invM; }
    free(U0); free(V1); box_free(&B16); box_free(&B8);
}
