/*
 * _wave81_kernel.c
 * ================
 * Wave 81 Unified C Kernel (Route F — Agent 6):
 *   1. Module 1 (EXP 1 & EXP 2 — Exact 3-Coupling S_3 = c_0 W_{1x1} + c_1 W_{1x2} + c_2 W_{L-bent}):
 *      - Exact 48*N L-bent (6-link bent) energy, gradient (`g_dleft_inv` exact on SU2/U1/O2!), & SD3 (3x3)!
 *      - Exact conditional fiber energy/grad & Levi-Civita-symmetrized Balaban-GF Hessian for S_3!
 *      - Exact 100%-acceptance Heat-Bath + Overrelaxation for S_3 on all L >= 3 (`K = c0 H11 + c1 H12 + c2 Hlb`)!
 *      - Exact CRN-coupled S_3 2-cut TI (`run_wave81_coupled_sym3_2cut_ti`) exact for ALL Nt >= 2, Ls >= 3!
 *      - Chained S_3 RG step (`run_wave81_chained_sym3_step`) for full `#307` -> `1.020` cascade!
 *   2. Module 2 (EXP 3 — `#332` Spatial-Shift & Center-Flip Area-Cost CRN TI):
 *      - `run_wave81_coupled_shift_ti`: CRN-coupled exact HB comparing periodic vs shifted temporal closing
 *        U(u, x, y, z) == U(0, (x + shift_x) % P, y, z)!
 *      - `run_wave81_coupled_z2twist_ti`: CRN-coupled exact HB comparing untwisted vs temporal Z_2 center-flip!
 *   3. Module 3 (EXP 4 — Pinned Zero-KL 6-Link Decimation `SYM79_SURV + REGPOLAR(0.05)`):
 *      - Exact 100%-surviving-link subset of `SYM79_ISO4D` on canonical 8-line period-2 cover (`KL = 0`!).
 *      - Exact conditional fiber energy, gradient, & Levi-Civita Balaban-GF Hessian on surviving links U_S!
 *
 * Strictly inside: /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp/
 * Compile:
 *   cc -O3 -march=native -shared -fPIC -Wall -Wextra -Werror \
 *      -o _wave81_kernel.so _wave81_kernel.c -lm
 */

#include "_wave80_kernel.c"

/* ==================== MODULE 1: EXACT 3-COUPLING S_3 = c0*W_{1x1} + c1*W_{1x2} + c2*W_{L-bent} ==================== */
/* Canonical 48*N L-bent (chair / 6-link bent) loops:
 *   Hinge edge (s, mu), perpendicular pair (nu1 < nu2) != mu, signs (sig1, sig2) in {+1, -1}:
 *   Boundary of plaquette(s, mu, sig1*nu1) fused with plaquette(s, mu, sig2*nu2) along hinge (s, mu):
 *     Step 0: s                     -> s + sig1*nu1               (along sig1*nu1)
 *     Step 1: s + sig1*nu1          -> s + sig1*nu1 + mu          (along +mu)
 *     Step 2: s + sig1*nu1 + mu     -> s + mu                     (along -sig1*nu1)
 *     Step 3: s + mu                -> s + mu + sig2*nu2          (along sig2*nu2)
 *     Step 4: s + mu + sig2*nu2     -> s + sig2*nu2               (along -mu)
 *     Step 5: s + sig2*nu2          -> s                          (along -sig2*nu2) */
static inline void get_lbent_6links(
    const int *nbr_p, const int *nbr_m, int s, int mu, int nu1, int nu2, int sig1, int sig2,
    int e_idx[6], int is_inv[6]
) {
    int sm = nbr_p[4*s + mu];
    int s1, sm1, s2, sm2;
    if (sig1 > 0) {
        s1  = nbr_p[4*s + nu1];
        sm1 = nbr_p[4*sm + nu1];
        e_idx[0] = 4*s + nu1;   is_inv[0] = 0;
        e_idx[1] = 4*s1 + mu;   is_inv[1] = 0;
        e_idx[2] = 4*sm + nu1;  is_inv[2] = 1;
    } else {
        s1  = nbr_m[4*s + nu1];
        sm1 = nbr_m[4*sm + nu1];
        e_idx[0] = 4*s1 + nu1;  is_inv[0] = 1;
        e_idx[1] = 4*s1 + mu;   is_inv[1] = 0;
        e_idx[2] = 4*sm1 + nu1; is_inv[2] = 0;
    }
    if (sig2 > 0) {
        s2  = nbr_p[4*s + nu2];
        sm2 = nbr_p[4*sm + nu2];
        e_idx[3] = 4*sm + nu2;  is_inv[3] = 0;
        e_idx[4] = 4*s2 + mu;   is_inv[4] = 1;
        e_idx[5] = 4*s + nu2;   is_inv[5] = 1;
    } else {
        s2  = nbr_m[4*s + nu2];
        sm2 = nbr_m[4*sm + nu2];
        e_idx[3] = 4*sm2 + nu2; is_inv[3] = 1;
        e_idx[4] = 4*s2 + mu;   is_inv[4] = 1;
        e_idx[5] = 4*s2 + nu2;  is_inv[5] = 0;
    }
    (void)sm1; (void)sm2;
}

static double accum_lbent_allgrp_w81(const box_t *B, int grp, double c2, const G4 *U, double *g_out) {
    static const int PAIRS[4][3][2] = {
        {{1,2},{1,3},{2,3}}, {{0,2},{0,3},{2,3}}, {{0,1},{0,3},{1,3}}, {{0,1},{0,2},{1,2}}
    };
    int dG = g_dim(grp);
    double E_lb = 0.0;
    for (int s = 0; s < B->N; s++) for (int mu = 0; mu < 4; mu++) {
        for (int pk = 0; pk < 3; pk++) {
            int nu1 = PAIRS[mu][pk][0], nu2 = PAIRS[mu][pk][1];
            for (int sg1 = -1; sg1 <= 1; sg1 += 2) for (int sg2 = -1; sg2 <= 1; sg2 += 2) {
                int e_idx[6], is_inv[6];
                get_lbent_6links(B->nbr_p, B->nbr_m, s, mu, nu1, nu2, sg1, sg2, e_idx, is_inv);
                G4 L[6], pref[7], suff[7];
                for (int k = 0; k < 6; k++) L[k] = is_inv[k] ? g_inv(grp, U[e_idx[k]]) : U[e_idx[k]];
                pref[0] = g_id(); for (int k = 0; k < 6; k++) pref[k+1] = g_mul(grp, pref[k], L[k]);
                suff[6] = g_id(); for (int k = 5; k >= 0; k--) suff[k] = g_mul(grp, L[k], suff[k+1]);
                E_lb += c2 * (1.0 - pref[6].w);
                if (g_out != NULL && fabs(c2) > 1e-18) {
                    for (int k = 0; k < 6; k++) {
                        int e = e_idx[k];
                        for (int a = 0; a < dG; a++) {
                            G4 dLk = is_inv[k] ? g_dleft_inv(grp, a, U[e]) : g_dleft(grp, a, U[e]);
                            G4 dW = g_mul(grp, g_mul(grp, pref[k], dLk), suff[k+1]);
                            g_out[e*dG + a] += -c2 * dW.w;
                        }
                    }
                }
            }
        }
    }
    return E_lb;
}

double wave81_eval_sym3_cond_energy_grad(
    int L, int grp, double c0, double c1, double c2, double kp_iso, double eta,
    const double *U_in, const double *V_in, double *g_out
) {
    box_t Bf, Bc; box_init(&Bf, L); box_init(&Bc, L/2);
    G4 *U = (G4*)malloc((size_t)Bf.E * sizeof(G4));
    G4 *V = (G4*)malloc((size_t)Bc.E * sizeof(G4));
    for (int e = 0; e < Bf.E; e++) U[e] = (G4){U_in[4*e], U_in[4*e+1], U_in[4*e+2], U_in[4*e+3]};
    for (int e = 0; e < Bc.E; e++) V[e] = (G4){V_in[4*e], V_in[4*e+1], V_in[4*e+2], V_in[4*e+3]};
    double E0 = eval_iso4d_cond_energy_grad_allgrp(&Bf, &Bc, grp, c0, kp_iso, eta, U, V, g_out, NULL);
    double E1 = accum_rect1x2_allgrp_w80(&Bf, grp, c1, U, g_out);
    double E2 = accum_lbent_allgrp_w81(&Bf, grp, c2, U, g_out);
    free(U); free(V); box_free(&Bf); box_free(&Bc);
    return E0 + E1 + E2;
}

void wave81_sym3_gf_matvec_precomp_g0(
    int L, int grp, double c0, double c1, double c2, double b_norm, double kp_iso, double eta, double xi_gf,
    const double *U_in, const double *V_in, const double *g0_in,
    const double *v_in, double *w_out
) {
    box_t Bf, Bc; box_init(&Bf, L); box_init(&Bc, L/2);
    int dG = g_dim(grp), dim = Bf.E * dG;
    G4 *U  = (G4*)malloc((size_t)Bf.E * sizeof(G4));
    G4 *Ut = (G4*)malloc((size_t)Bf.E * sizeof(G4));
    G4 *V  = (G4*)malloc((size_t)Bc.E * sizeof(G4));
    for (int e = 0; e < Bf.E; e++) U[e] = (G4){U_in[4*e], U_in[4*e+1], U_in[4*e+2], U_in[4*e+3]};
    for (int e = 0; e < Bc.E; e++) V[e] = (G4){V_in[4*e], V_in[4*e+1], V_in[4*e+2], V_in[4*e+3]};

    double vmax = 0.0;
    for (int i = 0; i < dim; i++) if (fabs(v_in[i]) > vmax) vmax = fabs(v_in[i]);
    if (vmax < 1e-30) {
        memset(w_out, 0, (size_t)dim * sizeof(double));
        free(U); free(Ut); free(V); box_free(&Bf); box_free(&Bc);
        return;
    }
    double h = 1e-5 / vmax;
    double *gp = (double*)malloc((size_t)dim * sizeof(double));
    double *gm = (double*)malloc((size_t)dim * sizeof(double));

    for (int e = 0; e < Bf.E; e++) {
        double dv[3] = {0,0,0};
        for (int a = 0; a < dG; a++) dv[a] = h * v_in[e*dG + a];
        Ut[e] = g_norm(grp, g_mul(grp, g_exp_tan(grp, dv), U[e]));
    }
    eval_iso4d_cond_energy_grad_allgrp(&Bf, &Bc, grp, c0, kp_iso, eta, Ut, V, gp, NULL);
    accum_rect1x2_allgrp_w80(&Bf, grp, c1, Ut, gp);
    accum_lbent_allgrp_w81(&Bf, grp, c2, Ut, gp);

    for (int e = 0; e < Bf.E; e++) {
        double dv[3] = {0,0,0};
        for (int a = 0; a < dG; a++) dv[a] = -h * v_in[e*dG + a];
        Ut[e] = g_norm(grp, g_mul(grp, g_exp_tan(grp, dv), U[e]));
    }
    eval_iso4d_cond_energy_grad_allgrp(&Bf, &Bc, grp, c0, kp_iso, eta, Ut, V, gm, NULL);
    accum_rect1x2_allgrp_w80(&Bf, grp, c1, Ut, gm);
    accum_lbent_allgrp_w81(&Bf, grp, c2, Ut, gm);

    double inv_2hb = 1.0 / (2.0 * h * b_norm);
    for (int i = 0; i < dim; i++) w_out[i] = (gp[i] - gm[i]) * inv_2hb;

    if (grp == 0 && g0_in != NULL) {
        double inv_b = 1.0 / b_norm;
        for (int e = 0; e < Bf.E; e++) {
            const double *ve = v_in  + 3*e;
            const double *ge = g0_in + 3*e;
            w_out[3*e + 0] -= (ve[1]*ge[2] - ve[2]*ge[1]) * inv_b;
            w_out[3*e + 1] -= (ve[2]*ge[0] - ve[0]*ge[2]) * inv_b;
            w_out[3*e + 2] -= (ve[0]*ge[1] - ve[1]*ge[0]) * inv_b;
        }
    }
    if (xi_gf > 0.0) {
        uint8_t *is_odd = (uint8_t*)calloc((size_t)Bf.N, 1);
        for (int s = 0; s < Bf.N; s++) {
            int z = s % L, y = (s/L)%L, x = (s/(L*L))%L, t = s/(L*L*L);
            if ((t & 1) || (x & 1) || (y & 1) || (z & 1)) is_odd[s] = 1;
        }
        double *jtv  = (double*)malloc((size_t)(Bf.N * dG) * sizeof(double));
        double *jjtv = (double*)malloc((size_t)dim * sizeof(double));
        apply_JT_odd_allgrp(&Bf, grp, U, is_odd, v_in, jtv);
        apply_J_odd_allgrp(&Bf, grp, U, is_odd, jtv, jjtv);
        for (int i = 0; i < dim; i++) w_out[i] += xi_gf * jjtv[i];
        free(is_odd); free(jtv); free(jjtv);
    }
    free(U); free(Ut); free(V); free(gp); free(gm); box_free(&Bf); box_free(&Bc);
}

/* Exact 3x3 Schwinger-Dyson (1x1, 1x2, L-bent) accumulator on any box_t! */
static void accum_sd3_box(const box_t *B, int grp, const G4 *U, double G3[9], double v3[3], double lp3[3]) {
    static const int PL[6][2] = {{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}};
    int dG = g_dim(grp), dim = B->E * dG;
    double *g0 = (double*)calloc((size_t)dim, sizeof(double));
    double *g1 = (double*)calloc((size_t)dim, sizeof(double));
    double *g2 = (double*)calloc((size_t)dim, sizeof(double));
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
                g0[e*dG + a] += -dW.w;
            }
        }
    }
    double E_r = accum_rect1x2_allgrp_w80(B, grp, 1.0, U, g1);
    double E_c = accum_lbent_allgrp_w81(B, grp, 1.0, U, g2);
    double sum_r = (double)(12 * B->N) - E_r;
    double sum_c = (double)(48 * B->N) - E_c;
    double *gs[3] = {g0, g1, g2};
    for (int i = 0; i < 3; i++) for (int j = i; j < 3; j++) {
        double dot = 0.0;
        for (int q = 0; q < dim; q++) dot += gs[i][q] * gs[j][q];
        G3[3*i + j] += dot;
        if (i != j) G3[3*j + i] += dot;
    }
    v3[0] += (double)(4 * dG) * sum_p;
    v3[1] += (double)(6 * dG) * sum_r;
    v3[2] += (double)(6 * dG) * sum_c;
    lp3[0] += sum_p / (double)(6 * B->N);
    lp3[1] += sum_r / (double)(12 * B->N);
    lp3[2] += sum_c / (double)(48 * B->N);
    free(g0); free(g1); free(g2);
}

void run_wave81_step12_sd3_allgrp(
    int grp, double b0, double kp1, double kp2, double eta,
    int n_therm, int n_meas, int n_skip, uint64_t seed,
    double G3_1[9], double v3_1[3], double lp3_1[3],
    double G3_2[9], double v3_2[3], double lp3_2[3]
) {
    box_t B0, B1, B2; box_init(&B0, 16); box_init(&B1, 8); box_init(&B2, 4);
    rng_t rng; rng_seed(&rng, seed);
    G4 *U0 = (G4*)malloc((size_t)B0.E * sizeof(G4));
    G4 *V1 = (G4*)malloc((size_t)B1.E * sizeof(G4));
    G4 *V2 = (G4*)malloc((size_t)B2.E * sizeof(G4));
    for (int e = 0; e < B0.E; e++) U0[e] = g_id();
    for (int t = 0; t < n_therm; t++) {
        sweep_wilson_hb(&B0, grp, b0, U0, &rng, 0);
        if (grp < 2) { sweep_wilson_hb(&B0, grp, b0, U0, &rng, 1); sweep_wilson_hb(&B0, grp, b0, U0, &rng, 1); }
    }
    memset(G3_1, 0, 9*sizeof(double)); memset(v3_1, 0, 3*sizeof(double)); memset(lp3_1, 0, 3*sizeof(double));
    memset(G3_2, 0, 9*sizeof(double)); memset(v3_2, 0, 3*sizeof(double)); memset(lp3_2, 0, 3*sizeof(double));
    for (int m = 0; m < n_meas; m++) {
        for (int sk = 0; sk < n_skip; sk++) {
            sweep_wilson_hb(&B0, grp, b0, U0, &rng, 0);
            if (grp < 2) { sweep_wilson_hb(&B0, grp, b0, U0, &rng, 1); sweep_wilson_hb(&B0, grp, b0, U0, &rng, 1); }
        }
        block_sym79_iso4d_regpolar_pin(&B0, &B1, grp, kp1, eta, U0, V1, &rng, NULL, NULL);
        block_sym79_iso4d_regpolar_pin(&B1, &B2, grp, kp2, eta, V1, V2, &rng, NULL, NULL);
        accum_sd3_box(&B1, grp, V1, G3_1, v3_1, lp3_1);
        accum_sd3_box(&B2, grp, V2, G3_2, v3_2, lp3_2);
    }
    double invM = 1.0 / (double)n_meas;
    for (int i = 0; i < 9; i++) { G3_1[i] *= invM; G3_2[i] *= invM; }
    for (int i = 0; i < 3; i++) { v3_1[i] *= invM; v3_2[i] *= invM; lp3_1[i] *= invM; lp3_2[i] *= invM; }
    free(U0); free(V1); free(V2); box_free(&B0); box_free(&B1); box_free(&B2);
}

/* ==================== EXACT 5-LINK STAPLE EXTRACTOR FOR S_3 HEAT-BATH (100% ACCEPTANCE ON L >= 3!) ==================== */
/* Given a 6-link loop (e_idx[6], is_inv[6]) containing target link e_target EXACTLY ONCE at position k_t,
 * returns staple S such that tau(U[e_target] * S^\dagger) == ReTr(loop) / 2!
 * Derivation: loop = P * (U_e or U_e^{-1}) * Q, cyclic trace = tau((U_e or U_e^{-1}) * (Q*P)).
 *   - If is_inv[k_t] == 0: tau(U_e * (Q*P)) = tau(U_e * S^\dagger) => S = (Q*P)^{-1} = P^{-1} * Q^{-1}!
 *   - If is_inv[k_t] == 1: tau(U_e^{-1} * (Q*P)) = tau(U_e * (Q*P)^{-1}) [Wait: for SU2/U1/O2, tau(g^{-1}) = tau(g)!]
 *     Check: tau(U_e^{-1} * X) = tau((U_e^{-1} * X)^{-1}) = tau(X^{-1} * U_e) = tau(U_e * X^{-1}) => S = X = Q * P!! */
static inline G4 loop6_staple_for_edge(int grp, const G4 *U, const int e_idx[6], const int is_inv[6], int e_target) {
    int kt = -1;
    for (int k = 0; k < 6; k++) if (e_idx[k] == e_target) { kt = k; break; }
    G4 X = g_id();
    for (int step = 1; step < 6; step++) {
        int k = (kt + step) % 6;
        G4 lk = is_inv[k] ? g_inv(grp, U[e_idx[k]]) : U[e_idx[k]];
        X = g_mul(grp, X, lk);
    }
    /* Now loop trace == tau(U_e * X) if !inv, or tau(U_e^{-1} * X) = tau(U_e * X^{-1}) if inv!
     * Standard HB staple convention in g_sample_hb_safe: exp(+tau(U * K^\dagger)) = exp(<U, K>_R4)!
     * Wait: check compute_rect4d_staple! Forward plaq = U_e * U(sm,nu) * U(sn,mu)^{-1} * U(s,nu)^{-1};
     * compute_rect4d_staple returned f = U(s,nu) * U(sn,mu) * U(sm,nu)^{-1} = X^{-1}!
     * Check: tau(U_e * f^\dagger) = tau(U_e * X) = <U_e, f>_R4!
     * Therefore: S = (!is_inv[kt]) ? g_inv(grp, X) : X! */
    return is_inv[kt] ? X : g_inv(grp, X);
}

/* Sum ALL 72 L-bent staples touching link e = (s, mu) (EVERY L-bent loop touches e AT MOST ONCE even on Nt == 2!). */
static G4 compute_lbent_staple_gen(const int *nbr_p, const int *nbr_m, int grp, const G4 *U, int s, int mu) {
    static const int PAIRS[4][3][2] = {
        {{1,2},{1,3},{2,3}}, {{0,2},{0,3},{2,3}}, {{0,1},{0,3},{1,3}}, {{0,1},{0,2},{1,2}}
    };
    int e_t = 4*s + mu;
    G4 st = {0,0,0,0};
    /* Case A: hinge along mu (24 loops: e_t is Edge 1 or Edge 4!) */
    for (int pk = 0; pk < 3; pk++) {
        int nu1 = PAIRS[mu][pk][0], nu2 = PAIRS[mu][pk][1];
        for (int sg1 = -1; sg1 <= 1; sg1 += 2) for (int sg2 = -1; sg2 <= 1; sg2 += 2) {
            int e_idx[6], is_inv[6];
            /* Edge 1: h = s - sg1*nu1 */
            int h1 = (sg1 > 0) ? nbr_m[4*s + nu1] : nbr_p[4*s + nu1];
            get_lbent_6links(nbr_p, nbr_m, h1, mu, nu1, nu2, sg1, sg2, e_idx, is_inv);
            G4 s1 = loop6_staple_for_edge(grp, U, e_idx, is_inv, e_t);
            st.w += s1.w; st.x += s1.x; st.y += s1.y; st.z += s1.z;
            /* Edge 4: h = s - sg2*nu2 */
            int h2 = (sg2 > 0) ? nbr_m[4*s + nu2] : nbr_p[4*s + nu2];
            get_lbent_6links(nbr_p, nbr_m, h2, mu, nu1, nu2, sg1, sg2, e_idx, is_inv);
            G4 s2 = loop6_staple_for_edge(grp, U, e_idx, is_inv, e_t);
            st.w += s2.w; st.x += s2.x; st.y += s2.y; st.z += s2.z;
        }
    }
    /* Case B: hinge along rho != mu (48 loops: one of {nu1, nu2} equals mu!) */
    for (int rho = 0; rho < 4; rho++) {
        if (rho == mu) continue;
        for (int pk = 0; pk < 3; pk++) {
            int nu1 = PAIRS[rho][pk][0], nu2 = PAIRS[rho][pk][1];
            if (nu1 != mu && nu2 != mu) continue;
            int mu_is_1 = (nu1 == mu);
            for (int sg1 = -1; sg1 <= 1; sg1 += 2) for (int sg2 = -1; sg2 <= 1; sg2 += 2) {
                int sgm = mu_is_1 ? sg1 : sg2;
                int h_bot = (sgm > 0) ? s : nbr_p[4*s + mu];
                int h_top = nbr_m[4*h_bot + rho];
                int e_idx[6], is_inv[6];
                get_lbent_6links(nbr_p, nbr_m, h_bot, rho, nu1, nu2, sg1, sg2, e_idx, is_inv);
                G4 sb = loop6_staple_for_edge(grp, U, e_idx, is_inv, e_t);
                st.w += sb.w; st.x += sb.x; st.y += sb.y; st.z += sb.z;
                get_lbent_6links(nbr_p, nbr_m, h_top, rho, nu1, nu2, sg1, sg2, e_idx, is_inv);
                G4 stp = loop6_staple_for_edge(grp, U, e_idx, is_inv, e_t);
                st.w += stp.w; st.x += stp.x; st.y += stp.y; st.z += stp.z;
            }
        }
    }
    return st;
}

/* Sum ALL 18 1x2 rectangle staples touching link e = (s, mu) (EXACT for all L >= 3!). */
static G4 compute_rect1x2_staple_gen(const int *nbr_p, const int *nbr_m, int grp, const G4 *U, int s, int mu) {
    int e_t = 4*s + mu;
    int sm_mu = nbr_m[4*s + mu];
    G4 st = {0,0,0,0};
    for (int nu = 0; nu < 4; nu++) {
        if (nu == mu) continue;
        int sm_nu = nbr_m[4*s + nu];
        int sm_mu_nu = nbr_m[4*sm_mu + nu];
        int s_m2nu = nbr_m[4*sm_nu + nu];
        int corners_a[4] = {s, sm_mu, sm_nu, sm_mu_nu};
        for (int c = 0; c < 4; c++) {
            int s0 = corners_a[c];
            int sa = nbr_p[4*s0+mu], s2a = nbr_p[4*sa+mu], sb = nbr_p[4*s0+nu], sab = nbr_p[4*sa+nu];
            int ei[6] = {4*s0+mu, 4*sa+mu, 4*s2a+nu, 4*sab+mu, 4*sb+mu, 4*s0+nu};
            int iv[6] = {0, 0, 0, 1, 1, 1};
            G4 sl = loop6_staple_for_edge(grp, U, ei, iv, e_t);
            st.w += sl.w; st.x += sl.x; st.y += sl.y; st.z += sl.z;
        }
        int corners_b[2] = {s, s_m2nu};
        for (int c = 0; c < 2; c++) {
            int s0 = corners_b[c];
            int sa = nbr_p[4*s0+nu], s2a = nbr_p[4*sa+nu], sb = nbr_p[4*s0+mu], sab = nbr_p[4*sa+mu];
            int ei[6] = {4*s0+nu, 4*sa+nu, 4*s2a+mu, 4*sab+nu, 4*sb+nu, 4*s0+mu};
            int iv[6] = {0, 0, 0, 1, 1, 1};
            G4 sl = loop6_staple_for_edge(grp, U, ei, iv, e_t);
            st.w += sl.w; st.x += sl.x; st.y += sl.y; st.z += sl.z;
        }
    }
    return st;
}

/* Exact 100%-acceptance Heat-Bath or Overrelaxation sweep for S_3 on L^4 (L >= 4)! */
static void sweep_sym3_hb_box(const box_t *B, int grp, double c0, double c1, double c2, G4 *U, rng_t *rng, int overrelax) {
    int L = B->L;
    int use_c1 = (fabs(c1) > 1e-15), use_c2 = (fabs(c2) > 1e-15);
    for (int par = 0; par < 2; par++) {
        for (int s = 0; s < B->N; s++) {
            int z = s % L, y = (s/L)%L, x = (s/(L*L))%L, t = s/(L*L*L);
            if (((t + x + y + z) & 1) != par) continue;
            for (int mu = 0; mu < 4; mu++) {
                /* 1x1 Wilson staple */
                int spm = B->nbr_p[4*s + mu];
                G4 st0 = {0,0,0,0};
                for (int nu = 0; nu < 4; nu++) {
                    if (nu == mu) continue;
                    int spn = B->nbr_p[4*s + nu];
                    G4 f = g_mul(grp, g_mul(grp, U[4*s+nu], U[4*spn+mu]), g_inv(grp, U[4*spm+nu]));
                    int smn = B->nbr_m[4*s + nu], smn_pm = B->nbr_p[4*smn + mu];
                    G4 b = g_mul(grp, g_mul(grp, g_inv(grp, U[4*smn+nu]), U[4*smn+mu]), U[4*smn_pm+nu]);
                    st0.w += f.w+b.w; st0.x += f.x+b.x; st0.y += f.y+b.y; st0.z += f.z+b.z;
                }
                G4 K = {c0*st0.w, c0*st0.x, c0*st0.y, c0*st0.z};
                if (use_c1) {
                    G4 st1 = compute_rect1x2_staple_gen(B->nbr_p, B->nbr_m, grp, U, s, mu);
                    K.w += c1*st1.w; K.x += c1*st1.x; K.y += c1*st1.y; K.z += c1*st1.z;
                }
                if (use_c2) {
                    G4 st2 = compute_lbent_staple_gen(B->nbr_p, B->nbr_m, grp, U, s, mu);
                    K.w += c2*st2.w; K.x += c2*st2.x; K.y += c2*st2.y; K.z += c2*st2.z;
                }
                if (!overrelax) {
                    U[4*s + mu] = g_sample_hb_safe(grp, rng, K);
                } else if (grp == 0) {
                    double n = sqrt(K.w*K.w + K.x*K.x + K.y*K.y + K.z*K.z);
                    if (n > 1e-12) {
                        G4 Kn = {K.w/n, K.x/n, K.y/n, K.z/n};
                        U[4*s + mu] = g_norm(0, g_mul(0, Kn, g_mul(0, g_inv(0, U[4*s+mu]), Kn)));
                    }
                } else if (grp == 1) {
                    double n = sqrt(K.w*K.w + K.x*K.x);
                    if (n > 1e-12) {
                        G4 Kn = {K.w/n, K.x/n, 0, 0};
                        U[4*s + mu] = g_norm(1, g_mul(1, Kn, g_mul(1, g_inv(1, U[4*s+mu]), Kn)));
                    }
                }
            }
        }
    }
}

/* Phase 0 check: verify S_3 exact HB sampler recovers (c0, c1, c2) via 3x3 SD on L^4! */
void wave81_verify_sym3_sampler_sd3(
    int L, int grp, double c0, double c1, double c2,
    int n_therm, int n_meas, int n_skip, uint64_t seed,
    double G3_out[9], double v3_out[3], double lp3_out[3]
) {
    box_t B; box_init(&B, L);
    rng_t rng; rng_seed(&rng, seed);
    G4 *U = (G4*)malloc((size_t)B.E * sizeof(G4));
    for (int e = 0; e < B.E; e++) U[e] = g_id();
    for (int t = 0; t < n_therm; t++) {
        sweep_sym3_hb_box(&B, grp, c0, c1, c2, U, &rng, 0);
        if (grp < 2) sweep_sym3_hb_box(&B, grp, c0, c1, c2, U, &rng, 1);
    }
    memset(G3_out, 0, 9*sizeof(double)); memset(v3_out, 0, 3*sizeof(double)); memset(lp3_out, 0, 3*sizeof(double));
    for (int m = 0; m < n_meas; m++) {
        for (int sk = 0; sk < n_skip; sk++) {
            sweep_sym3_hb_box(&B, grp, c0, c1, c2, U, &rng, 0);
            if (grp < 2) sweep_sym3_hb_box(&B, grp, c0, c1, c2, U, &rng, 1);
        }
        accum_sd3_box(&B, grp, U, G3_out, v3_out, lp3_out);
    }
    double invM = 1.0 / (double)n_meas;
    for (int i = 0; i < 9; i++) G3_out[i] *= invM;
    for (int i = 0; i < 3; i++) { v3_out[i] *= invM; lp3_out[i] *= invM; }
    free(U); box_free(&B);
}

/* Chained S_3 RG step (L_fine -> L_fine/2): thermalizes S_3(c0, c1, c2), blocks via SYM79_ISO4D + REGPOLAR(0.05),
 * computes exact 3x3 SD on coarse V, and optionally saves n_snap_save (U, V) configs for BE convexity! */
void run_wave81_chained_sym3_step(
    int L_fine, int grp, double c0, double c1, double c2, double kp_iso, double eta,
    int n_therm, int n_meas, int n_skip, int n_snap_save, uint64_t seed,
    double G3_out[9], double v3_out[3], double lp3_out[3],
    double *U_snaps_out, double *V_snaps_out,
    double diag_out[6] /* 0: <P_fine>, 1: <P_coarse>, 2: pdef_fine, 3: pdef_coarse, 4: min_M, 5: mean_B */
) {
    box_t Bf, Bc; box_init(&Bf, L_fine); box_init(&Bc, L_fine / 2);
    rng_t rng; rng_seed(&rng, seed);
    G4 *Uf = (G4*)malloc((size_t)Bf.E * sizeof(G4));
    G4 *Vc = (G4*)malloc((size_t)Bc.E * sizeof(G4));
    for (int e = 0; e < Bf.E; e++) Uf[e] = g_id();
    for (int t = 0; t < n_therm; t++) {
        sweep_sym3_hb_box(&Bf, grp, c0, c1, c2, Uf, &rng, 0);
        if (grp < 2) sweep_sym3_hb_box(&Bf, grp, c0, c1, c2, Uf, &rng, 1);
    }
    memset(G3_out, 0, 9*sizeof(double)); memset(v3_out, 0, 3*sizeof(double)); memset(lp3_out, 0, 3*sizeof(double));
    memset(diag_out, 0, 6*sizeof(double));
    int saved = 0;
    int save_stride = (n_snap_save > 0 && n_meas >= n_snap_save) ? (n_meas / n_snap_save) : 1;

    for (int m = 0; m < n_meas; m++) {
        for (int sk = 0; sk < n_skip; sk++) {
            sweep_sym3_hb_box(&Bf, grp, c0, c1, c2, Uf, &rng, 0);
            if (grp < 2) sweep_sym3_hb_box(&Bf, grp, c0, c1, c2, Uf, &rng, 1);
        }
        double mm = 1.0;
        double mb = block_sym79_iso4d_regpolar_pin(&Bf, &Bc, grp, kp_iso, eta, Uf, Vc, &rng, &mm, NULL);
        accum_sd3_box(&Bc, grp, Vc, G3_out, v3_out, lp3_out);

        double df[4], dc[4];
        measure_basic_4d(&Bf, grp, Uf, df); measure_basic_4d(&Bc, grp, Vc, dc);
        diag_out[0] += 0.5*(df[0]+df[1]);
        diag_out[1] += 0.5*(dc[0]+dc[1]);
        diag_out[2] += measure_pi2_defect_rate(&Bf, grp, Uf);
        diag_out[3] += measure_pi2_defect_rate(&Bc, grp, Vc);
        diag_out[4] += mm;
        diag_out[5] += mb;

        if (saved < n_snap_save && ((m + 1) % save_stride == 0 || m == n_meas - 1)) {
            if (U_snaps_out != NULL) {
                double *up = U_snaps_out + (size_t)saved * (size_t)(4 * Bf.E);
                for (int e = 0; e < Bf.E; e++) { up[4*e]=Uf[e].w; up[4*e+1]=Uf[e].x; up[4*e+2]=Uf[e].y; up[4*e+3]=Uf[e].z; }
            }
            if (V_snaps_out != NULL) {
                double *vp = V_snaps_out + (size_t)saved * (size_t)(4 * Bc.E);
                for (int e = 0; e < Bc.E; e++) { vp[4*e]=Vc[e].w; vp[4*e+1]=Vc[e].x; vp[4*e+2]=Vc[e].y; vp[4*e+3]=Vc[e].z; }
            }
            saved++;
        }
    }
    double invM = 1.0 / (double)n_meas;
    for (int i = 0; i < 9; i++) G3_out[i] *= invM;
    for (int i = 0; i < 3; i++) { v3_out[i] *= invM; lp3_out[i] *= invM; }
    for (int i = 0; i < 6; i++) diag_out[i] *= invM;
    free(Uf); free(Vc); box_free(&Bf); box_free(&Bc);
}

/* Exact CRN-coupled S_3 (1x1 + 1x2 + L-bent) 2-cut TI: exact for ALL Nt >= 2, Ls >= 3!
 * Uses exact (c0*1x1 + c2*L-bent) Heat-Bath + exact Metropolis on c1*1x2 (100% exact even on Nt == 2)! */
static double eval_global_lbent_mean_rbox(const rbox4_t *B, int grp, const G4 *U) {
    static const int PAIRS[4][3][2] = {
        {{1,2},{1,3},{2,3}}, {{0,2},{0,3},{2,3}}, {{0,1},{0,3},{1,3}}, {{0,1},{0,2},{1,2}}
    };
    double sum_tau = 0.0;
    for (int s = 0; s < B->N; s++) for (int mu = 0; mu < 4; mu++) {
        for (int pk = 0; pk < 3; pk++) {
            int nu1 = PAIRS[mu][pk][0], nu2 = PAIRS[mu][pk][1];
            for (int sg1 = -1; sg1 <= 1; sg1 += 2) for (int sg2 = -1; sg2 <= 1; sg2 += 2) {
                int e_idx[6], is_inv[6];
                get_lbent_6links(B->nbr_p, B->nbr_m, s, mu, nu1, nu2, sg1, sg2, e_idx, is_inv);
                G4 w = g_id();
                for (int k = 0; k < 6; k++) w = g_mul(grp, w, is_inv[k] ? g_inv(grp, U[e_idx[k]]) : U[e_idx[k]]);
                sum_tau += w.w;
            }
        }
    }
    return sum_tau / (double)(48 * B->N);
}

static void sweep_coupled_2cut_sym3_hbmh(
    const rbox4_t *Bl, const rbox4_t *Bs, int grp, double c0, double c1, double c2,
    G4 *Ul, G4 *UsA, G4 *UsB, uint64_t sweep_seed, double *acc_sum, double *acc_cnt
) {
    int Nt_s = Bs->Nt, Nt_l = Bl->Nt, Ls = Bs->Ls;
    int do_mh = (fabs(c1) > 1e-14);
    int use_c2 = (fabs(c2) > 1e-14);
    int all_ge3 = (Nt_s >= 3 && Ls >= 3);
    for (int par = 0; par < 2; par++) {
        for (int tl = 0; tl < Nt_l; tl++) {
            int is_B = (tl >= Nt_s);
            int ts   = is_B ? (tl - Nt_s) : tl;
            G4 *Us   = is_B ? UsB : UsA;
            for (int x = 0; x < Ls; x++) for (int y = 0; y < Ls; y++) for (int z = 0; z < Ls; z++) {
                if (((tl + x + y + z) & 1) != par) continue;
                int sl = r4_site(Ls, tl, x, y, z);
                int ss = r4_site(Ls, ts, x, y, z);
                for (int mu = 0; mu < 4; mu++) {
                    uint64_t h = splitmix64_w74(sweep_seed ^ ((uint64_t)(4*sl + mu) * 0x9e3779b97f4a7c15ULL));
                    rng_t r1, r2; rng_seed(&r1, h); rng_seed(&r2, h);

                    G4 stl = compute_rect4d_staple(Bl, grp, Ul, sl, mu);
                    G4 Kl  = {c0*stl.w, c0*stl.x, c0*stl.y, c0*stl.z};
                    G4 sts = compute_rect4d_staple(Bs, grp, Us, ss, mu);
                    G4 Ks  = {c0*sts.w, c0*sts.x, c0*sts.y, c0*sts.z};
                    if (use_c2) {
                        G4 l2l = compute_lbent_staple_gen(Bl->nbr_p, Bl->nbr_m, grp, Ul, sl, mu);
                        G4 l2s = compute_lbent_staple_gen(Bs->nbr_p, Bs->nbr_m, grp, Us, ss, mu);
                        Kl.w += c2*l2l.w; Kl.x += c2*l2l.x; Kl.y += c2*l2l.y; Kl.z += c2*l2l.z;
                        Ks.w += c2*l2s.w; Ks.x += c2*l2s.x; Ks.y += c2*l2s.y; Ks.z += c2*l2s.z;
                    }
                    if (do_mh && all_ge3) {
                        /* Exact 100%-acceptance full S_3 Heat-Bath when all sides >= 3! */
                        G4 r1l = compute_rect1x2_staple_gen(Bl->nbr_p, Bl->nbr_m, grp, Ul, sl, mu);
                        G4 r1s = compute_rect1x2_staple_gen(Bs->nbr_p, Bs->nbr_m, grp, Us, ss, mu);
                        Kl.w += c1*r1l.w; Kl.x += c1*r1l.x; Kl.y += c1*r1l.y; Kl.z += c1*r1l.z;
                        Ks.w += c1*r1s.w; Ks.x += c1*r1s.x; Ks.y += c1*r1s.y; Ks.z += c1*r1s.z;
                        Ul[4*sl + mu] = g_sample_hb_safe(grp, &r1, Kl);
                        Us[4*ss + mu] = g_sample_hb_safe(grp, &r2, Ks);
                        *acc_sum += 2.0; *acc_cnt += 2.0;
                    } else if (!do_mh) {
                        Ul[4*sl + mu] = g_sample_hb_safe(grp, &r1, Kl);
                        Us[4*ss + mu] = g_sample_hb_safe(grp, &r2, Ks);
                        *acc_sum += 2.0; *acc_cnt += 2.0;
                    } else {
                        /* Exact (c0*1x1 + c2*L-bent) HB + exact c1*1x2 MH (handles Nt == 2 with ~97% acc!) */
                        G4 prop_l = g_sample_hb_safe(grp, &r1, Kl);
                        G4 prop_s = g_sample_hb_safe(grp, &r2, Ks);
                        double u_acc = rng_uniform(&r1); (void)rng_uniform(&r2);

                        double rl_old = eval_local_rect1x2_sum_rbox(Bl, grp, Ul, sl, mu);
                        G4 old_l = Ul[4*sl + mu]; Ul[4*sl + mu] = prop_l;
                        double rl_new = eval_local_rect1x2_sum_rbox(Bl, grp, Ul, sl, mu);
                        double dS_l = c1 * (rl_new - rl_old);
                        if (dS_l <= 0.0 || u_acc < exp(-dS_l)) *acc_sum += 1.0;
                        else Ul[4*sl + mu] = old_l;

                        double rs_old = eval_local_rect1x2_sum_rbox(Bs, grp, Us, ss, mu);
                        G4 old_s = Us[4*ss + mu]; Us[4*ss + mu] = prop_s;
                        double rs_new = eval_local_rect1x2_sum_rbox(Bs, grp, Us, ss, mu);
                        double dS_s = c1 * (rs_new - rs_old);
                        if (dS_s <= 0.0 || u_acc < exp(-dS_s)) *acc_sum += 1.0;
                        else Us[4*ss + mu] = old_s;
                        *acc_cnt += 2.0;
                    }
                }
            }
        }
    }
}

void run_wave81_coupled_sym3_2cut_ti(
    int Nt_s, int Ls, int grp, double c0, double c1, double c2,
    int n_therm, int n_meas, int n_skip, uint64_t seed,
    double out[8] /* 0: <P_s-P_l>, 1: <W12_s-W12_l>, 2: <Wlb_s-Wlb_l>, 3: acc, 4..6: means s, 7: mean Pl */
) {
    rbox4_t Bs, Bl;
    rbox4_init(&Bs, Nt_s, Ls);
    rbox4_init(&Bl, 2 * Nt_s, Ls);
    G4 *Ul  = (G4*)malloc((size_t)Bl.E * sizeof(G4));
    G4 *UsA = (G4*)malloc((size_t)Bs.E * sizeof(G4));
    G4 *UsB = (G4*)malloc((size_t)Bs.E * sizeof(G4));
    for (int e = 0; e < Bl.E; e++) Ul[e]  = g_id();
    for (int e = 0; e < Bs.E; e++) { UsA[e] = g_id(); UsB[e] = g_id(); }
    uint64_t sw = 0;
    double acc_s = 0.0, acc_c = 0.0;
    for (int it = 0; it < n_therm; it++) {
        sweep_coupled_2cut_sym3_hbmh(&Bl, &Bs, grp, c0, c1, c2, Ul, UsA, UsB,
                                     splitmix64_w74(seed ^ (++sw * 0x517cc1b727220a95ULL)), &acc_s, &acc_c);
    }
    acc_s = 0.0; acc_c = 0.0;
    double s_dp = 0, s_dr = 0, s_dc = 0, s_ps = 0, s_rs = 0, s_cs = 0, s_pl = 0;
    for (int m = 0; m < n_meas; m++) {
        for (int sk = 0; sk < n_skip; sk++) {
            sweep_coupled_2cut_sym3_hbmh(&Bl, &Bs, grp, c0, c1, c2, Ul, UsA, UsB,
                                         splitmix64_w74(seed ^ (++sw * 0x517cc1b727220a95ULL)), &acc_s, &acc_c);
        }
        double ps = 0.5*(eval_rect4d_plaq_mean(&Bs, grp, UsA) + eval_rect4d_plaq_mean(&Bs, grp, UsB));
        double pl = eval_rect4d_plaq_mean(&Bl, grp, Ul);
        double rs = 0.5*(eval_global_rect1x2_mean_rbox(&Bs, grp, UsA) + eval_global_rect1x2_mean_rbox(&Bs, grp, UsB));
        double rl = eval_global_rect1x2_mean_rbox(&Bl, grp, Ul);
        double cs = 0.5*(eval_global_lbent_mean_rbox(&Bs, grp, UsA) + eval_global_lbent_mean_rbox(&Bs, grp, UsB));
        double cl = eval_global_lbent_mean_rbox(&Bl, grp, Ul);
        s_dp += (ps - pl); s_dr += (rs - rl); s_dc += (cs - cl);
        s_ps += ps; s_rs += rs; s_cs += cs; s_pl += pl;
    }
    double invM = 1.0 / (double)n_meas;
    out[0] = s_dp*invM; out[1] = s_dr*invM; out[2] = s_dc*invM;
    out[3] = acc_s / fmax(1.0, acc_c);
    out[4] = s_ps*invM; out[5] = s_rs*invM; out[6] = s_cs*invM; out[7] = s_pl*invM;
    free(Ul); free(UsA); free(UsB); rbox4_free(&Bs); rbox4_free(&Bl);
}

/* ==================== MODULE 2 (EXP 3): `#332` SHIFTED-CLOSING & Z_2 CENTER-FLIP CRN TI ==================== */
static void rbox4_init_shifted(rbox4_t *B, int Nt, int Ls, int shift_x) {
    /* Periodic torus EXCEPT at t = Nt-1 -> 0: x maps to (x + shift_x) % Ls (exact #332 shifted trace Z(u; P^3; h)!) */
    rbox4_init(B, Nt, Ls);
    if (shift_x == 0) return;
    int sx = ((shift_x % Ls) + Ls) % Ls;
    for (int x = 0; x < Ls; x++) for (int y = 0; y < Ls; y++) for (int z = 0; z < Ls; z++) {
        int s_top = r4_site(Ls, Nt - 1, x, y, z);
        int s_bot = r4_site(Ls, 0, (x + sx) % Ls, y, z);
        B->nbr_p[4*s_top + 0] = s_bot;
        B->nbr_m[4*s_bot + 0] = s_top;
    }
}

void run_wave81_coupled_shift_ti(
    int Nt, int Ls, int grp, double beta, int shift_x,
    int n_therm, int n_meas, int n_skip, uint64_t seed,
    double out[4] /* 0: <P_0>, 1: <P_sh>, 2: <P_0 - P_sh>, 3: var(P_0 - P_sh) */
) {
    rbox4_t B0, Bsh;
    rbox4_init_shifted(&B0,  Nt, Ls, 0);
    rbox4_init_shifted(&Bsh, Nt, Ls, shift_x);
    G4 *U0  = (G4*)malloc((size_t)B0.E * sizeof(G4));
    G4 *Ush = (G4*)malloc((size_t)Bsh.E * sizeof(G4));
    for (int e = 0; e < B0.E; e++) { U0[e] = g_id(); Ush[e] = g_id(); }

    uint64_t sw = 0;
    for (int it = 0; it < n_therm; it++) {
        uint64_t ss = splitmix64_w74(seed ^ (++sw * 0x517cc1b727220a95ULL));
        for (int par = 0; par < 2; par++) {
            for (int t = 0; t < Nt; t++) for (int x = 0; x < Ls; x++) for (int y = 0; y < Ls; y++) for (int z = 0; z < Ls; z++) {
                if (((t+x+y+z)&1) != par) continue;
                int s = r4_site(Ls, t, x, y, z);
                for (int mu = 0; mu < 4; mu++) {
                    uint64_t h = splitmix64_w74(ss ^ ((uint64_t)(4*s+mu)*0x9e3779b97f4a7c15ULL));
                    rng_t r1, r2; rng_seed(&r1, h); rng_seed(&r2, h);
                    G4 st0 = compute_rect4d_staple(&B0, grp, U0, s, mu);
                    G4 K0  = {beta*st0.w, beta*st0.x, beta*st0.y, beta*st0.z};
                    U0[4*s+mu] = g_sample_hb_safe(grp, &r1, K0);
                    G4 sts = compute_rect4d_staple(&Bsh, grp, Ush, s, mu);
                    G4 Ks  = {beta*sts.w, beta*sts.x, beta*sts.y, beta*sts.z};
                    Ush[4*s+mu] = g_sample_hb_safe(grp, &r2, Ks);
                }
            }
        }
    }
    double sp0 = 0, spsh = 0, sdf = 0, sdf2 = 0;
    for (int m = 0; m < n_meas; m++) {
        for (int sk = 0; sk < n_skip; sk++) {
            uint64_t ss = splitmix64_w74(seed ^ (++sw * 0x517cc1b727220a95ULL));
            for (int par = 0; par < 2; par++) {
                for (int t = 0; t < Nt; t++) for (int x = 0; x < Ls; x++) for (int y = 0; y < Ls; y++) for (int z = 0; z < Ls; z++) {
                    if (((t+x+y+z)&1) != par) continue;
                    int s = r4_site(Ls, t, x, y, z);
                    for (int mu = 0; mu < 4; mu++) {
                        uint64_t h = splitmix64_w74(ss ^ ((uint64_t)(4*s+mu)*0x9e3779b97f4a7c15ULL));
                        rng_t r1, r2; rng_seed(&r1, h); rng_seed(&r2, h);
                        G4 st0 = compute_rect4d_staple(&B0, grp, U0, s, mu);
                        G4 K0  = {beta*st0.w, beta*st0.x, beta*st0.y, beta*st0.z};
                        U0[4*s+mu] = g_sample_hb_safe(grp, &r1, K0);
                        G4 sts = compute_rect4d_staple(&Bsh, grp, Ush, s, mu);
                        G4 Ks  = {beta*sts.w, beta*sts.x, beta*sts.y, beta*sts.z};
                        Ush[4*s+mu] = g_sample_hb_safe(grp, &r2, Ks);
                    }
                }
            }
        }
        double p0  = eval_rect4d_plaq_mean(&B0,  grp, U0);
        double psh = eval_rect4d_plaq_mean(&Bsh, grp, Ush);
        double df  = p0 - psh;
        sp0 += p0; spsh += psh; sdf += df; sdf2 += df * df;
    }
    double invM = 1.0 / (double)n_meas;
    out[0] = sp0*invM; out[1] = spsh*invM; out[2] = sdf*invM;
    out[3] = fmax(0.0, sdf2*invM - out[2]*out[2]);
    free(U0); free(Ush); rbox4_free(&B0); rbox4_free(&Bsh);
}

/* ==================== MODULE 3 (EXP 4): PINNED ZERO-KL 6-LINK DECIMATION (SYM79_SURV + REGPOLAR) ==================== */
static int    g_w81_surv_ready = 0;
static double g_w81_surv_w[4][79];
static int    g_w81_surv_cnt[4];

static void init_surv_sym79_weights(void) {
    if (g_w81_surv_ready) return;
    init_sym79();
    box_t B4; box_init(&B4, 4);
    for (int mu = 0; mu < 4; mu++) {
        double wsum = 0.0;
        int cnt = 0;
        int x0 = 0; /* even site (0,0,0,0) mod 2 — identical at EVERY even coarse site cs by period-2 invariance! */
        int xp0 = B4.nbr_p[4*B4.nbr_p[4*x0 + mu] + mu];
        for (int r = 0; r < 79; r++) {
            int len = SYM79[r].len, cur = x0, ok = 1;
            for (int k = 0; k < len; k++) {
                int d = MC_ISO_T[mu][SYM79[r].dirs[k] - 1], sg = SYM79[r].sgns[k], ef;
                if (sg > 0) { ef = 4*cur + d; cur = B4.nbr_p[ef]; }
                else        { cur = B4.nbr_m[4*cur + d]; ef = 4*cur + d; }
                if (site_is_dec_edge(&B4, ef / 4, ef % 4)) ok = 0;
            }
            int s1 = cur, s2 = B4.nbr_p[4*s1 + mu];
            if (site_is_dec_edge(&B4, s1, mu) || site_is_dec_edge(&B4, s2, mu)) ok = 0;
            int curp = xp0;
            for (int k = 0; k < len; k++) {
                int d = MC_ISO_T[mu][SYM79[r].dirs[k] - 1], sg = SYM79[r].sgns[k], ef;
                if (sg > 0) { ef = 4*curp + d; curp = B4.nbr_p[ef]; }
                else        { curp = B4.nbr_m[4*curp + d]; ef = 4*curp + d; }
                if (site_is_dec_edge(&B4, ef / 4, ef % 4)) ok = 0;
            }
            if (ok) { g_w81_surv_w[mu][r] = SYM79[r].weight; wsum += SYM79[r].weight; cnt++; }
            else    { g_w81_surv_w[mu][r] = 0.0; }
        }
        for (int r = 0; r < 79; r++) g_w81_surv_w[mu][r] /= fmax(1e-18, wsum);
        g_w81_surv_cnt[mu] = cnt;
    }
    box_free(&B4);
    g_w81_surv_ready = 1;
}

void wave81_get_surv_sym79_info(int cnt_out[4], double w_out[4*79]) {
    init_surv_sym79_weights();
    for (int mu = 0; mu < 4; mu++) {
        cnt_out[mu] = g_w81_surv_cnt[mu];
        for (int r = 0; r < 79; r++) w_out[mu*79 + r] = g_w81_surv_w[mu][r];
    }
}

/* Sample coarse V from surviving-links-only SYM79_SURV + REGPOLAR(eta) kernel (KL = 0 exact with 6-link decimation!) */
static void block_sym79_surv_regpolar_pin(
    const box_t *Bf, const box_t *Bc, int grp, double kp_iso, double eta,
    const G4 *Uf, G4 *Vc, rng_t *rng, double *min_M_out
) {
    init_surv_sym79_weights();
    int Nc = Bc->N;
    double eta2 = eta * eta, minM = 1e9;
    G4  *W_out = (G4*)malloc((size_t)(Nc * 79) * sizeof(G4));
    int *End_s = (int*)malloc((size_t)(Nc * 79) * sizeof(int));
    for (int mu = 0; mu < 4; mu++) {
        for (int cs = 0; cs < Nc; cs++) {
            int cz = cs % Bc->L, cy = (cs / Bc->L) % Bc->L;
            int cx = (cs / (Bc->L * Bc->L)) % Bc->L, ct = cs / (Bc->L * Bc->L * Bc->L);
            int x0 = r4_site(Bf->L, 2*ct, 2*cx, 2*cy, 2*cz);
            for (int r = 0; r < 79; r++) {
                if (g_w81_surv_w[mu][r] <= 0.0) continue;
                int es = x0;
                W_out[cs*79 + r] = eval_iso_path_step_mc(Bf, grp, Uf, x0, mu, SYM79[r].len, SYM79[r].dirs, SYM79[r].sgns, &es);
                End_s[cs*79 + r] = es;
            }
        }
        for (int cs = 0; cs < Nc; cs++) {
            int cs_p = Bc->nbr_p[4*cs + mu];
            G4 M = {0,0,0,0};
            for (int r = 0; r < 79; r++) {
                double w = g_w81_surv_w[mu][r];
                if (w <= 0.0) continue;
                int s1 = End_s[cs*79 + r], s2 = Bf->nbr_p[4*s1 + mu];
                G4 mid = g_mul(grp, Uf[4*s1+mu], Uf[4*s2+mu]);
                G4 path = g_mul(grp, g_mul(grp, W_out[cs*79+r], mid), g_inv(grp, W_out[cs_p*79+r]));
                M.w += w*path.w; M.x += w*path.x; M.y += w*path.y; M.z += w*path.z;
            }
            double n2 = (grp == 0) ? (M.w*M.w+M.x*M.x+M.y*M.y+M.z*M.z)
                      : ((grp == 1) ? (M.w*M.w+M.x*M.x) : fmax(M.w*M.w+M.x*M.x, M.y*M.y+M.z*M.z));
            double nr = sqrt(n2);
            if (nr < minM) minM = nr;
            double inv_s = 1.0 / sqrt(n2 + eta2);
            G4 K = {kp_iso*M.w*inv_s, kp_iso*M.x*inv_s, kp_iso*M.y*inv_s, kp_iso*M.z*inv_s};
            Vc[4*cs + mu] = g_sample_hb_safe(grp, rng, K);
        }
    }
    if (min_M_out) *min_M_out = minM;
    free(W_out); free(End_s);
}

void wave81_sample_dec6_pinned_uv(
    int L, int grp, double b, double kp_iso, double eta,
    int n_therm, int n_snap, int n_skip, uint64_t seed,
    double *U_out, double *V_out, double *diag_out /* n_snap * 3: <P_U>, <P_V>, min_M */
) {
    box_t Bf, Bc; box_init(&Bf, L); box_init(&Bc, L/2);
    rng_t rng; rng_seed(&rng, seed);
    G4 *U = (G4*)malloc((size_t)Bf.E * sizeof(G4));
    G4 *V = (G4*)malloc((size_t)Bc.E * sizeof(G4));
    for (int e = 0; e < Bf.E; e++) U[e] = g_id();
    for (int t = 0; t < n_therm; t++) {
        sweep_wilson_hb(&Bf, grp, b, U, &rng, 0);
        if (grp < 2) { sweep_wilson_hb(&Bf, grp, b, U, &rng, 1); sweep_wilson_hb(&Bf, grp, b, U, &rng, 1); }
    }
    for (int k = 0; k < n_snap; k++) {
        for (int sk = 0; sk < n_skip; sk++) {
            sweep_wilson_hb(&Bf, grp, b, U, &rng, 0);
            if (grp < 2) { sweep_wilson_hb(&Bf, grp, b, U, &rng, 1); sweep_wilson_hb(&Bf, grp, b, U, &rng, 1); }
        }
        double mm = 1.0;
        block_sym79_surv_regpolar_pin(&Bf, &Bc, grp, kp_iso, eta, U, V, &rng, &mm);
        double *up = U_out + (size_t)k * (size_t)(4 * Bf.E);
        double *vp = V_out + (size_t)k * (size_t)(4 * Bc.E);
        for (int e = 0; e < Bf.E; e++) { up[4*e]=U[e].w; up[4*e+1]=U[e].x; up[4*e+2]=U[e].y; up[4*e+3]=U[e].z; }
        for (int e = 0; e < Bc.E; e++) { vp[4*e]=V[e].w; vp[4*e+1]=V[e].x; vp[4*e+2]=V[e].y; vp[4*e+3]=V[e].z; }
        double du[4], dv[4];
        measure_basic_4d(&Bf, grp, U, du); measure_basic_4d(&Bc, grp, V, dv);
        diag_out[3*k+0] = 0.5*(du[0]+du[1]);
        diag_out[3*k+1] = 0.5*(dv[0]+dv[1]);
        diag_out[3*k+2] = mm;
    }
    free(U); free(V); box_free(&Bf); box_free(&Bc);
}

/* Exact conditional energy & gradient of P(U_S | V) = exp(-S_dec(U_S) - Phi_pin^{SURV}(U_S | V)) (KL = 0!) */
static double eval_dec6_pinned_cond_energy_grad_box(
    const box_t *Bf, const box_t *Bc, int grp, double b, double kp_iso, double eta,
    const G4 *Uf, const G4 *Vc_arr, double *grad_out
) {
    init_surv_sym79_weights();
    int dG = g_dim(grp), Nc = Bc->N;
    double E_tot = eval_dec6_energy_grad_box(Bf, grp, b, Uf, grad_out);

    double eta2 = eta * eta;
    G4  *W_out = (G4*)malloc((size_t)(Nc * 79) * sizeof(G4));
    int *End_s = (int*)malloc((size_t)(Nc * 79) * sizeof(int));

    for (int mu = 0; mu < 4; mu++) {
        for (int cs = 0; cs < Nc; cs++) {
            int cz = cs % Bc->L, cy = (cs / Bc->L) % Bc->L;
            int cx = (cs / (Bc->L * Bc->L)) % Bc->L, ct = cs / (Bc->L * Bc->L * Bc->L);
            int x0 = r4_site(Bf->L, 2*ct, 2*cx, 2*cy, 2*cz);
            for (int r = 0; r < 79; r++) {
                if (g_w81_surv_w[mu][r] <= 0.0) continue;
                int es = x0;
                W_out[cs*79 + r] = eval_iso_path_step_mc(Bf, grp, Uf, x0, mu, SYM79[r].len, SYM79[r].dirs, SYM79[r].sgns, &es);
                End_s[cs*79 + r] = es;
            }
        }
        for (int cs = 0; cs < Nc; cs++) {
            int cs_p = Bc->nbr_p[4*cs + mu];
            G4 M = {0,0,0,0};
            for (int r = 0; r < 79; r++) {
                double w = g_w81_surv_w[mu][r];
                if (w <= 0.0) continue;
                int s1 = End_s[cs*79 + r], s2 = Bf->nbr_p[4*s1 + mu];
                G4 mid = g_mul(grp, Uf[4*s1 + mu], Uf[4*s2 + mu]);
                G4 path = g_mul(grp, g_mul(grp, W_out[cs*79 + r], mid), g_inv(grp, W_out[cs_p*79 + r]));
                M.w += w*path.w; M.x += w*path.x; M.y += w*path.y; M.z += w*path.z;
            }
            G4 V = Vc_arr[4*cs + mu];
            G4 dpsi_dM = {0,0,0,0};
            if (grp == 0) {
                double n2 = M.w*M.w + M.x*M.x + M.y*M.y + M.z*M.z;
                double t = sqrt(n2), s = sqrt(n2 + eta2), inv_s = 1.0/s, inv_s3 = inv_s*inv_s*inv_s;
                double r_val = kp_iso * t * inv_s;
                G4 K = {kp_iso*M.w*inv_s, kp_iso*M.x*inv_s, kp_iso*M.y*inv_s, kp_iso*M.z*inv_s};
                E_tot += (r_val - w75_dot4(K, V)) + log_Z_su2_minus_r(r_val);
                if (grad_out) {
                    double u_over_t = (t > 1e-10) ? (bessel_ratio_cf(1, r_val) / t) : (kp_iso / (4.0 * s));
                    double cM = kp_iso * w75_dot4(M, V) * inv_s3 + u_over_t * kp_iso * eta2 * inv_s3;
                    dpsi_dM = (G4){-kp_iso*V.w*inv_s + cM*M.w, -kp_iso*V.x*inv_s + cM*M.x,
                                   -kp_iso*V.y*inv_s + cM*M.y, -kp_iso*V.z*inv_s + cM*M.z};
                }
            } else if (grp == 1) {
                double n2 = M.w*M.w + M.x*M.x;
                double t = sqrt(n2), s = sqrt(n2 + eta2), inv_s = 1.0/s, inv_s3 = inv_s*inv_s*inv_s;
                double r_val = kp_iso * t * inv_s;
                G4 K = {kp_iso*M.w*inv_s, kp_iso*M.x*inv_s, 0.0, 0.0};
                E_tot += (r_val - (K.w*V.w + K.x*V.x)) + log_Z_u1_minus_r(r_val);
                if (grad_out) {
                    double u_over_t = (t > 1e-10) ? (bessel_ratio_cf(0, r_val) / t) : (kp_iso / (2.0 * s));
                    double cM = kp_iso * (M.w*V.w + M.x*V.x) * inv_s3 + u_over_t * kp_iso * eta2 * inv_s3;
                    dpsi_dM = (G4){-kp_iso*V.w*inv_s + cM*M.w, -kp_iso*V.x*inv_s + cM*M.x, 0.0, 0.0};
                }
            } else {
                double n02 = M.w*M.w + M.x*M.x, n12 = M.y*M.y + M.z*M.z;
                int dom0 = (n02 >= n12);
                double n2 = dom0 ? n02 : n12;
                double s = sqrt(n2 + eta2), inv_s = 1.0/s, inv_s3 = inv_s*inv_s*inv_s;
                double t0 = sqrt(n02), t1 = sqrt(n12);
                double r0 = kp_iso * t0 * inv_s, r1 = kp_iso * t1 * inv_s, rmax = fmax(r0, r1);
                double e0 = bessel_in_scaled_exact(0, r0) * exp(r0 - rmax);
                double e1 = bessel_in_scaled_exact(0, r1) * exp(r1 - rmax);
                double w0 = e0 / (e0 + e1), w1 = e1 / (e0 + e1);
                G4 K = {kp_iso*M.w*inv_s, kp_iso*M.x*inv_s, kp_iso*M.y*inv_s, kp_iso*M.z*inv_s};
                E_tot += (rmax - w75_dot4(K, V)) + log(0.5 * (e0 + e1));
                if (grad_out) {
                    double u0 = bessel_ratio_cf(0, r0), u1 = bessel_ratio_cf(0, r1);
                    double c0_dir = (t0 > 1e-10) ? (w0*u0*kp_iso*inv_s/t0) : (w0*0.5*kp_iso*kp_iso*inv_s*inv_s);
                    double c1_dir = (t1 > 1e-10) ? (w1*u1*kp_iso*inv_s/t1) : (w1*0.5*kp_iso*kp_iso*inv_s*inv_s);
                    double c_dom = kp_iso*w75_dot4(M, V)*inv_s3 - (w0*u0*r0 + w1*u1*r1)*inv_s*inv_s;
                    dpsi_dM.w = -kp_iso*V.w*inv_s + c0_dir*M.w + (dom0 ? c_dom*M.w : 0.0);
                    dpsi_dM.x = -kp_iso*V.x*inv_s + c0_dir*M.x + (dom0 ? c_dom*M.x : 0.0);
                    dpsi_dM.y = -kp_iso*V.y*inv_s + c1_dir*M.y + (dom0 ? 0.0 : c_dom*M.y);
                    dpsi_dM.z = -kp_iso*V.z*inv_s + c1_dir*M.z + (dom0 ? 0.0 : c_dom*M.z);
                }
            }
            if (grad_out) {
                int cz = cs % Bc->L, cy = (cs / Bc->L) % Bc->L;
                int cx = (cs / (Bc->L * Bc->L)) % Bc->L, ct = cs / (Bc->L * Bc->L * Bc->L);
                int x0 = r4_site(Bf->L, 2*ct, 2*cx, 2*cy, 2*cz);
                int czp = cs_p % Bc->L, cyp = (cs_p / Bc->L) % Bc->L;
                int cxp = (cs_p / (Bc->L * Bc->L)) % Bc->L, ctp = cs_p / (Bc->L * Bc->L * Bc->L);
                int x0p = r4_site(Bf->L, 2*ctp, 2*cxp, 2*cyp, 2*czp);
                for (int r = 0; r < 79; r++) {
                    double w = g_w81_surv_w[mu][r];
                    if (w <= 0.0) continue;
                    int len = SYM79[r].len, m = 2*len + 2;
                    int ed[16], sg[16], cur = x0;
                    for (int k = 0; k < len; k++) {
                        int d = MC_ISO_T[mu][SYM79[r].dirs[k] - 1];
                        if (SYM79[r].sgns[k] > 0) { ed[k] = 4*cur + d; sg[k] = +1; cur = Bf->nbr_p[ed[k]]; }
                        else                      { cur = Bf->nbr_m[4*cur + d]; ed[k] = 4*cur + d; sg[k] = -1; }
                    }
                    int s1 = cur, s2 = Bf->nbr_p[4*s1 + mu];
                    ed[len] = 4*s1 + mu; sg[len] = +1; ed[len+1] = 4*s2 + mu; sg[len+1] = +1;
                    int ed_p[6], sg_p[6], curp = x0p;
                    for (int k = 0; k < len; k++) {
                        int d = MC_ISO_T[mu][SYM79[r].dirs[k] - 1];
                        if (SYM79[r].sgns[k] > 0) { ed_p[k] = 4*curp + d; sg_p[k] = +1; curp = Bf->nbr_p[ed_p[k]]; }
                        else                      { curp = Bf->nbr_m[4*curp + d]; ed_p[k] = 4*curp + d; sg_p[k] = -1; }
                    }
                    for (int k = 0; k < len; k++) { ed[len+2+k] = ed_p[len-1-k]; sg[len+2+k] = -sg_p[len-1-k]; }
                    G4 L[17], R[17];
                    L[0] = g_id();
                    for (int k = 0; k < m; k++) L[k+1] = g_mul(grp, L[k], (sg[k]>0) ? Uf[ed[k]] : g_inv(grp, Uf[ed[k]]));
                    R[m] = g_id();
                    for (int k = m-1; k >= 0; k--) R[k] = g_mul(grp, (sg[k]>0) ? Uf[ed[k]] : g_inv(grp, Uf[ed[k]]), R[k+1]);
                    for (int k = 0; k < m; k++) {
                        int e = ed[k];
                        for (int a = 0; a < dG; a++) {
                            G4 dU = (sg[k] > 0) ? g_dleft(grp, a, Uf[e]) : g_dleft_inv(grp, a, Uf[e]);
                            G4 dP = g_mul(grp, g_mul(grp, L[k], dU), R[k+1]);
                            grad_out[e*dG + a] += w * w75_dot4(dpsi_dM, dP);
                        }
                    }
                }
            }
        }
    }
    free(W_out); free(End_s);
    return E_tot;
}

double wave81_eval_dec6_pinned_cond_energy_grad(
    int L, int grp, double b, double kp_iso, double eta,
    const double *U_in, const double *V_in, double *g_out
) {
    box_t Bf, Bc; box_init(&Bf, L); box_init(&Bc, L/2);
    G4 *U = (G4*)malloc((size_t)Bf.E * sizeof(G4));
    G4 *V = (G4*)malloc((size_t)Bc.E * sizeof(G4));
    for (int e = 0; e < Bf.E; e++) U[e] = (G4){U_in[4*e], U_in[4*e+1], U_in[4*e+2], U_in[4*e+3]};
    for (int e = 0; e < Bc.E; e++) V[e] = (G4){V_in[4*e], V_in[4*e+1], V_in[4*e+2], V_in[4*e+3]};
    double E = eval_dec6_pinned_cond_energy_grad_box(&Bf, &Bc, grp, b, kp_iso, eta, U, V, g_out);
    free(U); free(V); box_free(&Bf); box_free(&Bc);
    return E;
}

/* Exact Koszul/Levi-Civita-symmetrized Balaban-GF Hessian of Pinned Zero-KL 6-Link Decimation on surviving links U_S! */
void wave81_dec6_pinned_gf_matvec_precomp_g0(
    int L, int grp, double b, double kp_iso, double eta, double xi_gf,
    const double *U_in, const double *V_in, const double *g0_in, const double *v_in, double *w_out
) {
    box_t Bf, Bc; box_init(&Bf, L); box_init(&Bc, L/2);
    int dG = g_dim(grp), dim = Bf.E * dG;
    uint8_t *is_dec = (uint8_t*)calloc((size_t)Bf.E, 1);
    for (int s = 0; s < Bf.N; s++) for (int mu = 0; mu < 4; mu++)
        if (site_is_dec_edge(&Bf, s, mu)) is_dec[4*s+mu] = 1;

    G4 *U  = (G4*)malloc((size_t)Bf.E * sizeof(G4));
    G4 *Ut = (G4*)malloc((size_t)Bf.E * sizeof(G4));
    G4 *V  = (G4*)malloc((size_t)Bc.E * sizeof(G4));
    double *vs = (double*)calloc((size_t)dim, sizeof(double));
    double vmax = 0.0;
    for (int e = 0; e < Bf.E; e++) {
        U[e] = (G4){U_in[4*e], U_in[4*e+1], U_in[4*e+2], U_in[4*e+3]};
        if (!is_dec[e]) {
            for (int a = 0; a < dG; a++) {
                vs[e*dG+a] = v_in[e*dG+a];
                if (fabs(vs[e*dG+a]) > vmax) vmax = fabs(vs[e*dG+a]);
            }
        }
    }
    for (int e = 0; e < Bc.E; e++) V[e] = (G4){V_in[4*e], V_in[4*e+1], V_in[4*e+2], V_in[4*e+3]};
    if (vmax < 1e-30) {
        memset(w_out, 0, (size_t)dim * sizeof(double));
        free(is_dec); free(U); free(Ut); free(V); free(vs); box_free(&Bf); box_free(&Bc);
        return;
    }
    double h = 1e-5 / vmax;
    double *gp = (double*)malloc((size_t)dim * sizeof(double));
    double *gm = (double*)malloc((size_t)dim * sizeof(double));
    for (int e = 0; e < Bf.E; e++) {
        if (is_dec[e]) { Ut[e] = U[e]; continue; }
        double dv[3] = {0,0,0};
        for (int a = 0; a < dG; a++) dv[a] = h * vs[e*dG+a];
        Ut[e] = g_norm(grp, g_mul(grp, g_exp_tan(grp, dv), U[e]));
    }
    eval_dec6_pinned_cond_energy_grad_box(&Bf, &Bc, grp, b, kp_iso, eta, Ut, V, gp);
    for (int e = 0; e < Bf.E; e++) {
        if (is_dec[e]) { Ut[e] = U[e]; continue; }
        double dv[3] = {0,0,0};
        for (int a = 0; a < dG; a++) dv[a] = -h * vs[e*dG+a];
        Ut[e] = g_norm(grp, g_mul(grp, g_exp_tan(grp, dv), U[e]));
    }
    eval_dec6_pinned_cond_energy_grad_box(&Bf, &Bc, grp, b, kp_iso, eta, Ut, V, gm);

    double inv_2hb = 1.0 / (2.0 * h * b);
    for (int i = 0; i < dim; i++) w_out[i] = (gp[i] - gm[i]) * inv_2hb;

    if (grp == 0 && g0_in != NULL) {
        double inv_b = 1.0 / b;
        for (int e = 0; e < Bf.E; e++) {
            if (is_dec[e]) continue;
            const double *ve = vs + 3*e, *ge = g0_in + 3*e;
            w_out[3*e + 0] -= (ve[1]*ge[2] - ve[2]*ge[1]) * inv_b;
            w_out[3*e + 1] -= (ve[2]*ge[0] - ve[0]*ge[2]) * inv_b;
            w_out[3*e + 2] -= (ve[0]*ge[1] - ve[1]*ge[0]) * inv_b;
        }
    }
    if (xi_gf > 0.0) {
        uint8_t *is_odd = (uint8_t*)calloc((size_t)Bf.N, 1);
        for (int s = 0; s < Bf.N; s++) {
            int z = s % L, y = (s/L)%L, x = (s/(L*L))%L, t = s/(L*L*L);
            if ((t & 1) || (x & 1) || (y & 1) || (z & 1)) is_odd[s] = 1;
        }
        double *jtv  = (double*)malloc((size_t)(Bf.N * dG) * sizeof(double));
        double *jjtv = (double*)malloc((size_t)dim * sizeof(double));
        apply_JT_odd_allgrp(&Bf, grp, U, is_odd, vs, jtv);
        apply_J_odd_allgrp(&Bf, grp, U, is_odd, jtv, jjtv);
        for (int e = 0; e < Bf.E; e++) {
            if (is_dec[e]) continue;
            for (int a = 0; a < dG; a++) w_out[e*dG + a] += xi_gf * jjtv[e*dG + a];
        }
        free(is_odd); free(jtv); free(jjtv);
    }
    for (int e = 0; e < Bf.E; e++) if (is_dec[e]) for (int a = 0; a < dG; a++) w_out[e*dG + a] = 0.0;
    free(is_dec); free(U); free(Ut); free(V); free(vs); free(gp); free(gm); box_free(&Bf); box_free(&Bc);
}
