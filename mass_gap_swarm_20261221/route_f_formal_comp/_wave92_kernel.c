/*
 * _wave92_kernel.c
 * ================
 * Wave 92 Unified C Kernel (Route F — Agent 6):
 *   1. Module 1 (EXP 2 — Minimal Balaban Small-Field Joint Excision Mask `(theta_p > delta_p OR |psi_e| > psi_cut)`
 *      & Residual Masked Eigenvector Peak X-Ray Analyzer):
 *      - Builds exact small-field complement masks by excising links touching bad plaquettes (r_exc = 0)
 *        AND/OR links with fine-link angle |psi_e| > psi_cut (Balaban Omega_sf box!).
 *      - Inspects residual negative modes on masked complements: link IPR, N_eff, peak |psi_{e*}|,
 *        peak incident max |theta_p|, peak 3^4 neighborhood max |theta_p| & rank!
 *   2. Module 2 (EXP 4B — Full 2-Step `16^4 -> 8^4 (V_1) -> 4^4 (V_2)` `6x6` SD `S_6` Cascade Sampler):
 *      - Simultaneously accumulates exact 6x6 SD (G6, v6, lp6) on V_1 (8^4) and V_2 (4^4) for SU(2) & U(1)
 *        using exact SYM79_ISO4D + REGPOLAR(0.05) blocking with matched Step-2 pinning kp2!
 *
 * Strictly inside: /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp/
 * Compile:
 *   cc -O3 -march=native -shared -fPIC -Wall -Wextra -Werror \
 *      -o _wave92_kernel.so _wave92_kernel.c -lm
 */

#include "_wave91_kernel.c"

/* ==================== MODULE 1 (EXP 2): JOINT (PLAQUETTE + LINK-ANGLE) BALABAN EXCISION ==================== */

/* Build small-field complement mask keep_mask_out[E] (1 = keep, 0 = excise) where link e is excised iff:
 *   (i)  e lies on the boundary of ANY plaquette with |theta_p| > delta_p (r_exc = 0), OR
 *   (ii) |psi_e| = |log_chart(U_e)| > psi_cut!
 * stats_out[6]: [n_bad_plaq, n_exc_plaq, n_exc_link, n_exc_total, f_exc_total, max_kept_psi_e]. */
void wave92_build_joint_excision_mask(
    int L, int grp, const double *U_in, double delta_p, double psi_cut,
    int *keep_mask_out, double stats_out[6]
) {
    static const int PL[6][2] = {{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}};
    box_t B; box_init(&B, L);
    G4 *U = (G4*)malloc((size_t)B.E * sizeof(G4));
    for (int e = 0; e < B.E; e++) U[e] = (G4){U_in[4*e], U_in[4*e+1], U_in[4*e+2], U_in[4*e+3]};

    uint8_t *bad_pl_e = (uint8_t*)calloc((size_t)B.E, 1);
    uint8_t *bad_lk_e = (uint8_t*)calloc((size_t)B.E, 1);

    int n_bad_plaq = 0;
    if (delta_p < M_PI - 1e-9) {
        for (int s = 0; s < B.N; s++) {
            for (int pk = 0; pk < 6; pk++) {
                int a = PL[pk][0], d = PL[pk][1];
                int sa = B.nbr_p[4*s + a], sd = B.nbr_p[4*s + d];
                G4 p = g_mul(grp, g_mul(grp, U[4*s + a], U[4*sa + d]),
                                  g_mul(grp, g_inv(grp, U[4*sd + a]), g_inv(grp, U[4*s + d])));
                double cw = p.w; if (cw > 1.0) cw = 1.0; if (cw < -1.0) cw = -1.0;
                double th = acos(cw);
                if (th > delta_p) {
                    n_bad_plaq++;
                    bad_pl_e[4*s  + a] = 1;
                    bad_pl_e[4*sa + d] = 1;
                    bad_pl_e[4*sd + a] = 1;
                    bad_pl_e[4*s  + d] = 1;
                }
            }
        }
    }

    int n_pl_e = 0, n_lk_e = 0, n_tot_e = 0;
    double max_kept_psi = 0.0;
    for (int e = 0; e < B.E; e++) {
        double A[3]; w86_log_chart(grp, U[e], A);
        double psi = (grp == 1) ? fabs(A[0]) : sqrt(A[0]*A[0] + A[1]*A[1] + A[2]*A[2]);
        if (psi > psi_cut) bad_lk_e[e] = 1;
        if (bad_pl_e[e]) n_pl_e++;
        if (bad_lk_e[e]) n_lk_e++;
        if (bad_pl_e[e] || bad_lk_e[e]) {
            keep_mask_out[e] = 0;
            n_tot_e++;
        } else {
            keep_mask_out[e] = 1;
            if (psi > max_kept_psi) max_kept_psi = psi;
        }
    }

    stats_out[0] = (double)n_bad_plaq;
    stats_out[1] = (double)n_pl_e;
    stats_out[2] = (double)n_lk_e;
    stats_out[3] = (double)n_tot_e;
    stats_out[4] = (double)n_tot_e / (double)B.E;
    stats_out[5] = max_kept_psi;

    free(bad_pl_e); free(bad_lk_e); free(U); box_free(&B);
}

/* Analyze exact localization & defect profile of a masked eigenvector v_keep on keep_edges[0..n_keep-1]:
 *   peak_out[0..11] = exact wave90_analyze_evec_localization output
 *   peak_out[12]    = |psi_{e*}| fine-link angle at peak link e*
 *   peak_out[13]    = max |psi_e| over all links touching endpoints of e* (1-ring) */
void wave92_analyze_masked_evec_peak(
    int L, int grp, const double *U_in, int n_keep, const int *keep_edges,
    const double *v_keep_in, double peak_out[14]
) {
    box_t B; box_init(&B, L);
    int dG = g_dim(grp);
    double *v_full = (double*)calloc((size_t)(B.E * dG), sizeof(double));
    double wmax = -1.0;
    int e_peak = 0;
    for (int i = 0; i < n_keep; i++) {
        int e = keep_edges[i];
        double s2 = 0.0;
        for (int a = 0; a < dG; a++) {
            double x = v_keep_in[i*dG + a];
            v_full[e*dG + a] = x;
            s2 += x * x;
        }
        if (s2 > wmax) { wmax = s2; e_peak = e; }
    }
    wave90_analyze_evec_localization(L, grp, 0, U_in, v_full, peak_out);

    G4 Uep = {U_in[4*e_peak], U_in[4*e_peak+1], U_in[4*e_peak+2], U_in[4*e_peak+3]};
    double Ap[3]; w86_log_chart(grp, Uep, Ap);
    peak_out[12] = (grp == 1) ? fabs(Ap[0]) : sqrt(Ap[0]*Ap[0] + Ap[1]*Ap[1] + Ap[2]*Ap[2]);

    int s1 = e_peak / 4, s2 = B.nbr_p[e_peak];
    int ends[2] = {s1, s2};
    double max_psi_nb = peak_out[12];
    for (int k = 0; k < 2; k++) {
        int sc = ends[k];
        for (int mu = 0; mu < 4; mu++) {
            int es[2] = {4*sc + mu, 4*B.nbr_m[4*sc + mu] + mu};
            for (int j = 0; j < 2; j++) {
                int ee = es[j];
                G4 Ue = {U_in[4*ee], U_in[4*ee+1], U_in[4*ee+2], U_in[4*ee+3]};
                double A[3]; w86_log_chart(grp, Ue, A);
                double psi = (grp == 1) ? fabs(A[0]) : sqrt(A[0]*A[0] + A[1]*A[1] + A[2]*A[2]);
                if (psi > max_psi_nb) max_psi_nb = psi;
            }
        }
    }
    peak_out[13] = max_psi_nb;
    free(v_full); box_free(&B);
}

/* ==================== MODULE 2 (EXP 4B): FULL 2-STEP `16^4 -> 8^4 (V_1) -> 4^4 (V_2)` S_6 CASCADE ==================== */

void run_wave92_step12_sd6_cascade_chain(
    int grp, double b0, double kp1, double kp2, double eta,
    int n_therm, int n_snap, int n_skip, uint64_t seed,
    double G1_out[36], double v1_out[6], double lp1_out[6],
    double G2_out[36], double v2_out[6], double lp2_out[6]
) {
    box_t B16, B8, B4; box_init(&B16, 16); box_init(&B8, 8); box_init(&B4, 4);
    G4 *U0 = (G4*)malloc((size_t)B16.E * sizeof(G4));
    G4 *V1 = (G4*)malloc((size_t)B8.E  * sizeof(G4));
    G4 *V2 = (G4*)malloc((size_t)B4.E  * sizeof(G4));
    rng_t rng; rng_seed(&rng, seed);

    for (int e = 0; e < B16.E; e++) U0[e] = g_id();
    for (int it = 0; it < n_therm; it++) {
        sweep_wilson_hb(&B16, grp, b0, U0, &rng, 0);
        if (grp < 2) { sweep_wilson_hb(&B16, grp, b0, U0, &rng, 1); sweep_wilson_hb(&B16, grp, b0, U0, &rng, 1); }
        else         { sweep_wilson_hb(&B16, grp, b0, U0, &rng, 0); }
    }
    for (int i = 0; i < 36; i++) { G1_out[i] = 0.0; G2_out[i] = 0.0; }
    for (int i = 0; i < 6;  i++) { v1_out[i] = 0.0; lp1_out[i] = 0.0; v2_out[i] = 0.0; lp2_out[i] = 0.0; }

    for (int sn = 0; sn < n_snap; sn++) {
        for (int sk = 0; sk < n_skip; sk++) {
            sweep_wilson_hb(&B16, grp, b0, U0, &rng, 0);
            if (grp < 2) { sweep_wilson_hb(&B16, grp, b0, U0, &rng, 1); sweep_wilson_hb(&B16, grp, b0, U0, &rng, 1); }
            else         { sweep_wilson_hb(&B16, grp, b0, U0, &rng, 0); }
        }
        block_sym79_iso4d_regpolar_pin(&B16, &B8, grp, kp1, eta, U0, V1, &rng, NULL, NULL);
        block_sym79_iso4d_regpolar_pin(&B8,  &B4, grp, kp2, eta, V1, V2, &rng, NULL, NULL);
        accum_sd6_allgrp_w85(&B8, grp, V1, G1_out, v1_out, lp1_out);
        accum_sd6_allgrp_w85(&B4, grp, V2, G2_out, v2_out, lp2_out);
    }

    double invs = 1.0 / (double)n_snap;
    for (int i = 0; i < 36; i++) { G1_out[i] *= invs; G2_out[i] *= invs; }
    for (int i = 0; i < 6;  i++) { v1_out[i] *= invs; lp1_out[i] *= invs; v2_out[i] *= invs; lp2_out[i] *= invs; }
    free(U0); free(V1); free(V2); box_free(&B16); box_free(&B8); box_free(&B4);
}
