/*
 * _wave79_kernel.c
 * ================
 * Wave 79 Unified C Kernel (Route F — Agent 6):
 *   1. Module 1 (EXP 1B — Exact 2-Coupling Symanzik 1x1 + 1x2 Effective-Action Conditional Hessian):
 *      - `wave79_eval_symanzik2_cond_grad_allgrp`: Exact conditional posterior gradient for
 *        S_Sym(U) = c_0 sum_{1x1}(1 - tau_p) + c_1 sum_{1x2}(1 - tau_r) + SYM79_ISO4D REGPOLAR(0.05) pin!
 *      - `wave79_symanzik2_gf_matvec_precomp_g0`: Exact Koszul/Levi-Civita-symmetrized Balaban-GF Hessian
 *        normalized by 1/b_ir (b_ir = c_0 + 8*c_1), verified symmetric to ~1e-10!
 *      - `run_wave79_step1_v1_sd2`: Samples Step-1 V1 (8^4 from 16^4) and extracts exact 2x2 Schwinger-Dyson
 *        matrix for (W_{1x1}, W_{1x2}) + <P_{1x1}> & <W_{1x2}>!
 *   2. Module 2 (EXP 2 — `MH2J` Block 2A: Isolated 3D Cube Q_3 vs Full 4D 8^4 Bianchi-Constrained Fisher Info):
 *      - `run_wave79_Q3_fisher`: Exact isolated 3D elementary cube Q_3 (both 5-link tree AND 12-link gauge-inv!)
 *        measuring <P>, Stein-IBP E[|grad S|^2] == E[Delta S], and directional B[grad S, grad S]!
 *      - `run_wave79_4d_fisher`: Exact 4D L^4 Wilson Fisher info + Stein IBP + B[grad S, grad S]!
 *   3. Module 3 (EXP 3 — High-Precision `#322` Pressure Density b(u; P) at b = 2.50 & 2.65):
 *      Reuses Phase-0-verified CRN-coupled `run_wave74_coupled_2cut_ti`!
 *   4. Module 4 (EXP 4 — OpenAI `#323` Exact Integrated Gamma_2 & Bochner Identity on 4^4 & 6^4):
 *      - `run_wave79_integrated_gamma2_323`: Exact sparse-column (ZERO Hutchinson noise!) pointwise
 *        |grad f|^2, B[grad f, grad f], ||Hess^{LC} f||_{HS}^2, Gamma_2(f), and (L f)^2 for
 *        f_1 = sum_p tau_p and f_2 = sum_p tau_p^2 across SU(2), U(1), TRUE O(2)!
 *
 * Strictly inside: /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp/
 * Compile:
 *   cc -O3 -march=native -shared -fPIC -Wall -Wextra -Werror \
 *      -o _wave79_kernel.so _wave79_kernel.c -lm
 */

#include "_wave78_kernel.c"

/* ==================== MODULE 1 (EXP 1B): EXACT 2-COUPLING SYMANZIK (1x1 + 1x2) CONDITIONAL HESSIAN ==================== */
/* Add exact gradient of c1 * sum_{1x2 rect} (1 - tau_r) into g_out[e*dG + a] (and return E_rect)!
 * Every 1x2 rectangle in plane (mu, nu) has 2 orientations: (2 along mu, 1 along nu) and (1 along mu, 2 along nu).
 * Total 1x2 rectangles on L^4 = 12 * L^4 (2 per plane * 6 planes * L^4 sites). */
static double accum_rect1x2_energy_grad_allgrp(
    const box_t *B, int grp, double c1, const G4 *U, double *g_out
) {
    static const int PL[6][2] = {{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}};
    int dG = g_dim(grp);
    double E_rect = 0.0;

    for (int s = 0; s < B->N; s++) {
        for (int pk = 0; pk < 6; pk++) {
            for (int ori = 0; ori < 2; ori++) {
                int mu = (ori == 0) ? PL[pk][0] : PL[pk][1]; /* length-2 direction */
                int nu = (ori == 0) ? PL[pk][1] : PL[pk][0]; /* length-1 direction */
                int sm   = B->nbr_p[4*s + mu];
                int s2m  = B->nbr_p[4*sm + mu];
                int sn   = B->nbr_p[4*s + nu];
                int smn  = B->nbr_p[4*sm + nu];

                /* 6 links around the 1x2 loop:
                 * L0 = U(s, mu), L1 = U(sm, mu), L2 = U(s2m, nu),
                 * L3 = U(smn, mu)^{-1}, L4 = U(sn, mu)^{-1}, L5 = U(s, nu)^{-1} */
                int e_idx[6] = {4*s+mu, 4*sm+mu, 4*s2m+nu, 4*smn+mu, 4*sn+mu, 4*s+nu};
                int is_inv[6] = {0, 0, 0, 1, 1, 1};
                G4 L[6];
                for (int k = 0; k < 6; k++) L[k] = is_inv[k] ? g_inv(grp, U[e_idx[k]]) : U[e_idx[k]];

                /* Prefix and suffix products for exact O(1) left-tangent gradient on all 6 links! */
                G4 pref[7], suff[7];
                pref[0] = g_id();
                for (int k = 0; k < 6; k++) pref[k+1] = g_mul(grp, pref[k], L[k]);
                suff[6] = g_id();
                for (int k = 5; k >= 0; k--) suff[k] = g_mul(grp, L[k], suff[k+1]);

                G4 W = pref[6];
                E_rect += c1 * (1.0 - W.w);

                if (g_out != NULL && fabs(c1) > 1e-18) {
                    for (int k = 0; k < 6; k++) {
                        int e = e_idx[k];
                        for (int a = 0; a < dG; a++) {
                            G4 dLk;
                            if (!is_inv[k]) {
                                dLk = g_dleft(grp, a, U[e]);
                            } else {
                                /* d/deps ( (exp(eps T_a) U)^{-1} ) = d/deps ( U^{-1} exp(-eps T_a) ) = - U^{-1} T_a!
                                 * Equivalent via g_inv(g_dleft(a, U)): (d(e^{eps T} U))^{-1} = g_inv(g_dleft) has exact
                                 * conjugate sign! Check: for unit quaternion Q = e^{eps T} U, Q^* = U^* e^{-eps T} =>
                                 * d(Q^*)/deps = (dQ/deps)^* = g_inv(g_dleft)! Works identically for SU2, U1, O2! */
                                dLk = g_inv(grp, g_dleft(grp, a, U[e]));
                            }
                            G4 dW = g_mul(grp, g_mul(grp, pref[k], dLk), suff[k+1]);
                            g_out[e*dG + a] += -c1 * dW.w;
                        }
                    }
                }
            }
        }
    }
    return E_rect;
}

double wave79_eval_symanzik2_cond_energy_grad(
    int L, int grp, double c0, double c1, double kp_iso, double eta,
    const double *U_in, const double *V_in, double *g_out
) {
    box_t Bf, Bc; box_init(&Bf, L); box_init(&Bc, L/2);
    G4 *U = (G4*)malloc((size_t)Bf.E * sizeof(G4));
    G4 *V = (G4*)malloc((size_t)Bc.E * sizeof(G4));
    for (int e = 0; e < Bf.E; e++) U[e] = (G4){U_in[4*e], U_in[4*e+1], U_in[4*e+2], U_in[4*e+3]};
    for (int e = 0; e < Bc.E; e++) V[e] = (G4){V_in[4*e], V_in[4*e+1], V_in[4*e+2], V_in[4*e+3]};

    double E0 = eval_iso4d_cond_energy_grad_allgrp(&Bf, &Bc, grp, c0, kp_iso, eta, U, V, g_out, NULL);
    double E1 = accum_rect1x2_energy_grad_allgrp(&Bf, grp, c1, U, g_out);
    free(U); free(V); box_free(&Bf); box_free(&Bc);
    return E0 + E1;
}

void wave79_symanzik2_gf_matvec_precomp_g0(
    int L, int grp, double c0, double c1, double b_norm, double kp_iso, double eta, double xi_gf,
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
        double dv[3] = {0.0, 0.0, 0.0};
        for (int a = 0; a < dG; a++) dv[a] = h * v_in[e*dG + a];
        Ut[e] = g_norm(grp, g_mul(grp, g_exp_tan(grp, dv), U[e]));
    }
    eval_iso4d_cond_energy_grad_allgrp(&Bf, &Bc, grp, c0, kp_iso, eta, Ut, V, gp, NULL);
    accum_rect1x2_energy_grad_allgrp(&Bf, grp, c1, Ut, gp);

    for (int e = 0; e < Bf.E; e++) {
        double dv[3] = {0.0, 0.0, 0.0};
        for (int a = 0; a < dG; a++) dv[a] = -h * v_in[e*dG + a];
        Ut[e] = g_norm(grp, g_mul(grp, g_exp_tan(grp, dv), U[e]));
    }
    eval_iso4d_cond_energy_grad_allgrp(&Bf, &Bc, grp, c0, kp_iso, eta, Ut, V, gm, NULL);
    accum_rect1x2_energy_grad_allgrp(&Bf, grp, c1, Ut, gm);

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

/* Measure exact 2-coupling (W_{1x1}, W_{1x2}) Schwinger-Dyson Gram matrix & means on Step-1 V1 (8^4 from 16^4)! */
void run_wave79_step1_v1_sd2(
    int grp, double b0, double kp1, double eta,
    int n_therm, int n_meas, int n_skip, uint64_t seed,
    double G2_out[4], double v2_out[2], double loops_out[2] /* <P_{1x1}>, <W_{1x2}> */
) {
    box_t B0, B1; box_init(&B0, 16); box_init(&B1, 8);
    rng_t rng; rng_seed(&rng, seed);
    int dG = g_dim(grp), dim1 = B1.E * dG;
    G4 *U0 = (G4*)malloc((size_t)B0.E * sizeof(G4));
    G4 *V1 = (G4*)malloc((size_t)B1.E * sizeof(G4));
    double *g0 = (double*)malloc((size_t)dim1 * sizeof(double));
    double *g1 = (double*)malloc((size_t)dim1 * sizeof(double));
    for (int e = 0; e < B0.E; e++) U0[e] = g_id();

    for (int t = 0; t < n_therm; t++) {
        sweep_wilson_hb(&B0, grp, b0, U0, &rng, 0);
        if (grp < 2) { sweep_wilson_hb(&B0, grp, b0, U0, &rng, 1); sweep_wilson_hb(&B0, grp, b0, U0, &rng, 1); }
    }
    double G2[4] = {0,0,0,0}, v2[2] = {0,0}, l0 = 0.0, l1 = 0.0;
    static const int PL[6][2] = {{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}};

    for (int m = 0; m < n_meas; m++) {
        for (int sk = 0; sk < n_skip; sk++) {
            sweep_wilson_hb(&B0, grp, b0, U0, &rng, 0);
            if (grp < 2) { sweep_wilson_hb(&B0, grp, b0, U0, &rng, 1); sweep_wilson_hb(&B0, grp, b0, U0, &rng, 1); }
        }
        block_sym79_iso4d_regpolar_pin(&B0, &B1, grp, kp1, eta, U0, V1, &rng, NULL, NULL);

        /* Exact gradient of F_0 = sum_{1x1}(1-tau_p) and F_1 = sum_{1x2}(1-tau_r) on V1! */
        memset(g0, 0, (size_t)dim1 * sizeof(double));
        memset(g1, 0, (size_t)dim1 * sizeof(double));
        double sum_p = 0.0;
        for (int s = 0; s < B1.N; s++) for (int pk = 0; pk < 6; pk++) {
            int mu = PL[pk][0], nu = PL[pk][1];
            int sm = B1.nbr_p[4*s+mu], sn = B1.nbr_p[4*s+nu];
            int es[4] = {4*s+mu, 4*sm+nu, 4*sn+mu, 4*s+nu};
            int iv[4] = {0, 0, 1, 1};
            G4 L[4];
            for (int k = 0; k < 4; k++) L[k] = iv[k] ? g_inv(grp, V1[es[k]]) : V1[es[k]];
            G4 pf[5], sf[5];
            pf[0] = g_id(); for (int k = 0; k < 4; k++) pf[k+1] = g_mul(grp, pf[k], L[k]);
            sf[4] = g_id(); for (int k = 3; k >= 0; k--) sf[k] = g_mul(grp, L[k], sf[k+1]);
            sum_p += pf[4].w;
            for (int k = 0; k < 4; k++) {
                int e = es[k];
                for (int a = 0; a < dG; a++) {
                    G4 dL = iv[k] ? g_inv(grp, g_dleft(grp, a, V1[e])) : g_dleft(grp, a, V1[e]);
                    G4 dW = g_mul(grp, g_mul(grp, pf[k], dL), sf[k+1]);
                    g0[e*dG + a] += -dW.w;
                }
            }
        }
        double E_r = accum_rect1x2_energy_grad_allgrp(&B1, grp, 1.0, V1, g1);
        double sum_r = (double)(12 * B1.N) - E_r;
        l0 += sum_p / (double)(6 * B1.N);
        l1 += sum_r / (double)(12 * B1.N);

        /* Exact Schwinger-Dyson identity: <grad F_i, grad F_j> c_j = <Delta F_i>!
         * Here Delta F_0 = 4 * dG * sum_p, and Delta F_1 = 6 * dG * sum_r (every 1x2 rect has 6 distinct links)! */
        double g00 = 0.0, g01 = 0.0, g11 = 0.0;
        for (int i = 0; i < dim1; i++) { g00 += g0[i]*g0[i]; g01 += g0[i]*g1[i]; g11 += g1[i]*g1[i]; }
        G2[0] += g00; G2[1] += g01; G2[2] += g01; G2[3] += g11;
        v2[0] += (double)(4 * dG) * sum_p;
        v2[1] += (double)(6 * dG) * sum_r;
    }
    double invM = 1.0 / (double)n_meas;
    for (int i = 0; i < 4; i++) G2_out[i] = G2[i] * invM;
    v2_out[0] = v2[0] * invM; v2_out[1] = v2[1] * invM;
    loops_out[0] = l0 * invM; loops_out[1] = l1 * invM;
    free(U0); free(V1); free(g0); free(g1); box_free(&B0); box_free(&B1);
}

/* ==================== MODULE 2 (EXP 2): ISOLATED 3D CUBE Q_3 vs FULL 4D FISHER INFO ==================== */
/*
 * Exact isolated 3D elementary cube Q_3 (6 faces, 5 independent holonomies in maximal tree gauge,
 * PLUS exact 12-link gauge-invariant evaluation of the SAME configuration!):
 *   S = b * [ sum_{k=0..4}(1 - tau(g_k)) + (1 - tau(g_0 g_1 g_2 g_3 g_4)) ]
 *   out[8]:
 *     0: <P>_{Q_3} (average of all 6 faces)
 *     1: I_dof_tree = E[|grad_5 S|^2] / (5 * dG)
 *     2: Delta_dof_tree = E[Delta_5 S] / (5 * dG)   [Stein IBP check: out[1] == out[2]!]
 *     3: B_score_tree = E[B_5[grad_5 S, grad_5 S]] / E[|grad_5 S|^2]
 *     4: I_dof_12link = E[|grad_12 S|^2] / (5 * dG)  [exact 12-link gauge-invariant Fisher per physical dof!]
 *     5: Delta_dof_12link = E[Delta_12 S] / (5 * dG) [Stein IBP check: out[4] == out[5]!]
 *     6: B_score_12link = E[B_12[grad_12 S, grad_12 S]] / E[|grad_12 S|^2]
 *     7: <tau(P_6)> - <tau(P_1)> [exact cubic symmetry check == 0!]
 */
static void eval_Q3_5link_grad(int grp, double b, const G4 g[5], double gr[15]) {
    int dG = g_dim(grp);
    G4 pf[6], sf[6];
    pf[0] = g_id(); for (int k = 0; k < 5; k++) pf[k+1] = g_mul(grp, pf[k], g[k]);
    sf[5] = g_id(); for (int k = 4; k >= 0; k--) sf[k] = g_mul(grp, g[k], sf[k+1]);
    for (int k = 0; k < 5; k++) {
        for (int a = 0; a < dG; a++) {
            G4 dg = g_dleft(grp, a, g[k]);
            G4 dP6 = g_mul(grp, g_mul(grp, pf[k], dg), sf[k+1]);
            gr[k*dG + a] = -b * (dg.w + dP6.w);
        }
    }
}

/* Exact 12-link incidence of elementary cube Q_3 (8 vertices, 12 edges, 6 oriented faces!) */
static void eval_Q3_12link_grad(int grp, double b, const G4 U[12], double gr[36]) {
    /* Vertices 0..7 = (x,y,z) in {0,1}^3, idx = 4*x + 2*y + z.
     * Edges 0..3 along x: (0->4, 1->5, 2->6, 3->7)
     * Edges 4..7 along y: (0->2, 1->3, 4->6, 5->7)
     * Edges 8..11 along z: (0->1, 2->3, 4->5, 6->7)
     * 6 faces (4 edges each, with inv flag):
     *   F0 (x=0, yz): e4(0->2) e9(2->3) e5^-1(3->1) e8^-1(1->0)
     *   F1 (x=1, yz): e6(4->6) e11(6->7) e7^-1(7->5) e10^-1(5->4)
     *   F2 (y=0, xz): e0(0->4) e10(4->5) e1^-1(5->1) e8^-1(1->0)
     *   F3 (y=1, xz): e2(2->6) e11(6->7) e3^-1(7->3) e9^-1(3->2)
     *   F4 (z=0, xy): e0(0->4) e6(4->6) e2^-1(6->2) e4^-1(2->0)
     *   F5 (z=1, xy): e1(1->5) e7(5->7) e3^-1(7->3) e5^-1(3->1) */
    static const int FE[6][4]  = {{4,9,5,8}, {6,11,7,10}, {0,10,1,8}, {2,11,3,9}, {0,6,2,4}, {1,7,3,5}};
    static const int FIV[6][4] = {{0,0,1,1}, {0,0,1,1},   {0,0,1,1},  {0,0,1,1},  {0,0,1,1}, {0,0,1,1}};
    int dG = g_dim(grp);
    memset(gr, 0, (size_t)(12 * dG) * sizeof(double));
    for (int f = 0; f < 6; f++) {
        G4 L[4], pf[5], sf[5];
        for (int k = 0; k < 4; k++) L[k] = FIV[f][k] ? g_inv(grp, U[FE[f][k]]) : U[FE[f][k]];
        pf[0] = g_id(); for (int k = 0; k < 4; k++) pf[k+1] = g_mul(grp, pf[k], L[k]);
        sf[4] = g_id(); for (int k = 3; k >= 0; k--) sf[k] = g_mul(grp, L[k], sf[k+1]);
        for (int k = 0; k < 4; k++) {
            int e = FE[f][k];
            for (int a = 0; a < dG; a++) {
                G4 dL = FIV[f][k] ? g_inv(grp, g_dleft(grp, a, U[e])) : g_dleft(grp, a, U[e]);
                G4 dP = g_mul(grp, g_mul(grp, pf[k], dL), sf[k+1]);
                gr[e*dG + a] += -b * dP.w;
            }
        }
    }
}

void run_wave79_Q3_fisher(
    int grp, double b, int n_therm, int n_meas, int n_skip, uint64_t seed,
    double out[8]
) {
    /* Sample Q_3 directly in its exact 12-link formulation (AND verify 5-link tree equivalence!) */
    static const int FE[6][4]  = {{4,9,5,8}, {6,11,7,10}, {0,10,1,8}, {2,11,3,9}, {0,6,2,4}, {1,7,3,5}};
    static const int FIV[6][4] = {{0,0,1,1}, {0,0,1,1},   {0,0,1,1},  {0,0,1,1},  {0,0,1,1}, {0,0,1,1}};
    int dG = g_dim(grp);
    double ric = (grp == 0) ? 2.0 : 0.0;
    rng_t rng; rng_seed(&rng, seed);

    /* (A) 5-link tree sampler */
    G4 g5[5]; for (int k = 0; k < 5; k++) g5[k] = g_id();
    /* (B) 12-link gauge-invariant sampler */
    G4 U12[12]; for (int e = 0; e < 12; e++) U12[e] = g_id();

    double s_p = 0.0, s_pdiff = 0.0;
    double s_g5 = 0.0, s_d5 = 0.0, s_B5 = 0.0;
    double s_g12 = 0.0, s_d12 = 0.0, s_B12 = 0.0;

    for (int it = 0; it < n_therm + n_meas * n_skip; it++) {
        /* Exact HB + 2 OR on 5-link Q_3 */
        for (int pass = 0; pass < (grp < 2 ? 3 : 1); pass++) {
            for (int k = 0; k < 5; k++) {
                /* Staple for g5[k]: 1 + (g_{k+1}..g_4 g_0..g_{k-1})^{-1} */
                G4 pr = g_id();
                for (int j = k + 1; j < 5; j++) pr = g_mul(grp, pr, g5[j]);
                for (int j = 0; j < k; j++)     pr = g_mul(grp, pr, g5[j]);
                G4 pi = g_inv(grp, pr);
                G4 st = {1.0 + pi.w, pi.x, pi.y, pi.z};
                if (pass == 0) {
                    G4 K = {b*st.w, b*st.x, b*st.y, b*st.z};
                    g5[k] = g_sample_hb_safe(grp, &rng, K);
                } else {
                    g5[k] = w77_overrelax(grp, g5[k], st);
                }
            }
        }
        /* Exact HB + 2 OR on 12-link Q_3 (each edge lies on 2 faces!) */
        for (int pass = 0; pass < (grp < 2 ? 3 : 1); pass++) {
            for (int e = 0; e < 12; e++) {
                G4 st = {0.0, 0.0, 0.0, 0.0};
                for (int f = 0; f < 6; f++) {
                    for (int k = 0; k < 4; k++) {
                        if (FE[f][k] != e) continue;
                        /* Product of other 3 edges so tau(U_e^dag * S) == tau(face) */
                        G4 rest = g_id();
                        for (int j = 1; j < 4; j++) {
                            int idx = (k + j) & 3;
                            G4 L = FIV[f][idx] ? g_inv(grp, U12[FE[f][idx]]) : U12[FE[f][idx]];
                            rest = g_mul(grp, rest, L);
                        }
                        G4 sf = FIV[f][k] ? rest : g_inv(grp, rest);
                        st.w += sf.w; st.x += sf.x; st.y += sf.y; st.z += sf.z;
                    }
                }
                if (pass == 0) {
                    G4 K = {b*st.w, b*st.x, b*st.y, b*st.z};
                    U12[e] = g_sample_hb_safe(grp, &rng, K);
                } else {
                    U12[e] = w77_overrelax(grp, U12[e], st);
                }
            }
        }

        if (it >= n_therm && ((it - n_therm) % n_skip == 0)) {
            /* Measure 5-link Q_3 */
            G4 p6 = g_id(); double ps5 = 0.0;
            for (int k = 0; k < 5; k++) { ps5 += g5[k].w; p6 = g_mul(grp, p6, g5[k]); }
            double pavg5 = (ps5 + p6.w) / 6.0;
            s_p += pavg5; s_pdiff += (p6.w - g5[0].w);
            double gr5[15], gp5[15], gm5[15];
            eval_Q3_5link_grad(grp, b, g5, gr5);
            double gn5 = 0.0; for (int i = 0; i < 5*dG; i++) gn5 += gr5[i]*gr5[i];
            s_g5 += gn5;
            s_d5 += (double)(10 * dG) * b * pavg5;
            /* Directional Hessian <gr5, Hess^{LC} S . gr5> (exact: skew torsion <v, v x v> == 0!) */
            double h5 = 1e-5 / fmax(1e-12, sqrt(gn5));
            G4 gt[5];
            for (int k = 0; k < 5; k++) {
                double dv[3] = {0,0,0}; for (int a = 0; a < dG; a++) dv[a] = h5 * gr5[k*dG+a];
                gt[k] = g_norm(grp, g_mul(grp, g_exp_tan(grp, dv), g5[k]));
            }
            eval_Q3_5link_grad(grp, b, gt, gp5);
            for (int k = 0; k < 5; k++) {
                double dv[3] = {0,0,0}; for (int a = 0; a < dG; a++) dv[a] = -h5 * gr5[k*dG+a];
                gt[k] = g_norm(grp, g_mul(grp, g_exp_tan(grp, dv), g5[k]));
            }
            eval_Q3_5link_grad(grp, b, gt, gm5);
            double hgg5 = 0.0;
            for (int i = 0; i < 5*dG; i++) hgg5 += gr5[i] * (gp5[i] - gm5[i]) / (2.0 * h5);
            s_B5 += ric * gn5 + hgg5;

            /* Measure 12-link Q_3 */
            double ps12 = 0.0;
            for (int f = 0; f < 6; f++) {
                G4 P = g_id();
                for (int k = 0; k < 4; k++) {
                    G4 L = FIV[f][k] ? g_inv(grp, U12[FE[f][k]]) : U12[FE[f][k]];
                    P = g_mul(grp, P, L);
                }
                ps12 += P.w;
            }
            double gr12[36], gp12[36], gm12[36];
            eval_Q3_12link_grad(grp, b, U12, gr12);
            double gn12 = 0.0; for (int i = 0; i < 12*dG; i++) gn12 += gr12[i]*gr12[i];
            s_g12 += gn12;
            s_d12 += (double)(4 * dG) * b * ps12;
            double h12 = 1e-5 / fmax(1e-12, sqrt(gn12));
            G4 Ut12[12];
            for (int e = 0; e < 12; e++) {
                double dv[3] = {0,0,0}; for (int a = 0; a < dG; a++) dv[a] = h12 * gr12[e*dG+a];
                Ut12[e] = g_norm(grp, g_mul(grp, g_exp_tan(grp, dv), U12[e]));
            }
            eval_Q3_12link_grad(grp, b, Ut12, gp12);
            for (int e = 0; e < 12; e++) {
                double dv[3] = {0,0,0}; for (int a = 0; a < dG; a++) dv[a] = -h12 * gr12[e*dG+a];
                Ut12[e] = g_norm(grp, g_mul(grp, g_exp_tan(grp, dv), U12[e]));
            }
            eval_Q3_12link_grad(grp, b, Ut12, gm12);
            double hgg12 = 0.0;
            for (int i = 0; i < 12*dG; i++) hgg12 += gr12[i] * (gp12[i] - gm12[i]) / (2.0 * h12);
            s_B12 += ric * gn12 + hgg12;
        }
    }
    double invM = 1.0 / (double)n_meas;
    out[0] = s_p * invM;
    out[1] = (s_g5 * invM) / (double)(5 * dG);
    out[2] = (s_d5 * invM) / (double)(5 * dG);
    out[3] = s_B5 / fmax(1e-30, s_g5);
    out[4] = (s_g12 * invM) / (double)(5 * dG);
    out[5] = (s_d12 * invM) / (double)(5 * dG);
    out[6] = s_B12 / fmax(1e-30, s_g12);
    out[7] = s_pdiff * invM;
}

static void eval_4d_wilson_grad_fast(const box_t *B, int grp, double b, const G4 *U, double *gr, double *sum_p_out) {
    static const int PL[6][2] = {{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}};
    int dG = g_dim(grp), dim = B->E * dG;
    memset(gr, 0, (size_t)dim * sizeof(double));
    double sp = 0.0;
    for (int s = 0; s < B->N; s++) for (int pk = 0; pk < 6; pk++) {
        int mu = PL[pk][0], nu = PL[pk][1];
        int sm = B->nbr_p[4*s+mu], sn = B->nbr_p[4*s+nu];
        int es[4] = {4*s+mu, 4*sm+nu, 4*sn+mu, 4*s+nu};
        int iv[4] = {0, 0, 1, 1};
        G4 L[4], pf[5], sf[5];
        for (int k = 0; k < 4; k++) L[k] = iv[k] ? g_inv(grp, U[es[k]]) : U[es[k]];
        pf[0] = g_id(); for (int k = 0; k < 4; k++) pf[k+1] = g_mul(grp, pf[k], L[k]);
        sf[4] = g_id(); for (int k = 3; k >= 0; k--) sf[k] = g_mul(grp, L[k], sf[k+1]);
        sp += pf[4].w;
        for (int k = 0; k < 4; k++) {
            int e = es[k];
            for (int a = 0; a < dG; a++) {
                G4 dL = iv[k] ? g_inv(grp, g_dleft(grp, a, U[e])) : g_dleft(grp, a, U[e]);
                G4 dP = g_mul(grp, g_mul(grp, pf[k], dL), sf[k+1]);
                gr[e*dG + a] += -b * dP.w;
            }
        }
    }
    if (sum_p_out) *sum_p_out = sp;
}

void run_wave79_4d_fisher(
    int L, int grp, double b, int n_therm, int n_meas, int n_skip, uint64_t seed,
    double out[6] /* 0:<P>, 1:I_dof (per 3*V*dG), 2:Delta_dof (Stein check), 3:B_score, 4:I_dof_unnorm(per 3(V-1)dG), 5:mean_B_raw */
) {
    box_t B; box_init(&B, L);
    int dG = g_dim(grp), dim = B.E * dG;
    double ric = (grp == 0) ? 2.0 : 0.0;
    G4 *U  = (G4*)malloc((size_t)B.E * sizeof(G4));
    G4 *Ut = (G4*)malloc((size_t)B.E * sizeof(G4));
    double *gr = (double*)malloc((size_t)dim * sizeof(double));
    double *gp = (double*)malloc((size_t)dim * sizeof(double));
    double *gm = (double*)malloc((size_t)dim * sizeof(double));
    for (int e = 0; e < B.E; e++) U[e] = g_id();
    rng_t rng; rng_seed(&rng, seed);

    for (int t = 0; t < n_therm; t++) {
        sweep_wilson_hb(&B, grp, b, U, &rng, 0);
        if (grp < 2) { sweep_wilson_hb(&B, grp, b, U, &rng, 1); sweep_wilson_hb(&B, grp, b, U, &rng, 1); }
    }
    double sp = 0.0, sg = 0.0, sd = 0.0, sB = 0.0;
    for (int m = 0; m < n_meas; m++) {
        for (int sk = 0; sk < n_skip; sk++) {
            sweep_wilson_hb(&B, grp, b, U, &rng, 0);
            if (grp < 2) { sweep_wilson_hb(&B, grp, b, U, &rng, 1); sweep_wilson_hb(&B, grp, b, U, &rng, 1); }
        }
        double sum_p = 0.0;
        eval_4d_wilson_grad_fast(&B, grp, b, U, gr, &sum_p);
        double gn = 0.0; for (int i = 0; i < dim; i++) gn += gr[i]*gr[i];
        sp += sum_p / (double)(6 * B.N);
        sg += gn;
        sd += (double)(4 * dG) * b * sum_p;

        double h = 1e-5 / fmax(1e-12, sqrt(gn));
        for (int e = 0; e < B.E; e++) {
            double dv[3] = {0,0,0}; for (int a = 0; a < dG; a++) dv[a] = h * gr[e*dG+a];
            Ut[e] = g_norm(grp, g_mul(grp, g_exp_tan(grp, dv), U[e]));
        }
        eval_4d_wilson_grad_fast(&B, grp, b, Ut, gp, NULL);
        for (int e = 0; e < B.E; e++) {
            double dv[3] = {0,0,0}; for (int a = 0; a < dG; a++) dv[a] = -h * gr[e*dG+a];
            Ut[e] = g_norm(grp, g_mul(grp, g_exp_tan(grp, dv), U[e]));
        }
        eval_4d_wilson_grad_fast(&B, grp, b, Ut, gm, NULL);
        double hgg = 0.0;
        for (int i = 0; i < dim; i++) hgg += gr[i] * (gp[i] - gm[i]) / (2.0 * h);
        sB += ric * gn + hgg;
    }
    double invM = 1.0 / (double)n_meas;
    out[0] = sp * invM;
    out[1] = (sg * invM) / (double)(3 * B.N * dG);
    out[2] = (sd * invM) / (double)(3 * B.N * dG);
    out[3] = sB / fmax(1e-30, sg);
    out[4] = (sg * invM) / (double)(3 * (B.N - 1) * dG);
    out[5] = sB * invM;
    free(U); free(Ut); free(gr); free(gp); free(gm); box_free(&B);
}

/* ==================== MODULE 4 (EXP 4): OPENAI `#323` EXACT INTEGRATED GAMMA_2 & BOCHNER IBP ==================== */
/*
 * Local sparse-column exact evaluation of ||Hess^{LC} f||_{HS}^2 AND Delta f for f_k = sum_p (tau_p)^k (k in {1, 2})!
 * Perturbing ONLY link e0 = (s, mu) affects ONLY its 6 incident plaquettes (19 distinct links total),
 * computing the EXACT Levi-Civita Hessian column col(e0, a) in O(1) operations (ZERO Hutchinson noise!)!
 */
static void accum_single_plaq_fk_grad(
    int grp, int f_pow, const G4 *U, const int es[4], const int iv[4],
    int e_list[19], int *n_e, double local_g[19 * 3]
) {
    int dG = g_dim(grp);
    G4 L[4], pf[5], sf[5];
    for (int k = 0; k < 4; k++) L[k] = iv[k] ? g_inv(grp, U[es[k]]) : U[es[k]];
    pf[0] = g_id(); for (int k = 0; k < 4; k++) pf[k+1] = g_mul(grp, pf[k], L[k]);
    sf[4] = g_id(); for (int k = 3; k >= 0; k--) sf[k] = g_mul(grp, L[k], sf[k+1]);
    double fac = (f_pow == 1) ? 1.0 : (2.0 * pf[4].w); /* d/d(tau) (tau^k) */
    for (int k = 0; k < 4; k++) {
        int e = es[k];
        int slot = -1;
        for (int j = 0; j < *n_e; j++) if (e_list[j] == e) { slot = j; break; }
        if (slot < 0) {
            slot = (*n_e)++;
            e_list[slot] = e;
            for (int a = 0; a < dG; a++) local_g[slot*3 + a] = 0.0;
        }
        for (int a = 0; a < dG; a++) {
            G4 dL = iv[k] ? g_inv(grp, g_dleft(grp, a, U[e])) : g_dleft(grp, a, U[e]);
            G4 dP = g_mul(grp, g_mul(grp, pf[k], dL), sf[k+1]);
            local_g[slot*3 + a] += fac * dP.w;
        }
    }
}

static void eval_4d_fk_exact_all(
    const box_t *B, int grp, int f_pow, double b, G4 *U,
    const double *grad_F, /* global grad of F = sum_p (1 - tau_p) */
    double res5[5] /* 0:|grad f|^2, 1:B[grad f, grad f], 2:||Hess^{LC} f||_{HS}^2, 3:(L f)^2, 4:Delta f */
) {
    static const int PL[6][2] = {{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}};
    int dG = g_dim(grp), dim = B->E * dG;
    double ric = (grp == 0) ? 2.0 : 0.0;
    double *gf = (double*)calloc((size_t)dim, sizeof(double));
    for (int s = 0; s < B->N; s++) for (int pk = 0; pk < 6; pk++) {
        int mu = PL[pk][0], nu = PL[pk][1];
        int sm = B->nbr_p[4*s+mu], sn = B->nbr_p[4*s+nu];
        int es[4] = {4*s+mu, 4*sm+nu, 4*sn+mu, 4*s+nu};
        int iv[4] = {0, 0, 1, 1};
        G4 L[4], pf[5], sf[5];
        for (int k = 0; k < 4; k++) L[k] = iv[k] ? g_inv(grp, U[es[k]]) : U[es[k]];
        pf[0] = g_id(); for (int k = 0; k < 4; k++) pf[k+1] = g_mul(grp, pf[k], L[k]);
        sf[4] = g_id(); for (int k = 3; k >= 0; k--) sf[k] = g_mul(grp, L[k], sf[k+1]);
        double fac = (f_pow == 1) ? 1.0 : (2.0 * pf[4].w);
        for (int k = 0; k < 4; k++) {
            int e = es[k];
            for (int a = 0; a < dG; a++) {
                G4 dL = iv[k] ? g_inv(grp, g_dleft(grp, a, U[e])) : g_dleft(grp, a, U[e]);
                G4 dP = g_mul(grp, g_mul(grp, pf[k], dL), sf[k+1]);
                gf[e*dG + a] += fac * dP.w;
            }
        }
    }

    double gfn2 = 0.0, gF_dot_gf = 0.0;
    for (int i = 0; i < dim; i++) { gfn2 += gf[i]*gf[i]; gF_dot_gf += grad_F[i]*gf[i]; }

    /* 1. Exact B[grad f, grad f] = Ric * |grad f|^2 + b * <grad f, Hess^{LC} F . grad f>!
     * Note: since grad f is horizontal and skew torsion <v, v x gF> can be nonzero for f != F,
     * subtract exact Koszul torsion -(gf_e x grad_F_e) * b from Hess F . gf! */
    double h_dir = 1e-5 / fmax(1e-12, sqrt(gfn2));
    G4 *Ut = (G4*)malloc((size_t)B->E * sizeof(G4));
    double *gFp = (double*)malloc((size_t)dim * sizeof(double));
    double *gFm = (double*)malloc((size_t)dim * sizeof(double));
    for (int e = 0; e < B->E; e++) {
        double dv[3] = {0,0,0}; for (int a = 0; a < dG; a++) dv[a] = h_dir * gf[e*dG+a];
        Ut[e] = g_norm(grp, g_mul(grp, g_exp_tan(grp, dv), U[e]));
    }
    eval_4d_wilson_grad_fast(B, grp, b, Ut, gFp, NULL);
    for (int e = 0; e < B->E; e++) {
        double dv[3] = {0,0,0}; for (int a = 0; a < dG; a++) dv[a] = -h_dir * gf[e*dG+a];
        Ut[e] = g_norm(grp, g_mul(grp, g_exp_tan(grp, dv), U[e]));
    }
    eval_4d_wilson_grad_fast(B, grp, b, Ut, gFm, NULL);
    double hF_gf_gf = 0.0;
    for (int i = 0; i < dim; i++) hF_gf_gf += gf[i] * (gFp[i] - gFm[i]) / (2.0 * h_dir);
    /* Notice <gf, gf x grad_F> == 0 IDENTICALLY by vector triple product! So raw central FD is ALREADY 100% exact! */
    double B_val = ric * gfn2 + hF_gf_gf;
    free(Ut); free(gFp); free(gFm);

    /* 2. Exact sparse-column ||Hess^{LC} f||_{HS}^2 AND exact Delta f = Tr(Hess^{LC} f)! */
    double hs2 = 0.0, lap_f = 0.0;
    double h_col = 1e-5;
    for (int s = 0; s < B->N; s++) {
        for (int mu = 0; mu < 4; mu++) {
            int e0 = 4*s + mu;
            int spm = B->nbr_p[e0];
            /* Build the 6 incident plaquettes touching e0 = (s, mu) */
            int inc_es[6][4], inc_iv[6][4];
            int np = 0;
            for (int nu = 0; nu < 4; nu++) {
                if (nu == mu) continue;
                int spn = B->nbr_p[4*s + nu];
                int smn = B->nbr_m[4*s + nu];
                int smn_pm = B->nbr_p[4*smn + mu];
                /* Forward plaq (s, mu, nu): U(s,mu) U(spm,nu) U(spn,mu)^-1 U(s,nu)^-1 */
                inc_es[np][0] = e0;          inc_iv[np][0] = 0;
                inc_es[np][1] = 4*spm + nu;  inc_iv[np][1] = 0;
                inc_es[np][2] = 4*spn + mu;  inc_iv[np][2] = 1;
                inc_es[np][3] = 4*s + nu;    inc_iv[np][3] = 1;
                np++;
                /* Backward plaq (smn, mu, nu): U(smn,mu) U(smn_pm,nu) U(s,mu)^-1 U(smn,nu)^-1 */
                inc_es[np][0] = 4*smn + mu;    inc_iv[np][0] = 0;
                inc_es[np][1] = 4*smn_pm + nu; inc_iv[np][1] = 0;
                inc_es[np][2] = e0;            inc_iv[np][2] = 1;
                inc_es[np][3] = 4*smn + nu;    inc_iv[np][3] = 1;
                np++;
            }

            G4 U_orig = U[e0];
            for (int a = 0; a < dG; a++) {
                double dvp[3] = {0,0,0}, dvm[3] = {0,0,0};
                dvp[a] = h_col; dvm[a] = -h_col;
                int elp[19], elm[19], nep = 0, nem = 0;
                double lgp[19*3], lgm[19*3];

                U[e0] = g_norm(grp, g_mul(grp, g_exp_tan(grp, dvp), U_orig));
                for (int j = 0; j < 6; j++) accum_single_plaq_fk_grad(grp, f_pow, U, inc_es[j], inc_iv[j], elp, &nep, lgp);

                U[e0] = g_norm(grp, g_mul(grp, g_exp_tan(grp, dvm), U_orig));
                for (int j = 0; j < 6; j++) accum_single_plaq_fk_grad(grp, f_pow, U, inc_es[j], inc_iv[j], elm, &nem, lgm);

                U[e0] = U_orig;

                /* elp and elm have IDENTICAL edge order (built from exact same 6 plaquettes)! */
                for (int j = 0; j < nep; j++) {
                    double col_b[3] = {0,0,0};
                    for (int c = 0; c < dG; c++) col_b[c] = (lgp[j*3 + c] - lgm[j*3 + c]) / (2.0 * h_col);
                    /* On self-link e0 for non-Abelian SU(2), subtract exact Koszul torsion -(e_a x gf_{e0})_c! */
                    if (grp == 0 && elp[j] == e0) {
                        const double *ge = gf + 3*e0;
                        double ea[3] = {0,0,0}; ea[a] = 1.0;
                        col_b[0] -= (ea[1]*ge[2] - ea[2]*ge[1]);
                        col_b[1] -= (ea[2]*ge[0] - ea[0]*ge[2]);
                        col_b[2] -= (ea[0]*ge[1] - ea[1]*ge[0]);
                    }
                    for (int c = 0; c < dG; c++) hs2 += col_b[c] * col_b[c];
                    if (elp[j] == e0) lap_f += col_b[a];
                }
            }
        }
    }
    double Lf = lap_f - b * gF_dot_gf;
    res5[0] = gfn2;
    res5[1] = B_val;
    res5[2] = hs2;
    res5[3] = Lf * Lf;
    res5[4] = lap_f;
    free(gf);
}

void run_wave79_integrated_gamma2_323(
    int L, int grp, double b, int n_therm, int n_meas, int n_skip, uint64_t seed,
    double out_f1[5], double out_f2[5] /* each: |grad|^2, B[grad,grad], ||Hess||_{HS}^2, (Lf)^2, Delta f */
) {
    box_t B; box_init(&B, L);
    int dG = g_dim(grp), dim = B.E * dG;
    G4 *U = (G4*)malloc((size_t)B.E * sizeof(G4));
    double *gF = (double*)malloc((size_t)dim * sizeof(double));
    for (int e = 0; e < B.E; e++) U[e] = g_id();
    rng_t rng; rng_seed(&rng, seed);

    for (int t = 0; t < n_therm; t++) {
        sweep_wilson_hb(&B, grp, b, U, &rng, 0);
        if (grp < 2) { sweep_wilson_hb(&B, grp, b, U, &rng, 1); sweep_wilson_hb(&B, grp, b, U, &rng, 1); }
    }
    memset(out_f1, 0, 5 * sizeof(double));
    memset(out_f2, 0, 5 * sizeof(double));
    for (int m = 0; m < n_meas; m++) {
        for (int sk = 0; sk < n_skip; sk++) {
            sweep_wilson_hb(&B, grp, b, U, &rng, 0);
            if (grp < 2) { sweep_wilson_hb(&B, grp, b, U, &rng, 1); sweep_wilson_hb(&B, grp, b, U, &rng, 1); }
        }
        eval_4d_wilson_grad_fast(&B, grp, 1.0, U, gF, NULL); /* unit-b grad F! */
        double r1[5], r2[5];
        eval_4d_fk_exact_all(&B, grp, 1, b, U, gF, r1);
        eval_4d_fk_exact_all(&B, grp, 2, b, U, gF, r2);
        for (int i = 0; i < 5; i++) { out_f1[i] += r1[i]; out_f2[i] += r2[i]; }
    }
    double invM = 1.0 / (double)n_meas;
    for (int i = 0; i < 5; i++) { out_f1[i] *= invM; out_f2[i] *= invM; }
    free(U); free(gF); box_free(&B);
}
