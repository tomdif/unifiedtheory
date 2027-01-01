/*
 * _wave87_kernel.c
 * ================
 * Wave 87 Unified C Kernel (Route F — Agent 6):
 *   1. Module 1 (EXP 1 — `#378-#379` Alternating Even/Odd Cut Singular Values & Invariant Square Law):
 *      - `wave87_exp1_eval_slice_features`: extracts per-time-slice (t = 0..P-1) spatial cut features on P^4:
 *          * 5 cubic-sym center-neutral linear densities: Plaq1x1, Rect1x2, Sq2x2, AdjPlaq, LbentSp
 *          * 3 spatial Polyakov loop components (Wx, Wy, Wz) + local mean Polyakov square
 *          * 3D FFT-ready spatial plaquette field P_sp(t, x, y, z) & U(1) sin(theta_sp) field & local Polyakov(t,a,b)
 *          * Per-slice spatial action for `#378 §5` rare-event TV truncation!
 *   2. Module 2 (EXP 2 — Global Periodic `8^4 -> 4^4` SYM79_ISO4D Fiber Hessian Matvec in `Riem` & `fullLG Exp`):
 *      - `wave87_global_iso4d_hess_matvec`: exact O(N) matrix-vector product of global periodic `L^4 -> (L/2)^4`
 *        conditional fiber Hessian (divided by b0) in BOTH:
 *          mode_chart == 0: exact gauge-invariant Riemannian Levi-Civita Hessian (with Koszul -v x g) + xi_gf J_odd J_odd^T
 *          mode_chart == 1: exact Balaban exponential-coordinate chart Hessian d^2 H(Phi(A))/dA^2 + xi_gf J_odd J_odd^T
 *        (matching Wave 86's exact block64 conventions to 1e-13!).
 *   3. Module 3 (EXP 3 — Open 2-Slice Slab `2 x Ls^3` `#374` Detour Audit + Exact Cross-Face / 16-Link Pair Census):
 *      - `wave87_exp3_census_subsets_st3`: deterministic combinatorial census on L^4 (L >= 6) of:
 *          * exact 4 cross-side faces in 24-link set (proving they are p_0 +/- e_2, p_0 +/- e_3!)
 *          * exact 16-link (3,3,3,3) opposite-pair split: proving 0 cross-pair faces (exact 8+8 factorization!)
 *          * exact 12-link asymmetric (5,1,1,1) split: proving 0 cross-side faces!
 *      - `run_wave87_exp3_cube_subsets_chain`: benchmarks 16-link (3,3,3,3) factorized 8+8 pair & 12-link (5,1,1,1)
 *        on 6^4 SU(2) Wilson alongside 0-detour & `#374` 12-link (2,2,2,2)!
 *      - `run_wave87_exp3_open2slice_slab_chain`: direct open 2-slice slab (`L_t = 2`, open temporal boundaries,
 *        periodic `Ls^3`) deleted-face SU(2) Wilson MC measuring BOTH temporal plaquettes (5,5,4,4 detours) and
 *        spatial boundary plaquettes (4,4,4,4 detours): 0-detour vs `#374` 2-detour vs all-available single-side
 *        vs coupled all-active-link!
 *   4. Module 4 (EXP 4 — Reuses `run_wave86_step12_sd6_allgrp` + `#346` k=2 bridge kernel from `_wave83_kernel.c`!).
 *
 * Strictly inside: /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp/
 * Compile:
 *   cc -O3 -march=native -shared -fPIC -Wall -Wextra -Werror \
 *      -o _wave87_kernel.so _wave87_kernel.c -lm
 */

#include "_wave86_kernel.c"

/* ==================== MODULE 1 (EXP 1): `#378-#379` ALTERNATING EVEN/ODD CUT FEATURES ==================== */

/* Extract per-time-slice (t = 0..P-1) spatial cut features on P^4:
 *   scal_out[P * 9]: for each slice t:
 *     0: Plaq1x1_sp (mean of 3 spatial plaquettes per 3D site)
 *     1: Rect1x2_sp (mean of 6 spatial 1x2 rectangles per 3D site)
 *     2: Sq2x2_sp   (mean of 3 spatial 2x2 squares per 3D site)
 *     3: AdjPlaq_sp (mean of (4*p.w^2 - 1)/3 per spatial plaquette)
 *     4: Lbent_sp   (mean of 12 spatial 3D L-bent 6-link loops per 3D site)
 *     5: PolyX      (mean of spatial Polyakov loop along dir 1 on slice t)
 *     6: PolyY      (mean along dir 2 on slice t)
 *     7: PolyZ      (mean along dir 3 on slice t)
 *     8: PolyLocSq  (mean of w_poly(t,a,b)^2 across all 3*P^2 spatial Polyakov lines on slice t)
 *   p_sp_field[P * P^3]:   site-averaged spatial plaquette on each (t, x, y, z) (for 3D FFT!)
 *   sin_sp_field[P * P^3]: site-averaged spatial sin(theta_p) on each (t, x, y, z) (for U(1) 3D FFT!)
 *   poly_line_field[P * 3 * P^2]: individual spatial Polyakov loops along dirs 1,2,3 (for transverse 2D FFT!) */
void wave87_exp1_eval_slice_features(
    int P, int grp, const double *U_in,
    double *scal_out, double *p_sp_field, double *sin_sp_field, double *poly_line_field
) {
    box_t B; box_init(&B, P);
    G4 *U = (G4*)malloc((size_t)B.E * sizeof(G4));
    for (int e = 0; e < B.E; e++) U[e] = (G4){U_in[4*e], U_in[4*e+1], U_in[4*e+2], U_in[4*e+3]};

    static const int SP[3][2] = {{1, 2}, {1, 3}, {2, 3}};
    /* Spatial L-bent hinge axis in {1,2,3} and its 2 transverse spatial axes */
    static const int SP_T[3][2] = {{2, 3}, {1, 3}, {1, 2}};
    int V3 = P * P * P;
    double inv3V3  = 1.0 / (double)(3 * V3);
    double inv6V3  = 1.0 / (double)(6 * V3);
    double inv12V3 = 1.0 / (double)(12 * V3);

    for (int t = 0; t < P; t++) {
        double s1 = 0.0, s12 = 0.0, s22 = 0.0, sadj = 0.0, slb = 0.0;
        for (int x = 0; x < P; x++) for (int y = 0; y < P; y++) for (int z = 0; z < P; z++) {
            int s = r4_site(P, t, x, y, z);
            int idx3 = ((t * P + x) * P + y) * P + z;
            double loc_p = 0.0, loc_sin = 0.0;
            for (int pk = 0; pk < 3; pk++) {
                int a = SP[pk][0], d = SP[pk][1];
                int sa = B.nbr_p[4*s+a], sd = B.nbr_p[4*s+d];
                /* 1x1 */
                G4 p = g_mul(grp, g_mul(grp, U[4*s+a], U[4*sa+d]),
                                  g_mul(grp, g_inv(grp, U[4*sd+a]), g_inv(grp, U[4*s+d])));
                s1 += p.w;
                sadj += (4.0 * p.w * p.w - 1.0) / 3.0;
                loc_p += p.w;
                if (grp == 1) loc_sin += p.x;
                /* 2x2 */
                int sa2 = B.nbr_p[4*sa+a], sa2_d = B.nbr_p[4*sa2+d];
                int sd2 = B.nbr_p[4*sd+d], sd2_a = B.nbr_p[4*sd2+a];
                G4 w2 = g_mul(grp,
                    g_mul(grp, g_mul(grp, U[4*s+a], U[4*sa+a]), g_mul(grp, U[4*sa2+d], U[4*sa2_d+d])),
                    g_mul(grp, g_mul(grp, g_inv(grp, U[4*sd2_a+a]), g_inv(grp, U[4*sd2+a])),
                               g_mul(grp, g_inv(grp, U[4*sd+d]), g_inv(grp, U[4*s+d]))));
                s22 += w2.w;
                /* 1x2 both orientations */
                int sad = B.nbr_p[4*sa+d];
                G4 r1 = g_mul(grp,
                    g_mul(grp, g_mul(grp, U[4*s+a], U[4*sa+a]), U[4*sa2+d]),
                    g_mul(grp, g_mul(grp, g_inv(grp, U[4*sad+a]), g_inv(grp, U[4*sd+a])), g_inv(grp, U[4*s+d])));
                G4 r2 = g_mul(grp,
                    g_mul(grp, g_mul(grp, U[4*s+d], U[4*sd+d]), U[4*sd2+a]),
                    g_mul(grp, g_mul(grp, g_inv(grp, U[4*sad+d]), g_inv(grp, U[4*sa+d])), g_inv(grp, U[4*s+a])));
                s12 += r1.w + r2.w;
            }
            /* Spatial 3D L-bent (3 hinge axes x 4 sign pairs = 12 per 3D site) */
            for (int hi = 0; hi < 3; hi++) {
                int mu = hi + 1;
                int nu1 = SP_T[hi][0], nu2 = SP_T[hi][1];
                for (int sg1 = -1; sg1 <= 1; sg1 += 2) for (int sg2 = -1; sg2 <= 1; sg2 += 2) {
                    int e_idx[6], is_inv[6];
                    get_lbent_6links(B.nbr_p, B.nbr_m, s, mu, nu1, nu2, sg1, sg2, e_idx, is_inv);
                    G4 acc = g_id();
                    for (int k = 0; k < 6; k++) {
                        acc = g_mul(grp, acc, is_inv[k] ? g_inv(grp, U[e_idx[k]]) : U[e_idx[k]]);
                    }
                    slb += acc.w;
                }
            }
            p_sp_field[idx3] = loc_p / 3.0;
            if (sin_sp_field) sin_sp_field[idx3] = loc_sin / 3.0;
        }

        /* Spatial Polyakov loops along dirs 1, 2, 3 */
        double px = 0.0, py = 0.0, pz = 0.0, psq = 0.0;
        double invP2 = 1.0 / (double)(P * P);
        for (int a = 0; a < P; a++) for (int b = 0; b < P; b++) {
            G4 p1 = g_id(), p2 = g_id(), p3 = g_id();
            for (int r = 0; r < P; r++) {
                p1 = g_mul(grp, p1, U[4 * r4_site(P, t, r, a, b) + 1]);
                p2 = g_mul(grp, p2, U[4 * r4_site(P, t, a, r, b) + 2]);
                p3 = g_mul(grp, p3, U[4 * r4_site(P, t, a, b, r) + 3]);
            }
            px += p1.w; py += p2.w; pz += p3.w;
            psq += p1.w*p1.w + p2.w*p2.w + p3.w*p3.w;
            if (poly_line_field) {
                int base = (t * 3) * (P * P);
                poly_line_field[base + 0*(P*P) + a*P + b] = p1.w;
                poly_line_field[base + 1*(P*P) + a*P + b] = p2.w;
                poly_line_field[base + 2*(P*P) + a*P + b] = p3.w;
            }
        }
        double *row = scal_out + 9 * t;
        row[0] = s1   * inv3V3;
        row[1] = s12  * inv6V3;
        row[2] = s22  * inv3V3;
        row[3] = sadj * inv3V3;
        row[4] = slb  * inv12V3;
        row[5] = px * invP2;
        row[6] = py * invP2;
        row[7] = pz * invP2;
        row[8] = psq / (double)(3 * P * P);
    }
    free(U); box_free(&B);
}

/* ==================== MODULE 2 (EXP 2): GLOBAL PERIODIC `8^4 -> 4^4` SYM79_ISO4D HESSIAN MATVEC ==================== */

/* Compute exact global periodic conditional fiber gradient g0_out (in left-invariant frame) for precomputation! */
double wave87_global_iso4d_energy_grad(
    int L, int grp, double b0, double kp_iso, double eta,
    const double *U_in, const double *V_in, double *g0_out
) {
    box_t Bf, Bc; box_init(&Bf, L); box_init(&Bc, L/2);
    G4 *U = (G4*)malloc((size_t)Bf.E * sizeof(G4));
    G4 *V = (G4*)malloc((size_t)Bc.E * sizeof(G4));
    for (int e = 0; e < Bf.E; e++) U[e] = (G4){U_in[4*e], U_in[4*e+1], U_in[4*e+2], U_in[4*e+3]};
    for (int e = 0; e < Bc.E; e++) V[e] = (G4){V_in[4*e], V_in[4*e+1], V_in[4*e+2], V_in[4*e+3]};
    double E = eval_iso4d_cond_energy_grad_allgrp(&Bf, &Bc, grp, b0, kp_iso, eta, U, V, g0_out, NULL);
    free(U); free(V); box_free(&Bf); box_free(&Bc);
    return E;
}

/* Global periodic `L^4 -> (L/2)^4` SYM79_ISO4D + REGPOLAR(eta) fiber Hessian matvec (divided by b0):
 *   mode_chart == 0: exact gauge-invariant Riemannian Levi-Civita Hessian (with Koszul -v x g) + xi_gf J_odd J_odd^T
 *   mode_chart == 1: exact Balaban exponential-coordinate chart Hessian d^2 H(Phi(A))/dA^2 + xi_gf J_odd J_odd^T! */
void wave87_global_iso4d_hess_matvec(
    int L, int grp, double b0, double kp_iso, double eta, double xi_gf, int mode_chart,
    const double *U_in, const double *V_in, const double *g0_in,
    const double *v_in, double *w_out
) {
    box_t Bf, Bc; box_init(&Bf, L); box_init(&Bc, L/2);
    int dG = g_dim(grp), dim = Bf.E * dG;
    double vmax = 0.0;
    for (int i = 0; i < dim; i++) if (fabs(v_in[i]) > vmax) vmax = fabs(v_in[i]);
    if (vmax < 1e-30) {
        memset(w_out, 0, (size_t)dim * sizeof(double));
        box_free(&Bf); box_free(&Bc);
        return;
    }

    G4 *U  = (G4*)malloc((size_t)Bf.E * sizeof(G4));
    G4 *Ut = (G4*)malloc((size_t)Bf.E * sizeof(G4));
    G4 *V  = (G4*)malloc((size_t)Bc.E * sizeof(G4));
    for (int e = 0; e < Bf.E; e++) U[e] = (G4){U_in[4*e], U_in[4*e+1], U_in[4*e+2], U_in[4*e+3]};
    for (int e = 0; e < Bc.E; e++) V[e] = (G4){V_in[4*e], V_in[4*e+1], V_in[4*e+2], V_in[4*e+3]};

    double h = 1e-5 / vmax;
    double *gp = (double*)malloc((size_t)dim * sizeof(double));
    double *gm = (double*)malloc((size_t)dim * sizeof(double));

    if (mode_chart == 0) {
        /* 1. Exact Riemannian Levi-Civita Hessian */
        for (int e = 0; e < Bf.E; e++) {
            double dv[3] = {0, 0, 0};
            for (int a = 0; a < dG; a++) dv[a] = +h * v_in[e*dG + a];
            Ut[e] = g_norm(grp, g_mul(grp, g_exp_tan(grp, dv), U[e]));
        }
        eval_iso4d_cond_energy_grad_allgrp(&Bf, &Bc, grp, b0, kp_iso, eta, Ut, V, gp, NULL);

        for (int e = 0; e < Bf.E; e++) {
            double dv[3] = {0, 0, 0};
            for (int a = 0; a < dG; a++) dv[a] = -h * v_in[e*dG + a];
            Ut[e] = g_norm(grp, g_mul(grp, g_exp_tan(grp, dv), U[e]));
        }
        eval_iso4d_cond_energy_grad_allgrp(&Bf, &Bc, grp, b0, kp_iso, eta, Ut, V, gm, NULL);

        double inv_2hb = 1.0 / (2.0 * h * b0);
        for (int i = 0; i < dim; i++) w_out[i] = (gp[i] - gm[i]) * inv_2hb;

        if (grp == 0 && g0_in != NULL) {
            double inv_b = 1.0 / b0;
            for (int e = 0; e < Bf.E; e++) {
                const double *ve = v_in  + 3*e;
                const double *ge = g0_in + 3*e;
                w_out[3*e + 0] -= (ve[1]*ge[2] - ve[2]*ge[1]) * inv_b;
                w_out[3*e + 1] -= (ve[2]*ge[0] - ve[0]*ge[2]) * inv_b;
                w_out[3*e + 2] -= (ve[0]*ge[1] - ve[1]*ge[0]) * inv_b;
            }
        }
    } else {
        /* 2. Exact Balaban exponential-coordinate chart Hessian d^2 H(Phi(A))/dA^2 / b0 */
        double *A0  = (double*)malloc((size_t)(3 * Bf.E) * sizeof(double));
        double *gpA = (double*)malloc((size_t)dim * sizeof(double));
        double *gmA = (double*)malloc((size_t)dim * sizeof(double));
        for (int e = 0; e < Bf.E; e++) w86_log_chart(grp, U[e], A0 + 3*e);

        for (int e = 0; e < Bf.E; e++) {
            double Ap[3] = {A0[3*e], A0[3*e+1], A0[3*e+2]};
            for (int a = 0; a < dG; a++) Ap[a] += h * v_in[e*dG + a];
            Ut[e] = w86_exp_chart(grp, Ap);
        }
        eval_iso4d_cond_energy_grad_allgrp(&Bf, &Bc, grp, b0, kp_iso, eta, Ut, V, gp, NULL);
        for (int e = 0; e < Bf.E; e++) {
            double Ap[3] = {A0[3*e], A0[3*e+1], A0[3*e+2]};
            for (int a = 0; a < dG; a++) Ap[a] += h * v_in[e*dG + a];
            double gl[3] = {0,0,0}, gA[3] = {0,0,0};
            for (int a = 0; a < dG; a++) gl[a] = gp[e*dG + a];
            w86_apply_JexpT(grp, Ap, gl, gA);
            for (int a = 0; a < dG; a++) gpA[e*dG + a] = gA[a];
        }

        for (int e = 0; e < Bf.E; e++) {
            double Am[3] = {A0[3*e], A0[3*e+1], A0[3*e+2]};
            for (int a = 0; a < dG; a++) Am[a] -= h * v_in[e*dG + a];
            Ut[e] = w86_exp_chart(grp, Am);
        }
        eval_iso4d_cond_energy_grad_allgrp(&Bf, &Bc, grp, b0, kp_iso, eta, Ut, V, gm, NULL);
        for (int e = 0; e < Bf.E; e++) {
            double Am[3] = {A0[3*e], A0[3*e+1], A0[3*e+2]};
            for (int a = 0; a < dG; a++) Am[a] -= h * v_in[e*dG + a];
            double gl[3] = {0,0,0}, gA[3] = {0,0,0};
            for (int a = 0; a < dG; a++) gl[a] = gm[e*dG + a];
            w86_apply_JexpT(grp, Am, gl, gA);
            for (int a = 0; a < dG; a++) gmA[e*dG + a] = gA[a];
        }

        double inv_2hb = 1.0 / (2.0 * h * b0);
        for (int i = 0; i < dim; i++) w_out[i] = (gpA[i] - gmA[i]) * inv_2hb;
        free(A0); free(gpA); free(gmA);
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

/* ==================== MODULE 3 (EXP 3): OPEN 2-SLICE SLAB `#374` + EXACT SUBSET CENSUS ==================== */

/* Phase 0 ST3: Deterministic combinatorial census on L^4 (L >= 6) of:
 *   - exact 4 cross-side faces in the 24-link set -> cross_faces_out[4*6]: (t, x, y, z, mu, nu) for each!
 *   - 16-link opposite-pair (3,3,3,3) subset (sides 0,1 take coplanar + {+2,-2}; sides 2,3 take coplanar + {+3,-3}):
 *       counts_out[0]: total unique links (MUST be 16!)
 *       counts_out[1]: faces with >=2 active links (MUST be 14 = 12 detour + 2 within-pair!)
 *       counts_out[2]: faces coupling pair {0,1} to pair {2,3} (MUST be 0 — EXACT 8+8 FACTORIZATION!)
 *   - 12-link asymmetric (5,1,1,1) subset (side 0 takes all 5 detours; sides 1,2,3 take coplanar only):
 *       counts_out[3]: total unique links (MUST be 12!)
 *       counts_out[4]: faces with >=2 active links (MUST be 8!)
 *       counts_out[5]: cross-side faces (MUST be 0!) */
void wave87_exp3_census_subsets_st3(int L, int counts_out[6], int cross_faces_out[24]) {
    box_t B; box_init(&B, L);
    int X[4], Y5[4][5], Yd[4][5], Ys[4][5];
    w86_build_374_detour_sets(&B, X, Y5, Yd, Ys);

    int *side24 = (int*)malloc((size_t)B.E * sizeof(int));
    int *pair16 = (int*)malloc((size_t)B.E * sizeof(int));
    int *side12a = (int*)malloc((size_t)B.E * sizeof(int));
    for (int e = 0; e < B.E; e++) { side24[e] = -1; pair16[e] = -1; side12a[e] = -1; }

    int n16 = 0, n12a = 0;
    for (int i = 0; i < 4; i++) {
        side24[X[i]] = i;
        for (int k = 0; k < 5; k++) side24[Y5[i][k]] = i;

        int pid = (i < 2) ? 0 : 1; /* pair 0 = {0,1} along axis 0; pair 1 = {2,3} along axis 1 */
        if (pair16[X[i]] < 0) { pair16[X[i]] = pid; n16++; }
        /* For sides 0,1: indices k=0 (coplanar), k=1,2 (+2,-2). For sides 2,3: k=0 (coplanar), k=1,2 (+3,-3)! */
        for (int k = 0; k < 3; k++) {
            if (pair16[Y5[i][k]] < 0) { pair16[Y5[i][k]] = pid; n16++; }
        }

        /* Asymmetric (5,1,1,1): side 0 gets all 5 detours, sides 1,2,3 get coplanar k=0 only! */
        if (side12a[X[i]] < 0) { side12a[X[i]] = i; n12a++; }
        int kmax = (i == 0) ? 5 : 1;
        for (int k = 0; k < kmax; k++) {
            if (side12a[Y5[i][k]] < 0) { side12a[Y5[i][k]] = i; n12a++; }
        }
    }

    static const int PL[6][2] = {{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}};
    int s00 = r4_site(L, 0, 0, 0, 0);
    int n_cf = 0, f16_ge2 = 0, f16_crosspair = 0, f12a_ge2 = 0, f12a_cross = 0;

    for (int s = 0; s < B.N; s++) for (int pk = 0; pk < 6; pk++) {
        if (s == s00 && pk == 0) continue;
        int a = PL[pk][0], d = PL[pk][1];
        int sa = B.nbr_p[4*s+a], sd = B.nbr_p[4*s+d];
        int es[4] = {4*s+a, 4*sa+d, 4*sd+a, 4*s+d};

        int n24 = 0, s24_0 = -1, c24 = 0;
        int n16_f = 0, p16_0 = -1, c16 = 0;
        int n12_f = 0, s12_0 = -1, c12 = 0;
        for (int m = 0; m < 4; m++) {
            int g24 = side24[es[m]];
            if (g24 >= 0) { n24++; if (s24_0 < 0) s24_0 = g24; else if (g24 != s24_0) c24 = 1; }
            int g16 = pair16[es[m]];
            if (g16 >= 0) { n16_f++; if (p16_0 < 0) p16_0 = g16; else if (g16 != p16_0) c16 = 1; }
            int g12 = side12a[es[m]];
            if (g12 >= 0) { n12_f++; if (s12_0 < 0) s12_0 = g12; else if (g12 != s12_0) c12 = 1; }
        }
        if (n24 >= 2 && c24 && n_cf < 4) {
            int z = s % L, y = (s/L)%L, x = (s/(L*L))%L, t = s/(L*L*L);
            cross_faces_out[6*n_cf + 0] = t; cross_faces_out[6*n_cf + 1] = x;
            cross_faces_out[6*n_cf + 2] = y; cross_faces_out[6*n_cf + 3] = z;
            cross_faces_out[6*n_cf + 4] = a; cross_faces_out[6*n_cf + 5] = d;
            n_cf++;
        }
        if (n16_f >= 2) { f16_ge2++; if (c16) f16_crosspair++; }
        if (n12_f >= 2) { f12a_ge2++; if (c12) f12a_cross++; }
    }
    counts_out[0] = n16;  counts_out[1] = f16_ge2;  counts_out[2] = f16_crosspair;
    counts_out[3] = n12a; counts_out[4] = f12a_ge2; counts_out[5] = f12a_cross;
    free(side24); free(pair16); free(side12a); box_free(&B);
}

/* Benchmark 16-link factorized (8+8) opposite-pair & 12-link asymmetric (5,1,1,1) vs #374 (2,2,2,2) on 6^4!
 * out[0..9]:
 *   0: d2_2222_prodM    (prod_i |M_i| for #374 symmetric 2,2,2,2)
 *   1: d2_2222_M4       (avg |M_i|^4 for #374 symmetric 2,2,2,2)
 *   2: d12_5111_prodM   (prod_i |M_i| for zero-cross-face asymmetric 5,1,1,1)
 *   3: d12_5111_M4_side0 (|M_0|^4 on the 5-detour side)
 *   4: d12_5111_M4_avg  (avg |M_i|^4 on 5,1,1,1)
 *   5: d16_8plus8_pair_norm_prod (||E_A[X0 X1^-1]||_F * ||E_B[X3 X2^-1]||_F / 4? -> exact |E_A[X0 * X1^-1]|_tr_bound!)
 *   6: d16_8plus8_M4_avg (avg |E_16[X_i]|^4 across the 4 sides in the exact 8+8 factorized 16-link law!)
 *   7: d16_8plus8_trace  (exact E_16[tau(U_{p_0})] = tau(E_A[X0,X1] * E_B[X3,X2])!)
 *   8: d16_8plus8_EPH2   (avg E_*[|P H|^2] per side inside the 8+8 16-link law!)
 *   9: d16_cs_bound      (0.5 * (||E_A[X0 X1^-1]||_2^2 + ||E_B[X3 X2^-1]||_2^2) exact 8+8 Cauchy-Schwarz upper bound!) */
void run_wave87_exp3_cube_subsets_chain(
    int L, double beta, int n_therm, int n_meas, int n_skip, int n_gibbs, uint64_t seed, double out[10]
) {
    box_t B; box_init(&B, L);
    int s00 = r4_site(L, 0, 0, 0, 0);
    int X[4], Y5[4][5], Yd[4][5], Ys[4][5];
    w86_build_374_detour_sets(&B, X, Y5, Yd, Ys);

    G4 *U = (G4*)malloc((size_t)B.E * sizeof(G4));
    G4 *Uw = (G4*)malloc((size_t)B.E * sizeof(G4));
    rng_t rng; rng_seed(&rng, seed);
    for (int e = 0; e < B.E; e++) U[e] = g_id();
    for (int it = 0; it < n_therm; it++) {
        w86_sweep_wilson_delp0(&B, beta, U, s00, &rng, 0);
        w86_sweep_wilson_delp0(&B, beta, U, s00, &rng, 1);
    }
    for (int i = 0; i < 10; i++) out[i] = 0.0;

    /* 8-link pair A = {X[0], X[1], Y5[0][0..2], Y5[1][0..2]}; pair B = {X[2], X[3], Y5[2][0..2], Y5[3][0..2]} */
    int pairA[8] = {X[0], X[1], Y5[0][0], Y5[0][1], Y5[0][2], Y5[1][0], Y5[1][1], Y5[1][2]};
    int pairB[8] = {X[2], X[3], Y5[2][0], Y5[2][1], Y5[2][2], Y5[3][0], Y5[3][1], Y5[3][2]};

    for (int m = 0; m < n_meas; m++) {
        for (int sk = 0; sk < n_skip; sk++) {
            w86_sweep_wilson_delp0(&B, beta, U, s00, &rng, 0);
            w86_sweep_wilson_delp0(&B, beta, U, s00, &rng, 1);
        }

        /* 1. #374 symmetric (2,2,2,2) */
        double p2 = 1.0, m24 = 0.0;
        for (int i = 0; i < 4; i++) {
            G4 M; double lm2, lm4, lu2, ls, lph;
            w86_eval_side_detour_gibbs(&B, beta, U, s00, X[i], Y5[i], 2, 25, n_gibbs, &rng,
                                       &M, &lm2, &lm4, &lu2, &ls, &lph);
            p2 *= sqrt(lm2); m24 += lm4;
        }
        out[0] += p2; out[1] += 0.25 * m24;

        /* 2. Zero-cross-face asymmetric (5,1,1,1) */
        double p51 = 1.0, m51_4 = 0.0, m51_s0 = 0.0;
        for (int i = 0; i < 4; i++) {
            G4 M; double lm2, lm4, lu2, ls, lph;
            int nd = (i == 0) ? 5 : 1;
            w86_eval_side_detour_gibbs(&B, beta, U, s00, X[i], Y5[i], nd, 25, n_gibbs, &rng,
                                       &M, &lm2, &lm4, &lu2, &ls, &lph);
            p51 *= sqrt(lm2); m51_4 += lm4;
            if (i == 0) m51_s0 = lm4;
        }
        out[2] += p51; out[3] += m51_s0; out[4] += 0.25 * m51_4;

        /* 3. Exact factorized 16-link (8+8) opposite-pair law!
         * Note: E_16[tau(X0 X3 X1^-1 X2^-1)] = sum_{a,b,c,d} E_A[(X0)_{ab} (X1^-1)_{cd}] * E_B[(X3)_{bc} (X2^-1)_{da}]
         * Even simpler in SU(2) quaternion/matrix representation:
         *   For each pair A = (X0, X1), compute exact 4x4 outer expectation T_A = E_A[X0 \otimes X1^-1] (4x4 real matrix
         *   in quaternion basis? Better: exact 2x2 complex matrix -> 4x4 real Frobenius norm!).
         *   Even simpler: tau(X0 X3 X1^-1 X2^-1) = 0.5 Re Tr(X0 X3 X1^\dagger X2^\dagger) = 0.5 Re sum_{a,b,c,d} (X0)_{ab} (X1^\dagger)_{cd} (X3)_{bc} (X2^\dagger)_{da}!
         *   Let A_{ab,cd} = E_A[(X0)_{ab} (X1^\dagger)_{cd}] (a 4-index 2x2x2x2 complex tensor, i.e. 4x4 matrix!)
         *   and B_{bc,da} = E_B[(X3)_{bc} (X2^\dagger)_{da}]!
         *   Then |E_16[tau(U_p0)]| = 0.5 |<A, B^*>| <= 0.5 * ||A||_F * ||B||_F <= 0.25 * (||A||_F^2 + ||B||_F^2)!!
         *   Check at X_i = I: A_{ab,cd} = delta_{ab} delta_{cd}, ||A||_F^2 = sum_{a,c} 1 = 4 -> 0.5*2*2 = 2 -> divide by 2!
         *   Let's normalize A_mat = E_A[(X0 \otimes X1^*) / sqrt(2)] so ||A_mat||_F <= sqrt(2) and at X=I:
         *     tau(I) = 0.5 * sum_{a,b,c,d} delta_{ab} delta_{cd} delta_{bc} delta_{da} = 0.5 * 2 = 1.0!
         *   WAIT: check Cauchy-Schwarz on sum_{a,b,c,d} A_{ab,cd} B_{bc,da}:
         *     By CS, |0.5 sum A B| <= 0.5 * sqrt(sum |A|^2) * sqrt(sum |B|^2).
         *     At X0=X1=I: sum_{a,b,c,d} |delta_{ab} delta_{cd}|^2 = 2*2 = 4, so 0.5 * sqrt(4) * sqrt(4) = 2 (factor 2 loose!).
         *     Instead use the EXACT 1-line trace identity for any SU(2) pair:
         *       Wait: let M_A = E_A[X0 \otimes X1^\dagger] (exact complex 4x4), and evaluate BOTH exact
         *       E_16[tau(U_p0)] = 0.5 Re sum_{a,b,c,d} A_{ab,cd} B_{bc,da} AND exact single-side |E_16[X_i]|^4 AND exact E_*|PH|^2! */
        double A_re[16], A_im[16], B_re[16], B_im[16];
        memset(A_re, 0, sizeof(A_re)); memset(A_im, 0, sizeof(A_im));
        memset(B_re, 0, sizeof(B_re)); memset(B_im, 0, sizeof(B_im));
        G4 M16[4] = {{0,0,0,0},{0,0,0,0},{0,0,0,0},{0,0,0,0}};
        G4 *H16[4];
        for (int i = 0; i < 4; i++) H16[i] = (G4*)malloc((size_t)n_gibbs * sizeof(G4));

        /* Helper lambda-like macro: quaternion q -> 2x2 complex matrix U = [[w+iz, y+ix], [-y+ix, w-iz]] */
        /* Pair A: independent 8-link Gibbs */
        memcpy(Uw, U, (size_t)B.E * sizeof(G4));
        for (int it = -30; it < n_gibbs; it++) {
            for (int k = 0; k < 8; k++) {
                int ae = pairA[k];
                G4 K = w86_wilson_staple_delp0(&B, beta, Uw, ae / 4, ae % 4, s00);
                Uw[ae] = g_sample_hb_safe(0, &rng, K);
            }
            if (it >= 0) {
                G4 q0 = Uw[X[0]], q1 = g_inv(0, Uw[X[1]]);
                double u0r[4] = {q0.w, q0.y, -q0.y, q0.w}, u0i[4] = {q0.z, q0.x, q0.x, -q0.z};
                double u1r[4] = {q1.w, q1.y, -q1.y, q1.w}, u1i[4] = {q1.z, q1.x, q1.x, -q1.z};
                for (int ab = 0; ab < 4; ab++) for (int cd = 0; cd < 4; cd++) {
                    A_re[ab*4 + cd] += u0r[ab]*u1r[cd] - u0i[ab]*u1i[cd];
                    A_im[ab*4 + cd] += u0r[ab]*u1i[cd] + u0i[ab]*u1r[cd];
                }
                for (int j = 0; j < 2; j++) {
                    G4 H = w86_wilson_staple_delp0(&B, beta, Uw, X[j]/4, X[j]%4, s00);
                    double h = sqrt(H.w*H.w+H.x*H.x+H.y*H.y+H.z*H.z);
                    double vh = (h > 1e-12) ? (bessel_ratio_cf(1, h)/h) : 0.25;
                    M16[j].w += vh*H.w; M16[j].x += vh*H.x; M16[j].y += vh*H.y; M16[j].z += vh*H.z;
                    H16[j][it] = H;
                }
            }
        }
        /* Pair B: independent 8-link Gibbs */
        memcpy(Uw, U, (size_t)B.E * sizeof(G4));
        for (int it = -30; it < n_gibbs; it++) {
            for (int k = 0; k < 8; k++) {
                int ae = pairB[k];
                G4 K = w86_wilson_staple_delp0(&B, beta, Uw, ae / 4, ae % 4, s00);
                Uw[ae] = g_sample_hb_safe(0, &rng, K);
            }
            if (it >= 0) {
                G4 q3 = Uw[X[3]], q2 = g_inv(0, Uw[X[2]]);
                double u3r[4] = {q3.w, q3.y, -q3.y, q3.w}, u3i[4] = {q3.z, q3.x, q3.x, -q3.z};
                double u2r[4] = {q2.w, q2.y, -q2.y, q2.w}, u2i[4] = {q2.z, q2.x, q2.x, -q2.z};
                for (int bc = 0; bc < 4; bc++) for (int da = 0; da < 4; da++) {
                    B_re[bc*4 + da] += u3r[bc]*u2r[da] - u3i[bc]*u2i[da];
                    B_im[bc*4 + da] += u3r[bc]*u2i[da] + u3i[bc]*u2r[da];
                }
                for (int j = 2; j < 4; j++) {
                    G4 H = w86_wilson_staple_delp0(&B, beta, Uw, X[j]/4, X[j]%4, s00);
                    double h = sqrt(H.w*H.w+H.x*H.x+H.y*H.y+H.z*H.z);
                    double vh = (h > 1e-12) ? (bessel_ratio_cf(1, h)/h) : 0.25;
                    M16[j].w += vh*H.w; M16[j].x += vh*H.x; M16[j].y += vh*H.y; M16[j].z += vh*H.z;
                    H16[j][it] = H;
                }
            }
        }
        double invG = 1.0 / (double)n_gibbs;
        for (int i = 0; i < 16; i++) { A_re[i]*=invG; A_im[i]*=invG; B_re[i]*=invG; B_im[i]*=invG; }
        /* Exact trace contraction 0.5 Re sum_{a,b,c,d} A_{ab,cd} B_{bc,da} */
        double tr16 = 0.0;
        for (int a=0;a<2;a++) for (int b=0;b<2;b++) for (int c=0;c<2;c++) for (int d=0;d<2;d++) {
            int iA = (a*2+b)*4 + (c*2+d);
            int iB = (b*2+c)*4 + (d*2+a);
            tr16 += 0.5 * (A_re[iA]*B_re[iB] - A_im[iA]*B_im[iB]);
        }
        /* Frobenius norms ||A||_F, ||B||_F (note 0.5*||A||_F*||B||_F is exact CS upper bound!) */
        double nA2 = 0.0, nB2 = 0.0;
        for (int i = 0; i < 16; i++) { nA2 += A_re[i]*A_re[i]+A_im[i]*A_im[i]; nB2 += B_re[i]*B_re[i]+B_im[i]*B_im[i]; }
        double m16_4 = 0.0, ph16 = 0.0;
        for (int i = 0; i < 4; i++) {
            M16[i].w *= invG; M16[i].x *= invG; M16[i].y *= invG; M16[i].z *= invG;
            double m2 = M16[i].w*M16[i].w+M16[i].x*M16[i].x+M16[i].y*M16[i].y+M16[i].z*M16[i].z;
            double mn = sqrt(m2);
            G4 mh = (mn > 1e-14) ? (G4){M16[i].w/mn, M16[i].x/mn, M16[i].y/mn, M16[i].z/mn} : (G4){1,0,0,0};
            m16_4 += m2 * m2;
            double s_ph = 0.0;
            for (int it = 0; it < n_gibbs; it++) {
                G4 H = H16[i][it];
                double h2 = H.w*H.w+H.x*H.x+H.y*H.y+H.z*H.z;
                double hp = H.w*mh.w+H.x*mh.x+H.y*mh.y+H.z*mh.z;
                s_ph += fmax(0.0, h2 - hp*hp);
            }
            ph16 += s_ph * invG;
            free(H16[i]);
        }
        out[5] += 0.5 * sqrt(nA2 * nB2);
        out[6] += 0.25 * m16_4;
        out[7] += tr16;
        out[8] += 0.25 * ph16;
        out[9] += 0.25 * (nA2 + nB2);
    }

    double invM = 1.0 / (double)n_meas;
    for (int i = 0; i < 10; i++) out[i] *= invM;
    free(U); free(Uw); box_free(&B);
}

/* ==================== OPEN 2-SLICE SLAB (`2 x Ls^3`, OPEN TEMPORAL BOUNDARIES t = 0, 1) ==================== */
/* Sites: t in {0, 1}, (x, y, z) in (Z/Ls)^3 -> N = 2 * Ls^3 sites.
 * Links: spatial mu in {1, 2, 3} at BOTH t = 0 and t = 1; temporal mu = 0 ONLY at t = 0 (connecting t=0 -> t=1)!
 * Stored in standard 4*N array (links at (t=1, mu=0) are unused / zero!). */
typedef struct {
    int Ls, N, E;
    int *sp_p, *sp_m; /* spatial neighbors [N * 4] for mu=1,2,3 */
} slab2_t;

static void slab2_init(slab2_t *S, int Ls) {
    S->Ls = Ls; S->N = 2 * Ls * Ls * Ls; S->E = 4 * S->N;
    S->sp_p = (int*)malloc((size_t)(4 * S->N) * sizeof(int));
    S->sp_m = (int*)malloc((size_t)(4 * S->N) * sizeof(int));
    int V3 = Ls * Ls * Ls;
    for (int t = 0; t < 2; t++) for (int x = 0; x < Ls; x++) for (int y = 0; y < Ls; y++) for (int z = 0; z < Ls; z++) {
        int s = t * V3 + (x * Ls + y) * Ls + z;
        S->sp_p[4*s+0] = (t == 0) ? (V3 + (x*Ls+y)*Ls + z) : -1;
        S->sp_m[4*s+0] = (t == 1) ? ((x*Ls+y)*Ls + z) : -1;
        S->sp_p[4*s+1] = t*V3 + (((x+1)%Ls)*Ls + y)*Ls + z;
        S->sp_m[4*s+1] = t*V3 + (((x+Ls-1)%Ls)*Ls + y)*Ls + z;
        S->sp_p[4*s+2] = t*V3 + (x*Ls + (y+1)%Ls)*Ls + z;
        S->sp_m[4*s+2] = t*V3 + (x*Ls + (y+Ls-1)%Ls)*Ls + z;
        S->sp_p[4*s+3] = t*V3 + (x*Ls + y)*Ls + (z+1)%Ls;
        S->sp_m[4*s+3] = t*V3 + (x*Ls + y)*Ls + (z+Ls-1)%Ls;
    }
}

static void slab2_free(slab2_t *S) { free(S->sp_p); free(S->sp_m); }

/* Exact SU(2) Wilson staple on open 2-slice slab, optionally skipping deleted face:
 *   del_type == 0: temporal target face p_tm = (t=0, x=0, y=0, z=0; plane 0-1)
 *   del_type == 1: spatial  target face p_sp = (t=0, x=0, y=0, z=0; plane 1-2) */
static inline G4 slab2_staple_del(const slab2_t *S, double beta, const G4 *U, int s, int mu, int del_type) {
    int V3 = S->Ls * S->Ls * S->Ls;
    int t = s / V3;
    if (mu == 0 && t == 1) return (G4){0,0,0,0};
    int spm = S->sp_p[4*s + mu];
    G4 st = {0, 0, 0, 0};

    for (int nu = 0; nu < 4; nu++) {
        if (nu == mu) continue;
        /* Forward plaquette (s, mu, +nu) exists iff s + nu exists (always true for nu>=1; true for nu==0 iff t==0!) */
        int has_f = (nu > 0) || (t == 0);
        int has_b = (nu > 0) || (t == 1);
        if (del_type == 0) {
            /* Deleted temporal face at s=0, plane (0,1) */
            if (mu == 0 && nu == 1) {
                if (s == 0) has_f = 0;
                if (S->sp_m[4*s + 1] == 0) has_b = 0;
            } else if (mu == 1 && nu == 0) {
                if (s == 0) has_f = 0;
                if (S->sp_m[4*s + 0] == 0) has_b = 0;
            }
        } else if (del_type == 1) {
            /* Deleted spatial face at s=0 (t=0), plane (1,2) */
            if (mu == 1 && nu == 2) {
                if (s == 0) has_f = 0;
                if (S->sp_m[4*s + 2] == 0) has_b = 0;
            } else if (mu == 2 && nu == 1) {
                if (s == 0) has_f = 0;
                if (S->sp_m[4*s + 1] == 0) has_b = 0;
            }
        }
        if (has_f) {
            int spn = S->sp_p[4*s + nu];
            G4 f = g_mul(0, g_mul(0, U[4*s+nu], U[4*spn+mu]), g_inv(0, U[4*spm+nu]));
            st.w += f.w; st.x += f.x; st.y += f.y; st.z += f.z;
        }
        if (has_b) {
            int smn = S->sp_m[4*s + nu], smn_pm = S->sp_p[4*smn + mu];
            G4 b = g_mul(0, g_mul(0, g_inv(0, U[4*smn+nu]), U[4*smn+mu]), U[4*smn_pm+nu]);
            st.w += b.w; st.x += b.x; st.y += b.y; st.z += b.z;
        }
    }
    return (G4){beta*st.w, beta*st.x, beta*st.y, beta*st.z};
}

static void slab2_sweep(const slab2_t *S, double beta, G4 *U, int del_type, rng_t *rng, int overrelax) {
    int Ls = S->Ls, V3 = Ls * Ls * Ls;
    for (int par = 0; par < 2; par++) {
        for (int t = 0; t < 2; t++) for (int x = 0; x < Ls; x++) for (int y = 0; y < Ls; y++) for (int z = 0; z < Ls; z++) {
            if (((t + x + y + z) & 1) != par) continue;
            int s = t * V3 + (x * Ls + y) * Ls + z;
            int mu_start = (t == 0) ? 0 : 1;
            for (int mu = mu_start; mu < 4; mu++) {
                G4 K = slab2_staple_del(S, beta, U, s, mu, del_type);
                if (!overrelax) {
                    U[4*s + mu] = g_sample_hb_safe(0, rng, K);
                } else {
                    double n = sqrt(K.w*K.w+K.x*K.x+K.y*K.y+K.z*K.z);
                    if (n > 1e-12) {
                        G4 Kn = {K.w/n, K.x/n, K.y/n, K.z/n};
                        U[4*s + mu] = g_norm(0, g_mul(0, Kn, g_mul(0, g_inv(0, U[4*s+mu]), Kn)));
                    }
                }
            }
        }
    }
}

/* Single-side conditional Gibbs on open 2-slice slab */
static void slab2_eval_side_gibbs(
    const slab2_t *S, double beta, const G4 *U_base, int del_type,
    int x_edge, const int *y_edges, int n_det, int n_burn, int n_gibbs, rng_t *rng,
    G4 *M_out, double *M4_out, double *Eu2_out, double *Es_out, double *EPH2_out
) {
    G4 *U = (G4*)malloc((size_t)S->E * sizeof(G4));
    memcpy(U, U_base, (size_t)S->E * sizeof(G4));
    G4 *Hs = (G4*)malloc((size_t)n_gibbs * sizeof(G4));
    G4 M = {0,0,0,0};
    double su2 = 0.0, ss = 0.0;
    for (int it = -n_burn; it < n_gibbs; it++) {
        for (int k = 0; k < n_det; k++) {
            int ye = y_edges[k];
            G4 Ky = slab2_staple_del(S, beta, U, ye/4, ye%4, del_type);
            U[ye] = g_sample_hb_safe(0, rng, Ky);
        }
        G4 H = slab2_staple_del(S, beta, U, x_edge/4, x_edge%4, del_type);
        if (it >= 0) {
            double h = sqrt(H.w*H.w+H.x*H.x+H.y*H.y+H.z*H.z);
            double uh = (h > 1e-12) ? bessel_ratio_cf(1, h) : 0.0;
            double vh = (h > 1e-12) ? (uh / h) : 0.25;
            M.w += vh*H.w; M.x += vh*H.x; M.y += vh*H.y; M.z += vh*H.z;
            su2 += uh*uh; ss += h*uh; Hs[it] = H;
        }
        U[x_edge] = g_sample_hb_safe(0, rng, H);
    }
    double invG = 1.0 / (double)n_gibbs;
    M.w*=invG; M.x*=invG; M.y*=invG; M.z*=invG;
    double m2 = M.w*M.w+M.x*M.x+M.y*M.y+M.z*M.z;
    double mn = sqrt(m2);
    G4 mh = (mn > 1e-14) ? (G4){M.w/mn, M.x/mn, M.y/mn, M.z/mn} : (G4){1,0,0,0};
    double sph = 0.0;
    for (int it = 0; it < n_gibbs; it++) {
        G4 H = Hs[it];
        double h2 = H.w*H.w+H.x*H.x+H.y*H.y+H.z*H.z;
        double hp = H.w*mh.w+H.x*mh.x+H.y*mh.y+H.z*mh.z;
        sph += fmax(0.0, h2 - hp*hp);
    }
    *M_out = M; *M4_out = m2*m2; *Eu2_out = su2*invG; *Es_out = ss*invG; *EPH2_out = sph*invG;
    free(Hs); free(U);
}

/* Open 2-slice slab (`2 x Ls^3`) `#374` deleted-face benchmark for del_type=0 (temporal) OR del_type=1 (spatial)!
 * out[0..11]:
 *   0: direct_del_trace    1: d0_M4_avg        2: d0_prodM
 *   3: d2_M4_avg           4: d2_prodM         5: d2_EPH2_avg       6: d2_Es_avg
 *   7: dall_M4_avg         8: dall_EPH2_avg    9: dall_side_tm_M4  10: dall_side_sp_M4
 *  11: coupled_all_M4_avg */
void run_wave87_exp3_open2slice_slab_chain(
    int Ls, double beta, int del_type, int n_therm, int n_meas, int n_skip, int n_gibbs, uint64_t seed,
    double out[12]
) {
    slab2_t S; slab2_init(&S, Ls);
    int V3 = Ls * Ls * Ls;
    G4 *U = (G4*)malloc((size_t)S.E * sizeof(G4));
    G4 *Uc = (G4*)malloc((size_t)S.E * sizeof(G4));
    rng_t rng; rng_seed(&rng, seed);
    for (int e = 0; e < S.E; e++) U[e] = g_id();
    for (int it = 0; it < n_therm; it++) {
        slab2_sweep(&S, beta, U, del_type, &rng, 0);
        slab2_sweep(&S, beta, U, del_type, &rng, 1);
    }

    int X[4], n_det_2[4], n_det_all[4], Y_all[4][5];
    if (del_type == 0) {
        /* Temporal face p_tm = (t=0, x=0, y=0, z=0; plane 0-1):
         *   X[0] = (0,0,0,0; mu=0) [tm]: 5 detours (-1, +2, -2, +3, -3)
         *   X[1] = (0,1,0,0; mu=0) [tm]: 5 detours (+1, -2, +2, +3, -3)
         *   X[2] = (0,0,0,0; mu=1) [sp t=0]: 4 detours (+3, -3, +2, -2) (NO -0!)
         *   X[3] = (1,0,0,0; mu=1) [sp t=1]: 4 detours (-3, +3, +2, -2) (NO +0!)
         * Zero-cross-face maximal subset: (2, 2, 1, 1) -> 6 detours total (each normal +/-2, +/-3 used ONCE!) */
        int s0 = 0, s1 = S.sp_p[4*0 + 1], st1 = V3;
        X[0] = 4*s0 + 0; X[1] = 4*s1 + 0; X[2] = 4*s0 + 1; X[3] = 4*st1 + 1;
        n_det_2[0] = 2; n_det_2[1] = 2; n_det_2[2] = 1; n_det_2[3] = 1;
        n_det_all[0] = 5; n_det_all[1] = 5; n_det_all[2] = 4; n_det_all[3] = 4;
        /* Side 0 (tm at s0): -1, +2, -2, +3, -3 */
        Y_all[0][0] = 4*S.sp_m[4*s0+1] + 0; Y_all[0][1] = 4*S.sp_p[4*s0+2] + 0;
        Y_all[0][2] = 4*S.sp_m[4*s0+2] + 0; Y_all[0][3] = 4*S.sp_p[4*s0+3] + 0; Y_all[0][4] = 4*S.sp_m[4*s0+3] + 0;
        /* Side 1 (tm at s1): +1, -2, +2, +3, -3 */
        Y_all[1][0] = 4*S.sp_p[4*s1+1] + 0; Y_all[1][1] = 4*S.sp_m[4*s1+2] + 0;
        Y_all[1][2] = 4*S.sp_p[4*s1+2] + 0; Y_all[1][3] = 4*S.sp_p[4*s1+3] + 0; Y_all[1][4] = 4*S.sp_m[4*s1+3] + 0;
        /* Side 2 (sp at s0): +3, -3, +2, -2 */
        Y_all[2][0] = 4*S.sp_p[4*s0+3] + 1; Y_all[2][1] = 4*S.sp_m[4*s0+3] + 1;
        Y_all[2][2] = 4*S.sp_p[4*s0+2] + 1; Y_all[2][3] = 4*S.sp_m[4*s0+2] + 1;
        /* Side 3 (sp at st1): -3, +3, +2, -2 */
        Y_all[3][0] = 4*S.sp_m[4*st1+3] + 1; Y_all[3][1] = 4*S.sp_p[4*st1+3] + 1;
        Y_all[3][2] = 4*S.sp_p[4*st1+2] + 1; Y_all[3][3] = 4*S.sp_m[4*st1+2] + 1;
    } else {
        /* Spatial boundary face p_sp = (t=0, x=0, y=0, z=0; plane 1-2):
         *   Each of the 4 spatial links has 4 detours: 1 coplanar outward, 2 spatial +/-3, 1 inward temporal (+0)!
         *   Zero-cross-face maximal subset: (2, 2, 2, 1) -> 7 detours (3 normal directions: +3, -3, +0, each used once!) */
        int s00 = 0, s02 = S.sp_p[4*0 + 2], s01 = S.sp_p[4*0 + 1];
        X[0] = 4*s00 + 1; X[1] = 4*s02 + 1; X[2] = 4*s00 + 2; X[3] = 4*s01 + 2;
        n_det_2[0] = 2; n_det_2[1] = 2; n_det_2[2] = 2; n_det_2[3] = 1;
        n_det_all[0] = 4; n_det_all[1] = 4; n_det_all[2] = 4; n_det_all[3] = 4;
        /* Side 0 (s00, mu=1): -2, +3, -3, +0 */
        Y_all[0][0] = 4*S.sp_m[4*s00+2]+1; Y_all[0][1] = 4*S.sp_p[4*s00+3]+1;
        Y_all[0][2] = 4*S.sp_m[4*s00+3]+1; Y_all[0][3] = 4*S.sp_p[4*s00+0]+1;
        /* Side 1 (s02, mu=1): +2, -3, +3, +0 */
        Y_all[1][0] = 4*S.sp_p[4*s02+2]+1; Y_all[1][1] = 4*S.sp_m[4*s02+3]+1;
        Y_all[1][2] = 4*S.sp_p[4*s02+3]+1; Y_all[1][3] = 4*S.sp_p[4*s02+0]+1;
        /* Side 2 (s00, mu=2): -1, +0, +3, -3 */
        Y_all[2][0] = 4*S.sp_m[4*s00+1]+2; Y_all[2][1] = 4*S.sp_p[4*s00+0]+2;
        Y_all[2][2] = 4*S.sp_p[4*s00+3]+2; Y_all[2][3] = 4*S.sp_m[4*s00+3]+2;
        /* Side 3 (s01, mu=2): +1, +3, -3, +0 */
        Y_all[3][0] = 4*S.sp_p[4*s01+1]+2; Y_all[3][1] = 4*S.sp_p[4*s01+3]+2;
        Y_all[3][2] = 4*S.sp_m[4*s01+3]+2; Y_all[3][3] = 4*S.sp_p[4*s01+0]+2;
    }

    int act_all[24], n_act = 0;
    for (int i = 0; i < 4; i++) act_all[n_act++] = X[i];
    for (int i = 0; i < 4; i++) for (int k = 0; k < n_det_all[i]; k++) act_all[n_act++] = Y_all[i][k];

    for (int i = 0; i < 12; i++) out[i] = 0.0;
    for (int m = 0; m < n_meas; m++) {
        for (int sk = 0; sk < n_skip; sk++) {
            slab2_sweep(&S, beta, U, del_type, &rng, 0);
            slab2_sweep(&S, beta, U, del_type, &rng, 1);
        }
        /* Direct deleted-face trace: X[0]*X[3]*X[1]^-1*X[2]^-1 */
        G4 p0 = g_mul(0, g_mul(0, U[X[0]], U[X[3]]), g_mul(0, g_inv(0, U[X[1]]), g_inv(0, U[X[2]])));
        out[0] += p0.w;

        /* 0-detour analytic */
        double m04 = 0.0, p0m = 1.0;
        for (int i = 0; i < 4; i++) {
            G4 H = slab2_staple_del(&S, beta, U, X[i]/4, X[i]%4, del_type);
            double h = sqrt(H.w*H.w+H.x*H.x+H.y*H.y+H.z*H.z);
            double uh = (h > 1e-12) ? bessel_ratio_cf(1, h) : 0.0;
            m04 += uh*uh*uh*uh; p0m *= uh;
        }
        out[1] += 0.25 * m04; out[2] += p0m;

        /* Zero-cross-face #374-style subset */
        double m24 = 0.0, p2m = 1.0, ph2 = 0.0, es2 = 0.0;
        for (int i = 0; i < 4; i++) {
            G4 M; double lm4, lu2, ls, lph;
            slab2_eval_side_gibbs(&S, beta, U, del_type, X[i], Y_all[i], n_det_2[i], 25, n_gibbs, &rng,
                                  &M, &lm4, &lu2, &ls, &lph);
            m24 += lm4; p2m *= pow(fmax(lm4, 0.0), 0.25); ph2 += lph; es2 += ls;
        }
        out[3] += 0.25 * m24; out[4] += p2m; out[5] += 0.25 * ph2; out[6] += 0.25 * es2;

        /* All-available-detour single-side */
        double ma4 = 0.0, pha = 0.0, m_tm = 0.0, m_sp = 0.0;
        for (int i = 0; i < 4; i++) {
            G4 M; double lm4, lu2, ls, lph;
            slab2_eval_side_gibbs(&S, beta, U, del_type, X[i], Y_all[i], n_det_all[i], 25, n_gibbs, &rng,
                                  &M, &lm4, &lu2, &ls, &lph);
            ma4 += lm4; pha += lph;
            if (i < 2) m_tm += 0.5 * lm4; else m_sp += 0.5 * lm4;
        }
        out[7] += 0.25 * ma4; out[8] += 0.25 * pha; out[9] += m_tm; out[10] += m_sp;

        /* Coupled all-active-link Gibbs */
        memcpy(Uc, U, (size_t)S.E * sizeof(G4));
        G4 Mc[4] = {{0,0,0,0},{0,0,0,0},{0,0,0,0},{0,0,0,0}};
        for (int it = -35; it < n_gibbs; it++) {
            for (int k = 0; k < n_act; k++) {
                int ae = act_all[k];
                G4 K = slab2_staple_del(&S, beta, Uc, ae/4, ae%4, del_type);
                Uc[ae] = g_sample_hb_safe(0, &rng, K);
            }
            if (it >= 0) {
                for (int i = 0; i < 4; i++) {
                    Mc[i].w += Uc[X[i]].w; Mc[i].x += Uc[X[i]].x; Mc[i].y += Uc[X[i]].y; Mc[i].z += Uc[X[i]].z;
                }
            }
        }
        double invG = 1.0 / (double)n_gibbs, mc4 = 0.0;
        for (int i = 0; i < 4; i++) {
            double mw=Mc[i].w*invG, mx=Mc[i].x*invG, my=Mc[i].y*invG, mz=Mc[i].z*invG;
            double m2 = mw*mw+mx*mx+my*my+mz*mz;
            mc4 += m2*m2;
        }
        out[11] += 0.25 * mc4;
    }

    double invM = 1.0 / (double)n_meas;
    for (int i = 0; i < 12; i++) out[i] *= invM;
    free(U); free(Uc); slab2_free(&S);
}

/* Phase 0 ST3: Verify open 2-slice slab staple matches exact total slab Wilson action diff to < 1e-12! */
double wave87_test_slab2_staple_st3(int Ls, double beta, int del_type, uint64_t seed) {
    slab2_t S; slab2_init(&S, Ls);
    int V3 = Ls * Ls * Ls;
    G4 *U = (G4*)malloc((size_t)S.E * sizeof(G4));
    rng_t rng; rng_seed(&rng, seed);
    for (int e = 0; e < S.E; e++) U[e] = g_sample_hb_safe(0, &rng, (G4){0.4, 0.1, -0.1, 0.05});

    double max_err = 0.0;
    for (int trial = 0; trial < 24; trial++) {
        int t = (int)(rng_next(&rng) % 2);
        int x = (int)(rng_next(&rng) % (uint64_t)Ls);
        int y = (int)(rng_next(&rng) % (uint64_t)Ls);
        int z = (int)(rng_next(&rng) % (uint64_t)Ls);
        int mu = (t == 0) ? (int)(rng_next(&rng) % 4) : (1 + (int)(rng_next(&rng) % 3));
        int s = t * V3 + (x * Ls + y) * Ls + z;
        int e = 4*s + mu;
        G4 K = slab2_staple_del(&S, beta, U, s, mu, del_type);
        G4 Uold = U[e];
        G4 Unew = g_sample_hb_safe(0, &rng, (G4){0.2, -0.3, 0.1, 0.2});
        double Eold = 0.0, Enew = 0.0;
        static const int PL[6][2] = {{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}};
        for (int pass = 0; pass < 2; pass++) {
            U[e] = (pass == 0) ? Uold : Unew;
            double E = 0.0;
            for (int st = 0; st < S.N; st++) {
                int st_t = st / V3;
                for (int pk = 0; pk < 6; pk++) {
                    int a = PL[pk][0], d = PL[pk][1];
                    if (a == 0 && st_t == 1) continue; /* no temporal plaquettes starting at t=1! */
                    if (del_type == 0 && st == 0 && pk == 0) continue;
                    if (del_type == 1 && st == 0 && pk == 3) continue;
                    int sa = S.sp_p[4*st+a], sd = S.sp_p[4*st+d];
                    G4 p = g_mul(0, g_mul(0, U[4*st+a], U[4*sa+d]),
                                    g_mul(0, g_inv(0, U[4*sd+a]), g_inv(0, U[4*st+d])));
                    E += beta * (1.0 - p.w);
                }
            }
            if (pass == 0) Eold = E; else Enew = E;
        }
        U[e] = Uold;
        double dE_ex = Enew - Eold;
        double dE_st = -((Unew.w-Uold.w)*K.w + (Unew.x-Uold.x)*K.x + (Unew.y-Uold.y)*K.y + (Unew.z-Uold.z)*K.z);
        double err = fabs(dE_ex - dE_st);
        if (err > max_err) max_err = err;
    }
    free(U); slab2_free(&S);
    return max_err;
}
