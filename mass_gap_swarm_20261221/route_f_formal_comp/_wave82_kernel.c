/*
 * _wave82_kernel.c
 * ================
 * Wave 82 Unified C Kernel (Route F — Agent 6):
 *   1. Module 1 (EXP 1 — `#340 WILSON_LOCAL_FLOW_GAP` Eq. 7-8 Unpinned Equilibrium Cut-Interface Relaxation):
 *      - Exact 8-color reversible PSD local heat-bath T_HB = P_0..P_6 P_7 P_6..P_0 (each color (mu, site_parity)
 *        is an exact independent set of the 4D Wilson interaction graph; exact detailed balance & gauge invariance!).
 *      - Stationary time-series measurement of cut-interface Hamiltonian W(X) and collar spatial-plaquette W_col(X):
 *        Cov(W_0, W_s)/L^3 (s = 0..S_max) + overlap-safe centered log two-time return density at alpha in {0.05, 0.10, 0.20}.
 *   2. Module 2 (EXP 2 — `#341 WILSON_PERIODIC_HEAT_BATH` Eq. 1-6 Sharper Conditional Variance v_ij & Ordered Sweeps):
 *      - Exact analytical Bessel single-link conditional variance v_ij(x_{-j}) on SU(2), U(1), TRUE O(2)
 *        + brute-force single-link MC verification hook for Phase 0 ST2!
 *      - Exact `#341 §2` ordered-by-distance-to-Sigma heat-bath sweep S = P_N ... P_1 from exact independent-halves
 *        cut law f_0 (deleting the 6*L^3 cut temporal plaquettes at t = n/2 - 1 and t = 3n/2 - 1)
 *        + deterministic 0.0e+00 causal light-cone verifier for Phase 0 ST3!
 *   3. Module 3 (EXP 3 — `#342 WILSON_ONE_SIDED_RETURN` Eq. 1-6 Alternating-Slab R = P_E P_O P_E & Hankel L_m):
 *      - Exact alternating even/odd slab resampling (width ell in {1, 2}, 2d in {8, 12}, links assigned by starting time t)
 *        using exact intra-slab HB+OR equilibration.
 *      - Stationary return moments h_j = <F, R^j F>_mu (j = 0..6) for `loc1x1` (translation-averaged single plaquette
 *        in block 0), `sum1x1` (p=0 spatial plaquette sum in block 0), and `sum2x2` (p=0 2x2 spatial Wilson loop in block 0)!
 *   4. Module 4 (EXP 4 — High-b S_3 Asymptotics & Crossover BE Handoff):
 *      - Inherited cleanly from `#include "_wave81_kernel.c"`!
 *
 * Strictly inside: /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp/
 * Compile:
 *   cc -O3 -march=native -shared -fPIC -Wall -Wextra -Werror \
 *      -o _wave82_kernel.so _wave82_kernel.c -lm
 */

#include "_wave81_kernel.c"

/* ==================== HELPER: 8-COLOR EXACT INDEPENDENT-SET HEAT-BATH ON Nt x Ls^3 ==================== */
static void color8_update_one(const rbox4_t *B, int grp, double beta, G4 *U, int color, rng_t *rng) {
    int mu  = color >> 1;
    int par = color & 1;
    int Nt = B->Nt, Ls = B->Ls;
    for (int t = 0; t < Nt; t++) {
        for (int x = 0; x < Ls; x++) {
            for (int y = 0; y < Ls; y++) {
                for (int z = 0; z < Ls; z++) {
                    if (((t + x + y + z) & 1) != par) continue;
                    int s = r4_site(Ls, t, x, y, z);
                    G4 st = compute_rect4d_staple(B, grp, U, s, mu);
                    G4 K  = {beta * st.w, beta * st.x, beta * st.y, beta * st.z};
                    U[4 * s + mu] = g_sample_hb_safe(grp, rng, K);
                }
            }
        }
    }
}

/* Exact palindromic 8-color PSD reversible heat-bath step: T_HB = P_0..P_6 P_7 P_6..P_0 = Q^* Q! */
static void sym_color8_hb_step(const rbox4_t *B, int grp, double beta, G4 *U, rng_t *rng) {
    for (int c = 0; c < 8; c++) color8_update_one(B, grp, beta, U, c, rng);
    for (int c = 6; c >= 0; c--) color8_update_one(B, grp, beta, U, c, rng);
}

/* Standard fast thermalizer on Nt x Ls^3 (HB + OR for SU(2)/U(1), exact 2-comp HB for O(2)) */
static void therm_rect4d(const rbox4_t *B, int grp, double beta, G4 *U, int n_sweeps, rng_t *rng) {
    int Nt = B->Nt, Ls = B->Ls;
    for (int it = 0; it < n_sweeps; it++) {
        for (int c = 0; c < 8; c++) color8_update_one(B, grp, beta, U, c, rng);
        if (grp == 0 || grp == 1) {
            for (int c = 0; c < 8; c++) {
                int mu = c >> 1, par = c & 1;
                for (int t = 0; t < Nt; t++) for (int x = 0; x < Ls; x++)
                    for (int y = 0; y < Ls; y++) for (int z = 0; z < Ls; z++) {
                        if (((t + x + y + z) & 1) != par) continue;
                        int s = r4_site(Ls, t, x, y, z);
                        G4 st = compute_rect4d_staple(B, grp, U, s, mu);
                        if (grp == 0) {
                            double n = sqrt(st.w*st.w + st.x*st.x + st.y*st.y + st.z*st.z);
                            if (n > 1e-12) {
                                G4 Kn = {st.w/n, st.x/n, st.y/n, st.z/n};
                                U[4*s+mu] = g_norm(0, g_mul(0, Kn, g_mul(0, g_inv(0, U[4*s+mu]), Kn)));
                            }
                        } else {
                            double n = hypot(st.w, st.x);
                            if (n > 1e-12) {
                                G4 Kn = {st.w/n, st.x/n, 0.0, 0.0};
                                U[4*s+mu] = g_norm(1, g_mul(1, Kn, g_mul(1, g_inv(1, U[4*s+mu]), Kn)));
                            }
                        }
                    }
            }
        }
    }
}

/* ==================== MODULE 1 (EXP 1): `#340` UNPINNED EQUILIBRIUM CUT-INTERFACE RELAXATION ==================== */
/* Cut-interface Hamiltonian W(U) = b * sum_{t in {n-1, 2n-1}, x, j=1..3} (1 - tau_{0,j}(t, x))
 * and collar spatial-plaquette energy W_col(U) = b * sum_{t in {n/2, n+n/2}, x, i<k} (1 - tau_{i,k}(t, x)). */
static void eval_340_observables(const rbox4_t *B, int grp, double beta, const G4 *U, double *W_cut, double *W_col) {
    int Nt = B->Nt, Ls = B->Ls, n = Nt / 2;
    int t_cuts[2] = {n - 1, Nt - 1};
    int t_cols[2] = {n / 2, n + n / 2};
    static const int SP[3][2] = {{1, 2}, {1, 3}, {2, 3}};
    double wc = 0.0, ws = 0.0;
    for (int ci = 0; ci < 2; ci++) {
        int tc = t_cuts[ci];
        for (int x = 0; x < Ls; x++) for (int y = 0; y < Ls; y++) for (int z = 0; z < Ls; z++) {
            int s = r4_site(Ls, tc, x, y, z);
            int st = B->nbr_p[4*s + 0];
            for (int j = 1; j <= 3; j++) {
                int sj = B->nbr_p[4*s + j];
                G4 p = g_mul(grp, g_mul(grp, U[4*s+0], U[4*st+j]), g_mul(grp, g_inv(grp, U[4*sj+0]), g_inv(grp, U[4*s+j])));
                wc += (1.0 - p.w);
            }
        }
        int ts = t_cols[ci];
        for (int x = 0; x < Ls; x++) for (int y = 0; y < Ls; y++) for (int z = 0; z < Ls; z++) {
            int s = r4_site(Ls, ts, x, y, z);
            for (int pk = 0; pk < 3; pk++) {
                int a = SP[pk][0], d = SP[pk][1];
                int sa = B->nbr_p[4*s + a], sd = B->nbr_p[4*s + d];
                G4 p = g_mul(grp, g_mul(grp, U[4*s+a], U[4*sa+d]), g_mul(grp, g_inv(grp, U[4*sd+a]), g_inv(grp, U[4*s+d])));
                ws += (1.0 - p.w);
            }
        }
    }
    *W_cut = beta * wc;
    *W_col = beta * ws;
}

/* Phase 0 ST1 helper: test 8-color independence + exact gauge equivariance + equilibrium plaquette! */
void wave82_test_color8_st1(int Nt, int Ls, int grp, double beta, uint64_t seed, double out[5]) {
    rbox4_t B; rbox4_init_shifted(&B, Nt, Ls, 0);
    G4 *U = (G4*)malloc((size_t)B.E * sizeof(G4));
    G4 *Ug = (G4*)malloc((size_t)B.E * sizeof(G4));
    G4 *g  = (G4*)malloc((size_t)B.N * sizeof(G4));
    rng_t rng; rng_seed(&rng, seed);
    for (int e = 0; e < B.E; e++) U[e] = g_id();
    therm_rect4d(&B, grp, beta, U, 30, &rng);

    /* 1. Random local gauge transform g(s): U'_mu(s) = g(s) U_mu(s) g(s+mu)^{-1}. */
    for (int s = 0; s < B.N; s++) g[s] = g_sample_haar(grp, &rng);
    for (int s = 0; s < B.N; s++) {
        for (int mu = 0; mu < 4; mu++) {
            int sp = B.nbr_p[4*s + mu];
            Ug[4*s+mu] = g_mul(grp, g_mul(grp, g[s], U[4*s+mu]), g_inv(grp, g[sp]));
        }
    }
    double wc1, ws1, wc2, ws2;
    eval_340_observables(&B, grp, beta, U,  &wc1, &ws1);
    eval_340_observables(&B, grp, beta, Ug, &wc2, &ws2);
    double ginv_err = fmax(fabs(wc1 - wc2), fabs(ws1 - ws2));

    /* 2. Check color-class independence: verify no two links in the same color share a plaquette! */
    int indep_viol = 0;
    for (int s = 0; s < B.N; s++) {
        int z = s % Ls, y = (s/Ls)%Ls, x = (s/(Ls*Ls))%Ls, t = s/(Ls*Ls*Ls);
        int par = (t + x + y + z) & 1;
        for (int mu = 0; mu < 4; mu++) {
            for (int nu = 0; nu < 4; nu++) {
                if (nu == mu) continue;
                int spn = B.nbr_p[4*s + nu];
                int zn = spn % Ls, yn = (spn/Ls)%Ls, xn = (spn/(Ls*Ls))%Ls, tn = spn/(Ls*Ls*Ls);
                if (((tn + xn + yn + zn) & 1) == par) indep_viol++;
            }
        }
    }

    /* 3. Compare mean plaquette under standard therm vs sym_color8_hb_step */
    double p_std = 0.0, p_c8 = 0.0;
    for (int m = 0; m < 80; m++) {
        therm_rect4d(&B, grp, beta, U, 2, &rng);
        p_std += eval_rect4d_plaq_mean(&B, grp, U);
    }
    for (int m = 0; m < 80; m++) {
        sym_color8_hb_step(&B, grp, beta, Ug, &rng);
        p_c8 += eval_rect4d_plaq_mean(&B, grp, Ug);
    }
    out[0] = ginv_err;
    out[1] = (double)indep_viol;
    out[2] = p_std / 80.0;
    out[3] = p_c8  / 80.0;
    out[4] = fabs(out[2] - out[3]);
    free(U); free(Ug); free(g); rbox4_free(&B);
}

/* Run one stationary chain of T_HB = P_0..P_7..P_0 for EXP 1 (`#340`), returning raw time series W_cut[t], W_col[t]! */
void run_wave82_exp1_340_chain(
    int Nt, int Ls, int grp, double beta, int n_therm, int n_steps, uint64_t seed,
    double *W_cut_out, double *W_col_out, double *mean_P_out
) {
    rbox4_t B; rbox4_init_shifted(&B, Nt, Ls, 0);
    G4 *U = (G4*)malloc((size_t)B.E * sizeof(G4));
    rng_t rng; rng_seed(&rng, seed);
    for (int e = 0; e < B.E; e++) U[e] = g_id();
    therm_rect4d(&B, grp, beta, U, n_therm, &rng);
    /* Warm up 8 steps of T_HB itself before recording */
    for (int w = 0; w < 8; w++) sym_color8_hb_step(&B, grp, beta, U, &rng);

    double p_sum = 0.0;
    int p_cnt = 0;
    for (int step = 0; step < n_steps; step++) {
        eval_340_observables(&B, grp, beta, U, &W_cut_out[step], &W_col_out[step]);
        if ((step & 15) == 0) {
            p_sum += eval_rect4d_plaq_mean(&B, grp, U);
            p_cnt++;
        }
        if (step + 1 < n_steps) sym_color8_hb_step(&B, grp, beta, U, &rng);
    }
    *mean_P_out = p_sum / (double)p_cnt;
    free(U); rbox4_free(&B);
}

/* EXP 1B helper: measure BOTH collar spatial Polyakov loop (gauge-invariant IR toron/photon mode!)
 * and collar 2x2 spatial Wilson loop sum on collars t = 0 and t = n under the EXACT SAME unpinned T_HB! */
static void eval_340_ir_collar(const rbox4_t *B, int grp, const G4 *U, double *P_poly_out, double *P_w22_out) {
    int Nt = B->Nt, Ls = B->Ls, n = Nt / 2;
    int tcols[2] = {0, n};
    static const int SP[3][2] = {{1, 2}, {1, 3}, {2, 3}};
    double spoly = 0.0, sw22 = 0.0;
    for (int ci = 0; ci < 2; ci++) {
        int tc = tcols[ci];
        /* Spatial Polyakov loops along j = 1, 2, 3 (winding all Ls steps inside slice t = tc!) */
        for (int a = 0; a < Ls; a++) for (int b = 0; b < Ls; b++) {
            /* j = 1 (x varies, y=a, z=b) */
            G4 p1 = g_id(), p2 = g_id(), p3 = g_id();
            for (int r = 0; r < Ls; r++) {
                p1 = g_mul(grp, p1, U[4 * r4_site(Ls, tc, r, a, b) + 1]);
                p2 = g_mul(grp, p2, U[4 * r4_site(Ls, tc, a, r, b) + 2]);
                p3 = g_mul(grp, p3, U[4 * r4_site(Ls, tc, a, b, r) + 3]);
            }
            spoly += p1.w + p2.w + p3.w;
        }
        /* Spatial 2x2 loops inside slice t = tc */
        for (int x = 0; x < Ls; x++) for (int y = 0; y < Ls; y++) for (int z = 0; z < Ls; z++) {
            int s = r4_site(Ls, tc, x, y, z);
            for (int pk = 0; pk < 3; pk++) {
                int a = SP[pk][0], d = SP[pk][1];
                int sa = B->nbr_p[4*s+a], sd = B->nbr_p[4*s+d];
                int sa2 = B->nbr_p[4*sa+a], sa2_d = B->nbr_p[4*sa2+d];
                int sd2 = B->nbr_p[4*sd+d], sd2_a = B->nbr_p[4*sd2+a];
                G4 w = g_mul(grp,
                    g_mul(grp, g_mul(grp, U[4*s+a], U[4*sa+a]), g_mul(grp, U[4*sa2+d], U[4*sa2_d+d])),
                    g_mul(grp, g_mul(grp, g_inv(grp, U[4*sd2_a+a]), g_inv(grp, U[4*sd2+a])),
                               g_mul(grp, g_inv(grp, U[4*sd+d]), g_inv(grp, U[4*s+d]))));
                sw22 += w.w;
            }
        }
    }
    *P_poly_out = spoly / (double)(6 * Ls * Ls);
    *P_w22_out  = sw22  / (double)(6 * Ls * Ls * Ls);
}

void run_wave82_exp1b_ir_chain(
    int Nt, int Ls, int grp, double beta, int n_therm, int n_steps, uint64_t seed,
    double *poly_out, double *w22_out
) {
    rbox4_t B; rbox4_init_shifted(&B, Nt, Ls, 0);
    G4 *U = (G4*)malloc((size_t)B.E * sizeof(G4));
    rng_t rng; rng_seed(&rng, seed);
    for (int e = 0; e < B.E; e++) U[e] = g_id();
    therm_rect4d(&B, grp, beta, U, n_therm, &rng);
    for (int w = 0; w < 8; w++) sym_color8_hb_step(&B, grp, beta, U, &rng);
    for (int step = 0; step < n_steps; step++) {
        eval_340_ir_collar(&B, grp, U, &poly_out[step], &w22_out[step]);
        if (step + 1 < n_steps) sym_color8_hb_step(&B, grp, beta, U, &rng);
    }
    free(U); rbox4_free(&B);
}

/* ==================== MODULE 2A (EXP 2A): EXACT ANALYTICAL CONDITIONAL VARIANCE v_ij (`#341` Line 53) ==================== */
/* Compute exact single-link conditional variance v_{ij}(x_{-j}) = max_{||e||=1} Var_{j|-j}(F_{i<-p}(U_j) . e)
 * given link j's staple sum K = beta * sum_{6 staples} and the single plaquette p = (i, j, k, l)!
 * For SU(2): exact formula v_ij = beta^2 * u_1(z) / z where z = ||K|| and u_1(z) = I_2(z)/I_1(z) (1/4 at z=0)!
 * For U(1):  exact formula v_ij = beta^2 * [cos^2(a0)*(u_0(z)/z) + sin^2(a0)*(1 - u_0(z)/z - u_0(z)^2)]!
 * For O(2):  exact law-of-total-variance across det = +1 and det = -1 branches! */
static double exact_cond_var_one_edge(int grp, double beta, G4 K_j, G4 P_at_hat_plus, G4 P_at_hat_minus, int rest_det_sign) {
    if (grp == 0) {
        double z = sqrt(K_j.w*K_j.w + K_j.x*K_j.x + K_j.y*K_j.y + K_j.z*K_j.z);
        double sig2 = (z > 1e-6) ? (bessel_ratio_cf(1, z) / z) : (0.25 - z*z / 96.0);
        return beta * beta * sig2;
    } else if (grp == 1) {
        double z = hypot(K_j.w, K_j.x);
        double u0   = (z > 1e-8) ? bessel_ratio_cf(0, z) : (0.5 * z);
        double s2   = (z > 1e-6) ? (u0 / z) : (0.5 - z*z / 16.0);
        double cvar = fmax(0.0, 1.0 - s2 - u0 * u0);
        double c2   = P_at_hat_plus.w * P_at_hat_plus.w;
        double sn2  = P_at_hat_plus.x * P_at_hat_plus.x;
        return beta * beta * (c2 * s2 + sn2 * cvar);
    } else {
        /* TRUE O(2): K_j = (Kw, Kx, Ky, Kz); branch + has norm z0=hypot(Kw,Kx), branch - has z1=hypot(Ky,Kz).
         * Plaquette p has det = +1 ONLY in the branch where det(U_j) == rest_det_sign! */
        double z0 = hypot(K_j.w, K_j.x), z1 = hypot(K_j.y, K_j.z);
        double zm = fmax(z0, z1);
        double e0 = bessel_in_scaled_exact(0, z0) * exp(z0 - zm);
        double e1 = bessel_in_scaled_exact(0, z1) * exp(z1 - zm);
        double w_act, z_act;
        G4 P_act;
        if (rest_det_sign > 0) {
            w_act = e0 / (e0 + e1);
            z_act = z0;
            P_act = P_at_hat_plus;
        } else {
            w_act = e1 / (e0 + e1);
            z_act = z1;
            P_act = P_at_hat_minus;
        }
        double u0   = (z_act > 1e-8) ? bessel_ratio_cf(0, z_act) : (0.5 * z_act);
        double s2   = (z_act > 1e-6) ? (u0 / z_act) : (0.5 - z_act*z_act / 16.0);
        double cvar = fmax(0.0, 1.0 - s2 - u0 * u0);
        double ca = P_act.w, sa = P_act.x;
        double mean_act = beta * sa * u0;
        double var_act  = beta * beta * (ca*ca * s2 + sa*sa * cvar);
        return w_act * var_act + w_act * (1.0 - w_act) * mean_act * mean_act;
    }
}

/* Phase 0 ST2 verifier: compare exact analytical v_ij against 100,000-sample conditional MC on SU(2), U(1), O(2)! */
void wave82_verify_cond_var_mc(
    int grp, double beta, const double K_in[4], const double A_in[4], const double B_in[4],
    int n_mc, uint64_t seed, double out[4] /* 0: v_exact, 1: v_mc, 2: rel_err, 3: max_sg_ratio_placeholder */
) {
    G4 K = {K_in[0], K_in[1], K_in[2], K_in[3]};
    G4 A = {A_in[0], A_in[1], A_in[2], A_in[3]};
    G4 B = {B_in[0], B_in[1], B_in[2], B_in[3]};

    /* Construct mean-branch elements hat_plus (det=+1) and hat_minus (det=-1 for O2) */
    G4 hp = g_id(), hm = {0, 0, 1, 0};
    if (grp == 0) {
        double r = sqrt(K.w*K.w + K.x*K.x + K.y*K.y + K.z*K.z);
        if (r > 1e-12) hp = (G4){K.w/r, K.x/r, K.y/r, K.z/r};
    } else if (grp == 1) {
        double r = hypot(K.w, K.x);
        if (r > 1e-12) hp = (G4){K.w/r, K.x/r, 0, 0};
    } else {
        double r0 = hypot(K.w, K.x), r1 = hypot(K.y, K.z);
        if (r0 > 1e-12) hp = (G4){K.w/r0, K.x/r0, 0, 0};
        if (r1 > 1e-12) hm = (G4){0, 0, K.y/r1, K.z/r1};
    }
    G4 P_hp = g_mul(grp, g_mul(grp, A, hp), B);
    G4 P_hm = g_mul(grp, g_mul(grp, A, hm), B);
    int rest_det = (hypot(P_hp.w, P_hp.x) > 0.5) ? +1 : -1;
    double v_ex = exact_cond_var_one_edge(grp, beta, K, P_hp, P_hm, rest_det);

    /* Brute-force conditional MC: sample U_j ~ exp(tau(U_j K^dag)), compute F = beta * vec(A U_j B)! */
    rng_t rng; rng_seed(&rng, seed);
    if (grp == 0) {
        double m[3] = {0,0,0}, cov[3][3] = {{0}};
        for (int k = 0; k < n_mc; k++) {
            G4 Uj = g_sample_hb_safe(0, &rng, K);
            G4 P  = g_mul(0, g_mul(0, A, Uj), B);
            double f[3] = {beta * P.x, beta * P.y, beta * P.z};
            for (int a = 0; a < 3; a++) {
                m[a] += f[a];
                for (int d = 0; d < 3; d++) cov[a][d] += f[a] * f[d];
            }
        }
        for (int a = 0; a < 3; a++) m[a] /= (double)n_mc;
        for (int a = 0; a < 3; a++) for (int d = 0; d < 3; d++) cov[a][d] = cov[a][d]/(double)n_mc - m[a]*m[d];
        /* Power iteration for largest eigenvalue of 3x3 symmetric PSD cov */
        double v[3] = {0.57735, 0.57735, 0.57735}, lam = 0.0;
        for (int it = 0; it < 40; it++) {
            double w[3] = {0,0,0};
            for (int a = 0; a < 3; a++) for (int d = 0; d < 3; d++) w[a] += cov[a][d] * v[d];
            lam = sqrt(w[0]*w[0] + w[1]*w[1] + w[2]*w[2]);
            if (lam < 1e-15) break;
            for (int a = 0; a < 3; a++) v[a] = w[a] / lam;
        }
        out[0] = v_ex; out[1] = lam; out[2] = fabs(lam - v_ex) / fmax(1e-12, v_ex); out[3] = 0.0;
    } else {
        double m1 = 0.0, m2 = 0.0;
        for (int k = 0; k < n_mc; k++) {
            G4 Uj = g_sample_hb_safe(grp, &rng, K);
            G4 P  = g_mul(grp, g_mul(grp, A, Uj), B);
            double f = beta * P.x; /* Note: for O(2) det=-1 branch, P.w=P.x=0 so f=0! */
            m1 += f; m2 += f * f;
        }
        double v_mc = m2 / (double)n_mc - (m1 / (double)n_mc) * (m1 / (double)n_mc);
        out[0] = v_ex; out[1] = v_mc; out[2] = fabs(v_mc - v_ex) / fmax(1e-12, v_ex); out[3] = 0.0;
    }
}

/* Measure equilibrium distribution of exact v_ij and sharp row-sum M_cond across all links of L^4! */
void run_wave82_exp2a_cond_var(
    int L, int grp, double beta, int n_therm, int n_snap, int n_skip, uint64_t seed,
    double out_stats[12]
    /* 0: mean_v, 1: p95_v, 2: p99_v, 3: max_v,
     * 4: mean_2sqrtv, 5: p99_2sqrtv, 6: max_2sqrtv,
     * 7: mean_R, 8: min_R, 9: mean_rowsum_Ccond (18*2sqrtv), 10: max_rowsum_Ccond, 11: mean_P */
) {
    rbox4_t B; rbox4_init_shifted(&B, L, L, 0);
    G4 *U = (G4*)malloc((size_t)B.E * sizeof(G4));
    rng_t rng; rng_seed(&rng, seed);
    for (int e = 0; e < B.E; e++) U[e] = g_id();
    therm_rect4d(&B, grp, beta, U, n_therm, &rng);

    int total_e = n_snap * B.E;
    double *v_arr = (double*)malloc((size_t)total_e * sizeof(double));
    double *r_arr = (double*)malloc((size_t)total_e * sizeof(double));
    int idx = 0;
    double sum_v = 0.0, sum_2sv = 0.0, sum_R = 0.0, min_R = 1e9, sum_P = 0.0;
    double max_rowsum = 0.0, sum_rowsum = 0.0;

    for (int sn = 0; sn < n_snap; sn++) {
        if (sn > 0) therm_rect4d(&B, grp, beta, U, n_skip, &rng);
        sum_P += eval_rect4d_plaq_mean(&B, grp, U);
        /* For every link j = (s, mu), compute its staple sum K_j and average v_{ij} over its 6 plaquettes */
        double *link_2sv = (double*)malloc((size_t)B.E * sizeof(double));
        for (int s = 0; s < B.N; s++) {
            for (int mu = 0; mu < 4; mu++) {
                int ej = 4 * s + mu;
                G4 st = compute_rect4d_staple(&B, grp, U, s, mu);
                G4 K  = {beta * st.w, beta * st.x, beta * st.y, beta * st.z};
                double Rj = (grp == 0) ? sqrt(st.w*st.w + st.x*st.x + st.y*st.y + st.z*st.z)
                                       : ((grp == 1) ? hypot(st.w, st.x) : fmax(hypot(st.w, st.x), hypot(st.y, st.z)));
                double vj;
                if (grp == 0) {
                    /* On SU(2), v_ij depends ONLY on ||K_j|| for ALL 18 neighbors i of j! */
                    vj = exact_cond_var_one_edge(0, beta, K, g_id(), g_id(), +1);
                } else {
                    /* Average over the 6 plaquettes containing link j */
                    G4 hp = g_id(), hm = {0, 0, 1, 0};
                    double r0 = hypot(K.w, K.x), r1 = hypot(K.y, K.z);
                    if (r0 > 1e-12) hp = (G4){K.w/r0, K.x/r0, 0, 0};
                    if (r1 > 1e-12) hm = (G4){0, 0, K.y/r1, K.z/r1};
                    int spm = B.nbr_p[ej];
                    double vmax = 0.0;
                    for (int nu = 0; nu < 4; nu++) {
                        if (nu == mu) continue;
                        int spn = B.nbr_p[4*s + nu];
                        G4 st_f = g_mul(grp, g_mul(grp, U[4*s+nu], U[4*spn+mu]), g_inv(grp, U[4*spm+nu]));
                        G4 Pfp  = g_mul(grp, hp, g_inv(grp, st_f));
                        G4 Pfm  = g_mul(grp, hm, g_inv(grp, st_f));
                        int d_f = (hypot(Pfp.w, Pfp.x) > 0.5) ? +1 : -1;
                        double vf = exact_cond_var_one_edge(grp, beta, K, Pfp, Pfm, d_f);
                        if (vf > vmax) vmax = vf;

                        int smn = B.nbr_m[4*s + nu], smn_pm = B.nbr_p[4*smn + mu];
                        G4 st_b = g_mul(grp, g_mul(grp, g_inv(grp, U[4*smn+nu]), U[4*smn+mu]), U[4*smn_pm+nu]);
                        G4 Pbp  = g_mul(grp, hp, g_inv(grp, st_b));
                        G4 Pbm  = g_mul(grp, hm, g_inv(grp, st_b));
                        int d_b = (hypot(Pbp.w, Pbp.x) > 0.5) ? +1 : -1;
                        double vb = exact_cond_var_one_edge(grp, beta, K, Pbp, Pbm, d_b);
                        if (vb > vmax) vmax = vb;
                    }
                    vj = vmax;
                }
                v_arr[idx] = vj;
                r_arr[idx] = Rj;
                link_2sv[ej] = 2.0 * sqrt(vj);
                sum_v   += vj;
                sum_2sv += link_2sv[ej];
                sum_R   += Rj;
                if (Rj < min_R) min_R = Rj;
                idx++;
            }
        }
        /* Compute exact row sum sum_{j in N(i)} (2 sqrt(v_ij)) for every link i! */
        for (int s = 0; s < B.N; s++) {
            for (int mu = 0; mu < 4; mu++) {
                int spm = B.nbr_p[4*s + mu];
                double rsum = 0.0;
                for (int nu = 0; nu < 4; nu++) {
                    if (nu == mu) continue;
                    int spn = B.nbr_p[4*s + nu];
                    rsum += link_2sv[4*s + nu] + link_2sv[4*spn + mu] + link_2sv[4*spm + nu];
                    int smn = B.nbr_m[4*s + nu], smn_pm = B.nbr_p[4*smn + mu];
                    rsum += link_2sv[4*smn + nu] + link_2sv[4*smn + mu] + link_2sv[4*smn_pm + nu];
                }
                sum_rowsum += rsum;
                if (rsum > max_rowsum) max_rowsum = rsum;
            }
        }
        free(link_2sv);
    }

    /* Sort v_arr for exact quantiles (qsort) */
    /* Simple heap/merge sort or C qsort */
    /* We'll define a file-scope comparator below? Wait: C standard allows static comparator above or here via inline! */
    /* Use simple O(N log N) heapsort in-place to stay cleanly self-contained without qsort comparator boilerplate */
    for (int i = total_e / 2 - 1; i >= 0; i--) {
        int r = i;
        while (2 * r + 1 < total_e) {
            int ch = 2 * r + 1;
            if (ch + 1 < total_e && v_arr[ch + 1] > v_arr[ch]) ch++;
            if (v_arr[r] < v_arr[ch]) { double tmp = v_arr[r]; v_arr[r] = v_arr[ch]; v_arr[ch] = tmp; r = ch; }
            else break;
        }
    }
    for (int i = total_e - 1; i > 0; i--) {
        double tmp = v_arr[0]; v_arr[0] = v_arr[i]; v_arr[i] = tmp;
        int r = 0;
        while (2 * r + 1 < i) {
            int ch = 2 * r + 1;
            if (ch + 1 < i && v_arr[ch + 1] > v_arr[ch]) ch++;
            if (v_arr[r] < v_arr[ch]) { double t2 = v_arr[r]; v_arr[r] = v_arr[ch]; v_arr[ch] = t2; r = ch; }
            else break;
        }
    }
    double p95 = v_arr[(int)(0.95 * (total_e - 1))];
    double p99 = v_arr[(int)(0.99 * (total_e - 1))];
    double vmax = v_arr[total_e - 1];
    out_stats[0]  = sum_v / (double)total_e;
    out_stats[1]  = p95;
    out_stats[2]  = p99;
    out_stats[3]  = vmax;
    out_stats[4]  = sum_2sv / (double)total_e;
    out_stats[5]  = 2.0 * sqrt(p99);
    out_stats[6]  = 2.0 * sqrt(vmax);
    out_stats[7]  = sum_R / (double)total_e;
    out_stats[8]  = min_R;
    out_stats[9]  = sum_rowsum / (double)total_e;
    out_stats[10] = max_rowsum;
    out_stats[11] = sum_P / (double)n_snap;

    free(v_arr); free(r_arr); free(U); rbox4_free(&B);
}

/* ==================== MODULE 2B (EXP 2B): `#341 §2` ORDERED DISTANCE-TO-SIGMA HEAT-BATH SWEEPS ==================== */
/* Circular temporal distance from time slice t to collar union Sigma = {0, n} on 2n-circle (Nt = 2n): */
static inline int circ_dist_sigma(int t, int Nt) {
    int n = Nt / 2;
    int d0 = t; if (Nt - t < d0) d0 = Nt - t;
    int dn = abs(t - n); if (Nt - dn < dn) dn = Nt - dn;
    return (d0 < dn) ? d0 : dn;
}

/* Staple with optional cut deletion: when cut_active != 0, delete the 6*Ls^3 temporal plaquettes
 * starting at t_cut1 = n/2 - 1 and t_cut2 = n + n/2 - 1 (exact independent halves centered on collars {0, n}!). */
static inline G4 compute_rect4d_staple_optcut(const rbox4_t *B, int grp, const G4 *U, int s, int mu, int cut_active) {
    int Nt = B->Nt, Ls = B->Ls, n = Nt / 2;
    int tc1 = n / 2 - 1, tc2 = n + n / 2 - 1;
    int t = s / (Ls * Ls * Ls);
    int spm = B->nbr_p[4 * s + mu];
    G4 st = {0, 0, 0, 0};
    for (int nu = 0; nu < 4; nu++) {
        if (nu == mu) continue;
        /* Forward plaquette (s; mu, nu): temporal iff mu==0 or nu==0; its starting time is ALWAYS t! */
        int skip_f = 0;
        if (cut_active && (mu == 0 || nu == 0) && (t == tc1 || t == tc2)) skip_f = 1;
        if (!skip_f) {
            int spn = B->nbr_p[4 * s + nu];
            G4 f = g_mul(grp, g_mul(grp, U[4*s+nu], U[4*spn+mu]), g_inv(grp, U[4*spm+nu]));
            st.w += f.w; st.x += f.x; st.y += f.y; st.z += f.z;
        }
        /* Backward plaquette (s - nu; mu, nu): temporal iff mu==0 or nu==0.
         * Its starting time is t (if mu==0, since nu!=0) or (t - 1 + Nt) % Nt (if nu==0)! */
        int skip_b = 0;
        if (cut_active) {
            if (mu == 0 && (t == tc1 || t == tc2)) skip_b = 1;
            if (nu == 0) {
                int tm = (t - 1 + Nt) % Nt;
                if (tm == tc1 || tm == tc2) skip_b = 1;
            }
        }
        if (!skip_b) {
            int smn = B->nbr_m[4 * s + nu], smn_pm = B->nbr_p[4 * smn + mu];
            G4 b = g_mul(grp, g_mul(grp, g_inv(grp, U[4*smn+nu]), U[4*smn+mu]), U[4*smn_pm+nu]);
            st.w += b.w; st.x += b.x; st.y += b.y; st.z += b.z;
        }
    }
    return st;
}

/* Exact `#341 §2` ordered sweep S = P_N ... P_1 sorted strictly by INCREASING circular distance d(t, {0, n})!
 * Uses deterministic per-(sweep, link) fresh random seed so Phase 0 ST3 can test exact 0.0e+00 causal independence! */
static void ordered_341_hb_sweep(const rbox4_t *B, int grp, double beta, G4 *U, uint64_t sweep_seed, int cut_active) {
    int Nt = B->Nt, Ls = B->Ls, n = Nt / 2;
    int max_d = n / 2;
    for (int d = 0; d <= max_d; d++) {
        for (int t = 0; t < Nt; t++) {
            if (circ_dist_sigma(t, Nt) != d) continue;
            for (int par = 0; par < 2; par++) {
                for (int x = 0; x < Ls; x++) for (int y = 0; y < Ls; y++) for (int z = 0; z < Ls; z++) {
                    if (((t + x + y + z) & 1) != par) continue;
                    int s = r4_site(Ls, t, x, y, z);
                    for (int mu = 0; mu < 4; mu++) {
                        uint64_t h = splitmix64_w74(sweep_seed ^ ((uint64_t)(4*s + mu) * 0x9e3779b97f4a7c15ULL));
                        rng_t r; rng_seed(&r, h);
                        G4 st = compute_rect4d_staple_optcut(B, grp, U, s, mu, cut_active);
                        G4 K  = {beta * st.w, beta * st.x, beta * st.y, beta * st.z};
                        U[4*s + mu] = g_sample_hb_safe(grp, &r, K);
                    }
                }
            }
        }
    }
}

/* Phase 0 ST3: exact deterministic causal light-cone verification of `#341 §2`!
 * On 12 x 4^3 (s = 6, r = 1): start two configs U1, U2 IDENTICAL on Half A (t in {9,10,11,0,1,2})
 * and COMPLETELY DIFFERENT (random Haar) on Half B (t in {3,4,5,6,7,8}).
 * Apply k = 1, 2, 3, 4 ordered sweeps S^k with IDENTICAL per-link seeds on Half A & DIFFERENT seeds on Half B!
 * `#341 §2` proves: max diff on collar t=0 MUST be EXACTLY 0.00e+00 for k = 1, 2 (2k < 6) and NONZERO for k >= 3! */
void wave82_test_341_lightcone(int Nt, int Ls, int grp, double beta, uint64_t seed, double max_diff_k[5]) {
    rbox4_t B; rbox4_init_shifted(&B, Nt, Ls, 0);
    int n = Nt / 2, hA_hi = n / 2 - 1, hA_lo = Nt - n / 2; /* Half A: t <= hA_hi OR t >= hA_lo */
    G4 *U1 = (G4*)malloc((size_t)B.E * sizeof(G4));
    G4 *U2 = (G4*)malloc((size_t)B.E * sizeof(G4));
    rng_t rng; rng_seed(&rng, seed);
    for (int t = 0; t < Nt; t++) {
        int in_A = (t <= hA_hi || t >= hA_lo);
        for (int x = 0; x < Ls; x++) for (int y = 0; y < Ls; y++) for (int z = 0; z < Ls; z++) {
            int s = r4_site(Ls, t, x, y, z);
            for (int mu = 0; mu < 4; mu++) {
                U1[4*s+mu] = g_sample_haar(grp, &rng);
                U2[4*s+mu] = in_A ? U1[4*s+mu] : g_sample_haar(grp, &rng);
            }
        }
    }
    /* Measure collar t=0 max link diff after k = 0, 1, 2, 3, 4 ordered sweeps (using SAME per-link seeds!) */
    for (int k = 0; k < 5; k++) {
        if (k > 0) {
            uint64_t sws = splitmix64_w74(seed ^ ((uint64_t)k * 0x517cc1b727220a95ULL));
            ordered_341_hb_sweep(&B, grp, beta, U1, sws, 0);
            ordered_341_hb_sweep(&B, grp, beta, U2, sws, 0);
        }
        double md = 0.0;
        for (int x = 0; x < Ls; x++) for (int y = 0; y < Ls; y++) for (int z = 0; z < Ls; z++) {
            int s = r4_site(Ls, 0, x, y, z);
            for (int mu = 0; mu < 4; mu++) {
                G4 a = U1[4*s+mu], d = U2[4*s+mu];
                double df = fabs(a.w-d.w) + fabs(a.x-d.x) + fabs(a.y-d.y) + fabs(a.z-d.z);
                if (df > md) md = df;
            }
        }
        max_diff_k[k] = md;
    }
    free(U1); free(U2); rbox4_free(&B);
}

/* Measure EXP 2B observables on a configuration U:
 *   0: P_cut (mean tau of the 6*Ls^3 cut temporal plaquettes at tc1, tc2)
 *   1: P_all (mean tau of all 6*Nt*Ls^3 plaquettes)
 *   2: W2x2_cut (mean 2t x 1x temporal-spatial rectangle straddling the cut!)
 *   3: O_col0 (mean spatial plaquette on collar t = 0)
 *   4: O_coln (mean spatial plaquette on collar t = n) */
static void eval_341_diag(const rbox4_t *B, int grp, const G4 *U, double d[5]) {
    int Nt = B->Nt, Ls = B->Ls, n = Nt / 2;
    int tc[2] = {n / 2 - 1, n + n / 2 - 1};
    double p_cut = 0.0, w21 = 0.0;
    for (int ci = 0; ci < 2; ci++) {
        int t = tc[ci];
        for (int x = 0; x < Ls; x++) for (int y = 0; y < Ls; y++) for (int z = 0; z < Ls; z++) {
            int s = r4_site(Ls, t, x, y, z);
            int st = B->nbr_p[4*s + 0];
            int st2 = B->nbr_p[4*st + 0];
            for (int j = 1; j <= 3; j++) {
                int sj = B->nbr_p[4*s + j];
                int sjt = B->nbr_p[4*sj + 0];
                G4 p = g_mul(grp, g_mul(grp, U[4*s+0], U[4*st+j]), g_mul(grp, g_inv(grp, U[4*sj+0]), g_inv(grp, U[4*s+j])));
                p_cut += p.w;
                /* 2(time) x 1(space) loop starting at t (straddles cut t -> t+1 -> t+2!) */
                G4 up = g_mul(grp, U[4*s+0], U[4*st+0]);
                G4 dn = g_mul(grp, g_inv(grp, U[4*sjt+0]), g_inv(grp, U[4*sj+0]));
                G4 r2 = g_mul(grp, g_mul(grp, up, U[4*st2+j]), g_mul(grp, dn, g_inv(grp, U[4*s+j])));
                w21 += r2.w;
            }
        }
    }
    double norm_c = 1.0 / (double)(6 * Ls * Ls * Ls);
    d[0] = p_cut * norm_c;
    d[1] = eval_rect4d_plaq_mean(B, grp, U);
    d[2] = w21 * norm_c;
    static const int SP[3][2] = {{1, 2}, {1, 3}, {2, 3}};
    int tcol[2] = {0, n};
    for (int ci = 0; ci < 2; ci++) {
        double oc = 0.0;
        for (int x = 0; x < Ls; x++) for (int y = 0; y < Ls; y++) for (int z = 0; z < Ls; z++) {
            int s = r4_site(Ls, tcol[ci], x, y, z);
            for (int pk = 0; pk < 3; pk++) {
                int a = SP[pk][0], dd = SP[pk][1];
                int sa = B->nbr_p[4*s+a], sd = B->nbr_p[4*s+dd];
                G4 p = g_mul(grp, g_mul(grp, U[4*s+a], U[4*sa+dd]), g_mul(grp, g_inv(grp, U[4*sd+a]), g_inv(grp, U[4*s+dd])));
                oc += p.w;
            }
        }
        d[3 + ci] = oc / (double)(3 * Ls * Ls * Ls);
    }
}

/* Run n_trials independent `#341 §2` ordered sweeps S^k (k = 0..K_max) from independent-halves f_0
 * PLUS periodic equilibrium reference!
 * out_seq has shape [(K_max + 1), 6]: [mean_Pcut, mean_Pall, mean_W21, mean_O0, mean_On, mean_O0On]
 * out_eq  has shape [6]: exact same quantities on full periodic equilibrium mu! */
void run_wave82_exp2b_341_batch(
    int Nt, int Ls, int grp, double beta, int n_therm_cut, int n_trials, int K_max, uint64_t seed,
    double *out_seq, double *out_eq
) {
    rbox4_t B; rbox4_init_shifted(&B, Nt, Ls, 0);
    G4 *U_cut = (G4*)malloc((size_t)B.E * sizeof(G4));
    G4 *U_cur = (G4*)malloc((size_t)B.E * sizeof(G4));
    G4 *U_eq  = (G4*)malloc((size_t)B.E * sizeof(G4));
    rng_t rng; rng_seed(&rng, seed);

    for (int e = 0; e < B.E; e++) { U_cut[e] = g_id(); U_eq[e] = g_id(); }
    uint64_t sw_id = 0;
    /* Thermalize cut-deleted f_0 AND uncut periodic equilibrium mu */
    for (int it = 0; it < n_therm_cut; it++) {
        ordered_341_hb_sweep(&B, grp, beta, U_cut, splitmix64_w74(seed ^ (++sw_id * 0x517cc1b727220a95ULL)), 1);
    }
    therm_rect4d(&B, grp, beta, U_eq, n_therm_cut, &rng);

    for (int k = 0; k <= K_max; k++) for (int m = 0; m < 6; m++) out_seq[k*6 + m] = 0.0;
    for (int m = 0; m < 6; m++) out_eq[m] = 0.0;

    for (int tr = 0; tr < n_trials; tr++) {
        /* Decorrelate f_0 (cut-deleted) and mu (periodic) between trials */
        for (int sk = 0; sk < 4; sk++) {
            ordered_341_hb_sweep(&B, grp, beta, U_cut, splitmix64_w74(seed ^ (++sw_id * 0x517cc1b727220a95ULL)), 1);
        }
        therm_rect4d(&B, grp, beta, U_eq, 3, &rng);
        double deq[5]; eval_341_diag(&B, grp, U_eq, deq);
        for (int m = 0; m < 5; m++) out_eq[m] += deq[m];
        out_eq[5] += deq[3] * deq[4];

        memcpy(U_cur, U_cut, (size_t)B.E * sizeof(G4));
        for (int k = 0; k <= K_max; k++) {
            if (k > 0) {
                ordered_341_hb_sweep(&B, grp, beta, U_cur, splitmix64_w74(seed ^ (++sw_id * 0x517cc1b727220a95ULL)), 0);
            }
            double dk[5]; eval_341_diag(&B, grp, U_cur, dk);
            for (int m = 0; m < 5; m++) out_seq[k*6 + m] += dk[m];
            out_seq[k*6 + 5] += dk[3] * dk[4];
        }
    }
    double invT = 1.0 / (double)n_trials;
    for (int k = 0; k <= K_max; k++) for (int m = 0; m < 6; m++) out_seq[k*6 + m] *= invT;
    for (int m = 0; m < 6; m++) out_eq[m] *= invT;
    free(U_cut); free(U_cur); free(U_eq); rbox4_free(&B);
}

/* ==================== MODULE 3 (EXP 3): `#342` ALTERNATING-SLAB R = P_E P_O P_E & HANKEL L_m ==================== */
/* Resample all slabs of parity `target_parity` (0 = even slabs, 1 = odd slabs; slab index r = t / ell)
 * while keeping the opposite parity strictly FROZEN! Performs `n_slab_sweeps` of HB + OR strictly inside target slabs. */
static void resample_parity_slabs(
    const rbox4_t *B, int grp, double beta, G4 *U, int ell, int target_parity, int n_slab_sweeps, rng_t *rng
) {
    int Nt = B->Nt, Ls = B->Ls;
    for (int sw = 0; sw < n_slab_sweeps; sw++) {
        for (int c = 0; c < 8; c++) {
            int mu = c >> 1, par = c & 1;
            for (int t = 0; t < Nt; t++) {
                if (((t / ell) & 1) != target_parity) continue;
                for (int x = 0; x < Ls; x++) for (int y = 0; y < Ls; y++) for (int z = 0; z < Ls; z++) {
                    if (((t + x + y + z) & 1) != par) continue;
                    int s = r4_site(Ls, t, x, y, z);
                    G4 st = compute_rect4d_staple(B, grp, U, s, mu);
                    G4 K  = {beta * st.w, beta * st.x, beta * st.y, beta * st.z};
                    U[4*s + mu] = g_sample_hb_safe(grp, rng, K);
                }
            }
        }
        /* Overrelaxation inside target slabs for ultra-fast intra-slab conditional equilibration on SU(2)/U(1) */
        if (grp == 0 || grp == 1) {
            for (int c = 0; c < 8; c++) {
                int mu = c >> 1, par = c & 1;
                for (int t = 0; t < Nt; t++) {
                    if (((t / ell) & 1) != target_parity) continue;
                    for (int x = 0; x < Ls; x++) for (int y = 0; y < Ls; y++) for (int z = 0; z < Ls; z++) {
                        if (((t + x + y + z) & 1) != par) continue;
                        int s = r4_site(Ls, t, x, y, z);
                        G4 st = compute_rect4d_staple(B, grp, U, s, mu);
                        if (grp == 0) {
                            double n = sqrt(st.w*st.w + st.x*st.x + st.y*st.y + st.z*st.z);
                            if (n > 1e-12) {
                                G4 Kn = {st.w/n, st.x/n, st.y/n, st.z/n};
                                U[4*s+mu] = g_norm(0, g_mul(0, Kn, g_mul(0, g_inv(0, U[4*s+mu]), Kn)));
                            }
                        } else {
                            double n = hypot(st.w, st.x);
                            if (n > 1e-12) {
                                G4 Kn = {st.w/n, st.x/n, 0.0, 0.0};
                                U[4*s+mu] = g_norm(1, g_mul(1, Kn, g_mul(1, g_inv(1, U[4*s+mu]), Kn)));
                            }
                        }
                    }
                }
            }
        }
    }
}

/* Measure block-0 (t = 0) spatial observables supported STRICTLY inside even block 0:
 *   - loc1x1[3 * Ls^3]: every individual spatial 1x1 plaquette tau_{i,k}(t=0, x)
 *   - sum1x1: spatial sum of 1x1 plaquettes at t = 0
 *   - sum2x2: spatial sum of 2x2 spatial Wilson loops at t = 0
 *   - sumPolySp: spatial Polyakov loop mean at t = 0 (100% supported inside even block 0; directly probes IR toron/photon!) */
static void eval_block0_observables(
    const rbox4_t *B, int grp, const G4 *U, double *loc1x1_out, double *sum1x1_out, double *sum2x2_out, double *polySp_out
) {
    int Ls = B->Ls;
    static const int SP[3][2] = {{1, 2}, {1, 3}, {2, 3}};
    double s1 = 0.0, s2 = 0.0, sp = 0.0;
    int idx = 0;
    for (int x = 0; x < Ls; x++) for (int y = 0; y < Ls; y++) for (int z = 0; z < Ls; z++) {
        int s = r4_site(Ls, 0, x, y, z);
        for (int pk = 0; pk < 3; pk++) {
            int a = SP[pk][0], d = SP[pk][1];
            int sa = B->nbr_p[4*s+a], sd = B->nbr_p[4*s+d];
            G4 p = g_mul(grp, g_mul(grp, U[4*s+a], U[4*sa+d]), g_mul(grp, g_inv(grp, U[4*sd+a]), g_inv(grp, U[4*s+d])));
            loc1x1_out[idx++] = p.w;
            s1 += p.w;

            int sa2   = B->nbr_p[4*sa + a];
            int sa2_d = B->nbr_p[4*sa2 + d];
            int sd2   = B->nbr_p[4*sd + d];
            int sd2_a = B->nbr_p[4*sd2 + a];
            G4 b1 = g_mul(grp, U[4*s+a], U[4*sa+a]);
            G4 b2 = g_mul(grp, U[4*sa2+d], U[4*sa2_d+d]);
            G4 b3 = g_mul(grp, g_inv(grp, U[4*sd2_a+a]), g_inv(grp, U[4*sd2+a]));
            G4 b4 = g_mul(grp, g_inv(grp, U[4*sd+d]), g_inv(grp, U[4*s+d]));
            G4 w2 = g_mul(grp, g_mul(grp, b1, b2), g_mul(grp, b3, b4));
            s2 += w2.w;
        }
    }
    for (int a = 0; a < Ls; a++) for (int b = 0; b < Ls; b++) {
        G4 p1 = g_id(), p2 = g_id(), p3 = g_id();
        for (int r = 0; r < Ls; r++) {
            p1 = g_mul(grp, p1, U[4 * r4_site(Ls, 0, r, a, b) + 1]);
            p2 = g_mul(grp, p2, U[4 * r4_site(Ls, 0, a, r, b) + 2]);
            p3 = g_mul(grp, p3, U[4 * r4_site(Ls, 0, a, b, r) + 3]);
        }
        sp += p1.w + p2.w + p3.w;
    }
    *sum1x1_out = s1;
    *sum2x2_out = s2;
    *polySp_out = sp; /* sum over 3*Ls^2 loops */
}

void run_wave82_exp3_342_chain_v2(
    int Nt, int Ls, int ell, int grp, double beta,
    int n_therm, int n_steps, int n_slab_sweeps, int max_lag, uint64_t seed,
    double *h_loc1x1, double *h_sum1x1, double *h_sum2x2, double *h_polySp, double *means_out
) {
    rbox4_t B; rbox4_init_shifted(&B, Nt, Ls, 0);
    G4 *U = (G4*)malloc((size_t)B.E * sizeof(G4));
    rng_t rng; rng_seed(&rng, seed);
    for (int e = 0; e < B.E; e++) U[e] = g_id();
    therm_rect4d(&B, grp, beta, U, n_therm, &rng);
    for (int w = 0; w < 4; w++) {
        resample_parity_slabs(&B, grp, beta, U, ell, 1, n_slab_sweeps, &rng);
        resample_parity_slabs(&B, grp, beta, U, ell, 0, n_slab_sweeps, &rng);
    }

    int n_loc = 3 * Ls * Ls * Ls;
    int n_pol = 3 * Ls * Ls;
    double *ring = (double*)malloc((size_t)(max_lag + 1) * (size_t)n_loc * sizeof(double));
    double *s1   = (double*)malloc((size_t)n_steps * sizeof(double));
    double *s2   = (double*)malloc((size_t)n_steps * sizeof(double));
    double *sp   = (double*)malloc((size_t)n_steps * sizeof(double));
    double *prod_loc = (double*)calloc((size_t)(max_lag + 1), sizeof(double));
    int    *cnt_lag  = (int*)calloc((size_t)(max_lag + 1), sizeof(int));

    double p_sum = 0.0, g_loc_sum = 0.0;
    int p_cnt = 0;
    for (int step = 0; step < n_steps; step++) {
        int slot = step % (max_lag + 1);
        double *cur = ring + (size_t)slot * (size_t)n_loc;
        eval_block0_observables(&B, grp, U, cur, &s1[step], &s2[step], &sp[step]);
        g_loc_sum += s1[step];
        for (int lag = 0; lag <= max_lag; lag++) {
            if (step >= lag) {
                int pslot = (step - lag) % (max_lag + 1);
                const double *prv = ring + (size_t)pslot * (size_t)n_loc;
                double dot = 0.0;
                for (int i = 0; i < n_loc; i++) dot += cur[i] * prv[i];
                prod_loc[lag] += dot / (double)n_loc;
                cnt_lag[lag]++;
            }
        }
        if ((step & 15) == 0) {
            p_sum += eval_rect4d_plaq_mean(&B, grp, U);
            p_cnt++;
        }
        if (step + 1 < n_steps) {
            resample_parity_slabs(&B, grp, beta, U, ell, 1, n_slab_sweeps, &rng);
            resample_parity_slabs(&B, grp, beta, U, ell, 0, n_slab_sweeps, &rng);
        }
    }

    double m_loc = g_loc_sum / ((double)n_steps * (double)n_loc);
    double m1 = 0.0, m2 = 0.0, mp = 0.0;
    for (int step = 0; step < n_steps; step++) { m1 += s1[step]; m2 += s2[step]; mp += sp[step]; }
    m1 /= (double)n_steps; m2 /= (double)n_steps; mp /= (double)n_steps;

    for (int lag = 0; lag <= max_lag; lag++) {
        double m_hd = 0.0, m_tl = 0.0;
        for (int step = lag; step < n_steps; step++) {
            m_hd += s1[step];
            m_tl += s1[step - lag];
        }
        double invN = 1.0 / ((double)(n_steps - lag) * (double)n_loc);
        m_hd *= invN; m_tl *= invN;
        h_loc1x1[lag] = prod_loc[lag] / (double)cnt_lag[lag] - m_loc * (m_hd + m_tl) + m_loc * m_loc;
        double c1 = 0.0, c2 = 0.0, cp = 0.0;
        for (int step = lag; step < n_steps; step++) {
            c1 += (s1[step] - m1) * (s1[step - lag] - m1);
            c2 += (s2[step] - m2) * (s2[step - lag] - m2);
            cp += (sp[step] - mp) * (sp[step - lag] - mp);
        }
        h_sum1x1[lag] = c1 / ((double)(n_steps - lag) * (double)n_loc);
        h_sum2x2[lag] = c2 / ((double)(n_steps - lag) * (double)n_loc);
        h_polySp[lag] = cp / ((double)(n_steps - lag) * (double)n_pol);
    }
    means_out[0] = m_loc;
    means_out[1] = m1;
    means_out[2] = m2;
    means_out[3] = p_sum / (double)p_cnt;
    means_out[4] = mp;

    free(ring); free(s1); free(s2); free(sp); free(prod_loc); free(cnt_lag);
    free(U); rbox4_free(&B);
}

/* Backwards-compatible wrapper for Phase 0 ST4 */
void run_wave82_exp3_342_chain(
    int Nt, int Ls, int ell, int grp, double beta,
    int n_therm, int n_steps, int n_slab_sweeps, int max_lag, uint64_t seed,
    double *h_loc1x1, double *h_sum1x1, double *h_sum2x2, double *means_out
) {
    double *hp = (double*)malloc((size_t)(max_lag + 1) * sizeof(double));
    double m5[5];
    run_wave82_exp3_342_chain_v2(Nt, Ls, ell, grp, beta, n_therm, n_steps, n_slab_sweeps, max_lag, seed,
                                 h_loc1x1, h_sum1x1, h_sum2x2, hp, m5);
    for (int i = 0; i < 4; i++) means_out[i] = m5[i];
    free(hp);
}
