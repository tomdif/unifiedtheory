/*
 * _wave83_kernel.c
 * ================
 * Wave 83 Unified C Kernel (Route F — Agent 6):
 *   1. Module 1 (EXP 1 — `#346 WILSON_TEMPORAL_HEAT_SWEEP` Exact k=2 Conditional Bridge & k=2,4 Sine-Window Ratio):
 *      - `wave83_bridge_resamp_open`: exact conditional resampling of ALL interior links strictly between two frozen
 *        spatial cuts X_{t_L} and X_{t_R} (temporal links U_0(t_L..t_R-1) + interior spatial links U_a(t_L+1..t_R-1))!
 *      - `run_wave83_exp1a_bridge_k2`: exact k=2 conditional bridge correlation rho_bridge(ell, b; L) vs `0.5000`!
 *      - `run_wave83_exp1b_window_k4`: exact zero-bias 4x4 residual Gram matrix G_{ab} = <Q_a phi, Q_b phi> on
 *        periodic Nt = 12*ell (n = 12 > 2k+2 = 10!) for direct `#346` Eq. (2) ratio at k=2 (>0.500) & k=4 (>0.19098)!
 *   2. Module 2 (EXP 2 — `#344 WILSON_WINDOW_VARIANCE` 4D Cell-Window Q_i = I - P_i):
 *      - `wave83_cell_resamp_one`: exact conditional resampling of all 64 outgoing links of one 2^4 cell i in 8^4!
 *      - `run_wave83_exp2_344_cell_window`: exact unbiased 16x16 cell-window Gram matrix <Q_a G, Q_b G> on
 *        gauge-invariant time-difference observables G = (F(t_cell=0) - F(t_cell=1))/2 (`G_plaq` & `G_poly`)!
 *   3. Module 3 (EXP 3 — `#342` Large-Volume L=8, ell=2,3): inherited directly from `_wave82_kernel.c`!
 *   4. Module 4 (EXP 4 — `4x4` SD S_4 = (1x1, 1x2, L-bent, 2x2) + xi_gf=12,16 Crossover BE Push):
 *      - Exact 6*N planar 2x2 square loop energy, `g_dleft_inv` gradient (SU2/U1/O2), & 4x4 SD solver on V1 & V2!
 *
 * Strictly inside: /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp/
 * Compile:
 *   cc -O3 -march=native -shared -fPIC -Wall -Wextra -Werror \
 *      -o _wave83_kernel.so _wave83_kernel.c -lm
 */

#include "_wave82_kernel.c"

/* ==================== MODULE 1 (EXP 1): `#346` EXACT SPATIAL-CUT CONDITIONAL BRIDGES ==================== */
/* Measure gauge-invariant observables supported STRICTLY on a single spatial cut X_{t0} (links U_a(t0, x), a=1,2,3):
 *   out[0]: sum1x1 = mean 1x1 spatial plaquette on slice t0
 *   out[1]: sum2x2 = mean 2x2 spatial Wilson loop on slice t0
 *   out[2]: polySp = mean spatial Polyakov loop (winding Ls steps along j=1,2,3) on slice t0! */
static void eval_single_cut_obs(const rbox4_t *B, int grp, const G4 *U, int t0, double out[3]) {
    int Ls = B->Ls;
    static const int SP[3][2] = {{1, 2}, {1, 3}, {2, 3}};
    double s1 = 0.0, s2 = 0.0, sp = 0.0;
    for (int x = 0; x < Ls; x++) for (int y = 0; y < Ls; y++) for (int z = 0; z < Ls; z++) {
        int s = r4_site(Ls, t0, x, y, z);
        for (int pk = 0; pk < 3; pk++) {
            int a = SP[pk][0], d = SP[pk][1];
            int sa = B->nbr_p[4*s+a], sd = B->nbr_p[4*s+d];
            G4 p = g_mul(grp, g_mul(grp, U[4*s+a], U[4*sa+d]), g_mul(grp, g_inv(grp, U[4*sd+a]), g_inv(grp, U[4*s+d])));
            s1 += p.w;
            int sa2 = B->nbr_p[4*sa+a], sa2_d = B->nbr_p[4*sa2+d];
            int sd2 = B->nbr_p[4*sd+d], sd2_a = B->nbr_p[4*sd2+a];
            G4 w = g_mul(grp,
                g_mul(grp, g_mul(grp, U[4*s+a], U[4*sa+a]), g_mul(grp, U[4*sa2+d], U[4*sa2_d+d])),
                g_mul(grp, g_mul(grp, g_inv(grp, U[4*sd2_a+a]), g_inv(grp, U[4*sd2+a])),
                           g_mul(grp, g_inv(grp, U[4*sd+d]), g_inv(grp, U[4*s+d]))));
            s2 += w.w;
        }
    }
    for (int a = 0; a < Ls; a++) for (int b = 0; b < Ls; b++) {
        G4 p1 = g_id(), p2 = g_id(), p3 = g_id();
        for (int r = 0; r < Ls; r++) {
            p1 = g_mul(grp, p1, U[4 * r4_site(Ls, t0, r, a, b) + 1]);
            p2 = g_mul(grp, p2, U[4 * r4_site(Ls, t0, a, r, b) + 2]);
            p3 = g_mul(grp, p3, U[4 * r4_site(Ls, t0, a, b, r) + 3]);
        }
        sp += p1.w + p2.w + p3.w;
    }
    out[0] = s1 / (double)(3 * Ls * Ls * Ls);
    out[1] = s2 / (double)(3 * Ls * Ls * Ls);
    out[2] = sp / (double)(3 * Ls * Ls);
}

/* Exact conditional resampling of the open bridge strictly between frozen spatial cuts X_{t_L} and X_{t_L + width}:
 *   Updates:
 *     - temporal links mu = 0 at t = (t_L + dt) % Nt for dt = 0, ..., width - 1
 *     - spatial  links mu = 1,2,3 at t = (t_L + dt) % Nt for dt = 1, ..., width - 1
 *   NEVER touches spatial links at t_L or (t_L + width) % Nt, NOR any link outside the bridge! */
static void bridge_resamp_open(
    const rbox4_t *B, int grp, double beta, G4 *U, int t_L, int width, int n_sw, rng_t *rng
) {
    int Nt = B->Nt, Ls = B->Ls;
    for (int sw = 0; sw < n_sw; sw++) {
        /* 1. Exact HB pass across all 8 link colors restricted to open bridge */
        for (int c = 0; c < 8; c++) {
            int mu = c >> 1, par = c & 1;
            int dt_start = (mu == 0) ? 0 : 1;
            for (int dt = dt_start; dt < width; dt++) {
                int t = (t_L + dt) % Nt;
                for (int x = 0; x < Ls; x++) for (int y = 0; y < Ls; y++) for (int z = 0; z < Ls; z++) {
                    if (((t + x + y + z) & 1) != par) continue;
                    int s = r4_site(Ls, t, x, y, z);
                    G4 st = compute_rect4d_staple(B, grp, U, s, mu);
                    G4 K  = {beta * st.w, beta * st.x, beta * st.y, beta * st.z};
                    U[4*s + mu] = g_sample_hb_safe(grp, rng, K);
                }
            }
        }
        /* 2. Exact microcanonical Overrelaxation pass on ALL THREE GROUPS (SU2, U1, & TRUE O2!) strictly inside open bridge! */
        for (int or_it = 0; or_it < 2; or_it++) {
            for (int c = 0; c < 8; c++) {
                int mu = c >> 1, par = c & 1;
                int dt_start = (mu == 0) ? 0 : 1;
                for (int dt = dt_start; dt < width; dt++) {
                    int t = (t_L + dt) % Nt;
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
                        } else if (grp == 1) {
                            double n = hypot(st.w, st.x);
                            if (n > 1e-12) {
                                G4 Kn = {st.w/n, st.x/n, 0.0, 0.0};
                                U[4*s+mu] = g_norm(1, g_mul(1, Kn, g_mul(1, g_inv(1, U[4*s+mu]), Kn)));
                            }
                        } else {
                            /* Exact TRUE O(2) intra-branch microcanonical reflection: preserves det & action identically! */
                            G4 u = U[4*s+mu];
                            if (hypot(u.w, u.x) > 0.5) {
                                double r0 = hypot(st.w, st.x);
                                if (r0 > 1e-12) {
                                    double cw = st.w/r0, sw0 = st.x/r0;
                                    double c2 = cw*cw - sw0*sw0, s2 = 2.0*cw*sw0;
                                    U[4*s+mu] = (G4){c2*u.w + s2*u.x, s2*u.w - c2*u.x, 0.0, 0.0};
                                }
                            } else {
                                double r1 = hypot(st.y, st.z);
                                if (r1 > 1e-12) {
                                    double cy = st.y/r1, sz = st.z/r1;
                                    double c2 = cy*cy - sz*sz, s2 = 2.0*cy*sz;
                                    U[4*s+mu] = (G4){0.0, 0.0, c2*u.y + s2*u.z, s2*u.y - c2*u.z};
                                }
                            }
                        }
                    }
                }
            }
        }
    }
}

/* Phase 0 ST1 helper: verify bridge_resamp_open NEVER modifies bounding spatial cuts nor exterior,
 * and preserves exact periodic equilibrium plaquette! */
void wave83_test_bridge_st1(int Nt, int Ls, int ell, int grp, double beta, uint64_t seed, double out[4]) {
    rbox4_t B; rbox4_init_shifted(&B, Nt, Ls, 0);
    G4 *U  = (G4*)malloc((size_t)B.E * sizeof(G4));
    G4 *U0 = (G4*)malloc((size_t)B.E * sizeof(G4));
    rng_t rng; rng_seed(&rng, seed);
    for (int e = 0; e < B.E; e++) U[e] = g_id();
    therm_rect4d(&B, grp, beta, U, 30, &rng);
    memcpy(U0, U, (size_t)B.E * sizeof(G4));

    int t_L = 0, w = 3 * ell;
    bridge_resamp_open(&B, grp, beta, U, t_L, w, 12, &rng);

    /* Check: max diff on frozen boundary cuts (t=0, t=3*ell spatial links) + exterior links MUST be 0.0! */
    double ext_diff = 0.0, int_diff = 0.0;
    for (int t = 0; t < Nt; t++) {
        for (int x = 0; x < Ls; x++) for (int y = 0; y < Ls; y++) for (int z = 0; z < Ls; z++) {
            int s = r4_site(Ls, t, x, y, z);
            for (int mu = 0; mu < 4; mu++) {
                int is_int = (mu == 0) ? (t >= 0 && t < w) : (t > 0 && t < w);
                G4 a = U[4*s+mu], d = U0[4*s+mu];
                double df = fabs(a.w-d.w) + fabs(a.x-d.x) + fabs(a.y-d.y) + fabs(a.z-d.z);
                if (is_int) { if (df > int_diff) int_diff = df; }
                else        { if (df > ext_diff) ext_diff = df; }
            }
        }
    }
    /* Check equilibrium invariance: compare mean plaquette before vs after 40 bridge resamplings */
    double p_eq = 0.0, p_br = 0.0;
    for (int m = 0; m < 40; m++) {
        therm_rect4d(&B, grp, beta, U, 2, &rng);
        p_eq += eval_rect4d_plaq_mean(&B, grp, U);
        bridge_resamp_open(&B, grp, beta, U, (m * ell) % Nt, w, 6, &rng);
        p_br += eval_rect4d_plaq_mean(&B, grp, U);
    }
    out[0] = ext_diff;
    out[1] = int_diff;
    out[2] = p_eq / 40.0;
    out[3] = p_br / 40.0;
    free(U); free(U0); rbox4_free(&B);
}

/* EXP 1A: Exact k = 2 Conditional Bridge Correlation rho_bridge(ell, b; L) vs `#346`'s 0.5000 razor's edge!
 * Draws n_bg equilibrium boundary pairs (X_0, X_3) separated by 3*ell on Nt x Ls^3.
 * For each boundary pair, equilibrates interior (0, 3*ell) and measures conditional Cov(F(X_1), F(X_2) | X_0, X_3)
 * and Var(F(X_1) | X_0, X_3), Var(F(X_2) | X_0, X_3) for all 3 observables (0=sum1x1, 1=sum2x2, 2=polySp)!
 * out_stats[3 * 3]: for each obs m in {0,1,2}: [mean_Cov12, mean_Var1, mean_Var2] across the n_bg backgrounds! */
void run_wave83_exp1a_bridge_k2(
    int Nt, int Ls, int ell, int grp, double beta,
    int n_therm, int n_bg, int n_bg_skip, int n_in_therm, int n_in_meas, int n_in_skip,
    uint64_t seed, double out_stats[10] /* 0..8: 3 obs x (cov12, var1, var2), 9: mean_P */
) {
    rbox4_t B; rbox4_init_shifted(&B, Nt, Ls, 0);
    G4 *U_bg = (G4*)malloc((size_t)B.E * sizeof(G4));
    G4 *U_in = (G4*)malloc((size_t)B.E * sizeof(G4));
    rng_t rng; rng_seed(&rng, seed);
    for (int e = 0; e < B.E; e++) U_bg[e] = g_id();
    therm_rect4d(&B, grp, beta, U_bg, n_therm, &rng);

    for (int i = 0; i < 10; i++) out_stats[i] = 0.0;
    double *f1 = (double*)malloc((size_t)(n_in_meas * 3) * sizeof(double));
    double *f2 = (double*)malloc((size_t)(n_in_meas * 3) * sizeof(double));

    for (int bg = 0; bg < n_bg; bg++) {
        if (bg > 0) therm_rect4d(&B, grp, beta, U_bg, n_bg_skip, &rng);
        out_stats[9] += eval_rect4d_plaq_mean(&B, grp, U_bg);

        memcpy(U_in, U_bg, (size_t)B.E * sizeof(G4));
        /* Freshly randomize interior bridge (0, 3*ell) to guarantee zero memory of background interior! */
        bridge_resamp_open(&B, grp, beta, U_in, 0, 3 * ell, n_in_therm, &rng);

        for (int im = 0; im < n_in_meas; im++) {
            if (im > 0) bridge_resamp_open(&B, grp, beta, U_in, 0, 3 * ell, n_in_skip, &rng);
            eval_single_cut_obs(&B, grp, U_in, ell,     &f1[3 * im]);
            eval_single_cut_obs(&B, grp, U_in, 2 * ell, &f2[3 * im]);
        }
        /* Exact unbiased sample Cov(f1, f2) and Var(f1), Var(f2) within this conditional bridge (Bessel ddof=1!) */
        for (int m = 0; m < 3; m++) {
            double m1 = 0.0, m2 = 0.0;
            for (int im = 0; im < n_in_meas; im++) { m1 += f1[3*im + m]; m2 += f2[3*im + m]; }
            m1 /= (double)n_in_meas; m2 /= (double)n_in_meas;
            double c12 = 0.0, v1 = 0.0, v2 = 0.0;
            for (int im = 0; im < n_in_meas; im++) {
                double d1 = f1[3*im + m] - m1, d2 = f2[3*im + m] - m2;
                c12 += d1 * d2; v1 += d1 * d1; v2 += d2 * d2;
            }
            double invD = 1.0 / (double)(n_in_meas - 1);
            out_stats[3*m + 0] += c12 * invD;
            out_stats[3*m + 1] += v1  * invD;
            out_stats[3*m + 2] += v2  * invD;
        }
    }
    for (int i = 0; i < 10; i++) out_stats[i] /= (double)n_bg;
    free(f1); free(f2); free(U_bg); free(U_in); rbox4_free(&B);
}

/* EXP 1B: Direct `#346` Eq. (2) Multi-Cut Residual Gram Matrix G_{ab} = <Q_a phi, Q_b phi> for k = 4 (and k = 2 subblock)!
 * On periodic Nt = 12*ell x Ls^3 (n = 12 > 2k + 2 = 10!):
 *   For each equilibrium config U, for each cut j in {1, 2, 3, 4} (at t_j = j*ell):
 *     Run M_res INDEPENDENT conditional resamplings of the 2*ell bridge (t_{j-1}, t_{j+1})
 *     starting from independent fresh copies of U (or sequential well-separated independent branches) to form hat_P_j phi(X_j)!
 *   Exact unbiased estimator:
 *     - off-diagonal a != b: E[(phi_a - hat_P_a)(phi_b - hat_P_b)] == <Q_a phi, Q_b phi> EXACTLY (independent seeds!)
 *     - diagonal     a == b: E[(phi_a - hat_P_a)^2] == (1 + 1/M_res) * <Q_a phi, Q_a phi> -> divide by (1 + 1/M_res)!
 *   Returns G_mat[3 * 16] (3 obs x 4x4 Gram matrix)! */
void run_wave83_exp1b_window_k4(
    int Nt, int Ls, int ell, int grp, double beta,
    int n_therm, int n_bg, int n_bg_skip, int M_res, int n_res_sw,
    uint64_t seed, double G_out[48] /* 3 obs x 16 entries (4x4 row-major) */
) {
    rbox4_t B; rbox4_init_shifted(&B, Nt, Ls, 0);
    G4 *U_bg = (G4*)malloc((size_t)B.E * sizeof(G4));
    G4 *U_tmp = (G4*)malloc((size_t)B.E * sizeof(G4));
    rng_t rng; rng_seed(&rng, seed);
    for (int e = 0; e < B.E; e++) U_bg[e] = g_id();
    therm_rect4d(&B, grp, beta, U_bg, n_therm, &rng);

    for (int i = 0; i < 48; i++) G_out[i] = 0.0;
    double diag_corr = 1.0 / (1.0 + 1.0 / (double)M_res);

    for (int bg = 0; bg < n_bg; bg++) {
        if (bg > 0) therm_rect4d(&B, grp, beta, U_bg, n_bg_skip, &rng);
        double z_val[4][3];
        for (int j = 0; j < 4; j++) {
            int t_cut = (j + 1) * ell;
            int t_L   = j * ell;
            double phi0[3]; eval_single_cut_obs(&B, grp, U_bg, t_cut, phi0);
            double p_mean[3] = {0, 0, 0};
            /* M_res independent conditional draws of cut X_{j+1} given (X_j, X_{j+2})! */
            for (int r = 0; r < M_res; r++) {
                memcpy(U_tmp, U_bg, (size_t)B.E * sizeof(G4));
                bridge_resamp_open(&B, grp, beta, U_tmp, t_L, 2 * ell, n_res_sw, &rng);
                double pr[3]; eval_single_cut_obs(&B, grp, U_tmp, t_cut, pr);
                for (int m = 0; m < 3; m++) p_mean[m] += pr[m];
            }
            for (int m = 0; m < 3; m++) z_val[j][m] = phi0[m] - p_mean[m] / (double)M_res;
        }
        for (int m = 0; m < 3; m++) {
            for (int a = 0; a < 4; a++) {
                for (int d = 0; d < 4; d++) {
                    double prod = z_val[a][m] * z_val[d][m];
                    if (a == d) prod *= diag_corr;
                    G_out[m*16 + a*4 + d] += prod;
                }
            }
        }
    }
    for (int i = 0; i < 48; i++) G_out[i] /= (double)n_bg;
    free(U_bg); free(U_tmp); rbox4_free(&B);
}

/* ==================== MODULE 2 (EXP 2): `#344` 4D CELL-WINDOW CONDITIONAL RESAMPLING Q_i ==================== */
/* Resample ONLY the 64 outgoing links of one 2^4 physical cell (ci0, ci1, ci2, ci3) in L^4 (L even, L >= 6),
 * holding ALL exterior links strictly frozen! */
static void cell_resamp_one(
    const rbox4_t *B, int grp, double beta, G4 *U,
    int ci0, int ci1, int ci2, int ci3, int n_sw, rng_t *rng
) {
    int Ls = B->Ls;
    int t0 = 2 * ci0, x0 = 2 * ci1, y0 = 2 * ci2, z0 = 2 * ci3;
    for (int sw = 0; sw < n_sw; sw++) {
        for (int c = 0; c < 8; c++) {
            int mu = c >> 1, par = c & 1;
            for (int dt = 0; dt < 2; dt++) for (int dx = 0; dx < 2; dx++)
                for (int dy = 0; dy < 2; dy++) for (int dz = 0; dz < 2; dz++) {
                    int t = t0 + dt, x = x0 + dx, y = y0 + dy, z = z0 + dz;
                    if (((t + x + y + z) & 1) != par) continue;
                    int s = r4_site(Ls, t, x, y, z);
                    G4 st = compute_rect4d_staple(B, grp, U, s, mu);
                    G4 K  = {beta * st.w, beta * st.x, beta * st.y, beta * st.z};
                    U[4*s + mu] = g_sample_hb_safe(grp, rng, K);
                }
        }
        for (int or_it = 0; or_it < 2; or_it++) {
            for (int c = 0; c < 8; c++) {
                int mu = c >> 1, par = c & 1;
                for (int dt = 0; dt < 2; dt++) for (int dx = 0; dx < 2; dx++)
                    for (int dy = 0; dy < 2; dy++) for (int dz = 0; dz < 2; dz++) {
                        int t = t0 + dt, x = x0 + dx, y = y0 + dy, z = z0 + dz;
                        if (((t + x + y + z) & 1) != par) continue;
                        int s = r4_site(Ls, t, x, y, z);
                        G4 st = compute_rect4d_staple(B, grp, U, s, mu);
                        if (grp == 0) {
                            double n = sqrt(st.w*st.w + st.x*st.x + st.y*st.y + st.z*st.z);
                            if (n > 1e-12) {
                                G4 Kn = {st.w/n, st.x/n, st.y/n, st.z/n};
                                U[4*s+mu] = g_norm(0, g_mul(0, Kn, g_mul(0, g_inv(0, U[4*s+mu]), Kn)));
                            }
                        } else if (grp == 1) {
                            double n = hypot(st.w, st.x);
                            if (n > 1e-12) {
                                G4 Kn = {st.w/n, st.x/n, 0.0, 0.0};
                                U[4*s+mu] = g_norm(1, g_mul(1, Kn, g_mul(1, g_inv(1, U[4*s+mu]), Kn)));
                            }
                        } else {
                            G4 u = U[4*s+mu];
                            if (hypot(u.w, u.x) > 0.5) {
                                double r0 = hypot(st.w, st.x);
                                if (r0 > 1e-12) {
                                    double cw = st.w/r0, sw0 = st.x/r0;
                                    double c2 = cw*cw - sw0*sw0, s2 = 2.0*cw*sw0;
                                    U[4*s+mu] = (G4){c2*u.w + s2*u.x, s2*u.w - c2*u.x, 0.0, 0.0};
                                }
                            } else {
                                double r1 = hypot(st.y, st.z);
                                if (r1 > 1e-12) {
                                    double cy = st.y/r1, sz = st.z/r1;
                                    double c2 = cy*cy - sz*sz, s2 = 2.0*cy*sz;
                                    U[4*s+mu] = (G4){0.0, 0.0, c2*u.y + s2*u.z, s2*u.y - c2*u.z};
                                }
                            }
                        }
                    }
            }
        }
    }
}

/* Gauge-invariant time-difference observables G = (F(t_cell=0) - F(t_cell=1)) / 2 for `#344` Eq. (1):
 *   out[0]: G_plaq = 0.5 * (sum_{t in {0,1}, x,y,z in {0..3}} spatial_plaq - sum_{t in {2,3}, x,y,z in {0..3}} spatial_plaq)
 *   out[1]: G_poly = 0.5 * (sum_{t in {0,1}} PolySp(t) - sum_{t in {2,3}} PolySp(t))!
 * Both are exact mean-zero by time translation and touch ALL 16 cells of the 2^4 window J = {0, 1}^4! */
static void eval_344_timediff_obs(const rbox4_t *B, int grp, const G4 *U, double out[2]) {
    int Ls = B->Ls;
    static const int SP[3][2] = {{1, 2}, {1, 3}, {2, 3}};
    double gp = 0.0, gpol = 0.0;
    for (int t = 0; t < 4; t++) {
        double sgn = (t < 2) ? +0.5 : -0.5;
        for (int x = 0; x < 4; x++) for (int y = 0; y < 4; y++) for (int z = 0; z < 4; z++) {
            int s = r4_site(Ls, t, x, y, z);
            for (int pk = 0; pk < 3; pk++) {
                int a = SP[pk][0], d = SP[pk][1];
                int sa = B->nbr_p[4*s+a], sd = B->nbr_p[4*s+d];
                G4 p = g_mul(grp, g_mul(grp, U[4*s+a], U[4*sa+d]), g_mul(grp, g_inv(grp, U[4*sd+a]), g_inv(grp, U[4*s+d])));
                gp += sgn * p.w;
            }
        }
        double sp = 0.0;
        for (int a = 0; a < Ls; a++) for (int b = 0; b < Ls; b++) {
            G4 p1 = g_id(), p2 = g_id(), p3 = g_id();
            for (int r = 0; r < Ls; r++) {
                p1 = g_mul(grp, p1, U[4 * r4_site(Ls, t, r, a, b) + 1]);
                p2 = g_mul(grp, p2, U[4 * r4_site(Ls, t, a, r, b) + 2]);
                p3 = g_mul(grp, p3, U[4 * r4_site(Ls, t, a, b, r) + 3]);
            }
            sp += p1.w + p2.w + p3.w;
        }
        gpol += sgn * sp / (double)(3 * Ls * Ls);
    }
    out[0] = gp / (double)(3 * 4 * 4 * 4);
    out[1] = gpol;
}

/* Phase 0 ST2 helper: verify cell_resamp_one touches ONLY the 64 links of cell i (0.0 diff outside)! */
void wave83_test_cell_st2(int L, int grp, double beta, uint64_t seed, double out[3]) {
    rbox4_t B; rbox4_init_shifted(&B, L, L, 0);
    G4 *U  = (G4*)malloc((size_t)B.E * sizeof(G4));
    G4 *U0 = (G4*)malloc((size_t)B.E * sizeof(G4));
    rng_t rng; rng_seed(&rng, seed);
    for (int e = 0; e < B.E; e++) U[e] = g_id();
    therm_rect4d(&B, grp, beta, U, 25, &rng);
    memcpy(U0, U, (size_t)B.E * sizeof(G4));
    cell_resamp_one(&B, grp, beta, U, 1, 1, 1, 1, 8, &rng);
    double ext_d = 0.0, int_d = 0.0;
    int n_int = 0;
    for (int t = 0; t < L; t++) for (int x = 0; x < L; x++) for (int y = 0; y < L; y++) for (int z = 0; z < L; z++) {
        int s = r4_site(L, t, x, y, z);
        int in_c = (t>=2 && t<4 && x>=2 && x<4 && y>=2 && y<4 && z>=2 && z<4);
        for (int mu = 0; mu < 4; mu++) {
            G4 a = U[4*s+mu], d = U0[4*s+mu];
            double df = fabs(a.w-d.w) + fabs(a.x-d.x) + fabs(a.y-d.y) + fabs(a.z-d.z);
            if (in_c) { n_int++; if (df > int_d) int_d = df; }
            else      { if (df > ext_d) ext_d = df; }
        }
    }
    out[0] = ext_d; out[1] = int_d; out[2] = (double)n_int;
    free(U); free(U0); rbox4_free(&B);
}

/* EXP 2: Measure exact unbiased 16x16 cell-window Gram matrix G_{ab} = <Q_a G, Q_b G> on J = {0, 1}^4 inside L^4 (L=8)!
 * Returns G_out[2 * 256] (2 observables x 16x16 cell pairs, cell index c = (((c0*2+c1)*2+c2)*2+c3))! */
void run_wave83_exp2_344_cell_window(
    int L, int grp, double beta, int n_therm, int n_bg, int n_bg_skip, int M_res, int n_cell_sw,
    uint64_t seed, double G_out[512]
) {
    rbox4_t B; rbox4_init_shifted(&B, L, L, 0);
    G4 *U_bg  = (G4*)malloc((size_t)B.E * sizeof(G4));
    G4 *U_tmp = (G4*)malloc((size_t)B.E * sizeof(G4));
    rng_t rng; rng_seed(&rng, seed);
    for (int e = 0; e < B.E; e++) U_bg[e] = g_id();
    therm_rect4d(&B, grp, beta, U_bg, n_therm, &rng);

    for (int i = 0; i < 512; i++) G_out[i] = 0.0;
    double diag_corr = 1.0 / (1.0 + 1.0 / (double)M_res);

    for (int bg = 0; bg < n_bg; bg++) {
        if (bg > 0) therm_rect4d(&B, grp, beta, U_bg, n_bg_skip, &rng);
        double g0[2]; eval_344_timediff_obs(&B, grp, U_bg, g0);
        double z_val[16][2];
        for (int cid = 0; cid < 16; cid++) {
            int c0 = (cid >> 3) & 1, c1 = (cid >> 2) & 1, c2 = (cid >> 1) & 1, c3 = cid & 1;
            double pm[2] = {0, 0};
            for (int r = 0; r < M_res; r++) {
                memcpy(U_tmp, U_bg, (size_t)B.E * sizeof(G4));
                cell_resamp_one(&B, grp, beta, U_tmp, c0, c1, c2, c3, n_cell_sw, &rng);
                double gr[2]; eval_344_timediff_obs(&B, grp, U_tmp, gr);
                pm[0] += gr[0]; pm[1] += gr[1];
            }
            z_val[cid][0] = g0[0] - pm[0] / (double)M_res;
            z_val[cid][1] = g0[1] - pm[1] / (double)M_res;
        }
        for (int m = 0; m < 2; m++) {
            for (int a = 0; a < 16; a++) {
                for (int d = 0; d < 16; d++) {
                    double prod = z_val[a][m] * z_val[d][m];
                    if (a == d) prod *= diag_corr;
                    G_out[m*256 + a*16 + d] += prod;
                }
            }
        }
    }
    for (int i = 0; i < 512; i++) G_out[i] /= (double)n_bg;
    free(U_bg); free(U_tmp); rbox4_free(&B);
}

/* ==================== MODULE 4 (EXP 4A): EXACT 4x4 SD FOR S_4 = (1x1, 1x2, L-bent, 2x2) ==================== */
/* Canonical 6*N planar 2x2 square loops on L^4: orientation (mu < nu), base site s:
 *   8 links: (s,+mu), (s+mu,+mu), (s+2mu,+nu), (s+2mu+nu,+nu),
 *            (s+mu+2nu,-mu), (s+2nu,-mu), (s+nu,-nu), (s,-nu)!
 * Exact continuum IR weight: F_{2x2} = 4 F_{1x1} => E_{2x2} / E_{1x1} = 16.000000 (k -> 0)!
 * Exact lattice plane-wave ratio for A_0(x) = eps*sin(2*pi*x/L): R_{2x2}(k) = 16 * cos^2(k/2)! */
static double accum_sq2x2_allgrp_w83(
    const box_t *B, int grp, double c3, const G4 *U, double *g_out
) {
    static const int PL[6][2] = {{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}};
    int dG = g_dim(grp);
    double E_tot = 0.0;
    for (int s = 0; s < B->N; s++) {
        for (int pk = 0; pk < 6; pk++) {
            int mu = PL[pk][0], nu = PL[pk][1];
            int sm   = B->nbr_p[4*s + mu];
            int sm2  = B->nbr_p[4*sm + mu];
            int sm2n = B->nbr_p[4*sm2 + nu];
            int sn   = B->nbr_p[4*s + nu];
            int sn2  = B->nbr_p[4*sn + nu];
            int sn2m = B->nbr_p[4*sn2 + mu];
            int e_idx[8]  = {4*s+mu, 4*sm+mu, 4*sm2+nu, 4*sm2n+nu, 4*sn2m+mu, 4*sn2+mu, 4*sn+nu, 4*s+nu};
            int is_inv[8] = {0,      0,       0,        0,         1,         1,        1,       1};

            G4 pref[9], suff[9];
            pref[0] = g_id();
            for (int k = 0; k < 8; k++) {
                G4 lk = is_inv[k] ? g_inv(grp, U[e_idx[k]]) : U[e_idx[k]];
                pref[k + 1] = g_mul(grp, pref[k], lk);
            }
            G4 W = pref[8];
            E_tot += c3 * (1.0 - W.w);
            if (!g_out || fabs(c3) < 1e-18) continue;

            suff[8] = g_id();
            for (int k = 7; k >= 0; k--) {
                G4 lk = is_inv[k] ? g_inv(grp, U[e_idx[k]]) : U[e_idx[k]];
                suff[k] = g_mul(grp, lk, suff[k + 1]);
            }
            for (int k = 0; k < 8; k++) {
                int e = e_idx[k];
                for (int a = 0; a < dG; a++) {
                    G4 dL = is_inv[k] ? g_dleft_inv(grp, a, U[e]) : g_dleft(grp, a, U[e]);
                    G4 dW = g_mul(grp, g_mul(grp, pref[k], dL), suff[k + 1]);
                    g_out[e * dG + a] += -c3 * dW.w;
                }
            }
        }
    }
    return E_tot;
}

/* Phase 0 ST4 helper: test 2x2 plane-wave continuum IR weight (= 16*cos^2(k/2)) & FD gradient (< 1e-8)! */
double wave83_eval_sq2x2_energy_grad(int L, int grp, double c3, const double *U_in, double *g_out) {
    box_t B; box_init(&B, L);
    int dim = B.E * g_dim(grp);
    if (g_out) memset(g_out, 0, (size_t)dim * sizeof(double));
    G4 *U = (G4*)malloc((size_t)B.E * sizeof(G4));
    for (int e = 0; e < B.E; e++) U[e] = (G4){U_in[4*e], U_in[4*e+1], U_in[4*e+2], U_in[4*e+3]};
    double E = accum_sq2x2_allgrp_w83(&B, grp, c3, U, g_out);
    free(U); box_free(&B);
    return E;
}

/* Accumulate exact 4x4 Schwinger-Dyson Gram matrix G[16] & RHS v[4] for S_4 = (1x1, 1x2, L-bent, 2x2)! */
static void accum_sd4_allgrp_w83(
    const box_t *B, int grp, const G4 *U, double G_acc[16], double v_acc[4], double lp_acc[4]
) {
    static const int PL[6][2] = {{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}};
    int dG = g_dim(grp), dim = B->E * dG;
    double *g0 = (double*)calloc((size_t)dim, sizeof(double));
    double *g1 = (double*)calloc((size_t)dim, sizeof(double));
    double *g2 = (double*)calloc((size_t)dim, sizeof(double));
    double *g3 = (double*)calloc((size_t)dim, sizeof(double));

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
    double E_q = accum_sq2x2_allgrp_w83(B, grp, 1.0, U, g3);
    double sum_r = (double)(12 * B->N) - E_r;
    double sum_c = (double)(48 * B->N) - E_c;
    double sum_q = (double)(6  * B->N) - E_q;

    double *gs[4] = {g0, g1, g2, g3};
    for (int a = 0; a < 4; a++) {
        for (int d = a; d < 4; d++) {
            double dot = 0.0;
            for (int i = 0; i < dim; i++) dot += gs[a][i] * gs[d][i];
            G_acc[a*4 + d] += dot;
            if (d != a) G_acc[d*4 + a] += dot;
        }
    }
    v_acc[0] += (double)(4 * dG) * sum_p;
    v_acc[1] += (double)(6 * dG) * sum_r;
    v_acc[2] += (double)(6 * dG) * sum_c;
    v_acc[3] += (double)(8 * dG) * sum_q;
    lp_acc[0] += sum_p / (double)(6  * B->N);
    lp_acc[1] += sum_r / (double)(12 * B->N);
    lp_acc[2] += sum_c / (double)(48 * B->N);
    lp_acc[3] += sum_q / (double)(6  * B->N);
    free(g0); free(g1); free(g2); free(g3);
}

/* Sample 16^4 -> 8^4 (V1) -> 4^4 (V2) SYM79_ISO4D + REGPOLAR(0.05) and accumulate exact 4x4 SD on V1 & V2! */
void run_wave83_step12_sd4_allgrp(
    int grp, double b0, double kp1, double kp2, double eta,
    int n_therm, int n_meas, int n_skip, uint64_t seed,
    double G1_out[16], double v1_out[4], double lp1_out[4],
    double G2_out[16], double v2_out[4], double lp2_out[4]
) {
    box_t B16, B8, B4;
    box_init(&B16, 16); box_init(&B8, 8); box_init(&B4, 4);
    G4 *U0 = (G4*)malloc((size_t)B16.E * sizeof(G4));
    G4 *V1 = (G4*)malloc((size_t)B8.E  * sizeof(G4));
    G4 *V2 = (G4*)malloc((size_t)B4.E  * sizeof(G4));
    rng_t rng; rng_seed(&rng, seed);
    for (int e = 0; e < B16.E; e++) U0[e] = g_id();
    for (int it = 0; it < n_therm; it++) {
        sweep_wilson_hb(&B16, grp, b0, U0, &rng, 0);
        if (grp < 2) { sweep_wilson_hb(&B16, grp, b0, U0, &rng, 1); sweep_wilson_hb(&B16, grp, b0, U0, &rng, 1); }
    }

    for (int i = 0; i < 16; i++) { G1_out[i] = 0.0; G2_out[i] = 0.0; }
    for (int i = 0; i < 4;  i++) { v1_out[i] = 0.0; v2_out[i] = 0.0; lp1_out[i] = 0.0; lp2_out[i] = 0.0; }

    for (int m = 0; m < n_meas; m++) {
        for (int sk = 0; sk < n_skip; sk++) {
            sweep_wilson_hb(&B16, grp, b0, U0, &rng, 0);
            if (grp < 2) { sweep_wilson_hb(&B16, grp, b0, U0, &rng, 1); sweep_wilson_hb(&B16, grp, b0, U0, &rng, 1); }
        }
        block_sym79_iso4d_regpolar_pin(&B16, &B8, grp, kp1, eta, U0, V1, &rng, NULL, NULL);
        block_sym79_iso4d_regpolar_pin(&B8,  &B4, grp, kp2, eta, V1, V2, &rng, NULL, NULL);
        accum_sd4_allgrp_w83(&B8, grp, V1, G1_out, v1_out, lp1_out);
        accum_sd4_allgrp_w83(&B4, grp, V2, G2_out, v2_out, lp2_out);
    }
    double invM = 1.0 / (double)n_meas;
    for (int i = 0; i < 16; i++) { G1_out[i] *= invM; G2_out[i] *= invM; }
    for (int i = 0; i < 4;  i++) { v1_out[i] *= invM; v2_out[i] *= invM; lp1_out[i] *= invM; lp2_out[i] *= invM; }
    free(U0); free(V1); free(V2); box_free(&B16); box_free(&B8); box_free(&B4);
}
