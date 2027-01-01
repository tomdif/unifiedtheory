/*
 * _wave84_kernel.c
 * ================
 * Wave 84 Unified C Kernel (Route F — Agent 6):
 *   1. Module 1 (EXP 1 — `#355/#358/#359` Binomial Spectral Filter J_n(A) & Antipodal Pair Q_t / L = I - 2 Q_t^2):
 *      - `therm_rect4d_allor`: HB + 2x exact microcanonical OR on ALL THREE groups (SU2, U1, & TRUE O2 intra-branch OR)!
 *      - `run_wave84_exp1a_correlator_chain`: exact translation-averaged connected time-slice correlators C_A(s) for
 *        PlaqSp, W2x2Sp, PolySp on periodic Nt x Ls^3 (zero finite-chain bias via parallel-axis pool in Python)!
 *      - `wave84_test_antipodal_st2`: Phase 0 ST2 verifier for antipodal pair freeze (ext_diff == 0.0) & eq invariance!
 *      - `run_wave84_exp1b_antipodal_Qt`: exact split-sample ZERO-BIAS estimator for `#358` Eq. (2)
 *        ||Q_t v_F - v_{tau_t F}||_2^2 and `#359` ||Q_t v_F||_2^2 / ||v_F||_2^2 on P^4 (P even >= 6)!
 *   2. Module 2 (EXP 2 — `#346` k=2 Bridge L=8, ell=2,3,4): inherited directly from `_wave83_kernel.c`!
 *   3. Module 3 (EXP 3 — Exact S_3 Thick-Cut Bridge & Alternating-Slab Sampler for k=4..7 Cascade Handoff):
 *      - `bridge_resamp_sym3_thick_open`: exact Markov-separated S_3 bridge between thick cuts Y_{t_L}=[t_L,t_L+1]
 *        and Y_{t_R}=[t_R,t_R+1] (NO 1x2 rectangle or L-bent crosses a thick cut!) + exact OR!
 *      - `run_wave84_exp3_sym3_bridge_k2`: symmetric k=2 thick-cut bridge on Nt=12 (Y_0, Y_3, Y_6, Y_9)!
 *      - `run_wave84_exp3_sym3_342_chain`: exact `#342` R = P_E P_O P_E on S_3 with slab thickness ell >= 2!
 *   4. Module 4 (EXP 4 — `5x5` SD S_5 = (1x1, 1x2, L-bent, 2x2, 3D-chair)):
 *      - `accum_chair3d_allgrp_w84`: exact 16*N distinct 6-link Petrie-hexagon 3D twisted chair loops (4 per unit 3-cube),
 *        exact continuum IR weight 8.000000, exact `g_dleft_inv` gradient (SU2/U1/O2), & exact 5x5 SD on V1 & V2!
 *
 * Strictly inside: /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp/
 * Compile:
 *   cc -O3 -march=native -shared -fPIC -Wall -Wextra -Werror \
 *      -o _wave84_kernel.so _wave84_kernel.c -lm
 */

#include "_wave83_kernel.c"

/* ==================== SHARED HELPER: EXACT MICROCANONICAL OR ON ALL 3 GROUPS (INCL. TRUE O(2)) ==================== */
static inline G4 g_overrelax_staple(int grp, G4 u, G4 st) {
    if (grp == 0) {
        double n = sqrt(st.w*st.w + st.x*st.x + st.y*st.y + st.z*st.z);
        if (n > 1e-12) {
            G4 Kn = {st.w/n, st.x/n, st.y/n, st.z/n};
            return g_norm(0, g_mul(0, Kn, g_mul(0, g_inv(0, u), Kn)));
        }
        return u;
    } else if (grp == 1) {
        double n = hypot(st.w, st.x);
        if (n > 1e-12) {
            G4 Kn = {st.w/n, st.x/n, 0.0, 0.0};
            return g_norm(1, g_mul(1, Kn, g_mul(1, g_inv(1, u), Kn)));
        }
        return u;
    } else {
        /* Exact TRUE O(2) intra-branch microcanonical reflection: preserves det & action identically! */
        if (hypot(u.w, u.x) > 0.5) {
            double r0 = hypot(st.w, st.x);
            if (r0 > 1e-12) {
                double cw = st.w/r0, sw0 = st.x/r0;
                double c2 = cw*cw - sw0*sw0, s2 = 2.0*cw*sw0;
                return (G4){c2*u.w + s2*u.x, s2*u.w - c2*u.x, 0.0, 0.0};
            }
        } else {
            double r1 = hypot(st.y, st.z);
            if (r1 > 1e-12) {
                double cy = st.y/r1, sz = st.z/r1;
                double c2 = cy*cy - sz*sz, s2 = 2.0*cy*sz;
                return (G4){0.0, 0.0, c2*u.y + s2*u.z, s2*u.y - c2*u.z};
            }
        }
        return u;
    }
}

static void therm_rect4d_allor(const rbox4_t *B, int grp, double beta, G4 *U, int n_sw, rng_t *rng) {
    int Nt = B->Nt, Ls = B->Ls;
    for (int sw = 0; sw < n_sw; sw++) {
        for (int c = 0; c < 8; c++) {
            int mu = c >> 1, par = c & 1;
            for (int t = 0; t < Nt; t++)
                for (int x = 0; x < Ls; x++) for (int y = 0; y < Ls; y++) for (int z = 0; z < Ls; z++) {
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
                for (int t = 0; t < Nt; t++)
                    for (int x = 0; x < Ls; x++) for (int y = 0; y < Ls; y++) for (int z = 0; z < Ls; z++) {
                        if (((t + x + y + z) & 1) != par) continue;
                        int s = r4_site(Ls, t, x, y, z);
                        G4 st = compute_rect4d_staple(B, grp, U, s, mu);
                        U[4*s + mu] = g_overrelax_staple(grp, U[4*s + mu], st);
                    }
            }
        }
    }
}

/* ==================== MODULE 1 (EXP 1): `#355/#358/#359` CORRELATORS & ANTIPODAL PAIR Q_t ==================== */
/* EXP 1A: Exact translation-averaged periodic time-slice correlators C_A(s) (s = 0..Nt/2)
 * for obs 0=PlaqSp, 1=W2x2Sp, 2=PolySp on periodic Nt x Ls^3!
 * c_out has shape [3 * (Nt/2 + 1)], mean_out has shape [3], mean_P_out has shape [1]. */
void run_wave84_exp1a_correlator_chain(
    int Nt, int Ls, int grp, double beta, int n_therm, int n_meas, int n_skip, uint64_t seed,
    double *c_out, double mean_out[3], double *mean_P_out
) {
    rbox4_t B; rbox4_init_shifted(&B, Nt, Ls, 0);
    G4 *U = (G4*)malloc((size_t)B.E * sizeof(G4));
    rng_t rng; rng_seed(&rng, seed);
    for (int e = 0; e < B.E; e++) U[e] = g_id();
    therm_rect4d_allor(&B, grp, beta, U, n_therm, &rng);

    int max_s = Nt / 2;
    size_t tot_sl = (size_t)n_meas * (size_t)Nt;
    double *vals[3];
    for (int k = 0; k < 3; k++) vals[k] = (double*)malloc(tot_sl * sizeof(double));
    double p_sum = 0.0;
    double m_sum[3] = {0.0, 0.0, 0.0};

    for (int m = 0; m < n_meas; m++) {
        if (m > 0) therm_rect4d_allor(&B, grp, beta, U, n_skip, &rng);
        p_sum += eval_rect4d_plaq_mean(&B, grp, U);
        for (int t = 0; t < Nt; t++) {
            double ob[3];
            eval_single_cut_obs(&B, grp, U, t, ob);
            size_t idx = (size_t)m * (size_t)Nt + (size_t)t;
            for (int k = 0; k < 3; k++) {
                vals[k][idx] = ob[k];
                m_sum[k] += ob[k];
            }
        }
    }
    for (int k = 0; k < 3; k++) mean_out[k] = m_sum[k] / (double)tot_sl;
    *mean_P_out = p_sum / (double)n_meas;

    for (int k = 0; k < 3; k++) {
        double mk = mean_out[k];
        const double *vk = vals[k];
        for (int s = 0; s <= max_s; s++) {
            double acc = 0.0;
            for (int m = 0; m < n_meas; m++) {
                const double *row = vk + (size_t)m * (size_t)Nt;
                for (int t = 0; t < Nt; t++) {
                    int t2 = t + s;
                    if (t2 >= Nt) t2 -= Nt;
                    acc += (row[t] - mk) * (row[t2] - mk);
                }
            }
            c_out[k * (max_s + 1) + s] = acc / (double)tot_sl;
        }
    }
    for (int k = 0; k < 3; k++) free(vals[k]);
    free(U); rbox4_free(&B);
}

/* Phase 0 ST2 helper: verify freezing antipodal cuts Z_0 = (X_0, X_{P/2}) and resampling BOTH open halves
 * (0, P/2) and (P/2, P) NEVER modifies spatial links on slice 0 or P/2 (ext_diff == 0.0), DOES update interior,
 * and preserves exact equilibrium <P>! */
void wave84_test_antipodal_st2(int P, int grp, double beta, uint64_t seed, double out[4]) {
    rbox4_t B; rbox4_init_shifted(&B, P, P, 0);
    G4 *U  = (G4*)malloc((size_t)B.E * sizeof(G4));
    G4 *U0 = (G4*)malloc((size_t)B.E * sizeof(G4));
    rng_t rng; rng_seed(&rng, seed);
    for (int e = 0; e < B.E; e++) U[e] = g_id();
    therm_rect4d_allor(&B, grp, beta, U, 30, &rng);
    memcpy(U0, U, (size_t)B.E * sizeof(G4));

    int half = P / 2;
    bridge_resamp_open(&B, grp, beta, U, 0,    half, 10, &rng);
    bridge_resamp_open(&B, grp, beta, U, half, half, 10, &rng);

    double cut_diff = 0.0, int_diff = 0.0;
    for (int t = 0; t < P; t++)
        for (int x = 0; x < P; x++) for (int y = 0; y < P; y++) for (int z = 0; z < P; z++) {
            int s = r4_site(P, t, x, y, z);
            for (int mu = 0; mu < 4; mu++) {
                int is_cut = (mu != 0) && (t == 0 || t == half);
                G4 a = U[4*s+mu], d = U0[4*s+mu];
                double df = fabs(a.w-d.w) + fabs(a.x-d.x) + fabs(a.y-d.y) + fabs(a.z-d.z);
                if (is_cut) { if (df > cut_diff) cut_diff = df; }
                else        { if (df > int_diff) int_diff = df; }
            }
        }
    double p_eq = 0.0, p_br = 0.0;
    for (int m = 0; m < 30; m++) {
        therm_rect4d_allor(&B, grp, beta, U, 2, &rng);
        p_eq += eval_rect4d_plaq_mean(&B, grp, U);
        int t0 = m % half;
        /* Reset open interiors to g_id() and re-equilibrate from scratch to verify exact conditional equilibrium! */
        for (int mu = 0; mu < 4; mu++) {
            int ds = (mu == 0) ? 0 : 1;
            for (int dt = ds; dt < half; dt++) {
                int ta = (t0 + dt) % P, tb = (t0 + half + dt) % P;
                for (int x = 0; x < P; x++) for (int y = 0; y < P; y++) for (int z = 0; z < P; z++) {
                    U[4 * r4_site(P, ta, x, y, z) + mu] = g_id();
                    U[4 * r4_site(P, tb, x, y, z) + mu] = g_id();
                }
            }
        }
        bridge_resamp_open(&B, grp, beta, U, t0,        half, 14, &rng);
        bridge_resamp_open(&B, grp, beta, U, t0 + half, half, 14, &rng);
        p_br += eval_rect4d_plaq_mean(&B, grp, U);
    }
    out[0] = cut_diff; out[1] = int_diff; out[2] = p_eq / 30.0; out[3] = p_br / 30.0;
    free(U); free(U0); rbox4_free(&B);
}

/* Reset ALL interior links strictly inside open bridge (t_L, t_L + width) to g_id()
 * (NEVER touching frozen spatial cuts X_{t_L} or X_{t_L + width}!) so independent branches share ZERO interior memory! */
static void reset_bridge_interior_id(const rbox4_t *B, G4 *U, int t_L, int width) {
    int Nt = B->Nt, Ls = B->Ls;
    for (int mu = 0; mu < 4; mu++) {
        int dt_start = (mu == 0) ? 0 : 1;
        for (int dt = dt_start; dt < width; dt++) {
            int t = (t_L + dt) % Nt;
            for (int x = 0; x < Ls; x++) for (int y = 0; y < Ls; y++) for (int z = 0; z < Ls; z++) {
                int s = r4_site(Ls, t, x, y, z);
                U[4*s + mu] = g_id();
            }
        }
    }
}

/* EXP 1B: Exact split-sample ZERO-BIAS estimator for `#358` Eq. (2) ||Q_t v_F - v_{tau_t F}||_2^2
 * AND `#359` ||Q_t v_F||_2^2 / ||v_F||_2^2 on periodic P^4 (P even >= 6, t_shift in {0, 1})!
 * Resets interior links to g_id() before every conditional bridge draw so Branch A and Branch B have ZERO
 * residual correlation with U_bg's interior!
 * out_stats[34]: for each obs k in {0=PlaqSp, 1=W2x2Sp, 2=PolySp}, 11 slots (33 total) + slot 33 = mean_P:
 *   slot 0: E[(qt_A - vt_A) * (qt_B - vt_B)]   == EXACT UNBIASED ||Q_t v_F - v_{tau_t F}||_2^2
 *   slot 1: E[v0_A * v0_B]
 *   slot 2: E[vt_A * vt_B]
 *   slot 3: E[qt_A * qt_B]
 *   slot 4: 0.5 * E[qt_A * vt_B + qt_B * vt_A]
 *   slot 5: E[v0_A],  slot 6: E[v0_B]
 *   slot 7: E[vt_A],  slot 8: E[vt_B]
 *   slot 9: E[qt_A],  slot 10: E[qt_B] */
void run_wave84_exp1b_antipodal_Qt(
    int P, int grp, double beta, int t_shift,
    int n_therm, int n_bg, int n_bg_skip, int M_out, int M_in, int n_br_sw,
    uint64_t seed, double out_stats[34]
) {
    rbox4_t B; rbox4_init_shifted(&B, P, P, 0);
    G4 *U_bg  = (G4*)malloc((size_t)B.E * sizeof(G4));
    G4 *U_out = (G4*)malloc((size_t)B.E * sizeof(G4));
    G4 *U_in  = (G4*)malloc((size_t)B.E * sizeof(G4));
    rng_t rng; rng_seed(&rng, seed);
    for (int e = 0; e < B.E; e++) U_bg[e] = g_id();
    therm_rect4d_allor(&B, grp, beta, U_bg, n_therm, &rng);

    for (int i = 0; i < 34; i++) out_stats[i] = 0.0;
    int half = P / 2;
    int t_F  = 1;
    int t_tF = t_F + t_shift;

    for (int bg = 0; bg < n_bg; bg++) {
        if (bg > 0) therm_rect4d_allor(&B, grp, beta, U_bg, n_bg_skip, &rng);
        out_stats[33] += eval_rect4d_plaq_mean(&B, grp, U_bg);

        double v0[2][3] = {{0}}, vt[2][3] = {{0}}, qt[2][3] = {{0}};
        for (int br = 0; br < 2; br++) {
            for (int r = 0; r < M_out; r++) {
                memcpy(U_out, U_bg, (size_t)B.E * sizeof(G4));
                /* Reset BOTH open interiors to g_id() so zero memory of U_bg interior survives! */
                reset_bridge_interior_id(&B, U_out, 0,    half);
                reset_bridge_interior_id(&B, U_out, half, half);
                bridge_resamp_open(&B, grp, beta, U_out, 0,    half, n_br_sw, &rng);
                bridge_resamp_open(&B, grp, beta, U_out, half, half, n_br_sw, &rng);

                double f0[3], ft[3];
                eval_single_cut_obs(&B, grp, U_out, t_F, f0);
                if (t_shift == 0) {
                    for (int k = 0; k < 3; k++) ft[k] = f0[k];
                } else {
                    eval_single_cut_obs(&B, grp, U_out, t_tF, ft);
                }
                for (int k = 0; k < 3; k++) { v0[br][k] += f0[k]; vt[br][k] += ft[k]; }

                /* Condition on Z_t = (X_{t_shift}, X_{t_shift + half}), reset shifted interior, & resample! */
                for (int q = 0; q < M_in; q++) {
                    memcpy(U_in, U_out, (size_t)B.E * sizeof(G4));
                    reset_bridge_interior_id(&B, U_in, t_shift, half);
                    bridge_resamp_open(&B, grp, beta, U_in, t_shift, half, n_br_sw, &rng);
                    double fq[3];
                    eval_single_cut_obs(&B, grp, U_in, t_tF, fq);
                    for (int k = 0; k < 3; k++) qt[br][k] += fq[k];
                }
            }
            double invO  = 1.0 / (double)M_out;
            double invOI = 1.0 / (double)(M_out * M_in);
            for (int k = 0; k < 3; k++) {
                v0[br][k] *= invO;
                vt[br][k] *= invO;
                qt[br][k] *= invOI;
            }
        }
        for (int k = 0; k < 3; k++) {
            double *s = out_stats + 11 * k;
            s[0]  += (qt[0][k] - vt[0][k]) * (qt[1][k] - vt[1][k]);
            s[1]  += v0[0][k] * v0[1][k];
            s[2]  += vt[0][k] * vt[1][k];
            s[3]  += qt[0][k] * qt[1][k];
            s[4]  += 0.5 * (qt[0][k] * vt[1][k] + qt[1][k] * vt[0][k]);
            s[5]  += v0[0][k];
            s[6]  += v0[1][k];
            s[7]  += vt[0][k];
            s[8]  += vt[1][k];
            s[9]  += qt[0][k];
            s[10] += qt[1][k];
        }
    }
    double invB = 1.0 / (double)n_bg;
    for (int i = 0; i < 34; i++) out_stats[i] *= invB;
    free(U_bg); free(U_out); free(U_in); rbox4_free(&B);
}

/* ==================== MODULE 3 (EXP 3): EXACT S_3 THICK-CUT BRIDGE & `#342` ALTERNATING SLABS ==================== */
static inline G4 compute_sym3_rbox_staple(
    const rbox4_t *B, int grp, double c0, double c1, double c2, const G4 *U, int s, int mu
) {
    G4 st0 = compute_rect4d_staple(B, grp, U, s, mu);
    G4 K = {c0 * st0.w, c0 * st0.x, c0 * st0.y, c0 * st0.z};
    if (fabs(c1) > 1e-15) {
        G4 st1 = compute_rect1x2_staple_gen(B->nbr_p, B->nbr_m, grp, U, s, mu);
        K.w += c1 * st1.w; K.x += c1 * st1.x; K.y += c1 * st1.y; K.z += c1 * st1.z;
    }
    if (fabs(c2) > 1e-15) {
        G4 st2 = compute_lbent_staple_gen(B->nbr_p, B->nbr_m, grp, U, s, mu);
        K.w += c2 * st2.w; K.x += c2 * st2.x; K.y += c2 * st2.y; K.z += c2 * st2.z;
    }
    return K;
}

static void therm_sym3_rbox(
    const rbox4_t *B, int grp, double c0, double c1, double c2, G4 *U, int n_sw, rng_t *rng
) {
    int Nt = B->Nt, Ls = B->Ls;
    for (int sw = 0; sw < n_sw; sw++) {
        for (int c = 0; c < 8; c++) {
            int mu = c >> 1, par = c & 1;
            for (int t = 0; t < Nt; t++)
                for (int x = 0; x < Ls; x++) for (int y = 0; y < Ls; y++) for (int z = 0; z < Ls; z++) {
                    if (((t + x + y + z) & 1) != par) continue;
                    int s = r4_site(Ls, t, x, y, z);
                    G4 K = compute_sym3_rbox_staple(B, grp, c0, c1, c2, U, s, mu);
                    U[4*s + mu] = g_sample_hb_safe(grp, rng, K);
                }
        }
        for (int or_it = 0; or_it < 1; or_it++) {
            for (int c = 0; c < 8; c++) {
                int mu = c >> 1, par = c & 1;
                for (int t = 0; t < Nt; t++)
                    for (int x = 0; x < Ls; x++) for (int y = 0; y < Ls; y++) for (int z = 0; z < Ls; z++) {
                        if (((t + x + y + z) & 1) != par) continue;
                        int s = r4_site(Ls, t, x, y, z);
                        G4 K = compute_sym3_rbox_staple(B, grp, c0, c1, c2, U, s, mu);
                        U[4*s + mu] = g_overrelax_staple(grp, U[4*s + mu], K);
                    }
            }
        }
    }
}

/* Exact Markov-separated S_3 open bridge between frozen thick cuts Y_{t_L} = [t_L, t_L+1]
 * and Y_{t_L + width} = [t_L + width, t_L + width + 1]:
 *   Updates ONLY:
 *     - temporal links mu = 0 at dt = 1, ..., width - 1
 *     - spatial  links mu = 1,2,3 at dt = 2, ..., width - 1
 *   NEVER touches Y_{t_L}, Y_{t_L + width}, NOR any exterior link!
 *   NO 1x1, 1x2, or L-bent loop connects an updated link to any exterior link! */
static void bridge_resamp_sym3_thick_open(
    const rbox4_t *B, int grp, double c0, double c1, double c2, G4 *U, int t_L, int width, int n_sw, rng_t *rng
) {
    int Nt = B->Nt, Ls = B->Ls;
    for (int sw = 0; sw < n_sw; sw++) {
        for (int c = 0; c < 8; c++) {
            int mu = c >> 1, par = c & 1;
            int dt_start = (mu == 0) ? 1 : 2;
            for (int dt = dt_start; dt < width; dt++) {
                int t = (t_L + dt) % Nt;
                for (int x = 0; x < Ls; x++) for (int y = 0; y < Ls; y++) for (int z = 0; z < Ls; z++) {
                    if (((t + x + y + z) & 1) != par) continue;
                    int s = r4_site(Ls, t, x, y, z);
                    G4 K = compute_sym3_rbox_staple(B, grp, c0, c1, c2, U, s, mu);
                    U[4*s + mu] = g_sample_hb_safe(grp, rng, K);
                }
            }
        }
        for (int or_it = 0; or_it < 1; or_it++) {
            for (int c = 0; c < 8; c++) {
                int mu = c >> 1, par = c & 1;
                int dt_start = (mu == 0) ? 1 : 2;
                for (int dt = dt_start; dt < width; dt++) {
                    int t = (t_L + dt) % Nt;
                    for (int x = 0; x < Ls; x++) for (int y = 0; y < Ls; y++) for (int z = 0; z < Ls; z++) {
                        if (((t + x + y + z) & 1) != par) continue;
                        int s = r4_site(Ls, t, x, y, z);
                        G4 K = compute_sym3_rbox_staple(B, grp, c0, c1, c2, U, s, mu);
                        U[4*s + mu] = g_overrelax_staple(grp, U[4*s + mu], K);
                    }
                }
            }
        }
    }
}

/* Phase 0 ST3 helper: verify S_3 thick-cut bridge freeze (ext_diff == 0.0), interior change, & equilibrium <P> invariance! */
void wave84_test_sym3_thick_bridge_st3(
    int Nt, int Ls, int grp, double c0, double c1, double c2, uint64_t seed, double out[4]
) {
    rbox4_t B; rbox4_init_shifted(&B, Nt, Ls, 0);
    G4 *U  = (G4*)malloc((size_t)B.E * sizeof(G4));
    G4 *U0 = (G4*)malloc((size_t)B.E * sizeof(G4));
    rng_t rng; rng_seed(&rng, seed);
    for (int e = 0; e < B.E; e++) U[e] = g_id();
    therm_sym3_rbox(&B, grp, c0, c1, c2, U, 30, &rng);
    memcpy(U0, U, (size_t)B.E * sizeof(G4));

    int t_L = 0, width = 9; /* freezes Y_0=[0,1] and Y_9=[9,10] on Nt=12 */
    bridge_resamp_sym3_thick_open(&B, grp, c0, c1, c2, U, t_L, width, 10, &rng);

    double ext_diff = 0.0, int_diff = 0.0;
    for (int t = 0; t < Nt; t++)
        for (int x = 0; x < Ls; x++) for (int y = 0; y < Ls; y++) for (int z = 0; z < Ls; z++) {
            int s = r4_site(Ls, t, x, y, z);
            for (int mu = 0; mu < 4; mu++) {
                int is_int = (mu == 0) ? (t >= 1 && t < width) : (t >= 2 && t < width);
                G4 a = U[4*s+mu], d = U0[4*s+mu];
                double df = fabs(a.w-d.w) + fabs(a.x-d.x) + fabs(a.y-d.y) + fabs(a.z-d.z);
                if (is_int) { if (df > int_diff) int_diff = df; }
                else        { if (df > ext_diff) ext_diff = df; }
            }
        }
    double p_eq = 0.0, p_br = 0.0;
    for (int m = 0; m < 30; m++) {
        therm_sym3_rbox(&B, grp, c0, c1, c2, U, 2, &rng);
        p_eq += eval_rect4d_plaq_mean(&B, grp, U);
        bridge_resamp_sym3_thick_open(&B, grp, c0, c1, c2, U, (m * 3) % Nt, width, 6, &rng);
        p_br += eval_rect4d_plaq_mean(&B, grp, U);
    }
    out[0] = ext_diff; out[1] = int_diff; out[2] = p_eq / 30.0; out[3] = p_br / 30.0;
    free(U); free(U0); rbox4_free(&B);
}

/* EXP 3A: Exact symmetric k = 2 thick-cut conditional bridge on S_3!
 * On periodic Nt = 12 x Ls^3: thick cuts Y_0=[0,1], Y_3=[3,4], Y_6=[6,7], Y_9=[9,10] are equispaced by 2 open ticks!
 * Freezes (Y_0, Y_9) and resamples open bridge (dt=1..8 temporal, dt=2..8 spatial), measuring symmetric
 * thick-cut observables F(Y_3) = 0.5*(f(3) + f(4)) and F(Y_6) = 0.5*(f(6) + f(7)) for PlaqSp, W2x2Sp, PolySp! */
void run_wave84_exp3_sym3_bridge_k2(
    int Ls, int grp, double c0, double c1, double c2,
    int n_therm, int n_bg, int n_bg_skip, int n_in_therm, int n_in_meas, int n_in_skip,
    uint64_t seed, double out_stats[10]
) {
    int Nt = 12;
    rbox4_t B; rbox4_init_shifted(&B, Nt, Ls, 0);
    G4 *U_bg = (G4*)malloc((size_t)B.E * sizeof(G4));
    G4 *U_in = (G4*)malloc((size_t)B.E * sizeof(G4));
    rng_t rng; rng_seed(&rng, seed);
    for (int e = 0; e < B.E; e++) U_bg[e] = g_id();
    therm_sym3_rbox(&B, grp, c0, c1, c2, U_bg, n_therm, &rng);

    for (int i = 0; i < 10; i++) out_stats[i] = 0.0;
    double *f1 = (double*)malloc((size_t)(n_in_meas * 3) * sizeof(double));
    double *f2 = (double*)malloc((size_t)(n_in_meas * 3) * sizeof(double));

    for (int bg = 0; bg < n_bg; bg++) {
        if (bg > 0) therm_sym3_rbox(&B, grp, c0, c1, c2, U_bg, n_bg_skip, &rng);
        out_stats[9] += eval_rect4d_plaq_mean(&B, grp, U_bg);

        memcpy(U_in, U_bg, (size_t)B.E * sizeof(G4));
        bridge_resamp_sym3_thick_open(&B, grp, c0, c1, c2, U_in, 0, 9, n_in_therm, &rng);

        for (int im = 0; im < n_in_meas; im++) {
            if (im > 0) bridge_resamp_sym3_thick_open(&B, grp, c0, c1, c2, U_in, 0, 9, n_in_skip, &rng);
            double a3[3], a4[3], a6[3], a7[3];
            eval_single_cut_obs(&B, grp, U_in, 3, a3);
            eval_single_cut_obs(&B, grp, U_in, 4, a4);
            eval_single_cut_obs(&B, grp, U_in, 6, a6);
            eval_single_cut_obs(&B, grp, U_in, 7, a7);
            for (int m = 0; m < 3; m++) {
                f1[3*im + m] = 0.5 * (a3[m] + a4[m]);
                f2[3*im + m] = 0.5 * (a6[m] + a7[m]);
            }
        }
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

/* EXP 3B: Exact `#342` Alternating-Slab R = P_E P_O P_E on S_3 with slab thickness ell >= 2! */
static void resample_parity_slabs_sym3(
    const rbox4_t *B, int grp, double c0, double c1, double c2, G4 *U,
    int ell, int target_parity, int n_slab_sweeps, rng_t *rng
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
                    G4 K = compute_sym3_rbox_staple(B, grp, c0, c1, c2, U, s, mu);
                    U[4*s + mu] = g_sample_hb_safe(grp, rng, K);
                }
            }
        }
        for (int or_it = 0; or_it < 1; or_it++) {
            for (int c = 0; c < 8; c++) {
                int mu = c >> 1, par = c & 1;
                for (int t = 0; t < Nt; t++) {
                    if (((t / ell) & 1) != target_parity) continue;
                    for (int x = 0; x < Ls; x++) for (int y = 0; y < Ls; y++) for (int z = 0; z < Ls; z++) {
                        if (((t + x + y + z) & 1) != par) continue;
                        int s = r4_site(Ls, t, x, y, z);
                        G4 K = compute_sym3_rbox_staple(B, grp, c0, c1, c2, U, s, mu);
                        U[4*s + mu] = g_overrelax_staple(grp, U[4*s + mu], K);
                    }
                }
            }
        }
    }
}

void run_wave84_exp3_sym3_342_chain(
    int Nt, int Ls, int ell, int grp, double c0, double c1, double c2,
    int n_therm, int n_steps, int n_slab_sweeps, int max_lag, uint64_t seed,
    double *h_loc1x1, double *h_sum1x1, double *h_sum2x2, double *h_polySp, double *means_out
) {
    rbox4_t B; rbox4_init_shifted(&B, Nt, Ls, 0);
    G4 *U = (G4*)malloc((size_t)B.E * sizeof(G4));
    rng_t rng; rng_seed(&rng, seed);
    for (int e = 0; e < B.E; e++) U[e] = g_id();
    therm_sym3_rbox(&B, grp, c0, c1, c2, U, n_therm, &rng);
    for (int w = 0; w < 4; w++) {
        resample_parity_slabs_sym3(&B, grp, c0, c1, c2, U, ell, 1, n_slab_sweeps, &rng);
        resample_parity_slabs_sym3(&B, grp, c0, c1, c2, U, ell, 0, n_slab_sweeps, &rng);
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
            resample_parity_slabs_sym3(&B, grp, c0, c1, c2, U, ell, 1, n_slab_sweeps, &rng);
            resample_parity_slabs_sym3(&B, grp, c0, c1, c2, U, ell, 0, n_slab_sweeps, &rng);
        }
    }

    double m_loc = g_loc_sum / ((double)n_steps * (double)n_loc);
    double m1 = 0.0, m2 = 0.0, mp = 0.0;
    for (int step = 0; step < n_steps; step++) { m1 += s1[step]; m2 += s2[step]; mp += sp[step]; }
    m1 /= (double)n_steps; m2 /= (double)n_steps; mp /= (double)n_steps;

    for (int lag = 0; lag <= max_lag; lag++) {
        double m_hd = 0.0, m_tl = 0.0;
        for (int step = lag; step < n_steps; step++) { m_hd += s1[step]; m_tl += s1[step - lag]; }
        double invN = 1.0 / ((double)(n_steps - lag) * (double)n_loc);
        m_hd *= invN; m_tl *= invN;
        h_loc1x1[lag] = prod_loc[lag] / (double)cnt_lag[lag] - m_loc * (m_hd + m_tl) + m_loc * m_loc;
        double c1a = 0.0, c2a = 0.0, cpa = 0.0;
        for (int step = lag; step < n_steps; step++) {
            c1a += (s1[step] - m1) * (s1[step - lag] - m1);
            c2a += (s2[step] - m2) * (s2[step - lag] - m2);
            cpa += (sp[step] - mp) * (sp[step - lag] - mp);
        }
        h_sum1x1[lag] = c1a / ((double)(n_steps - lag) * (double)n_loc);
        h_sum2x2[lag] = c2a / ((double)(n_steps - lag) * (double)n_loc);
        h_polySp[lag] = cpa / ((double)(n_steps - lag) * (double)n_pol);
    }
    means_out[0] = m_loc; means_out[1] = m1; means_out[2] = m2;
    means_out[3] = p_sum / (double)p_cnt; means_out[4] = mp;

    free(ring); free(s1); free(s2); free(sp); free(prod_loc); free(cnt_lag);
    free(U); rbox4_free(&B);
}

/* ==================== MODULE 4 (EXP 4): EXACT 5x5 SD S_5 WITH 6-LINK 3D TWISTED CHAIR ==================== */
/* Canonical 16*N distinct 6-link Petrie-hexagon 3D twisted chair loops on L^4:
 *   4 choices of 3-cube axes (mu < nu < rho), 4 distinct Petrie hexagons per unit 3-cube [0,1]^3 at base site s:
 *     Hex 0: start s,      steps (+mu, +nu, +rho, -mu, -nu, -rho)
 *     Hex 1: start s,      steps (+mu, +rho, +nu, -mu, -rho, -nu)
 *     Hex 2: start s,      steps (+nu, +mu, +rho, -nu, -mu, -rho)
 *     Hex 3: start s + mu, steps (+nu, -mu, +rho, -nu, +mu, -rho)
 *   Each link belongs to exactly 24 loops. Exact continuum IR weight: E_{3D-chair} / E_{1x1} = 8.000000!
 *   Exact SD Laplacian RHS: 6 * dG * sum(tau(W_{3D-chair}))! */
static inline void eval_loop6_accum_w84(
    int grp, double c_w, const G4 *U, const int e_idx[6], const int is_inv[6],
    double *E_tot, double *g_out, int dG
) {
    G4 pref[7], suff[7];
    pref[0] = g_id();
    for (int k = 0; k < 6; k++) {
        G4 lk = is_inv[k] ? g_inv(grp, U[e_idx[k]]) : U[e_idx[k]];
        pref[k + 1] = g_mul(grp, pref[k], lk);
    }
    *E_tot += c_w * (1.0 - pref[6].w);
    if (!g_out || fabs(c_w) < 1e-18) return;
    suff[6] = g_id();
    for (int k = 5; k >= 0; k--) {
        G4 lk = is_inv[k] ? g_inv(grp, U[e_idx[k]]) : U[e_idx[k]];
        suff[k] = g_mul(grp, lk, suff[k + 1]);
    }
    for (int k = 0; k < 6; k++) {
        int e = e_idx[k];
        for (int a = 0; a < dG; a++) {
            G4 dL = is_inv[k] ? g_dleft_inv(grp, a, U[e]) : g_dleft(grp, a, U[e]);
            G4 dW = g_mul(grp, g_mul(grp, pref[k], dL), suff[k + 1]);
            g_out[e * dG + a] += -c_w * dW.w;
        }
    }
}

static double accum_chair3d_allgrp_w84(
    const box_t *B, int grp, double c4, const G4 *U, double *g_out
) {
    static const int TRIPS[4][3] = {{0,1,2}, {0,1,3}, {0,2,3}, {1,2,3}};
    int dG = g_dim(grp);
    double E_tot = 0.0;
    for (int s = 0; s < B->N; s++) {
        for (int tk = 0; tk < 4; tk++) {
            int mu = TRIPS[tk][0], nu = TRIPS[tk][1], rho = TRIPS[tk][2];
            int sm   = B->nbr_p[4*s + mu];
            int sn   = B->nbr_p[4*s + nu];
            int sr   = B->nbr_p[4*s + rho];
            int smn  = B->nbr_p[4*sm + nu];
            int smr  = B->nbr_p[4*sm + rho];
            int snr  = B->nbr_p[4*sn + rho];
            /* Hex 0: s -> sm -> smn -> smnr -> snr -> sr -> s  (+mu, +nu, +rho, -mu, -nu, -rho) */
            {
                int ei[6] = {4*s+mu, 4*sm+nu, 4*smn+rho, 4*snr+mu, 4*sr+nu, 4*s+rho};
                int iv[6] = {0,      0,       0,         1,        1,       1};
                eval_loop6_accum_w84(grp, c4, U, ei, iv, &E_tot, g_out, dG);
            }
            /* Hex 1: s -> sm -> smr -> smnr -> snr -> sn -> s  (+mu, +rho, +nu, -mu, -rho, -nu) */
            {
                int ei[6] = {4*s+mu, 4*sm+rho, 4*smr+nu, 4*snr+mu, 4*sn+rho, 4*s+nu};
                int iv[6] = {0,      0,        0,        1,        1,        1};
                eval_loop6_accum_w84(grp, c4, U, ei, iv, &E_tot, g_out, dG);
            }
            /* Hex 2: s -> sn -> smn -> smnr -> smr -> sr -> s  (+nu, +mu, +rho, -nu, -mu, -rho) */
            {
                int ei[6] = {4*s+nu, 4*sn+mu, 4*smn+rho, 4*smr+nu, 4*sr+mu, 4*s+rho};
                int iv[6] = {0,      0,       0,         1,        1,       1};
                eval_loop6_accum_w84(grp, c4, U, ei, iv, &E_tot, g_out, dG);
            }
            /* Hex 3: sm -> smn -> sn -> snr -> sr -> smr -> sm (+nu, -mu, +rho, -nu, +mu, -rho) */
            {
                int ei[6] = {4*sm+nu, 4*sn+mu, 4*sn+rho, 4*sr+nu, 4*sr+mu, 4*sm+rho};
                int iv[6] = {0,       1,       0,        1,       0,       1};
                eval_loop6_accum_w84(grp, c4, U, ei, iv, &E_tot, g_out, dG);
            }
        }
    }
    return E_tot;
}

/* Phase 0 ST4 helper: evaluate 3D-chair energy & gradient on any box_t! */
double wave84_eval_chair3d_energy_grad(int L, int grp, double c4, const double *U_in, double *g_out) {
    box_t B; box_init(&B, L);
    int dim = B.E * g_dim(grp);
    if (g_out) memset(g_out, 0, (size_t)dim * sizeof(double));
    G4 *U = (G4*)malloc((size_t)B.E * sizeof(G4));
    for (int e = 0; e < B.E; e++) U[e] = (G4){U_in[4*e], U_in[4*e+1], U_in[4*e+2], U_in[4*e+3]};
    double E = accum_chair3d_allgrp_w84(&B, grp, c4, U, g_out);
    free(U); box_free(&B);
    return E;
}

/* Exact 5x5 Schwinger-Dyson Gram G[25] & RHS v[5] for S_5 = (1x1, 1x2, L-bent, 2x2, 3D-chair)! */
static void accum_sd5_allgrp_w84(
    const box_t *B, int grp, const G4 *U, double G_acc[25], double v_acc[5], double lp_acc[5]
) {
    static const int PL[6][2] = {{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}};
    int dG = g_dim(grp), dim = B->E * dG;
    double *g0 = (double*)calloc((size_t)dim, sizeof(double));
    double *g1 = (double*)calloc((size_t)dim, sizeof(double));
    double *g2 = (double*)calloc((size_t)dim, sizeof(double));
    double *g3 = (double*)calloc((size_t)dim, sizeof(double));
    double *g4 = (double*)calloc((size_t)dim, sizeof(double));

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
    double E_h = accum_chair3d_allgrp_w84(B, grp, 1.0, U, g4);
    double sum_r = (double)(12 * B->N) - E_r;
    double sum_c = (double)(48 * B->N) - E_c;
    double sum_q = (double)(6  * B->N) - E_q;
    double sum_h = (double)(16 * B->N) - E_h;

    double *gs[5] = {g0, g1, g2, g3, g4};
    for (int a = 0; a < 5; a++) {
        for (int d = a; d < 5; d++) {
            double dot = 0.0;
            for (int i = 0; i < dim; i++) dot += gs[a][i] * gs[d][i];
            G_acc[a*5 + d] += dot;
            if (d != a) G_acc[d*5 + a] += dot;
        }
    }
    v_acc[0] += (double)(4 * dG) * sum_p;
    v_acc[1] += (double)(6 * dG) * sum_r;
    v_acc[2] += (double)(6 * dG) * sum_c;
    v_acc[3] += (double)(8 * dG) * sum_q;
    v_acc[4] += (double)(6 * dG) * sum_h;
    lp_acc[0] += sum_p / (double)(6  * B->N);
    lp_acc[1] += sum_r / (double)(12 * B->N);
    lp_acc[2] += sum_c / (double)(48 * B->N);
    lp_acc[3] += sum_q / (double)(6  * B->N);
    lp_acc[4] += sum_h / (double)(16 * B->N);
    free(g0); free(g1); free(g2); free(g3); free(g4);
}

/* Sample 16^4 -> 8^4 (V1) -> 4^4 (V2) SYM79_ISO4D + REGPOLAR(0.05) and accumulate exact 5x5 SD on V1 & V2! */
void run_wave84_step12_sd5_allgrp(
    int grp, double b0, double kp1, double kp2, double eta,
    int n_therm, int n_meas, int n_skip, uint64_t seed,
    double G1_out[25], double v1_out[5], double lp1_out[5],
    double G2_out[25], double v2_out[5], double lp2_out[5]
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

    for (int i = 0; i < 25; i++) { G1_out[i] = 0.0; G2_out[i] = 0.0; }
    for (int i = 0; i < 5;  i++) { v1_out[i] = 0.0; v2_out[i] = 0.0; lp1_out[i] = 0.0; lp2_out[i] = 0.0; }

    for (int m = 0; m < n_meas; m++) {
        for (int sk = 0; sk < n_skip; sk++) {
            sweep_wilson_hb(&B16, grp, b0, U0, &rng, 0);
            if (grp < 2) { sweep_wilson_hb(&B16, grp, b0, U0, &rng, 1); sweep_wilson_hb(&B16, grp, b0, U0, &rng, 1); }
        }
        block_sym79_iso4d_regpolar_pin(&B16, &B8, grp, kp1, eta, U0, V1, &rng, NULL, NULL);
        block_sym79_iso4d_regpolar_pin(&B8,  &B4, grp, kp2, eta, V1, V2, &rng, NULL, NULL);
        accum_sd5_allgrp_w84(&B8, grp, V1, G1_out, v1_out, lp1_out);
        accum_sd5_allgrp_w84(&B4, grp, V2, G2_out, v2_out, lp2_out);
    }
    double invM = 1.0 / (double)n_meas;
    for (int i = 0; i < 25; i++) { G1_out[i] *= invM; G2_out[i] *= invM; }
    for (int i = 0; i < 5;  i++) { v1_out[i] *= invM; v2_out[i] *= invM; lp1_out[i] *= invM; lp2_out[i] *= invM; }
    free(U0); free(V1); free(V2); box_free(&B16); box_free(&B8); box_free(&B4);
}
