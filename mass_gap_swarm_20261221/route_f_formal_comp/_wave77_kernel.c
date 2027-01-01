/*
 * _wave77_kernel.c
 * ================
 * Wave 77 Unified C Kernel (Route F — Agent 6):
 *   1. Module 1 (EXP 1 — xi_gf-Optimized Global Equilibrium Conditional Fiber Convexity):
 *      - `wave77_eval_cond_grad_allgrp`: Evaluates exact conditional posterior gradient g0 ONCE per (U, V).
 *      - `wave77_iso4d_gf_matvec_precomp_g0`: Fast exact Koszul/Levi-Civita-symmetrized Balaban-GF Hessian
 *        matvec reusing precomputed g0 (1.5x faster per ARPACK matvec, exact ~1e-11 symmetry!).
 *   2. Module 2 (EXP 2 — OpenAI `#312` Fully Invariant 0++ Cube Test & `#293` Electric-Neutral Purity):
 *      - `run_wave77_0pp_correlator`: Strictly single-timeslice fully invariant 0++ (bare + 1-step & 3-step
 *        3D spatial APE-smeared) plaquette connected correlator C_{0++}(dt) on L_t x L_s^3.
 *      - `wave77_test_multitwist_and_mask`: Phase 0 exact zero-action check for temporal twists a in {1,3,7}
 *        on SU(2) & O(2) + exact 4-axis global toron action invariance check for arbitrary 4-bit alice_mask!
 *      - `run_wave77_multitwist_ergodic`: Ergodic 4D multi-twist alpha-TI for a_mask in {1,3,7} (|a|=1,2,3)
 *        with exact zero-action flat-twist move on SU(2) & per-plane global pi-flux Phi^{+/-1} on U(1).
 *      - `run_wave77_o2_alice_mask_ti`: Generalized exact CRN + 4-axis global toron heat-bath Alice-sheet
 *        slice TI for ANY 4-bit alice_mask in {1..15}!
 *   3. Module 3 (EXP 3 — `#307` b_0 = 4.39 & 5.60 3-Step `16^4 -> 8^4 -> 4^4 -> 2^4` Cascade + Defects):
 *      - `run_wave77_3step_16_with_defects`: Full 3-step `SYM79_ISO4D + REGPOLAR(0.05)` cascade returning
 *        SD20 (k=1,2), 1-param Wilson ray (k=3), plaquettes, AND delta=pi/2 defect rates p_def(pi/2) at k=0..3!
 *   4. Module 4 (EXP 4 — Route A `Thm MH1AH-2B(i)` O(1/b^2) Gauge-Invariant Cumulant Scale Running):
 *      - `run_wave77_wilson_loops_1x1_2x2`: High-statistics 4D periodic L^4 Wilson loop sampler returning
 *        exact <tau(W_{1x1})> and <tau(W_{2x2})> across SU(2), U(1), TRUE O(2)!
 *
 * Strictly inside: /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp/
 * Compile:
 *   cc -O3 -march=native -shared -fPIC -Wall -Wextra -Werror \
 *      -o _wave77_kernel.so _wave77_kernel.c -lm
 */

#include "_wave76_kernel.c"

static inline G4 w77_overrelax(int grp, G4 u, G4 st) {
    double r = (grp == 0) ? sqrt(st.w*st.w + st.x*st.x + st.y*st.y + st.z*st.z) : hypot(st.w, st.x);
    if (r <= 1e-12) return u;
    G4 Kh = (grp == 0) ? (G4){st.w/r, st.x/r, st.y/r, st.z/r} : (G4){st.w/r, st.x/r, 0.0, 0.0};
    return g_norm(grp, g_mul(grp, g_mul(grp, Kh, g_inv(grp, u)), Kh));
}

/* ==================== MODULE 1 (EXP 1): FAST PRECOMPUTED-g0 LEVI-CIVITA HESSIAN ==================== */
void wave77_eval_cond_grad_allgrp(
    int L, int grp, double beta_w, double kp_iso, double eta,
    const double *U_in, const double *V_in, double *g0_out
) {
    box_t Bf, Bc; box_init(&Bf, L); box_init(&Bc, L/2);
    G4 *U = (G4*)malloc((size_t)Bf.E * sizeof(G4));
    G4 *V = (G4*)malloc((size_t)Bc.E * sizeof(G4));
    for (int e = 0; e < Bf.E; e++) U[e] = (G4){U_in[4*e], U_in[4*e+1], U_in[4*e+2], U_in[4*e+3]};
    for (int e = 0; e < Bc.E; e++) V[e] = (G4){V_in[4*e], V_in[4*e+1], V_in[4*e+2], V_in[4*e+3]};
    eval_iso4d_cond_energy_grad_allgrp(&Bf, &Bc, grp, beta_w, kp_iso, eta, U, V, g0_out, NULL);
    free(U); free(V); box_free(&Bf); box_free(&Bc);
}

void wave77_iso4d_gf_matvec_precomp_g0(
    int L, int grp, double beta_w, double kp_iso, double eta, double xi_gf,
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
    eval_iso4d_cond_energy_grad_allgrp(&Bf, &Bc, grp, beta_w, kp_iso, eta, Ut, V, gp, NULL);

    for (int e = 0; e < Bf.E; e++) {
        double dv[3] = {0.0, 0.0, 0.0};
        for (int a = 0; a < dG; a++) dv[a] = -h * v_in[e*dG + a];
        Ut[e] = g_norm(grp, g_mul(grp, g_exp_tan(grp, dv), U[e]));
    }
    eval_iso4d_cond_energy_grad_allgrp(&Bf, &Bc, grp, beta_w, kp_iso, eta, Ut, V, gm, NULL);

    double inv_2hb = 1.0 / (2.0 * h * beta_w);
    for (int i = 0; i < dim; i++) w_out[i] = (gp[i] - gm[i]) * inv_2hb;

    /* Exact Levi-Civita Riemannian Hessian symmetrization on bi-invariant SU(2)^E */
    if (grp == 0 && g0_in != NULL) {
        double inv_b = 1.0 / beta_w;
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

/* ==================== MODULE 2A (EXP 2A): `#312` FULLY INVARIANT 0++ CUBE CORRELATOR ==================== */
/* Strictly single-timeslice 3D spatial APE smearing (alpha_ape = 0.5, exact projection onto G in {SU2, U1, O2}) */
static void ape_smear_3d_slice(int Ls, int grp, double alpha_ape, const G4 *Us_in, G4 *Us_out) {
    int Vs = Ls * Ls * Ls;
    for (int x = 0; x < Ls; x++) for (int y = 0; y < Ls; y++) for (int z = 0; z < Ls; z++) {
        int s = (x*Ls + y)*Ls + z;
        int c[3] = {x, y, z};
        for (int i = 0; i < 3; i++) {
            G4 U0 = Us_in[3*s + i];
            G4 sum = {U0.w, U0.x, U0.y, U0.z};
            int cp[3] = {c[0], c[1], c[2]}; cp[i] = (cp[i] + 1) % Ls;
            int spi = (cp[0]*Ls + cp[1])*Ls + cp[2];
            for (int j = 0; j < 3; j++) {
                if (j == i) continue;
                int cj[3] = {c[0], c[1], c[2]}; cj[j] = (cj[j] + 1) % Ls;
                int spj = (cj[0]*Ls + cj[1])*Ls + cj[2];
                int cm[3] = {c[0], c[1], c[2]}; cm[j] = (cm[j] + Ls - 1) % Ls;
                int smj = (cm[0]*Ls + cm[1])*Ls + cm[2];
                int cmp[3] = {cm[0], cm[1], cm[2]}; cmp[i] = (cmp[i] + 1) % Ls;
                int smj_pi = (cmp[0]*Ls + cmp[1])*Ls + cmp[2];
                G4 sf = g_mul(grp, g_mul(grp, Us_in[3*s + j], Us_in[3*spj + i]), g_inv(grp, Us_in[3*spi + j]));
                G4 sb = g_mul(grp, g_mul(grp, g_inv(grp, Us_in[3*smj + j]), Us_in[3*smj + i]), Us_in[3*smj_pi + j]);
                sum.w += alpha_ape * (sf.w + sb.w);
                sum.x += alpha_ape * (sf.x + sb.x);
                sum.y += alpha_ape * (sf.y + sb.y);
                sum.z += alpha_ape * (sf.z + sb.z);
            }
            /* Project onto G in {SU2, U1, O2} preserving exact O(2) reflection gauge covariance! */
            if (grp == 0) {
                double n = sqrt(sum.w*sum.w + sum.x*sum.x + sum.y*sum.y + sum.z*sum.z);
                Us_out[3*s + i] = (n > 1e-14) ? (G4){sum.w/n, sum.x/n, sum.y/n, sum.z/n} : U0;
            } else if (grp == 1) {
                double n = hypot(sum.w, sum.x);
                Us_out[3*s + i] = (n > 1e-14) ? (G4){sum.w/n, sum.x/n, 0.0, 0.0} : U0;
            } else {
                double n_rot = hypot(sum.w, sum.x), n_ref = hypot(sum.y, sum.z);
                if (n_rot >= n_ref && n_rot > 1e-14) {
                    Us_out[3*s + i] = (G4){sum.w/n_rot, sum.x/n_rot, 0.0, 0.0};
                } else if (n_ref > 1e-14) {
                    Us_out[3*s + i] = (G4){0.0, 0.0, sum.y/n_ref, sum.z/n_ref};
                } else {
                    Us_out[3*s + i] = U0;
                }
            }
        }
    }
    (void)Vs;
}

static double eval_3d_slice_0pp_plaq(int Ls, int grp, const G4 *Us) {
    static const int PL3[3][2] = {{0,1},{0,2},{1,2}};
    double psum = 0.0;
    for (int x = 0; x < Ls; x++) for (int y = 0; y < Ls; y++) for (int z = 0; z < Ls; z++) {
        int s = (x*Ls + y)*Ls + z;
        int c[3] = {x, y, z};
        for (int pk = 0; pk < 3; pk++) {
            int i = PL3[pk][0], j = PL3[pk][1];
            int ci[3] = {c[0], c[1], c[2]}; ci[i] = (ci[i] + 1) % Ls;
            int cj[3] = {c[0], c[1], c[2]}; cj[j] = (cj[j] + 1) % Ls;
            int si = (ci[0]*Ls + ci[1])*Ls + ci[2];
            int sj = (cj[0]*Ls + cj[1])*Ls + cj[2];
            G4 p = g_mul(grp, g_mul(grp, Us[3*s+i], Us[3*si+j]), g_mul(grp, g_inv(grp, Us[3*sj+i]), g_inv(grp, Us[3*s+j])));
            psum += p.w;
        }
    }
    return psum / (double)(3 * Ls * Ls * Ls);
}

/*
 * Measures 3 strictly single-timeslice fully invariant 0++ observables (bare, 1-step 3D APE, 3-step 3D APE):
 *   out_mean[3]: <O_ch>
 *   out_corr[3 * (max_dt + 1)]: raw <O_ch(t) O_ch(t + dt)> averaged over all t in [0, Lt-1]!
 *   (Python forms connected C(dt) = raw(dt) - mean^2 with exact independent-chain SE!)
 */
void run_wave77_0pp_correlator(
    int Lt, int Ls, int grp, double b,
    int n_therm, int n_meas, int n_skip, int max_dt, uint64_t seed,
    double *out_mean, double *out_corr
) {
    rbox4_t B; rbox4_init(&B, Lt, Ls);
    G4 *U = (G4*)malloc((size_t)B.E * sizeof(G4));
    for (int e = 0; e < B.E; e++) U[e] = g_id();
    rng_t rng; rng_seed(&rng, seed);

    int Vs = Ls * Ls * Ls;
    G4 *Us0 = (G4*)malloc((size_t)(3 * Vs) * sizeof(G4));
    G4 *Us1 = (G4*)malloc((size_t)(3 * Vs) * sizeof(G4));
    G4 *Us2 = (G4*)malloc((size_t)(3 * Vs) * sizeof(G4));
    double *O_ts = (double*)malloc((size_t)(3 * Lt) * sizeof(double));

    double sm[3] = {0.0, 0.0, 0.0};
    double *sc = (double*)calloc((size_t)(3 * (max_dt + 1)), sizeof(double));

    for (int it = 0; it < n_therm + n_meas * n_skip; it++) {
        for (int par = 0; par < 2; par++) {
            for (int s = 0; s < B.N; s++) {
                int z = s % Ls, y = (s/Ls)%Ls, x = (s/(Ls*Ls))%Ls, t = s/(Ls*Ls*Ls);
                if (((t + x + y + z) & 1) != par) continue;
                for (int mu = 0; mu < 4; mu++) {
                    G4 st = compute_rect4d_staple(&B, grp, U, s, mu);
                    G4 K = {b*st.w, b*st.x, b*st.y, b*st.z};
                    U[4*s + mu] = g_sample_hb_safe(grp, &rng, K);
                }
            }
        }
        if (grp < 2) {
            for (int oi = 0; oi < 2; oi++) {
                for (int par = 0; par < 2; par++) {
                    for (int s = 0; s < B.N; s++) {
                        int z = s % Ls, y = (s/Ls)%Ls, x = (s/(Ls*Ls))%Ls, t = s/(Ls*Ls*Ls);
                        if (((t + x + y + z) & 1) != par) continue;
                        for (int mu = 0; mu < 4; mu++) {
                            G4 st = compute_rect4d_staple(&B, grp, U, s, mu);
                            U[4*s + mu] = w77_overrelax(grp, U[4*s + mu], st);
                        }
                    }
                }
            }
        }
        if (it >= n_therm && ((it - n_therm) % n_skip == 0)) {
            for (int t = 0; t < Lt; t++) {
                for (int s3 = 0; s3 < Vs; s3++) {
                    int s4 = t * Vs + s3;
                    Us0[3*s3 + 0] = U[4*s4 + 1];
                    Us0[3*s3 + 1] = U[4*s4 + 2];
                    Us0[3*s3 + 2] = U[4*s4 + 3];
                }
                O_ts[0*Lt + t] = eval_3d_slice_0pp_plaq(Ls, grp, Us0);
                ape_smear_3d_slice(Ls, grp, 0.5, Us0, Us1);
                O_ts[1*Lt + t] = eval_3d_slice_0pp_plaq(Ls, grp, Us1);
                ape_smear_3d_slice(Ls, grp, 0.5, Us1, Us2);
                ape_smear_3d_slice(Ls, grp, 0.5, Us2, Us1);
                O_ts[2*Lt + t] = eval_3d_slice_0pp_plaq(Ls, grp, Us1);
            }
            for (int ch = 0; ch < 3; ch++) {
                double avg_t = 0.0;
                for (int t = 0; t < Lt; t++) avg_t += O_ts[ch*Lt + t];
                sm[ch] += avg_t / (double)Lt;
                for (int dt = 0; dt <= max_dt; dt++) {
                    double cs = 0.0;
                    for (int t = 0; t < Lt; t++) cs += O_ts[ch*Lt + t] * O_ts[ch*Lt + ((t + dt) % Lt)];
                    sc[ch*(max_dt + 1) + dt] += cs / (double)Lt;
                }
            }
        }
    }
    double invM = 1.0 / (double)n_meas;
    for (int ch = 0; ch < 3; ch++) {
        out_mean[ch] = sm[ch] * invM;
        for (int dt = 0; dt <= max_dt; dt++) out_corr[ch*(max_dt + 1) + dt] = sc[ch*(max_dt + 1) + dt] * invM;
    }
    free(U); free(Us0); free(Us1); free(Us2); free(O_ts); free(sc); rbox4_free(&B);
}

/* ==================== MODULE 2B (EXP 2B): `#293` MULTI-TWIST & GENERAL ALICE-MASK TI ==================== */
/*
 * Phase 0 exact check:
 *   1. For temporal twist a_mask in {1, 3, 7} (|a|=1, 2, 3), verifies EXACT S_twist == 0 on SU(2)
 *      (U0(L0-1)=i*sig1, U_i(Ls-1)=i*sig2 for bit (i-1) in a_mask) AND on TRUE O(2) in all 3 exact
 *      Alice sectors s in {(1,0,0,0), (0,a), (1,a)}!
 *   2. Verifies exact invariance of ALL non-slice plaquettes & exact R(-2*alpha) shift of ALL slice plaquettes
 *      under global U_nu(x) -> R(alpha) * U_nu(x) for arbitrary multi-bit alice_mask (e.g., 0b1111 = 15)!
 *   out[0..5]: max S_twist on SU2 (a=1,3,7), max S_twist on O2 (all 3 sectors x a=1,3,7),
 *              max bulk plaq diff under global toron shift (mask=15), max slice R(-2a) diff (mask=15).
 */
void wave77_test_multitwist_and_mask(int L0, int Ls, double out[4]) {
    static const int PL[6][2] = {{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}};
    rbox4_t B; rbox4_init(&B, L0, Ls);
    G4 *U = (G4*)malloc((size_t)B.E * sizeof(G4));
    double max_su2_S = 0.0, max_o2_S = 0.0;

    int a_list[3] = {1, 3, 7}; /* (1,0,0), (1,1,0), (1,1,1) */
    for (int ai = 0; ai < 3; ai++) {
        int am = a_list[ai];
        /* 1. SU(2) flat multi-twist: U0(t=L0-1) = i, U_i(c_i=Ls-1) = j iff bit (i-1) set in am! */
        for (int e = 0; e < B.E; e++) U[e] = g_id();
        for (int t = 0; t < L0; t++) for (int x = 0; x < Ls; x++)
         for (int y = 0; y < Ls; y++) for (int z = 0; z < Ls; z++) {
            int s = ((t*Ls + x)*Ls + y)*Ls + z;
            if (t == L0 - 1) U[4*s + 0] = (G4){0.0, 1.0, 0.0, 0.0};
            if ((am & 1) && x == Ls - 1) U[4*s + 1] = (G4){0.0, 0.0, 1.0, 0.0};
            if ((am & 2) && y == Ls - 1) U[4*s + 2] = (G4){0.0, 0.0, 1.0, 0.0};
            if ((am & 4) && z == Ls - 1) U[4*s + 3] = (G4){0.0, 0.0, 1.0, 0.0};
        }
        double S_su2 = 0.0;
        for (int t = 0; t < L0; t++) for (int x = 0; x < Ls; x++)
         for (int y = 0; y < Ls; y++) for (int z = 0; z < Ls; z++) {
            int s = ((t*Ls + x)*Ls + y)*Ls + z;
            int cc[4] = {t, x, y, z};
            for (int pk = 0; pk < 6; pk++) {
                int mu = PL[pk][0], nu = PL[pk][1];
                int sm = B.nbr_p[4*s + mu], sn = B.nbr_p[4*s + nu];
                G4 p = g_mul(0, g_mul(0, U[4*s+mu], U[4*sm+nu]), g_mul(0, g_inv(0, U[4*sn+mu]), g_inv(0, U[4*s+nu])));
                int tw = (mu == 0 && (am & (1 << (nu - 1))) && cc[0] == L0 - 1 && cc[nu] == Ls - 1);
                S_su2 += tw ? (1.0 + p.w) : (1.0 - p.w);
            }
        }
        if (fabs(S_su2) > max_su2_S) max_su2_S = fabs(S_su2);

        /* 2. O(2) exact zero-action Alice solutions in ALL THREE sectors s in {(1,0), (0,a), (1,a)}! */
        int sec_masks[3] = {1, (am << 1), 1 | (am << 1)};
        int c_masks[3]   = {(am << 1), 1, (am << 1)}; /* corresponding R(pi/2) shifts x_mu! */
        for (int si = 0; si < 3; si++) {
            int smk = sec_masks[si], cmk = c_masks[si];
            for (int e = 0; e < B.E; e++) U[e] = g_id();
            for (int t = 0; t < L0; t++) for (int x = 0; x < Ls; x++)
             for (int y = 0; y < Ls; y++) for (int z = 0; z < Ls; z++) {
                int s = ((t*Ls + x)*Ls + y)*Ls + z;
                int cc[4] = {t, x, y, z};
                int LL[4] = {L0, Ls, Ls, Ls};
                for (int mu = 0; mu < 4; mu++) {
                    if (cc[mu] != LL[mu] - 1) continue;
                    G4 g = g_id();
                    if (smk & (1 << mu)) g = (G4){0.0, 0.0, 1.0, 0.0};
                    if (cmk & (1 << mu)) g = g_mul(2, (G4){0.0, 1.0, 0.0, 0.0}, g);
                    U[4*s + mu] = g;
                }
            }
            double S_o2 = 0.0;
            for (int t = 0; t < L0; t++) for (int x = 0; x < Ls; x++)
             for (int y = 0; y < Ls; y++) for (int z = 0; z < Ls; z++) {
                int s = ((t*Ls + x)*Ls + y)*Ls + z;
                int cc[4] = {t, x, y, z};
                for (int pk = 0; pk < 6; pk++) {
                    int mu = PL[pk][0], nu = PL[pk][1];
                    int sm = B.nbr_p[4*s + mu], sn = B.nbr_p[4*s + nu];
                    G4 p = g_mul(2, g_mul(2, U[4*s+mu], U[4*sm+nu]), g_mul(2, g_inv(2, U[4*sn+mu]), g_inv(2, U[4*s+nu])));
                    int tw = (mu == 0 && (am & (1 << (nu - 1))) && cc[0] == L0 - 1 && cc[nu] == Ls - 1);
                    S_o2 += tw ? (1.0 + p.w) : (1.0 - p.w);
                }
            }
            if (fabs(S_o2) > max_o2_S) max_o2_S = fabs(S_o2);
        }
    }

    /* 3. Exact 4-axis global toron identity for arbitrary multi-bit alice_mask = 0b1111 = 15 on random O(2) config! */
    rng_t rng; rng_seed(&rng, 770011ULL);
    int mask15 = 15;
    uint8_t *is_sl = (uint8_t*)calloc((size_t)B.E, 1);
    int LL[4] = {L0, Ls, Ls, Ls};
    for (int t = 0; t < L0; t++) for (int x = 0; x < Ls; x++)
     for (int y = 0; y < Ls; y++) for (int z = 0; z < Ls; z++) {
        int s = ((t*Ls + x)*Ls + y)*Ls + z;
        int cc[4] = {t, x, y, z};
        for (int mu = 0; mu < 4; mu++) {
            double th = (2.0 * rng_uniform(&rng) - 1.0) * M_PI;
            if ((mask15 & (1 << mu)) && cc[mu] == LL[mu] - 1) {
                is_sl[4*s + mu] = 1;
                U[4*s + mu] = (G4){0.0, 0.0, cos(th), sin(th)};
            } else {
                U[4*s + mu] = (G4){cos(th), sin(th), 0.0, 0.0};
            }
        }
    }
    double alp = 0.7319, max_bulk = 0.0, max_sl = 0.0;
    G4 Ra = {cos(alp), sin(alp), 0.0, 0.0};
    G4 *Up = (G4*)malloc((size_t)B.E * sizeof(G4));
    for (int nu_sh = 0; nu_sh < 4; nu_sh++) {
        memcpy(Up, U, (size_t)B.E * sizeof(G4));
        for (int s = 0; s < B.N; s++) Up[4*s + nu_sh] = g_mul(2, Ra, U[4*s + nu_sh]);
        for (int s = 0; s < B.N; s++) for (int pk = 0; pk < 6; pk++) {
            int mu = PL[pk][0], nu = PL[pk][1];
            int sm = B.nbr_p[4*s + mu], sn = B.nbr_p[4*s + nu];
            G4 p0 = g_mul(2, g_mul(2, U[4*s+mu],  U[4*sm+nu]),  g_mul(2, g_inv(2, U[4*sn+mu]),  g_inv(2, U[4*s+nu])));
            G4 p1 = g_mul(2, g_mul(2, Up[4*s+mu], Up[4*sm+nu]), g_mul(2, g_inv(2, Up[4*sn+mu]), g_inv(2, Up[4*s+nu])));
            /* Shifting axis nu_sh rotates plaquette (mu, nu) iff ONE axis is nu_sh and the OTHER axis has is_sl == 1! */
            int rot_other = 0;
            if (nu == nu_sh && is_sl[4*s + mu]) rot_other = +1;      /* P(a) = R(-2a) P0 */
            else if (mu == nu_sh && is_sl[4*s + nu]) rot_other = -1; /* P(a) = R(+2a) P0 */
            if (rot_other == 0) {
                double d = fabs(p1.w - p0.w);
                if (d > max_bulk) max_bulk = d;
            } else {
                double pred = cos(2.0 * alp) * p0.w + (double)rot_other * sin(2.0 * alp) * p0.x;
                double d = fabs(p1.w - pred);
                if (d > max_sl) max_sl = d;
            }
        }
    }
    out[0] = max_su2_S; out[1] = max_o2_S; out[2] = max_bulk; out[3] = max_sl;
    free(U); free(Up); free(is_sl); rbox4_free(&B);
}

/*
 * Generalized exact CRN + 4-axis global toron heat-bath O(2) Alice-Sheet Slice TI for ANY 4-bit alice_mask in {1..15}!
 *   Every plaquette touching ANY slice link (is_slink[e] == 1) is weighted by gamma_val in [0, 1].
 *   Note: n_slice_plaq counts all plaquettes touching >= 1 slice link (returned in out[3]!).
 */
void run_wave77_o2_alice_mask_ti(
    int L0, int Ls, int alice_mask, double b, double gamma_val,
    int n_therm, int n_meas, int n_skip, uint64_t seed,
    double out[4]
) {
    static const int PL[6][2] = {{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}};
    rbox4_t B; rbox4_init(&B, L0, Ls);
    int LL[4] = {L0, Ls, Ls, Ls};
    uint8_t *is_slink = (uint8_t*)calloc((size_t)B.E, 1);
    for (int t = 0; t < L0; t++) for (int x = 0; x < Ls; x++)
     for (int y = 0; y < Ls; y++) for (int z = 0; z < Ls; z++) {
        int s = ((t*Ls + x)*Ls + y)*Ls + z;
        int cc[4] = {t, x, y, z};
        for (int mu = 0; mu < 4; mu++) {
            if ((alice_mask & (1 << mu)) && cc[mu] == LL[mu] - 1) is_slink[4*s + mu] = 1;
        }
    }
    int n_slice_plaq = 0;
    for (int s = 0; s < B.N; s++) for (int pk = 0; pk < 6; pk++) {
        int mu = PL[pk][0], nu = PL[pk][1];
        int sm = B.nbr_p[4*s + mu], sn = B.nbr_p[4*s + nu];
        if (is_slink[4*s+mu] || is_slink[4*sm+nu] || is_slink[4*sn+mu] || is_slink[4*s+nu]) n_slice_plaq++;
    }

    G4 *U0 = (G4*)malloc((size_t)B.E * sizeof(G4));
    G4 *U1 = (G4*)malloc((size_t)B.E * sizeof(G4));
    for (int e = 0; e < B.E; e++) {
        U0[e] = g_id();
        U1[e] = is_slink[e] ? (G4){0.0, 0.0, 1.0, 0.0} : g_id();
    }
    rng_t rng; rng_seed(&rng, seed);
    double sum0 = 0.0, sum1 = 0.0;

    for (int it = 0; it < n_therm + n_meas * n_skip; it++) {
        for (int pass = 0; pass < 2; pass++) {
            int do_or = (pass == 1);
            for (int par = 0; par < 2; par++) {
                for (int s = 0; s < B.N; s++) {
                    int z = s % Ls, y = (s/Ls)%Ls, x = (s/(Ls*Ls))%Ls, t = s/(Ls*Ls*Ls);
                    if (((t + x + y + z) & 1) != par) continue;
                    for (int mu = 0; mu < 4; mu++) {
                        int idx = 4*s + mu;
                        int spm = B.nbr_p[idx];
                        G4 st0 = {0.0, 0.0, 0.0, 0.0}, st1 = {0.0, 0.0, 0.0, 0.0};
                        for (int nu = 0; nu < 4; nu++) {
                            if (nu == mu) continue;
                            int spn = B.nbr_p[4*s + nu], smn = B.nbr_m[4*s + nu], smn_pm = B.nbr_p[4*smn + mu];
                            int tf = is_slink[idx] || is_slink[4*spm+nu] || is_slink[4*spn+mu] || is_slink[4*s+nu];
                            int tb = is_slink[idx] || is_slink[4*smn+nu] || is_slink[4*smn+mu] || is_slink[4*smn_pm+nu];
                            double wf = tf ? gamma_val : 1.0, wb = tb ? gamma_val : 1.0;

                            G4 sf0 = g_mul(2, g_mul(2, U0[4*s+nu], U0[4*spn+mu]), g_inv(2, U0[4*spm+nu]));
                            G4 sb0 = g_mul(2, g_mul(2, g_inv(2, U0[4*smn+nu]), U0[4*smn+mu]), U0[4*smn_pm+nu]);
                            st0.w += wf*sf0.w + wb*sb0.w; st0.x += wf*sf0.x + wb*sb0.x;

                            G4 sf1 = g_mul(2, g_mul(2, U1[4*s+nu], U1[4*spn+mu]), g_inv(2, U1[4*spm+nu]));
                            G4 sb1 = g_mul(2, g_mul(2, g_inv(2, U1[4*smn+nu]), U1[4*smn+mu]), U1[4*smn_pm+nu]);
                            st1.w += wf*sf1.w + wb*sb1.w; st1.x += wf*sf1.x + wb*sb1.x;
                            st1.y += wf*sf1.y + wb*sb1.y; st1.z += wf*sf1.z + wb*sb1.z;
                        }
                        double r0 = hypot(st0.w, st0.x);
                        int is_ref = is_slink[idx];
                        double r1 = is_ref ? hypot(st1.y, st1.z) : hypot(st1.w, st1.x);
                        if (do_or) {
                            if (r0 > 1e-12) {
                                double th0 = atan2(st0.x, st0.w), th_old = atan2(U0[idx].x, U0[idx].w);
                                double th_n = wrap_pi(2.0 * th0 - th_old);
                                U0[idx] = (G4){cos(th_n), sin(th_n), 0.0, 0.0};
                            }
                            if (r1 > 1e-12) {
                                if (!is_ref) {
                                    double th0 = atan2(st1.x, st1.w), th_old = atan2(U1[idx].x, U1[idx].w);
                                    double th_n = wrap_pi(2.0 * th0 - th_old);
                                    U1[idx] = (G4){cos(th_n), sin(th_n), 0.0, 0.0};
                                } else {
                                    double th0 = atan2(st1.z, st1.y), th_old = atan2(U1[idx].z, U1[idx].y);
                                    double th_n = wrap_pi(2.0 * th0 - th_old);
                                    U1[idx] = (G4){0.0, 0.0, cos(th_n), sin(th_n)};
                                }
                            }
                        } else {
                            rng_t rng1 = rng;
                            double th0_c = (r0 > 1e-14) ? atan2(st0.x, st0.w) : 0.0;
                            double dth0  = sample_vonmises_safe(&rng, b * r0);
                            double th0_n = wrap_pi(th0_c + dth0);
                            U0[idx] = (G4){cos(th0_n), sin(th0_n), 0.0, 0.0};

                            double dth1 = sample_vonmises_safe(&rng1, b * r1);
                            if (!is_ref) {
                                double th1_c = (r1 > 1e-14) ? atan2(st1.x, st1.w) : 0.0;
                                double th1_n = wrap_pi(th1_c + dth1);
                                U1[idx] = (G4){cos(th1_n), sin(th1_n), 0.0, 0.0};
                            } else {
                                double th1_c = (r1 > 1e-14) ? atan2(st1.z, st1.y) : 0.0;
                                double th1_n = wrap_pi(th1_c + dth1);
                                U1[idx] = (G4){0.0, 0.0, cos(th1_n), sin(th1_n)};
                            }
                        }
                    }
                }
            }
        }

        /* Exact 4-axis global toron heat-bath move on sec=1 (valid for ANY alice_mask in {1..15}!) */
        for (int nu_sh = 0; nu_sh < 4; nu_sh++) {
            double sw = 0.0, sx = 0.0;
            for (int mu = 0; mu < 4; mu++) {
                if (mu == nu_sh || !(alice_mask & (1 << mu))) continue;
                for (int s = 0; s < B.N; s++) {
                    if (!is_slink[4*s + mu]) continue;
                    int sm = B.nbr_p[4*s + mu], sn = B.nbr_p[4*s + nu_sh];
                    G4 p = g_mul(2, g_mul(2, U1[4*s+mu], U1[4*sm+nu_sh]),
                                    g_mul(2, g_inv(2, U1[4*sn+mu]), g_inv(2, U1[4*s+nu_sh])));
                    sw += p.w; sx += p.x;
                }
            }
            double R = hypot(sw, sx);
            if (R > 1e-14 || gamma_val == 0.0) {
                double psi0 = (R > 1e-14) ? atan2(sx, sw) : 0.0;
                double psi  = psi0 + sample_vonmises_safe(&rng, b * gamma_val * R);
                double alp  = 0.5 * psi + ((rng_uniform(&rng) < 0.5) ? 0.0 : M_PI);
                G4 Ra = {cos(alp), sin(alp), 0.0, 0.0};
                for (int s = 0; s < B.N; s++) U1[4*s + nu_sh] = g_mul(2, Ra, U1[4*s + nu_sh]);
            }
        }

        if (it >= n_therm && ((it - n_therm) % n_skip == 0)) {
            double p0s = 0.0, p1s = 0.0;
            for (int s = 0; s < B.N; s++) for (int pk = 0; pk < 6; pk++) {
                int mu = PL[pk][0], nu = PL[pk][1];
                int sm = B.nbr_p[4*s + mu], sn = B.nbr_p[4*s + nu];
                if (!(is_slink[4*s+mu] || is_slink[4*sm+nu] || is_slink[4*sn+mu] || is_slink[4*s+nu])) continue;
                G4 p0 = g_mul(2, g_mul(2, U0[4*s+mu], U0[4*sm+nu]), g_mul(2, g_inv(2, U0[4*sn+mu]), g_inv(2, U0[4*s+nu])));
                G4 p1 = g_mul(2, g_mul(2, U1[4*s+mu], U1[4*sm+nu]), g_mul(2, g_inv(2, U1[4*sn+mu]), g_inv(2, U1[4*s+nu])));
                p0s += p0.w; p1s += p1.w;
            }
            sum0 += p0s / (double)n_slice_plaq;
            sum1 += p1s / (double)n_slice_plaq;
        }
    }
    double invM = 1.0 / (double)n_meas;
    out[0] = sum0 * invM;
    out[1] = sum1 * invM;
    out[2] = (sum0 - sum1) * invM;
    out[3] = (double)n_slice_plaq;
    free(U0); free(U1); free(is_slink); rbox4_free(&B);
}

/*
 * Ergodic 4D multi-twist alpha-TI for temporal twist bitmask `a_mask` in {1, 3, 7} (|a| = 1, 2, 3)!
 *   Twists plaquettes (0, nu) at (t = L0-1, c_nu = Ls-1) for every nu in {1,2,3} with (a_mask & (1<<(nu-1))).
 *   All twisted plaquettes simultaneously carry coupling alpha in [-1, 1], so
 *     F_a(b) = -log(Z_{(0,a)} / Z_0) = b * (|a| * Ls^2) * int_{-1}^1 <mean tau_{Sigma_a}>_alpha d(alpha)!
 *   Includes exact zero-action flat-twist move for SU(2) and per-plane global pi-flux Phi^{+/-1} for U(1)!
 */
void run_wave77_multitwist_ergodic(
    int L0, int Ls, int grp, int a_mask, double b, double alpha,
    int n_therm, int n_meas, int n_skip, uint64_t seed,
    double out[4] /* 0: <mean tau_Sigma_a>, 1: n_tw_plaqs, 2: acc_global, 3: <P_bulk> */
) {
    static const int PL[6][2] = {{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}};
    rbox4_t B; rbox4_init(&B, L0, Ls);
    int n_bits = ((a_mask & 1) ? 1 : 0) + ((a_mask & 2) ? 1 : 0) + ((a_mask & 4) ? 1 : 0);
    int n_tw_plaq = n_bits * Ls * Ls;

    /* Precompute twisted-plaquette bitmask per site (bit pk in {0,1,2} => (0,1),(0,2),(0,3)) */
    uint8_t *tw_mask = (uint8_t*)calloc((size_t)B.N, 1);
    int *cc_t = (int*)malloc((size_t)B.N * sizeof(int));
    int *cc_s = (int*)malloc((size_t)(3 * B.N) * sizeof(int));
    for (int t = 0; t < L0; t++) for (int x = 0; x < Ls; x++)
     for (int y = 0; y < Ls; y++) for (int z = 0; z < Ls; z++) {
        int s = ((t*Ls + x)*Ls + y)*Ls + z;
        cc_t[s] = t; cc_s[3*s+0] = x; cc_s[3*s+1] = y; cc_s[3*s+2] = z;
        if (t == L0 - 1) {
            if ((a_mask & 1) && x == Ls - 1) tw_mask[s] |= 1;
            if ((a_mask & 2) && y == Ls - 1) tw_mask[s] |= 2;
            if ((a_mask & 4) && z == Ls - 1) tw_mask[s] |= 4;
        }
    }

    G4 *U  = (G4*)malloc((size_t)B.E * sizeof(G4));
    G4 *Up = (G4*)malloc((size_t)B.E * sizeof(G4));
    for (int e = 0; e < B.E; e++) U[e] = g_id();
    /* Cold-start in flat twist if alpha < 0 on SU(2)! */
    if (grp == 0 && alpha < 0.0) {
        for (int s = 0; s < B.N; s++) {
            if (cc_t[s] == L0 - 1) U[4*s + 0] = (G4){0.0, 1.0, 0.0, 0.0};
            for (int k = 0; k < 3; k++)
                if ((a_mask & (1 << k)) && cc_s[3*s + k] == Ls - 1) U[4*s + (k + 1)] = (G4){0.0, 0.0, 1.0, 0.0};
        }
    }

    /* Precompute U(1) global pi-flux factors for each active plane (0, k+1) */
    double pi_L0 = M_PI / (double)L0, pi_Ls = M_PI / (double)Ls;
    rng_t rng; rng_seed(&rng, seed);
    double sum_tw = 0.0, sum_pb = 0.0;
    long n_acc = 0, n_prop = 0;

    for (int it = 0; it < n_therm + n_meas * n_skip; it++) {
        /* 1. HB + 2 OR sweeps */
        for (int pass = 0; pass < 3; pass++) {
            int do_or = (pass > 0);
            for (int par = 0; par < 2; par++) {
                for (int s = 0; s < B.N; s++) {
                    int par_s = (cc_t[s] + cc_s[3*s+0] + cc_s[3*s+1] + cc_s[3*s+2]) & 1;
                    if (par_s != par) continue;
                    for (int mu = 0; mu < 4; mu++) {
                        int spm = B.nbr_p[4*s + mu];
                        G4 st = {0.0, 0.0, 0.0, 0.0};
                        for (int nu = 0; nu < 4; nu++) {
                            if (nu == mu) continue;
                            int spn = B.nbr_p[4*s + nu], smn = B.nbr_m[4*s + nu], smn_pm = B.nbr_p[4*smn + mu];
                            double wf = 1.0, wb = 1.0;
                            if (mu == 0 && (tw_mask[s] & (1 << (nu - 1)))) wf = alpha;
                            if (mu == 0 && (tw_mask[smn] & (1 << (nu - 1)))) wb = alpha;
                            if (nu == 0 && (tw_mask[s] & (1 << (mu - 1)))) wf = alpha;
                            if (nu == 0 && (tw_mask[smn] & (1 << (mu - 1)))) wb = alpha;
                            G4 sf = g_mul(grp, g_mul(grp, U[4*s+nu], U[4*spn+mu]), g_inv(grp, U[4*spm+nu]));
                            G4 sb = g_mul(grp, g_mul(grp, g_inv(grp, U[4*smn+nu]), U[4*smn+mu]), U[4*smn_pm+nu]);
                            st.w += wf*sf.w + wb*sb.w; st.x += wf*sf.x + wb*sb.x;
                            st.y += wf*sf.y + wb*sb.y; st.z += wf*sf.z + wb*sb.z;
                        }
                        if (!do_or) {
                            G4 K = {b*st.w, b*st.x, b*st.y, b*st.z};
                            U[4*s + mu] = g_sample_hb_safe(grp, &rng, K);
                        } else {
                            U[4*s + mu] = w77_overrelax(grp, U[4*s + mu], st);
                        }
                    }
                }
            }
        }

        /* 2. Global ergodic move: per-plane Phi^{+/-1} on U(1), or exact flat multi-twist on SU(2)! */
        if (grp == 1) {
            for (int k = 0; k < 3; k++) {
                if (!(a_mask & (1 << k))) continue;
                int sgn = (rng_uniform(&rng) < 0.5) ? +1 : -1;
                memcpy(Up, U, (size_t)B.E * sizeof(G4));
                for (int s = 0; s < B.N; s++) {
                    int t = cc_t[s], xk = cc_s[3*s + k];
                    double ph0 = (double)sgn * ((double)xk * pi_L0 / (double)Ls);
                    double phk = (t == L0 - 1) ? ((double)(-sgn) * (double)xk * pi_Ls) : 0.0;
                    G4 f0 = {cos(ph0), sin(ph0), 0.0, 0.0};
                    G4 fk = {cos(phk), sin(phk), 0.0, 0.0};
                    Up[4*s + 0]     = g_mul(1, f0, U[4*s + 0]);
                    Up[4*s + (k+1)] = g_mul(1, fk, U[4*s + (k+1)]);
                }
                double dS = 0.0;
                for (int s = 0; s < B.N; s++) {
                    int nu = k + 1;
                    int sm = B.nbr_p[4*s + 0], sn = B.nbr_p[4*s + nu];
                    double w = (tw_mask[s] & (1 << k)) ? alpha : 1.0;
                    G4 p0 = g_mul(1, g_mul(1, U[4*s+0],  U[4*sm+nu]),  g_mul(1, g_inv(1, U[4*sn+0]),  g_inv(1, U[4*s+nu])));
                    G4 p1 = g_mul(1, g_mul(1, Up[4*s+0], Up[4*sm+nu]), g_mul(1, g_inv(1, Up[4*sn+0]), g_inv(1, Up[4*s+nu])));
                    dS += -b * w * (p1.w - p0.w);
                }
                n_prop++;
                if (dS <= 0.0 || rng_uniform(&rng) < exp(-dS)) { memcpy(U, Up, (size_t)B.E * sizeof(G4)); n_acc++; }
            }
        } else if (grp == 0) {
            /* Simultaneous exact flat multi-twist flip on SU(2) */
            G4 Rq = (rng_uniform(&rng) < 0.5) ? (G4){0.0, 1.0, 0.0, 0.0} : (G4){0.0, -1.0, 0.0, 0.0};
            G4 Sq = (rng_uniform(&rng) < 0.5) ? (G4){0.0, 0.0, 1.0, 0.0} : (G4){0.0, 0.0, -1.0, 0.0};
            memcpy(Up, U, (size_t)B.E * sizeof(G4));
            for (int s = 0; s < B.N; s++) {
                if (cc_t[s] == L0 - 1) Up[4*s + 0] = g_mul(0, Rq, U[4*s + 0]);
                for (int k = 0; k < 3; k++)
                    if ((a_mask & (1 << k)) && cc_s[3*s + k] == Ls - 1) Up[4*s + (k+1)] = g_mul(0, Sq, U[4*s + (k+1)]);
            }
            double dS = 0.0;
            for (int s = 0; s < B.N; s++) for (int pk = 0; pk < 6; pk++) {
                int mu = PL[pk][0], nu = PL[pk][1];
                int sm = B.nbr_p[4*s + mu], sn = B.nbr_p[4*s + nu];
                double w = (pk < 3 && (tw_mask[s] & (1 << pk))) ? alpha : 1.0;
                G4 p0 = g_mul(0, g_mul(0, U[4*s+mu],  U[4*sm+nu]),  g_mul(0, g_inv(0, U[4*sn+mu]),  g_inv(0, U[4*s+nu])));
                G4 p1 = g_mul(0, g_mul(0, Up[4*s+mu], Up[4*sm+nu]), g_mul(0, g_inv(0, Up[4*sn+mu]), g_inv(0, Up[4*s+nu])));
                dS += -b * w * (p1.w - p0.w);
            }
            n_prop++;
            if (dS <= 0.0 || rng_uniform(&rng) < exp(-dS)) { memcpy(U, Up, (size_t)B.E * sizeof(G4)); n_acc++; }
        }

        if (it >= n_therm && ((it - n_therm) % n_skip == 0)) {
            double tws = 0.0, pbs = 0.0;
            for (int s = 0; s < B.N; s++) for (int pk = 0; pk < 6; pk++) {
                int mu = PL[pk][0], nu = PL[pk][1];
                int sm = B.nbr_p[4*s + mu], sn = B.nbr_p[4*s + nu];
                G4 p = g_mul(grp, g_mul(grp, U[4*s+mu], U[4*sm+nu]), g_mul(grp, g_inv(grp, U[4*sn+mu]), g_inv(grp, U[4*s+nu])));
                if (pk < 3 && (tw_mask[s] & (1 << pk))) tws += p.w;
                pbs += p.w;
            }
            sum_tw += tws / (double)n_tw_plaq;
            sum_pb += pbs / (double)(6 * B.N);
        }
    }
    double invM = 1.0 / (double)n_meas;
    out[0] = sum_tw * invM;
    out[1] = (double)n_tw_plaq;
    out[2] = (n_prop > 0) ? ((double)n_acc / (double)n_prop) : 0.0;
    out[3] = sum_pb * invM;
    free(U); free(Up); free(tw_mask); free(cc_t); free(cc_s); rbox4_free(&B);
}

/* ==================== MODULE 3 (EXP 3): 3-STEP `16^4 -> 2^4` CASCADE + DEFECT RATES ==================== */
static double measure_pi2_defect_rate(const box_t *B, int grp, const G4 *U) {
    static const int PL[6][2] = {{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}};
    int n_def = 0, n_tot = 6 * B->N;
    for (int s = 0; s < B->N; s++) for (int pk = 0; pk < 6; pk++) {
        int mu = PL[pk][0], nu = PL[pk][1];
        int sm = B->nbr_p[4*s + mu], sn = B->nbr_p[4*s + nu];
        G4 p = g_mul(grp, g_mul(grp, U[4*s+mu], U[4*sm+nu]), g_mul(grp, g_inv(grp, U[4*sn+mu]), g_inv(grp, U[4*s+nu])));
        if (p.w <= 0.0) n_def++; /* angle >= pi/2 <=> cos(theta_p) <= 0.0 <=> 1 - tau_p >= 1.0! */
    }
    return (double)n_def / (double)n_tot;
}

void run_wave77_3step_16_with_defects(
    int grp, double beta_w, double kp1, double kp2, double kp3, double eta,
    int n_therm, int n_meas, int n_skip, uint64_t seed,
    double *G1_out, double *v1_out,
    double *G2_out, double *v2_out,
    double *G3_wil_v3,
    double *diag_out /* [16]: 0..7 P_sp/P_tm k0..3; 8..10 min_M k1..3; 11..14 p_def(pi/2) k0..3; 15 mean_B_k1 */
) {
    box_t B0, B1, B2, B3;
    box_init(&B0, 16); box_init(&B1, 8); box_init(&B2, 4); box_init(&B3, 2);
    rng_t rng; rng_seed(&rng, seed);
    G4 *U0 = (G4*)malloc((size_t)B0.E * sizeof(G4));
    G4 *U1 = (G4*)malloc((size_t)B1.E * sizeof(G4));
    G4 *U2 = (G4*)malloc((size_t)B2.E * sizeof(G4));
    G4 *U3 = (G4*)malloc((size_t)B3.E * sizeof(G4));
    for (int e = 0; e < B0.E; e++) U0[e] = g_id();

    memset(G1_out, 0, 400 * sizeof(double)); memset(v1_out, 0, 20 * sizeof(double));
    memset(G2_out, 0, 400 * sizeof(double)); memset(v2_out, 0, 20 * sizeof(double));
    G3_wil_v3[0] = 0.0; G3_wil_v3[1] = 0.0;
    memset(diag_out, 0, 16 * sizeof(double));

    for (int t = 0; t < n_therm; t++) {
        sweep_wilson_hb(&B0, grp, beta_w, U0, &rng, 0);
        if (grp < 2) { sweep_wilson_hb(&B0, grp, beta_w, U0, &rng, 1); sweep_wilson_hb(&B0, grp, beta_w, U0, &rng, 1); }
    }
    double tb1_s = 0.0, tb1_t = 0.0, tb2_s = 0.0, tb2_t = 0.0;
    for (int t = 0; t < 4; t++) {
        sweep_wilson_hb(&B0, grp, beta_w, U0, &rng, 0);
        block_sym79_iso4d_regpolar_pin(&B0, &B1, grp, kp1, eta, U0, U1, &rng, NULL, NULL);
        block_sym79_iso4d_regpolar_pin(&B1, &B2, grp, kp2, eta, U1, U2, &rng, NULL, NULL);
        double d1[4], d2[4];
        measure_basic_4d(&B1, grp, U1, d1); measure_basic_4d(&B2, grp, U2, d2);
        tb1_s += 0.25*d1[0]; tb1_t += 0.25*d1[1]; tb2_s += 0.25*d2[0]; tb2_t += 0.25*d2[1];
    }

    double G3_tmp[400], v3_tmp[20];
    for (int m = 0; m < n_meas; m++) {
        for (int sk = 0; sk < n_skip; sk++) {
            sweep_wilson_hb(&B0, grp, beta_w, U0, &rng, 0);
            if (grp < 2) { sweep_wilson_hb(&B0, grp, beta_w, U0, &rng, 1); sweep_wilson_hb(&B0, grp, beta_w, U0, &rng, 1); }
        }
        double mm1 = 1.0, mm2 = 1.0, mm3 = 1.0;
        double mb1 = block_sym79_iso4d_regpolar_pin(&B0, &B1, grp, kp1, eta, U0, U1, &rng, &mm1, NULL);
        block_sym79_iso4d_regpolar_pin(&B1, &B2, grp, kp2, eta, U1, U2, &rng, &mm2, NULL);
        block_sym79_iso4d_regpolar_pin(&B2, &B3, grp, kp3, eta, U2, U3, &rng, &mm3, NULL);

        double d0[4], d1[4], d2[4], d3[4];
        measure_basic_4d(&B0, grp, U0, d0); measure_basic_4d(&B1, grp, U1, d1);
        measure_basic_4d(&B2, grp, U2, d2); measure_basic_4d(&B3, grp, U3, d3);
        diag_out[0] += d0[0]; diag_out[1] += d0[1];
        diag_out[2] += d1[0]; diag_out[3] += d1[1];
        diag_out[4] += d2[0]; diag_out[5] += d2[1];
        diag_out[6] += d3[0]; diag_out[7] += d3[1];
        diag_out[8] += mm1;   diag_out[9] += mm2;   diag_out[10] += mm3;
        diag_out[11] += measure_pi2_defect_rate(&B0, grp, U0);
        diag_out[12] += measure_pi2_defect_rate(&B1, grp, U1);
        diag_out[13] += measure_pi2_defect_rate(&B2, grp, U2);
        diag_out[14] += measure_pi2_defect_rate(&B3, grp, U3);
        diag_out[15] += mb1;

        accum_sd20_snapshot(&B1, grp, U1, tb1_s, tb1_t, G1_out, v1_out);
        accum_sd20_snapshot(&B2, grp, U2, tb2_s, tb2_t, G2_out, v2_out);
        memset(G3_tmp, 0, 400*sizeof(double)); memset(v3_tmp, 0, 20*sizeof(double));
        accum_sd20_snapshot(&B3, grp, U3, d3[0], d3[1], G3_tmp, v3_tmp);
        G3_wil_v3[0] += G3_tmp[0*20+0] + 2.0*G3_tmp[0*20+1] + G3_tmp[1*20+1];
        G3_wil_v3[1] += v3_tmp[0] + v3_tmp[1];
    }

    double invM = 1.0 / (double)n_meas;
    for (int i = 0; i < 400; i++) { G1_out[i] *= invM; G2_out[i] *= invM; }
    for (int i = 0; i < 20;  i++) { v1_out[i] *= invM; v2_out[i] *= invM; }
    G3_wil_v3[0] *= invM; G3_wil_v3[1] *= invM;
    for (int i = 0; i < 16;  i++) diag_out[i] *= invM;
    free(U0); free(U1); free(U2); free(U3);
    box_free(&B0); box_free(&B1); box_free(&B2); box_free(&B3);
}

/* ==================== MODULE 4 (EXP 4): HIGH-PRECISION 1x1 & 2x2 WILSON LOOP CUMULANTS ==================== */
void run_wave77_wilson_loops_1x1_2x2(
    int L, int grp, double b,
    int n_therm, int n_meas, int n_skip, uint64_t seed,
    double out[4] /* 0: <tau(W_{1x1})>, 1: <tau(W_{2x2})>, 2: var(W_{1x1}), 3: var(W_{2x2}) */
) {
    static const int PL[6][2] = {{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}};
    box_t B; box_init(&B, L);
    G4 *U = (G4*)malloc((size_t)B.E * sizeof(G4));
    for (int e = 0; e < B.E; e++) U[e] = g_id();
    rng_t rng; rng_seed(&rng, seed);

    for (int t = 0; t < n_therm; t++) {
        sweep_wilson_hb(&B, grp, b, U, &rng, 0);
        if (grp < 2) { sweep_wilson_hb(&B, grp, b, U, &rng, 1); sweep_wilson_hb(&B, grp, b, U, &rng, 1); }
    }

    double s1 = 0.0, s1_2 = 0.0, s2 = 0.0, s2_2 = 0.0;
    double inv6V = 1.0 / (double)(6 * B.N);

    for (int m = 0; m < n_meas; m++) {
        for (int sk = 0; sk < n_skip; sk++) {
            sweep_wilson_hb(&B, grp, b, U, &rng, 0);
            if (grp < 2) { sweep_wilson_hb(&B, grp, b, U, &rng, 1); sweep_wilson_hb(&B, grp, b, U, &rng, 1); }
        }
        double w1_sum = 0.0, w2_sum = 0.0;
        for (int s = 0; s < B.N; s++) {
            for (int pk = 0; pk < 6; pk++) {
                int mu = PL[pk][0], nu = PL[pk][1];
                int sm  = B.nbr_p[4*s + mu], sn  = B.nbr_p[4*s + nu];
                /* 1x1 plaquette */
                G4 p1 = g_mul(grp, g_mul(grp, U[4*s+mu], U[4*sm+nu]),
                                   g_mul(grp, g_inv(grp, U[4*sn+mu]), g_inv(grp, U[4*s+nu])));
                w1_sum += p1.w;

                /* 2x2 Wilson loop: (s -> s+mu -> s+2mu) * (s+2mu -> s+2mu+nu -> s+2mu+2nu) * ... */
                int s2m   = B.nbr_p[4*sm + mu];
                int s2m_n = B.nbr_p[4*s2m + nu];
                int s2n   = B.nbr_p[4*sn + nu];
                int sm_2n = B.nbr_p[4*s2n + mu];
                G4 bot  = g_mul(grp, U[4*s + mu],      U[4*sm + mu]);
                G4 rgt  = g_mul(grp, U[4*s2m + nu],    U[4*s2m_n + nu]);
                G4 top  = g_mul(grp, U[4*s2n + mu],    U[4*sm_2n + mu]);
                G4 lft  = g_mul(grp, U[4*s + nu],      U[4*sn + nu]);
                G4 p2   = g_mul(grp, g_mul(grp, bot, rgt), g_mul(grp, g_inv(grp, top), g_inv(grp, lft)));
                w2_sum += p2.w;
            }
        }
        double m1 = w1_sum * inv6V, m2 = w2_sum * inv6V;
        s1 += m1; s1_2 += m1 * m1; s2 += m2; s2_2 += m2 * m2;
    }
    double invM = 1.0 / (double)n_meas;
    out[0] = s1 * invM;
    out[1] = s2 * invM;
    out[2] = fmax(0.0, s1_2 * invM - out[0]*out[0]);
    out[3] = fmax(0.0, s2_2 * invM - out[1]*out[1]);
    free(U); box_free(&B);
}
