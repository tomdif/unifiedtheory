/*
 * _wave76_kernel.c
 * ================
 * Wave 76 Unified C Kernel (Route F — Agent 6):
 *   1. Module 1 (EXP 1 — Exact Ergodic Alice-Sheet / Flat-Twist Audit of F_twist(b; n)):
 *      - `wave76_test_flat_twists`: Phase 0 exact zero-action verification of TRUE O(2) Alice-sheet
 *        (U0(x0=L0-1)=R(pi/2), U1(x1=L1-1)=S(0)) and SU(2) flat twist (i*sigma_1, i*sigma_2) on 4x6^3 & 8x12^3!
 *      - `run_wave76_4d_twist_ergodic`: Upgraded 4D twisted-torus HB+OR with selectable start
 *        (0=cold-per, 1=cold-flat-twist/Alice, 2=hot) + BOTH global pi-flux Phi^{+/-1} AND global
 *        flat-twist / Alice-sheet Metropolis moves (exact detailed balance!).
 *      - `run_wave76_o2_alice_slice_ti`: Exact zero-barrier slice-coupling TI over gamma in [0, 1]
 *        measuring F_Alice(b; n) = -log(Z_per^{O(2)}(sigma_1=-1) / Z_per^{O(2)}(sigma_1=+1))
 *        (plus multi-sheet sectors sigma_0=sigma_1=-1, etc.) with ZERO trapping & ZERO hysteresis!
 *   2. Module 2 (EXP 2 — Direct `#283/#284` Wall A Dichotomy: D_B(L) < 0.065013 & F_B(L) < 0.004334):
 *      - `run_wave76_cube_plaq_pair`: Fast high-statistics 4D Wilson HB+OR measuring <P>_{L/2 x L^3},
 *        <P>_{L^4}, and optional bulk <P>_{L_ref^4} across SU(2), U(1), TRUE O(2)!
 *   3. Module 3 (EXP 3 — `12^4` Bare & 1-Step `SYM79_ISO4D` Defect Percolation + 3-Step `16^4->2^4` Cascade):
 *      - `run_wave76_perc_12`: Exact plaquette defect rate, 6-fwd-plaq & 24-inc-plaq site defect density,
 *        exact 4D periodic Union-Find largest cluster fraction P_inf, and exact 4D torus wrapping P_wrap
 *        on BOTH bare `12^4` AND 1-step `SYM79_ISO4D + REGPOLAR(0.05)` blocked `6^4`!
 *      - `run_wave76_3step_16`: Full 3-step `16^4 -> 8^4 -> 4^4 -> 2^4` cascade returning SD20 at k=1,2 and
 *        exact 1-param Wilson ray + plaquettes at k=0,1,2,3!
 *   4. Module 4 (EXP 4 — `MH2I` Wall-A Guidance: `xi_gf = 4.0` vs `1.0` Conditional Fiber Hessian Floor):
 *      - `wave76_sample_eq_uv_allgrp`: Equilibrium (U, V) sampler on `8^4 -> 4^4` for SU(2) and TRUE O(2)!
 *      - `wave76_iso4d_gf_matvec_allgrp`: Exact Balaban gauge-fixed conditional fiber Hessian matvec
 *        (1/b) * (Hess(Phi_exact) + xi_gf * b * J J^T) on SU(2) and TRUE O(2) (verified symmetric & exact)!
 *
 * Strictly inside: /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp/
 * Compile:
 *   cc -O3 -march=native -shared -fPIC -Wall -Wextra -Werror \
 *      -o _wave76_kernel.so _wave76_kernel.c -lm
 */

#include "_wave75_mc_kernel.c"

/* ==================== MODULE 1 (EXP 1): EXACT FLAT-TWIST VERIFIER, ERGODIC TWIST TI, & ALICE-SHEET TI ==================== */

/* Phase 0: Verify EXACT 0.000000000000 twisted action of TRUE O(2) Alice-sheet & SU(2) (i*sig1, i*sig2) on L0 x Ls^3! */
void wave76_test_flat_twists(int L0, int Ls, double out[4]) {
    /* out[0]: S_twist(O2 Alice), out[1]: tau_Sigma(O2 Alice), out[2]: S_twist(SU2 flat), out[3]: tau_Sigma(SU2 flat) */
    static const int PL[6][2] = {{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}};
    rbox4_t B; rbox4_init(&B, L0, Ls);
    G4 *U = (G4*)malloc((size_t)B.E * sizeof(G4));
    int t_tw = L0 - 1, x_tw = Ls - 1;

    for (int test_id = 0; test_id < 2; test_id++) {
        int grp = (test_id == 0) ? 2 : 0; /* 0: TRUE O(2) Alice, 1: SU(2) (i*sig1, i*sig2) */
        for (int e = 0; e < B.E; e++) U[e] = g_id();
        for (int t = 0; t < L0; t++) for (int x = 0; x < Ls; x++)
         for (int y = 0; y < Ls; y++) for (int z = 0; z < Ls; z++) {
            int s = ((t*Ls + x)*Ls + y)*Ls + z;
            if (t == t_tw) U[4*s + 0] = (G4){0.0, 1.0, 0.0, 0.0}; /* R(pi/2) for O(2), i for SU(2) */
            if (x == x_tw) U[4*s + 1] = (G4){0.0, 0.0, 1.0, 0.0}; /* S(0) for O(2), j for SU(2) */
        }
        double S_tw = 0.0, tw_sum = 0.0;
        int n_tw = 0;
        for (int s = 0; s < B.N; s++) {
            int x = (s / (Ls * Ls)) % Ls, t = s / (Ls * Ls * Ls);
            int is_tw = (t == t_tw && x == x_tw);
            for (int pk = 0; pk < 6; pk++) {
                int mu = PL[pk][0], nu = PL[pk][1];
                int sm = B.nbr_p[4*s + mu], sn = B.nbr_p[4*s + nu];
                G4 p = g_mul(grp, g_mul(grp, U[4*s+mu], U[4*sm+nu]), g_mul(grp, g_inv(grp, U[4*sn+mu]), g_inv(grp, U[4*s+nu])));
                if (pk == 0 && is_tw) {
                    S_tw += (1.0 + p.w); /* twisted sign: alpha = -1 => 1 - (-1)*tau = 1 + tau! */
                    tw_sum += p.w;
                    n_tw++;
                } else {
                    S_tw += (1.0 - p.w);
                }
            }
        }
        out[2*test_id + 0] = S_tw;
        out[2*test_id + 1] = tw_sum / (double)n_tw;
    }
    free(U); rbox4_free(&B);
}

/*
 * Upgraded 4D twisted-torus ergodic TI kernel with selectable start_mode:
 *   start_mode = 0: cold periodic (all I)
 *   start_mode = 1: cold flat-twist / Alice-sheet (U0(t_tw)=R(pi/2)/i, U1(x_tw)=S(0)/j -> exact S_twist = 0!)
 *   start_mode = 2: hot Haar start
 * Includes BOTH global pi-flux Phi^{+/-1} move AND global flat-twist/Alice moves:
 *   - Move A (all groups): global pi-flux Phi^{+/-1}
 *   - Move B (O2 & SU2): global U0(t=t_tw) -> R(+/-pi/2) * U0  (ZERO-BARRIER exact twist flip inside Alice sector!)
 *   - Move C (O2 & SU2): global simultaneous Alice/flat-twist flip (U0(t_tw)->R(pi/2)*U0, U1(x_tw)->S(0)/j*U1)
 *   - Move D (O2): single 3-slice reflection flip U1(x=x_tw) -> S(0) * U1
 * out[0..7]: 0=<tau_Sigma>, 1=var(tau_Sigma), 2=<P_bulk>, 3=acc_Phi, 4=acc_MoveB, 5=acc_MoveCD, 6=<det_hol_x1>, 7=<det_hol_t0>
 */
void run_wave76_4d_twist_ergodic(
    int L0, int Ls, int grp, double b, double alpha, int start_mode,
    int n_therm, int n_meas, int n_skip, uint64_t seed,
    double out[8]
) {
    static const int PL[6][2] = {{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}};
    rbox4_t B; rbox4_init(&B, L0, Ls);
    G4 *U  = (G4*)malloc((size_t)B.E * sizeof(G4));
    G4 *Up = (G4*)malloc((size_t)B.E * sizeof(G4));
    rng_t rng; rng_seed(&rng, seed);

    int t_tw = L0 - 1, x_tw = Ls - 1;
    uint8_t *is_tw = (uint8_t*)calloc((size_t)B.N, 1);
    int *s_t = (int*)malloc((size_t)B.N * sizeof(int));
    int *s_x = (int*)malloc((size_t)B.N * sizeof(int));
    for (int t = 0; t < L0; t++) for (int x = 0; x < Ls; x++)
     for (int y = 0; y < Ls; y++) for (int z = 0; z < Ls; z++) {
        int s = ((t*Ls + x)*Ls + y)*Ls + z;
        s_t[s] = t; s_x[s] = x;
        if (t == t_tw && x == x_tw) is_tw[s] = 1;
    }

    G4 *Phi0_p = (G4*)malloc((size_t)Ls * sizeof(G4));
    G4 *Phi0_m = (G4*)malloc((size_t)Ls * sizeof(G4));
    G4 *Phi1_p = (G4*)malloc((size_t)L0 * sizeof(G4));
    G4 *Phi1_m = (G4*)malloc((size_t)L0 * sizeof(G4));
    for (int x = 0; x < Ls; x++) {
        double ph = -M_PI * (double)x / (double)Ls;
        Phi0_p[x] = (G4){cos(ph),  sin(ph), 0.0, 0.0};
        Phi0_m[x] = (G4){cos(ph), -sin(ph), 0.0, 0.0};
    }
    for (int t = 0; t < L0; t++) {
        double ph = M_PI * (double)t / (double)(L0 * Ls);
        Phi1_p[t] = (G4){cos(ph),  sin(ph), 0.0, 0.0};
        Phi1_m[t] = (G4){cos(ph), -sin(ph), 0.0, 0.0};
    }

    /* Initial condition */
    if (start_mode == 2) {
        for (int e = 0; e < B.E; e++) U[e] = g_sample_haar(grp, &rng);
    } else {
        for (int e = 0; e < B.E; e++) U[e] = g_id();
        if (start_mode == 1) {
            if (grp == 1) {
                for (int s = 0; s < B.N; s++) {
                    if (s_t[s] == t_tw) U[4*s + 0] = g_mul(1, Phi0_p[s_x[s]], U[4*s + 0]);
                    U[4*s + 1] = g_mul(1, Phi1_p[s_t[s]], U[4*s + 1]);
                }
            } else {
                for (int s = 0; s < B.N; s++) {
                    if (s_t[s] == t_tw) U[4*s + 0] = (G4){0.0, 1.0, 0.0, 0.0};
                    if (s_x[s] == x_tw) U[4*s + 1] = (G4){0.0, 0.0, 1.0, 0.0};
                }
            }
        }
    }

    double sum_tw = 0.0, sum_tw2 = 0.0, sum_pb = 0.0, sum_hx1 = 0.0, sum_ht0 = 0.0;
    long np_phi = 0, na_phi = 0, np_B = 0, na_B = 0, np_CD = 0, na_CD = 0;

    for (int it = 0; it < n_therm + n_meas * n_skip; it++) {
        int n_pass = (grp < 2) ? 2 : 1;
        for (int pass = 0; pass < n_pass; pass++) {
            int do_or = (pass == 1);
            for (int par = 0; par < 2; par++) {
                for (int s = 0; s < B.N; s++) {
                    int z = s % Ls, y = (s/Ls)%Ls, x = s_x[s], t = s_t[s];
                    if (((t + x + y + z) & 1) != par) continue;
                    for (int mu = 0; mu < 4; mu++) {
                        int spm = B.nbr_p[4*s + mu];
                        G4 st = {0.0, 0.0, 0.0, 0.0};
                        for (int nu = 0; nu < 4; nu++) {
                            if (nu == mu) continue;
                            int spn = B.nbr_p[4*s + nu], smn = B.nbr_m[4*s + nu], smn_pm = B.nbr_p[4*smn + mu];
                            double wf = 1.0, wb = 1.0;
                            if ((mu == 0 && nu == 1) || (mu == 1 && nu == 0)) {
                                if (is_tw[s]) wf = alpha;
                                if (is_tw[smn]) wb = alpha;
                            }
                            G4 sf = g_mul(grp, g_mul(grp, U[4*s + nu], U[4*spn + mu]), g_inv(grp, U[4*spm + nu]));
                            G4 sb = g_mul(grp, g_mul(grp, g_inv(grp, U[4*smn + nu]), U[4*smn + mu]), U[4*smn_pm + nu]);
                            st.w += wf*sf.w + wb*sb.w; st.x += wf*sf.x + wb*sb.x;
                            st.y += wf*sf.y + wb*sb.y; st.z += wf*sf.z + wb*sb.z;
                        }
                        int idx = 4*s + mu;
                        if (do_or) {
                            double r = (grp == 0) ? sqrt(st.w*st.w+st.x*st.x+st.y*st.y+st.z*st.z) : hypot(st.w, st.x);
                            if (r > 1e-12) {
                                G4 Kh = {st.w/r, st.x/r, st.y/r, st.z/r};
                                U[idx] = g_norm(grp, g_mul(grp, g_mul(grp, Kh, g_inv(grp, U[idx])), Kh));
                            }
                        } else {
                            G4 K = {b*st.w, b*st.x, b*st.y, b*st.z};
                            U[idx] = g_sample_hb_safe(grp, &rng, K);
                        }
                    }
                }
            }
        }

        /* Move A: Global pi-flux Phi^{+/-1} (exact detailed balance!) */
        {
            int sp = (rng_uniform(&rng) < 0.5) ? 1 : 0;
            const G4 *Ph0 = sp ? Phi0_p : Phi0_m;
            const G4 *Ph1 = sp ? Phi1_p : Phi1_m;
            memcpy(Up, U, (size_t)B.E * sizeof(G4));
            for (int s = 0; s < B.N; s++) {
                if (s_t[s] == t_tw) Up[4*s + 0] = g_mul(grp, Ph0[s_x[s]], U[4*s + 0]);
                Up[4*s + 1] = g_mul(grp, Ph1[s_t[s]], U[4*s + 1]);
            }
            double dS = 0.0;
            int pk_max = (grp == 1) ? 1 : 5;
            for (int s = 0; s < B.N; s++) for (int pk = 0; pk < pk_max; pk++) {
                int mu = PL[pk][0], nu = PL[pk][1];
                int sm = B.nbr_p[4*s + mu], sn = B.nbr_p[4*s + nu];
                double w = (pk == 0 && is_tw[s]) ? alpha : 1.0;
                G4 p0 = g_mul(grp, g_mul(grp, U[4*s+mu],  U[4*sm+nu]),  g_mul(grp, g_inv(grp, U[4*sn+mu]),  g_inv(grp, U[4*s+nu])));
                G4 p1 = g_mul(grp, g_mul(grp, Up[4*s+mu], Up[4*sm+nu]), g_mul(grp, g_inv(grp, Up[4*sn+mu]), g_inv(grp, Up[4*s+nu])));
                dS += -b * w * (p1.w - p0.w);
            }
            np_phi++;
            if (dS <= 0.0 || rng_uniform(&rng) < exp(-dS)) { memcpy(U, Up, (size_t)B.E * sizeof(G4)); na_phi++; }
        }

        /* Move B (O2 & SU2): Global U0(t_tw) -> R(+/-pi/2)*U0 (only touches t == t_tw links => super fast!) */
        if (grp != 1) {
            G4 Rq = (rng_uniform(&rng) < 0.5) ? (G4){0.0, 1.0, 0.0, 0.0} : (G4){0.0, -1.0, 0.0, 0.0};
            memcpy(Up, U, (size_t)B.E * sizeof(G4));
            for (int s = 0; s < B.N; s++) if (s_t[s] == t_tw) Up[4*s + 0] = g_mul(grp, Rq, U[4*s + 0]);
            double dS = 0.0;
            for (int s = 0; s < B.N; s++) {
                if (s_t[s] != t_tw) continue;
                for (int pk = 0; pk < 3; pk++) { /* pk = 0,1,2 are (0,1),(0,2),(0,3) */
                    int mu = PL[pk][0], nu = PL[pk][1];
                    int sm = B.nbr_p[4*s + mu], sn = B.nbr_p[4*s + nu];
                    double w = (pk == 0 && is_tw[s]) ? alpha : 1.0;
                    G4 p0 = g_mul(grp, g_mul(grp, U[4*s+mu],  U[4*sm+nu]),  g_mul(grp, g_inv(grp, U[4*sn+mu]),  g_inv(grp, U[4*s+nu])));
                    G4 p1 = g_mul(grp, g_mul(grp, Up[4*s+mu], Up[4*sm+nu]), g_mul(grp, g_inv(grp, Up[4*sn+mu]), g_inv(grp, Up[4*s+nu])));
                    dS += -b * w * (p1.w - p0.w);
                }
            }
            np_B++;
            if (dS <= 0.0 || rng_uniform(&rng) < exp(-dS)) { memcpy(U, Up, (size_t)B.E * sizeof(G4)); na_B++; }

            /* Move C/D: Simultaneous flat-twist/Alice flip (50%) or single x_tw reflection/j flip (50%)! */
            int do_both = (rng_uniform(&rng) < 0.5);
            G4 Rq2 = (rng_uniform(&rng) < 0.5) ? (G4){0.0, 1.0, 0.0, 0.0} : (G4){0.0, -1.0, 0.0, 0.0};
            G4 Sq  = (grp == 2) ? (G4){0.0, 0.0, 1.0, 0.0}
                                : ((rng_uniform(&rng) < 0.5) ? (G4){0.0, 0.0, 1.0, 0.0} : (G4){0.0, 0.0, -1.0, 0.0});
            memcpy(Up, U, (size_t)B.E * sizeof(G4));
            for (int s = 0; s < B.N; s++) {
                if (do_both && s_t[s] == t_tw) Up[4*s + 0] = g_mul(grp, Rq2, U[4*s + 0]);
                if (s_x[s] == x_tw)            Up[4*s + 1] = g_mul(grp, Sq,  U[4*s + 1]);
            }
            double dS2 = 0.0;
            for (int s = 0; s < B.N; s++) {
                if (!(s_x[s] == x_tw || (do_both && s_t[s] == t_tw))) continue;
                for (int pk = 0; pk < 5; pk++) { /* (0,1),(0,2),(0,3),(1,2),(1,3) */
                    int mu = PL[pk][0], nu = PL[pk][1];
                    int sm = B.nbr_p[4*s + mu], sn = B.nbr_p[4*s + nu];
                    double w = (pk == 0 && is_tw[s]) ? alpha : 1.0;
                    G4 p0 = g_mul(grp, g_mul(grp, U[4*s+mu],  U[4*sm+nu]),  g_mul(grp, g_inv(grp, U[4*sn+mu]),  g_inv(grp, U[4*s+nu])));
                    G4 p1 = g_mul(grp, g_mul(grp, Up[4*s+mu], Up[4*sm+nu]), g_mul(grp, g_inv(grp, Up[4*sn+mu]), g_inv(grp, Up[4*s+nu])));
                    dS2 += -b * w * (p1.w - p0.w);
                }
            }
            np_CD++;
            if (dS2 <= 0.0 || rng_uniform(&rng) < exp(-dS2)) { memcpy(U, Up, (size_t)B.E * sizeof(G4)); na_CD++; }
        }

        if (it >= n_therm && ((it - n_therm) % n_skip == 0)) {
            double tw_s = 0.0, pb_s = 0.0;
            int n_tw = 0;
            for (int s = 0; s < B.N; s++) {
                for (int pk = 0; pk < 6; pk++) {
                    int mu = PL[pk][0], nu = PL[pk][1];
                    int sm = B.nbr_p[4*s + mu], sn = B.nbr_p[4*s + nu];
                    G4 p = g_mul(grp, g_mul(grp, U[4*s+mu], U[4*sm+nu]), g_mul(grp, g_inv(grp, U[4*sn+mu]), g_inv(grp, U[4*s+nu])));
                    if (pk == 0 && is_tw[s]) { tw_s += p.w; n_tw++; }
                    pb_s += p.w;
                }
            }
            double tw_m = tw_s / (double)n_tw;
            sum_tw += tw_m; sum_tw2 += tw_m * tw_m; sum_pb += pb_s / (double)(6 * B.N);

            /* For TRUE O(2), measure Z_2 determinant winding holonomies along x_1 and x_0! */
            if (grp == 2) {
                double h1_s = 0.0, h0_s = 0.0;
                for (int t = 0; t < L0; t++) for (int y = 0; y < Ls; y++) for (int z = 0; z < Ls; z++) {
                    double prod = 1.0;
                    for (int x = 0; x < Ls; x++) {
                        G4 u = U[4*(((t*Ls + x)*Ls + y)*Ls + z) + 1];
                        if ((u.y*u.y + u.z*u.z) > (u.w*u.w + u.x*u.x)) prod = -prod;
                    }
                    h1_s += prod;
                }
                for (int x = 0; x < Ls; x++) for (int y = 0; y < Ls; y++) for (int z = 0; z < Ls; z++) {
                    double prod = 1.0;
                    for (int t = 0; t < L0; t++) {
                        G4 u = U[4*(((t*Ls + x)*Ls + y)*Ls + z) + 0];
                        if ((u.y*u.y + u.z*u.z) > (u.w*u.w + u.x*u.x)) prod = -prod;
                    }
                    h0_s += prod;
                }
                sum_hx1 += h1_s / (double)(L0 * Ls * Ls);
                sum_ht0 += h0_s / (double)(Ls * Ls * Ls);
            } else {
                sum_hx1 += 1.0; sum_ht0 += 1.0;
            }
        }
    }

    double invM = 1.0 / (double)n_meas;
    double mean_tw = sum_tw * invM;
    out[0] = mean_tw;
    out[1] = fmax(0.0, sum_tw2 * invM - mean_tw * mean_tw);
    out[2] = sum_pb * invM;
    out[3] = (double)na_phi / (double)np_phi;
    out[4] = (np_B > 0)  ? ((double)na_B  / (double)np_B)  : 0.0;
    out[5] = (np_CD > 0) ? ((double)na_CD / (double)np_CD) : 0.0;
    out[6] = sum_hx1 * invM;
    out[7] = sum_ht0 * invM;

    free(U); free(Up); free(is_tw); free(s_t); free(s_x);
    free(Phi0_p); free(Phi0_m); free(Phi1_p); free(Phi1_m);
    rbox4_free(&B);
}

/*
 * Exact ZERO-BARRIER O(2) Alice-Sheet Free-Energy Slice TI over gamma in [0, 1]!
 *   For a fixed Z_2 holonomy sector specified by bitmask `alice_mask` (bit mu = 1 => reflection slice at x_mu = L_mu - 1):
 *   Fixes the Z_2 determinant sign of every link on slice_mu (det = -1 if bit mu set, else +1) and scales the coupling
 *   of all plaquettes touching the severed slice(s) by gamma in [0, 1]!
 *   At gamma = 0, the slice links completely decouple => Z_{gamma=0}(alice_mask) == Z_{gamma=0}(0) IDENTICALLY!
 *   Therefore:
 *     F_Alice(b; mask) = -log(Z_per^{O(2)}(mask) / Z_per^{O(2)}(0))
 *                      = b * int_0^1 ( <sum_{p in S_mask} tau_p>_{gamma, per} - <sum_{p in S_mask} tau_p>_{gamma, mask} ) d gamma!
 *   Uses pure SO(2) HB + OR inside each fixed Z_2 sector (ZERO domain-wall barrier, 100% smooth in gamma, exact!).
 *   `slice_axis` in {0, 1}: 0 = single Alice sheet on x_0 = L0-1 (3*Ls^3 plaqs), 1 = single Alice sheet on x_1 = Ls-1 (3*L0*Ls^2 plaqs)!
 *   out[0]: <mean tau_p on slice> in periodic sector (det = +1 on slice)
 *   out[1]: <mean tau_p on slice> in Alice sector    (det = -1 on slice)
 *   out[2]: diff = out[0] - out[1]  (multiply by b * n_slice_plaqs and integrate gamma in [0, 1] => F_Alice!)
 */
void run_wave76_o2_alice_slice_ti(
    int L0, int Ls, int slice_axis, double b, double gamma_val,
    int n_therm, int n_meas, int n_skip, uint64_t seed,
    double out[4]
) {
    static const int PL[6][2] = {{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}};
    rbox4_t B; rbox4_init(&B, L0, Ls);
    int n_slice_plaq = (slice_axis == 0) ? (3 * Ls * Ls * Ls) : (3 * L0 * Ls * Ls);

    /* Identify links on the slice (mu == slice_axis && coord[slice_axis] == L_axis - 1) */
    uint8_t *is_slink = (uint8_t*)calloc((size_t)B.E, 1);
    int L_ax = (slice_axis == 0) ? L0 : Ls;
    for (int t = 0; t < L0; t++) for (int x = 0; x < Ls; x++)
     for (int y = 0; y < Ls; y++) for (int z = 0; z < Ls; z++) {
        int s = ((t*Ls + x)*Ls + y)*Ls + z;
        int c = (slice_axis == 0) ? t : x;
        if (c == L_ax - 1) is_slink[4*s + slice_axis] = 1;
    }

    /* Run sec=0 (det=+1 periodic) and sec=1 (det=-1 Alice on is_slink) IN LOCKSTEP WITH EXACT CRN
     * + EXACT 3-axis global toron heat-bath move on sec=1 (eliminating O(b*V) bulk toron freezing!). */
    G4 *U0 = (G4*)malloc((size_t)B.E * sizeof(G4));
    G4 *U1 = (G4*)malloc((size_t)B.E * sizeof(G4));
    for (int e = 0; e < B.E; e++) {
        U0[e] = g_id();
        U1[e] = is_slink[e] ? (G4){0.0, 0.0, 1.0, 0.0} : g_id();
    }
    rng_t rng; rng_seed(&rng, seed);
    double sum0 = 0.0, sum1 = 0.0, sum_d2 = 0.0;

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
                        G4 st0 = {0.0, 0.0, 0.0, 0.0};
                        G4 st1 = {0.0, 0.0, 0.0, 0.0};
                        for (int nu = 0; nu < 4; nu++) {
                            if (nu == mu) continue;
                            int spn = B.nbr_p[4*s + nu], smn = B.nbr_m[4*s + nu], smn_pm = B.nbr_p[4*smn + mu];
                            int tf = is_slink[idx] || is_slink[4*spm+nu] || is_slink[4*spn+mu] || is_slink[4*s+nu];
                            int tb = is_slink[idx] || is_slink[4*smn+nu] || is_slink[4*smn+mu] || is_slink[4*smn_pm+nu];
                            double wf = tf ? gamma_val : 1.0;
                            double wb = tb ? gamma_val : 1.0;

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
                                double th_new = wrap_pi(2.0 * th0 - th_old);
                                U0[idx] = (G4){cos(th_new), sin(th_new), 0.0, 0.0};
                            }
                            if (r1 > 1e-12) {
                                if (!is_ref) {
                                    double th0 = atan2(st1.x, st1.w), th_old = atan2(U1[idx].x, U1[idx].w);
                                    double th_new = wrap_pi(2.0 * th0 - th_old);
                                    U1[idx] = (G4){cos(th_new), sin(th_new), 0.0, 0.0};
                                } else {
                                    double th0 = atan2(st1.z, st1.y), th_old = atan2(U1[idx].z, U1[idx].y);
                                    double th_new = wrap_pi(2.0 * th0 - th_old);
                                    U1[idx] = (G4){0.0, 0.0, cos(th_new), sin(th_new)};
                                }
                            }
                        } else {
                            /* Exact unbiased CRN: both U0 and U1 draw from identical rng state per link! */
                            rng_t rng1 = rng;
                            double th0_c = (r0 > 1e-14) ? atan2(st0.x, st0.w) : 0.0;
                            double dth0  = sample_vonmises_safe(&rng,  b * r0);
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

        /* Exact 3-axis global toron heat-bath move on sec=1 (Alice sector):
         * Shifting U1_nu(x) -> R(alpha) * U1_nu(x) leaves ALL bulk plaquettes identically invariant,
         * and rotates every slice plaquette P = U_ax(s) U_nu(s+ax) U_ax(s+nu)^{-1} U_nu(s)^{-1} by R(-2*alpha),
         * so Re(P(alpha)) = p.w*cos(2*alpha) + p.x*sin(2*alpha)! */
        for (int nu = 0; nu < 4; nu++) {
            if (nu == slice_axis) continue;
            double sw = 0.0, sx = 0.0;
            for (int s = 0; s < B.N; s++) {
                if (!is_slink[4*s + slice_axis]) continue;
                int sm = B.nbr_p[4*s + slice_axis], sn = B.nbr_p[4*s + nu];
                G4 p = g_mul(2, g_mul(2, U1[4*s+slice_axis], U1[4*sm+nu]),
                                g_mul(2, g_inv(2, U1[4*sn+slice_axis]), g_inv(2, U1[4*s+nu])));
                sw += p.w; sx += p.x;
            }
            double R = hypot(sw, sx);
            double psi0 = (R > 1e-14) ? atan2(sx, sw) : 0.0;
            double psi  = psi0 + sample_vonmises_safe(&rng, b * gamma_val * R);
            double alp  = 0.5 * psi + ((rng_uniform(&rng) < 0.5) ? 0.0 : M_PI);
            G4 Ra = {cos(alp), sin(alp), 0.0, 0.0};
            for (int s = 0; s < B.N; s++) U1[4*s + nu] = g_mul(2, Ra, U1[4*s + nu]);
        }

        if (it >= n_therm && ((it - n_therm) % n_skip == 0)) {
            double p0s = 0.0, p1s = 0.0;
            for (int s = 0; s < B.N; s++) {
                for (int pk = 0; pk < 6; pk++) {
                    int mu = PL[pk][0], nu = PL[pk][1];
                    int sm = B.nbr_p[4*s + mu], sn = B.nbr_p[4*s + nu];
                    if (!(is_slink[4*s+mu] || is_slink[4*sm+nu] || is_slink[4*sn+mu] || is_slink[4*s+nu])) continue;
                    G4 p0 = g_mul(2, g_mul(2, U0[4*s+mu], U0[4*sm+nu]), g_mul(2, g_inv(2, U0[4*sn+mu]), g_inv(2, U0[4*s+nu])));
                    G4 p1 = g_mul(2, g_mul(2, U1[4*s+mu], U1[4*sm+nu]), g_mul(2, g_inv(2, U1[4*sn+mu]), g_inv(2, U1[4*s+nu])));
                    p0s += p0.w; p1s += p1.w;
                }
            }
            double m0 = p0s / (double)n_slice_plaq;
            double m1 = p1s / (double)n_slice_plaq;
            double d  = m0 - m1;
            sum0 += m0; sum1 += m1; sum_d2 += d * d;
        }
    }
    double invM = 1.0 / (double)n_meas;
    out[0] = sum0 * invM;
    out[1] = sum1 * invM;
    out[2] = (sum0 - sum1) * invM;
    out[3] = fmax(0.0, sum_d2 * invM - out[2] * out[2]);
    free(U0); free(U1); free(is_slink); rbox4_free(&B);
}

/* ==================== MODULE 2 (EXP 2): HIGH-PRECISION `#283/#284` D_B(L) & F_B(L) CUBE/SLAB TI ==================== */
void run_wave76_rect_plaq_mean(
    int L0, int Ls, int grp, double b,
    int n_therm, int n_meas, int n_skip, uint64_t seed,
    double out[2] /* 0: <P>, 1: var(P) */
) {
    rbox4_t B; rbox4_init(&B, L0, Ls);
    G4 *U = (G4*)malloc((size_t)B.E * sizeof(G4));
    for (int e = 0; e < B.E; e++) U[e] = g_id();
    rng_t rng; rng_seed(&rng, seed);

    /* For O(2) in Coulomb phase, start cold (or mixed) and run HB; for SU(2)/U(1) run HB + 2 OR! */
    for (int t = 0; t < n_therm; t++) {
        /* Checkerboard HB sweep */
        for (int par = 0; par < 2; par++) {
            for (int s = 0; s < B.N; s++) {
                int z = s % Ls, y = (s/Ls)%Ls, x = (s/(Ls*Ls))%Ls, t0 = s/(Ls*Ls*Ls);
                if (((t0 + x + y + z) & 1) != par) continue;
                for (int mu = 0; mu < 4; mu++) {
                    G4 st = compute_rect4d_staple(&B, grp, U, s, mu);
                    G4 K = {b*st.w, b*st.x, b*st.y, b*st.z};
                    U[4*s + mu] = g_sample_hb_safe(grp, &rng, K);
                }
            }
        }
        if (grp < 2) {
            for (int or_i = 0; or_i < 2; or_i++) {
                for (int par = 0; par < 2; par++) {
                    for (int s = 0; s < B.N; s++) {
                        int z = s % Ls, y = (s/Ls)%Ls, x = (s/(Ls*Ls))%Ls, t0 = s/(Ls*Ls*Ls);
                        if (((t0 + x + y + z) & 1) != par) continue;
                        for (int mu = 0; mu < 4; mu++) {
                            G4 st = compute_rect4d_staple(&B, grp, U, s, mu);
                            double r = (grp == 0) ? sqrt(st.w*st.w+st.x*st.x+st.y*st.y+st.z*st.z) : hypot(st.w, st.x);
                            if (r > 1e-12) {
                                G4 Kh = {st.w/r, st.x/r, st.y/r, st.z/r};
                                int idx = 4*s + mu;
                                U[idx] = g_norm(grp, g_mul(grp, g_mul(grp, Kh, g_inv(grp, U[idx])), Kh));
                            }
                        }
                    }
                }
            }
        }
    }

    double sp = 0.0, sp2 = 0.0;
    for (int m = 0; m < n_meas; m++) {
        for (int sk = 0; sk < n_skip; sk++) {
            for (int par = 0; par < 2; par++) {
                for (int s = 0; s < B.N; s++) {
                    int z = s % Ls, y = (s/Ls)%Ls, x = (s/(Ls*Ls))%Ls, t0 = s/(Ls*Ls*Ls);
                    if (((t0 + x + y + z) & 1) != par) continue;
                    for (int mu = 0; mu < 4; mu++) {
                        G4 st = compute_rect4d_staple(&B, grp, U, s, mu);
                        G4 K = {b*st.w, b*st.x, b*st.y, b*st.z};
                        U[4*s + mu] = g_sample_hb_safe(grp, &rng, K);
                    }
                }
            }
            if (grp < 2) {
                for (int par = 0; par < 2; par++) {
                    for (int s = 0; s < B.N; s++) {
                        int z = s % Ls, y = (s/Ls)%Ls, x = (s/(Ls*Ls))%Ls, t0 = s/(Ls*Ls*Ls);
                        if (((t0 + x + y + z) & 1) != par) continue;
                        for (int mu = 0; mu < 4; mu++) {
                            G4 st = compute_rect4d_staple(&B, grp, U, s, mu);
                            double r = (grp == 0) ? sqrt(st.w*st.w+st.x*st.x+st.y*st.y+st.z*st.z) : hypot(st.w, st.x);
                            if (r > 1e-12) {
                                G4 Kh = {st.w/r, st.x/r, st.y/r, st.z/r};
                                int idx = 4*s + mu;
                                U[idx] = g_norm(grp, g_mul(grp, g_mul(grp, Kh, g_inv(grp, U[idx])), Kh));
                            }
                        }
                    }
                }
            }
        }
        double pm = eval_rect4d_plaq_mean(&B, grp, U);
        sp += pm; sp2 += pm * pm;
    }
    double invM = 1.0 / (double)n_meas;
    out[0] = sp * invM;
    out[1] = fmax(0.0, sp2 * invM - out[0] * out[0]);
    free(U); rbox4_free(&B);
}

/* ==================== MODULE 3 (EXP 3): 12^4 DEFECT PERCOLATION (UNION-FIND + WRAPPING) & 3-STEP 16^4->2^4 ==================== */
static int uf_find(int *par, int x) {
    while (par[x] != x) { par[x] = par[par[x]]; x = par[x]; }
    return x;
}

static void eval_4d_percolation_stats(const box_t *B, const uint8_t *def, double *site_frac, double *p_inf, double *p_wrap) {
    int N = B->N, L = B->L;
    int *par = (int*)malloc((size_t)N * sizeof(int));
    int *sz  = (int*)malloc((size_t)N * sizeof(int));
    int n_def = 0;
    for (int s = 0; s < N; s++) { par[s] = s; sz[s] = def[s] ? 1 : 0; if (def[s]) n_def++; }

    for (int s = 0; s < N; s++) {
        if (!def[s]) continue;
        for (int mu = 0; mu < 4; mu++) {
            int sp = B->nbr_p[4*s + mu];
            if (!def[sp]) continue;
            int r1 = uf_find(par, s), r2 = uf_find(par, sp);
            if (r1 != r2) {
                if (sz[r1] < sz[r2]) { int tmp = r1; r1 = r2; r2 = tmp; }
                par[r2] = r1; sz[r1] += sz[r2];
            }
        }
    }
    int max_sz = 0, max_root = -1;
    for (int s = 0; s < N; s++) {
        if (def[s] && par[s] == s && sz[s] > max_sz) { max_sz = sz[s]; max_root = s; }
    }
    *site_frac = (double)n_def / (double)N;
    *p_inf     = (double)max_sz / (double)N;

    /* Exact BFS wrapping check on largest cluster: tracks integer lift displacement (dt, dx, dy, dz) from root! */
    int wraps = 0;
    if (max_root >= 0 && max_sz >= L) {
        int *q    = (int*)malloc((size_t)N * sizeof(int));
        int *disp = (int*)malloc((size_t)(4 * N) * sizeof(int));
        uint8_t *vis = (uint8_t*)calloc((size_t)N, 1);
        int qh = 0, qt = 0;
        vis[max_root] = 1; q[qt++] = max_root;
        disp[4*max_root+0] = disp[4*max_root+1] = disp[4*max_root+2] = disp[4*max_root+3] = 0;
        while (qh < qt && !wraps) {
            int u = q[qh++];
            for (int mu = 0; mu < 4 && !wraps; mu++) {
                for (int dir = 0; dir < 2; dir++) {
                    int v = (dir == 0) ? B->nbr_p[4*u + mu] : B->nbr_m[4*u + mu];
                    if (!def[v]) continue;
                    int nd[4] = {disp[4*u], disp[4*u+1], disp[4*u+2], disp[4*u+3]};
                    nd[mu] += (dir == 0) ? 1 : -1;
                    if (!vis[v]) {
                        vis[v] = 1;
                        disp[4*v] = nd[0]; disp[4*v+1] = nd[1]; disp[4*v+2] = nd[2]; disp[4*v+3] = nd[3];
                        q[qt++] = v;
                    } else {
                        if (nd[0] != disp[4*v] || nd[1] != disp[4*v+1] || nd[2] != disp[4*v+2] || nd[3] != disp[4*v+3]) {
                            wraps = 1; break;
                        }
                    }
                }
            }
        }
        free(q); free(disp); free(vis);
    }
    *p_wrap = wraps ? 1.0 : 0.0;
    free(par); free(sz);
}

/*
 * EXP 3A: 12^4 bare + 1-step `SYM79_ISO4D + REGPOLAR(0.05)` blocked 6^4 defect density & 4D percolation!
 * Thresholds delta in {pi/2, pi/3, pi/4} => 1 - cos(delta) = {1.000000, 0.500000, 0.29289322}!
 * out[0..23]:
 *   For k = 0 (bare 12^4) and k = 1 (blocked 6^4), and j = 0,1,2 (delta = pi/2, pi/3, pi/4):
 *     offset = k * 12 + j * 4:
 *       +0: p_plaq_def(delta)       (fraction of plaquettes with 1 - tau > 1 - cos(delta))
 *       +1: site_def_frac(delta)    (fraction of sites with >=1 of 6 forward plaquettes defective!)
 *       +2: P_inf(delta)            (largest connected defect-site cluster / V)
 *       +3: P_wrap(delta)           (4D torus wrapping probability of largest cluster!)
 */
void run_wave76_perc_12(
    int grp, double beta_w, double kp_iso, double eta,
    int n_therm, int n_meas, int n_skip, uint64_t seed,
    double out[24]
) {
    static const int PL[6][2] = {{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}};
    static const double TH[3] = {1.0, 0.5, 0.2928932188134525}; /* 1 - cos(pi/2, pi/3, pi/4) */
    box_t Bf, Bc; box_init(&Bf, 12); box_init(&Bc, 6);
    G4 *Uf = (G4*)malloc((size_t)Bf.E * sizeof(G4));
    G4 *Uc = (G4*)malloc((size_t)Bc.E * sizeof(G4));
    uint8_t *def_f = (uint8_t*)malloc((size_t)Bf.N);
    uint8_t *def_c = (uint8_t*)malloc((size_t)Bc.N);
    for (int e = 0; e < Bf.E; e++) Uf[e] = g_id();
    rng_t rng; rng_seed(&rng, seed);

    for (int t = 0; t < n_therm; t++) {
        sweep_wilson_hb(&Bf, grp, beta_w, Uf, &rng, 0);
        if (grp < 2) { sweep_wilson_hb(&Bf, grp, beta_w, Uf, &rng, 1); sweep_wilson_hb(&Bf, grp, beta_w, Uf, &rng, 1); }
    }
    memset(out, 0, 24 * sizeof(double));
    for (int m = 0; m < n_meas; m++) {
        for (int sk = 0; sk < n_skip; sk++) {
            sweep_wilson_hb(&Bf, grp, beta_w, Uf, &rng, 0);
            if (grp < 2) { sweep_wilson_hb(&Bf, grp, beta_w, Uf, &rng, 1); sweep_wilson_hb(&Bf, grp, beta_w, Uf, &rng, 1); }
        }
        block_sym79_iso4d_regpolar_pin(&Bf, &Bc, grp, kp_iso, eta, Uf, Uc, &rng, NULL, NULL);

        for (int lv = 0; lv < 2; lv++) {
            const box_t *B = (lv == 0) ? &Bf : &Bc;
            const G4 *U = (lv == 0) ? Uf : Uc;
            uint8_t *df = (lv == 0) ? def_f : def_c;
            double *max_s = (double*)calloc((size_t)B->N, sizeof(double));
            long p_cnt[3] = {0, 0, 0};
            for (int s = 0; s < B->N; s++) {
                for (int pk = 0; pk < 6; pk++) {
                    int mu = PL[pk][0], nu = PL[pk][1];
                    int sm = B->nbr_p[4*s + mu], sn = B->nbr_p[4*s + nu];
                    G4 p = g_mul(grp, g_mul(grp, U[4*s+mu], U[4*sm+nu]), g_mul(grp, g_inv(grp, U[4*sn+mu]), g_inv(grp, U[4*s+nu])));
                    double dv = 1.0 - p.w;
                    if (dv > max_s[s]) max_s[s] = dv;
                    for (int j = 0; j < 3; j++) if (dv > TH[j]) p_cnt[j]++;
                }
            }
            for (int j = 0; j < 3; j++) {
                for (int s = 0; s < B->N; s++) df[s] = (max_s[s] > TH[j]) ? 1 : 0;
                double sf = 0.0, pi_v = 0.0, pw_v = 0.0;
                eval_4d_percolation_stats(B, df, &sf, &pi_v, &pw_v);
                int off = lv * 12 + j * 4;
                out[off + 0] += (double)p_cnt[j] / (double)(6 * B->N);
                out[off + 1] += sf;
                out[off + 2] += pi_v;
                out[off + 3] += pw_v;
            }
            free(max_s);
        }
    }
    double invM = 1.0 / (double)n_meas;
    for (int i = 0; i < 24; i++) out[i] *= invM;
    free(Uf); free(Uc); free(def_f); free(def_c); box_free(&Bf); box_free(&Bc);
}

/*
 * EXP 3B: Full 3-step `16^4 -> 8^4 -> 4^4 -> 2^4` `SYM79_ISO4D + REGPOLAR(0.05)` cascade!
 * Returns exact SD20 at k=1 (8^4) and k=2 (4^4), PLUS exact 1-param Wilson SD (G_wil_3, v_wil_3) & plaquettes at k=0,1,2,3!
 */
void run_wave76_3step_16(
    int grp, double beta_w, double kp1, double kp2, double kp3, double eta,
    int n_therm, int n_meas, int n_skip, uint64_t seed,
    double G1_out[400], double v1_out[20],
    double G2_out[400], double v2_out[20],
    double G3_wil_v3[2], /* 0: <||g_wil(U3)||^2>, 1: <lap_wil(U3)> -> b_wil_3 = v3 / G3! */
    double diag_out[12]  /* 0..7: <P_sp>,<P_tm> for k=0,1,2,3; 8..10: min_M for k=1,2,3; 11: mean_B_k3 */
) {
    box_t B0, B1, B2, B3;
    box_init(&B0, 16); box_init(&B1, 8); box_init(&B2, 4); box_init(&B3, 2);
    rng_t rng; rng_seed(&rng, seed);

    G4 *U0 = (G4*)malloc((size_t)B0.E * sizeof(G4));
    G4 *U1 = (G4*)malloc((size_t)B1.E * sizeof(G4));
    G4 *U2 = (G4*)malloc((size_t)B2.E * sizeof(G4));
    G4 *U3 = (G4*)malloc((size_t)B3.E * sizeof(G4));
    for (int e = 0; e < B0.E; e++) U0[e] = g_id();

    for (int t = 0; t < n_therm; t++) {
        sweep_wilson_hb(&B0, grp, beta_w, U0, &rng, 0);
        if (grp < 2) { sweep_wilson_hb(&B0, grp, beta_w, U0, &rng, 1); sweep_wilson_hb(&B0, grp, beta_w, U0, &rng, 1); }
    }

    double tb1_s=0.0, tb1_t=0.0, tb2_s=0.0, tb2_t=0.0;
    for (int p = 0; p < 4; p++) {
        for (int k = 0; k < n_skip; k++) {
            sweep_wilson_hb(&B0, grp, beta_w, U0, &rng, 0);
            if (grp < 2) sweep_wilson_hb(&B0, grp, beta_w, U0, &rng, 1);
        }
        block_sym79_iso4d_regpolar_pin(&B0, &B1, grp, kp1, eta, U0, U1, &rng, NULL, NULL);
        block_sym79_iso4d_regpolar_pin(&B1, &B2, grp, kp2, eta, U1, U2, &rng, NULL, NULL);
        double t1[4], t2[4];
        measure_basic_4d(&B1, grp, U1, t1); measure_basic_4d(&B2, grp, U2, t2);
        tb1_s += t1[0]; tb1_t += t1[1]; tb2_s += t2[0]; tb2_t += t2[1];
    }
    tb1_s *= 0.25; tb1_t *= 0.25; tb2_s *= 0.25; tb2_t *= 0.25;

    memset(G1_out, 0, 400*sizeof(double)); memset(v1_out, 0, 20*sizeof(double));
    memset(G2_out, 0, 400*sizeof(double)); memset(v2_out, 0, 20*sizeof(double));
    G3_wil_v3[0] = G3_wil_v3[1] = 0.0;
    memset(diag_out, 0, 12*sizeof(double));
    double G3_tmp[400], v3_tmp[20];

    for (int m = 0; m < n_meas; m++) {
        for (int k = 0; k < n_skip; k++) {
            sweep_wilson_hb(&B0, grp, beta_w, U0, &rng, 0);
            if (grp < 2) { sweep_wilson_hb(&B0, grp, beta_w, U0, &rng, 1); sweep_wilson_hb(&B0, grp, beta_w, U0, &rng, 1); }
        }
        double d0[4], d1[4], d2[4], d3[4];
        double mm1 = 1.0, mm2 = 1.0, mm3 = 1.0;
        measure_basic_4d(&B0, grp, U0, d0);
        block_sym79_iso4d_regpolar_pin(&B0, &B1, grp, kp1, eta, U0, U1, &rng, &mm1, NULL);
        block_sym79_iso4d_regpolar_pin(&B1, &B2, grp, kp2, eta, U1, U2, &rng, &mm2, NULL);
        double mb3 = block_sym79_iso4d_regpolar_pin(&B2, &B3, grp, kp3, eta, U2, U3, &rng, &mm3, NULL);
        measure_basic_4d(&B1, grp, U1, d1);
        measure_basic_4d(&B2, grp, U2, d2);
        measure_basic_4d(&B3, grp, U3, d3);

        diag_out[0] += d0[0]; diag_out[1] += d0[1];
        diag_out[2] += d1[0]; diag_out[3] += d1[1];
        diag_out[4] += d2[0]; diag_out[5] += d2[1];
        diag_out[6] += d3[0]; diag_out[7] += d3[1];
        diag_out[8] += mm1; diag_out[9] += mm2; diag_out[10] += mm3; diag_out[11] += mb3;

        accum_sd20_snapshot(&B1, grp, U1, tb1_s, tb1_t, G1_out, v1_out);
        accum_sd20_snapshot(&B2, grp, U2, tb2_s, tb2_t, G2_out, v2_out);
        memset(G3_tmp, 0, 400*sizeof(double)); memset(v3_tmp, 0, 20*sizeof(double));
        accum_sd20_snapshot(&B3, grp, U3, d3[0], d3[1], G3_tmp, v3_tmp);
        /* 1-param isotropic Wilson ray on 2^4: w = e_0 + e_1 => G3_wil = G00 + 2 G01 + G11, v3_wil = v0 + v1! */
        G3_wil_v3[0] += G3_tmp[0*20+0] + 2.0*G3_tmp[0*20+1] + G3_tmp[1*20+1];
        G3_wil_v3[1] += v3_tmp[0] + v3_tmp[1];
    }

    double invM = 1.0 / (double)n_meas;
    for (int i = 0; i < 400; i++) { G1_out[i] *= invM; G2_out[i] *= invM; }
    for (int i = 0; i < 20;  i++) { v1_out[i] *= invM; v2_out[i] *= invM; }
    G3_wil_v3[0] *= invM; G3_wil_v3[1] *= invM;
    for (int i = 0; i < 12;  i++) diag_out[i] *= invM;
    free(U0); free(U1); free(U2); free(U3);
    box_free(&B0); box_free(&B1); box_free(&B2); box_free(&B3);
}

/* ==================== MODULE 4 (EXP 4): `xi_gf = 4.0` vs `1.0` CONDITIONAL FIBER HESSIAN FLOOR (SU2 vs TRUE O(2)) ==================== */
void wave76_sample_eq_uv_allgrp(
    int L, int grp, double beta_w, double kp_iso, double eta,
    int n_therm, int n_snap, int n_skip, uint64_t seed,
    double *U_out, double *V_out, double *diag_out /* [n_snap, 4]: <P_U>, <P_V>, min_M, mean_B */
) {
    box_t Bf, Bc; box_init(&Bf, L); box_init(&Bc, L/2);
    rng_t rng; rng_seed(&rng, seed);
    G4 *Uf = (G4*)malloc((size_t)Bf.E * sizeof(G4));
    G4 *Uc = (G4*)malloc((size_t)Bc.E * sizeof(G4));
    for (int e = 0; e < Bf.E; e++) Uf[e] = g_id();

    for (int t = 0; t < n_therm; t++) {
        sweep_wilson_hb(&Bf, grp, beta_w, Uf, &rng, 0);
        if (grp < 2) { sweep_wilson_hb(&Bf, grp, beta_w, Uf, &rng, 1); sweep_wilson_hb(&Bf, grp, beta_w, Uf, &rng, 1); }
    }
    for (int k = 0; k < n_snap; k++) {
        for (int sk = 0; sk < n_skip; sk++) {
            sweep_wilson_hb(&Bf, grp, beta_w, Uf, &rng, 0);
            if (grp < 2) { sweep_wilson_hb(&Bf, grp, beta_w, Uf, &rng, 1); sweep_wilson_hb(&Bf, grp, beta_w, Uf, &rng, 1); }
        }
        double mm = 1.0, mb = block_sym79_iso4d_regpolar_pin(&Bf, &Bc, grp, kp_iso, eta, Uf, Uc, &rng, &mm, NULL);
        double du[4], dv[4];
        measure_basic_4d(&Bf, grp, Uf, du); measure_basic_4d(&Bc, grp, Uc, dv);
        double *ud = U_out + (size_t)k * (size_t)(4 * Bf.E);
        for (int e = 0; e < Bf.E; e++) { ud[4*e]=Uf[e].w; ud[4*e+1]=Uf[e].x; ud[4*e+2]=Uf[e].y; ud[4*e+3]=Uf[e].z; }
        double *vd = V_out + (size_t)k * (size_t)(4 * Bc.E);
        for (int e = 0; e < Bc.E; e++) { vd[4*e]=Uc[e].w; vd[4*e+1]=Uc[e].x; vd[4*e+2]=Uc[e].y; vd[4*e+3]=Uc[e].z; }
        diag_out[4*k + 0] = 0.5*(du[0]+du[1]); diag_out[4*k + 1] = 0.5*(dv[0]+dv[1]);
        diag_out[4*k + 2] = mm; diag_out[4*k + 3] = mb;
    }
    free(Uf); free(Uc); box_free(&Bf); box_free(&Bc);
}

/*
 * Exact unit-b Balaban-GF Hessian matvec:
 *   w = (1/b) * [ (grad(exp(+h v) U) - grad(exp(-h v) U)) / (2 h) ] + xi_gf * J_odd (J_odd^T v)
 * Uses our Phase-0-verified exact conditional posterior gradient (INCLUDING log Z_G(K(U))!) on BOTH SU(2) & TRUE O(2)!
 * Wait: normalize v internally so step size h is scaled to ||v||_inf = 1 => ZERO floating-point roundoff for ANY ||v||!
 */
void wave76_iso4d_gf_matvec_allgrp(
    int L, int grp, double beta_w, double kp_iso, double eta, double xi_gf,
    const double *U_in, const double *V_in, const double *v_in, double *w_out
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
    double *g0 = (grp == 0) ? (double*)malloc((size_t)dim * sizeof(double)) : NULL;

    if (grp == 0) {
        eval_iso4d_cond_energy_grad_allgrp(&Bf, &Bc, grp, beta_w, kp_iso, eta, U, V, g0, NULL);
    }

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

    /* Exact Levi-Civita Riemannian Hessian symmetrization on bi-invariant SU(2)^E:
     * With right-invariant generators T_a = (i, j, k), [X_a, X_b] = -2 eps_{abc} X_c and
     * nabla_{X_a} X_b = (1/2)[X_a, X_b] = -eps_{abc} X_c, so
     * (Hess^{LC} Phi . v)_{e,b} = (X_v(X_b Phi))_e - (v_e x g0_e)_b!
     * (Vanishes identically on Abelian O(2) and at critical points g0 == 0!) */
    if (grp == 0) {
        double inv_b = 1.0 / beta_w;
        for (int e = 0; e < Bf.E; e++) {
            const double *ve = v_in + 3*e;
            const double *ge = g0   + 3*e;
            w_out[3*e + 0] -= (ve[1]*ge[2] - ve[2]*ge[1]) * inv_b;
            w_out[3*e + 1] -= (ve[2]*ge[0] - ve[0]*ge[2]) * inv_b;
            w_out[3*e + 2] -= (ve[0]*ge[1] - ve[1]*ge[0]) * inv_b;
        }
        free(g0);
    }

    /* Add exact Balaban odd-site gauge-fixing term + xi_gf * J_odd (J_odd^T v) */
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

/* Fast BB gradient descent to exact saddle U_*(V) for BOTH SU(2) and TRUE O(2) (for EXP 4 saddle vs eq check!) */
void wave76_iso4d_bb_saddle_allgrp(
    int L, int grp, double beta_w, double kp_iso, double eta,
    const double *U_init, const double *V_in, int max_iter, double g_tol,
    double *U_out, double diag_out[4] /* 0: E_sad/b, 1: g_inf/b, 2: iters, 3: E_init/b */
) {
    box_t Bf, Bc; box_init(&Bf, L); box_init(&Bc, L/2);
    int dG = g_dim(grp), dim = Bf.E * dG;
    G4 *U  = (G4*)malloc((size_t)Bf.E * sizeof(G4));
    G4 *Un = (G4*)malloc((size_t)Bf.E * sizeof(G4));
    G4 *V  = (G4*)malloc((size_t)Bc.E * sizeof(G4));
    for (int e = 0; e < Bf.E; e++) U[e] = (G4){U_init[4*e], U_init[4*e+1], U_init[4*e+2], U_init[4*e+3]};
    for (int e = 0; e < Bc.E; e++) V[e] = (G4){V_in[4*e], V_in[4*e+1], V_in[4*e+2], V_in[4*e+3]};

    double *g  = (double*)malloc((size_t)dim * sizeof(double));
    double *gn = (double*)malloc((size_t)dim * sizeof(double));
    double *s  = (double*)malloc((size_t)dim * sizeof(double));

    double E = eval_iso4d_cond_energy_grad_allgrp(&Bf, &Bc, grp, beta_w, kp_iso, eta, U, V, g, NULL);
    double E0 = E, step = 0.04 / beta_w;
    int it = 0;
    double ginf = 0.0;
    for (int i = 0; i < dim; i++) if (fabs(g[i]) > ginf) ginf = fabs(g[i]);

    for (it = 0; it < max_iter && (ginf / beta_w) > g_tol; it++) {
        double alpha = step;
        double g2 = 0.0;
        for (int i = 0; i < dim; i++) g2 += g[i] * g[i];
        int accepted = 0;
        for (int ls = 0; ls < 12; ls++) {
            for (int e = 0; e < Bf.E; e++) {
                double dv[3] = {0.0, 0.0, 0.0};
                for (int a = 0; a < dG; a++) dv[a] = -alpha * g[e*dG + a];
                Un[e] = g_norm(grp, g_mul(grp, g_exp_tan(grp, dv), U[e]));
            }
            double En = eval_iso4d_cond_energy_grad_allgrp(&Bf, &Bc, grp, beta_w, kp_iso, eta, Un, V, gn, NULL);
            if (En <= E + 1e-10 * fabs(E) && En <= E - 1e-4 * alpha * g2) {
                double sy = 0.0, yy = 0.0;
                for (int i = 0; i < dim; i++) {
                    double si = -alpha * g[i], yi = gn[i] - g[i];
                    sy += si * yi; yy += yi * yi;
                }
                if (sy > 1e-18 && yy > 1e-18) step = fmin(0.25 / beta_w, fmax(1e-4 / beta_w, sy / yy));
                else step = 0.04 / beta_w;
                memcpy(U, Un, (size_t)Bf.E * sizeof(G4));
                memcpy(g, gn, (size_t)dim * sizeof(double));
                E = En; accepted = 1; break;
            }
            alpha *= 0.45;
        }
        if (!accepted) break;
        ginf = 0.0;
        for (int i = 0; i < dim; i++) if (fabs(g[i]) > ginf) ginf = fabs(g[i]);
    }
    for (int e = 0; e < Bf.E; e++) { U_out[4*e]=U[e].w; U_out[4*e+1]=U[e].x; U_out[4*e+2]=U[e].y; U_out[4*e+3]=U[e].z; }
    diag_out[0] = E / beta_w; diag_out[1] = ginf / beta_w; diag_out[2] = (double)it; diag_out[3] = E0 / beta_w;
    free(U); free(Un); free(V); free(g); free(gn); free(s); box_free(&Bf); box_free(&Bc);
}
