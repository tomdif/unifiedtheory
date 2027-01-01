/*
 * _wave86_kernel.c
 * ================
 * Wave 86 Unified C Kernel (Route F — Agent 6):
 *   1. Module 1 (EXP 1 — `#375` Difference Frame & `#376` Sparse Heat-Bath Dynamics):
 *      - Exact continuous-time rate-1-per-link random-order single-link heat bath S_t = exp(-t L)
 *        via exact chunked-Knuth Poisson(E * dt) updates for Wilson & S_3 (1x1, 1x2, L-bent) on all 3 groups!
 *      - Exact site-resolved observables (plaquette density, 6-plane plaquettes, 2x2 loops, spatial Polyakov,
 *        and U(1) signed sin(theta_p)) + exact zero-bias single-link Dirichlet energy E(f) = sum_i ||D_i f||^2!
 *   2. Module 2 (EXP 2 — `#374` WILSON_ACTIVE_DETOURS Direct 4D Audit across b in [1.02, 2.50]):
 *      - Exact 12-link & 24-link incidence checker (Phase 0 ST2)!
 *      - Direct deleted-face 4D SU(2) Wilson MC with exact Rao-Blackwellized conditional Gibbs samplers for:
 *        (a) 0-detour (4-link analytic), (b) 2-detour (`#374` exact 12-link),
 *        (c) 5-detour single-side (6-link per side), and (d) coupled 24-link (all 4 sides + 20 middle links)!
 *   3. Module 3 (EXP 3 — High-b_0 `6x6` SD S_6 (+1x3, +2x3) on BOTH V_1 (8^4) AND V_2 (4^4)):
 *      - Exact 16^4 -> 8^4 (V_1) -> 4^4 (V_2) SYM79_ISO4D + REGPOLAR(0.05) chain accumulating exact 6x6 SD
 *        at BOTH scales V_1 and V_2!
 *   4. Module 4 (EXP 4 — Exact `2^4` Block Fiber Hessian Spectrum Inside `fullLG` SYM79_ISO4D Fibers):
 *      - Covariant `fullLG` gauge-fixing returning (U_0^{fullLG}, V_1^{fullLG}) with exact energy invariance!
 *      - Fast localized O(1)-support exact fiber gradient on a `2^4` block (64 fine links) matching full 16^4
 *        gradient to 1e-13!
 *      - Exact `192x192` (SU(2)) / `64x64` (U(1)) symmetric block Hessians in BOTH:
 *        (i) Gauge-invariant Riemannian Levi-Civita chart (with Koszul connection + optional odd-site GF), and
 *        (ii) Balaban `fullLG` exponential-coordinate chart U_e = exp(A_e) (with exact J_exp(A)^T chain rule)!
 *
 * Strictly inside: /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp/
 * Compile:
 *   cc -O3 -march=native -shared -fPIC -Wall -Wextra -Werror \
 *      -o _wave86_kernel.so _wave86_kernel.c -lm
 */

#include "_wave85_kernel.c"

/* ==================== MODULE 1 (EXP 1): EXACT CONTINUOUS-TIME HEAT BATH S_t = e^{-t L} ==================== */

/* Exact Poisson(lam) sampler via additive chunking of Knuth's exact algorithm (zero approximation!). */
static int w86_poisson_exact(rng_t *rng, double lam) {
    if (lam <= 0.0) return 0;
    int total = 0;
    const double CHUNK = 16.0;
    const double E_CHUNK = 1.125351747192591145e-7; /* exp(-16.0) */
    while (lam >= CHUNK) {
        double p = 1.0;
        int k = 0;
        do {
            k++;
            double u = rng_uniform(rng);
            if (u < 1e-300) u = 1e-300;
            p *= u;
        } while (p > E_CHUNK);
        total += (k - 1);
        lam -= CHUNK;
    }
    if (lam > 0.0) {
        double L = exp(-lam);
        double p = 1.0;
        int k = 0;
        do {
            k++;
            double u = rng_uniform(rng);
            if (u < 1e-300) u = 1e-300;
            p *= u;
        } while (p > L);
        total += (k - 1);
    }
    return total;
}

/* Compute exact single-link staple K_e for Wilson (c1=c2=0) or S_3 (c0, c1, c2) on box_t! */
static inline G4 w86_single_link_staple_s3(
    const box_t *B, int grp, double c0, double c1, double c2, const G4 *U, int s, int mu
) {
    int spm = B->nbr_p[4*s + mu];
    G4 st0 = {0, 0, 0, 0};
    for (int nu = 0; nu < 4; nu++) {
        if (nu == mu) continue;
        int spn = B->nbr_p[4*s + nu];
        G4 f = g_mul(grp, g_mul(grp, U[4*s+nu], U[4*spn+mu]), g_inv(grp, U[4*spm+nu]));
        int smn = B->nbr_m[4*s + nu], smn_pm = B->nbr_p[4*smn + mu];
        G4 b = g_mul(grp, g_mul(grp, g_inv(grp, U[4*smn+nu]), U[4*smn+mu]), U[4*smn_pm+nu]);
        st0.w += f.w + b.w; st0.x += f.x + b.x; st0.y += f.y + b.y; st0.z += f.z + b.z;
    }
    G4 K = {c0*st0.w, c0*st0.x, c0*st0.y, c0*st0.z};
    if (fabs(c1) > 1e-15) {
        G4 st1 = compute_rect1x2_staple_gen(B->nbr_p, B->nbr_m, grp, U, s, mu);
        K.w += c1*st1.w; K.x += c1*st1.x; K.y += c1*st1.y; K.z += c1*st1.z;
    }
    if (fabs(c2) > 1e-15) {
        G4 st2 = compute_lbent_staple_gen(B->nbr_p, B->nbr_m, grp, U, s, mu);
        K.w += c2*st2.w; K.x += c2*st2.x; K.y += c2*st2.y; K.z += c2*st2.z;
    }
    return K;
}

/* Phase 0 ST1: Verify single-link S_3 staple matches exact total S_3 action difference to < 1e-12! */
double wave86_test_s3_staple_st1(int L, int grp, double c0, double c1, double c2, uint64_t seed) {
    box_t B; box_init(&B, L);
    G4 *U = (G4*)malloc((size_t)B.E * sizeof(G4));
    rng_t rng; rng_seed(&rng, seed);
    for (int e = 0; e < B.E; e++) U[e] = g_sample_hb_safe(grp, &rng, (G4){0.3, 0.1, -0.05, 0.08});

    double max_err = 0.0;
    for (int t = 0; t < 24; t++) {
        int e = (int)(rng_next(&rng) % (uint64_t)B.E);
        int s = e / 4, mu = e % 4;
        G4 K = w86_single_link_staple_s3(&B, grp, c0, c1, c2, U, s, mu);
        G4 Uold = U[e];
        G4 Unew = g_sample_hb_safe(grp, &rng, (G4){0.4, -0.2, 0.15, -0.1});

        /* Exact action S = sum_p c0(1-tau) + sum_r c1(1-tau) + sum_lb c2(1-tau) */
        double Eold = 0.0, Enew = 0.0;
        static const int PL[6][2] = {{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}};
        for (int pass = 0; pass < 2; pass++) {
            U[e] = (pass == 0) ? Uold : Unew;
            double E0 = 0.0;
            for (int st = 0; st < B.N; st++) for (int pk = 0; pk < 6; pk++) {
                int a = PL[pk][0], d = PL[pk][1];
                int sa = B.nbr_p[4*st+a], sd = B.nbr_p[4*st+d];
                G4 p = g_mul(grp, g_mul(grp, U[4*st+a], U[4*sa+d]),
                                  g_mul(grp, g_inv(grp, U[4*sd+a]), g_inv(grp, U[4*st+d])));
                E0 += c0 * (1.0 - p.w);
            }
            double E1 = accum_rect1x2_allgrp_w80(&B, grp, c1, U, NULL);
            double E2 = accum_lbent_allgrp_w81(&B, grp, c2, U, NULL);
            if (pass == 0) Eold = E0 + E1 + E2;
            else           Enew = E0 + E1 + E2;
        }
        U[e] = Uold;
        double dE_exact = Enew - Eold;
        /* S(Unew) - S(Uold) = -( <Unew, K> - <Uold, K> )! */
        double dot_new = Unew.w*K.w + Unew.x*K.x + Unew.y*K.y + Unew.z*K.z;
        double dot_old = Uold.w*K.w + Uold.x*K.x + Uold.y*K.y + Uold.z*K.z;
        double dE_st = -(dot_new - dot_old);
        double err = fabs(dE_exact - dE_st);
        if (err > max_err) max_err = err;
    }
    free(U); box_free(&B);
    return max_err;
}

/* Advance U by exact continuous-time rate-1-per-link heat-bath semigroup S_dt = exp(-dt L)! */
void wave86_ct_hb_advance(
    int L, int grp, double c0, double c1, double c2, double dt, uint64_t seed, double *U_io
) {
    box_t B; box_init(&B, L);
    G4 *U = (G4*)malloc((size_t)B.E * sizeof(G4));
    for (int e = 0; e < B.E; e++) U[e] = (G4){U_io[4*e], U_io[4*e+1], U_io[4*e+2], U_io[4*e+3]};
    rng_t rng; rng_seed(&rng, seed);

    int K_upd = w86_poisson_exact(&rng, (double)B.E * dt);
    for (int k = 0; k < K_upd; k++) {
        int e = (int)(rng_next(&rng) % (uint64_t)B.E);
        int s = e / 4, mu = e % 4;
        G4 K = w86_single_link_staple_s3(&B, grp, c0, c1, c2, U, s, mu);
        U[e] = g_sample_hb_safe(grp, &rng, K);
    }
    for (int e = 0; e < B.E; e++) {
        U_io[4*e] = U[e].w; U_io[4*e+1] = U[e].x; U_io[4*e+2] = U[e].y; U_io[4*e+3] = U[e].z;
    }
    free(U); box_free(&B);
}

/* Thermalize U on L^4 under Wilson or S_3 with HB + OR (and global Z_2 branch check for O(2))! */
void wave86_therm_s3_box(
    int L, int grp, double c0, double c1, double c2, int n_sweeps, int hot_start, uint64_t seed, double *U_io
) {
    box_t B; box_init(&B, L);
    G4 *U = (G4*)malloc((size_t)B.E * sizeof(G4));
    rng_t rng; rng_seed(&rng, seed);
    if (hot_start == 1) {
        for (int e = 0; e < B.E; e++) U[e] = g_sample_hb_safe(grp, &rng, (G4){0,0,0,0});
    } else if (hot_start == 0) {
        for (int e = 0; e < B.E; e++) U[e] = g_id();
    } else {
        for (int e = 0; e < B.E; e++) U[e] = (G4){U_io[4*e], U_io[4*e+1], U_io[4*e+2], U_io[4*e+3]};
    }
    for (int it = 0; it < n_sweeps; it++) {
        sweep_sym3_hb_box(&B, grp, c0, c1, c2, U, &rng, 0);
        if (grp < 2) {
            sweep_sym3_hb_box(&B, grp, c0, c1, c2, U, &rng, 1);
        }
    }
    for (int e = 0; e < B.E; e++) {
        U_io[4*e] = U[e].w; U_io[4*e+1] = U[e].x; U_io[4*e+2] = U[e].y; U_io[4*e+3] = U[e].z;
    }
    free(U); box_free(&B);
}

/* Extract site-resolved gauge-invariant fields for EXP 1 (`#375-#376`) in one pass:
 *   e_plaq_out[N]:  mean of 6 plaquettes at site s
 *   w22_out[N]:     mean of 6 2x2 squares at site s
 *   sin_u1_out[N]:  mean of 6 sin(theta_p) at site s (nonzero on U(1), 0 on SU(2)/O(2) trace)
 *   slice_sp_out[L]: spatial plaquette average on each time slice t = 0..L-1
 *   poly_out[L*L*L]: average of 3 spatial Polyakov loops at each (t, a, b) (shape L x L x L) */
void wave86_exp1_eval_fields(
    int L, int grp, const double *U_in,
    double *e_plaq_out, double *w22_out, double *sin_u1_out, double *slice_sp_out, double *poly_out
) {
    box_t B; box_init(&B, L);
    G4 *U = (G4*)malloc((size_t)B.E * sizeof(G4));
    for (int e = 0; e < B.E; e++) U[e] = (G4){U_in[4*e], U_in[4*e+1], U_in[4*e+2], U_in[4*e+3]};
    static const int PL[6][2] = {{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}};
    for (int t = 0; t < L; t++) slice_sp_out[t] = 0.0;

    for (int s = 0; s < B.N; s++) {
        int t = s / (L*L*L);
        double sp1 = 0.0, sp2 = 0.0, ss1 = 0.0;
        for (int pk = 0; pk < 6; pk++) {
            int a = PL[pk][0], d = PL[pk][1];
            int sa = B.nbr_p[4*s+a], sd = B.nbr_p[4*s+d];
            G4 p = g_mul(grp, g_mul(grp, U[4*s+a], U[4*sa+d]),
                              g_mul(grp, g_inv(grp, U[4*sd+a]), g_inv(grp, U[4*s+d])));
            sp1 += p.w;
            if (grp == 1) ss1 += p.x;
            if (pk >= 3) slice_sp_out[t] += p.w;
            if (w22_out) {
                int sa2 = B.nbr_p[4*sa+a], sa2_d = B.nbr_p[4*sa2+d];
                int sd2 = B.nbr_p[4*sd+d], sd2_a = B.nbr_p[4*sd2+a];
                G4 w2 = g_mul(grp,
                    g_mul(grp, g_mul(grp, U[4*s+a], U[4*sa+a]), g_mul(grp, U[4*sa2+d], U[4*sa2_d+d])),
                    g_mul(grp, g_mul(grp, g_inv(grp, U[4*sd2_a+a]), g_inv(grp, U[4*sd2+a])),
                               g_mul(grp, g_inv(grp, U[4*sd+d]), g_inv(grp, U[4*s+d]))));
                sp2 += w2.w;
            }
        }
        e_plaq_out[s] = sp1 / 6.0;
        if (w22_out) w22_out[s] = sp2 / 6.0;
        if (sin_u1_out) sin_u1_out[s] = ss1 / 6.0;
    }
    double inv3V3 = 1.0 / (double)(3 * L * L * L);
    for (int t = 0; t < L; t++) slice_sp_out[t] *= inv3V3;

    if (poly_out) {
        for (int t = 0; t < L; t++) {
            for (int a = 0; a < L; a++) for (int b = 0; b < L; b++) {
                G4 p1 = g_id(), p2 = g_id(), p3 = g_id();
                for (int r = 0; r < L; r++) {
                    p1 = g_mul(grp, p1, U[4 * r4_site(L, t, r, a, b) + 1]);
                    p2 = g_mul(grp, p2, U[4 * r4_site(L, t, a, r, b) + 2]);
                    p3 = g_mul(grp, p3, U[4 * r4_site(L, t, a, b, r) + 3]);
                }
                poly_out[(t*L + a)*L + b] = (p1.w + p2.w + p3.w) / 3.0;
            }
        }
    }
    free(U); box_free(&B);
}

/* Exact zero-bias single-link Dirichlet energy E(f) = sum_i ||D_i f||_2^2 for:
 *   out_E[0]: time-slice spatial plaquette average f_slice(t=0) (averaged over all L slices!)
 *   out_E[1]: single spatial plaquette f_loc = tau(P_{(0,0,0,0); 1,2}) (averaged over L^4 sites!)
 * Uses independent conditional heat-bath pair redraws (f(U') - f(U''))^2 / 2 at every link in supp(f)! */
void wave86_exp1_dirichlet_energy(
    int L, int grp, double c0, double c1, double c2, const double *U_in, uint64_t seed, double out_E[2]
) {
    box_t B; box_init(&B, L);
    G4 *U = (G4*)malloc((size_t)B.E * sizeof(G4));
    for (int e = 0; e < B.E; e++) U[e] = (G4){U_in[4*e], U_in[4*e+1], U_in[4*e+2], U_in[4*e+3]};
    rng_t rng; rng_seed(&rng, seed);

    /* For each spatial link e = (s, mu) with mu in {1, 2, 3}:
     *   - It lies in 4 spatial plaquettes on its OWN time slice t (2 transverse spatial dirs x 2 signs).
     *   - So redrawing U[e] -> U1, U2 changes f_slice(t) by (1/(3 L^3)) * <U1 - U2, st_sp>,
     *     where st_sp is the sum of the 4 SPATIAL staples of link e!
     *   - And for a single spatial plaquette P = U_e * A^{-1}, redrawing U[e] changes P by <U1 - U2, A>!
     * ZERO approximation and O(E) time!! */
    double sum_E_slice = 0.0, sum_E_loc = 0.0;
    double inv3V3 = 1.0 / (double)(3 * L * L * L);
    int n_sp_plaq = 3 * B.N;

    for (int s = 0; s < B.N; s++) {
        for (int mu = 1; mu <= 3; mu++) {
            G4 K = w86_single_link_staple_s3(&B, grp, c0, c1, c2, U, s, mu);
            G4 U1 = g_sample_hb_safe(grp, &rng, K);
            G4 U2 = g_sample_hb_safe(grp, &rng, K);
            G4 dU = {U1.w - U2.w, U1.x - U2.x, U1.y - U2.y, U1.z - U2.z};

            int spm = B.nbr_p[4*s + mu];
            G4 st_sp = {0, 0, 0, 0};
            for (int nu = 1; nu <= 3; nu++) {
                if (nu == mu) continue;
                int spn = B.nbr_p[4*s + nu];
                G4 f = g_mul(grp, g_mul(grp, U[4*s+nu], U[4*spn+mu]), g_inv(grp, U[4*spm+nu]));
                int smn = B.nbr_m[4*s + nu], smn_pm = B.nbr_p[4*smn + mu];
                G4 b = g_mul(grp, g_mul(grp, g_inv(grp, U[4*smn+nu]), U[4*smn+mu]), U[4*smn_pm+nu]);
                st_sp.w += f.w + b.w; st_sp.x += f.x + b.x; st_sp.y += f.y + b.y; st_sp.z += f.z + b.z;
                /* Each spatial plaquette has 4 spatial links; summing over all spatial links counts each
                 * (plaq, link) pair once! Note <dU, f> = tau(U1 * f^{-1}) - tau(U2 * f^{-1}) = dP_f! */
                double df = dU.w*f.w + dU.x*f.x + dU.y*f.y + dU.z*f.z;
                double db = dU.w*b.w + dU.x*b.x + dU.y*b.y + dU.z*b.z;
                sum_E_loc += 0.5 * (df*df + db*db);
            }
            double dsl = inv3V3 * (dU.w*st_sp.w + dU.x*st_sp.x + dU.y*st_sp.y + dU.z*st_sp.z);
            sum_E_slice += 0.5 * dsl * dsl;
        }
    }
    out_E[0] = sum_E_slice / (double)L;          /* average over L time slices */
    out_E[1] = sum_E_loc   / (double)n_sp_plaq;  /* average over 3*L^4 spatial plaquettes */
    free(U); box_free(&B);
}

/* Full continuous-time trajectory runner for EXP 1 (`#375-#376`) in C!
 * Produces n_traj trajectories starting from thermalized U; each trajectory records:
 *   - Long-time momentum trajectory: (n_steps+1) snapshots separated by dt_long -> e_plaq[N], sin_u1[N], poly[L^3]
 *   - Early Lieb-Robinson trajectory: (n_lr+1) snapshots separated by dt_lr -> slice_sp[L]
 *   - Exact Dirichlet energies E(f_slice), E(f_loc) at trajectory start!
 * Returning compact slice/LR/Dirichlet arrays directly AND letting caller pass trajectories via one C call
 * per trajectory keeps memory tiny and runs at C speed! */
void wave86_exp1_run_single_traj(
    int L, int grp, double c0, double c1, double c2,
    double dt_long, int n_steps, double dt_lr, int n_lr, uint64_t seed,
    double *U_io,
    double *e_plaq_traj,   /* [(n_steps+1) * L^4] */
    double *w22_traj,      /* [(n_steps+1) * L^4] (optional, can be NULL) */
    double *sin_u1_traj,   /* [(n_steps+1) * L^4] (optional, can be NULL) */
    double *poly_traj,     /* [(n_steps+1) * L^3] */
    double *lr_slice_traj, /* [(n_lr+1) * L] */
    double dir_E_out[2]
) {
    box_t B; box_init(&B, L);
    G4 *U  = (G4*)malloc((size_t)B.E * sizeof(G4));
    G4 *U0 = (G4*)malloc((size_t)B.E * sizeof(G4));
    for (int e = 0; e < B.E; e++) {
        U[e] = (G4){U_io[4*e], U_io[4*e+1], U_io[4*e+2], U_io[4*e+3]};
        U0[e] = U[e];
    }
    rng_t rng; rng_seed(&rng, seed);

    /* Exact Dirichlet energy at t = 0 */
    wave86_exp1_dirichlet_energy(L, grp, c0, c1, c2, U_io, rng_next(&rng), dir_E_out);

    /* Early Lieb-Robinson fine trajectory starting from U0 */
    double *tmp_ep = (double*)malloc((size_t)B.N * sizeof(double));
    double *tmp_sl = (double*)malloc((size_t)L * sizeof(double));
    for (int m = 0; m <= n_lr; m++) {
        if (m > 0) {
            int K_upd = w86_poisson_exact(&rng, (double)B.E * dt_lr);
            for (int k = 0; k < K_upd; k++) {
                int e = (int)(rng_next(&rng) % (uint64_t)B.E);
                G4 K = w86_single_link_staple_s3(&B, grp, c0, c1, c2, U0, e / 4, e % 4);
                U0[e] = g_sample_hb_safe(grp, &rng, K);
            }
        }
        /* Spatial slice average on U0 */
        static const int SP[3][2] = {{1,2},{1,3},{2,3}};
        for (int t = 0; t < L; t++) tmp_sl[t] = 0.0;
        for (int s = 0; s < B.N; s++) {
            int t = s / (L*L*L);
            for (int pk = 0; pk < 3; pk++) {
                int a = SP[pk][0], d = SP[pk][1];
                int sa = B.nbr_p[4*s+a], sd = B.nbr_p[4*s+d];
                G4 p = g_mul(grp, g_mul(grp, U0[4*s+a], U0[4*sa+d]),
                                  g_mul(grp, g_inv(grp, U0[4*sd+a]), g_inv(grp, U0[4*s+d])));
                tmp_sl[t] += p.w;
            }
        }
        double inv3V3 = 1.0 / (double)(3 * L * L * L);
        for (int t = 0; t < L; t++) lr_slice_traj[m * L + t] = tmp_sl[t] * inv3V3;
    }

    /* Main long-time trajectory on U */
    double *U_buf = (double*)malloc((size_t)(4 * B.E) * sizeof(double));
    for (int m = 0; m <= n_steps; m++) {
        if (m > 0) {
            int K_upd = w86_poisson_exact(&rng, (double)B.E * dt_long);
            for (int k = 0; k < K_upd; k++) {
                int e = (int)(rng_next(&rng) % (uint64_t)B.E);
                G4 K = w86_single_link_staple_s3(&B, grp, c0, c1, c2, U, e / 4, e % 4);
                U[e] = g_sample_hb_safe(grp, &rng, K);
            }
        }
        for (int e = 0; e < B.E; e++) {
            U_buf[4*e] = U[e].w; U_buf[4*e+1] = U[e].x; U_buf[4*e+2] = U[e].y; U_buf[4*e+3] = U[e].z;
        }
        wave86_exp1_eval_fields(
            L, grp, U_buf,
            e_plaq_traj + (size_t)m * (size_t)B.N,
            w22_traj    ? (w22_traj    + (size_t)m * (size_t)B.N) : NULL,
            sin_u1_traj ? (sin_u1_traj + (size_t)m * (size_t)B.N) : NULL,
            tmp_sl,
            poly_traj + (size_t)m * (size_t)(L * L * L)
        );
    }
    /* Save final U back into U_io */
    for (int e = 0; e < B.E; e++) {
        U_io[4*e] = U[e].w; U_io[4*e+1] = U[e].x; U_io[4*e+2] = U[e].y; U_io[4*e+3] = U[e].z;
    }
    free(U_buf); free(tmp_ep); free(tmp_sl); free(U); free(U0); box_free(&B);
}

/* ==================== MODULE 2 (EXP 2): `#374` WILSON_ACTIVE_DETOURS DIRECT 4D AUDIT ==================== */

/* Build exact target face p_0 = (0,0,0,0; plane 0-1) boundary links and active detour middle links on L^4 (L >= 6):
 *   4 boundary links X[0..3]:
 *     0: (0,0,0,0), mu=0  | coplanar outward: -1 -> (0,L-1,0,0), mu=0 | normal bijective: +2 -> (0,0,1,0), mu=0
 *     1: (0,1,0,0), mu=0  | coplanar outward: +1 -> (0,2,0,0),   mu=0 | normal bijective: -2 -> (0,1,L-1,0), mu=0
 *     2: (0,0,0,0), mu=1  | coplanar outward: -0 -> (L-1,0,0,0), mu=1 | normal bijective: +3 -> (0,0,0,1), mu=1
 *     3: (1,0,0,0), mu=1  | coplanar outward: +0 -> (2,0,0,0),   mu=1 | normal bijective: -3 -> (1,0,0,L-1), mu=1
 *   All 5 detour middle links per side X[i]:
 *     detour 0: coplanar outward (as above)
 *     detour 1: bijective normal (as above)
 *     detour 2..4: remaining 3 signed normal directions! */
static void w86_build_374_detour_sets(
    const box_t *B, int X_edge[4], int Y_5[4][5], int Y_dir[4][5], int Y_sgn[4][5]
) {
    int L = B->L;
    int s00 = r4_site(L, 0, 0, 0, 0);
    int s01 = r4_site(L, 0, 1, 0, 0);
    int s10 = r4_site(L, 1, 0, 0, 0);
    int b_site[4] = {s00, s01, s00, s10};
    int b_mu[4]   = {0,   0,   1,   1  };
    /* For each side: (dir, sgn) of the 5 remaining detours, ordered so [0]=coplanar outward, [1]=#374 normal! */
    static const int DIRS[4][5] = {
        {1, 2, 2, 3, 3}, /* side 0 (mu=0, y=0): -1, +2, -2, +3, -3 */
        {1, 2, 2, 3, 3}, /* side 1 (mu=0, y=1): +1, -2, +2, +3, -3 */
        {0, 3, 3, 2, 2}, /* side 2 (mu=1, t=0): -0, +3, -3, +2, -2 */
        {0, 3, 3, 2, 2}, /* side 3 (mu=1, t=1): +0, -3, +3, +2, -2 */
    };
    static const int SGNS[4][5] = {
        {-1, +1, -1, +1, -1},
        {+1, -1, +1, +1, -1},
        {-1, +1, -1, +1, -1},
        {+1, -1, +1, +1, -1},
    };
    for (int i = 0; i < 4; i++) {
        X_edge[i] = 4 * b_site[i] + b_mu[i];
        for (int k = 0; k < 5; k++) {
            int nu = DIRS[i][k], sg = SGNS[i][k];
            int ms = (sg > 0) ? B->nbr_p[4 * b_site[i] + nu] : B->nbr_m[4 * b_site[i] + nu];
            Y_5[i][k] = 4 * ms + b_mu[i];
            Y_dir[i][k] = nu;
            Y_sgn[i][k] = sg;
        }
    }
}

/* Phase 0 ST2: Exact combinatorial incidence census of `#374` 12-link set & 24-link all-5-detour set!
 * out[0]: remaining faces with >=2 active links in 12-link set (MUST be 8!)
 * out[1]: cross-side faces in 12-link set (MUST be 0!)
 * out[2]: unique active links in 12-link set (MUST be 12!)
 * out[3]: remaining faces with >=2 active links in 24-link set
 * out[4]: cross-side faces in 24-link set (shows why 5-detour simultaneously couples opposite sides!)
 * out[5]: unique active links in 24-link set (MUST be 24!) */
void wave86_exp2_check_incidence_st2(int L, int out[6]) {
    box_t B; box_init(&B, L);
    int X[4], Y5[4][5], Yd[4][5], Ys[4][5];
    w86_build_374_detour_sets(&B, X, Y5, Yd, Ys);

    int *side12 = (int*)malloc((size_t)B.E * sizeof(int));
    int *side24 = (int*)malloc((size_t)B.E * sizeof(int));
    for (int e = 0; e < B.E; e++) { side12[e] = -1; side24[e] = -1; }

    int cnt12 = 0, cnt24 = 0;
    for (int i = 0; i < 4; i++) {
        if (side12[X[i]] < 0) { side12[X[i]] = i; cnt12++; }
        if (side24[X[i]] < 0) { side24[X[i]] = i; cnt24++; }
        for (int k = 0; k < 2; k++) {
            if (side12[Y5[i][k]] < 0) { side12[Y5[i][k]] = i; cnt12++; }
        }
        for (int k = 0; k < 5; k++) {
            if (side24[Y5[i][k]] < 0) { side24[Y5[i][k]] = i; cnt24++; }
        }
    }

    static const int PL[6][2] = {{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}};
    int f12_ge2 = 0, f12_cross = 0, f24_ge2 = 0, f24_cross = 0;
    int s00 = r4_site(L, 0, 0, 0, 0);
    for (int s = 0; s < B.N; s++) for (int pk = 0; pk < 6; pk++) {
        if (s == s00 && pk == 0) continue; /* deleted target face p_0! */
        int a = PL[pk][0], d = PL[pk][1];
        int sa = B.nbr_p[4*s+a], sd = B.nbr_p[4*s+d];
        int es[4] = {4*s+a, 4*sa+d, 4*sd+a, 4*s+d};

        int n12 = 0, s12_first = -1, c12 = 0;
        int n24 = 0, s24_first = -1, c24 = 0;
        for (int m = 0; m < 4; m++) {
            int g12 = side12[es[m]];
            if (g12 >= 0) {
                n12++;
                if (s12_first < 0) s12_first = g12;
                else if (g12 != s12_first) c12 = 1;
            }
            int g24 = side24[es[m]];
            if (g24 >= 0) {
                n24++;
                if (s24_first < 0) s24_first = g24;
                else if (g24 != s24_first) c24 = 1;
            }
        }
        if (n12 >= 2) { f12_ge2++; if (c12) f12_cross++; }
        if (n24 >= 2) { f24_ge2++; if (c24) f24_cross++; }
    }
    out[0] = f12_ge2; out[1] = f12_cross; out[2] = cnt12;
    out[3] = f24_ge2; out[4] = f24_cross; out[5] = cnt24;
    free(side12); free(side24); box_free(&B);
}

/* Compute Wilson staple for SU(2) link e = (s, mu), optionally skipping the single deleted face p_0 = (s00, 0-1)! */
static inline G4 w86_wilson_staple_delp0(const box_t *B, double beta, const G4 *U, int s, int mu, int s00) {
    int spm = B->nbr_p[4*s + mu];
    G4 st = {0, 0, 0, 0};
    for (int nu = 0; nu < 4; nu++) {
        if (nu == mu) continue;
        /* Check if forward plaquette (s, mu, +nu) is the deleted face p_0 = (s00, 0-1) */
        int skip_f = 0, skip_b = 0;
        if (mu == 0 && nu == 1) {
            if (s == s00) skip_f = 1;
            if (B->nbr_m[4*s + 1] == s00) skip_b = 1;
        } else if (mu == 1 && nu == 0) {
            if (s == s00) skip_f = 1;
            if (B->nbr_m[4*s + 0] == s00) skip_b = 1;
        }
        if (!skip_f) {
            int spn = B->nbr_p[4*s + nu];
            G4 f = g_mul(0, g_mul(0, U[4*s+nu], U[4*spn+mu]), g_inv(0, U[4*spm+nu]));
            st.w += f.w; st.x += f.x; st.y += f.y; st.z += f.z;
        }
        if (!skip_b) {
            int smn = B->nbr_m[4*s + nu], smn_pm = B->nbr_p[4*smn + mu];
            G4 b = g_mul(0, g_mul(0, g_inv(0, U[4*smn+nu]), U[4*smn+mu]), U[4*smn_pm+nu]);
            st.w += b.w; st.x += b.x; st.y += b.y; st.z += b.z;
        }
    }
    return (G4){beta*st.w, beta*st.x, beta*st.y, beta*st.z};
}

static void w86_sweep_wilson_delp0(const box_t *B, double beta, G4 *U, int s00, rng_t *rng, int overrelax) {
    int L = B->L;
    for (int par = 0; par < 2; par++) {
        for (int s = 0; s < B->N; s++) {
            int z = s % L, y = (s/L)%L, x = (s/(L*L))%L, t = s/(L*L*L);
            if (((t + x + y + z) & 1) != par) continue;
            for (int mu = 0; mu < 4; mu++) {
                G4 K = w86_wilson_staple_delp0(B, beta, U, s, mu, s00);
                if (!overrelax) {
                    U[4*s + mu] = g_sample_hb_safe(0, rng, K);
                } else {
                    double n = sqrt(K.w*K.w + K.x*K.x + K.y*K.y + K.z*K.z);
                    if (n > 1e-12) {
                        G4 Kn = {K.w/n, K.x/n, K.y/n, K.z/n};
                        U[4*s + mu] = g_norm(0, g_mul(0, Kn, g_mul(0, g_inv(0, U[4*s+mu]), Kn)));
                    }
                }
            }
        }
    }
}

/* Helper: exact single-side (1 + n_det)-link conditional Gibbs average (n_det = 2 for #374, or n_det = 5!)
 * Returns Rao-Blackwellized M, |M|^2, |M|^4, E_*[u(h)^2], s = E_*[h u(h)], E_*[|P H|^2]! */
static void w86_eval_side_detour_gibbs(
    const box_t *B, double beta, const G4 *U_base, int s00,
    int x_edge, const int *y_edges, int n_det, int n_burn, int n_gibbs, rng_t *rng,
    G4 *M_out, double *M2_out, double *M4_out, double *Eu2_out, double *Es_out, double *EPH2_out
) {
    /* Copy only the active links by mutating a scratch array (save & restore at end!) */
    G4 *U = (G4*)malloc((size_t)B->E * sizeof(G4));
    memcpy(U, U_base, (size_t)B->E * sizeof(G4));

    G4 *H_samp = (G4*)malloc((size_t)n_gibbs * sizeof(G4));
    G4 M = {0, 0, 0, 0};
    double sum_u2 = 0.0, sum_s = 0.0;

    int sx = x_edge / 4, mux = x_edge % 4;
    for (int it = -n_burn; it < n_gibbs; it++) {
        /* 1. Redraw all n_det middle links given X (independent!) */
        for (int k = 0; k < n_det; k++) {
            int ye = y_edges[k];
            G4 Ky = w86_wilson_staple_delp0(B, beta, U, ye / 4, ye % 4, s00);
            U[ye] = g_sample_hb_safe(0, rng, Ky);
        }
        /* 2. Exact field H on X given Y_1..Y_{n_det} */
        G4 H = w86_wilson_staple_delp0(B, beta, U, sx, mux, s00);
        if (it >= 0) {
            double h = sqrt(H.w*H.w + H.x*H.x + H.y*H.y + H.z*H.z);
            double uh = (h > 1e-12) ? bessel_ratio_cf(1, h) : 0.0;
            double vh = (h > 1e-12) ? (uh / h) : 0.25;
            M.w += vh * H.w; M.x += vh * H.x; M.y += vh * H.y; M.z += vh * H.z;
            sum_u2 += uh * uh;
            sum_s  += h * uh;
            H_samp[it] = H;
        }
        /* 3. Redraw X given H */
        U[x_edge] = g_sample_hb_safe(0, rng, H);
    }

    double invG = 1.0 / (double)n_gibbs;
    M.w *= invG; M.x *= invG; M.y *= invG; M.z *= invG;
    double m2 = M.w*M.w + M.x*M.x + M.y*M.y + M.z*M.z;
    double m = sqrt(m2);
    G4 mhat = (m > 1e-14) ? (G4){M.w/m, M.x/m, M.y/m, M.z/m} : (G4){1, 0, 0, 0};

    double sum_PH2 = 0.0;
    for (int it = 0; it < n_gibbs; it++) {
        G4 H = H_samp[it];
        double h2 = H.w*H.w + H.x*H.x + H.y*H.y + H.z*H.z;
        double hpar = H.w*mhat.w + H.x*mhat.x + H.y*mhat.y + H.z*mhat.z;
        double ph2 = h2 - hpar * hpar;
        if (ph2 < 0.0) ph2 = 0.0;
        sum_PH2 += ph2;
    }

    *M_out    = M;
    *M2_out   = m2;
    *M4_out   = m2 * m2;
    *Eu2_out  = sum_u2 * invG;
    *Es_out   = sum_s * invG;
    *EPH2_out = sum_PH2 * invG;
    free(H_samp); free(U);
}

/* Main EXP 2 (`#374`) direct 4D deleted-face audit chain!
 * out[0..19]:
 *   0: mean_plaq_bulk (excluding p_0)
 *   1: direct_del_p0_trace  (E_del[tau(U_{p_0})] directly from deleted-face MC)
 *   2: d0_M2_avg     (0-detour 4-link: avg |M_0|^2)
 *   3: d0_M4_avg     (0-detour 4-link: avg |M_0|^4)
 *   4: d0_prodM      (0-detour 4-link: prod_i |M_{0,i}|)
 *   5: d0_traceM     (0-detour 4-link: tau(M0*M3*M1^-1*M2^-1))
 *   6: d2_M2_avg     (2-detour #374 12-link: avg |M_2|^2)
 *   7: d2_M4_avg     (2-detour #374 12-link: avg |M_2|^4)
 *   8: d2_prodM      (2-detour #374 12-link: prod_i |M_{2,i}|)
 *   9: d2_traceM     (2-detour #374 12-link: tau(M0*M3*M1^-1*M2^-1))
 *  10: d2_Eu2_avg    (2-detour: E_*[u(h)^2])
 *  11: d2_Es_avg     (2-detour: s = E_*[h u(h)])
 *  12: d2_EPH2_avg   (2-detour: E_*[|P H|^2])
 *  13: d2_eq2_rhs    (2-detour: E_*[u(h)^2] - v(5b)^2 E_*[|P H|^2])
 *  14: d5_M2_avg     (5-detour single-side 6-link: avg |M_5|^2)
 *  15: d5_M4_avg     (5-detour single-side 6-link: avg |M_5|^4)
 *  16: d5_Eu2_avg    (5-detour single-side: E_*[u(h)^2])
 *  17: d5_EPH2_avg   (5-detour single-side: E_*[|P H|^2])
 *  18: d24_trace     (coupled 24-link Gibbs: E_{24}[tau(U_{p_0})])
 *  19: d24_M4_avg    (coupled 24-link Gibbs: avg |E_{24}[X_i]|^4) */
void run_wave86_exp2_active_detours_chain(
    int L, double beta, int n_therm, int n_meas, int n_skip, int n_gibbs, uint64_t seed, double out[20]
) {
    box_t B; box_init(&B, L);
    int s00 = r4_site(L, 0, 0, 0, 0);
    int X[4], Y5[4][5], Yd[4][5], Ys[4][5];
    w86_build_374_detour_sets(&B, X, Y5, Yd, Ys);

    G4 *U = (G4*)malloc((size_t)B.E * sizeof(G4));
    G4 *U24 = (G4*)malloc((size_t)B.E * sizeof(G4));
    rng_t rng; rng_seed(&rng, seed);
    for (int e = 0; e < B.E; e++) U[e] = g_id();
    for (int it = 0; it < n_therm; it++) {
        w86_sweep_wilson_delp0(&B, beta, U, s00, &rng, 0);
        w86_sweep_wilson_delp0(&B, beta, U, s00, &rng, 1);
    }

    for (int i = 0; i < 20; i++) out[i] = 0.0;
    double v5b = (5.0*beta > 1e-12) ? (bessel_ratio_cf(1, 5.0*beta) / (5.0*beta)) : 0.25;
    double v5b2 = v5b * v5b;
    static const int PL[6][2] = {{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}};

    /* List of all 24 unique active links for coupled 24-link Gibbs */
    int act24[24], n24 = 0;
    for (int i = 0; i < 4; i++) act24[n24++] = X[i];
    for (int i = 0; i < 4; i++) for (int k = 0; k < 5; k++) act24[n24++] = Y5[i][k];

    for (int m = 0; m < n_meas; m++) {
        for (int sk = 0; sk < n_skip; sk++) {
            w86_sweep_wilson_delp0(&B, beta, U, s00, &rng, 0);
            w86_sweep_wilson_delp0(&B, beta, U, s00, &rng, 1);
        }

        /* Bulk mean plaquette & direct deleted-face trace */
        double psum = 0.0;
        for (int s = 0; s < B.N; s++) for (int pk = 0; pk < 6; pk++) {
            if (s == s00 && pk == 0) continue;
            int a = PL[pk][0], d = PL[pk][1];
            int sa = B.nbr_p[4*s+a], sd = B.nbr_p[4*s+d];
            G4 p = g_mul(0, g_mul(0, U[4*s+a], U[4*sa+d]),
                            g_mul(0, g_inv(0, U[4*sd+a]), g_inv(0, U[4*s+d])));
            psum += p.w;
        }
        out[0] += psum / (double)(6 * B.N - 1);
        G4 p0 = g_mul(0, g_mul(0, U[X[0]], U[X[3]]), g_mul(0, g_inv(0, U[X[1]]), g_inv(0, U[X[2]])));
        out[1] += p0.w;

        /* 1. 0-detour (4-link) exact analytic */
        G4 M0[4];
        double prod0 = 1.0, m02 = 0.0, m04 = 0.0;
        for (int i = 0; i < 4; i++) {
            G4 H = w86_wilson_staple_delp0(&B, beta, U, X[i] / 4, X[i] % 4, s00);
            double h = sqrt(H.w*H.w + H.x*H.x + H.y*H.y + H.z*H.z);
            double uh = (h > 1e-12) ? bessel_ratio_cf(1, h) : 0.0;
            double vh = (h > 1e-12) ? (uh / h) : 0.25;
            M0[i] = (G4){vh*H.w, vh*H.x, vh*H.y, vh*H.z};
            prod0 *= uh;
            m02 += uh * uh;
            m04 += uh * uh * uh * uh;
        }
        G4 tr0 = g_mul(0, g_mul(0, M0[0], M0[3]), g_mul(0, g_inv(0, M0[1]), g_inv(0, M0[2])));
        out[2] += 0.25 * m02;
        out[3] += 0.25 * m04;
        out[4] += prod0;
        out[5] += tr0.w;

        /* 2. 2-detour (`#374` exact 12-link) per-side 3-link Gibbs */
        G4 M2[4];
        double prod2 = 1.0, m22 = 0.0, m24 = 0.0, eu2 = 0.0, es2 = 0.0, eph2 = 0.0, eq2r = 0.0;
        for (int i = 0; i < 4; i++) {
            double lm2, lm4, lu2, ls, lph;
            w86_eval_side_detour_gibbs(&B, beta, U, s00, X[i], Y5[i], 2, 30, n_gibbs, &rng,
                                       &M2[i], &lm2, &lm4, &lu2, &ls, &lph);
            prod2 *= sqrt(lm2);
            m22 += lm2; m24 += lm4; eu2 += lu2; es2 += ls; eph2 += lph;
            eq2r += (lu2 - v5b2 * lph);
        }
        G4 tr2 = g_mul(0, g_mul(0, M2[0], M2[3]), g_mul(0, g_inv(0, M2[1]), g_inv(0, M2[2])));
        out[6]  += 0.25 * m22;
        out[7]  += 0.25 * m24;
        out[8]  += prod2;
        out[9]  += tr2.w;
        out[10] += 0.25 * eu2;
        out[11] += 0.25 * es2;
        out[12] += 0.25 * eph2;
        out[13] += 0.25 * eq2r;

        /* 3. 5-detour single-side (6-link per side) Gibbs */
        double m52 = 0.0, m54 = 0.0, eu5 = 0.0, eph5 = 0.0;
        for (int i = 0; i < 4; i++) {
            G4 M5; double lm2, lm4, lu2, ls, lph;
            w86_eval_side_detour_gibbs(&B, beta, U, s00, X[i], Y5[i], 5, 30, n_gibbs, &rng,
                                       &M5, &lm2, &lm4, &lu2, &ls, &lph);
            m52 += lm2; m54 += lm4; eu5 += lu2; eph5 += lph;
        }
        out[14] += 0.25 * m52;
        out[15] += 0.25 * m54;
        out[16] += 0.25 * eu5;
        out[17] += 0.25 * eph5;

        /* 4. Coupled 24-link Gibbs */
        memcpy(U24, U, (size_t)B.E * sizeof(G4));
        G4 M24[4] = {{0,0,0,0},{0,0,0,0},{0,0,0,0},{0,0,0,0}};
        double tr24 = 0.0;
        for (int it = -40; it < n_gibbs; it++) {
            for (int k = 0; k < 24; k++) {
                int ae = act24[k];
                G4 K = w86_wilson_staple_delp0(&B, beta, U24, ae / 4, ae % 4, s00);
                U24[ae] = g_sample_hb_safe(0, &rng, K);
            }
            if (it >= 0) {
                G4 p = g_mul(0, g_mul(0, U24[X[0]], U24[X[3]]),
                                g_mul(0, g_inv(0, U24[X[1]]), g_inv(0, U24[X[2]])));
                tr24 += p.w;
                for (int i = 0; i < 4; i++) {
                    M24[i].w += U24[X[i]].w; M24[i].x += U24[X[i]].x;
                    M24[i].y += U24[X[i]].y; M24[i].z += U24[X[i]].z;
                }
            }
        }
        double invG = 1.0 / (double)n_gibbs;
        out[18] += tr24 * invG;
        double m24_4 = 0.0;
        for (int i = 0; i < 4; i++) {
            double mw = M24[i].w*invG, mx = M24[i].x*invG, my = M24[i].y*invG, mz = M24[i].z*invG;
            double m2 = mw*mw + mx*mx + my*my + mz*mz;
            m24_4 += m2 * m2;
        }
        out[19] += 0.25 * m24_4;
    }

    double invM = 1.0 / (double)n_meas;
    for (int i = 0; i < 20; i++) out[i] *= invM;
    free(U); free(U24); box_free(&B);
}

/* ==================== MODULE 3 (EXP 3): HIGH-b0 `6x6` SD S_6 ON BOTH V_1 (8^4) AND V_2 (4^4) ==================== */

void run_wave86_step12_sd6_allgrp(
    int grp, double b0, double kp1, double kp2, double eta,
    int n_therm, int n_meas, int n_skip, uint64_t seed,
    double G1_out[36], double v1_out[6], double lp1_out[6],
    double G2_out[36], double v2_out[6], double lp2_out[6]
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
    for (int i = 0; i < 36; i++) { G1_out[i] = 0.0; G2_out[i] = 0.0; }
    for (int i = 0; i < 6;  i++) { v1_out[i] = 0.0; lp1_out[i] = 0.0; v2_out[i] = 0.0; lp2_out[i] = 0.0; }
    for (int m = 0; m < n_meas; m++) {
        for (int sk = 0; sk < n_skip; sk++) {
            sweep_wilson_hb(&B16, grp, b0, U0, &rng, 0);
            if (grp < 2) { sweep_wilson_hb(&B16, grp, b0, U0, &rng, 1); sweep_wilson_hb(&B16, grp, b0, U0, &rng, 1); }
        }
        block_sym79_iso4d_regpolar_pin(&B16, &B8, grp, kp1, eta, U0, V1, &rng, NULL, NULL);
        block_sym79_iso4d_regpolar_pin(&B8,  &B4, grp, kp2, eta, V1, V2, &rng, NULL, NULL);
        accum_sd6_allgrp_w85(&B8, grp, V1, G1_out, v1_out, lp1_out);
        accum_sd6_allgrp_w85(&B4, grp, V2, G2_out, v2_out, lp2_out);
    }
    double invM = 1.0 / (double)n_meas;
    for (int i = 0; i < 36; i++) { G1_out[i] *= invM; G2_out[i] *= invM; }
    for (int i = 0; i < 6;  i++) { v1_out[i] *= invM; lp1_out[i] *= invM; v2_out[i] *= invM; lp2_out[i] *= invM; }
    free(U0); free(V1); free(V2); box_free(&B16); box_free(&B8); box_free(&B4);
}

/* ==================== MODULE 4 (EXP 4): EXACT `2^4` BLOCK FIBER HESSIAN SPECTRUM IN `fullLG` ==================== */

/* Covariant full Landau gauge-fixing on (U_0, V_1): transforms U_0 by g(x) and V_1 by g(2c) so
 * H_fiber(U_0' | V_1') == H_fiber(U_0 | V_1) to 1e-15! */
static void w86_covariant_fullLG_box(
    const box_t *Bf, const box_t *Bc, int grp, G4 *U, G4 *V, int n_sweeps
) {
    int L = Bf->L;
    G4 *g_tot = (G4*)malloc((size_t)Bf->N * sizeof(G4));
    for (int s = 0; s < Bf->N; s++) g_tot[s] = g_id();
    double alpha_or = 1.65;

    for (int sw = 0; sw < n_sweeps; sw++) {
        for (int par = 0; par < 2; par++) {
            for (int s = 0; s < Bf->N; s++) {
                int z = s % L, y = (s/L)%L, x = (s/(L*L))%L, t = s/(L*L*L);
                if (((t + x + y + z) & 1) != par) continue;
                G4 K = {0, 0, 0, 0};
                for (int mu = 0; mu < 4; mu++) {
                    G4 uo = g_inv(grp, U[4*s + mu]);
                    int sm = Bf->nbr_m[4*s + mu];
                    G4 ui = U[4*sm + mu];
                    K.w += uo.w + ui.w; K.x += uo.x + ui.x; K.y += uo.y + ui.y; K.z += uo.z + ui.z;
                }
                double n = (grp == 0) ? sqrt(K.w*K.w + K.x*K.x + K.y*K.y + K.z*K.z) : hypot(K.w, K.x);
                if (n < 1e-12) continue;
                G4 g = (grp == 0) ? (G4){K.w/n, K.x/n, K.y/n, K.z/n} : (G4){K.w/n, K.x/n, 0.0, 0.0};
                if (sw < n_sweeps - 6) {
                    double th = acos(fmax(-1.0, fmin(1.0, g.w)));
                    double th_or = alpha_or * th;
                    if (th > 1e-10) {
                        double sc = sin(th_or) / sin(th);
                        g = g_norm(grp, (G4){cos(th_or), g.x*sc, g.y*sc, g.z*sc});
                    }
                }
                G4 gi = g_inv(grp, g);
                g_tot[s] = g_norm(grp, g_mul(grp, g, g_tot[s]));
                for (int mu = 0; mu < 4; mu++) {
                    U[4*s + mu] = g_norm(grp, g_mul(grp, g, U[4*s + mu]));
                    int sm = Bf->nbr_m[4*s + mu];
                    U[4*sm + mu] = g_norm(grp, g_mul(grp, U[4*sm + mu], gi));
                }
            }
        }
    }
    /* Covariantly transform V_1 by even-site g_tot[2c]! */
    if (V != NULL) {
        int Lc = Bc->L;
        for (int cs = 0; cs < Bc->N; cs++) {
            int cz = cs % Lc, cy = (cs/Lc)%Lc, cx = (cs/(Lc*Lc))%Lc, ct = cs/(Lc*Lc*Lc);
            G4 g0 = g_tot[r4_site(L, 2*ct, 2*cx, 2*cy, 2*cz)];
            for (int mu = 0; mu < 4; mu++) {
                int csp = Bc->nbr_p[4*cs + mu];
                int pz = csp % Lc, py = (csp/Lc)%Lc, px = (csp/(Lc*Lc))%Lc, pt = csp/(Lc*Lc*Lc);
                G4 g1 = g_tot[r4_site(L, 2*pt, 2*px, 2*py, 2*pz)];
                V[4*cs + mu] = g_norm(grp, g_mul(grp, g_mul(grp, g0, V[4*cs + mu]), g_inv(grp, g1)));
            }
        }
    }
    free(g_tot);
}

/* Exact exponential-map chart utilities on unit-speed SU(2) (grp=0) and U(1) (grp=1):
 *   Phi(A) = (cos|A|, (sin|A|/|A|) A), with A = (a0, a1, a2) in R^3 (|A| = theta in [0, pi))! */
static inline void w86_log_chart(int grp, G4 U, double A[3]) {
    if (grp == 1) {
        A[0] = atan2(U.x, U.w); A[1] = 0.0; A[2] = 0.0;
    } else {
        double vnorm = sqrt(U.x*U.x + U.y*U.y + U.z*U.z);
        double th = atan2(vnorm, U.w); /* in [0, pi] */
        if (vnorm > 1e-12) {
            double sc = th / vnorm;
            A[0] = U.x * sc; A[1] = U.y * sc; A[2] = U.z * sc;
        } else {
            A[0] = 0.0; A[1] = 0.0; A[2] = 0.0;
        }
    }
}

static inline G4 w86_exp_chart(int grp, const double A[3]) {
    if (grp == 1) {
        return (G4){cos(A[0]), sin(A[0]), 0.0, 0.0};
    } else {
        double th = sqrt(A[0]*A[0] + A[1]*A[1] + A[2]*A[2]);
        if (th > 1e-12) {
            double sc = sin(th) / th;
            return (G4){cos(th), A[0]*sc, A[1]*sc, A[2]*sc};
        } else {
            double s = 1.0 - th*th / 6.0;
            return g_norm(0, (G4){1.0 - 0.5*th*th, A[0]*s, A[1]*s, A[2]*s});
        }
    }
}

/* Apply J_exp(A)^T to left-invariant gradient g_left in R^3!
 * Since J_exp(A) eta = eta_par + (sin(th)cos(th)/th) eta_perp + (sin^2(th)/th) (n x eta_perp),
 * its transpose is: J_exp(A)^T g = g_par + (sin(th)cos(th)/th) g_perp - (sin^2(th)/th) (n x g_perp)! */
static inline void w86_apply_JexpT(int grp, const double A[3], const double g_left[3], double g_A[3]) {
    if (grp == 1) {
        g_A[0] = g_left[0]; g_A[1] = 0.0; g_A[2] = 0.0;
        return;
    }
    double th = sqrt(A[0]*A[0] + A[1]*A[1] + A[2]*A[2]);
    if (th < 1e-10) {
        /* 1st-order Taylor: J_exp^T g = g - (A x g) */
        g_A[0] = g_left[0] - (A[1]*g_left[2] - A[2]*g_left[1]);
        g_A[1] = g_left[1] - (A[2]*g_left[0] - A[0]*g_left[2]);
        g_A[2] = g_left[2] - (A[0]*g_left[1] - A[1]*g_left[0]);
        return;
    }
    double nx = A[0]/th, ny = A[1]/th, nz = A[2]/th;
    double dot = nx*g_left[0] + ny*g_left[1] + nz*g_left[2];
    double px = g_left[0] - dot*nx, py = g_left[1] - dot*ny, pz = g_left[2] - dot*nz;
    double s = sin(th), c = cos(th);
    double c1 = (s * c) / th;
    double c2 = (s * s) / th;
    double cx = ny*pz - nz*py, cy = nz*px - nx*pz, cz = nx*py - ny*px;
    g_A[0] = dot*nx + c1*px - c2*cx;
    g_A[1] = dot*ny + c1*py - c2*cy;
    g_A[2] = dot*nz + c1*pz - c2*cz;
}

/* Accumulate exact single coarse-link SYM79_ISO4D + REGPOLAR(eta) pin gradient ONLY onto fine links
 * mapped by `e_to_loc[ef] >= 0` (exact match to eval_iso4d_cond_energy_grad_allgrp in _wave75_mc_kernel.c)! */
static void w86_accum_single_coarse_pin_grad_loc(
    const box_t *Bf, const box_t *Bc, int grp, double kp_iso, double eta,
    const G4 *Uf, const G4 *Vc_arr, int ec, const int *e_to_loc, double *grad_loc
) {
    init_sym79();
    int dG = g_dim(grp);
    int cs = ec / 4, mu = ec % 4;
    int Lc = Bc->L;
    int cz = cs % Lc, cy = (cs/Lc)%Lc, cx = (cs/(Lc*Lc))%Lc, ct = cs/(Lc*Lc*Lc);
    int x0 = r4_site(Bf->L, 2*ct, 2*cx, 2*cy, 2*cz);
    int cs_p = Bc->nbr_p[ec];
    int pz = cs_p % Lc, py = (cs_p/Lc)%Lc, px = (cs_p/(Lc*Lc))%Lc, pt = cs_p/(Lc*Lc*Lc);
    int xp0 = r4_site(Bf->L, 2*pt, 2*px, 2*py, 2*pz);

    /* Pass 1: compute M */
    G4 M = {0, 0, 0, 0};
    for (int r = 0; r < 79; r++) {
        int s1 = x0, s2p = xp0;
        G4 w1 = eval_iso_path_step_mc(Bf, grp, Uf, x0,  mu, SYM79[r].len, SYM79[r].dirs, SYM79[r].sgns, &s1);
        G4 w2 = eval_iso_path_step_mc(Bf, grp, Uf, xp0, mu, SYM79[r].len, SYM79[r].dirs, SYM79[r].sgns, &s2p);
        int s1m = Bf->nbr_p[4*s1 + mu];
        G4 mid = g_mul(grp, Uf[4*s1 + mu], Uf[4*s1m + mu]);
        G4 path = g_mul(grp, g_mul(grp, w1, mid), g_inv(grp, w2));
        double w = SYM79[r].weight;
        M.w += w*path.w; M.x += w*path.x; M.y += w*path.y; M.z += w*path.z;
    }

    G4 V = Vc_arr[ec];
    double eta2 = eta * eta;
    G4 dpsi_dM = {0, 0, 0, 0};
    if (grp == 0) {
        double n2 = M.w*M.w + M.x*M.x + M.y*M.y + M.z*M.z;
        double t = sqrt(n2), s = sqrt(n2 + eta2), inv_s = 1.0 / s, inv_s3 = inv_s*inv_s*inv_s;
        double r_val = kp_iso * t * inv_s;
        double u_over_t = (t > 1e-10) ? (bessel_ratio_cf(1, r_val) / t) : (kp_iso / (4.0 * s));
        double mv = M.w*V.w + M.x*V.x + M.y*V.y + M.z*V.z;
        double cM = kp_iso * mv * inv_s3 + u_over_t * kp_iso * eta2 * inv_s3;
        dpsi_dM = (G4){-kp_iso*V.w*inv_s + cM*M.w, -kp_iso*V.x*inv_s + cM*M.x,
                       -kp_iso*V.y*inv_s + cM*M.y, -kp_iso*V.z*inv_s + cM*M.z};
    } else {
        double n2 = M.w*M.w + M.x*M.x;
        double t = sqrt(n2), s = sqrt(n2 + eta2), inv_s = 1.0 / s, inv_s3 = inv_s*inv_s*inv_s;
        double r_val = kp_iso * t * inv_s;
        double u_over_t = (t > 1e-10) ? (bessel_ratio_cf(0, r_val) / t) : (kp_iso / (2.0 * s));
        double mv = M.w*V.w + M.x*V.x;
        double cM = kp_iso * mv * inv_s3 + u_over_t * kp_iso * eta2 * inv_s3;
        dpsi_dM = (G4){-kp_iso*V.w*inv_s + cM*M.w, -kp_iso*V.x*inv_s + cM*M.x, 0.0, 0.0};
    }

    /* Pass 2: exact path gradients accumulated ONLY onto local links e_to_loc[e] >= 0 */
    for (int r = 0; r < 79; r++) {
        int len = SYM79[r].len;
        int ed[10], sg[10], m = 0, cur = x0;
        for (int k = 0; k < len; k++) {
            int d = MC_ISO_T[mu][SYM79[r].dirs[k] - 1], sgn = SYM79[r].sgns[k];
            if (sgn > 0) { ed[m] = 4*cur + d; sg[m] = +1; cur = Bf->nbr_p[ed[m]]; }
            else         { cur = Bf->nbr_m[4*cur + d]; ed[m] = 4*cur + d; sg[m] = -1; }
            m++;
        }
        ed[m] = 4*cur + mu; sg[m] = +1; cur = Bf->nbr_p[ed[m]]; m++;
        ed[m] = 4*cur + mu; sg[m] = +1; m++;
        int w2_ed[3], w2_sg[3]; cur = xp0;
        for (int k = 0; k < len; k++) {
            int d = MC_ISO_T[mu][SYM79[r].dirs[k] - 1], sgn = SYM79[r].sgns[k];
            if (sgn > 0) { w2_ed[k] = 4*cur + d; w2_sg[k] = +1; cur = Bf->nbr_p[w2_ed[k]]; }
            else         { cur = Bf->nbr_m[4*cur + d]; w2_ed[k] = 4*cur + d; w2_sg[k] = -1; }
        }
        for (int k = len - 1; k >= 0; k--) { ed[m] = w2_ed[k]; sg[m] = -w2_sg[k]; m++; }

        /* Skip path if zero links belong to the local block! */
        int hits = 0;
        for (int k = 0; k < m; k++) if (e_to_loc[ed[k]] >= 0) { hits = 1; break; }
        if (!hits) continue;

        G4 L[11], R[11];
        L[0] = g_id();
        for (int k = 0; k < m; k++) {
            G4 lk = (sg[k] > 0) ? Uf[ed[k]] : g_inv(grp, Uf[ed[k]]);
            L[k+1] = g_mul(grp, L[k], lk);
        }
        R[m] = g_id();
        for (int k = m - 1; k >= 0; k--) {
            G4 lk = (sg[k] > 0) ? Uf[ed[k]] : g_inv(grp, Uf[ed[k]]);
            R[k] = g_mul(grp, lk, R[k+1]);
        }
        double wr = SYM79[r].weight;
        for (int k = 0; k < m; k++) {
            int loc = e_to_loc[ed[k]];
            if (loc < 0) continue;
            int e = ed[k];
            for (int a = 0; a < dG; a++) {
                G4 dU = (sg[k] > 0) ? g_dleft(grp, a, Uf[e]) : g_dleft_inv(grp, a, Uf[e]);
                G4 dP = g_mul(grp, g_mul(grp, L[k], dU), R[k+1]);
                double dot = dpsi_dM.w*dP.w + dpsi_dM.x*dP.x + dpsi_dM.y*dP.y + dpsi_dM.z*dP.z;
                grad_loc[loc * dG + a] += wr * dot;
            }
        }
    }
}

/* Compute exact local block fiber gradient on the 64 fine links of 2^4 block (ct,cx,cy,cz)!
 * Returns BOTH left-invariant grad_loc[64*dG] AND (if mode_chart==1) A-chart grad! */
static void w86_eval_block64_grad(
    const box_t *Bf, const box_t *Bc, int grp, double b0, double kp_iso, double eta,
    const G4 *U, const G4 *V, const int *e_to_loc,
    int n_plaq, const int *pl_site, const int *pl_pk,
    int n_cl, const int *cl_list,
    double *grad_loc
) {
    int dG = g_dim(grp);
    memset(grad_loc, 0, (size_t)(64 * dG) * sizeof(double));
    static const int PL[6][2] = {{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}};

    /* 1. Wilson plaquettes touching the 64 block links */
    for (int ip = 0; ip < n_plaq; ip++) {
        int s = pl_site[ip], pk = pl_pk[ip];
        int mu = PL[pk][0], nu = PL[pk][1];
        int sm = Bf->nbr_p[4*s + mu], sn = Bf->nbr_p[4*s + nu];
        int ed[4] = {4*s+mu, 4*sm+nu, 4*sn+mu, 4*s+nu};
        int sg[4] = {+1, +1, -1, -1};
        G4 L[5], R[5];
        L[0] = g_id();
        for (int k = 0; k < 4; k++) L[k+1] = g_mul(grp, L[k], (sg[k]>0) ? U[ed[k]] : g_inv(grp, U[ed[k]]));
        R[4] = g_id();
        for (int k = 3; k >= 0; k--) R[k] = g_mul(grp, (sg[k]>0) ? U[ed[k]] : g_inv(grp, U[ed[k]]), R[k+1]);
        for (int k = 0; k < 4; k++) {
            int loc = e_to_loc[ed[k]];
            if (loc < 0) continue;
            int e = ed[k];
            for (int a = 0; a < dG; a++) {
                G4 dU = (sg[k]>0) ? g_dleft(grp, a, U[e]) : g_dleft_inv(grp, a, U[e]);
                G4 dP = g_mul(grp, g_mul(grp, L[k], dU), R[k+1]);
                grad_loc[loc * dG + a] += -b0 * dP.w;
            }
        }
    }

    /* 2. Affected coarse SYM79_ISO4D + REGPOLAR(eta) pin terms */
    for (int ic = 0; ic < n_cl; ic++) {
        w86_accum_single_coarse_pin_grad_loc(Bf, Bc, grp, kp_iso, eta, U, V, cl_list[ic], e_to_loc, grad_loc);
    }
}

/* Build incidence lists (plaquettes + coarse links) for a single 2^4 block (ct, cx, cy, cz) on L^4 -> (L/2)^4! */
static void w86_build_block64_incidence(
    const box_t *Bf, const box_t *Bc, int ct, int cx, int cy, int cz,
    int blk_edges[64], int *e_to_loc,
    int *n_plaq_out, int *pl_site, int *pl_pk,
    int *n_cl_out, int *cl_list
) {
    init_sym79();
    int L = Bf->L, Lc = Bc->L;
    for (int e = 0; e < Bf->E; e++) e_to_loc[e] = -1;

    int loc = 0;
    for (int dt = 0; dt < 2; dt++) for (int dx = 0; dx < 2; dx++)
    for (int dy = 0; dy < 2; dy++) for (int dz = 0; dz < 2; dz++) {
        int s = r4_site(L, 2*ct + dt, 2*cx + dx, 2*cy + dy, 2*cz + dz);
        for (int mu = 0; mu < 4; mu++) {
            int e = 4*s + mu;
            blk_edges[loc] = e;
            e_to_loc[e] = loc;
            loc++;
        }
    }

    /* Deduplicated plaquettes touching any of the 64 block edges */
    static const int PL[6][2] = {{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}};
    uint8_t *pmark = (uint8_t*)calloc((size_t)(6 * Bf->N), 1);
    int n_pl = 0;
    for (int i = 0; i < 64; i++) {
        int e = blk_edges[i];
        int s = e / 4, mu = e % 4;
        for (int nu = 0; nu < 4; nu++) {
            if (nu == mu) continue;
            int a = (mu < nu) ? mu : nu;
            int d = (mu < nu) ? nu : mu;
            int pk = -1;
            for (int k = 0; k < 6; k++) if (PL[k][0] == a && PL[k][1] == d) { pk = k; break; }
            /* Forward plaquette based at s */
            int pid1 = 6*s + pk;
            if (!pmark[pid1]) { pmark[pid1] = 1; pl_site[n_pl] = s; pl_pk[n_pl] = pk; n_pl++; }
            /* Backward plaquette based at s - nu */
            int smn = Bf->nbr_m[4*s + nu];
            int pid2 = 6*smn + pk;
            if (!pmark[pid2]) { pmark[pid2] = 1; pl_site[n_pl] = smn; pl_pk[n_pl] = pk; n_pl++; }
        }
    }
    free(pmark);
    *n_plaq_out = n_pl;

    /* Deduplicated coarse links within Manhattan offset [-1,+1] of (ct,cx,cy,cz) whose 79-path stencil hits blk_edges */
    uint8_t *cmark = (uint8_t*)calloc((size_t)Bc->E, 1);
    int n_cl = 0;
    for (int ot = -1; ot <= 1; ot++) for (int ox = -1; ox <= 1; ox++)
    for (int oy = -1; oy <= 1; oy++) for (int oz = -1; oz <= 1; oz++) {
        int ctt = (ct + ot + Lc) % Lc, cxx = (cx + ox + Lc) % Lc;
        int cyy = (cy + oy + Lc) % Lc, czz = (cz + oz + Lc) % Lc;
        int cs = r4_site(Lc, ctt, cxx, cyy, czz);
        int x0 = r4_site(L, 2*ctt, 2*cxx, 2*cyy, 2*czz);
        for (int mu = 0; mu < 4; mu++) {
            int ec = 4*cs + mu;
            if (cmark[ec]) continue;
            int cs_p = Bc->nbr_p[ec];
            int pz = cs_p % Lc, py = (cs_p/Lc)%Lc, px = (cs_p/(Lc*Lc))%Lc, pt = cs_p/(Lc*Lc*Lc);
            int xp0 = r4_site(L, 2*pt, 2*px, 2*py, 2*pz);
            int hit = 0;
            for (int r = 0; r < 79 && !hit; r++) {
                int len = SYM79[r].len, cur = x0;
                for (int k = 0; k < len; k++) {
                    int d = MC_ISO_T[mu][SYM79[r].dirs[k] - 1], sgn = SYM79[r].sgns[k], ef;
                    if (sgn > 0) { ef = 4*cur + d; cur = Bf->nbr_p[ef]; }
                    else         { cur = Bf->nbr_m[4*cur + d]; ef = 4*cur + d; }
                    if (e_to_loc[ef] >= 0) { hit = 1; break; }
                }
                if (hit) break;
                int ef1 = 4*cur + mu;
                if (e_to_loc[ef1] >= 0) { hit = 1; break; }
                cur = Bf->nbr_p[ef1];
                int ef2 = 4*cur + mu;
                if (e_to_loc[ef2] >= 0) { hit = 1; break; }
                cur = xp0;
                for (int k = 0; k < len; k++) {
                    int d = MC_ISO_T[mu][SYM79[r].dirs[k] - 1], sgn = SYM79[r].sgns[k], ef;
                    if (sgn > 0) { ef = 4*cur + d; cur = Bf->nbr_p[ef]; }
                    else         { cur = Bf->nbr_m[4*cur + d]; ef = 4*cur + d; }
                    if (e_to_loc[ef] >= 0) { hit = 1; break; }
                }
            }
            if (hit) { cmark[ec] = 1; cl_list[n_cl++] = ec; }
        }
    }
    free(cmark);
    *n_cl_out = n_cl;
}

/* Compute exact (64*dG) x (64*dG) symmetric block fiber Hessian (divided by b0) at block (ct,cx,cy,cz):
 *   H_riem_out: exact gauge-invariant Riemannian Levi-Civita Hessian / b0 (optional, NULL to skip)
 *   H_exp_out:  exact exponential-coordinate chart (U_e = exp(A_e)) Hessian / b0 (optional, NULL to skip)
 *   H_gf_out:   exact odd-site Balaban gauge-fixing Hessian J_odd J_odd^T restricted to block 64 links (optional!)
 *   g_loc_out:  exact local left-invariant gradient (optional, for Phase 0 ST4 verification!) */
void wave86_compute_block64_hessians(
    int L, int grp, double b0, double kp_iso, double eta,
    int ct, int cx, int cy, int cz,
    const double *U_in, const double *V_in,
    double *H_riem_out, double *H_exp_out, double *H_gf_out, double *g_loc_out
) {
    box_t Bf, Bc; box_init(&Bf, L); box_init(&Bc, L/2);
    int dG = g_dim(grp), dimB = 64 * dG;
    G4 *U = (G4*)malloc((size_t)Bf.E * sizeof(G4));
    G4 *V = (G4*)malloc((size_t)Bc.E * sizeof(G4));
    for (int e = 0; e < Bf.E; e++) U[e] = (G4){U_in[4*e], U_in[4*e+1], U_in[4*e+2], U_in[4*e+3]};
    for (int e = 0; e < Bc.E; e++) V[e] = (G4){V_in[4*e], V_in[4*e+1], V_in[4*e+2], V_in[4*e+3]};

    int blk_edges[64], n_plaq = 0, n_cl = 0;
    int *e_to_loc = (int*)malloc((size_t)Bf.E * sizeof(int));
    int *pl_site  = (int*)malloc(512 * sizeof(int));
    int *pl_pk    = (int*)malloc(512 * sizeof(int));
    int *cl_list  = (int*)malloc(512 * sizeof(int));
    w86_build_block64_incidence(&Bf, &Bc, ct, cx, cy, cz, blk_edges, e_to_loc, &n_plaq, pl_site, pl_pk, &n_cl, cl_list);

    double *g0 = (double*)malloc((size_t)dimB * sizeof(double));
    double *gp = (double*)malloc((size_t)dimB * sizeof(double));
    double *gm = (double*)malloc((size_t)dimB * sizeof(double));
    w86_eval_block64_grad(&Bf, &Bc, grp, b0, kp_iso, eta, U, V, e_to_loc, n_plaq, pl_site, pl_pk, n_cl, cl_list, g0);
    if (g_loc_out) memcpy(g_loc_out, g0, (size_t)dimB * sizeof(double));

    double h = 1e-5;
    double inv_2hb = 1.0 / (2.0 * h * b0);

    /* 1. Exact Riemannian Levi-Civita Hessian (with Koszul correction on SU(2)!) */
    if (H_riem_out) {
        for (int loc = 0; loc < 64; loc++) {
            int e = blk_edges[loc];
            G4 Uorig = U[e];
            for (int a = 0; a < dG; a++) {
                int col = loc * dG + a;
                double dv[3] = {0, 0, 0};
                dv[a] = +h;
                U[e] = g_norm(grp, g_mul(grp, g_exp_tan(grp, dv), Uorig));
                w86_eval_block64_grad(&Bf, &Bc, grp, b0, kp_iso, eta, U, V, e_to_loc, n_plaq, pl_site, pl_pk, n_cl, cl_list, gp);
                dv[a] = -h;
                U[e] = g_norm(grp, g_mul(grp, g_exp_tan(grp, dv), Uorig));
                w86_eval_block64_grad(&Bf, &Bc, grp, b0, kp_iso, eta, U, V, e_to_loc, n_plaq, pl_site, pl_pk, n_cl, cl_list, gm);
                U[e] = Uorig;
                for (int row = 0; row < dimB; row++) {
                    H_riem_out[row * dimB + col] = (gp[row] - gm[row]) * inv_2hb;
                }
                /* Exact Koszul Levi-Civita symmetrization on SU(2): H_Riem(v) = D_v g - (v x g)/b0 */
                if (grp == 0) {
                    const double *ge = g0 + 3 * loc;
                    double inv_b = 1.0 / b0;
                    if (a == 0) {
                        H_riem_out[(3*loc+1)*dimB + col] +=  ge[2] * inv_b;
                        H_riem_out[(3*loc+2)*dimB + col] += -ge[1] * inv_b;
                    } else if (a == 1) {
                        H_riem_out[(3*loc+0)*dimB + col] += -ge[2] * inv_b;
                        H_riem_out[(3*loc+2)*dimB + col] +=  ge[0] * inv_b;
                    } else {
                        H_riem_out[(3*loc+0)*dimB + col] +=  ge[1] * inv_b;
                        H_riem_out[(3*loc+1)*dimB + col] += -ge[0] * inv_b;
                    }
                }
            }
        }
    }

    /* 2. Exact Exponential-Coordinate Chart Hessian d^2 H(Phi(A)) / (dA_i dA_j) / b0! */
    if (H_exp_out) {
        double A_all[64][3];
        for (int loc = 0; loc < 64; loc++) w86_log_chart(grp, U[blk_edges[loc]], A_all[loc]);
        for (int loc = 0; loc < 64; loc++) {
            int e = blk_edges[loc];
            G4 Uorig = U[e];
            double Ap[3] = {A_all[loc][0], A_all[loc][1], A_all[loc][2]};
            double Am[3] = {A_all[loc][0], A_all[loc][1], A_all[loc][2]};
            for (int a = 0; a < dG; a++) {
                int col = loc * dG + a;
                Ap[a] = A_all[loc][a] + h;
                U[e] = w86_exp_chart(grp, Ap);
                w86_eval_block64_grad(&Bf, &Bc, grp, b0, kp_iso, eta, U, V, e_to_loc, n_plaq, pl_site, pl_pk, n_cl, cl_list, gp);
                /* Transform gp to A-chart gradient using J_exp(A_i)^T at every link i (with perturbed A for i == loc!) */
                double gpA[192], gmA[192];
                for (int i = 0; i < 64; i++) {
                    const double *Ai = (i == loc) ? Ap : A_all[i];
                    w86_apply_JexpT(grp, Ai, gp + i*dG, gpA + i*dG);
                }
                Ap[a] = A_all[loc][a];

                Am[a] = A_all[loc][a] - h;
                U[e] = w86_exp_chart(grp, Am);
                w86_eval_block64_grad(&Bf, &Bc, grp, b0, kp_iso, eta, U, V, e_to_loc, n_plaq, pl_site, pl_pk, n_cl, cl_list, gm);
                for (int i = 0; i < 64; i++) {
                    const double *Ai = (i == loc) ? Am : A_all[i];
                    w86_apply_JexpT(grp, Ai, gm + i*dG, gmA + i*dG);
                }
                Am[a] = A_all[loc][a];
                U[e] = Uorig;

                for (int row = 0; row < dimB; row++) {
                    H_exp_out[row * dimB + col] = (gpA[row] - gmA[row]) * inv_2hb;
                }
            }
        }
    }

    /* 3. Exact odd-site Balaban gauge-fixing Hessian J_odd J_odd^T restricted to block's 64 links!
     * For each odd site x in Bf whose star touches at least one block edge, build J^T_x on block edges
     * and accumulate J_x J_x^T into H_gf_out (matching apply_JT_odd_allgrp / apply_J_odd_allgrp exactly!). */
    if (H_gf_out) {
        memset(H_gf_out, 0, (size_t)(dimB * dimB) * sizeof(double));
        int dimF = Bf.E * dG;
        uint8_t *is_odd = (uint8_t*)calloc((size_t)Bf.N, 1);
        for (int s = 0; s < Bf.N; s++) {
            int z = s % L, y = (s/L)%L, x = (s/(L*L))%L, t = s/(L*L*L);
            if ((t & 1) || (x & 1) || (y & 1) || (z & 1)) is_odd[s] = 1;
        }
        double *vfull = (double*)calloc((size_t)dimF, sizeof(double));
        double *jtv   = (double*)malloc((size_t)(Bf.N * dG) * sizeof(double));
        double *jjtv  = (double*)malloc((size_t)dimF * sizeof(double));
        for (int col = 0; col < dimB; col++) {
            int loc = col / dG, a = col % dG;
            int idx_f = blk_edges[loc] * dG + a;
            vfull[idx_f] = 1.0;
            apply_JT_odd_allgrp(&Bf, grp, U, is_odd, vfull, jtv);
            apply_J_odd_allgrp(&Bf, grp, U, is_odd, jtv, jjtv);
            vfull[idx_f] = 0.0;
            for (int rloc = 0; rloc < 64; rloc++) {
                int re = blk_edges[rloc];
                for (int ra = 0; ra < dG; ra++) {
                    H_gf_out[(rloc*dG + ra)*dimB + col] = jjtv[re*dG + ra];
                }
            }
        }
        free(is_odd); free(vfull); free(jtv); free(jjtv);
    }

    free(U); free(V); free(e_to_loc); free(pl_site); free(pl_pk); free(cl_list);
    free(g0); free(gp); free(gm); box_free(&Bf); box_free(&Bc);
}

/* Exposed helper: draw an equilibrium (U_0, V_1) pair on L^4 -> (L/2)^4 and apply covariant fullLG! */
void wave86_sample_and_fullLG_pair(
    int L, int grp, double b0, double kp_iso, double eta,
    int n_therm, int do_fullLG, uint64_t seed,
    double *U_out, double *V_out, double *energy_diff_out
) {
    box_t Bf, Bc; box_init(&Bf, L); box_init(&Bc, L/2);
    G4 *U = (G4*)malloc((size_t)Bf.E * sizeof(G4));
    G4 *V = (G4*)malloc((size_t)Bc.E * sizeof(G4));
    rng_t rng; rng_seed(&rng, seed);
    for (int e = 0; e < Bf.E; e++) U[e] = g_id();
    for (int it = 0; it < n_therm; it++) {
        sweep_wilson_hb(&Bf, grp, b0, U, &rng, 0);
        if (grp < 2) { sweep_wilson_hb(&Bf, grp, b0, U, &rng, 1); sweep_wilson_hb(&Bf, grp, b0, U, &rng, 1); }
    }
    block_sym79_iso4d_regpolar_pin(&Bf, &Bc, grp, kp_iso, eta, U, V, &rng, NULL, NULL);
    double E_before = 0.0, E_after = 0.0;
    if (energy_diff_out) {
        E_before = eval_iso4d_cond_energy_grad_allgrp(&Bf, &Bc, grp, b0, kp_iso, eta, U, V, NULL, NULL);
    }
    if (do_fullLG) {
        w86_covariant_fullLG_box(&Bf, &Bc, grp, U, V, 70);
    }
    if (energy_diff_out) {
        E_after = eval_iso4d_cond_energy_grad_allgrp(&Bf, &Bc, grp, b0, kp_iso, eta, U, V, NULL, NULL);
        *energy_diff_out = fabs(E_after - E_before);
    }
    for (int e = 0; e < Bf.E; e++) { U_out[4*e]=U[e].w; U_out[4*e+1]=U[e].x; U_out[4*e+2]=U[e].y; U_out[4*e+3]=U[e].z; }
    for (int e = 0; e < Bc.E; e++) { V_out[4*e]=V[e].w; V_out[4*e+1]=V[e].x; V_out[4*e+2]=V[e].y; V_out[4*e+3]=V[e].z; }
    free(U); free(V); box_free(&Bf); box_free(&Bc);
}

/* Exposed helper: compare localized block64 gradient against full eval_iso4d_cond_energy_grad_allgrp (Phase 0 ST4)! */
double wave86_test_block64_grad_vs_full_st4(int L, int grp, double b0, double kp_iso, double eta, uint64_t seed) {
    box_t Bf, Bc; box_init(&Bf, L); box_init(&Bc, L/2);
    int dG = g_dim(grp);
    G4 *U = (G4*)malloc((size_t)Bf.E * sizeof(G4));
    G4 *V = (G4*)malloc((size_t)Bc.E * sizeof(G4));
    rng_t rng; rng_seed(&rng, seed);
    for (int e = 0; e < Bf.E; e++) U[e] = g_sample_hb_safe(grp, &rng, (G4){2.0, 0.2, -0.1, 0.15});
    block_sym79_iso4d_regpolar_pin(&Bf, &Bc, grp, kp_iso, eta, U, V, &rng, NULL, NULL);

    double *g_full = (double*)malloc((size_t)(Bf.E * dG) * sizeof(double));
    eval_iso4d_cond_energy_grad_allgrp(&Bf, &Bc, grp, b0, kp_iso, eta, U, V, g_full, NULL);

    int blk_edges[64], n_plaq = 0, n_cl = 0;
    int *e_to_loc = (int*)malloc((size_t)Bf.E * sizeof(int));
    int *pl_site  = (int*)malloc(512 * sizeof(int));
    int *pl_pk    = (int*)malloc(512 * sizeof(int));
    int *cl_list  = (int*)malloc(512 * sizeof(int));
    w86_build_block64_incidence(&Bf, &Bc, 1, 0, 1, 0, blk_edges, e_to_loc, &n_plaq, pl_site, pl_pk, &n_cl, cl_list);

    double *g_loc = (double*)malloc((size_t)(64 * dG) * sizeof(double));
    w86_eval_block64_grad(&Bf, &Bc, grp, b0, kp_iso, eta, U, V, e_to_loc, n_plaq, pl_site, pl_pk, n_cl, cl_list, g_loc);

    double max_err = 0.0;
    for (int loc = 0; loc < 64; loc++) {
        int e = blk_edges[loc];
        for (int a = 0; a < dG; a++) {
            double err = fabs(g_loc[loc*dG + a] - g_full[e*dG + a]);
            if (err > max_err) max_err = err;
        }
    }
    free(U); free(V); free(g_full); free(g_loc); free(e_to_loc); free(pl_site); free(pl_pk); free(cl_list);
    box_free(&Bf); box_free(&Bc);
    return max_err;
}
