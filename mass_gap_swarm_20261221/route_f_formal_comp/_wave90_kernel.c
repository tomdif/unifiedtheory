/*
 * _wave90_kernel.c
 * ================
 * Wave 90 Unified C Kernel (Route F — Agent 6):
 *   1. Module 1 (EXP 1 & EXP 2B — Route D `MH4S` Zero-Ghost `15`-Link Block Axial Spanning-Tree Gauge
 *      [`49` Free Links/Block, Delta_FP === 1], Exact Global Periodic Tree-Gauge Fiber Hessians
 *      `Riem_tree / Exp_tree / Exp_tree+HaarJac`, Link-Angle Quantiles, & Eigenvector Defect Localization):
 *      - Canonical 15-link odd-site axial spanning tree per 2^4 Balaban block (1+2+4+8 = 15 tree links,
 *        49 free links/block, 256*49*3 = 37,632 SU(2) DOFs on 8^4->4^4, ZERO Faddeev-Popov ghosts,
 *        ZERO `Obs MH4R-1D` odd-site Z_2 Gribov copy!).
 *      - Exact eigenvector localization analyzer: Link IPR, N_eff = 1/IPR, peak 2^4 block weight,
 *        peak 3^4 neighborhood weight, peak incident max |theta_p|, global rank out of 6*L^4 plaquettes!
 *   2. Module 2 (EXP 2A — `12^4` Gauge-Invariant Large-Plaquette Polymer Percolation & 4D Torus Wrapping):
 *      - Exact edge-sharing (`#307` edge-summable animals!) AND site-sharing 4D polymer BFS across
 *        delta_0 in {pi/4, pi/3, pi/2, 2*pi/3} with exact unwrapped-coordinate torus-wrapping detection!
 *   3. Module 3 (EXP 3 — Exact `S_3 = (1x1, 1x2, L-bent)` Complete-Cut Resampling L_cut vs L_link on
 *      Coarse `V_1 (8^4) S_3`, plus direct reuse of Wave 89 Wilson `rect4_t` for `12^4` & `(16,6,6,6)`!):
 *      - Exact sequential single-link S_3 Gibbs conditional slab resampling P_k^{S_3} with zero-action
 *        flat-holonomy twist cure on U(1) / TRUE O(2)!
 *   4. Module 4 (EXP 4A — Dual-kp High-Precision `V_1 (8^4)` `6x6` SD `S_6` Sampler at b_0 in {8, 20, 40}):
 *      - Shares 16^4 thermalization/skip U_0 across kp = 12.015 & kp = 20.0 simultaneously (2x speedup + CRN!).
 *
 * Strictly inside: /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp/
 * Compile:
 *   cc -O3 -march=native -shared -fPIC -Wall -Wextra -Werror \
 *      -o _wave90_kernel.so _wave90_kernel.c -lm
 */

#include "_wave89_kernel.c"

/* ==================== MODULE 1 (EXP 1 & EXP 2B): 15-LINK BLOCK AXIAL SPANNING-TREE GAUGE ==================== */

static inline int w90_box_site(int L, int t, int x, int y, int z) {
    return ((t * L + x) * L + y) * L + z;
}

static inline int w90_is_axial_tree_link(int L, int e) {
    int s = e / 4, mu = e % 4;
    int z = s % L, y = (s / L) % L, x = (s / (L * L)) % L, t = s / (L * L * L);
    int dt = t & 1, dx = x & 1, dy = y & 1, dz = z & 1;
    if (mu == 0) return (dt == 0 && dx == 0 && dy == 0 && dz == 0);
    if (mu == 1) return (dx == 0 && dy == 0 && dz == 0);
    if (mu == 2) return (dy == 0 && dz == 0);
    return (dz == 0); /* mu == 3: 8 links per 2^4 block; total 1+2+4+8 = 15 tree links/block! */
}

static int w90_build_tree_maps(int L, uint8_t *is_tree, int *free_edges) {
    int E = 4 * L * L * L * L;
    int nf = 0;
    for (int e = 0; e < E; e++) {
        if (w90_is_axial_tree_link(L, e)) {
            is_tree[e] = 1;
        } else {
            is_tree[e] = 0;
            if (free_edges != NULL) free_edges[nf] = e;
            nf++;
        }
    }
    return nf;
}

/* Gauge-fix U on L^4 (L even) to canonical 15-link/block axial spanning-tree gauge using ONLY odd-site
 * gauge transformations g(2y) = I, so coarse M(U), V, S_W(U), and S_pin(U, V) are 100% IDENTICALLY INVARIANT! */
static double w90_fix_block_axial_tree_box(const box_t *Bf, int grp, G4 *U) {
    int L = Bf->L, Lc = L / 2;
    G4 *g = (G4*)malloc((size_t)Bf->N * sizeof(G4));
    for (int s = 0; s < Bf->N; s++) g[s] = g_id();

    for (int ct = 0; ct < Lc; ct++) for (int cx = 0; cx < Lc; cx++)
    for (int cy = 0; cy < Lc; cy++) for (int cz = 0; cz < Lc; cz++) {
        int t0 = 2*ct, x0 = 2*cx, y0 = 2*cy, z0 = 2*cz;
        /* Level 0: even corner g(t0, x0, y0, z0) = I (strictly untouched!) */
        /* Level 1 (mu=0): 1 link */
        {
            int s0 = w90_box_site(L, t0, x0, y0, z0);
            int s1 = w90_box_site(L, t0+1, x0, y0, z0);
            g[s1] = g_norm(grp, g_mul(grp, g[s0], U[4*s0 + 0]));
        }
        /* Level 2 (mu=1): 2 links */
        for (int dt = 0; dt < 2; dt++) {
            int s0 = w90_box_site(L, t0+dt, x0, y0, z0);
            int s1 = w90_box_site(L, t0+dt, x0+1, y0, z0);
            g[s1] = g_norm(grp, g_mul(grp, g[s0], U[4*s0 + 1]));
        }
        /* Level 3 (mu=2): 4 links */
        for (int dt = 0; dt < 2; dt++) for (int dx = 0; dx < 2; dx++) {
            int s0 = w90_box_site(L, t0+dt, x0+dx, y0, z0);
            int s1 = w90_box_site(L, t0+dt, x0+dx, y0+1, z0);
            g[s1] = g_norm(grp, g_mul(grp, g[s0], U[4*s0 + 2]));
        }
        /* Level 4 (mu=3): 8 links */
        for (int dt = 0; dt < 2; dt++) for (int dx = 0; dx < 2; dx++) for (int dy = 0; dy < 2; dy++) {
            int s0 = w90_box_site(L, t0+dt, x0+dx, y0+dy, z0);
            int s1 = w90_box_site(L, t0+dt, x0+dx, y0+dy, z0+1);
            g[s1] = g_norm(grp, g_mul(grp, g[s0], U[4*s0 + 3]));
        }
    }

    double max_tree_err = 0.0;
    for (int s = 0; s < Bf->N; s++) {
        for (int mu = 0; mu < 4; mu++) {
            int e = 4*s + mu;
            int sp = Bf->nbr_p[e];
            G4 Unew = g_norm(grp, g_mul(grp, g_mul(grp, g[s], U[e]), g_inv(grp, g[sp])));
            if (w90_is_axial_tree_link(L, e)) {
                double err = fabs(Unew.w - 1.0) + fabs(Unew.x) + fabs(Unew.y) + fabs(Unew.z);
                if (err > max_tree_err) max_tree_err = err;
                U[e] = g_id();
            } else {
                U[e] = Unew;
            }
        }
    }
    free(g);
    return max_tree_err;
}

static int w90_cmp_double(const void *a, const void *b) {
    double da = *(const double*)a, db = *(const double*)b;
    return (da < db) ? -1 : (da > db ? 1 : 0);
}

/* Exported: apply block axial spanning-tree gauge to U_in -> U_out, returning tree-link error & angle quantiles!
 * stats_out[6]: [max_tree_err, mean_ang, p50_ang, p95_ang, p99_ang, max_ang] (over the 49*V_c free links!). */
void wave90_fix_block_axial_tree(
    int L, int grp, const double *U_in, double *U_out, double stats_out[6]
) {
    box_t Bf; box_init(&Bf, L);
    G4 *U = (G4*)malloc((size_t)Bf.E * sizeof(G4));
    for (int e = 0; e < Bf.E; e++) U[e] = (G4){U_in[4*e], U_in[4*e+1], U_in[4*e+2], U_in[4*e+3]};
    double max_tree_err = w90_fix_block_axial_tree_box(&Bf, grp, U);
    for (int e = 0; e < Bf.E; e++) {
        U_out[4*e+0] = U[e].w; U_out[4*e+1] = U[e].x; U_out[4*e+2] = U[e].y; U_out[4*e+3] = U[e].z;
    }

    int n_free = 49 * (L/2)*(L/2)*(L/2)*(L/2);
    double *angs = (double*)malloc((size_t)n_free * sizeof(double));
    int idx = 0; double sum_a = 0.0;
    for (int e = 0; e < Bf.E; e++) {
        if (w90_is_axial_tree_link(L, e)) continue;
        double A[3]; w86_log_chart(grp, U[e], A);
        double a = (grp == 1) ? fabs(A[0]) : sqrt(A[0]*A[0] + A[1]*A[1] + A[2]*A[2]);
        angs[idx++] = a;
        sum_a += a;
    }
    qsort(angs, (size_t)n_free, sizeof(double), w90_cmp_double);
    stats_out[0] = max_tree_err;
    stats_out[1] = sum_a / (double)n_free;
    stats_out[2] = angs[(int)(0.50 * (n_free - 1))];
    stats_out[3] = angs[(int)(0.95 * (n_free - 1))];
    stats_out[4] = angs[(int)(0.99 * (n_free - 1))];
    stats_out[5] = angs[n_free - 1];
    free(angs); free(U); box_free(&Bf);
}

/* Exported: compute link-angle quantiles on ALL E links (is_tree_only=0) or 49*V_c free links (is_tree_only=1)!
 * q_out[5]: [mean, p50, p95, p99, max]. */
void wave90_eval_link_angle_quantiles(
    int L, int grp, int is_tree_only, const double *U_in, double q_out[5]
) {
    int E = 4 * L * L * L * L;
    double *angs = (double*)malloc((size_t)E * sizeof(double));
    int n = 0; double sum_a = 0.0;
    for (int e = 0; e < E; e++) {
        if (is_tree_only && w90_is_axial_tree_link(L, e)) continue;
        G4 Ue = {U_in[4*e], U_in[4*e+1], U_in[4*e+2], U_in[4*e+3]};
        double A[3]; w86_log_chart(grp, Ue, A);
        double a = (grp == 1) ? fabs(A[0]) : sqrt(A[0]*A[0] + A[1]*A[1] + A[2]*A[2]);
        angs[n++] = a; sum_a += a;
    }
    qsort(angs, (size_t)n, sizeof(double), w90_cmp_double);
    q_out[0] = sum_a / (double)n;
    q_out[1] = angs[(int)(0.50 * (n - 1))];
    q_out[2] = angs[(int)(0.95 * (n - 1))];
    q_out[3] = angs[(int)(0.99 * (n - 1))];
    q_out[4] = angs[n - 1];
    free(angs);
}

/* Exported: Exact `49`-link/block global periodic fiber Hessian matvec in block axial spanning-tree gauge
 * (xi_gf === 0, Delta_FP === 1, ZERO Faddeev-Popov ghosts!).
 *   mode_chart == 0: Riem_tree
 *   mode_chart == 1: Exp_tree (RAW Euclidean action Hessian d^2 S(exp A_free, I_tree)/dA_free^2 / b0)
 *   mode_chart == 2: Exp_tree + exact HaarJac (mode 1 + (1/b0) Hess(-2 log(sin|A|/|A|)) on SU(2)!) */
void wave90_tree_iso4d_hess_matvec(
    int L, int grp, double b0, double kp_iso, double eta, int mode_chart,
    const double *U_tree_in, const double *V_in, const double *g0_tree_in,
    const double *v_free_in, double *w_free_out
) {
    int E = 4 * L * L * L * L;
    int dG = g_dim(grp);
    uint8_t *is_tree = (uint8_t*)malloc((size_t)E);
    int *free_edges  = (int*)malloc((size_t)E * sizeof(int));
    int n_free = w90_build_tree_maps(L, is_tree, free_edges);

    double *v_full = (double*)calloc((size_t)(E * dG), sizeof(double));
    double *w_full = (double*)calloc((size_t)(E * dG), sizeof(double));
    for (int i = 0; i < n_free; i++) {
        int e = free_edges[i];
        for (int a = 0; a < dG; a++) v_full[e*dG + a] = v_free_in[i*dG + a];
    }

    wave88_global_iso4d_hess_matvec(
        L, grp, b0, kp_iso, eta, /*xi_gf=*/0.0, mode_chart,
        U_tree_in, V_in, g0_tree_in, v_full, w_full
    );

    for (int i = 0; i < n_free; i++) {
        int e = free_edges[i];
        for (int a = 0; a < dG; a++) w_free_out[i*dG + a] = w_full[e*dG + a];
    }
    free(is_tree); free(free_edges); free(v_full); free(w_full);
}

/* Exported: Compute exact eigenvector spatial localization & peak incident plaquette curvature!
 * Works for BOTH fullLG (is_tree_mode=0, len=E*dG) AND tree gauge (is_tree_mode=1, len=n_free*dG)!
 * loc_out[12]:
 *   [0] IPR_link = sum_e w_e^2
 *   [1] N_eff = 1 / IPR_link
 *   [2] w_peak_link = max_e w_e
 *   [3] w_peak_blk  = sum_{e in peak 2^4 block} w_e
 *   [4] w_peak_nb1  = sum_{e within L_inf <= 1 of peak link endpoints} w_e
 *   [5] theta_peak_e   = max |theta_p| over the 6 plaquettes touching peak link e*
 *   [6] theta_peak_nb1 = max |theta_p| over all plaquettes with anchor within L_inf <= 1 of peak site s*
 *   [7] theta_lat_max  = global max |theta_p| over all 6*L^4 plaquettes
 *   [8] theta_lat_p99  = global 99th percentile |theta_p|
 *   [9] theta_lat_med  = global median |theta_p|
 *  [10] rank_theta_peak_e   = exact 1-based rank of theta_peak_e among all 6*L^4 plaquettes
 *  [11] rank_theta_peak_nb1 = exact 1-based rank of theta_peak_nb1 among all 6*L^4 plaquettes */
void wave90_analyze_evec_localization(
    int L, int grp, int is_tree_mode, const double *U_in, const double *v_in, double loc_out[12]
) {
    box_t B; box_init(&B, L);
    int dG = g_dim(grp);
    G4 *U = (G4*)malloc((size_t)B.E * sizeof(G4));
    for (int e = 0; e < B.E; e++) U[e] = (G4){U_in[4*e], U_in[4*e+1], U_in[4*e+2], U_in[4*e+3]};

    double *we = (double*)calloc((size_t)B.E, sizeof(double));
    if (!is_tree_mode) {
        for (int e = 0; e < B.E; e++) {
            double s2 = 0.0;
            for (int a = 0; a < dG; a++) { double x = v_in[e*dG + a]; s2 += x*x; }
            we[e] = s2;
        }
    } else {
        int idx = 0;
        for (int e = 0; e < B.E; e++) {
            if (w90_is_axial_tree_link(L, e)) continue;
            double s2 = 0.0;
            for (int a = 0; a < dG; a++) { double x = v_in[idx*dG + a]; s2 += x*x; }
            we[e] = s2;
            idx++;
        }
    }

    double wtot = 0.0;
    for (int e = 0; e < B.E; e++) wtot += we[e];
    if (wtot < 1e-30) wtot = 1.0;
    double ipr = 0.0, wmax = -1.0;
    int e_peak = 0;
    for (int e = 0; e < B.E; e++) {
        we[e] /= wtot;
        ipr += we[e] * we[e];
        if (we[e] > wmax) { wmax = we[e]; e_peak = e; }
    }

    int s_peak = e_peak / 4, mu_peak = e_peak % 4;
    int zp = s_peak % L, yp = (s_peak / L) % L, xp = (s_peak / (L*L)) % L, tp = s_peak / (L*L*L);
    int bt = tp / 2, bx = xp / 2, by = yp / 2, bz = zp / 2;
    int sp2 = B.nbr_p[e_peak];
    int z2 = sp2 % L, y2 = (sp2 / L) % L, x2 = (sp2 / (L*L)) % L, t2 = sp2 / (L*L*L);

    double w_blk = 0.0, w_nb1 = 0.0;
    for (int e = 0; e < B.E; e++) {
        int s = e / 4;
        int z = s % L, y = (s / L) % L, x = (s / (L*L)) % L, t = s / (L*L*L);
        if (t/2 == bt && x/2 == bx && y/2 == by && z/2 == bz) w_blk += we[e];

        int dt1 = abs(t - tp); if (dt1 > L/2) dt1 = L - dt1;
        int dx1 = abs(x - xp); if (dx1 > L/2) dx1 = L - dx1;
        int dy1 = abs(y - yp); if (dy1 > L/2) dy1 = L - dy1;
        int dz1 = abs(z - zp); if (dz1 > L/2) dz1 = L - dz1;
        int d1 = dt1; if (dx1 > d1) d1 = dx1; if (dy1 > d1) d1 = dy1; if (dz1 > d1) d1 = dz1;

        int dt2 = abs(t - t2); if (dt2 > L/2) dt2 = L - dt2;
        int dx2 = abs(x - x2); if (dx2 > L/2) dx2 = L - dx2;
        int dy2 = abs(y - y2); if (dy2 > L/2) dy2 = L - dy2;
        int dz2 = abs(z - z2); if (dz2 > L/2) dz2 = L - dz2;
        int d2 = dt2; if (dx2 > d2) d2 = dx2; if (dy2 > d2) d2 = dy2; if (dz2 > d2) d2 = dz2;

        if (d1 <= 1 || d2 <= 1) w_nb1 += we[e];
    }

    /* Compute all 6*N plaquette angles |theta_p| = acos(clip(P.w, -1, 1)) */
    static const int PL[6][2] = {{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}};
    int Np = 6 * B.N;
    double *th_all = (double*)malloc((size_t)Np * sizeof(double));
    double th_peak_e = 0.0, th_peak_nb1 = 0.0;

    for (int s = 0; s < B.N; s++) {
        int z = s % L, y = (s / L) % L, x = (s / (L*L)) % L, t = s / (L*L*L);
        int dt1 = abs(t - tp); if (dt1 > L/2) dt1 = L - dt1;
        int dx1 = abs(x - xp); if (dx1 > L/2) dx1 = L - dx1;
        int dy1 = abs(y - yp); if (dy1 > L/2) dy1 = L - dy1;
        int dz1 = abs(z - zp); if (dz1 > L/2) dz1 = L - dz1;
        int d1 = dt1; if (dx1 > d1) d1 = dx1; if (dy1 > d1) d1 = dy1; if (dz1 > d1) d1 = dz1;

        int dt2 = abs(t - t2); if (dt2 > L/2) dt2 = L - dt2;
        int dx2 = abs(x - x2); if (dx2 > L/2) dx2 = L - dx2;
        int dy2 = abs(y - y2); if (dy2 > L/2) dy2 = L - dy2;
        int dz2 = abs(z - z2); if (dz2 > L/2) dz2 = L - dz2;
        int d2 = dt2; if (dx2 > d2) d2 = dx2; if (dy2 > d2) d2 = dy2; if (dz2 > d2) d2 = dz2;

        for (int pk = 0; pk < 6; pk++) {
            int a = PL[pk][0], d = PL[pk][1];
            int sa = B.nbr_p[4*s + a], sd = B.nbr_p[4*s + d];
            G4 p = g_mul(grp, g_mul(grp, U[4*s + a], U[4*sa + d]),
                              g_mul(grp, g_inv(grp, U[4*sd + a]), g_inv(grp, U[4*s + d])));
            double cw = p.w; if (cw > 1.0) cw = 1.0; if (cw < -1.0) cw = -1.0;
            double th = acos(cw);
            th_all[6*s + pk] = th;

            int e0 = 4*s + a, e1 = 4*sa + d, e2 = 4*sd + a, e3 = 4*s + d;
            if (e0 == e_peak || e1 == e_peak || e2 == e_peak || e3 == e_peak) {
                if (th > th_peak_e) th_peak_e = th;
            }
            if (d1 <= 1 || d2 <= 1) {
                if (th > th_peak_nb1) th_peak_nb1 = th;
            }
        }
    }
    (void)mu_peak;

    int rank_e = 1, rank_nb1 = 1;
    for (int i = 0; i < Np; i++) {
        if (th_all[i] > th_peak_e   + 1e-12) rank_e++;
        if (th_all[i] > th_peak_nb1 + 1e-12) rank_nb1++;
    }
    qsort(th_all, (size_t)Np, sizeof(double), w90_cmp_double);

    loc_out[0]  = ipr;
    loc_out[1]  = 1.0 / ipr;
    loc_out[2]  = wmax;
    loc_out[3]  = w_blk;
    loc_out[4]  = w_nb1;
    loc_out[5]  = th_peak_e;
    loc_out[6]  = th_peak_nb1;
    loc_out[7]  = th_all[Np - 1];
    loc_out[8]  = th_all[(int)(0.99 * (Np - 1))];
    loc_out[9]  = th_all[(int)(0.50 * (Np - 1))];
    loc_out[10] = (double)rank_e;
    loc_out[11] = (double)rank_nb1;

    free(th_all); free(we); free(U); box_free(&B);
}

/* Phase 0 ST1: Deterministic audit of 15-link block axial spanning-tree gauge on 4^4 -> 2^4!
 * Checks: (a) tree links === I (<=1e-15), (b) exact S_W + S_pin invariance (<=1e-12),
 * (c) exact FD verification of Riem_tree, Exp_tree, & Exp_tree+HaarJac directional 2nd derivatives,
 * (d) exact symmetry |<u, H v> - <v, H u>| <= 1e-10! */
void wave90_test_tree_gauge_st1(int grp, double b0, uint64_t seed, double out[8]) {
    int L = 4;
    box_t Bf, Bc; box_init(&Bf, L); box_init(&Bc, L/2);
    int dG = g_dim(grp), E = Bf.E;
    int n_free = 49 * Bc.N, dim_f = n_free * dG;
    double kp = 12.015 * b0, eta = 0.05;

    G4 *U  = (G4*)malloc((size_t)E * sizeof(G4));
    G4 *V  = (G4*)malloc((size_t)Bc.E * sizeof(G4));
    rng_t rng; rng_seed(&rng, seed);
    for (int e = 0; e < E; e++) U[e] = g_id();
    for (int it = 0; it < 20; it++) {
        sweep_wilson_hb(&Bf, grp, b0, U, &rng, 0);
        sweep_wilson_hb(&Bf, grp, b0, U, &rng, 1);
    }
    block_sym79_iso4d_regpolar_pin(&Bf, &Bc, grp, kp, eta, U, V, &rng, NULL, NULL);
    w86_covariant_fullLG_box(&Bf, &Bc, grp, U, V, 80);

    double *g0_lg   = (double*)malloc((size_t)(E * dG) * sizeof(double));
    double *g0_tree = (double*)malloc((size_t)(E * dG) * sizeof(double));
    double E_lg = eval_iso4d_cond_energy_grad_allgrp(&Bf, &Bc, grp, b0, kp, eta, U, V, g0_lg, NULL);

    double max_tree_err = w90_fix_block_axial_tree_box(&Bf, grp, U);
    double E_tree = eval_iso4d_cond_energy_grad_allgrp(&Bf, &Bc, grp, b0, kp, eta, U, V, g0_tree, NULL);

    double *U_arr = (double*)malloc((size_t)(4 * E) * sizeof(double));
    double *V_arr = (double*)malloc((size_t)(4 * Bc.E) * sizeof(double));
    for (int e = 0; e < E; e++) { U_arr[4*e]=U[e].w; U_arr[4*e+1]=U[e].x; U_arr[4*e+2]=U[e].y; U_arr[4*e+3]=U[e].z; }
    for (int e = 0; e < Bc.E; e++) { V_arr[4*e]=V[e].w; V_arr[4*e+1]=V[e].x; V_arr[4*e+2]=V[e].y; V_arr[4*e+3]=V[e].z; }

    /* Random unit test directions v, u on 49*V_c free links */
    double *v = (double*)malloc((size_t)dim_f * sizeof(double));
    double *u = (double*)malloc((size_t)dim_f * sizeof(double));
    double nv = 0.0, nu = 0.0;
    for (int i = 0; i < dim_f; i++) {
        v[i] = 2.0 * rng_uniform(&rng) - 1.0; nv += v[i]*v[i];
        u[i] = 2.0 * rng_uniform(&rng) - 1.0; nu += u[i]*u[i];
    }
    nv = sqrt(nv); nu = sqrt(nu);
    for (int i = 0; i < dim_f; i++) { v[i] /= nv; u[i] /= nu; }

    double *Hv = (double*)malloc((size_t)dim_f * sizeof(double));
    double *Hu = (double*)malloc((size_t)dim_f * sizeof(double));
    uint8_t *is_tree = (uint8_t*)malloc((size_t)E);
    int *free_edges  = (int*)malloc((size_t)E * sizeof(int));
    w90_build_tree_maps(L, is_tree, free_edges);

    double fd_errs[3] = {0, 0, 0}, sym_errs[3] = {0, 0, 0};
    double h = 1e-4;
    G4 *Ut = (G4*)malloc((size_t)E * sizeof(G4));
    double *A0 = (double*)malloc((size_t)(3 * E) * sizeof(double));
    for (int e = 0; e < E; e++) w86_log_chart(grp, U[e], A0 + 3*e);

    for (int mc = 0; mc < 3; mc++) {
        wave90_tree_iso4d_hess_matvec(L, grp, b0, kp, eta, mc, U_arr, V_arr, g0_tree, v, Hv);
        wave90_tree_iso4d_hess_matvec(L, grp, b0, kp, eta, mc, U_arr, V_arr, g0_tree, u, Hu);
        double vHv = 0.0, uHv = 0.0, vHu = 0.0;
        for (int i = 0; i < dim_f; i++) { vHv += v[i]*Hv[i]; uHv += u[i]*Hv[i]; vHu += v[i]*Hu[i]; }
        sym_errs[mc] = fabs(uHv - vHu);

        /* Direct 2nd-order scalar FD of (S_tree + (mc==2 ? Phi_J : 0)) / b0 along v! */
        double E_pm[2] = {0.0, 0.0};
        double E_0 = E_tree;
        if (mc == 2 && grp == 0) {
            for (int i = 0; i < n_free; i++) {
                int e = free_edges[i];
                double r = sqrt(A0[3*e]*A0[3*e] + A0[3*e+1]*A0[3*e+1] + A0[3*e+2]*A0[3*e+2]);
                E_0 += (r > 1e-8) ? -2.0 * log(sin(r) / r) : (r*r/3.0);
            }
        }
        for (int sg = 0; sg < 2; sg++) {
            double step = (sg == 0) ? +h : -h;
            memcpy(Ut, U, (size_t)E * sizeof(G4));
            double jac_val = 0.0;
            for (int i = 0; i < n_free; i++) {
                int e = free_edges[i];
                if (mc == 0) {
                    double dv[3] = {0, 0, 0};
                    for (int a = 0; a < dG; a++) dv[a] = step * v[i*dG + a];
                    Ut[e] = g_norm(grp, g_mul(grp, g_exp_tan(grp, dv), U[e]));
                } else {
                    double A[3] = {A0[3*e], A0[3*e+1], A0[3*e+2]};
                    for (int a = 0; a < dG; a++) A[a] += step * v[i*dG + a];
                    Ut[e] = w86_exp_chart(grp, A);
                    if (mc == 2 && grp == 0) {
                        double r = sqrt(A[0]*A[0] + A[1]*A[1] + A[2]*A[2]);
                        jac_val += (r > 1e-8) ? -2.0 * log(sin(r) / r) : (r*r/3.0);
                    }
                }
            }
            E_pm[sg] = eval_iso4d_cond_energy_grad_allgrp(&Bf, &Bc, grp, b0, kp, eta, Ut, V, NULL, NULL) + jac_val;
        }
        double fd_vHv = (E_pm[0] - 2.0 * E_0 + E_pm[1]) / (h * h * b0);
        fd_errs[mc] = fabs(vHv - fd_vHv) / (1.0 + fabs(fd_vHv));
    }

    out[0] = max_tree_err;
    out[1] = fabs(E_tree - E_lg);
    out[2] = fd_errs[0];
    out[3] = fd_errs[1];
    out[4] = fd_errs[2];
    out[5] = sym_errs[0];
    out[6] = sym_errs[1];
    out[7] = sym_errs[2];

    free(A0); free(Ut); free(is_tree); free(free_edges);
    free(Hv); free(Hu); free(v); free(u);
    free(U_arr); free(V_arr); free(g0_lg); free(g0_tree);
    free(U); free(V); box_free(&Bf); box_free(&Bc);
}

/* ==================== MODULE 2 (EXP 2A): 12^4 LARGE-PLAQUETTE POLYMER PERCOLATION ==================== */

typedef struct {
    int L, N, E, Np;
    int *edge_plaqs; /* 6 * E */
    int *site_plaqs; /* 24 * N */
    int *plaq_edges; /* 4 * Np */
    int *plaq_sites; /* 4 * Np */
    int *plaq_coord; /* 4 * Np: (t, x, y, z) anchor of each plaquette */
} plaq_graph_t;

static void w90_plaq_graph_init(plaq_graph_t *PG, const box_t *B) {
    static const int PL[6][2] = {{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}};
    int L = B->L, N = B->N, E = B->E, Np = 6 * N;
    PG->L = L; PG->N = N; PG->E = E; PG->Np = Np;
    PG->edge_plaqs = (int*)malloc((size_t)(6 * E) * sizeof(int));
    PG->site_plaqs = (int*)malloc((size_t)(24 * N) * sizeof(int));
    PG->plaq_edges = (int*)malloc((size_t)(4 * Np) * sizeof(int));
    PG->plaq_sites = (int*)malloc((size_t)(4 * Np) * sizeof(int));
    PG->plaq_coord = (int*)malloc((size_t)(4 * Np) * sizeof(int));
    int *edeg = (int*)calloc((size_t)E, sizeof(int));
    int *sdeg = (int*)calloc((size_t)N, sizeof(int));

    for (int s = 0; s < N; s++) {
        int z = s % L, y = (s / L) % L, x = (s / (L*L)) % L, t = s / (L*L*L);
        for (int pk = 0; pk < 6; pk++) {
            int p = 6*s + pk;
            int a = PL[pk][0], d = PL[pk][1];
            int sa = B->nbr_p[4*s + a], sd = B->nbr_p[4*s + d], sad = B->nbr_p[4*sa + d];
            int es[4] = {4*s + a, 4*sa + d, 4*sd + a, 4*s + d};
            int ss[4] = {s, sa, sd, sad};
            PG->plaq_coord[4*p+0] = t; PG->plaq_coord[4*p+1] = x;
            PG->plaq_coord[4*p+2] = y; PG->plaq_coord[4*p+3] = z;
            for (int k = 0; k < 4; k++) {
                PG->plaq_edges[4*p + k] = es[k];
                PG->plaq_sites[4*p + k] = ss[k];
                PG->edge_plaqs[6*es[k] + (edeg[es[k]]++)] = p;
                PG->site_plaqs[24*ss[k] + (sdeg[ss[k]]++)] = p;
            }
        }
    }
    free(edeg); free(sdeg);
}

static void w90_plaq_graph_free(plaq_graph_t *PG) {
    free(PG->edge_plaqs); free(PG->site_plaqs);
    free(PG->plaq_edges); free(PG->plaq_sites); free(PG->plaq_coord);
}

static inline int w90_min_img_step(int c1, int c2, int L) {
    int d = c2 - c1;
    if (d > L / 2)  d -= L;
    if (d < -L / 2) d += L;
    return d;
}

/* Exact BFS over bad plaquettes (`is_bad[p] == 1`) for adjacency mode:
 *   adj_mode == 0: edge-sharing (`#307` edge-summable animals!)
 *   adj_mode == 1: site-sharing (vertex-connected polymers!)
 * Returns: [max_clust_size, n_clust, wrapped_flag (0/1), sum_c2_over_nbad] */
static void w90_bfs_polymers(
    const plaq_graph_t *PG, const uint8_t *is_bad, int adj_mode,
    int *queue, uint8_t *vis, int *pos, double res[4]
) {
    int Np = PG->Np, L = PG->L;
    memset(vis, 0, (size_t)Np);
    int max_sz = 0, n_cl = 0, wrapped = 0, n_bad = 0;
    double sum_sz2 = 0.0;

    for (int p0 = 0; p0 < Np; p0++) {
        if (!is_bad[p0] || vis[p0]) continue;
        n_cl++;
        int qh = 0, qt = 0;
        vis[p0] = 1;
        pos[4*p0+0] = 0; pos[4*p0+1] = 0; pos[4*p0+2] = 0; pos[4*p0+3] = 0;
        queue[qt++] = p0;

        while (qh < qt) {
            int p = queue[qh++];
            int ct = PG->plaq_coord[4*p+0], cx = PG->plaq_coord[4*p+1];
            int cy = PG->plaq_coord[4*p+2], cz = PG->plaq_coord[4*p+3];
            int pt = pos[4*p+0], px = pos[4*p+1], py = pos[4*p+2], pz = pos[4*p+3];

            if (adj_mode == 0) {
                for (int k = 0; k < 4; k++) {
                    int e = PG->plaq_edges[4*p + k];
                    const int *nbrs = PG->edge_plaqs + 6*e;
                    for (int j = 0; j < 6; j++) {
                        int q = nbrs[j];
                        if (q == p || !is_bad[q]) continue;
                        int nt = pt + w90_min_img_step(ct, PG->plaq_coord[4*q+0], L);
                        int nx = px + w90_min_img_step(cx, PG->plaq_coord[4*q+1], L);
                        int ny = py + w90_min_img_step(cy, PG->plaq_coord[4*q+2], L);
                        int nz = pz + w90_min_img_step(cz, PG->plaq_coord[4*q+3], L);
                        if (!vis[q]) {
                            vis[q] = 1;
                            pos[4*q+0] = nt; pos[4*q+1] = nx; pos[4*q+2] = ny; pos[4*q+3] = nz;
                            queue[qt++] = q;
                        } else if (pos[4*q+0] != nt || pos[4*q+1] != nx || pos[4*q+2] != ny || pos[4*q+3] != nz) {
                            wrapped = 1;
                        }
                    }
                }
            } else {
                for (int k = 0; k < 4; k++) {
                    int s = PG->plaq_sites[4*p + k];
                    const int *nbrs = PG->site_plaqs + 24*s;
                    for (int j = 0; j < 24; j++) {
                        int q = nbrs[j];
                        if (q == p || !is_bad[q]) continue;
                        int nt = pt + w90_min_img_step(ct, PG->plaq_coord[4*q+0], L);
                        int nx = px + w90_min_img_step(cx, PG->plaq_coord[4*q+1], L);
                        int ny = py + w90_min_img_step(cy, PG->plaq_coord[4*q+2], L);
                        int nz = pz + w90_min_img_step(cz, PG->plaq_coord[4*q+3], L);
                        if (!vis[q]) {
                            vis[q] = 1;
                            pos[4*q+0] = nt; pos[4*q+1] = nx; pos[4*q+2] = ny; pos[4*q+3] = nz;
                            queue[qt++] = q;
                        } else if (pos[4*q+0] != nt || pos[4*q+1] != nx || pos[4*q+2] != ny || pos[4*q+3] != nz) {
                            wrapped = 1;
                        }
                    }
                }
            }
        }
        int sz = qt;
        if (sz > max_sz) max_sz = sz;
        n_bad += sz;
        sum_sz2 += (double)sz * (double)sz;
    }

    res[0] = (double)max_sz;
    res[1] = (double)n_cl;
    res[2] = (double)wrapped;
    res[3] = (n_bad > 0) ? (sum_sz2 / (double)n_bad) : 0.0;
}

/* Phase 0 ST2: Deterministic synthetic tests of 4D plaquette polymer BFS & torus-wrapping detector on L=6!
 * out[9]:
 *   [0..1]: isolated single bad plaquette -> max_sz_edge (1), wrap_edge (0)
 *   [2..3]: wrapping length-L ribbon along t-axis -> max_sz_edge (6), wrap_edge (1)
 *   [4..5]: open length-(L-1) ribbon along t-axis -> max_sz_edge (5), wrap_edge (0)
 *   [6..8]: two plaquettes sharing ONLY a single corner site -> edge_n_cl (2), site_n_cl (1), site_max_sz (2) */
void wave90_test_percolation_st2(double out[9]) {
    int L = 6;
    box_t B; box_init(&B, L);
    plaq_graph_t PG; w90_plaq_graph_init(&PG, &B);
    uint8_t *bad = (uint8_t*)calloc((size_t)PG.Np, 1);
    int *queue = (int*)malloc((size_t)PG.Np * sizeof(int));
    uint8_t *vis = (uint8_t*)malloc((size_t)PG.Np);
    int *pos = (int*)malloc((size_t)(4 * PG.Np) * sizeof(int));
    double r[4];

    /* Case 1: isolated single plaquette (0,0,0,0), plane (0,1) */
    bad[6 * w90_box_site(L, 0, 0, 0, 0) + 0] = 1;
    w90_bfs_polymers(&PG, bad, 0, queue, vis, pos, r);
    out[0] = r[0]; out[1] = r[2];

    /* Case 2: full wrapping ribbon of L=6 edge-sharing (0,1) plaquettes along t=0..5 */
    memset(bad, 0, (size_t)PG.Np);
    for (int t = 0; t < L; t++) bad[6 * w90_box_site(L, t, 0, 0, 0) + 0] = 1;
    w90_bfs_polymers(&PG, bad, 0, queue, vis, pos, r);
    out[2] = r[0]; out[3] = r[2];

    /* Case 3: open ribbon of L-1=5 plaquettes (does NOT wrap!) */
    bad[6 * w90_box_site(L, L-1, 0, 0, 0) + 0] = 0;
    w90_bfs_polymers(&PG, bad, 0, queue, vis, pos, r);
    out[4] = r[0]; out[5] = r[2];

    /* Case 4: corner-only pair: (0,0,0,0) plane (0,1) and (1,1,0,0) plane (2,3) share ONLY corner (1,1,0,0)! */
    memset(bad, 0, (size_t)PG.Np);
    bad[6 * w90_box_site(L, 0, 0, 0, 0) + 0] = 1; /* corners (0,0,0,0),(1,0,0,0),(0,1,0,0),(1,1,0,0) */
    bad[6 * w90_box_site(L, 1, 1, 0, 0) + 5] = 1; /* plane (2,3) at (1,1,0,0) */
    w90_bfs_polymers(&PG, bad, 0, queue, vis, pos, r);
    out[6] = r[1]; /* MUST be 2 (disconnected by edge-sharing!) */
    w90_bfs_polymers(&PG, bad, 1, queue, vis, pos, r);
    out[7] = r[1]; /* MUST be 1 (connected by site-sharing!) */
    out[8] = r[0]; /* MUST be 2 */

    free(bad); free(queue); free(vis); free(pos);
    w90_plaq_graph_free(&PG); box_free(&B);
}

/* EXP 2A: Run 4D polymer percolation MC on L^4 across 4 thresholds delta_0 in {pi/4, pi/3, pi/2, 2*pi/3}!
 * Per threshold k in 0..3, outputs 7 averages (total 28 + 2 global = 30 doubles):
 *   out[7*k + 0] = mean p_bad
 *   out[7*k + 1] = mean max_clust_edge_frac
 *   out[7*k + 2] = mean wrap_edge_prob
 *   out[7*k + 3] = mean edge_mean_clust_size (chi_pol = sum sz^2 / n_bad)
 *   out[7*k + 4] = mean max_clust_site_frac
 *   out[7*k + 5] = mean wrap_site_prob
 *   out[7*k + 6] = mean site_mean_clust_size
 *   out[28] = mean max_theta_p, out[29] = mean avg_plaq (<1/2 Tr P>) */
void run_wave90_exp2a_percolation_chain(
    int L, int grp, double beta, int n_therm, int n_meas, int n_skip, uint64_t seed, double out[30]
) {
    static const int PL[6][2] = {{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}};
    static const double THRS[4] = {M_PI/4.0, M_PI/3.0, M_PI/2.0, 2.0*M_PI/3.0};
    box_t B; box_init(&B, L);
    plaq_graph_t PG; w90_plaq_graph_init(&PG, &B);
    G4 *U = (G4*)malloc((size_t)B.E * sizeof(G4));
    double *th = (double*)malloc((size_t)PG.Np * sizeof(double));
    uint8_t *bad = (uint8_t*)malloc((size_t)PG.Np);
    int *queue = (int*)malloc((size_t)PG.Np * sizeof(int));
    uint8_t *vis = (uint8_t*)malloc((size_t)PG.Np);
    int *pos = (int*)malloc((size_t)(4 * PG.Np) * sizeof(int));
    rng_t rng; rng_seed(&rng, seed);

    for (int e = 0; e < B.E; e++) U[e] = g_id();
    for (int it = 0; it < n_therm; it++) {
        sweep_wilson_hb(&B, grp, beta, U, &rng, 0);
        sweep_wilson_hb(&B, grp, beta, U, &rng, 1);
        sweep_wilson_hb(&B, grp, beta, U, &rng, 1);
    }

    for (int i = 0; i < 30; i++) out[i] = 0.0;
    double inv_Np = 1.0 / (double)PG.Np;

    for (int m = 0; m < n_meas; m++) {
        for (int sk = 0; sk < n_skip; sk++) {
            sweep_wilson_hb(&B, grp, beta, U, &rng, 0);
            sweep_wilson_hb(&B, grp, beta, U, &rng, 1);
            sweep_wilson_hb(&B, grp, beta, U, &rng, 1);
        }
        double max_th = 0.0, sum_pw = 0.0;
        for (int s = 0; s < B.N; s++) {
            for (int pk = 0; pk < 6; pk++) {
                int a = PL[pk][0], d = PL[pk][1];
                int sa = B.nbr_p[4*s + a], sd = B.nbr_p[4*s + d];
                G4 p = g_mul(grp, g_mul(grp, U[4*s + a], U[4*sa + d]),
                                  g_mul(grp, g_inv(grp, U[4*sd + a]), g_inv(grp, U[4*s + d])));
                double cw = p.w; if (cw > 1.0) cw = 1.0; if (cw < -1.0) cw = -1.0;
                double t = acos(cw);
                th[6*s + pk] = t;
                if (t > max_th) max_th = t;
                sum_pw += p.w;
            }
        }
        out[28] += max_th;
        out[29] += sum_pw * inv_Np;

        for (int k = 0; k < 4; k++) {
            double thr = THRS[k];
            int nb = 0;
            for (int p = 0; p < PG.Np; p++) {
                uint8_t b = (th[p] > thr) ? 1 : 0;
                bad[p] = b; nb += b;
            }
            double re[4], rs[4];
            w90_bfs_polymers(&PG, bad, 0, queue, vis, pos, re);
            w90_bfs_polymers(&PG, bad, 1, queue, vis, pos, rs);
            out[7*k + 0] += (double)nb * inv_Np;
            out[7*k + 1] += re[0] * inv_Np;
            out[7*k + 2] += re[2];
            out[7*k + 3] += re[3];
            out[7*k + 4] += rs[0] * inv_Np;
            out[7*k + 5] += rs[2];
            out[7*k + 6] += rs[3];
        }
    }

    double inv_m = 1.0 / (double)n_meas;
    for (int i = 0; i < 30; i++) out[i] *= inv_m;

    free(U); free(th); free(bad); free(queue); free(vis); free(pos);
    w90_plaq_graph_free(&PG); box_free(&B);
}

/* ==================== MODULE 3 (EXP 3): COARSE V_1 (8^4) S_3 COMPLETE-CUT L_cut VS L_link ==================== */

/* Exact sequential single-link S_3 heat-bath (+ optional OR) sweep over the interior slab strictly between
 * cuts t_{k-1} and t_{k+1} (span = 2q), holding EVERY link outside the open slab strictly fixed! */
static void w90_resample_complete_cut_s3(
    const box_t *B, int grp, double c0, double c1, double c2,
    int r, int k_cut, int n_br_sweeps, G4 *U, rng_t *rng
) {
    int L = B->L, q = L / r;
    int t_left = ((k_cut + r - 1) % r) * q;
    int span = 2 * q;

    for (int sw = 0; sw < n_br_sweeps; sw++) {
        int do_or = (grp < 2) ? (sw & 1) : 0;
        for (int j = 0; j < span; j++) {
            int t = (t_left + j) % L;
            int mu_max = (j == 0) ? 1 : 4;
            for (int x = 0; x < L; x++) for (int y = 0; y < L; y++) for (int z = 0; z < L; z++) {
                int s = w90_box_site(L, t, x, y, z);
                for (int mu = 0; mu < mu_max; mu++) {
                    G4 K = w86_single_link_staple_s3(B, grp, c0, c1, c2, U, s, mu);
                    if (!do_or) U[4*s + mu] = g_sample_hb_safe(grp, rng, K);
                    else        U[4*s + mu] = g_overrelax_staple(grp, U[4*s + mu], K);
                }
            }
        }
    }
}

static void w90_advance_s3_cut_hb(
    const box_t *B, int grp, double c0, double c1, double c2,
    int r, int n_br_sweeps, double dt, G4 *U, rng_t *rng
) {
    int K_upd = w86_poisson_exact(rng, (double)r * dt);
    for (int k = 0; k < K_upd; k++) {
        int kc = (int)(rng_next(rng) % (uint64_t)r);
        w90_resample_complete_cut_s3(B, grp, c0, c1, c2, r, kc, n_br_sweeps, U, rng);
    }
}

static void w90_advance_s3_link_hb(
    const box_t *B, int grp, double c0, double c1, double c2,
    double dt, G4 *U, rng_t *rng
) {
    int K_upd = w86_poisson_exact(rng, (double)B->E * dt);
    for (int k = 0; k < K_upd; k++) {
        int e = (int)(rng_next(rng) % (uint64_t)B->E);
        G4 K = w86_single_link_staple_s3(B, grp, c0, c1, c2, U, e / 4, e % 4);
        U[e] = g_sample_hb_safe(grp, rng, K);
    }
}

static void w90_sweep_s3_seq(const box_t *B, int grp, double c0, double c1, double c2, G4 *U, rng_t *rng, int do_or) {
    for (int e = 0; e < B->E; e++) {
        G4 K = w86_single_link_staple_s3(B, grp, c0, c1, c2, U, e / 4, e % 4);
        if (!do_or) U[e] = g_sample_hb_safe(grp, rng, K);
        else        U[e] = g_overrelax_staple(grp, U[e], K);
    }
}

/* Phase 0 ST3: Verify S_3 flat-holonomy twist dS_S3 == 0, exact P_k^{S_3} exterior freezing (== 0.0),
 * interior mobility (> 0.1), and equilibrium <P_1x1> preservation! */
void wave90_test_s3_cut_st3(int grp, double c0, double c1, double c2, uint64_t seed, double out[5]) {
    int L = 8;
    box_t B; box_init(&B, L);
    rect4_t R; rect4_init(&R, L, L, L, L);
    G4 *U  = (G4*)malloc((size_t)B.E * sizeof(G4));
    G4 *U0 = (G4*)malloc((size_t)B.E * sizeof(G4));
    rng_t rng; rng_seed(&rng, seed);

    for (int e = 0; e < B.E; e++) U[e] = g_id();
    for (int it = 0; it < 16; it++) {
        w90_sweep_s3_seq(&B, grp, c0, c1, c2, U, &rng, 0);
        if (grp < 2) w90_sweep_s3_seq(&B, grp, c0, c1, c2, U, &rng, 1);
    }
    if (grp == 2) {
        for (int e = 0; e < B.E; e++) {
            double th = 0.25 * (2.0 * rng_uniform(&rng) - 1.0);
            U[e] = (G4){cos(th), sin(th), 0.0, 0.0};
        }
    }
    /* Compute exact S_3 action before and after flat twist */
    static const int PL[6][2] = {{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}};
    double S_pre = 0.0, S_post = 0.0;
    for (int pass = 0; pass < 2; pass++) {
        if (pass == 1) w89_apply_flat_poly_twist(&R, grp, U, &rng);
        double E0 = 0.0;
        for (int s = 0; s < B.N; s++) for (int pk = 0; pk < 6; pk++) {
            int a = PL[pk][0], d = PL[pk][1];
            int sa = B.nbr_p[4*s+a], sd = B.nbr_p[4*s+d];
            G4 p = g_mul(grp, g_mul(grp, U[4*s+a], U[4*sa+d]),
                              g_mul(grp, g_inv(grp, U[4*sd+a]), g_inv(grp, U[4*s+d])));
            E0 += c0 * (1.0 - p.w);
        }
        double E1 = accum_rect1x2_allgrp_w80(&B, grp, c1, U, NULL);
        double E2 = accum_lbent_allgrp_w81(&B, grp, c2, U, NULL);
        if (pass == 0) S_pre = E0 + E1 + E2; else S_post = E0 + E1 + E2;
    }

    for (int it = 0; it < 12; it++) w90_sweep_s3_seq(&B, grp, c0, c1, c2, U, &rng, 0);
    memcpy(U0, U, (size_t)B.E * sizeof(G4));
    w90_resample_complete_cut_s3(&B, grp, c0, c1, c2, 4, 1, 8, U, &rng);
    double ext_diff = 0.0, int_diff = 0.0;
    for (int t = 0; t < L; t++) for (int x = 0; x < L; x++) for (int y = 0; y < L; y++) for (int z = 0; z < L; z++) {
        int s = w90_box_site(L, t, x, y, z);
        for (int mu = 0; mu < 4; mu++) {
            int e = 4*s + mu;
            int is_int = (t >= 1 && t <= 3) || (t == 0 && mu == 0);
            double d = fabs(U[e].w-U0[e].w) + fabs(U[e].x-U0[e].x) + fabs(U[e].y-U0[e].y) + fabs(U[e].z-U0[e].z);
            if (is_int) { if (d > int_diff) int_diff = d; }
            else        { if (d > ext_diff) ext_diff = d; }
        }
    }

    /* Check <P> preserved across 8 P_k cycles */
    double p_pre = 0.0, p_post = 0.0;
    for (int it = 0; it < 8; it++) {
        w90_sweep_s3_seq(&B, grp, c0, c1, c2, U, &rng, 0);
        double o[4]; w89_eval_rcut_obs(&R, grp, 4, U, o); p_pre += o[2];
    }
    for (int it = 0; it < 8; it++) {
        for (int kc = 0; kc < 4; kc++) w90_resample_complete_cut_s3(&B, grp, c0, c1, c2, 4, kc, 4, U, &rng);
        double o[4]; w89_eval_rcut_obs(&R, grp, 4, U, o); p_post += o[2];
    }

    out[0] = fabs(S_post - S_pre);
    out[1] = ext_diff;
    out[2] = int_diff;
    out[3] = p_pre / 8.0;
    out[4] = p_post / 8.0;
    free(U); free(U0); rect4_free(&R); box_free(&B);
}

/* EXP 3 (V_1 S_3): Exact two-replica comparison of L_cut vs L_link on L^4 S_3 = (c0, c1, c2)! */
void run_wave90_exp3_s3_cut_vs_link_chain(
    int L, int grp, double c0, double c1, double c2, int r_cuts, int n_br_sweeps,
    int n_therm, int n_outer, int n_skip, uint64_t seed,
    double out_cut[28], double out_lnk[28], double out_mean[4]
) {
    box_t B; box_init(&B, L);
    rect4_t R; rect4_init(&R, L, L, L, L);
    G4 *U  = (G4*)malloc((size_t)B.E * sizeof(G4));
    G4 *Ua = (G4*)malloc((size_t)B.E * sizeof(G4));
    G4 *Ub = (G4*)malloc((size_t)B.E * sizeof(G4));
    rng_t rng; rng_seed(&rng, seed);

    for (int e = 0; e < B.E; e++) U[e] = g_id();
    if (grp >= 1) w89_apply_flat_poly_twist(&R, grp, U, &rng);
    for (int it = 0; it < n_therm; it++) {
        w90_sweep_s3_seq(&B, grp, c0, c1, c2, U, &rng, 0);
        if (grp < 2) { w90_sweep_s3_seq(&B, grp, c0, c1, c2, U, &rng, 1); w90_sweep_s3_seq(&B, grp, c0, c1, c2, U, &rng, 1); }
        else         { w90_sweep_s3_seq(&B, grp, c0, c1, c2, U, &rng, 0); }
    }

    static const double DT_STEPS[7] = {0.0, 0.25, 0.25, 0.5, 1.0, 2.0, 4.0};
    for (int i = 0; i < 28; i++) { out_cut[i] = 0.0; out_lnk[i] = 0.0; }
    for (int i = 0; i < 4;  i++) out_mean[i] = 0.0;

    for (int om = 0; om < n_outer; om++) {
        for (int sk = 0; sk < n_skip; sk++) {
            w90_sweep_s3_seq(&B, grp, c0, c1, c2, U, &rng, 0);
            if (grp < 2) { w90_sweep_s3_seq(&B, grp, c0, c1, c2, U, &rng, 1); w90_sweep_s3_seq(&B, grp, c0, c1, c2, U, &rng, 1); }
            else         { w90_sweep_s3_seq(&B, grp, c0, c1, c2, U, &rng, 0); }
        }
        double o0[4], oa[4], ob[4];
        w89_eval_rcut_obs(&R, grp, r_cuts, U, o0);
        for (int m = 0; m < 4; m++) out_mean[m] += o0[m];

        memcpy(Ua, U, (size_t)B.E * sizeof(G4));
        memcpy(Ub, U, (size_t)B.E * sizeof(G4));
        for (int s = 0; s < 7; s++) {
            if (s > 0) {
                w90_advance_s3_cut_hb(&B, grp, c0, c1, c2, r_cuts, n_br_sweeps, DT_STEPS[s], Ua, &rng);
                w90_advance_s3_cut_hb(&B, grp, c0, c1, c2, r_cuts, n_br_sweeps, DT_STEPS[s], Ub, &rng);
            }
            w89_eval_rcut_obs(&R, grp, r_cuts, Ua, oa);
            w89_eval_rcut_obs(&R, grp, r_cuts, Ub, ob);
            for (int m = 0; m < 4; m++) out_cut[m*7 + s] += oa[m] * ob[m];
        }

        memcpy(Ua, U, (size_t)B.E * sizeof(G4));
        memcpy(Ub, U, (size_t)B.E * sizeof(G4));
        for (int s = 0; s < 7; s++) {
            if (s > 0) {
                w90_advance_s3_link_hb(&B, grp, c0, c1, c2, DT_STEPS[s], Ua, &rng);
                w90_advance_s3_link_hb(&B, grp, c0, c1, c2, DT_STEPS[s], Ub, &rng);
            }
            w89_eval_rcut_obs(&R, grp, r_cuts, Ua, oa);
            w89_eval_rcut_obs(&R, grp, r_cuts, Ub, ob);
            for (int m = 0; m < 4; m++) out_lnk[m*7 + s] += oa[m] * ob[m];
        }
    }

    double invO = 1.0 / (double)n_outer;
    for (int i = 0; i < 28; i++) { out_cut[i] *= invO; out_lnk[i] *= invO; }
    for (int i = 0; i < 4;  i++) out_mean[i] *= invO;
    free(U); free(Ua); free(Ub); rect4_free(&R); box_free(&B);
}

/* ==================== MODULE 4 (EXP 4A): DUAL-kp HIGH-PRECISION V_1 (8^4) S_6 SAMPLER ==================== */

/* Simultaneously samples V_1(kp1_unit) and V_1(kp2_unit) from each equilibrated 16^4 snapshot U_0,
 * accumulating exact 6x6 SD (G6, v6, lp6) for BOTH kp1 & kp2 (2x speedup + CRN variance reduction!). */
void run_wave90_v1_sd6_dual_kp_chain(
    int grp, double b0, double kp1_unit, double kp2_unit, double eta,
    int n_therm, int n_snap, int n_skip, uint64_t seed,
    double G1_out[36], double v1_out[6], double lp1_out[6],
    double G2_out[36], double v2_out[6], double lp2_out[6]
) {
    box_t B16, B8; box_init(&B16, 16); box_init(&B8, 8);
    G4 *U0  = (G4*)malloc((size_t)B16.E * sizeof(G4));
    G4 *V1a = (G4*)malloc((size_t)B8.E  * sizeof(G4));
    G4 *V1b = (G4*)malloc((size_t)B8.E  * sizeof(G4));
    rng_t rng; rng_seed(&rng, seed);

    for (int e = 0; e < B16.E; e++) U0[e] = g_id();
    for (int it = 0; it < n_therm; it++) {
        sweep_wilson_hb(&B16, grp, b0, U0, &rng, 0);
        if (grp < 2) { sweep_wilson_hb(&B16, grp, b0, U0, &rng, 1); sweep_wilson_hb(&B16, grp, b0, U0, &rng, 1); }
        else         { sweep_wilson_hb(&B16, grp, b0, U0, &rng, 0); }
    }
    for (int i = 0; i < 36; i++) { G1_out[i] = 0.0; G2_out[i] = 0.0; }
    for (int i = 0; i < 6;  i++) { v1_out[i] = 0.0; lp1_out[i] = 0.0; v2_out[i] = 0.0; lp2_out[i] = 0.0; }

    double kp1 = kp1_unit * b0, kp2 = kp2_unit * b0;
    for (int sn = 0; sn < n_snap; sn++) {
        for (int sk = 0; sk < n_skip; sk++) {
            sweep_wilson_hb(&B16, grp, b0, U0, &rng, 0);
            if (grp < 2) { sweep_wilson_hb(&B16, grp, b0, U0, &rng, 1); sweep_wilson_hb(&B16, grp, b0, U0, &rng, 1); }
            else         { sweep_wilson_hb(&B16, grp, b0, U0, &rng, 0); }
        }
        block_sym79_iso4d_regpolar_pin(&B16, &B8, grp, kp1, eta, U0, V1a, &rng, NULL, NULL);
        accum_sd6_allgrp_w85(&B8, grp, V1a, G1_out, v1_out, lp1_out);

        if (kp2_unit > 0.0) {
            block_sym79_iso4d_regpolar_pin(&B16, &B8, grp, kp2, eta, U0, V1b, &rng, NULL, NULL);
            accum_sd6_allgrp_w85(&B8, grp, V1b, G2_out, v2_out, lp2_out);
        }
    }

    double invs = 1.0 / (double)n_snap;
    for (int i = 0; i < 36; i++) { G1_out[i] *= invs; G2_out[i] *= invs; }
    for (int i = 0; i < 6;  i++) { v1_out[i] *= invs; lp1_out[i] *= invs; v2_out[i] *= invs; lp2_out[i] *= invs; }
    free(U0); free(V1a); free(V1b); box_free(&B16); box_free(&B8);
}
