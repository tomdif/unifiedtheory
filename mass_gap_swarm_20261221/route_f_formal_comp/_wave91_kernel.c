/*
 * _wave91_kernel.c
 * ================
 * Wave 91 Unified C Kernel (Route F — Agent 6):
 *   1. Module 1 (EXP 1 — Direct Peierls-Defect Excision Mask Builder & Masked Global Fiber Hessian):
 *      - Builds exact small-field complement masks by excising links within distance r_exc in {0, 1}
 *        of bad plaquettes (|theta_p| > delta_cut), plus exact principal-submatrix Hessian matvec
 *        for BOTH Peierls-defect masks and matched random-link specificity controls!
 *   2. Module 2 (EXP 2 — General 15-Link Spanning-Tree Gauge of {0,1}^4, Delta_FP === 1):
 *      - Supports ANY rooted 15-link spanning tree of the 4-cube {0,1}^4 (lexicographic axial,
 *        optimal balanced (4,4,4,3) BFS, Hamiltonian Gray-code snake, or arbitrary random spanning
 *        trees!) with BOTH forward and backward tree edges, clamping all 15 tree links to +I!
 *   3. Module 3 (EXP 3 — OpenAI `#416` 6-Feature Quarter-Cut Vector & `#420` Cube Energy Fluctuations):
 *      - Measures 6 strictly gauge-invariant spatial-cut observables (Plaq_sp, Rect1x2_sp, PolyRe,
 *        PolyIm, PolyMod, k1_Mode) AND per-slice spatial/temporal action sums (E_sp(t), E_tm(t))
 *        on symmetric P^4 cubes (P=4,8,12) across SU(2), U(1) (with flat-holonomy twist), & TRUE O(2)!
 *   4. Module 4 (EXP 4 — Exact `S_3 = (1x1, 1x2, L-bent)` Global Periodic Fiber Hessian in Riem,
 *      Exp_fullLG RAW, & Exp_HaarJac Charts for True Step-2 `V_1 -> V_2` Convexity Audit):
 *      - Extends `wave81_eval_sym3_cond_energy_grad` to exact exponential-chart + Haar-Jacobian Hessian!
 *
 * Strictly inside: /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp/
 * Compile:
 *   cc -O3 -march=native -shared -fPIC -Wall -Wextra -Werror \
 *      -o _wave91_kernel.so _wave91_kernel.c -lm
 */

#include "_wave90_kernel.c"

/* ==================== MODULE 1 (EXP 1): PEIERLS-DEFECT EXCISION & MASKED HESSIAN ==================== */

/* Build small-field complement mask keep_mask_out[E] (1 = keep, 0 = excise) by excising all links
 * within graph distance r_exc in {0, 1} of bad plaquettes with |theta_p| > delta_cut:
 *   r_exc == 0: ONLY the 4 boundary links of every bad plaquette!
 *   r_exc == 1: ALL links incident on any of the 4 corner sites of every bad plaquette!
 * stats_out[4]: [n_bad_plaq, p_bad_plaq, n_exc_links, f_exc_links]. */
void wave91_build_peierls_excision_mask(
    int L, int grp, const double *U_in, double delta_cut, int r_exc,
    int *keep_mask_out, double stats_out[4]
) {
    static const int PL[6][2] = {{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}};
    box_t B; box_init(&B, L);
    G4 *U = (G4*)malloc((size_t)B.E * sizeof(G4));
    for (int e = 0; e < B.E; e++) U[e] = (G4){U_in[4*e], U_in[4*e+1], U_in[4*e+2], U_in[4*e+3]};

    for (int e = 0; e < B.E; e++) keep_mask_out[e] = 1;
    uint8_t *bad_site = (uint8_t*)calloc((size_t)B.N, 1);

    int n_bad_plaq = 0;
    for (int s = 0; s < B.N; s++) {
        for (int pk = 0; pk < 6; pk++) {
            int a = PL[pk][0], d = PL[pk][1];
            int sa = B.nbr_p[4*s + a], sd = B.nbr_p[4*s + d], sad = B.nbr_p[4*sa + d];
            G4 p = g_mul(grp, g_mul(grp, U[4*s + a], U[4*sa + d]),
                              g_mul(grp, g_inv(grp, U[4*sd + a]), g_inv(grp, U[4*s + d])));
            double cw = p.w; if (cw > 1.0) cw = 1.0; if (cw < -1.0) cw = -1.0;
            double th = acos(cw);
            if (th > delta_cut) {
                n_bad_plaq++;
                if (r_exc == 0) {
                    keep_mask_out[4*s  + a] = 0;
                    keep_mask_out[4*sa + d] = 0;
                    keep_mask_out[4*sd + a] = 0;
                    keep_mask_out[4*s  + d] = 0;
                } else {
                    bad_site[s] = 1; bad_site[sa] = 1; bad_site[sd] = 1; bad_site[sad] = 1;
                }
            }
        }
    }

    if (r_exc >= 1) {
        for (int s = 0; s < B.N; s++) {
            if (!bad_site[s]) continue;
            for (int mu = 0; mu < 4; mu++) {
                keep_mask_out[4*s + mu] = 0;
                keep_mask_out[4*B.nbr_m[4*s + mu] + mu] = 0;
            }
        }
    }

    int n_exc = 0;
    for (int e = 0; e < B.E; e++) if (keep_mask_out[e] == 0) n_exc++;
    stats_out[0] = (double)n_bad_plaq;
    stats_out[1] = (double)n_bad_plaq / (double)(6 * B.N);
    stats_out[2] = (double)n_exc;
    stats_out[3] = (double)n_exc / (double)B.E;

    free(bad_site); free(U); box_free(&B);
}

/* Exact principal-submatrix global fiber Hessian matvec restricted to keep_edges[0..n_keep-1]
 * (Dirichlet-excising perturbations on all excised links: v_e === 0 for e not in keep_edges!). */
void wave91_masked_iso4d_hess_matvec(
    int L, int grp, double b0, double kp_iso, double eta, double xi_gf, int mode_chart,
    const double *U_in, const double *V_in, const double *g0_in,
    int n_keep, const int *keep_edges, const double *v_keep_in, double *w_keep_out
) {
    int E = 4 * L * L * L * L;
    int dG = g_dim(grp);
    double *v_full = (double*)calloc((size_t)(E * dG), sizeof(double));
    double *w_full = (double*)calloc((size_t)(E * dG), sizeof(double));
    for (int i = 0; i < n_keep; i++) {
        int e = keep_edges[i];
        for (int a = 0; a < dG; a++) v_full[e*dG + a] = v_keep_in[i*dG + a];
    }
    wave88_global_iso4d_hess_matvec(
        L, grp, b0, kp_iso, eta, xi_gf, mode_chart, U_in, V_in, g0_in, v_full, w_full
    );
    for (int i = 0; i < n_keep; i++) {
        int e = keep_edges[i];
        for (int a = 0; a < dG; a++) w_keep_out[i*dG + a] = w_full[e*dG + a];
    }
    free(v_full); free(w_full);
}

/* ==================== MODULE 2 (EXP 2): GENERAL 15-LINK SPANNING TREE OF {0,1}^4 ==================== */

/* tree_spec[45]: 15 edges in topological parent-before-child order rooted at delta=0=(0,0,0,0):
 *   tree_spec[3*k + 0] = parent_id in 0..15  (id = (dt<<3)|(dx<<2)|(dy<<1)|dz)
 *   tree_spec[3*k + 1] = child_id  in 1..15  (differs from parent_id in exactly bit (3-mu)!)
 *   tree_spec[3*k + 2] = mu in 0..3
 * Supports BOTH forward (parent_bit=0, child_bit=1) AND backward (parent_bit=1, child_bit=0) edges! */
static void w91_build_general_tree_mask(int L, const int tree_spec[45], uint8_t *is_tree, int *free_edges, int *n_free_out) {
    int Lc = L / 2;
    int E = 4 * L * L * L * L;
    memset(is_tree, 0, (size_t)E);

    for (int ct = 0; ct < Lc; ct++) for (int cx = 0; cx < Lc; cx++)
    for (int cy = 0; cy < Lc; cy++) for (int cz = 0; cz < Lc; cz++) {
        int t0 = 2*ct, x0 = 2*cx, y0 = 2*cy, z0 = 2*cz;
        for (int k = 0; k < 15; k++) {
            int pid = tree_spec[3*k + 0], cid = tree_spec[3*k + 1], mu = tree_spec[3*k + 2];
            int low = (pid < cid) ? pid : cid; /* lower endpoint has bit (3-mu) == 0, so forward link along +mu! */
            int dt = (low >> 3) & 1, dx = (low >> 2) & 1, dy = (low >> 1) & 1, dz = low & 1;
            int s = w90_box_site(L, t0 + dt, x0 + dx, y0 + dy, z0 + dz);
            is_tree[4*s + mu] = 1;
        }
    }
    int nf = 0;
    for (int e = 0; e < E; e++) {
        if (!is_tree[e]) {
            if (free_edges != NULL) free_edges[nf] = e;
            nf++;
        }
    }
    if (n_free_out != NULL) *n_free_out = nf;
}

static double w91_fix_general_tree_box(const box_t *Bf, int grp, const int tree_spec[45], G4 *U) {
    int L = Bf->L, Lc = L / 2;
    G4 *g = (G4*)malloc((size_t)Bf->N * sizeof(G4));
    for (int s = 0; s < Bf->N; s++) g[s] = g_id();
    uint8_t *is_tree = (uint8_t*)malloc((size_t)Bf->E);
    w91_build_general_tree_mask(L, tree_spec, is_tree, NULL, NULL);

    for (int ct = 0; ct < Lc; ct++) for (int cx = 0; cx < Lc; cx++)
    for (int cy = 0; cy < Lc; cy++) for (int cz = 0; cz < Lc; cz++) {
        int t0 = 2*ct, x0 = 2*cx, y0 = 2*cy, z0 = 2*cz;
        for (int k = 0; k < 15; k++) {
            int pid = tree_spec[3*k + 0], cid = tree_spec[3*k + 1], mu = tree_spec[3*k + 2];
            int pt = (pid >> 3) & 1, px = (pid >> 2) & 1, py = (pid >> 1) & 1, pz = pid & 1;
            int ct2 = (cid >> 3) & 1, cx2 = (cid >> 2) & 1, cy2 = (cid >> 1) & 1, cz2 = cid & 1;
            int sp = w90_box_site(L, t0 + pt,  x0 + px,  y0 + py,  z0 + pz);
            int sc = w90_box_site(L, t0 + ct2, x0 + cx2, y0 + cy2, z0 + cz2);
            if (cid > pid) {
                /* Forward edge sp -> sc along +mu: U'_e = g[sp] U[sp,mu] g[sc]^{-1} = I => g[sc] = g[sp] U[sp,mu] */
                g[sc] = g_norm(grp, g_mul(grp, g[sp], U[4*sp + mu]));
            } else {
                /* Backward edge sp -> sc along -mu (link is at sc along +mu):
                 * U'_e = g[sc] U[sc,mu] g[sp]^{-1} = I => g[sc] = g[sp] U[sc,mu]^{-1}! */
                g[sc] = g_norm(grp, g_mul(grp, g[sp], g_inv(grp, U[4*sc + mu])));
            }
        }
    }

    double max_tree_err = 0.0;
    for (int s = 0; s < Bf->N; s++) {
        for (int mu = 0; mu < 4; mu++) {
            int e = 4*s + mu;
            int sn = Bf->nbr_p[e];
            G4 Unew = g_norm(grp, g_mul(grp, g_mul(grp, g[s], U[e]), g_inv(grp, g[sn])));
            if (is_tree[e]) {
                double err = fabs(Unew.w - 1.0) + fabs(Unew.x) + fabs(Unew.y) + fabs(Unew.z);
                if (err > max_tree_err) max_tree_err = err;
                U[e] = g_id();
            } else {
                U[e] = Unew;
            }
        }
    }
    free(is_tree); free(g);
    return max_tree_err;
}

/* Exported: Gauge-fix U_in to ANY 15-link spanning tree of {0,1}^4 -> U_out, returning
 * stats_out[6] = [max_tree_err, mean_ang, p50_ang, p95_ang, p99_ang, max_ang] over the 49*V_c free links! */
void wave91_fix_general_block_tree(
    int L, int grp, const int tree_spec[45], const double *U_in, double *U_out, double stats_out[6]
) {
    box_t Bf; box_init(&Bf, L);
    G4 *U = (G4*)malloc((size_t)Bf.E * sizeof(G4));
    for (int e = 0; e < Bf.E; e++) U[e] = (G4){U_in[4*e], U_in[4*e+1], U_in[4*e+2], U_in[4*e+3]};
    double max_err = w91_fix_general_tree_box(&Bf, grp, tree_spec, U);
    for (int e = 0; e < Bf.E; e++) {
        U_out[4*e+0] = U[e].w; U_out[4*e+1] = U[e].x; U_out[4*e+2] = U[e].y; U_out[4*e+3] = U[e].z;
    }

    uint8_t *is_tree = (uint8_t*)malloc((size_t)Bf.E);
    int n_free = 0;
    w91_build_general_tree_mask(L, tree_spec, is_tree, NULL, &n_free);
    double *angs = (double*)malloc((size_t)n_free * sizeof(double));
    int idx = 0; double sum_a = 0.0;
    for (int e = 0; e < Bf.E; e++) {
        if (is_tree[e]) continue;
        double A[3]; w86_log_chart(grp, U[e], A);
        double a = (grp == 1) ? fabs(A[0]) : sqrt(A[0]*A[0] + A[1]*A[1] + A[2]*A[2]);
        angs[idx++] = a; sum_a += a;
    }
    qsort(angs, (size_t)n_free, sizeof(double), w90_cmp_double);
    stats_out[0] = max_err;
    stats_out[1] = sum_a / (double)n_free;
    stats_out[2] = angs[(int)(0.50 * (n_free - 1))];
    stats_out[3] = angs[(int)(0.95 * (n_free - 1))];
    stats_out[4] = angs[(int)(0.99 * (n_free - 1))];
    stats_out[5] = angs[n_free - 1];
    free(angs); free(is_tree); free(U); box_free(&Bf);
}

/* Exported: Exact 49-link/block global periodic fiber Hessian matvec for ANY 15-link spanning tree! */
void wave91_general_tree_hess_matvec(
    int L, int grp, double b0, double kp_iso, double eta, int mode_chart,
    const int tree_spec[45], const double *U_tree_in, const double *V_in, const double *g0_tree_in,
    const double *v_free_in, double *w_free_out
) {
    int E = 4 * L * L * L * L;
    int dG = g_dim(grp);
    uint8_t *is_tree = (uint8_t*)malloc((size_t)E);
    int *free_edges  = (int*)malloc((size_t)E * sizeof(int));
    int n_free = 0;
    w91_build_general_tree_mask(L, tree_spec, is_tree, free_edges, &n_free);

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

/* ==================== MODULE 3 (EXP 3): `#416` QUARTER-CUT VECTOR & `#420` CUBE ENERGY ==================== */

/* Compute 6 strictly gauge-invariant spatial-cut observables on every slice t in 0..P-1, PLUS
 * per-slice spatial & temporal action sums E_sp(t), E_tm(t) for `#420` cube energy fluctuations!
 *   slice_feats[6*t + 0] = Plaq_sp(t)    (avg 1/2 Tr P_ij on slice t)
 *   slice_feats[6*t + 1] = Rect1x2_sp(t) (avg 1/2 Tr R_ij(1x2) on slice t — longer-range spatial!)
 *   slice_feats[6*t + 2] = PolyRe(t)     (avg spatial Polyakov loop real part along x1 on slice t)
 *   slice_feats[6*t + 3] = PolyIm(t)     (avg spatial Polyakov loop imag part along x1 on slice t; 0 on SU2)
 *   slice_feats[6*t + 4] = PolyMod(t)    (|avg_yz P_1(t,y,z)| modulus!)
 *   slice_feats[6*t + 5] = k1_Mode(t)    (cos(2*pi*x/P) mode of spatial Plaq or U(1) sin(theta_p)!)
 *   slice_energy[2*t + 0] = sum_{x,y,z, 1<=i<j<=3} (1 - P_ij.w)  (spatial action sum on slice t)
 *   slice_energy[2*t + 1] = sum_{x,y,z, 1<=i<=3}   (1 - P_0i.w)  (temporal action sum between t and t+1) */
static void w91_eval_cube_416_420_obs(
    const box_t *B, int grp, const G4 *U, double *slice_feats, double *slice_energy
) {
    int P = B->L;
    double inv_V3 = 1.0 / (double)(P * P * P);
    double inv_P2 = 1.0 / (double)(P * P);
    static const int SP_PL[3][2] = {{1, 2}, {1, 3}, {2, 3}};

    for (int t = 0; t < P; t++) {
        double sum_pl = 0.0, sum_r12 = 0.0, sum_k1 = 0.0;
        double e_sp = 0.0, e_tm = 0.0;
        for (int x = 0; x < P; x++) {
            double cx = cos(2.0 * M_PI * (double)x / (double)P);
            for (int y = 0; y < P; y++) for (int z = 0; z < P; z++) {
                int s = w90_box_site(P, t, x, y, z);
                /* 3 spatial plaquettes + 6 spatial 1x2 rectangles (2 orientations per spatial plane) */
                double loc_k1 = 0.0;
                for (int pk = 0; pk < 3; pk++) {
                    int a = SP_PL[pk][0], d = SP_PL[pk][1];
                    int sa = B->nbr_p[4*s + a], sd = B->nbr_p[4*s + d];
                    G4 plaq = g_mul(grp, g_mul(grp, U[4*s + a], U[4*sa + d]),
                                         g_mul(grp, g_inv(grp, U[4*sd + a]), g_inv(grp, U[4*s + d])));
                    sum_pl += plaq.w;
                    e_sp += (1.0 - plaq.w);
                    if (grp == 1) loc_k1 += plaq.x; else loc_k1 += plaq.w;

                    /* 1x2 rectangle: 2 steps along a, 1 step along d */
                    int saa = B->nbr_p[4*sa + a];
                    int sda = B->nbr_p[4*sd + a];
                    G4 top = g_mul(grp, U[4*s + a], U[4*sa + a]);
                    G4 bot = g_mul(grp, U[4*sd + a], U[4*sda + a]);
                    G4 r1 = g_mul(grp, g_mul(grp, top, U[4*saa + d]),
                                       g_mul(grp, g_inv(grp, bot), g_inv(grp, U[4*s + d])));
                    sum_r12 += r1.w;

                    /* 2x1 rectangle: 1 step along a, 2 steps along d */
                    int sdd = B->nbr_p[4*sd + d];
                    int sad = B->nbr_p[4*sa + d];
                    G4 rgt = g_mul(grp, U[4*sa + d], U[4*sad + d]);
                    G4 lft = g_mul(grp, U[4*s + d],  U[4*sd + d]);
                    G4 r2 = g_mul(grp, g_mul(grp, U[4*s + a], rgt),
                                       g_mul(grp, g_inv(grp, U[4*sdd + a]), g_inv(grp, lft)));
                    sum_r12 += r2.w;
                }
                sum_k1 += cx * (loc_k1 / 3.0);

                /* 3 temporal plaquettes starting at slice t */
                for (int i = 1; i <= 3; i++) {
                    int s0 = B->nbr_p[4*s + 0], si = B->nbr_p[4*s + i];
                    G4 ptm = g_mul(grp, g_mul(grp, U[4*s + 0], U[4*s0 + i]),
                                        g_mul(grp, g_inv(grp, U[4*si + 0]), g_inv(grp, U[4*s + i])));
                    e_tm += (1.0 - ptm.w);
                }
            }
        }

        /* Spatial Polyakov loop along axis 1 (x = 0..P-1) averaged over (y, z) on slice t */
        double sum_pr = 0.0, sum_pi = 0.0;
        for (int y = 0; y < P; y++) for (int z = 0; z < P; z++) {
            G4 Lx = g_id();
            for (int x = 0; x < P; x++) {
                int s = w90_box_site(P, t, x, y, z);
                Lx = g_mul(grp, Lx, U[4*s + 1]);
            }
            if (grp == 0) {
                sum_pr += Lx.w; /* 1/2 Tr(L) is real on SU(2) */
            } else if (grp == 1) {
                sum_pr += Lx.w; sum_pi += Lx.x;
            } else {
                /* TRUE O(2): Tr(R(th))/2 = cos(th) = Lx.w, Tr(S(phi))/2 = 0 (reflection is traceless!) */
                double tr_re = (Lx.z > 0.5) ? 0.0 : Lx.w;
                double tr_im = (Lx.z > 0.5) ? 0.0 : Lx.x;
                sum_pr += tr_re; sum_pi += tr_im;
            }
        }
        double pr = sum_pr * inv_P2;
        double pi = sum_pi * inv_P2;
        double pmod = hypot(pr, pi);

        slice_feats[6*t + 0] = sum_pl * (inv_V3 / 3.0);
        slice_feats[6*t + 1] = sum_r12 * (inv_V3 / 6.0);
        slice_feats[6*t + 2] = pr;
        slice_feats[6*t + 3] = pi;
        slice_feats[6*t + 4] = pmod;
        slice_feats[6*t + 5] = sum_k1 * inv_V3;

        slice_energy[2*t + 0] = e_sp;
        slice_energy[2*t + 1] = e_tm;
    }
}

void run_wave91_exp3_cube_416_420_chain(
    int P, int grp, double beta, int use_flat_twist,
    int n_therm, int n_meas, int n_skip, uint64_t seed,
    double *feats_out, double *energy_out
) {
    box_t B; box_init(&B, P);
    rect4_t R; rect4_init(&R, P, P, P, P);
    G4 *U = (G4*)malloc((size_t)B.E * sizeof(G4));
    rng_t rng; rng_seed(&rng, seed);

    for (int e = 0; e < B.E; e++) U[e] = g_id();
    if (use_flat_twist) w89_apply_flat_poly_twist(&R, grp, U, &rng);
    for (int it = 0; it < n_therm; it++) {
        sweep_wilson_hb(&B, grp, beta, U, &rng, 0);
        if (grp < 2) { sweep_wilson_hb(&B, grp, beta, U, &rng, 1); sweep_wilson_hb(&B, grp, beta, U, &rng, 1); }
        else         { sweep_wilson_hb(&B, grp, beta, U, &rng, 0); }
    }
    for (int m = 0; m < n_meas; m++) {
        for (int sk = 0; sk < n_skip; sk++) {
            sweep_wilson_hb(&B, grp, beta, U, &rng, 0);
            if (grp < 2) { sweep_wilson_hb(&B, grp, beta, U, &rng, 1); sweep_wilson_hb(&B, grp, beta, U, &rng, 1); }
            else         { sweep_wilson_hb(&B, grp, beta, U, &rng, 0); }
        }
        w91_eval_cube_416_420_obs(
            &B, grp, U,
            feats_out  + (size_t)m * (size_t)(6 * P),
            energy_out + (size_t)m * (size_t)(2 * P)
        );
    }
    free(U); rect4_free(&R); box_free(&B);
}

/* ==================== MODULE 4 (EXP 4): EXACT S_3 GLOBAL FIBER HESSIAN (RIEM / EXP / EXPHAARJAC) ==================== */

static double w91_eval_sym3_cond_energy_grad_box(
    const box_t *Bf, const box_t *Bc, int grp,
    double c0, double c1, double c2, double kp_iso, double eta,
    const G4 *U, const G4 *V, double *g_out
) {
    double E0 = eval_iso4d_cond_energy_grad_allgrp(Bf, Bc, grp, c0, kp_iso, eta, U, V, g_out, NULL);
    double E1 = (fabs(c1) > 0.0) ? accum_rect1x2_allgrp_w80(Bf, grp, c1, U, g_out) : 0.0;
    double E2 = (fabs(c2) > 0.0) ? accum_lbent_allgrp_w81(Bf, grp, c2, U, g_out)   : 0.0;
    return E0 + E1 + E2;
}

/* Exact global periodic L^4 -> (L/2)^4 S_3 + SYM79_ISO4D fiber Hessian matvec (divided by b_norm):
 *   mode_chart == 0: Riem (exact Levi-Civita Hessian)
 *   mode_chart == 1: Exp_fullLG RAW (exact Euclidean Hessian d^2(S_3 + S_pin)(Phi(A))/dA^2 / b_norm)
 *   mode_chart == 2: Exp_fullLG + exact HaarJac (mode 1 + (1/b_norm) Hess_A(-2 log(sin|A|/|A|)) on SU(2)!) */
void wave91_sym3_global_hess_matvec(
    int L, int grp, double c0, double c1, double c2, double b_norm,
    double kp_iso, double eta, double xi_gf, int mode_chart,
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
        for (int e = 0; e < Bf.E; e++) {
            double dv[3] = {0, 0, 0};
            for (int a = 0; a < dG; a++) dv[a] = +h * v_in[e*dG + a];
            Ut[e] = g_norm(grp, g_mul(grp, g_exp_tan(grp, dv), U[e]));
        }
        w91_eval_sym3_cond_energy_grad_box(&Bf, &Bc, grp, c0, c1, c2, kp_iso, eta, Ut, V, gp);

        for (int e = 0; e < Bf.E; e++) {
            double dv[3] = {0, 0, 0};
            for (int a = 0; a < dG; a++) dv[a] = -h * v_in[e*dG + a];
            Ut[e] = g_norm(grp, g_mul(grp, g_exp_tan(grp, dv), U[e]));
        }
        w91_eval_sym3_cond_energy_grad_box(&Bf, &Bc, grp, c0, c1, c2, kp_iso, eta, Ut, V, gm);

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
    } else {
        double *A0  = (double*)malloc((size_t)(3 * Bf.E) * sizeof(double));
        double *gpA = (double*)malloc((size_t)dim * sizeof(double));
        double *gmA = (double*)malloc((size_t)dim * sizeof(double));
        for (int e = 0; e < Bf.E; e++) w86_log_chart(grp, U[e], A0 + 3*e);

        for (int e = 0; e < Bf.E; e++) {
            double Ap[3] = {A0[3*e], A0[3*e+1], A0[3*e+2]};
            for (int a = 0; a < dG; a++) Ap[a] += h * v_in[e*dG + a];
            Ut[e] = w86_exp_chart(grp, Ap);
        }
        w91_eval_sym3_cond_energy_grad_box(&Bf, &Bc, grp, c0, c1, c2, kp_iso, eta, Ut, V, gp);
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
        w91_eval_sym3_cond_energy_grad_box(&Bf, &Bc, grp, c0, c1, c2, kp_iso, eta, Ut, V, gm);
        for (int e = 0; e < Bf.E; e++) {
            double Am[3] = {A0[3*e], A0[3*e+1], A0[3*e+2]};
            for (int a = 0; a < dG; a++) Am[a] -= h * v_in[e*dG + a];
            double gl[3] = {0,0,0}, gA[3] = {0,0,0};
            for (int a = 0; a < dG; a++) gl[a] = gm[e*dG + a];
            w86_apply_JexpT(grp, Am, gl, gA);
            for (int a = 0; a < dG; a++) gmA[e*dG + a] = gA[a];
        }

        double inv_2hb = 1.0 / (2.0 * h * b_norm);
        for (int i = 0; i < dim; i++) w_out[i] = (gpA[i] - gmA[i]) * inv_2hb;

        if (mode_chart == 2 && grp == 0) {
            double inv_b = 1.0 / b_norm;
            for (int e = 0; e < Bf.E; e++) {
                double hv[3];
                w88_apply_haar_jac_hess_su2(A0 + 3*e, v_in + 3*e, hv);
                w_out[3*e + 0] += inv_b * hv[0];
                w_out[3*e + 1] += inv_b * hv[1];
                w_out[3*e + 2] += inv_b * hv[2];
            }
        }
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

/* Phase 0 ST5: Exact FD, symmetry, & c1=c2=0 equivalence verification of wave91_sym3_global_hess_matvec on 4^4! */
void wave91_test_sym3_exp_hess_st5(uint64_t seed, double out[7]) {
    int L = 4, grp = 0;
    box_t Bf, Bc; box_init(&Bf, L); box_init(&Bc, L/2);
    int E = Bf.E, dim = 3 * E;
    double c0 = 2.40, c1 = 0.08, c2 = 0.25, b_norm = 4.97, kp = 20.0 * b_norm, eta = 0.05;

    G4 *U = (G4*)malloc((size_t)E * sizeof(G4));
    G4 *V = (G4*)malloc((size_t)Bc.E * sizeof(G4));
    rng_t rng; rng_seed(&rng, seed);
    for (int e = 0; e < E; e++) U[e] = g_id();
    for (int it = 0; it < 18; it++) {
        sweep_wilson_hb(&Bf, grp, b_norm, U, &rng, 0);
        sweep_wilson_hb(&Bf, grp, b_norm, U, &rng, 1);
    }
    block_sym79_iso4d_regpolar_pin(&Bf, &Bc, grp, kp, eta, U, V, &rng, NULL, NULL);
    w86_covariant_fullLG_box(&Bf, &Bc, grp, U, V, 80);

    double *Ua = (double*)malloc((size_t)(4 * E) * sizeof(double));
    double *Va = (double*)malloc((size_t)(4 * Bc.E) * sizeof(double));
    for (int e = 0; e < E; e++) { Ua[4*e]=U[e].w; Ua[4*e+1]=U[e].x; Ua[4*e+2]=U[e].y; Ua[4*e+3]=U[e].z; }
    for (int e = 0; e < Bc.E; e++) { Va[4*e]=V[e].w; Va[4*e+1]=V[e].x; Va[4*e+2]=V[e].y; Va[4*e+3]=V[e].z; }

    double *g0_w = (double*)malloc((size_t)dim * sizeof(double));
    double *g0_s = (double*)malloc((size_t)dim * sizeof(double));
    eval_iso4d_cond_energy_grad_allgrp(&Bf, &Bc, grp, b_norm, kp, eta, U, V, g0_w, NULL);
    double E0_s = w91_eval_sym3_cond_energy_grad_box(&Bf, &Bc, grp, c0, c1, c2, kp, eta, U, V, g0_s);

    double *v = (double*)malloc((size_t)dim * sizeof(double));
    double *u = (double*)malloc((size_t)dim * sizeof(double));
    double nv = 0.0, nu = 0.0;
    for (int i = 0; i < dim; i++) {
        v[i] = 2.0 * rng_uniform(&rng) - 1.0; nv += v[i]*v[i];
        u[i] = 2.0 * rng_uniform(&rng) - 1.0; nu += u[i]*u[i];
    }
    nv = sqrt(nv); nu = sqrt(nu);
    for (int i = 0; i < dim; i++) { v[i] /= nv; u[i] /= nu; }

    double *w1 = (double*)malloc((size_t)dim * sizeof(double));
    double *w2 = (double*)malloc((size_t)dim * sizeof(double));

    /* (1) c1=c2=0 equivalence with wave88_global_iso4d_hess_matvec in mode_chart=2 (Exp_HaarJac)! */
    wave88_global_iso4d_hess_matvec(L, grp, b_norm, kp, eta, 8.0, 2, Ua, Va, g0_w, v, w1);
    wave91_sym3_global_hess_matvec(L, grp, b_norm, 0.0, 0.0, b_norm, kp, eta, 8.0, 2, Ua, Va, g0_w, v, w2);
    double eq_err = 0.0;
    for (int i = 0; i < dim; i++) { double d = fabs(w1[i] - w2[i]); if (d > eq_err) eq_err = d; }

    /* (2) Nonzero S_3 (c0, c1, c2) symmetry & 2nd-order scalar FD for Riem, Exp_RAW, Exp_HaarJac (xi=0)! */
    double *A0 = (double*)malloc((size_t)(3 * E) * sizeof(double));
    for (int e = 0; e < E; e++) w86_log_chart(grp, U[e], A0 + 3*e);
    G4 *Ut = (G4*)malloc((size_t)E * sizeof(G4));
    double h = 1e-4;
    double fd_errs[3], sym_errs[3];
    for (int mc = 0; mc < 3; mc++) {
        wave91_sym3_global_hess_matvec(L, grp, c0, c1, c2, b_norm, kp, eta, 0.0, mc, Ua, Va, g0_s, v, w1);
        wave91_sym3_global_hess_matvec(L, grp, c0, c1, c2, b_norm, kp, eta, 0.0, mc, Ua, Va, g0_s, u, w2);
        double vHv = 0.0, uHv = 0.0, vHu = 0.0;
        for (int i = 0; i < dim; i++) { vHv += v[i]*w1[i]; uHv += u[i]*w1[i]; vHu += v[i]*w2[i]; }
        sym_errs[mc] = fabs(uHv - vHu);

        double E_base = E0_s;
        if (mc == 2) {
            for (int e = 0; e < E; e++) {
                double r = sqrt(A0[3*e]*A0[3*e] + A0[3*e+1]*A0[3*e+1] + A0[3*e+2]*A0[3*e+2]);
                E_base += (r > 1e-8) ? -2.0 * log(sin(r) / r) : (r*r / 3.0);
            }
        }
        double E_pm[2];
        for (int sg = 0; sg < 2; sg++) {
            double step = (sg == 0) ? +h : -h;
            double jac = 0.0;
            for (int e = 0; e < E; e++) {
                if (mc == 0) {
                    double dv[3] = {step*v[3*e], step*v[3*e+1], step*v[3*e+2]};
                    Ut[e] = g_norm(grp, g_mul(grp, g_exp_tan(grp, dv), U[e]));
                } else {
                    double A[3] = {A0[3*e]+step*v[3*e], A0[3*e+1]+step*v[3*e+1], A0[3*e+2]+step*v[3*e+2]};
                    Ut[e] = w86_exp_chart(grp, A);
                    if (mc == 2) {
                        double r = sqrt(A[0]*A[0] + A[1]*A[1] + A[2]*A[2]);
                        jac += (r > 1e-8) ? -2.0 * log(sin(r) / r) : (r*r / 3.0);
                    }
                }
            }
            E_pm[sg] = w91_eval_sym3_cond_energy_grad_box(&Bf, &Bc, grp, c0, c1, c2, kp, eta, Ut, V, NULL) + jac;
        }
        double fd_vHv = (E_pm[0] - 2.0 * E_base + E_pm[1]) / (h * h * b_norm);
        fd_errs[mc] = fabs(vHv - fd_vHv) / (1.0 + fabs(fd_vHv));
    }

    out[0] = eq_err;
    out[1] = fd_errs[0]; out[2] = fd_errs[1]; out[3] = fd_errs[2];
    out[4] = sym_errs[0]; out[5] = sym_errs[1]; out[6] = sym_errs[2];

    free(Ut); free(A0); free(w1); free(w2); free(v); free(u);
    free(g0_w); free(g0_s); free(Ua); free(Va); free(U); free(V);
    box_free(&Bf); box_free(&Bc);
}
