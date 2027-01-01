/*
 * _wave73_crossover_and_photon_kernel.c
 * =====================================
 * Wave 73 EXP 2B & EXP 3 C Kernel (Route F — Agent 6):
 *   1. `sample_wave73_eq_uv_batch`: thermalizes 4D SU(2) fine configs U under b * S_*^{RP14}
 *      (or pure Wilson b * S_W) on L^4, samples coarse blocked configs V ~ T_reg^{(b)}(U -> V)
 *      using exact C^infty REGPOLAR(eta) (kp_sp = 12*b, kp_tm = (16/3)*b), and returns U, V
 *      arrays + diagnostics (`mean_plaq_U`, `max_dev_U`, `mean_plaq_V`, `max_dev_V`, `min_M`, `mh_acc`)
 *      so Python can run exact Lanczos equilibrium & saddle convexity analysis (`b_conv^eq`)!
 *   2. `run_wave73_photon_witness_gamma240`: runs 4D Wilson heat-bath + overrelaxation on Nt x Ls^3
 *      across SU(2), U(1), TRUE O(2) (with independent uniform flat toron init on U(1)/O(2) when
 *      toron_init=1!) and records 10 strictly single-time-slice, 100% locally & globally gauge-invariant
 *      channels per time slice t = 0..Nt-1 (bare k=0 AND k=1 3D-spatial sym27 + REGPOLAR(0.05)):
 *        ch 0: Poly0_bare      (spatial Polyakov loop Re Tr_norm L_x, averaged over y,z)
 *        ch 1: Poly0_k1        (same on k=1 3D-blocked slice, gauge-covariantly projected to G)
 *        ch 2: Poly_k_bare     (lowest transverse momentum k_y=2pi/Ls Polyakov loop — ZERO toron const!)
 *        ch 3: Poly_k_k1       (same on k=1 3D-blocked slice)
 *        ch 4: B1_k_bare       (U1: exact 1^{--} photon cos(2pi x/Ls) sin(theta_Pxy);
 *                               SU2/O2: exact gauge-inv covariant B_z(x).Ad(U_z)B_z(x+z) Fourier mode)
 *        ch 5: B1_k_k1         (same on k=1 3D-blocked slice)
 *        ch 6: B2_tree_k_bare  (U1/O2: exact gauge-inv Z2-even single-photon mode energy
 *                               sum_{6 trans} |B_tilde^{tree}(k_min)|^2; SU2: sum_{6 trans} |P_tilde(k_min)|^2)
 *        ch 7: B2_tree_k_k1    (same on k=1 3D-blocked slice)
 *        ch 8: Plaq_k_bare     (identical on all 3 groups: cos(2pi x/Ls) Re Tr_norm P_xy)
 *        ch 9: Plaq_k_k1       (same on k=1 3D-blocked slice)
 *   3. `test_wave73_photon_gauge_inv`: wild Haar local gauge transformation check on ALL 10 channels
 *      across SU(2), U(1), TRUE O(2) (including wild random det = -1 reflections on O(2)!).
 *
 * Strictly inside: /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp/
 * Compile:
 *   cc -O3 -march=native -shared -fPIC -Wall -Wextra -Werror \
 *      -o _wave73_crossover_and_photon_kernel.so _wave73_crossover_and_photon_kernel.c -lm
 */

#include "_wave72_mc_and_cr3_kernel.c"

/* ==================== 1. EXP 2B: EQUILIBRIUM (U, V) SAMPLER FOR FIBER CONVEXITY ==================== */
static void eval_box_plaq_stats_su2(const box_t *B, const G4 *U, double *mean_p_out, double *max_dev_out) {
    static const int PL[6][2] = {{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}};
    double sum = 0.0, mdev = 0.0;
    for (int s = 0; s < B->N; s++) {
        for (int pk = 0; pk < 6; pk++) {
            int mu = PL[pk][0], nu = PL[pk][1];
            int sm = B->nbr_p[4*s + mu], sn = B->nbr_p[4*s + nu];
            G4 p = g_mul(0, g_mul(0, U[4*s+mu], U[4*sm+nu]), g_mul(0, g_inv(0, U[4*sn+mu]), g_inv(0, U[4*s+nu])));
            sum += p.w;
            double dv = 1.0 - p.w;
            if (dv > mdev) mdev = dv;
        }
    }
    *mean_p_out = sum / (double)(6 * B->N);
    *max_dev_out = mdev;
}

static double eval_min_M_norm_su2(const box_t *Bf, const box_t *Bc, const G4 *Uf) {
    init_sym79();
    int Nc = Bc->N;
    G4 *W_out = (G4*)malloc((size_t)(Nc * 79) * sizeof(G4));
    int *End_s = (int*)malloc((size_t)(Nc * 79) * sizeof(int));
    for (int cs = 0; cs < Nc; cs++) {
        int cz = cs % Bc->L, cy = (cs / Bc->L) % Bc->L, cx = (cs / (Bc->L*Bc->L)) % Bc->L, ct = cs / (Bc->L*Bc->L*Bc->L);
        int x0 = r4_site(Bf->L, 2*ct, 2*cx, 2*cy, 2*cz);
        for (int r = 0; r < 79; r++) {
            int es = x0;
            W_out[cs*79 + r] = eval_path_step(Bf, 0, Uf, x0, SYM79[r].len, SYM79[r].dirs, SYM79[r].sgns, &es);
            End_s[cs*79 + r] = es;
        }
    }
    double min_M = 1e30;
    for (int cs = 0; cs < Nc; cs++) {
        for (int mu = 0; mu < 4; mu++) {
            int cs_p = Bc->nbr_p[4*cs + mu];
            G4 M = {0.0, 0.0, 0.0, 0.0};
            for (int r = 0; r < 79; r++) {
                int s1 = End_s[cs*79 + r], s2 = Bf->nbr_p[4*s1 + mu];
                G4 mid = g_mul(0, Uf[4*s1 + mu], Uf[4*s2 + mu]);
                G4 path = g_mul(0, g_mul(0, W_out[cs*79 + r], mid), g_inv(0, W_out[cs_p*79 + r]));
                double w = SYM79[r].weight;
                M.w += w*path.w; M.x += w*path.x; M.y += w*path.y; M.z += w*path.z;
            }
            double nrm = sqrt(M.w*M.w + M.x*M.x + M.y*M.y + M.z*M.z);
            if (nrm < min_M) min_M = nrm;
        }
    }
    free(W_out); free(End_s);
    return min_M;
}

/*
 * Sample n_snap equilibrium (U, V) pairs on L^4 -> (L/2)^4 for SU(2) under c14 (or pure Wilson if is_wilson=1):
 *   U_out: [n_snap, 4*L^4, 4]
 *   V_out: [n_snap, 4*(L/2)^4, 4]
 *   diag_out: [n_snap, 6] = (mean_plaq_U, max_dev_U, mean_plaq_V, max_dev_V, min_M_U, mh_acc)
 */
void sample_wave73_eq_uv_batch(
    int L, int is_wilson, const double c14[14], double kp_sp, double kp_tm, double eta,
    int n_therm, int n_snap, int n_skip, double eps_rw, int n_hit, uint64_t seed,
    double *U_out, double *V_out, double *diag_out
) {
    box_t Bf, Bc; box_init(&Bf, L); box_init(&Bc, L/2);
    rng_t rng; rng_seed(&rng, seed);
    G4 *Uf = (G4*)malloc((size_t)Bf.E * sizeof(G4));
    G4 *Uc = (G4*)malloc((size_t)Bc.E * sizeof(G4));
    G4 *P  = (G4*)malloc((size_t)(6*Bf.N) * sizeof(G4));
    for (int e = 0; e < Bf.E; e++) Uf[e] = g_id();
    init_pl_cache(&Bf, 0, Uf, P);
    double b_w = c14[0];

    for (int t = 0; t < n_therm; t++) {
        if (is_wilson) { sweep_wilson_hb(&Bf, 0, b_w, Uf, &rng, 0); if (t & 1) sweep_wilson_hb(&Bf, 0, b_w, Uf, &rng, 1); }
        else           { sweep_rp14_box(&Bf, 0, c14, Uf, P, eps_rw, n_hit, &rng); }
    }

    for (int k = 0; k < n_snap; k++) {
        double acc = 0.0;
        for (int sk = 0; sk < n_skip; sk++) {
            if (is_wilson) { sweep_wilson_hb(&Bf, 0, b_w, Uf, &rng, 0); sweep_wilson_hb(&Bf, 0, b_w, Uf, &rng, 1); acc += 1.0; }
            else           { acc += sweep_rp14_box(&Bf, 0, c14, Uf, P, eps_rw, n_hit, &rng); }
        }
        block_sym27_regpolar_pin(&Bf, &Bc, 0, kp_sp, kp_tm, eta, Uf, Uc, &rng);
        double mp_u = 0.0, md_u = 0.0, mp_v = 0.0, md_v = 0.0;
        eval_box_plaq_stats_su2(&Bf, Uf, &mp_u, &md_u);
        eval_box_plaq_stats_su2(&Bc, Uc, &mp_v, &md_v);
        double min_M = eval_min_M_norm_su2(&Bf, &Bc, Uf);

        double *u_dst = U_out + (size_t)k * (size_t)(4 * Bf.E);
        for (int e = 0; e < Bf.E; e++) {
            u_dst[4*e+0] = Uf[e].w; u_dst[4*e+1] = Uf[e].x; u_dst[4*e+2] = Uf[e].y; u_dst[4*e+3] = Uf[e].z;
        }
        double *v_dst = V_out + (size_t)k * (size_t)(4 * Bc.E);
        for (int e = 0; e < Bc.E; e++) {
            v_dst[4*e+0] = Uc[e].w; v_dst[4*e+1] = Uc[e].x; v_dst[4*e+2] = Uc[e].y; v_dst[4*e+3] = Uc[e].z;
        }
        double *dg = diag_out + (size_t)k * 6;
        dg[0] = mp_u; dg[1] = md_u; dg[2] = mp_v; dg[3] = md_v; dg[4] = min_M; dg[5] = acc / (double)n_skip;
    }

    free(Uf); free(Uc); free(P); box_free(&Bf); box_free(&Bc);
}

/* ==================== 2. EXP 3: 10-CHANNEL PHOTON & POLYAKOV #240 WITNESSES ==================== */
static inline double o2_det_sign(G4 a) {
    return (a.w*a.w + a.x*a.x >= a.y*a.y + a.z*a.z) ? 1.0 : -1.0;
}

/* Evaluate ALL 5 gauge-invariant single-slice observables on a 3D slice U3 of size L^3 (links in G!):
 *   out5[0]: Poly0      = (1/L^2) sum_{y,z} Re Tr_norm L_x(y,z)
 *   out5[1]: Poly_k     = (1/L^2) sum_{y,z} cos(2pi*y/L) Re Tr_norm L_x(y,z)
 *   out5[2]: B1_k       = U1: (1/L^3) sum_{x,y,z} cos(2pi*x/L) sin(theta_Pxy)
 *                         SU2/O2: (1/L^3) sum cos(2pi*x/L) * 0.5*[Tr(P1 U P2^{-1} U^{-1}) - Tr(P1 U P2 U^{-1})]
 *   out5[3]: B2_tree_k  = U1/O2: sum_{6 trans modes} |B_tilde^{tree}(k_min)|^2 (100% locally & globally O2 gauge-inv!)
 *                         SU2:   sum_{6 trans modes} |P_tilde(k_min)|^2
 *   out5[4]: Plaq_k     = (1/L^3) sum_{x,y,z} cos(2pi*x/L) Re Tr_norm P_xy(x,y,z)
 */
static void eval_3d_slice_5ch(int L, int grp, const G4 *U3, double out5[5]) {
    const double two_pi_over_L = 2.0 * M_PI / (double)L;
    double cs[32], sn[32];
    for (int i = 0; i < L; i++) {
        cs[i] = cos(two_pi_over_L * (double)i);
        sn[i] = sin(two_pi_over_L * (double)i);
    }

    /* 1. Spatial Polyakov loops along x: L_x(y, z) = prod_{x=0..L-1} U_x(x, y, z) */
    double poly0 = 0.0, poly_k = 0.0;
    for (int y = 0; y < L; y++) {
        double cy = cs[y];
        for (int z = 0; z < L; z++) {
            G4 Lx = g_id();
            for (int x = 0; x < L; x++) Lx = g_mul(grp, Lx, U3[3 * s3_idx(L, x, y, z) + 0]);
            poly0  += Lx.w;
            poly_k += cy * Lx.w;
        }
    }
    double invL2 = 1.0 / (double)(L * L);
    out5[0] = poly0 * invL2;
    out5[1] = poly_k * invL2;

    /* 2. Precompute all 3 spatial plaquettes P01 (Bz), P02 (By), P12 (Bx) at every 3D site */
    int N3 = L * L * L;
    G4 *P01 = (G4*)malloc((size_t)N3 * sizeof(G4));
    G4 *P02 = (G4*)malloc((size_t)N3 * sizeof(G4));
    G4 *P12 = (G4*)malloc((size_t)N3 * sizeof(G4));
    for (int x = 0; x < L; x++) for (int y = 0; y < L; y++) for (int z = 0; z < L; z++) {
        int s  = s3_idx(L, x, y, z);
        int sx = s3_idx(L, (x+1)%L, y, z);
        int sy = s3_idx(L, x, (y+1)%L, z);
        int sz = s3_idx(L, x, y, (z+1)%L);
        P01[s] = g_mul(grp, g_mul(grp, U3[3*s+0], U3[3*sx+1]), g_mul(grp, g_inv(grp, U3[3*sy+0]), g_inv(grp, U3[3*s+1])));
        P02[s] = g_mul(grp, g_mul(grp, U3[3*s+0], U3[3*sx+2]), g_mul(grp, g_inv(grp, U3[3*sz+0]), g_inv(grp, U3[3*s+2])));
        P12[s] = g_mul(grp, g_mul(grp, U3[3*s+1], U3[3*sy+2]), g_mul(grp, g_inv(grp, U3[3*sz+1]), g_inv(grp, U3[3*s+2])));
    }

    /* 3. Compute canonical spanning-tree det sign s_tree(x,y,z) for O(2) (identically +1 on U(1)) */
    double *stree = (double*)malloc((size_t)N3 * sizeof(double));
    for (int i = 0; i < N3; i++) stree[i] = 1.0;
    if (grp == 2) {
        stree[s3_idx(L, 0, 0, 0)] = 1.0;
        for (int x = 1; x < L; x++)
            stree[s3_idx(L, x, 0, 0)] = stree[s3_idx(L, x-1, 0, 0)] * o2_det_sign(U3[3*s3_idx(L, x-1, 0, 0) + 0]);
        for (int x = 0; x < L; x++) for (int y = 1; y < L; y++)
            stree[s3_idx(L, x, y, 0)] = stree[s3_idx(L, x, y-1, 0)] * o2_det_sign(U3[3*s3_idx(L, x, y-1, 0) + 1]);
        for (int x = 0; x < L; x++) for (int y = 0; y < L; y++) for (int z = 1; z < L; z++)
            stree[s3_idx(L, x, y, z)] = stree[s3_idx(L, x, y, z-1)] * o2_det_sign(U3[3*s3_idx(L, x, y, z-1) + 2]);
    }

    /* 4. Accumulate B1_k, Plaq_k, and 6 transverse lowest-momentum Fourier amplitudes */
    double b1_k = 0.0, pl_k = 0.0;
    /* 6 transverse modes: (k_x on P01, k_y on P01), (k_x on P02, k_z on P02), (k_y on P12, k_z on P12) */
    double re6[6] = {0,0,0,0,0,0}, im6[6] = {0,0,0,0,0,0};

    for (int x = 0; x < L; x++) for (int y = 0; y < L; y++) for (int z = 0; z < L; z++) {
        int s  = s3_idx(L, x, y, z);
        int sz = s3_idx(L, x, y, (z+1)%L);
        pl_k += cs[x] * P01[s].w;

        if (grp == 1) {
            b1_k += cs[x] * P01[s].x;
        } else {
            /* Exact gauge-invariant covariant B_z(s) . Ad_{U_z(s)} B_z(s+z) */
            G4 uz = U3[3*s + 2];
            G4 p2_rot = g_mul(grp, g_mul(grp, uz, P01[sz]), g_inv(grp, uz));
            G4 A = g_mul(grp, P01[s], g_inv(grp, p2_rot));
            G4 B = g_mul(grp, P01[s], p2_rot);
            b1_k += cs[x] * 0.5 * (A.w - B.w);
        }

        double v01, v02, v12;
        if (grp == 0) {
            v01 = P01[s].w; v02 = P02[s].w; v12 = P12[s].w;
        } else {
            double sg = stree[s];
            v01 = sg * P01[s].x; v02 = sg * P02[s].x; v12 = sg * P12[s].x;
        }
        /* Transverse wavevectors:
           P01 (B_z): transverse k along x (mode 0) and y (mode 1)
           P02 (B_y): transverse k along x (mode 2) and z (mode 3)
           P12 (B_x): transverse k along y (mode 4) and z (mode 5) */
        re6[0] += cs[x] * v01; im6[0] += sn[x] * v01;
        re6[1] += cs[y] * v01; im6[1] += sn[y] * v01;
        re6[2] += cs[x] * v02; im6[2] += sn[x] * v02;
        re6[3] += cs[z] * v02; im6[3] += sn[z] * v02;
        re6[4] += cs[y] * v12; im6[4] += sn[y] * v12;
        re6[5] += cs[z] * v12; im6[5] += sn[z] * v12;
    }

    double invN3 = 1.0 / (double)N3;
    double b2_sum = 0.0;
    for (int m = 0; m < 6; m++) {
        double r = re6[m] * invN3, im = im6[m] * invN3;
        b2_sum += r*r + im*im;
    }
    out5[2] = b1_k * invN3;
    out5[3] = b2_sum;
    out5[4] = pl_k * invN3;

    free(P01); free(P02); free(P12); free(stree);
}

/* Gauge-covariantly block 3D slice via sym27 + REGPOLAR(eta) and project to G for unitary Polyakov & O(2) det! */
static void block_3d_slice_regpolar_projG(int L, int grp, double eta, const G4 *U3_in, G4 *V3_out) {
    rng_t dummy; rng_seed(&dummy, 1);
    block_3d_slice_regpolar(L, grp, eta, 0, 0.0, U3_in, V3_out, &dummy);
    int N3c = (L/2) * (L/2) * (L/2);
    for (int e = 0; e < 3 * N3c; e++) V3_out[e] = g_norm(grp, V3_out[e]);
}

/*
 * Run 4D Wilson chain on Nt x Ls^3 and record 10 gauge-invariant single-slice channels per slice t = 0..Nt-1:
 *   obs_out: shape [n_meas, 10, Nt]
 *   toron_init: if 1 and grp in {1, 2}, initialize flat uniform toron holonomies phi_x, phi_y, phi_z ~ Unif[0, 2pi)
 *               (exact zero plaquette action; unbiased Coulomb toron sector!).
 */
void run_wave73_photon_witness_gamma240(
    int Nt, int Ls, int grp, double beta, double eta, int toron_init,
    int n_therm, int n_meas, int n_skip, uint64_t seed,
    double *obs_out, double *p_mean_out
) {
    rbox4_t B; rbox4_init(&B, Nt, Ls);
    rng_t rng; rng_seed(&rng, seed);
    G4 *U = (G4*)malloc((size_t)B.E * sizeof(G4));
    for (int e = 0; e < B.E; e++) U[e] = g_id();

    if (toron_init && grp >= 1) {
        /* Exact flat toron background: zero plaquette energy, uniform equilibrium holonomy! */
        double ax = 2.0 * M_PI * rng_uniform(&rng) / (double)Ls;
        double ay = 2.0 * M_PI * rng_uniform(&rng) / (double)Ls;
        double az = 2.0 * M_PI * rng_uniform(&rng) / (double)Ls;
        G4 gx = {cos(ax), sin(ax), 0.0, 0.0};
        G4 gy = {cos(ay), sin(ay), 0.0, 0.0};
        G4 gz = {cos(az), sin(az), 0.0, 0.0};
        for (int s = 0; s < B.N; s++) {
            U[4*s + 1] = gx; U[4*s + 2] = gy; U[4*s + 3] = gz;
        }
    }

    for (int it = 0; it < n_therm; it++) {
        sweep_wilson_rect(&B, grp, beta, U, &rng, 0);
        if (grp < 2) { sweep_wilson_rect(&B, grp, beta, U, &rng, 1); sweep_wilson_rect(&B, grp, beta, U, &rng, 1); }
    }

    int L1 = Ls / 2;
    G4 *U3_0 = (G4*)malloc((size_t)(3 * Ls*Ls*Ls) * sizeof(G4));
    G4 *U3_1 = (G4*)malloc((size_t)(3 * L1*L1*L1) * sizeof(G4));

    double p_acc = 0.0;
    for (int m = 0; m < n_meas; m++) {
        for (int sk = 0; sk < n_skip; sk++) {
            sweep_wilson_rect(&B, grp, beta, U, &rng, 0);
            if (grp < 2) { sweep_wilson_rect(&B, grp, beta, U, &rng, 1); sweep_wilson_rect(&B, grp, beta, U, &rng, 1); }
        }
        double *row = obs_out + (size_t)m * (size_t)(10 * Nt);
        for (int t = 0; t < Nt; t++) {
            for (int x = 0; x < Ls; x++) for (int y = 0; y < Ls; y++) for (int z = 0; z < Ls; z++) {
                int s4 = r4_site(Ls, t, x, y, z);
                int s3 = s3_idx(Ls, x, y, z);
                U3_0[3*s3 + 0] = U[4*s4 + 1];
                U3_0[3*s3 + 1] = U[4*s4 + 2];
                U3_0[3*s3 + 2] = U[4*s4 + 3];
            }
            p_acc += eval_3d_spatial_plaq_mean(Ls, grp, U3_0);
            double o0[5], o1[5];
            eval_3d_slice_5ch(Ls, grp, U3_0, o0);
            block_3d_slice_regpolar_projG(Ls, grp, eta, U3_0, U3_1);
            eval_3d_slice_5ch(L1, grp, U3_1, o1);
            for (int c = 0; c < 5; c++) {
                row[(2*c + 0) * Nt + t] = o0[c];
                row[(2*c + 1) * Nt + t] = o1[c];
            }
        }
    }
    if (p_mean_out) *p_mean_out = p_acc / (double)(n_meas * Nt);
    free(U); free(U3_0); free(U3_1); rbox4_free(&B);
}

/* Phase 0 wild Haar gauge invariance test across ALL 10 channels for SU(2), U(1), TRUE O(2)! */
void test_wave73_photon_gauge_inv(double eta, uint64_t seed, double err_out[30]) {
    const int L = 6, L1 = 3, N3 = L*L*L;
    rng_t rng; rng_seed(&rng, seed);
    G4 *U3 = (G4*)malloc((size_t)(3*N3) * sizeof(G4));
    G4 *Ug = (G4*)malloc((size_t)(3*N3) * sizeof(G4));
    G4 *G  = (G4*)malloc((size_t)N3 * sizeof(G4));
    G4 *V0 = (G4*)malloc((size_t)(3*L1*L1*L1) * sizeof(G4));
    G4 *Vg = (G4*)malloc((size_t)(3*L1*L1*L1) * sizeof(G4));

    for (int grp = 0; grp < 3; grp++) {
        /* Hot generic gauge field (for O(2), small reflections too to stress-test vortices!) */
        for (int e = 0; e < 3*N3; e++) {
            G4 r = g_sample_haar(grp, &rng);
            /* Mix moderately ordered + hot so B_eta is non-degenerate yet completely non-trivial */
            if (grp == 2 && rng_uniform(&rng) < 0.85) {
                double th = 2.0 * M_PI * rng_uniform(&rng);
                r = (G4){cos(th), sin(th), 0.0, 0.0};
            }
            U3[e] = r;
        }
        /* WILD Haar-random local gauge transform G(x,y,z) (50% det=-1 reflections on O(2)!) */
        for (int s = 0; s < N3; s++) G[s] = g_sample_haar(grp, &rng);
        for (int x = 0; x < L; x++) for (int y = 0; y < L; y++) for (int z = 0; z < L; z++) {
            int s = s3_idx(L, x, y, z);
            int nbr[3] = {s3_idx(L,(x+1)%L,y,z), s3_idx(L,x,(y+1)%L,z), s3_idx(L,x,y,(z+1)%L)};
            for (int d = 0; d < 3; d++)
                Ug[3*s + d] = g_mul(grp, g_mul(grp, G[s], U3[3*s + d]), g_inv(grp, G[nbr[d]]));
        }
        double a0[5], b0[5], a1[5], b1[5];
        eval_3d_slice_5ch(L, grp, U3, a0);
        eval_3d_slice_5ch(L, grp, Ug, b0);
        block_3d_slice_regpolar_projG(L, grp, eta, U3, V0);
        block_3d_slice_regpolar_projG(L, grp, eta, Ug, Vg);
        eval_3d_slice_5ch(L1, grp, V0, a1);
        eval_3d_slice_5ch(L1, grp, Vg, b1);
        for (int c = 0; c < 5; c++) {
            err_out[grp*10 + 2*c + 0] = fabs(a0[c] - b0[c]);
            err_out[grp*10 + 2*c + 1] = fabs(a1[c] - b1[c]);
        }
    }
    free(U3); free(Ug); free(G); free(V0); free(Vg);
}
