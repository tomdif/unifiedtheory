/*
 * _wave72_mc_and_cr3_kernel.c
 * ===========================
 * Wave 72 MC Kernel (Route F — Agent 6):
 *   1. `run_wave72_rp14_rg_step_eta`: arbitrary-eta C^infty REGPOLAR(eta) 4D RG blocking step
 *      (for EXP 2: S_*^{RP14} + REGPOLAR(0.05) 1,048,576x cascades + eta in {0.02, 0.05, 0.10} scan!).
 *   2. `run_wave72_wilson_cr3_and_gamma240`: exact rectangular Nt x Ls^3 4D Wilson heat-bath/overrelaxation
 *      + strictly single-time-slice 3D spatial `sym27` + `REGPOLAR(0.05)` blocking (k = 0, 1, 2, BOTH
 *      deterministic smooth B_eta(M) AND stochastic pinned V_t ~ T_reg(U_t -> V_t)!) for:
 *        - EXP 3A: Route C `MH3Q CR-3` single-slice smeared plaquette ratio eta_0 = Cov(O(0), O(n)) / Var(O)
 *        - EXP 3B: OpenAI `#240` median-centered single-bit sign covariance Gamma_obs on (4n) x (6n)^3!
 *   3. `test_wave72_3d_slice_gauge_inv`: Phase 0 exact local gauge invariance of single-slice 3D spatial
 *      `sym27` + `REGPOLAR(0.05)` observables across SU(2), U(1), TRUE O(2)!
 *
 * Strictly inside: /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp/
 * Compile:
 *   cc -O3 -march=native -shared -fPIC -Wall -Wextra -Werror \
 *      -o _wave72_mc_and_cr3_kernel.so _wave72_mc_and_cr3_kernel.c -lm
 */

#include "_wave71_sstar_mc_kernel.c"

/* ==================== 1. ARBITRARY-ETA REGPOLAR RG STEP FOR EXP 2 ==================== */
void run_wave72_rp14_rg_step_eta(
    int L, int grp, int is_wilson, int pin_mode, double eta, const double c14[14],
    double kp_sp, double kp_tm,
    int n_therm, int n_meas, int n_skip, double eps_rw, int n_hit, uint64_t seed,
    double G_out[400], double v_out[20], double diag_out[8]
) {
    box_t Bf, Bc; box_init(&Bf, L); box_init(&Bc, L/2);
    rng_t rng; rng_seed(&rng, seed);
    G4 *Uf = (G4*)malloc((size_t)Bf.E * sizeof(G4));
    G4 *Uc = (G4*)malloc((size_t)Bc.E * sizeof(G4));
    G4 *P  = (G4*)malloc((size_t)(6*Bf.N) * sizeof(G4));
    for (int e = 0; e < Bf.E; e++) Uf[e] = g_id();
    init_pl_cache(&Bf, grp, Uf, P);

    double b_w = c14[0];
    double acc_sum = 0.0;
    for (int t = 0; t < n_therm; t++) {
        if (is_wilson) { sweep_wilson_hb(&Bf, grp, b_w, Uf, &rng, 0); if (t&1) sweep_wilson_hb(&Bf, grp, b_w, Uf, &rng, 1); }
        else           { sweep_rp14_box(&Bf, grp, c14, Uf, P, eps_rw, n_hit, &rng); }
    }
    double tb_sp = 0.0, tb_tm = 0.0;
    int n_pilot = (n_meas >= 6) ? 6 : n_meas;
    for (int p = 0; p < n_pilot; p++) {
        for (int k = 0; k < n_skip; k++) {
            if (is_wilson) sweep_wilson_hb(&Bf, grp, b_w, Uf, &rng, 0);
            else           sweep_rp14_box(&Bf, grp, c14, Uf, P, eps_rw, n_hit, &rng);
        }
        if (pin_mode == 1)      block_sym27_linear_pin(&Bf, &Bc, grp, kp_sp, kp_tm, Uf, Uc, &rng);
        else if (pin_mode == 2) block_sym27_regpolar_pin(&Bf, &Bc, grp, kp_sp, kp_tm, eta, Uf, Uc, &rng);
        else                    block_sym27_plane_pin(&Bf, &Bc, grp, kp_sp, kp_tm, Uf, Uc, &rng);
        double tmp[4]; measure_basic_4d(&Bc, grp, Uc, tmp);
        tb_sp += tmp[0]; tb_tm += tmp[1];
    }
    tb_sp /= (double)n_pilot; tb_tm /= (double)n_pilot;

    memset(G_out, 0, 400*sizeof(double)); memset(v_out, 0, 20*sizeof(double));
    double pf_s=0.0, pf_t=0.0, pc_s=0.0, pc_t=0.0, nd_f=0.0, nd_c=0.0, mnrm=0.0;
    for (int m = 0; m < n_meas; m++) {
        for (int k = 0; k < n_skip; k++) {
            if (is_wilson) { sweep_wilson_hb(&Bf, grp, b_w, Uf, &rng, 0); acc_sum += 1.0; }
            else           { acc_sum += sweep_rp14_box(&Bf, grp, c14, Uf, P, eps_rw, n_hit, &rng); }
        }
        double df[4], dc[4];
        measure_basic_4d(&Bf, grp, Uf, df);
        if (pin_mode == 1)      mnrm += block_sym27_linear_pin(&Bf, &Bc, grp, kp_sp, kp_tm, Uf, Uc, &rng);
        else if (pin_mode == 2) mnrm += block_sym27_regpolar_pin(&Bf, &Bc, grp, kp_sp, kp_tm, eta, Uf, Uc, &rng);
        else                  { block_sym27_plane_pin(&Bf, &Bc, grp, kp_sp, kp_tm, Uf, Uc, &rng); mnrm += 1.0; }
        measure_basic_4d(&Bc, grp, Uc, dc);
        pf_s += df[0]; pf_t += df[1]; nd_f += df[2];
        pc_s += dc[0]; pc_t += dc[1]; nd_c += dc[2];
        accum_sd20_snapshot(&Bc, grp, Uc, tb_sp, tb_tm, G_out, v_out);
    }
    double invM = 1.0 / (double)n_meas;
    for (int i = 0; i < 400; i++) G_out[i] *= invM;
    for (int i = 0; i < 20; i++)  v_out[i] *= invM;
    diag_out[0] = pf_s*invM; diag_out[1] = pf_t*invM;
    diag_out[2] = pc_s*invM; diag_out[3] = pc_t*invM;
    diag_out[4] = acc_sum / (double)(n_meas * n_skip);
    diag_out[5] = nd_f*invM; diag_out[6] = nd_c*invM;
    diag_out[7] = mnrm*invM;
    free(Uf); free(Uc); free(P); box_free(&Bf); box_free(&Bc);
}

/* ==================== 2. RECTANGULAR Nt x Ls^3 WILSON + 3D SINGLE-SLICE SYM27 REGPOLAR ==================== */
typedef struct {
    int Nt, Ls, N, E;
    int *nbr_p; /* 4 * N */
    int *nbr_m; /* 4 * N */
} rbox4_t;

static inline int r4_site(int Ls, int t, int x, int y, int z) {
    return ((t * Ls + x) * Ls + y) * Ls + z;
}
static void rbox4_init(rbox4_t *B, int Nt, int Ls) {
    B->Nt = Nt; B->Ls = Ls; B->N = Nt * Ls * Ls * Ls; B->E = 4 * B->N;
    B->nbr_p = (int*)malloc((size_t)B->E * sizeof(int));
    B->nbr_m = (int*)malloc((size_t)B->E * sizeof(int));
    for (int t = 0; t < Nt; t++) for (int x = 0; x < Ls; x++)
     for (int y = 0; y < Ls; y++) for (int z = 0; z < Ls; z++) {
        int s = r4_site(Ls, t, x, y, z);
        B->nbr_p[4*s+0] = r4_site(Ls, (t+1)%Nt, x, y, z);
        B->nbr_m[4*s+0] = r4_site(Ls, (t+Nt-1)%Nt, x, y, z);
        B->nbr_p[4*s+1] = r4_site(Ls, t, (x+1)%Ls, y, z);
        B->nbr_m[4*s+1] = r4_site(Ls, t, (x+Ls-1)%Ls, y, z);
        B->nbr_p[4*s+2] = r4_site(Ls, t, x, (y+1)%Ls, z);
        B->nbr_m[4*s+2] = r4_site(Ls, t, x, (y+Ls-1)%Ls, z);
        B->nbr_p[4*s+3] = r4_site(Ls, t, x, y, (z+1)%Ls);
        B->nbr_m[4*s+3] = r4_site(Ls, t, x, y, (z+Ls-1)%Ls);
    }
}
static void rbox4_free(rbox4_t *B) { free(B->nbr_p); free(B->nbr_m); }

static void sweep_wilson_rect(const rbox4_t *B, int grp, double beta, G4 *U, rng_t *rng, int is_or) {
    int Nt = B->Nt, Ls = B->Ls;
    for (int par = 0; par < 2; par++) {
        for (int t = 0; t < Nt; t++) for (int x = 0; x < Ls; x++)
         for (int y = 0; y < Ls; y++) for (int z = 0; z < Ls; z++) {
            if (((t + x + y + z) & 1) != par) continue;
            int s = r4_site(Ls, t, x, y, z);
            for (int mu = 0; mu < 4; mu++) {
                int spm = B->nbr_p[4*s + mu];
                G4 st = {0.0, 0.0, 0.0, 0.0};
                for (int nu = 0; nu < 4; nu++) {
                    if (nu == mu) continue;
                    int spn = B->nbr_p[4*s + nu];
                    G4 f = g_mul(grp, g_mul(grp, U[4*s+nu], U[4*spn+mu]), g_inv(grp, U[4*spm+nu]));
                    int smn = B->nbr_m[4*s + nu], smn_pm = B->nbr_p[4*smn + mu];
                    G4 b = g_mul(grp, g_mul(grp, g_inv(grp, U[4*smn+nu]), U[4*smn+mu]), U[4*smn_pm+nu]);
                    st.w += f.w + b.w; st.x += f.x + b.x; st.y += f.y + b.y; st.z += f.z + b.z;
                }
                if (is_or && grp < 2) {
                    /* Exact microcanonical overrelaxation for SU(2) and U(1) */
                    double n = (grp == 0) ? sqrt(st.w*st.w + st.x*st.x + st.y*st.y + st.z*st.z) : hypot(st.w, st.x);
                    if (n > 1e-12) {
                        G4 sh = g_norm(grp, st);
                        U[4*s + mu] = g_norm(grp, g_mul(grp, g_mul(grp, sh, g_inv(grp, U[4*s+mu])), sh));
                    }
                } else {
                    G4 K = {beta*st.w, beta*st.x, beta*st.y, beta*st.z};
                    U[4*s + mu] = g_sample_hb(grp, rng, K);
                }
            }
        }
    }
}

/* Purely 3D single-time-slice lattice utilities (ZERO time-slice mixing!) */
static inline int s3_idx(int L, int x, int y, int z) { return (x * L + y) * L + z; }

static inline G4 eval_path_3d(int L, int grp, const G4 *U3, int x0, int y0, int z0, int len, const int *dirs, const int *sgns, int *ex, int *ey, int *ez) {
    G4 acc = g_id();
    int cx = x0, cy = y0, cz = z0;
    for (int k = 0; k < len; k++) {
        int d = dirs[k] - 1; /* SYM79 spatial dirs are in {1, 2, 3} -> {0, 1, 2} */
        if (sgns[k] > 0) {
            acc = g_mul(grp, acc, U3[3 * s3_idx(L, cx, cy, cz) + d]);
            if (d == 0) cx = (cx + 1) % L;
            else if (d == 1) cy = (cy + 1) % L;
            else cz = (cz + 1) % L;
        } else {
            if (d == 0) cx = (cx + L - 1) % L;
            else if (d == 1) cy = (cy + L - 1) % L;
            else cz = (cz + L - 1) % L;
            acc = g_mul(grp, acc, g_inv(grp, U3[3 * s3_idx(L, cx, cy, cz) + d]));
        }
    }
    *ex = cx; *ey = cy; *ez = cz;
    return acc;
}

/* Single 3D spatial sym27 + REGPOLAR(eta) blocking step strictly inside one time slice (L -> L/2)!
   If stochastic == 0: deterministic smooth gauge-covariant B_eta(M) (in H / C / M2(R))!
   If stochastic == 1: exact normalized Markov sample V ~ HB(kp_sp * B_eta(M)) in G! */
static void block_3d_slice_regpolar(
    int L, int grp, double eta, int stochastic, double kp_sp,
    const G4 *U3_in, G4 *V3_out, rng_t *rng
) {
    init_sym79();
    int Lc = L / 2;
    int Nc = Lc * Lc * Lc;
    G4 *W_out = (G4*)malloc((size_t)(Nc * 79) * sizeof(G4));
    int *Ex = (int*)malloc((size_t)(Nc * 79) * sizeof(int));
    int *Ey = (int*)malloc((size_t)(Nc * 79) * sizeof(int));
    int *Ez = (int*)malloc((size_t)(Nc * 79) * sizeof(int));
    for (int cx = 0; cx < Lc; cx++) for (int cy = 0; cy < Lc; cy++) for (int cz = 0; cz < Lc; cz++) {
        int cs = s3_idx(Lc, cx, cy, cz);
        for (int r = 0; r < 79; r++) {
            int ex, ey, ez;
            W_out[cs*79 + r] = eval_path_3d(L, grp, U3_in, 2*cx, 2*cy, 2*cz, SYM79[r].len, SYM79[r].dirs, SYM79[r].sgns, &ex, &ey, &ez);
            Ex[cs*79 + r] = ex; Ey[cs*79 + r] = ey; Ez[cs*79 + r] = ez;
        }
    }
    double eta2 = eta * eta;
    for (int cx = 0; cx < Lc; cx++) for (int cy = 0; cy < Lc; cy++) for (int cz = 0; cz < Lc; cz++) {
        int cs = s3_idx(Lc, cx, cy, cz);
        for (int i = 0; i < 3; i++) {
            int px = (i == 0) ? (cx + 1) % Lc : cx;
            int py = (i == 1) ? (cy + 1) % Lc : cy;
            int pz = (i == 2) ? (cz + 1) % Lc : cz;
            int cs_p = s3_idx(Lc, px, py, pz);
            G4 M = {0.0, 0.0, 0.0, 0.0};
            for (int r = 0; r < 79; r++) {
                int x1 = Ex[cs*79 + r], y1 = Ey[cs*79 + r], z1 = Ez[cs*79 + r];
                int x2 = (i == 0) ? (x1 + 1) % L : x1;
                int y2 = (i == 1) ? (y1 + 1) % L : y1;
                int z2 = (i == 2) ? (z1 + 1) % L : z1;
                G4 mid = g_mul(grp, U3_in[3*s3_idx(L, x1, y1, z1) + i], U3_in[3*s3_idx(L, x2, y2, z2) + i]);
                G4 path = g_mul(grp, g_mul(grp, W_out[cs*79 + r], mid), g_inv(grp, W_out[cs_p*79 + r]));
                double w = SYM79[r].weight;
                M.w += w*path.w; M.x += w*path.x; M.y += w*path.y; M.z += w*path.z;
            }
            double n2 = (grp == 0) ? (M.w*M.w + M.x*M.x + M.y*M.y + M.z*M.z)
                                   : ((grp == 2) ? fmax(M.w*M.w + M.x*M.x, M.y*M.y + M.z*M.z) : (M.w*M.w + M.x*M.x));
            double inv_s = 1.0 / sqrt(n2 + eta2);
            G4 Be = {M.w * inv_s, M.x * inv_s, M.y * inv_s, M.z * inv_s};
            if (!stochastic) {
                V3_out[3*cs + i] = Be;
            } else {
                G4 K = {kp_sp * Be.w, kp_sp * Be.x, kp_sp * Be.y, kp_sp * Be.z};
                V3_out[3*cs + i] = g_sample_hb(grp, rng, K);
            }
        }
    }
    free(W_out); free(Ex); free(Ey); free(Ez);
}

static double eval_3d_spatial_plaq_mean(int L, int grp, const G4 *U3) {
    double sum = 0.0;
    for (int x = 0; x < L; x++) for (int y = 0; y < L; y++) for (int z = 0; z < L; z++) {
        int s = s3_idx(L, x, y, z);
        int sx = s3_idx(L, (x+1)%L, y, z);
        int sy = s3_idx(L, x, (y+1)%L, z);
        int sz = s3_idx(L, x, y, (z+1)%L);
        /* (0,1), (0,2), (1,2) */
        G4 p01 = g_mul(grp, g_mul(grp, U3[3*s+0], U3[3*sx+1]), g_mul(grp, g_inv(grp, U3[3*sy+0]), g_inv(grp, U3[3*s+1])));
        G4 p02 = g_mul(grp, g_mul(grp, U3[3*s+0], U3[3*sx+2]), g_mul(grp, g_inv(grp, U3[3*sz+0]), g_inv(grp, U3[3*s+2])));
        G4 p12 = g_mul(grp, g_mul(grp, U3[3*s+1], U3[3*sy+2]), g_mul(grp, g_inv(grp, U3[3*sz+1]), g_inv(grp, U3[3*s+2])));
        sum += p01.w + p02.w + p12.w;
    }
    return sum / (double)(3 * L * L * L);
}

/*
 * Run 4D Wilson chain on Nt x Ls^3 and record per-measurement, per-time-slice single-slice observables:
 *   obs_out: shape [n_meas, 5, Nt]:
 *     ch 0: k=0 bare spatial plaquette mean on slice t
 *     ch 1: k=1 deterministic REGPOLAR(eta) 3D-blocked spatial plaquette mean on slice t (if Ls % 2 == 0)
 *     ch 2: k=2 deterministic REGPOLAR(eta) 3D-blocked spatial plaquette mean on slice t (if Ls % 4 == 0)
 *     ch 3: k=1 stochastic REGPOLAR(eta) pinned (kp=12*b) 3D-blocked spatial plaquette mean (if Ls % 2 == 0)
 *     ch 4: k=2 stochastic REGPOLAR(eta) pinned (kp=12*b) 3D-blocked spatial plaquette mean (if Ls % 4 == 0)
 */
void run_wave72_wilson_cr3_and_gamma240(
    int Nt, int Ls, int grp, double beta, double eta,
    int n_therm, int n_meas, int n_skip, uint64_t seed,
    double *obs_out, double *p_mean_out
) {
    rbox4_t B; rbox4_init(&B, Nt, Ls);
    rng_t rng; rng_seed(&rng, seed);
    G4 *U = (G4*)malloc((size_t)B.E * sizeof(G4));
    for (int e = 0; e < B.E; e++) U[e] = g_id(); /* ordered start (exact Coulomb phase for U1/O2!) */

    for (int it = 0; it < n_therm; it++) {
        sweep_wilson_rect(&B, grp, beta, U, &rng, 0);
        if (grp < 2) { sweep_wilson_rect(&B, grp, beta, U, &rng, 1); sweep_wilson_rect(&B, grp, beta, U, &rng, 1); }
    }

    int can_k1 = (Ls % 2 == 0 && Ls >= 4);
    int can_k2 = (Ls % 4 == 0 && Ls >= 8);
    int L1 = can_k1 ? Ls / 2 : 1, L2 = can_k2 ? Ls / 4 : 1;
    G4 *U3_0  = (G4*)malloc((size_t)(3 * Ls*Ls*Ls) * sizeof(G4));
    G4 *U3_1d = (G4*)malloc((size_t)(3 * L1*L1*L1) * sizeof(G4));
    G4 *U3_2d = (G4*)malloc((size_t)(3 * L2*L2*L2) * sizeof(G4));
    G4 *U3_1p = (G4*)malloc((size_t)(3 * L1*L1*L1) * sizeof(G4));
    G4 *U3_2p = (G4*)malloc((size_t)(3 * L2*L2*L2) * sizeof(G4));

    double kp_sp = 12.0 * beta;
    double p_acc = 0.0;
    for (int m = 0; m < n_meas; m++) {
        for (int sk = 0; sk < n_skip; sk++) {
            sweep_wilson_rect(&B, grp, beta, U, &rng, 0);
            if (grp < 2) { sweep_wilson_rect(&B, grp, beta, U, &rng, 1); sweep_wilson_rect(&B, grp, beta, U, &rng, 1); }
        }
        double *row = obs_out + (size_t)m * (size_t)(5 * Nt);
        for (int t = 0; t < Nt; t++) {
            /* Extract purely 3D spatial links on fixed time slice t */
            for (int x = 0; x < Ls; x++) for (int y = 0; y < Ls; y++) for (int z = 0; z < Ls; z++) {
                int s4 = r4_site(Ls, t, x, y, z);
                int s3 = s3_idx(Ls, x, y, z);
                U3_0[3*s3 + 0] = U[4*s4 + 1];
                U3_0[3*s3 + 1] = U[4*s4 + 2];
                U3_0[3*s3 + 2] = U[4*s4 + 3];
            }
            double o0 = eval_3d_spatial_plaq_mean(Ls, grp, U3_0);
            p_acc += o0;
            row[0 * Nt + t] = o0;
            if (can_k1) {
                block_3d_slice_regpolar(Ls, grp, eta, 0, kp_sp, U3_0, U3_1d, &rng);
                row[1 * Nt + t] = eval_3d_spatial_plaq_mean(L1, grp, U3_1d);
                block_3d_slice_regpolar(Ls, grp, eta, 1, kp_sp, U3_0, U3_1p, &rng);
                row[3 * Nt + t] = eval_3d_spatial_plaq_mean(L1, grp, U3_1p);
            } else {
                row[1 * Nt + t] = 0.0; row[3 * Nt + t] = 0.0;
            }
            if (can_k2) {
                block_3d_slice_regpolar(L1, grp, eta, 0, kp_sp, U3_1d, U3_2d, &rng);
                row[2 * Nt + t] = eval_3d_spatial_plaq_mean(L2, grp, U3_2d);
                block_3d_slice_regpolar(L1, grp, eta, 1, kp_sp, U3_1p, U3_2p, &rng);
                row[4 * Nt + t] = eval_3d_spatial_plaq_mean(L2, grp, U3_2p);
            } else {
                row[2 * Nt + t] = 0.0; row[4 * Nt + t] = 0.0;
            }
        }
    }
    if (p_mean_out) *p_mean_out = p_acc / (double)(n_meas * Nt);
    free(U); free(U3_0); free(U3_1d); free(U3_2d); free(U3_1p); free(U3_2p);
    rbox4_free(&B);
}

/* Phase 0 check: exact local gauge invariance of 3D single-slice k=0,1,2 REGPOLAR(0.05) plaquettes on SU2, U1, O2! */
void test_wave72_3d_slice_gauge_inv(double eta, uint64_t seed, double errs_out[6]) {
    int L = 8, L1 = 4, L2 = 2;
    rng_t rng; rng_seed(&rng, seed);
    G4 *U  = (G4*)malloc((size_t)(3 * L*L*L) * sizeof(G4));
    G4 *Ug = (G4*)malloc((size_t)(3 * L*L*L) * sizeof(G4));
    G4 *G  = (G4*)malloc((size_t)(L*L*L) * sizeof(G4));
    G4 *V1 = (G4*)malloc((size_t)(3 * L1*L1*L1) * sizeof(G4));
    G4 *V2 = (G4*)malloc((size_t)(3 * L2*L2*L2) * sizeof(G4));
    for (int grp = 0; grp < 3; grp++) {
        for (int i = 0; i < 3*L*L*L; i++) U[i] = g_sample_haar(grp, &rng);
        for (int s = 0; s < L*L*L; s++) G[s] = g_sample_haar(grp, &rng);
        for (int x = 0; x < L; x++) for (int y = 0; y < L; y++) for (int z = 0; z < L; z++) {
            int s = s3_idx(L, x, y, z);
            int sp[3] = {s3_idx(L, (x+1)%L, y, z), s3_idx(L, x, (y+1)%L, z), s3_idx(L, x, y, (z+1)%L)};
            for (int d = 0; d < 3; d++)
                Ug[3*s+d] = g_norm(grp, g_mul(grp, g_mul(grp, G[s], U[3*s+d]), g_inv(grp, G[sp[d]])));
        }
        block_3d_slice_regpolar(L,  grp, eta, 0, 12.0, U,  V1, &rng);
        double o1a = eval_3d_spatial_plaq_mean(L1, grp, V1);
        block_3d_slice_regpolar(L1, grp, eta, 0, 12.0, V1, V2, &rng);
        double o2a = eval_3d_spatial_plaq_mean(L2, grp, V2);

        block_3d_slice_regpolar(L,  grp, eta, 0, 12.0, Ug, V1, &rng);
        double o1b = eval_3d_spatial_plaq_mean(L1, grp, V1);
        block_3d_slice_regpolar(L1, grp, eta, 0, 12.0, V1, V2, &rng);
        double o2b = eval_3d_spatial_plaq_mean(L2, grp, V2);

        errs_out[2*grp + 0] = fabs(o1a - o1b);
        errs_out[2*grp + 1] = fabs(o2a - o2b);
    }
    free(U); free(Ug); free(G); free(V1); free(V2);
}
