/*
 * _wave71_sstar_mc_kernel.c
 * =========================
 * Wave 71 MC Kernel (Route F — Agent 6):
 *   Extends `_wave67_balaban_kernel.c` with exact polar-cone-free smooth linear pinning
 *   (`block_sym27_linear_pin`, passing unnormalized K = kp * M directly to exact `g_sample_hb`
 *   for SU(2), U(1), and TRUE O(2)!) and unified `run_wave71_rp14_rg_step(..., pin_mode, ...)`.
 *
 * Strictly inside: /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp/
 * Compile:
 *   cc -O3 -march=native -shared -fPIC -Wall -Wextra -Werror \
 *      -o _wave71_sstar_mc_kernel.so _wave71_sstar_mc_kernel.c -lm
 */

#include "_wave67_balaban_kernel.c"

static double block_sym27_linear_pin(
    const box_t *Bf, const box_t *Bc, int grp, double kp_sp, double kp_tm,
    const G4 *Uf, G4 *Uc, rng_t *rng
) {
    init_sym79();
    int Lf = Bf->L, Lc = Bc->L;
    G4 *W_out = (G4*)malloc((size_t)(Bc->N * 79) * sizeof(G4));
    int *End_s = (int*)malloc((size_t)(Bc->N * 79) * sizeof(int));
    for (int t = 0; t < Lc; t++) for (int x = 0; x < Lc; x++)
     for (int y = 0; y < Lc; y++) for (int z = 0; z < Lc; z++) {
        int cs = box_site(Lc, t, x, y, z);
        int x0 = box_site(Lf, 2*t, 2*x, 2*y, 2*z);
        for (int r = 0; r < 79; r++) {
            int es = x0;
            W_out[cs*79 + r] = eval_path_step(Bf, grp, Uf, x0, SYM79[r].len, SYM79[r].dirs, SYM79[r].sgns, &es);
            End_s[cs*79 + r] = es;
        }
    }
    double nrm_sum = 0.0;
    for (int cs = 0; cs < Bc->N; cs++) {
        for (int mu = 0; mu < 4; mu++) {
            int cs_p = Bc->nbr_p[4*cs + mu];
            G4 M = {0.0, 0.0, 0.0, 0.0};
            for (int r = 0; r < 79; r++) {
                int s1 = End_s[cs*79 + r], s2 = Bf->nbr_p[4*s1 + mu];
                G4 mid = g_mul(grp, Uf[4*s1 + mu], Uf[4*s2 + mu]);
                G4 path = g_mul(grp, g_mul(grp, W_out[cs*79 + r], mid), g_inv(grp, W_out[cs_p*79 + r]));
                double w = SYM79[r].weight;
                M.w += w*path.w; M.x += w*path.x; M.y += w*path.y; M.z += w*path.z;
            }
            double nrm = (grp == 0) ? sqrt(M.w*M.w + M.x*M.x + M.y*M.y + M.z*M.z)
                                    : ((grp == 2) ? fmax(hypot(M.w, M.x), hypot(M.y, M.z)) : hypot(M.w, M.x));
            nrm_sum += nrm;
            double kp = (mu == 0) ? kp_tm : kp_sp;
            /* Exact normalized Markov kernel T_lin(U -> V) = exp(kp * V . M) / Z_G(kp ||M||):
               g_sample_hb handles unnormalized K = kp * M exactly for SU(2), U(1), AND TRUE O(2)! */
            G4 K = {kp*M.w, kp*M.x, kp*M.y, kp*M.z};
            Uc[4*cs + mu] = g_sample_hb(grp, rng, K);
        }
    }
    free(W_out); free(End_s);
    return nrm_sum / (double)Bc->E;
}

static double block_sym27_regpolar_pin(
    const box_t *Bf, const box_t *Bc, int grp, double kp_sp, double kp_tm, double eta,
    const G4 *Uf, G4 *Uc, rng_t *rng
) {
    init_sym79();
    int Lf = Bf->L, Lc = Bc->L;
    G4 *W_out = (G4*)malloc((size_t)(Bc->N * 79) * sizeof(G4));
    int *End_s = (int*)malloc((size_t)(Bc->N * 79) * sizeof(int));
    for (int t = 0; t < Lc; t++) for (int x = 0; x < Lc; x++)
     for (int y = 0; y < Lc; y++) for (int z = 0; z < Lc; z++) {
        int cs = box_site(Lc, t, x, y, z);
        int x0 = box_site(Lf, 2*t, 2*x, 2*y, 2*z);
        for (int r = 0; r < 79; r++) {
            int es = x0;
            W_out[cs*79 + r] = eval_path_step(Bf, grp, Uf, x0, SYM79[r].len, SYM79[r].dirs, SYM79[r].sgns, &es);
            End_s[cs*79 + r] = es;
        }
    }
    double nrm_sum = 0.0, eta2 = eta * eta;
    for (int cs = 0; cs < Bc->N; cs++) {
        for (int mu = 0; mu < 4; mu++) {
            int cs_p = Bc->nbr_p[4*cs + mu];
            G4 M = {0.0, 0.0, 0.0, 0.0};
            for (int r = 0; r < 79; r++) {
                int s1 = End_s[cs*79 + r], s2 = Bf->nbr_p[4*s1 + mu];
                G4 mid = g_mul(grp, Uf[4*s1 + mu], Uf[4*s2 + mu]);
                G4 path = g_mul(grp, g_mul(grp, W_out[cs*79 + r], mid), g_inv(grp, W_out[cs_p*79 + r]));
                double w = SYM79[r].weight;
                M.w += w*path.w; M.x += w*path.x; M.y += w*path.y; M.z += w*path.z;
            }
            double n2 = (grp == 0) ? (M.w*M.w + M.x*M.x + M.y*M.y + M.z*M.z)
                                   : ((grp == 2) ? fmax(M.w*M.w + M.x*M.x, M.y*M.y + M.z*M.z) : (M.w*M.w + M.x*M.x));
            double inv_r = 1.0 / sqrt(n2 + eta2);
            nrm_sum += sqrt(n2) * inv_r;
            double kp = (mu == 0) ? kp_tm : kp_sp;
            /* C^infty smooth regularized polar pinning B_eta(M) = M / sqrt(||M||^2 + eta^2):
               ZERO polar-cone singularity at M = 0 AND ZERO O(1/b) norm-shrinkage drift! */
            G4 K = {kp*M.w*inv_r, kp*M.x*inv_r, kp*M.y*inv_r, kp*M.z*inv_r};
            Uc[4*cs + mu] = g_sample_hb(grp, rng, K);
        }
    }
    free(W_out); free(End_s);
    return nrm_sum / (double)Bc->E;
}

void run_wave71_rp14_rg_step(
    int L, int grp, int is_wilson, int pin_mode, const double c14[14],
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
        else if (pin_mode == 2) block_sym27_regpolar_pin(&Bf, &Bc, grp, kp_sp, kp_tm, 0.05, Uf, Uc, &rng);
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
        else if (pin_mode == 2) mnrm += block_sym27_regpolar_pin(&Bf, &Bc, grp, kp_sp, kp_tm, 0.05, Uf, Uc, &rng);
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

/* Phase 0 MC test: exact gauge covariance of M & exact g_sample_hb linear-pin expectation across SU(2), U(1), O(2)! */
void test_wave71_linear_pin_mc(uint64_t seed, double out_diag[6]) {
    init_sym79();
    box_t Bf, Bc; box_init(&Bf, 4); box_init(&Bc, 2);
    rng_t rng; rng_seed(&rng, seed);
    G4 *U  = (G4*)malloc((size_t)Bf.E * sizeof(G4));
    G4 *U2 = (G4*)malloc((size_t)Bf.E * sizeof(G4));
    G4 *Gs = (G4*)malloc((size_t)Bf.N * sizeof(G4));
    /* Test gauge covariance of M_{ec} for grp = 0, 1, 2 */
    for (int grp = 0; grp < 3; grp++) {
        for (int e = 0; e < Bf.E; e++) U[e] = g_sample_haar(grp, &rng);
        for (int s = 0; s < Bf.N; s++) Gs[s] = g_sample_haar(grp, &rng);
        for (int s = 0; s < Bf.N; s++) for (int mu = 0; mu < 4; mu++)
            U2[4*s+mu] = g_norm(grp, g_mul(grp, g_mul(grp, Gs[s], U[4*s+mu]), g_inv(grp, Gs[Bf.nbr_p[4*s+mu]])));
        double max_err = 0.0;
        for (int ec = 0; ec < Bc.E; ec++) {
            int cs = ec / 4, mu = ec % 4;
            int cz = cs % 2, cy = (cs/2) % 2, cx = (cs/4) % 2, ct = cs / 8;
            int cs_p = Bc.nbr_p[ec];
            int pz = cs_p % 2, py = (cs_p/2) % 2, px = (cs_p/4) % 2, pt = cs_p / 8;
            int x0 = box_site(4, 2*ct, 2*cx, 2*cy, 2*cz);
            int xp0 = box_site(4, 2*pt, 2*px, 2*py, 2*pz);
            G4 M1 = {0,0,0,0}, M2 = {0,0,0,0};
            for (int r = 0; r < 79; r++) {
                int s1=x0, sp1=xp0, s1b=x0, sp1b=xp0;
                G4 w1  = eval_path_step(&Bf, grp, U,  x0,  SYM79[r].len, SYM79[r].dirs, SYM79[r].sgns, &s1);
                G4 w2  = eval_path_step(&Bf, grp, U,  xp0, SYM79[r].len, SYM79[r].dirs, SYM79[r].sgns, &sp1);
                G4 p1  = g_mul(grp, g_mul(grp, w1, g_mul(grp, U[4*s1+mu], U[4*Bf.nbr_p[4*s1+mu]+mu])), g_inv(grp, w2));
                G4 w1b = eval_path_step(&Bf, grp, U2, x0,  SYM79[r].len, SYM79[r].dirs, SYM79[r].sgns, &s1b);
                G4 w2b = eval_path_step(&Bf, grp, U2, xp0, SYM79[r].len, SYM79[r].dirs, SYM79[r].sgns, &sp1b);
                G4 p2  = g_mul(grp, g_mul(grp, w1b, g_mul(grp, U2[4*s1b+mu], U2[4*Bf.nbr_p[4*s1b+mu]+mu])), g_inv(grp, w2b));
                double w = SYM79[r].weight;
                M1.w += w*p1.w; M1.x += w*p1.x; M1.y += w*p1.y; M1.z += w*p1.z;
                M2.w += w*p2.w; M2.x += w*p2.x; M2.y += w*p2.y; M2.z += w*p2.z;
            }
            /* Check g(x0) M1 g(xp0)^{-1} == M2 componentwise (linear!) */
            G4 M1g = g_mul(grp, g_mul(grp, Gs[x0], M1), g_inv(grp, Gs[xp0]));
            double e2 = fabs(M1g.w - M2.w) + fabs(M1g.x - M2.x) + fabs(M1g.y - M2.y) + fabs(M1g.z - M2.z);
            if (e2 > max_err) max_err = e2;
        }
        out_diag[grp] = max_err;
    }
    /* Test exact g_sample_hb linear-pin expectation at r = 4.0 (SU2, U1, O2 with r0=4.0, r1=2.0) */
    int Nsamp = 40000;
    double s0 = 0.0, s1 = 0.0, s2 = 0.0;
    G4 K0 = {4.0, 0.0, 0.0, 0.0};
    G4 K1 = {4.0, 0.0, 0.0, 0.0};
    G4 K2 = {4.0, 0.0, 2.0, 0.0};
    for (int i = 0; i < Nsamp; i++) {
        G4 v0 = g_sample_hb(0, &rng, K0); s0 += v0.w;
        G4 v1 = g_sample_hb(1, &rng, K1); s1 += v1.w;
        G4 v2 = g_sample_hb(2, &rng, K2); s2 += (v2.w*4.0 + v2.y*2.0);
    }
    out_diag[3] = s0 / (double)Nsamp;
    out_diag[4] = s1 / (double)Nsamp;
    out_diag[5] = s2 / (double)Nsamp;
    free(U); free(U2); free(Gs); box_free(&Bf); box_free(&Bc);
}
