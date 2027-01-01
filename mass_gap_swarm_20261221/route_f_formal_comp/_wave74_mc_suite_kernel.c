/*
 * _wave74_mc_suite_kernel.c
 * =========================
 * Wave 74 MC Kernel (Route F — Agent 6):
 *   1. `sample_wave74_iso4d_eq_uv_batch`: 4D SU(2) Wilson + B_4-isotropic `SYM79_ISO4D + REGPOLAR(eta)`
 *      equilibrium (U, V) sampler + #261 coarse-cell defect density |Gamma_eps|/V_c (eps=0.15,0.30,0.50,1.00)!
 *   2. `run_wave74_iso4d_rg_step_12`: 12^4 -> 6^4 1-step Wilson + `SYM79_ISO4D + REGPOLAR(eta)` RG step
 *      across SU(2), U(1), TRUE O(2) (returning exact 20x20 SD matrix & diagnostics).
 *   3. `run_wave74_coupled_2cut_ti`: CRN-COUPLED exact heat-bath thermodynamic integration for OpenAI #238
 *      two-cut free-energy difference Delta F_b(n) = log Z_b(4n;(6n)^3) - 0.5 log Z_b(8n;(6n)^3):
 *        d/db Delta F_b(n) = 6 * (4n) * (6n)^3 * (<P>_{4n} - <P>_{8n})
 *      Uses deterministic per-site splitmix64 PRNG so (2 x 4n) and (1 x 8n) stay BIT-EXACTLY synchronized
 *      in the bulk wherever staples agree -> 100% unbiased marginal laws + massive variance reduction!
 *   4. `run_wave74_2d_exact_ti_test`: Phase 0 exact 2D 4x4 vs 8x4 CRN-coupled TI verification against
 *      exact Migdal closed-form Bessel sums for SU(2) and U(1)!
 *   5. `run_wave74_momenta_dispersion`: 12 x 12^3 4D Wilson HB+OR momentum-resolved dispersion suite across
 *      |q|^2 in {1, 2, 3, 4} (40 strictly single-slice gauge-invariant channels: B1, B2_tree, Poly_bare/k1,
 *      Plaq_bare/k1) feeding OpenAI #256/#263 occupied-momenta shortage diagnostics!
 *   6. `test_wave74_all_gauge_inv`: Phase 0 wild Haar gauge invariance test across ALL 40 momentum channels
 *      AND `SYM79_ISO4D` blocking on SU(2), U(1), TRUE O(2)!
 *
 * Strictly inside: /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp/
 * Compile:
 *   cc -O3 -march=native -shared -fPIC -Wall -Wextra -Werror \
 *      -o _wave74_mc_suite_kernel.so _wave74_mc_suite_kernel.c -lm
 */

#include "_wave73_crossover_and_photon_kernel.c"

/* 100%-safe exact Von Mises & Heat-Bath sampler (ZERO 1e-10..1e-6 underflow infinite loops!) */
static inline double sample_vonmises_safe(rng_t *rng, double kappa) {
    if (kappa < 1e-4) {
        for (;;) {
            double th = (2.0 * rng_uniform(rng) - 1.0) * M_PI;
            if (rng_uniform(rng) <= exp(kappa * (cos(th) - 1.0))) return th;
        }
    }
    return sample_vonmises(rng, kappa);
}

static inline G4 g_sample_hb_safe(int grp, rng_t *rng, G4 K) {
    if (grp == 0) {
        double r = sqrt(K.w*K.w + K.x*K.x + K.y*K.y + K.z*K.z);
        if (r < 1e-4) {
            if (r < 1e-14) return g_sample_haar(0, rng);
            G4 Khat = {K.w/r, K.x/r, K.y/r, K.z/r};
            for (;;) {
                G4 U = g_sample_haar(0, rng);
                double dot = U.w*Khat.w + U.x*Khat.x + U.y*Khat.y + U.z*Khat.z;
                if (rng_uniform(rng) <= exp(r * (dot - 1.0))) return U;
            }
        }
        return g_sample_hb(0, rng, K);
    } else if (grp == 1) {
        double r = hypot(K.w, K.x), th0 = (r > 1e-14) ? atan2(K.x, K.w) : 0.0;
        double th = wrap_pi(th0 + sample_vonmises_safe(rng, r));
        return (G4){cos(th), sin(th), 0.0, 0.0};
    } else {
        double r0 = hypot(K.w, K.x), r1 = hypot(K.y, K.z);
        double w0 = bessel_i0_scaled(r0) * exp(r0 - fmax(r0, r1));
        double w1 = bessel_i0_scaled(r1) * exp(r1 - fmax(r0, r1));
        if (rng_uniform(rng) < w0 / (w0 + w1)) {
            double th = wrap_pi(((r0 > 1e-14) ? atan2(K.x, K.w) : 0.0) + sample_vonmises_safe(rng, r0));
            return (G4){cos(th), sin(th), 0.0, 0.0};
        } else {
            double th = wrap_pi(((r1 > 1e-14) ? atan2(K.z, K.y) : 0.0) + sample_vonmises_safe(rng, r1));
            return (G4){0.0, 0.0, cos(th), sin(th)};
        }
    }
}

static const int MC_ISO_T[4][3] = {
    {1, 2, 3},
    {0, 2, 3},
    {0, 1, 3},
    {0, 1, 2}
};

static inline G4 eval_iso_path_step_mc(
    const box_t *B, int grp, const G4 *U, int x0, int mu, int len, const int *dirs, const int *sgns, int *end_site
) {
    G4 acc = g_id();
    int cur = x0;
    for (int k = 0; k < len; k++) {
        int d = MC_ISO_T[mu][dirs[k] - 1];
        if (sgns[k] > 0) {
            int e = 4 * cur + d;
            acc = g_mul(grp, acc, U[e]);
            cur = B->nbr_p[e];
        } else {
            cur = B->nbr_m[4 * cur + d];
            acc = g_mul(grp, acc, g_inv(grp, U[4 * cur + d]));
        }
    }
    if (end_site) *end_site = cur;
    return acc;
}

/* 100% B_4-isotropic SYM79_ISO4D + REGPOLAR(eta) blocking step (returns mean ||B_eta|| and optional min ||M||) */
static double block_sym79_iso4d_regpolar_pin(
    const box_t *Bf, const box_t *Bc, int grp, double kp_iso, double eta,
    const G4 *Uf, G4 *Uc, rng_t *rng, double *min_M_out, double *cell_min_M_out
) {
    init_sym79();
    int Nc = Bc->N;
    double eta2 = eta * eta;
    double min_M = 1e30, b_sum = 0.0;
    if (cell_min_M_out) {
        for (int cs = 0; cs < Nc; cs++) cell_min_M_out[cs] = 1e30;
    }

    /* Precompute W_out per direction mu (since T_mu depends on mu!) */
    G4  *W_out = (G4*)malloc((size_t)(Nc * 79) * sizeof(G4));
    int *End_s = (int*)malloc((size_t)(Nc * 79) * sizeof(int));

    for (int mu = 0; mu < 4; mu++) {
        for (int cs = 0; cs < Nc; cs++) {
            int cz = cs % Bc->L, cy = (cs / Bc->L) % Bc->L;
            int cx = (cs / (Bc->L * Bc->L)) % Bc->L, ct = cs / (Bc->L * Bc->L * Bc->L);
            int x0 = r4_site(Bf->L, 2*ct, 2*cx, 2*cy, 2*cz);
            for (int r = 0; r < 79; r++) {
                int es = x0;
                W_out[cs*79 + r] = eval_iso_path_step_mc(Bf, grp, Uf, x0, mu, SYM79[r].len, SYM79[r].dirs, SYM79[r].sgns, &es);
                End_s[cs*79 + r] = es;
            }
        }
        for (int cs = 0; cs < Nc; cs++) {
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
            double nrm = sqrt(n2);
            if (nrm < min_M) min_M = nrm;
            if (cell_min_M_out && nrm < cell_min_M_out[cs]) cell_min_M_out[cs] = nrm;
            double inv_s = 1.0 / sqrt(n2 + eta2);
            b_sum += nrm * inv_s;
            G4 K = {kp_iso * M.w * inv_s, kp_iso * M.x * inv_s, kp_iso * M.y * inv_s, kp_iso * M.z * inv_s};
            Uc[4*cs + mu] = g_sample_hb_safe(grp, rng, K);
        }
    }
    free(W_out); free(End_s);
    if (min_M_out) *min_M_out = min_M;
    return b_sum / (double)Bc->E;
}

/* ==================== 1. EXP 1B: EQUILIBRIUM (U, V) + #261 DEFECT DENSITY SAMPLER ==================== */
/*
 * diag_out[k, 0..13]:
 *   0: mean_plaq_U, 1: max_dev_U, 2: mean_plaq_V, 3: max_dev_V, 4: min_M_U, 5: mean_B_norm
 *   6..9:   coarse-cell defect density |Gamma_eps|/V_c (plaq dev > eps OR cell min_M < 1 - eps) for eps = (0.15, 0.30, 0.50, 1.00)
 *   10..13: per-plaquette violation rate P(1 - tau_p(U) > eps) for eps = (0.15, 0.30, 0.50, 1.00)
 */
void sample_wave74_iso4d_eq_uv_batch(
    int L, double beta_w, double kp_iso, double eta,
    int n_therm, int n_snap, int n_skip, uint64_t seed,
    double *U_out, double *V_out, double *diag_out
) {
    static const int PL[6][2] = {{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}};
    static const double EPS4[4] = {0.15, 0.30, 0.50, 1.00};
    box_t Bf, Bc; box_init(&Bf, L); box_init(&Bc, L/2);
    rng_t rng; rng_seed(&rng, seed);
    G4 *Uf = (G4*)malloc((size_t)Bf.E * sizeof(G4));
    G4 *Uc = (G4*)malloc((size_t)Bc.E * sizeof(G4));
    double *cell_max_dv = (double*)malloc((size_t)Bc.N * sizeof(double));
    double *cell_min_M  = (double*)malloc((size_t)Bc.N * sizeof(double));
    for (int e = 0; e < Bf.E; e++) Uf[e] = g_id();

    for (int t = 0; t < n_therm; t++) {
        sweep_wilson_hb(&Bf, 0, beta_w, Uf, &rng, 0);
        sweep_wilson_hb(&Bf, 0, beta_w, Uf, &rng, 1);
        sweep_wilson_hb(&Bf, 0, beta_w, Uf, &rng, 1);
    }

    for (int k = 0; k < n_snap; k++) {
        for (int sk = 0; sk < n_skip; sk++) {
            sweep_wilson_hb(&Bf, 0, beta_w, Uf, &rng, 0);
            sweep_wilson_hb(&Bf, 0, beta_w, Uf, &rng, 1);
            sweep_wilson_hb(&Bf, 0, beta_w, Uf, &rng, 1);
        }
        double min_M = 1.0;
        double mb = block_sym79_iso4d_regpolar_pin(&Bf, &Bc, 0, kp_iso, eta, Uf, Uc, &rng, &min_M, cell_min_M);

        double mp_u = 0.0, md_u = 0.0, mp_v = 0.0, md_v = 0.0;
        for (int cs = 0; cs < Bc.N; cs++) cell_max_dv[cs] = 0.0;
        int pl_exc[4] = {0, 0, 0, 0};
        for (int t = 0; t < L; t++) for (int x = 0; x < L; x++)
         for (int y = 0; y < L; y++) for (int z = 0; z < L; z++) {
            int s  = r4_site(L, t, x, y, z);
            int cs = r4_site(L/2, t/2, x/2, y/2, z/2);
            for (int pk = 0; pk < 6; pk++) {
                int mu = PL[pk][0], nu = PL[pk][1];
                int sm = Bf.nbr_p[4*s + mu], sn = Bf.nbr_p[4*s + nu];
                G4 p = g_mul(0, g_mul(0, Uf[4*s+mu], Uf[4*sm+nu]), g_mul(0, g_inv(0, Uf[4*sn+mu]), g_inv(0, Uf[4*s+nu])));
                mp_u += p.w;
                double dv = 1.0 - p.w;
                if (dv > md_u) md_u = dv;
                if (dv > cell_max_dv[cs]) cell_max_dv[cs] = dv;
                for (int j = 0; j < 4; j++) if (dv > EPS4[j]) pl_exc[j]++;
            }
        }
        mp_u /= (double)(6 * Bf.N);
        eval_box_plaq_stats_su2(&Bc, Uc, &mp_v, &md_v);

        int cell_exc[4] = {0, 0, 0, 0};
        for (int cs = 0; cs < Bc.N; cs++) {
            for (int j = 0; j < 4; j++) {
                if (cell_max_dv[cs] > EPS4[j] || (1.0 - cell_min_M[cs]) > EPS4[j]) cell_exc[j]++;
            }
        }

        double *u_dst = U_out + (size_t)k * (size_t)(4 * Bf.E);
        for (int e = 0; e < Bf.E; e++) { u_dst[4*e]=Uf[e].w; u_dst[4*e+1]=Uf[e].x; u_dst[4*e+2]=Uf[e].y; u_dst[4*e+3]=Uf[e].z; }
        double *v_dst = V_out + (size_t)k * (size_t)(4 * Bc.E);
        for (int e = 0; e < Bc.E; e++) { v_dst[4*e]=Uc[e].w; v_dst[4*e+1]=Uc[e].x; v_dst[4*e+2]=Uc[e].y; v_dst[4*e+3]=Uc[e].z; }
        double *dg = diag_out + (size_t)k * 14;
        dg[0] = mp_u; dg[1] = md_u; dg[2] = mp_v; dg[3] = md_v; dg[4] = min_M; dg[5] = mb;
        for (int j = 0; j < 4; j++) {
            dg[6 + j]  = (double)cell_exc[j] / (double)Bc.N;
            dg[10 + j] = (double)pl_exc[j]   / (double)(6 * Bf.N);
        }
    }
    free(Uf); free(Uc); free(cell_max_dv); free(cell_min_M); box_free(&Bf); box_free(&Bc);
}

/* ==================== 2. EXP 1B-iii: 12^4 -> 6^4 1-STEP ISO4D RG RUNNING ==================== */
void run_wave74_iso4d_rg_step_12(
    int L, int grp, double beta_w, double kp_iso, double eta,
    int n_therm, int n_meas, int n_skip, uint64_t seed,
    double G_out[400], double v_out[20], double diag_out[8]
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
    double tb_sp = 0.0, tb_tm = 0.0;
    int n_pilot = (n_meas >= 6) ? 6 : n_meas;
    for (int p = 0; p < n_pilot; p++) {
        for (int k = 0; k < n_skip; k++) {
            sweep_wilson_hb(&Bf, grp, beta_w, Uf, &rng, 0);
            if (grp < 2) sweep_wilson_hb(&Bf, grp, beta_w, Uf, &rng, 1);
        }
        block_sym79_iso4d_regpolar_pin(&Bf, &Bc, grp, kp_iso, eta, Uf, Uc, &rng, NULL, NULL);
        double tmp[4]; measure_basic_4d(&Bc, grp, Uc, tmp);
        tb_sp += tmp[0]; tb_tm += tmp[1];
    }
    tb_sp /= (double)n_pilot; tb_tm /= (double)n_pilot;

    memset(G_out, 0, 400*sizeof(double)); memset(v_out, 0, 20*sizeof(double));
    double pf_s=0.0, pf_t=0.0, pc_s=0.0, pc_t=0.0, mb_s=0.0, min_M_avg=0.0;
    for (int m = 0; m < n_meas; m++) {
        for (int k = 0; k < n_skip; k++) {
            sweep_wilson_hb(&Bf, grp, beta_w, Uf, &rng, 0);
            if (grp < 2) { sweep_wilson_hb(&Bf, grp, beta_w, Uf, &rng, 1); sweep_wilson_hb(&Bf, grp, beta_w, Uf, &rng, 1); }
        }
        double df[4], dc[4], mm = 1.0;
        measure_basic_4d(&Bf, grp, Uf, df);
        mb_s += block_sym79_iso4d_regpolar_pin(&Bf, &Bc, grp, kp_iso, eta, Uf, Uc, &rng, &mm, NULL);
        measure_basic_4d(&Bc, grp, Uc, dc);
        pf_s += df[0]; pf_t += df[1]; pc_s += dc[0]; pc_t += dc[1]; min_M_avg += mm;
        accum_sd20_snapshot(&Bc, grp, Uc, tb_sp, tb_tm, G_out, v_out);
    }
    double invM = 1.0 / (double)n_meas;
    for (int i = 0; i < 400; i++) G_out[i] *= invM;
    for (int i = 0; i < 20; i++)  v_out[i] *= invM;
    diag_out[0] = pf_s*invM; diag_out[1] = pf_t*invM;
    diag_out[2] = pc_s*invM; diag_out[3] = pc_t*invM;
    diag_out[4] = 1.0; diag_out[5] = min_M_avg*invM; diag_out[6] = 0.0; diag_out[7] = mb_s*invM;
    free(Uf); free(Uc); box_free(&Bf); box_free(&Bc);
}

/* ==================== 3. EXP 2: CRN-COUPLED EXACT #238 TWO-CUT TI ==================== */
static inline uint64_t splitmix64_w74(uint64_t x) {
    x += 0x9e3779b97f4a7c15ULL;
    x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ULL;
    x = (x ^ (x >> 27)) * 0x94d049bb133111ebULL;
    return x ^ (x >> 31);
}

static double eval_rect4d_plaq_mean(const rbox4_t *B, int grp, const G4 *U) {
    static const int PL[6][2] = {{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}};
    double sum = 0.0;
    for (int s = 0; s < B->N; s++) {
        for (int pk = 0; pk < 6; pk++) {
            int mu = PL[pk][0], nu = PL[pk][1];
            int sm = B->nbr_p[4*s + mu], sn = B->nbr_p[4*s + nu];
            G4 p = g_mul(grp, g_mul(grp, U[4*s+mu], U[4*sm+nu]), g_mul(grp, g_inv(grp, U[4*sn+mu]), g_inv(grp, U[4*s+nu])));
            sum += p.w;
        }
    }
    return sum / (double)(6 * B->N);
}

static inline G4 compute_rect4d_staple(const rbox4_t *B, int grp, const G4 *U, int s, int mu) {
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
    return st;
}

/*
 * CRN-COUPLED exact heat-bath sweep on ONE long box (2*Nt_s x Ls^3) AND TWO short boxes (Nt_s x Ls^3)!
 * Every link (t_long, x, y, z, mu) uses the EXACT SAME local splitmix64-seeded rng_e for BOTH long and short!
 * Guarantees 100% BIT-EXACT synchronization wherever staples agree -> ZERO bias + massive bulk variance cancellation!
 */
static void sweep_coupled_2cut_hb(
    const rbox4_t *Bl, const rbox4_t *Bs, int grp, double beta,
    G4 *Ul, G4 *UsA, G4 *UsB, uint64_t sweep_seed
) {
    int Nt_s = Bs->Nt, Nt_l = Bl->Nt, Ls = Bs->Ls;
    for (int par = 0; par < 2; par++) {
        for (int tl = 0; tl < Nt_l; tl++) {
            int is_B = (tl >= Nt_s);
            int ts   = is_B ? (tl - Nt_s) : tl;
            G4 *Us   = is_B ? UsB : UsA;
            for (int x = 0; x < Ls; x++) for (int y = 0; y < Ls; y++) for (int z = 0; z < Ls; z++) {
                if (((tl + x + y + z) & 1) != par) continue;
                int sl = r4_site(Ls, tl, x, y, z);
                int ss = r4_site(Ls, ts, x, y, z);
                for (int mu = 0; mu < 4; mu++) {
                    uint64_t h = splitmix64_w74(sweep_seed ^ ((uint64_t)(4*sl + mu) * 0x9e3779b97f4a7c15ULL));
                    rng_t r1, r2; rng_seed(&r1, h); rng_seed(&r2, h);

                    G4 stl = compute_rect4d_staple(Bl, grp, Ul, sl, mu);
                    G4 Kl  = {beta*stl.w, beta*stl.x, beta*stl.y, beta*stl.z};
                    Ul[4*sl + mu] = g_sample_hb_safe(grp, &r1, Kl);

                    G4 sts = compute_rect4d_staple(Bs, grp, Us, ss, mu);
                    G4 Ks  = {beta*sts.w, beta*sts.x, beta*sts.y, beta*sts.z};
                    Us[4*ss + mu] = g_sample_hb_safe(grp, &r2, Ks);
                }
            }
        }
    }
}

/*
 * Run CRN-coupled exact 4D heat-bath on (2 x Nt_s x Ls^3) vs (2*Nt_s x Ls^3)!
 *   out_stats[0]: mean <P>_{short}
 *   out_stats[1]: mean <P>_{long}
 *   out_stats[2]: mean <P_{short} - P_{long}>
 *   out_stats[3]: per-meas variance of (P_short - P_long)
 *   out_stats[4]: per-meas variance of P_short + per-meas variance of P_long (uncoupled baseline!)
 *   out_stats[5]: fraction of links with |U_long - U_short| < 1e-12 (exact synchronization rate!)
 */
void run_wave74_coupled_2cut_ti(
    int Nt_s, int Ls, int grp, double beta,
    int n_therm, int n_meas, int n_skip, uint64_t seed,
    double out_stats[6]
) {
    rbox4_t Bs, Bl;
    rbox4_init(&Bs, Nt_s, Ls);
    rbox4_init(&Bl, 2 * Nt_s, Ls);
    G4 *Ul  = (G4*)malloc((size_t)Bl.E * sizeof(G4));
    G4 *UsA = (G4*)malloc((size_t)Bs.E * sizeof(G4));
    G4 *UsB = (G4*)malloc((size_t)Bs.E * sizeof(G4));
    for (int e = 0; e < Bl.E; e++) Ul[e]  = g_id();
    for (int e = 0; e < Bs.E; e++) { UsA[e] = g_id(); UsB[e] = g_id(); }

    uint64_t sw = 0;
    for (int it = 0; it < n_therm; it++) {
        sweep_coupled_2cut_hb(&Bl, &Bs, grp, beta, Ul, UsA, UsB, splitmix64_w74(seed ^ (++sw * 0x517cc1b727220a95ULL)));
    }

    double sum_ps = 0.0, sum_pl = 0.0, sum_df = 0.0;
    double sum_ps2 = 0.0, sum_pl2 = 0.0, sum_df2 = 0.0;
    double sync_acc = 0.0;
    for (int m = 0; m < n_meas; m++) {
        for (int sk = 0; sk < n_skip; sk++) {
            sweep_coupled_2cut_hb(&Bl, &Bs, grp, beta, Ul, UsA, UsB, splitmix64_w74(seed ^ (++sw * 0x517cc1b727220a95ULL)));
        }
        double ps = 0.5 * (eval_rect4d_plaq_mean(&Bs, grp, UsA) + eval_rect4d_plaq_mean(&Bs, grp, UsB));
        double pl = eval_rect4d_plaq_mean(&Bl, grp, Ul);
        double df = ps - pl;
        sum_ps += ps; sum_pl += pl; sum_df += df;
        sum_ps2 += ps*ps; sum_pl2 += pl*pl; sum_df2 += df*df;

        if (m % 8 == 0) {
            int n_sync = 0;
            for (int e = 0; e < Bs.E; e++) {
                double dA = fabs(Ul[e].w - UsA[e].w) + fabs(Ul[e].x - UsA[e].x) + fabs(Ul[e].y - UsA[e].y) + fabs(Ul[e].z - UsA[e].z);
                double dB = fabs(Ul[Bs.E + e].w - UsB[e].w) + fabs(Ul[Bs.E + e].x - UsB[e].x) + fabs(Ul[Bs.E + e].y - UsB[e].y) + fabs(Ul[Bs.E + e].z - UsB[e].z);
                if (dA < 1e-12) n_sync++;
                if (dB < 1e-12) n_sync++;
            }
            sync_acc += (double)n_sync / (double)Bl.E;
        }
    }
    double invM = 1.0 / (double)n_meas;
    double m_ps = sum_ps * invM, m_pl = sum_pl * invM, m_df = sum_df * invM;
    double v_ps = fmax(0.0, sum_ps2 * invM - m_ps*m_ps);
    double v_pl = fmax(0.0, sum_pl2 * invM - m_pl*m_pl);
    double v_df = fmax(0.0, sum_df2 * invM - m_df*m_df);
    int n_chk = (n_meas + 7) / 8;

    out_stats[0] = m_ps;
    out_stats[1] = m_pl;
    out_stats[2] = m_df;
    out_stats[3] = v_df;
    out_stats[4] = v_ps + v_pl;
    out_stats[5] = sync_acc / (double)n_chk;

    free(Ul); free(UsA); free(UsB); rbox4_free(&Bs); rbox4_free(&Bl);
}

/* ==================== 4. PHASE 0: EXACT 2D 4x4 vs 8x4 SOLVABLE TI SELF-TEST ==================== */
static double eval_2d_plaq_mean(int Nt, int Ls, int grp, const G4 *U) {
    double sum = 0.0;
    for (int t = 0; t < Nt; t++) for (int x = 0; x < Ls; x++) {
        int s  = t * Ls + x;
        int st = ((t + 1) % Nt) * Ls + x;
        int sx = t * Ls + ((x + 1) % Ls);
        G4 p = g_mul(grp, g_mul(grp, U[2*s+0], U[2*st+1]), g_mul(grp, g_inv(grp, U[2*sx+0]), g_inv(grp, U[2*s+1])));
        sum += p.w;
    }
    return sum / (double)(Nt * Ls);
}

static inline G4 compute_2d_staple(int Nt, int Ls, int grp, const G4 *U, int t, int x, int mu) {
    int s = t * Ls + x;
    if (mu == 0) {
        int tp = (t + 1) % Nt, xp = (x + 1) % Ls, xm = (x + Ls - 1) % Ls;
        G4 f = g_mul(grp, g_mul(grp, U[2*s+1], U[2*(t*Ls+xp)+0]), g_inv(grp, U[2*(tp*Ls+x)+1]));
        int sm = t * Ls + xm, sm_tp = tp * Ls + xm;
        G4 b = g_mul(grp, g_mul(grp, g_inv(grp, U[2*sm+1]), U[2*sm+0]), U[2*sm_tp+1]);
        return (G4){f.w+b.w, f.x+b.x, f.y+b.y, f.z+b.z};
    } else {
        int tp = (t + 1) % Nt, tm = (t + Nt - 1) % Nt, xp = (x + 1) % Ls;
        G4 f = g_mul(grp, g_mul(grp, U[2*s+0], U[2*(tp*Ls+x)+1]), g_inv(grp, U[2*(t*Ls+xp)+0]));
        int sm = tm * Ls + x, sm_xp = tm * Ls + xp;
        G4 b = g_mul(grp, g_mul(grp, g_inv(grp, U[2*sm+0]), U[2*sm+1]), U[2*sm_xp+0]);
        return (G4){f.w+b.w, f.x+b.x, f.y+b.y, f.z+b.z};
    }
}

void run_wave74_2d_exact_ti_test(
    int Nt_s, int Ls, int grp, double beta, int n_therm, int n_meas, int n_skip, uint64_t seed,
    double out3[3]
) {
    int Nt_l = 2 * Nt_s;
    G4 *Ul  = (G4*)malloc((size_t)(2*Nt_l*Ls) * sizeof(G4));
    G4 *UsA = (G4*)malloc((size_t)(2*Nt_s*Ls) * sizeof(G4));
    G4 *UsB = (G4*)malloc((size_t)(2*Nt_s*Ls) * sizeof(G4));
    for (int e = 0; e < 2*Nt_l*Ls; e++) Ul[e] = g_id();
    for (int e = 0; e < 2*Nt_s*Ls; e++) { UsA[e] = g_id(); UsB[e] = g_id(); }

    uint64_t sw = 0;
    for (int it = 0; it < n_therm + n_meas * n_skip; it++) {
        uint64_t sw_s = splitmix64_w74(seed ^ (++sw * 0x517cc1b727220a95ULL));
        for (int par = 0; par < 2; par++) {
            for (int tl = 0; tl < Nt_l; tl++) {
                int is_B = (tl >= Nt_s), ts = is_B ? (tl - Nt_s) : tl;
                G4 *Us = is_B ? UsB : UsA;
                for (int x = 0; x < Ls; x++) {
                    if (((tl + x) & 1) != par) continue;
                    for (int mu = 0; mu < 2; mu++) {
                        uint64_t h = splitmix64_w74(sw_s ^ ((uint64_t)(2*(tl*Ls+x)+mu)*0x9e3779b97f4a7c15ULL));
                        rng_t r1, r2; rng_seed(&r1, h); rng_seed(&r2, h);
                        G4 stl = compute_2d_staple(Nt_l, Ls, grp, Ul, tl, x, mu);
                        Ul[2*(tl*Ls+x)+mu] = g_sample_hb_safe(grp, &r1, (G4){beta*stl.w, beta*stl.x, beta*stl.y, beta*stl.z});
                        G4 sts = compute_2d_staple(Nt_s, Ls, grp, Us, ts, x, mu);
                        Us[2*(ts*Ls+x)+mu] = g_sample_hb_safe(grp, &r2, (G4){beta*sts.w, beta*sts.x, beta*sts.y, beta*sts.z});
                    }
                }
            }
        }
        if (it >= n_therm && ((it - n_therm) % n_skip == 0)) {
            double ps = 0.5 * (eval_2d_plaq_mean(Nt_s, Ls, grp, UsA) + eval_2d_plaq_mean(Nt_s, Ls, grp, UsB));
            double pl = eval_2d_plaq_mean(Nt_l, Ls, grp, Ul);
            if (it == n_therm) { out3[0] = 0.0; out3[1] = 0.0; out3[2] = 0.0; }
            out3[0] += ps; out3[1] += pl; out3[2] += (ps - pl);
        }
    }
    double invM = 1.0 / (double)n_meas;
    out3[0] *= invM; out3[1] *= invM; out3[2] *= invM;
    free(Ul); free(UsA); free(UsB);
}

/* ==================== 5. EXP 3: MOMENTUM-RESOLVED #256/#263 DISPERSION SUITE (40 CHANNELS) ==================== */
/*
 * Evaluate ALL 20 bare + 20 k=1 (40 total) strictly single-slice gauge-invariant momentum-resolved
 * channels across |q|^2 in {1, 2, 3, 4} (q = (1,0,0), (1,1,0), (1,1,1), (2,0,0)):
 *   Half-block out20[0..19] for a 3D slice of size L^3:
 *     0..7  : B1 (Re, Im) for q = (1,0,0)[Bz], (1,1,0)[Bz], (1,1,1)[Bx-By], (2,0,0)[Bz]
 *             (U1: exact 1^{--} transverse sin(theta_P); SU2/O2: covariant B.Ad(U)B!)
 *     8..11 : B2_tree |B_tilde^{tree}(q)|^2 for |q|^2 = 1, 2, 3, 4 (U1/O2: exact gauge-inv single-photon energy;
 *             SU2: |P_tilde(q)|^2!)
 *     12..17: Poly (Re, Im) on L_z(x, y) for transverse q_perp = (1,0), (1,1), (2,0) (|q|^2 = 1, 2, 4)
 *     18..19 (Wait -> we use out24 so Plaq has all 4 shells 0..3 too! Total 48 channels = 24 bare + 24 k=1!):
 *       0..7  : B1 (Re, Im) x 4 shells
 *       8..11 : B2_tree x 4 shells
 *       12..17: Poly (Re, Im) x 3 transverse shells (|q|^2 = 1, 2, 4)
 *       18..25: Plaq (Re, Im) x 4 shells (|q|^2 = 1, 2, 3, 4) -> 26 per level -> 52 total channels!
 */
static void eval_3d_slice_mom26(int L, int grp, const G4 *U3, double out26[26]) {
    static const int Q4[4][3] = {{1,0,0}, {1,1,0}, {1,1,1}, {2,0,0}};
    const double two_pi_L = 2.0 * M_PI / (double)L;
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

    double *stree = (double*)malloc((size_t)N3 * sizeof(double));
    for (int i = 0; i < N3; i++) stree[i] = 1.0;
    if (grp == 2) {
        for (int x = 1; x < L; x++)
            stree[s3_idx(L, x, 0, 0)] = stree[s3_idx(L, x-1, 0, 0)] * o2_det_sign(U3[3*s3_idx(L, x-1, 0, 0) + 0]);
        for (int x = 0; x < L; x++) for (int y = 1; y < L; y++)
            stree[s3_idx(L, x, y, 0)] = stree[s3_idx(L, x, y-1, 0)] * o2_det_sign(U3[3*s3_idx(L, x, y-1, 0) + 1]);
        for (int x = 0; x < L; x++) for (int y = 0; y < L; y++) for (int z = 1; z < L; z++)
            stree[s3_idx(L, x, y, z)] = stree[s3_idx(L, x, y, z-1)] * o2_det_sign(U3[3*s3_idx(L, x, y, z-1) + 2]);
    }

    /* Precompute local fields at every 3D site */
    double *f_b1_z  = (double*)malloc((size_t)N3 * sizeof(double));
    double *f_b1_xy = (double*)malloc((size_t)N3 * sizeof(double));
    double *f_tr_z  = (double*)malloc((size_t)N3 * sizeof(double));
    double *f_tr_xy = (double*)malloc((size_t)N3 * sizeof(double));
    double *f_pl    = (double*)malloc((size_t)N3 * sizeof(double));
    for (int x = 0; x < L; x++) for (int y = 0; y < L; y++) for (int z = 0; z < L; z++) {
        int s = s3_idx(L, x, y, z);
        f_pl[s] = (P01[s].w + P02[s].w + P12[s].w) / 3.0;
        if (grp == 1) {
            f_b1_z[s]  = P01[s].x;
            f_b1_xy[s] = (P12[s].x - P02[s].x) * 0.7071067811865475;
            f_tr_z[s]  = P01[s].x;
            f_tr_xy[s] = (P12[s].x - P02[s].x) * 0.7071067811865475;
        } else {
            int sz = s3_idx(L, x, y, (z+1)%L);
            G4 uz = U3[3*s + 2];
            G4 p2r = g_mul(grp, g_mul(grp, uz, P01[sz]), g_inv(grp, uz));
            double cbz = 0.5 * (g_mul(grp, P01[s], g_inv(grp, p2r)).w - g_mul(grp, P01[s], p2r).w);
            int sx = s3_idx(L, (x+1)%L, y, z);
            G4 ux = U3[3*s + 0];
            G4 pxr = g_mul(grp, g_mul(grp, ux, P12[sx]), g_inv(grp, ux));
            double cbx = 0.5 * (g_mul(grp, P12[s], g_inv(grp, pxr)).w - g_mul(grp, P12[s], pxr).w);
            f_b1_z[s]  = cbz;
            f_b1_xy[s] = cbx;
            if (grp == 2) {
                double sg = stree[s];
                f_tr_z[s]  = sg * P01[s].x;
                f_tr_xy[s] = sg * (P12[s].x - P02[s].x) * 0.7071067811865475;
            } else {
                f_tr_z[s]  = P01[s].w;
                f_tr_xy[s] = P12[s].w;
            }
        }
    }

    double invN3 = 1.0 / (double)N3;
    for (int qi = 0; qi < 4; qi++) {
        int qx = Q4[qi][0], qy = Q4[qi][1], qz = Q4[qi][2];
        double r_b1 = 0.0, i_b1 = 0.0, r_tr = 0.0, i_tr = 0.0, r_pl = 0.0, i_pl = 0.0;
        const double *fb = (qi == 2) ? f_b1_xy : f_b1_z;
        const double *ft = (qi == 2) ? f_tr_xy : f_tr_z;
        for (int x = 0; x < L; x++) for (int y = 0; y < L; y++) for (int z = 0; z < L; z++) {
            double ang = two_pi_L * (double)(qx*x + qy*y + qz*z);
            double c = cos(ang), s_ = sin(ang);
            int s = s3_idx(L, x, y, z);
            r_b1 += c * fb[s]; i_b1 += s_ * fb[s];
            r_tr += c * ft[s]; i_tr += s_ * ft[s];
            r_pl += c * f_pl[s]; i_pl += s_ * f_pl[s];
        }
        out26[2*qi + 0] = r_b1 * invN3;
        out26[2*qi + 1] = i_b1 * invN3;
        out26[8 + qi]   = (r_tr*r_tr + i_tr*i_tr) * (invN3 * invN3);
        out26[18 + 2*qi + 0] = r_pl * invN3;
        out26[18 + 2*qi + 1] = i_pl * invN3;
    }

    /* Transverse spatial Polyakov loop L_z(x, y) for q_perp = (1,0), (1,1), (2,0) => |q|^2 = 1, 2, 4! */
    static const int QP3[3][2] = {{1,0}, {1,1}, {2,0}};
    double *Lz = (double*)malloc((size_t)(L * L) * sizeof(double));
    for (int x = 0; x < L; x++) for (int y = 0; y < L; y++) {
        G4 acc = g_id();
        for (int z = 0; z < L; z++) acc = g_mul(grp, acc, U3[3*s3_idx(L, x, y, z) + 2]);
        Lz[x * L + y] = acc.w;
    }
    double invL2 = 1.0 / (double)(L * L);
    for (int qi = 0; qi < 3; qi++) {
        int qx = QP3[qi][0], qy = QP3[qi][1];
        double r_p = 0.0, i_p = 0.0;
        for (int x = 0; x < L; x++) for (int y = 0; y < L; y++) {
            double ang = two_pi_L * (double)(qx*x + qy*y);
            double v = Lz[x * L + y];
            r_p += cos(ang) * v; i_p += sin(ang) * v;
        }
        out26[12 + 2*qi + 0] = r_p * invL2;
        out26[12 + 2*qi + 1] = i_p * invL2;
    }

    free(P01); free(P02); free(P12); free(stree);
    free(f_b1_z); free(f_b1_xy); free(f_tr_z); free(f_tr_xy); free(f_pl); free(Lz);
}

/*
 * Run 4D Wilson HB+OR on Nt x Ls^3 (12 x 12^3) recording 52 momentum-resolved channels per slice t:
 *   obs_out: shape [n_meas, 52, Nt] (0..25 bare, 26..51 k=1 3D-smeared!)
 */
void run_wave74_momenta_dispersion(
    int Nt, int Ls, int grp, double beta, double eta, int toron_init,
    int n_therm, int n_meas, int n_skip, uint64_t seed,
    double *obs_out, double *p_mean_out
) {
    rbox4_t B; rbox4_init(&B, Nt, Ls);
    rng_t rng; rng_seed(&rng, seed);
    G4 *U = (G4*)malloc((size_t)B.E * sizeof(G4));
    for (int e = 0; e < B.E; e++) U[e] = g_id();
    if (toron_init && grp >= 1) {
        double ax = 2.0 * M_PI * rng_uniform(&rng) / (double)Ls;
        double ay = 2.0 * M_PI * rng_uniform(&rng) / (double)Ls;
        double az = 2.0 * M_PI * rng_uniform(&rng) / (double)Ls;
        G4 gx = {cos(ax), sin(ax), 0.0, 0.0};
        G4 gy = {cos(ay), sin(ay), 0.0, 0.0};
        G4 gz = {cos(az), sin(az), 0.0, 0.0};
        for (int s = 0; s < B.N; s++) { U[4*s+1] = gx; U[4*s+2] = gy; U[4*s+3] = gz; }
    }
    for (int it = 0; it < n_therm; it++) {
        sweep_wilson_rect(&B, grp, beta, U, &rng, 0);
        if (grp < 2) { sweep_wilson_rect(&B, grp, beta, U, &rng, 1); sweep_wilson_rect(&B, grp, beta, U, &rng, 1); }
    }
    int L1 = Ls / 2;
    G4 *U3_0 = (G4*)malloc((size_t)(3*Ls*Ls*Ls) * sizeof(G4));
    G4 *U3_1 = (G4*)malloc((size_t)(3*L1*L1*L1) * sizeof(G4));
    double p_acc = 0.0;
    for (int m = 0; m < n_meas; m++) {
        for (int sk = 0; sk < n_skip; sk++) {
            sweep_wilson_rect(&B, grp, beta, U, &rng, 0);
            if (grp < 2) { sweep_wilson_rect(&B, grp, beta, U, &rng, 1); sweep_wilson_rect(&B, grp, beta, U, &rng, 1); }
        }
        double *row = obs_out + (size_t)m * (size_t)(52 * Nt);
        for (int t = 0; t < Nt; t++) {
            for (int x = 0; x < Ls; x++) for (int y = 0; y < Ls; y++) for (int z = 0; z < Ls; z++) {
                int s4 = r4_site(Ls, t, x, y, z), s3 = s3_idx(Ls, x, y, z);
                U3_0[3*s3+0] = U[4*s4+1]; U3_0[3*s3+1] = U[4*s4+2]; U3_0[3*s3+2] = U[4*s4+3];
            }
            p_acc += eval_3d_spatial_plaq_mean(Ls, grp, U3_0);
            double o0[26], o1[26];
            eval_3d_slice_mom26(Ls, grp, U3_0, o0);
            block_3d_slice_regpolar_projG(Ls, grp, eta, U3_0, U3_1);
            eval_3d_slice_mom26(L1, grp, U3_1, o1);
            for (int c = 0; c < 26; c++) {
                row[c * Nt + t]        = o0[c];
                row[(26 + c) * Nt + t] = o1[c];
            }
        }
    }
    if (p_mean_out) *p_mean_out = p_acc / (double)(n_meas * Nt);
    free(U); free(U3_0); free(U3_1); rbox4_free(&B);
}

/* ==================== 6. PHASE 0: WILD HAAR GAUGE INVARIANCE OF ALL 52 MOMENTA + ISO4D ==================== */
void test_wave74_all_gauge_inv(double eta, uint64_t seed, double err_out[6]) {
    /* err_out[0..2]: max err over all 52 momentum channels on SU2, U1, O2
       err_out[3..5]: max err of SYM79_ISO4D gauge covariance on 4^4->2^4 for SU2, U1, O2 */
    const int L = 12, L1 = 6, N3 = L*L*L;
    rng_t rng; rng_seed(&rng, seed);
    G4 *U3 = (G4*)malloc((size_t)(3*N3) * sizeof(G4));
    G4 *Ug = (G4*)malloc((size_t)(3*N3) * sizeof(G4));
    G4 *G  = (G4*)malloc((size_t)N3 * sizeof(G4));
    G4 *V0 = (G4*)malloc((size_t)(3*L1*L1*L1) * sizeof(G4));
    G4 *Vg = (G4*)malloc((size_t)(3*L1*L1*L1) * sizeof(G4));

    for (int grp = 0; grp < 3; grp++) {
        for (int e = 0; e < 3*N3; e++) {
            G4 r = g_sample_haar(grp, &rng);
            if (grp == 2 && rng_uniform(&rng) < 0.85) {
                double th = 2.0 * M_PI * rng_uniform(&rng);
                r = (G4){cos(th), sin(th), 0.0, 0.0};
            }
            U3[e] = r;
        }
        for (int s = 0; s < N3; s++) G[s] = g_sample_haar(grp, &rng);
        for (int x = 0; x < L; x++) for (int y = 0; y < L; y++) for (int z = 0; z < L; z++) {
            int s = s3_idx(L, x, y, z);
            int nbr[3] = {s3_idx(L,(x+1)%L,y,z), s3_idx(L,x,(y+1)%L,z), s3_idx(L,x,y,(z+1)%L)};
            for (int d = 0; d < 3; d++)
                Ug[3*s+d] = g_mul(grp, g_mul(grp, G[s], U3[3*s+d]), g_inv(grp, G[nbr[d]]));
        }
        double a0[26], b0[26], a1[26], b1[26];
        eval_3d_slice_mom26(L, grp, U3, a0);
        eval_3d_slice_mom26(L, grp, Ug, b0);
        block_3d_slice_regpolar_projG(L, grp, eta, U3, V0);
        block_3d_slice_regpolar_projG(L, grp, eta, Ug, Vg);
        eval_3d_slice_mom26(L1, grp, V0, a1);
        eval_3d_slice_mom26(L1, grp, Vg, b1);
        double me = 0.0;
        for (int c = 0; c < 26; c++) {
            if (fabs(a0[c] - b0[c]) > me) me = fabs(a0[c] - b0[c]);
            if (fabs(a1[c] - b1[c]) > me) me = fabs(a1[c] - b1[c]);
        }
        err_out[grp] = me;
    }
    free(U3); free(Ug); free(G); free(V0); free(Vg);

    /* 4D SYM79_ISO4D gauge covariance check on 4^4 -> 2^4! */
    box_t Bf, Bc; box_init(&Bf, 4); box_init(&Bc, 2);
    G4 *Uf  = (G4*)malloc((size_t)Bf.E * sizeof(G4));
    G4 *Ufg = (G4*)malloc((size_t)Bf.E * sizeof(G4));
    G4 *Gf  = (G4*)malloc((size_t)Bf.N * sizeof(G4));
    for (int grp = 0; grp < 3; grp++) {
        for (int e = 0; e < Bf.E; e++) Uf[e] = g_sample_haar(grp, &rng);
        for (int s = 0; s < Bf.N; s++) Gf[s] = g_sample_haar(grp, &rng);
        for (int s = 0; s < Bf.N; s++) for (int mu = 0; mu < 4; mu++) {
            Ufg[4*s+mu] = g_mul(grp, g_mul(grp, Gf[s], Uf[4*s+mu]), g_inv(grp, Gf[Bf.nbr_p[4*s+mu]]));
        }
        double me4 = 0.0;
        init_sym79();
        for (int cs = 0; cs < Bc.N; cs++) {
            int cz=cs%2, cy=(cs/2)%2, cx=(cs/4)%2, ct=cs/8;
            int x0 = r4_site(4, 2*ct, 2*cx, 2*cy, 2*cz);
            for (int mu = 0; mu < 4; mu++) {
                int csp = Bc.nbr_p[4*cs+mu];
                int pz=csp%2, py=(csp/2)%2, px=(csp/4)%2, pt=csp/8;
                int xp0 = r4_site(4, 2*pt, 2*px, 2*py, 2*pz);
                G4 M1 = {0,0,0,0}, M2 = {0,0,0,0};
                for (int r = 0; r < 79; r++) {
                    int s1=x0, sp1=xp0, s1b=x0, sp1b=xp0;
                    G4 w1  = eval_iso_path_step_mc(&Bf, grp, Uf,  x0,  mu, SYM79[r].len, SYM79[r].dirs, SYM79[r].sgns, &s1);
                    G4 w2  = eval_iso_path_step_mc(&Bf, grp, Uf,  xp0, mu, SYM79[r].len, SYM79[r].dirs, SYM79[r].sgns, &sp1);
                    G4 w1b = eval_iso_path_step_mc(&Bf, grp, Ufg, x0,  mu, SYM79[r].len, SYM79[r].dirs, SYM79[r].sgns, &s1b);
                    G4 w2b = eval_iso_path_step_mc(&Bf, grp, Ufg, xp0, mu, SYM79[r].len, SYM79[r].dirs, SYM79[r].sgns, &sp1b);
                    G4 p1 = g_mul(grp, g_mul(grp, w1,  g_mul(grp, Uf[4*s1+mu],   Uf[4*Bf.nbr_p[4*s1+mu]+mu])),   g_inv(grp, w2));
                    G4 p2 = g_mul(grp, g_mul(grp, w1b, g_mul(grp, Ufg[4*s1b+mu], Ufg[4*Bf.nbr_p[4*s1b+mu]+mu])), g_inv(grp, w2b));
                    double w = SYM79[r].weight;
                    M1.w += w*p1.w; M1.x += w*p1.x; M1.y += w*p1.y; M1.z += w*p1.z;
                    M2.w += w*p2.w; M2.x += w*p2.x; M2.y += w*p2.y; M2.z += w*p2.z;
                }
                G4 M1g = g_mul(grp, g_mul(grp, Gf[x0], M1), g_inv(grp, Gf[xp0]));
                double d = fabs(M1g.w-M2.w) + fabs(M1g.x-M2.x) + fabs(M1g.y-M2.y) + fabs(M1g.z-M2.z);
                if (d > me4) me4 = d;
            }
        }
        err_out[3 + grp] = me4;
    }
    free(Uf); free(Ufg); free(Gf); box_free(&Bf); box_free(&Bc);
}
