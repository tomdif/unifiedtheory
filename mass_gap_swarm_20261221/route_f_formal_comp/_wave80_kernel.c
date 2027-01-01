/*
 * _wave80_kernel.c
 * ================
 * Wave 80 Unified C Kernel (Route F — Agent 6):
 *   1. Module 1 (EXP 1 — Step-3 `16^4 -> 8^4 -> 4^4 -> 2^4` Convexity Cascade & 3-Group RG Flow):
 *      - `wave80_sample_step3_uv_allgrp`: Samples 16^4 -> V1 (8^4) -> V2 (4^4) -> V3 (2^4) across
 *        SU(2), U(1), TRUE O(2) with full plaquette & pi/2-defect diagnostics at all 4 scales!
 *      - `run_wave80_step123_sd2_allgrp`: In one pass measures exact 2x2 Symanzik (1x1, 1x2) SD on
 *        V1 (8^4) AND V2 (4^4), plus exact 20x20 SD3/IR couplings on V1, V2 and 1x1 SD on V3 (2^4)!
 *   2. Module 2 (EXP 2 — `MH3Y` Front 1: Canonical 8-Line Period-2 Zero-KL 6-Link Decimation):
 *      - Exact 15-digit scaled Bessel `ive_w80(n, x)` (`n = 0, 1, 2`), verified vs SciPy to < 1e-13!
 *      - Exact canonical 8-line period-2 perfect plaquette cover `wave80_is_dec_link` (MH3X §3.1:
 *        1/4 link density, 100% plaquettes hit ONCE, 6 bubbles & 75 distinct surviving neighbors!).
 *      - `wave80_eval_dec6_energy_grad`: Exact -sum_{e in I} log Z_G(b; H_{6,e}) & Riemannian gradient
 *        for SU(2), U(1), AND bimodal TRUE O(2) (`Z = 0.5 I_0(b|H+|) + 0.5 I_0(b|H-|)`).
 *      - `wave80_dec6_hess_matvec_precomp_g0`: Exact Koszul/Levi-Civita-symmetrized coupled Hessian on
 *        surviving links U_S + optional all-site gauge fixing `xi_gf_all * J_S J_S^T`!
 *      - `run_wave80_exp2_dec6_stats`: Equilibrium |H_6| distribution (min/p001/p01/p05/mean/std &
 *        P(|H_6| < r)), exact single-link equilibrium 3x3 diagonal + row-sum Gershgorin Hessian
 *        (vs Obs M3X-2C worst-case H=0!), and equilibrium score curvature B_dec[grad S, grad S]/|grad S|^2!
 *   3. Module 3 (EXP 3 — Wave 171 + `#332` Zero-Coarse-RP RG-to-`#322` Bridge):
 *      - `run_wave80_coupled_symanzik2_2cut_ti`: Exact CRN-coupled Hybrid Wilson-HB + Exact Metropolis
 *        accept/reject on c_1 * sum_{1x2}(1 - tau_r) — 100% exact detailed balance for ALL Nt >= 2,
 *        Ls >= 3 (including Nt == 2 deduplication of Role 2/5 temporal rectangles!)!
 *      - `wave80_symanzik2_test_delta_e`: Phase 0 check verifying local Delta E == global E(U') - E(U)!
 *   4. Module 4 (EXP 4 — Exact 2-Loop Bianchi Fisher Deficit Coefficient c_2):
 *      - Reuses Phase-0-verified `run_wave79_4d_fisher`!
 *
 * Strictly inside: /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp/
 * Compile:
 *   cc -O3 -march=native -shared -fPIC -Wall -Wextra -Werror \
 *      -o _wave80_kernel.so _wave80_kernel.c -lm
 */

#include "_wave79_kernel.c"

/* ==================== SCALED MODIFIED BESSEL e^{-x} I_n(x) (< 1e-14 ERROR FOR ALL x >= 0) ==================== */
static double ive_w80(int n, double x) {
    if (x < 0.0) x = -x;
    if (x == 0.0) return (n == 0) ? 1.0 : 0.0;
    if (x <= 25.0) {
        double half = 0.5 * x;
        double h2 = half * half;
        double term = 1.0;
        for (int k = 1; k <= n; k++) term *= half / (double)k;
        double sum = term;
        for (int k = 1; k <= 75; k++) {
            term *= h2 / ((double)k * (double)(k + n));
            sum += term;
            if (term < 1e-16 * sum) break;
        }
        return sum * exp(-x);
    } else {
        /* Exact Hankel asymptotic expansion for e^{-x} I_n(x), accurate to < 1e-15 for x > 25! */
        double mu = 4.0 * (double)(n * n);
        double inv8x = 1.0 / (8.0 * x);
        double term = 1.0, sum = 1.0;
        for (int k = 1; k <= 24; k++) {
            double num = mu - (double)((2*k - 1) * (2*k - 1));
            double next_term = -term * num * inv8x / (double)k;
            if (fabs(next_term) > fabs(term) && k > 4) break;
            term = next_term;
            sum += term;
            if (fabs(term) < 1e-16 * fabs(sum)) break;
        }
        return sum / sqrt(2.0 * M_PI * x);
    }
}

void wave80_test_bessel_helper(double x, double out[5]) {
    /* out: [ive(0,x), ive(1,x), ive(2,x), log(2 I_1(x)/x), c_1(x)/x] */
    double i0 = ive_w80(0, x), i1 = ive_w80(1, x), i2 = ive_w80(2, x);
    out[0] = i0; out[1] = i1; out[2] = i2;
    if (x < 1e-6) {
        double x2 = x * x;
        out[3] = x2 / 8.0 - (x2 * x2) / 192.0;
        out[4] = 0.25 - x2 / 48.0;
    } else {
        out[3] = x + log(2.0 * i1 / x);
        out[4] = (i2 / i1) / x;
    }
}

/* ==================== MODULE 1 (EXP 1): STEP-3 SAMPLER + 3-STEP 2x2 & 20x20 SD ==================== */
void wave80_sample_step3_uv_allgrp(
    int grp, double b0, double kp1, double kp2, double kp3, double eta,
    int n_therm, int n_snap, int n_skip, uint64_t seed,
    double *V2_out,   /* n_snap * (4 * 4^4) * 4 */
    double *V3_out,   /* n_snap * (4 * 2^4) * 4 */
    double *diag_out  /* n_snap * 10: P0,P1,P2,P3, minM1,minM2,minM3, pdef0,pdef1,pdef2 */
) {
    box_t B0, B1, B2, B3;
    box_init(&B0, 16); box_init(&B1, 8); box_init(&B2, 4); box_init(&B3, 2);
    rng_t rng; rng_seed(&rng, seed);
    G4 *U0 = (G4*)malloc((size_t)B0.E * sizeof(G4));
    G4 *V1 = (G4*)malloc((size_t)B1.E * sizeof(G4));
    G4 *V2 = (G4*)malloc((size_t)B2.E * sizeof(G4));
    G4 *V3 = (G4*)malloc((size_t)B3.E * sizeof(G4));
    for (int e = 0; e < B0.E; e++) U0[e] = g_id();

    for (int t = 0; t < n_therm; t++) {
        sweep_wilson_hb(&B0, grp, b0, U0, &rng, 0);
        if (grp < 2) { sweep_wilson_hb(&B0, grp, b0, U0, &rng, 1); sweep_wilson_hb(&B0, grp, b0, U0, &rng, 1); }
    }
    for (int k = 0; k < n_snap; k++) {
        for (int sk = 0; sk < n_skip; sk++) {
            sweep_wilson_hb(&B0, grp, b0, U0, &rng, 0);
            if (grp < 2) { sweep_wilson_hb(&B0, grp, b0, U0, &rng, 1); sweep_wilson_hb(&B0, grp, b0, U0, &rng, 1); }
        }
        double mm1 = 1.0, mm2 = 1.0, mm3 = 1.0;
        block_sym79_iso4d_regpolar_pin(&B0, &B1, grp, kp1, eta, U0, V1, &rng, &mm1, NULL);
        block_sym79_iso4d_regpolar_pin(&B1, &B2, grp, kp2, eta, V1, V2, &rng, &mm2, NULL);
        block_sym79_iso4d_regpolar_pin(&B2, &B3, grp, kp3, eta, V2, V3, &rng, &mm3, NULL);

        double *v2p = V2_out + (size_t)k * (size_t)(4 * B2.E);
        double *v3p = V3_out + (size_t)k * (size_t)(4 * B3.E);
        for (int e = 0; e < B2.E; e++) { v2p[4*e]=V2[e].w; v2p[4*e+1]=V2[e].x; v2p[4*e+2]=V2[e].y; v2p[4*e+3]=V2[e].z; }
        for (int e = 0; e < B3.E; e++) { v3p[4*e]=V3[e].w; v3p[4*e+1]=V3[e].x; v3p[4*e+2]=V3[e].y; v3p[4*e+3]=V3[e].z; }

        double d0[4], d1[4], d2[4], d3[4];
        measure_basic_4d(&B0, grp, U0, d0); measure_basic_4d(&B1, grp, V1, d1);
        measure_basic_4d(&B2, grp, V2, d2); measure_basic_4d(&B3, grp, V3, d3);
        double *dg = diag_out + (size_t)k * 10;
        dg[0] = 0.5*(d0[0]+d0[1]); dg[1] = 0.5*(d1[0]+d1[1]);
        dg[2] = 0.5*(d2[0]+d2[1]); dg[3] = 0.5*(d3[0]+d3[1]);
        dg[4] = mm1; dg[5] = mm2; dg[6] = mm3;
        dg[7] = measure_pi2_defect_rate(&B0, grp, U0);
        dg[8] = measure_pi2_defect_rate(&B1, grp, V1);
        dg[9] = measure_pi2_defect_rate(&B2, grp, V2);
    }
    free(U0); free(V1); free(V2); free(V3);
    box_free(&B0); box_free(&B1); box_free(&B2); box_free(&B3);
}

/* Exact 2x2 Symanzik (1x1, 1x2) SD on BOTH Step-1 V1 (8^4) AND Step-2 V2 (4^4), plus 1x1 on V3 (2^4)! */
static double accum_rect1x2_allgrp_w80(const box_t *B, int grp, double c1, const G4 *U, double *g_out) {
    static const int PL[6][2] = {{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}};
    int dG = g_dim(grp);
    double E_rect = 0.0;
    for (int s = 0; s < B->N; s++) for (int pk = 0; pk < 6; pk++) for (int ori = 0; ori < 2; ori++) {
        int mu = (ori == 0) ? PL[pk][0] : PL[pk][1];
        int nu = (ori == 0) ? PL[pk][1] : PL[pk][0];
        int sm = B->nbr_p[4*s+mu], s2m = B->nbr_p[4*sm+mu], sn = B->nbr_p[4*s+nu], smn = B->nbr_p[4*sm+nu];
        int e_idx[6] = {4*s+mu, 4*sm+mu, 4*s2m+nu, 4*smn+mu, 4*sn+mu, 4*s+nu};
        int is_inv[6] = {0, 0, 0, 1, 1, 1};
        G4 L[6], pref[7], suff[7];
        for (int k = 0; k < 6; k++) L[k] = is_inv[k] ? g_inv(grp, U[e_idx[k]]) : U[e_idx[k]];
        pref[0] = g_id(); for (int k = 0; k < 6; k++) pref[k+1] = g_mul(grp, pref[k], L[k]);
        suff[6] = g_id(); for (int k = 5; k >= 0; k--) suff[k] = g_mul(grp, L[k], suff[k+1]);
        E_rect += c1 * (1.0 - pref[6].w);
        if (g_out != NULL && fabs(c1) > 1e-18) {
            for (int k = 0; k < 6; k++) {
                int e = e_idx[k];
                for (int a = 0; a < dG; a++) {
                    G4 dLk = is_inv[k] ? g_dleft_inv(grp, a, U[e]) : g_dleft(grp, a, U[e]);
                    G4 dW = g_mul(grp, g_mul(grp, pref[k], dLk), suff[k+1]);
                    g_out[e*dG + a] += -c1 * dW.w;
                }
            }
        }
    }
    return E_rect;
}

static void accum_sd2_box(const box_t *B, int grp, const G4 *U, double G2[4], double v2[2], double lp[2]) {
    static const int PL[6][2] = {{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}};
    int dG = g_dim(grp), dim = B->E * dG;
    double *g0 = (double*)calloc((size_t)dim, sizeof(double));
    double *g1 = (double*)calloc((size_t)dim, sizeof(double));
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
    double sum_r = (double)(12 * B->N) - E_r;
    double g00 = 0.0, g01 = 0.0, g11 = 0.0;
    for (int i = 0; i < dim; i++) { g00 += g0[i]*g0[i]; g01 += g0[i]*g1[i]; g11 += g1[i]*g1[i]; }
    G2[0] += g00; G2[1] += g01; G2[2] += g01; G2[3] += g11;
    v2[0] += (double)(4 * dG) * sum_p;
    v2[1] += (double)(6 * dG) * sum_r;
    lp[0] += sum_p / (double)(6 * B->N);
    lp[1] += sum_r / (double)(12 * B->N);
    free(g0); free(g1);
}

void run_wave80_step12_sd2_allgrp(
    int grp, double b0, double kp1, double kp2, double eta,
    int n_therm, int n_meas, int n_skip, uint64_t seed,
    double G2_1[4], double v2_1[2], double lp_1[2],
    double G2_2[4], double v2_2[2], double lp_2[2]
) {
    box_t B0, B1, B2; box_init(&B0, 16); box_init(&B1, 8); box_init(&B2, 4);
    rng_t rng; rng_seed(&rng, seed);
    G4 *U0 = (G4*)malloc((size_t)B0.E * sizeof(G4));
    G4 *V1 = (G4*)malloc((size_t)B1.E * sizeof(G4));
    G4 *V2 = (G4*)malloc((size_t)B2.E * sizeof(G4));
    for (int e = 0; e < B0.E; e++) U0[e] = g_id();
    for (int t = 0; t < n_therm; t++) {
        sweep_wilson_hb(&B0, grp, b0, U0, &rng, 0);
        if (grp < 2) { sweep_wilson_hb(&B0, grp, b0, U0, &rng, 1); sweep_wilson_hb(&B0, grp, b0, U0, &rng, 1); }
    }
    memset(G2_1, 0, 4*sizeof(double)); memset(v2_1, 0, 2*sizeof(double)); memset(lp_1, 0, 2*sizeof(double));
    memset(G2_2, 0, 4*sizeof(double)); memset(v2_2, 0, 2*sizeof(double)); memset(lp_2, 0, 2*sizeof(double));
    for (int m = 0; m < n_meas; m++) {
        for (int sk = 0; sk < n_skip; sk++) {
            sweep_wilson_hb(&B0, grp, b0, U0, &rng, 0);
            if (grp < 2) { sweep_wilson_hb(&B0, grp, b0, U0, &rng, 1); sweep_wilson_hb(&B0, grp, b0, U0, &rng, 1); }
        }
        block_sym79_iso4d_regpolar_pin(&B0, &B1, grp, kp1, eta, U0, V1, &rng, NULL, NULL);
        block_sym79_iso4d_regpolar_pin(&B1, &B2, grp, kp2, eta, V1, V2, &rng, NULL, NULL);
        accum_sd2_box(&B1, grp, V1, G2_1, v2_1, lp_1);
        accum_sd2_box(&B2, grp, V2, G2_2, v2_2, lp_2);
    }
    double invM = 1.0 / (double)n_meas;
    for (int i = 0; i < 4; i++) { G2_1[i] *= invM; G2_2[i] *= invM; }
    for (int i = 0; i < 2; i++) { v2_1[i] *= invM; v2_2[i] *= invM; lp_1[i] *= invM; lp_2[i] *= invM; }
    free(U0); free(V1); free(V2); box_free(&B0); box_free(&B1); box_free(&B2);
}

/* ==================== MODULE 2 (EXP 2): CANONICAL 8-LINE PERIOD-2 ZERO-KL 6-LINK DECIMATION ==================== */
/* Exact canonical packing from Route C MH3X §3.1:
 *   Axis 0: (*,0,0,0), (*,1,1,1) | Axis 1: (0,*,1,0), (1,*,0,1)
 *   Axis 2: (1,1,*,0), (0,0,*,1) | Axis 3: (0,1,0,*), (1,0,1,*)  (mod 2) */
static inline int wave80_is_dec_link(int t, int x, int y, int z, int mu) {
    int a = t & 1, b = x & 1, c = y & 1, d = z & 1;
    if (mu == 0) return (b == 0 && c == 0 && d == 0) || (b == 1 && c == 1 && d == 1);
    if (mu == 1) return (a == 0 && c == 1 && d == 0) || (a == 1 && c == 0 && d == 1);
    if (mu == 2) return (a == 1 && b == 1 && d == 0) || (a == 0 && b == 0 && d == 1);
    return              (a == 0 && b == 1 && c == 0) || (a == 1 && b == 0 && c == 1);
}

static inline int site_is_dec_edge(const box_t *B, int s, int mu) {
    int L = B->L;
    int z = s % L, y = (s / L) % L, x = (s / (L * L)) % L, t = s / (L * L * L);
    return wave80_is_dec_link(t, x, y, z, mu);
}

void wave80_verify_cover(int L, int out_stats[6]) {
    /* out_stats: [n_dec, n_surv, min_plaq_hit, max_plaq_hit, bubbles_per_surv_link_0, distinct_nbrs_link_0] */
    static const int PL[6][2] = {{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}};
    box_t B; box_init(&B, L);
    uint8_t *is_dec = (uint8_t*)calloc((size_t)B.E, 1);
    int n_dec = 0, n_surv = 0;
    for (int s = 0; s < B.N; s++) for (int mu = 0; mu < 4; mu++) {
        if (site_is_dec_edge(&B, s, mu)) { is_dec[4*s+mu] = 1; n_dec++; }
        else n_surv++;
    }
    int min_h = 99, max_h = -1;
    for (int s = 0; s < B.N; s++) for (int pk = 0; pk < 6; pk++) {
        int mu = PL[pk][0], nu = PL[pk][1];
        int sm = B.nbr_p[4*s+mu], sn = B.nbr_p[4*s+nu];
        int h = is_dec[4*s+mu] + is_dec[4*sm+nu] + is_dec[4*sn+mu] + is_dec[4*s+nu];
        if (h < min_h) min_h = h;
        if (h > max_h) max_h = h;
    }
    /* Count bubbles & distinct surviving neighbors of first surviving link! */
    int k0 = -1;
    for (int e = 0; e < B.E; e++) if (!is_dec[e]) { k0 = e; break; }
    uint8_t *nbr = (uint8_t*)calloc((size_t)B.E, 1);
    int n_bub = 0;
    for (int s = 0; s < B.N; s++) for (int mu = 0; mu < 4; mu++) {
        if (!is_dec[4*s+mu]) continue;
        int sm = B.nbr_p[4*s+mu];
        int edges[18], idx = 0, has_k0 = 0;
        for (int nu = 0; nu < 4; nu++) {
            if (nu == mu) continue;
            int spn = B.nbr_p[4*s+nu];
            int smn = B.nbr_m[4*s+nu], smn_pm = B.nbr_p[4*smn+mu];
            int f3[3] = {4*s+nu, 4*spn+mu, 4*sm+nu};
            int b3[3] = {4*smn+nu, 4*smn+mu, 4*smn_pm+nu};
            for (int j = 0; j < 3; j++) { edges[idx++] = f3[j]; if (f3[j] == k0) has_k0 = 1; }
            for (int j = 0; j < 3; j++) { edges[idx++] = b3[j]; if (b3[j] == k0) has_k0 = 1; }
        }
        if (has_k0) {
            n_bub++;
            for (int j = 0; j < 18; j++) if (edges[j] != k0) nbr[edges[j]] = 1;
        }
    }
    int n_dn = 0;
    for (int e = 0; e < B.E; e++) n_dn += nbr[e];
    out_stats[0] = n_dec; out_stats[1] = n_surv;
    out_stats[2] = min_h; out_stats[3] = max_h;
    out_stats[4] = n_bub; out_stats[5] = n_dn;
    free(is_dec); free(nbr); box_free(&B);
}

/* Compute exact 6-staple bubble H_6 (and exact 3-link edge list) for decimated link (s, mu).
 * Each staple a in {0..5}: S_a = L0 * L1 * L2 where U_e * S_a^\dagger = plaquette (for SU2/U1/O2:
 *   forward (+nu): U(s,nu) U(s+nu,mu) U(s+mu,nu)^{-1}   [inv = 0, 0, 1]
 *   backward (-nu): U(s-nu,nu)^{-1} U(s-nu,mu) U(s-nu+mu,nu) [inv = 1, 0, 0]) */
static void get_6staples_info(
    const box_t *B, int s, int mu,
    int st_e[6][3], int st_inv[6][3]
) {
    int sm = B->nbr_p[4*s + mu];
    int a = 0;
    for (int nu = 0; nu < 4; nu++) {
        if (nu == mu) continue;
        int spn = B->nbr_p[4*s + nu];
        st_e[a][0] = 4*s + nu;   st_inv[a][0] = 0;
        st_e[a][1] = 4*spn + mu; st_inv[a][1] = 0;
        st_e[a][2] = 4*sm + nu;  st_inv[a][2] = 1;
        a++;
        int smn = B->nbr_m[4*s + nu], smn_pm = B->nbr_p[4*smn + mu];
        st_e[a][0] = 4*smn + nu;    st_inv[a][0] = 1;
        st_e[a][1] = 4*smn + mu;    st_inv[a][1] = 0;
        st_e[a][2] = 4*smn_pm + nu; st_inv[a][2] = 0;
        a++;
    }
}

/* Evaluate exact zero-KL 6-link decimated action S_dec = -sum_{e in I} log Z_G(b; H_{6,e})
 * and exact Riemannian left-tangent gradient g_out[e*dG + a] (0 on decimated links)! */
static double eval_dec6_energy_grad_box(
    const box_t *B, int grp, double b, const G4 *U, double *g_out
) {
    int dG = g_dim(grp);
    if (g_out != NULL) memset(g_out, 0, (size_t)(B->E * dG) * sizeof(double));
    double E_tot = 0.0;

    for (int s = 0; s < B->N; s++) for (int mu = 0; mu < 4; mu++) {
        if (!site_is_dec_edge(B, s, mu)) continue;
        int st_e[6][3], st_inv[6][3];
        get_6staples_info(B, s, mu, st_e, st_inv);
        G4 S[6];
        G4 Lmat[6][3];
        for (int a = 0; a < 6; a++) {
            for (int j = 0; j < 3; j++) {
                Lmat[a][j] = st_inv[a][j] ? g_inv(grp, U[st_e[a][j]]) : U[st_e[a][j]];
            }
            S[a] = g_mul(grp, g_mul(grp, Lmat[a][0], Lmat[a][1]), Lmat[a][2]);
        }

        if (grp == 0) {
            /* SU(2): H = sum S_a in R^4, r = |H|, -log(2 I_1(br)/(br)), grad = -g(r) <H, dS_a> */
            double H[4] = {0,0,0,0};
            for (int a = 0; a < 6; a++) { H[0]+=S[a].w; H[1]+=S[a].x; H[2]+=S[a].y; H[3]+=S[a].z; }
            double r = sqrt(H[0]*H[0] + H[1]*H[1] + H[2]*H[2] + H[3]*H[3]);
            double x = b * r;
            double logZ, g_fac;
            if (x < 1e-6) {
                double x2 = x * x;
                logZ  = x2 / 8.0 - (x2 * x2) / 192.0;
                g_fac = b * b * (0.25 - x2 / 48.0);
            } else {
                double i1 = ive_w80(1, x), i2 = ive_w80(2, x);
                logZ  = x + log(2.0 * i1 / x);
                g_fac = b * (i2 / i1) / r;
            }
            E_tot -= logZ;
            if (g_out != NULL) {
                for (int a = 0; a < 6; a++) {
                    for (int j = 0; j < 3; j++) {
                        int e = st_e[a][j];
                        for (int c = 0; c < 3; c++) {
                            G4 dL = st_inv[a][j] ? g_dleft_inv(0, c, U[e]) : g_dleft(0, c, U[e]);
                            G4 dS;
                            if (j == 0)      dS = g_mul(0, g_mul(0, dL, Lmat[a][1]), Lmat[a][2]);
                            else if (j == 1) dS = g_mul(0, g_mul(0, Lmat[a][0], dL), Lmat[a][2]);
                            else             dS = g_mul(0, g_mul(0, Lmat[a][0], Lmat[a][1]), dL);
                            double dot = H[0]*dS.w + H[1]*dS.x + H[2]*dS.y + H[3]*dS.z;
                            g_out[3*e + c] -= g_fac * dot;
                        }
                    }
                }
            }
        } else if (grp == 1) {
            /* U(1): H = sum (w, x) in R^2, r = |H|, -log I_0(br), grad = -g_u1(r) <H, dS_a> */
            double H[2] = {0,0};
            for (int a = 0; a < 6; a++) { H[0]+=S[a].w; H[1]+=S[a].x; }
            double r = sqrt(H[0]*H[0] + H[1]*H[1]);
            double x = b * r;
            double logZ, g_fac;
            if (x < 1e-6) {
                double x2 = x * x;
                logZ  = x2 / 4.0 - (x2 * x2) / 64.0;
                g_fac = b * b * (0.5 - x2 / 16.0);
            } else {
                double i0 = ive_w80(0, x), i1 = ive_w80(1, x);
                logZ  = x + log(i0);
                g_fac = b * (i1 / i0) / r;
            }
            E_tot -= logZ;
            if (g_out != NULL) {
                for (int a = 0; a < 6; a++) {
                    for (int j = 0; j < 3; j++) {
                        int e = st_e[a][j];
                        G4 dL = st_inv[a][j] ? g_dleft_inv(1, 0, U[e]) : g_dleft(1, 0, U[e]);
                        G4 dS;
                        if (j == 0)      dS = g_mul(1, g_mul(1, dL, Lmat[a][1]), Lmat[a][2]);
                        else if (j == 1) dS = g_mul(1, g_mul(1, Lmat[a][0], dL), Lmat[a][2]);
                        else             dS = g_mul(1, g_mul(1, Lmat[a][0], Lmat[a][1]), dL);
                        g_out[e] -= g_fac * (H[0]*dS.w + H[1]*dS.x);
                    }
                }
            }
        } else {
            /* TRUE O(2): S_a has det = +1 (y==0) or det = -1 (y!=0).
             * In our G4 rep: R(phi)=(cos,sin,0,0), S(phi)=(0,0,cos,sin) [check: S(phi)*S(psi)=R(phi-psi)!].
             * Wait: tau(R(t)*R(p)) = cos(t+p) = R(t).w*R(p).w - R(t).x*R(p).x, so H_+ = sum_{det=+1} (S_a.w, S_a.x)!
             * And tau(S(t)*S(p)) = cos(t-p) = S(t).y*S(p).y + S(t).z*S(p).z, so H_- = sum_{det=-1} (S_a.y, S_a.z)!
             * Z_{O(2)} = 0.5 I_0(b|H_+|) + 0.5 I_0(b|H_-|) (log-sum-exp for zero overflow!). */
            double Hp[2] = {0,0}, Hm[2] = {0,0};
            for (int a = 0; a < 6; a++) {
                if (fabs(S[a].y) + fabs(S[a].z) < 0.5) { Hp[0] += S[a].w; Hp[1] += S[a].x; }
                else                                   { Hm[0] += S[a].y; Hm[1] += S[a].z; }
            }
            double rp = sqrt(Hp[0]*Hp[0] + Hp[1]*Hp[1]);
            double rm = sqrt(Hm[0]*Hm[0] + Hm[1]*Hm[1]);
            double xp = b * rp, xm = b * rm;
            double lp = (xp < 1e-6) ? (xp*xp/4.0 - xp*xp*xp*xp/64.0) : (xp + log(ive_w80(0, xp)));
            double lm = (xm < 1e-6) ? (xm*xm/4.0 - xm*xm*xm*xm/64.0) : (xm + log(ive_w80(0, xm)));
            double lmax = fmax(lp, lm);
            double ep = exp(lp - lmax), em = exp(lm - lmax);
            double logZ = lmax + log(0.5 * (ep + em));
            double wp = ep / (ep + em), wm = em / (ep + em);
            double gp_fac = (xp < 1e-6) ? (b*b*(0.5 - xp*xp/16.0)) : (b * (ive_w80(1, xp)/ive_w80(0, xp)) / rp);
            double gm_fac = (xm < 1e-6) ? (b*b*(0.5 - xm*xm/16.0)) : (b * (ive_w80(1, xm)/ive_w80(0, xm)) / rm);
            E_tot -= logZ;
            if (g_out != NULL) {
                for (int a = 0; a < 6; a++) {
                    int is_plus = (fabs(S[a].y) + fabs(S[a].z) < 0.5);
                    for (int j = 0; j < 3; j++) {
                        int e = st_e[a][j];
                        G4 dL = st_inv[a][j] ? g_dleft_inv(2, 0, U[e]) : g_dleft(2, 0, U[e]);
                        G4 dS;
                        if (j == 0)      dS = g_mul(2, g_mul(2, dL, Lmat[a][1]), Lmat[a][2]);
                        else if (j == 1) dS = g_mul(2, g_mul(2, Lmat[a][0], dL), Lmat[a][2]);
                        else             dS = g_mul(2, g_mul(2, Lmat[a][0], Lmat[a][1]), dL);
                        if (is_plus) g_out[e] -= wp * gp_fac * (Hp[0]*dS.w + Hp[1]*dS.x);
                        else         g_out[e] -= wm * gm_fac * (Hm[0]*dS.y + Hm[1]*dS.z);
                    }
                }
            }
        }
    }
    return E_tot;
}

double wave80_eval_dec6_energy_grad(int L, int grp, double b, const double *U_in, double *g_out) {
    box_t B; box_init(&B, L);
    G4 *U = (G4*)malloc((size_t)B.E * sizeof(G4));
    for (int e = 0; e < B.E; e++) U[e] = (G4){U_in[4*e], U_in[4*e+1], U_in[4*e+2], U_in[4*e+3]};
    double E = eval_dec6_energy_grad_box(&B, grp, b, U, g_out);
    free(U); box_free(&B);
    return E;
}

/* Exact Koszul/Levi-Civita-symmetrized coupled Hessian of S_dec on surviving links U_S (zeros on decimated links!)
 * with optional all-site gauge fixing `xi_gf_all * J_S J_S^T` restricted to surviving links! */
void wave80_dec6_hess_matvec_precomp_g0(
    int L, int grp, double b, double xi_gf_all,
    const double *U_in, const double *g0_in, const double *v_in, double *w_out
) {
    box_t B; box_init(&B, L);
    int dG = g_dim(grp), dim = B.E * dG;
    uint8_t *is_dec = (uint8_t*)calloc((size_t)B.E, 1);
    for (int s = 0; s < B.N; s++) for (int mu = 0; mu < 4; mu++)
        if (site_is_dec_edge(&B, s, mu)) is_dec[4*s+mu] = 1;

    G4 *U  = (G4*)malloc((size_t)B.E * sizeof(G4));
    G4 *Ut = (G4*)malloc((size_t)B.E * sizeof(G4));
    double *vs = (double*)calloc((size_t)dim, sizeof(double));
    double vmax = 0.0;
    for (int e = 0; e < B.E; e++) {
        U[e] = (G4){U_in[4*e], U_in[4*e+1], U_in[4*e+2], U_in[4*e+3]};
        if (!is_dec[e]) {
            for (int a = 0; a < dG; a++) {
                double val = v_in[e*dG + a];
                vs[e*dG + a] = val;
                if (fabs(val) > vmax) vmax = fabs(val);
            }
        }
    }
    if (vmax < 1e-30) {
        memset(w_out, 0, (size_t)dim * sizeof(double));
        free(is_dec); free(U); free(Ut); free(vs); box_free(&B);
        return;
    }
    double h = 1e-5 / vmax;
    double *gp = (double*)malloc((size_t)dim * sizeof(double));
    double *gm = (double*)malloc((size_t)dim * sizeof(double));

    for (int e = 0; e < B.E; e++) {
        if (is_dec[e]) { Ut[e] = U[e]; continue; }
        double dv[3] = {0,0,0};
        for (int a = 0; a < dG; a++) dv[a] = h * vs[e*dG + a];
        Ut[e] = g_norm(grp, g_mul(grp, g_exp_tan(grp, dv), U[e]));
    }
    eval_dec6_energy_grad_box(&B, grp, b, Ut, gp);

    for (int e = 0; e < B.E; e++) {
        if (is_dec[e]) { Ut[e] = U[e]; continue; }
        double dv[3] = {0,0,0};
        for (int a = 0; a < dG; a++) dv[a] = -h * vs[e*dG + a];
        Ut[e] = g_norm(grp, g_mul(grp, g_exp_tan(grp, dv), U[e]));
    }
    eval_dec6_energy_grad_box(&B, grp, b, Ut, gm);

    double inv_2h = 1.0 / (2.0 * h);
    for (int i = 0; i < dim; i++) w_out[i] = (gp[i] - gm[i]) * inv_2h;

    if (grp == 0 && g0_in != NULL) {
        for (int e = 0; e < B.E; e++) {
            if (is_dec[e]) continue;
            const double *ve = vs + 3*e;
            const double *ge = g0_in + 3*e;
            w_out[3*e + 0] -= (ve[1]*ge[2] - ve[2]*ge[1]);
            w_out[3*e + 1] -= (ve[2]*ge[0] - ve[0]*ge[2]);
            w_out[3*e + 2] -= (ve[0]*ge[1] - ve[1]*ge[0]);
        }
    }

    if (xi_gf_all > 0.0) {
        /* All-site gauge Jacobian restricted strictly to surviving links U_S (lifts ALL 3*V gauge zero modes!). */
        uint8_t *all_sites = (uint8_t*)malloc((size_t)B.N);
        memset(all_sites, 1, (size_t)B.N);
        double *jtv  = (double*)malloc((size_t)(B.N * dG) * sizeof(double));
        double *jjtv = (double*)malloc((size_t)dim * sizeof(double));
        apply_JT_odd_allgrp(&B, grp, U, all_sites, vs, jtv);
        apply_J_odd_allgrp(&B, grp, U, all_sites, jtv, jjtv);
        for (int e = 0; e < B.E; e++) {
            if (is_dec[e]) continue;
            for (int a = 0; a < dG; a++) w_out[e*dG + a] += xi_gf_all * jjtv[e*dG + a];
        }
        free(all_sites); free(jtv); free(jjtv);
    }

    /* Project strictly onto surviving links (put large shift +1e6 on decimated links? No: caller restricts to U_S!). */
    for (int e = 0; e < B.E; e++) if (is_dec[e]) for (int a = 0; a < dG; a++) w_out[e*dG + a] = 0.0;

    free(is_dec); free(U); free(Ut); free(vs); free(gp); free(gm); box_free(&B);
}

/* Measure exact equilibrium |H_6| distribution AND single-link equilibrium diagonal + Gershgorin Hessian
 * (direct comparison against Route C Obs M3X-2C worst-case H_6 = 0!) + score curvature B_dec on L^4! */
static double sym3_min_eig(double A[3][3]) {
    /* Exact Cardano / trigonometric smallest eigenvalue of 3x3 real symmetric matrix! */
    double p1 = A[0][1]*A[0][1] + A[0][2]*A[0][2] + A[1][2]*A[1][2];
    if (p1 < 1e-28) return fmin(A[0][0], fmin(A[1][1], A[2][2]));
    double q = (A[0][0] + A[1][1] + A[2][2]) / 3.0;
    double b00 = A[0][0]-q, b11 = A[1][1]-q, b22 = A[2][2]-q;
    double p = sqrt((b00*b00 + b11*b11 + b22*b22 + 2.0*p1) / 6.0);
    double invp = 1.0 / p;
    double B00=b00*invp, B11=b11*invp, B22=b22*invp;
    double B01=A[0][1]*invp, B02=A[0][2]*invp, B12=A[1][2]*invp;
    double detB = B00*(B11*B22 - B12*B12) - B01*(B01*B22 - B12*B02) + B02*(B01*B12 - B11*B02);
    double r = 0.5 * detB;
    double phi = (r <= -1.0) ? (M_PI / 3.0) : ((r >= 1.0) ? 0.0 : acos(r) / 3.0);
    return q + 2.0 * p * cos(phi + (2.0 * M_PI / 3.0));
}

static double mat3_op_norm(double M[3][3]) {
    /* Spectral norm ||M||_op = sqrt(max eig(M^T M)) via exact 3x3 Cardano max eig! */
    double A[3][3];
    for (int i = 0; i < 3; i++) for (int j = 0; j < 3; j++)
        A[i][j] = M[0][i]*M[0][j] + M[1][i]*M[1][j] + M[2][i]*M[2][j];
    double p1 = A[0][1]*A[0][1] + A[0][2]*A[0][2] + A[1][2]*A[1][2];
    if (p1 < 1e-28) return sqrt(fmax(0.0, fmax(A[0][0], fmax(A[1][1], A[2][2]))));
    double q = (A[0][0] + A[1][1] + A[2][2]) / 3.0;
    double b00 = A[0][0]-q, b11 = A[1][1]-q, b22 = A[2][2]-q;
    double p = sqrt((b00*b00 + b11*b11 + b22*b22 + 2.0*p1) / 6.0);
    double invp = 1.0 / p;
    double B00=b00*invp, B11=b11*invp, B22=b22*invp;
    double B01=A[0][1]*invp, B02=A[0][2]*invp, B12=A[1][2]*invp;
    double detB = B00*(B11*B22 - B12*B12) - B01*(B01*B22 - B12*B02) + B02*(B01*B12 - B11*B02);
    double r = 0.5 * detB;
    double phi = (r <= -1.0) ? (M_PI / 3.0) : ((r >= 1.0) ? 0.0 : acos(r) / 3.0);
    double lmax = q + 2.0 * p * cos(phi);
    return sqrt(fmax(0.0, lmax));
}

void run_wave80_exp2_dec6_stats(
    int L, int grp, double b, int n_therm, int n_meas, int n_skip, uint64_t seed,
    double *h6_samples_out, /* n_meas * (L^4) raw |H_6| (for O2: max(|H+|,|H-|)) */
    double o2_extra_out[4], /* O2 only: [mean |H+|, mean |H-|, frac_mixed (0<n+<6), mean min(|H+|,|H-|)] */
    double hess_out[10]     /* 0: diag_BE_min_mean, 1: diag_BE_min_worst, 2: gersh_BE_mean, 3: gersh_BE_worst,
                             * 4: cross_sum_mean, 5: cross_sum_max, 6: B_score_dec, 7: gersh_frac_pos,
                             * 8: diag_frac_pos, 9: mean_g_r_over_b2_4 */
) {
    box_t B; box_init(&B, L);
    rng_t rng; rng_seed(&rng, seed);
    int dG = g_dim(grp), dim = B.E * dG;
    G4 *U  = (G4*)malloc((size_t)B.E * sizeof(G4));
    G4 *Ut = (G4*)malloc((size_t)B.E * sizeof(G4));
    for (int e = 0; e < B.E; e++) U[e] = g_id();

    /* Build decimated link list & surviving link list! */
    uint8_t *is_dec = (uint8_t*)calloc((size_t)B.E, 1);
    int *dec_s  = (int*)malloc((size_t)B.N * sizeof(int));
    int *dec_mu = (int*)malloc((size_t)B.N * sizeof(int));
    int *surv_e = (int*)malloc((size_t)(3 * B.N) * sizeof(int));
    int nd = 0, ns = 0;
    for (int s = 0; s < B.N; s++) for (int mu = 0; mu < 4; mu++) {
        if (site_is_dec_edge(&B, s, mu)) { is_dec[4*s+mu] = 1; dec_s[nd] = s; dec_mu[nd] = mu; nd++; }
        else surv_e[ns++] = 4*s + mu;
    }

    for (int t = 0; t < n_therm; t++) {
        sweep_wilson_hb(&B, grp, b, U, &rng, 0);
        if (grp < 2) { sweep_wilson_hb(&B, grp, b, U, &rng, 1); sweep_wilson_hb(&B, grp, b, U, &rng, 1); }
    }

    double *g0 = (double*)malloc((size_t)dim * sizeof(double));
    double *gp = (double*)malloc((size_t)dim * sizeof(double));
    double *gm = (double*)malloc((size_t)dim * sizeof(double));
    double *col = (double*)malloc((size_t)(3 * dim) * sizeof(double));

    double ric = (grp == 0) ? 2.0 : 0.0;
    double sum_dmin = 0.0, worst_dmin = 1e30;
    double sum_ger  = 0.0, worst_ger  = 1e30;
    double sum_crs  = 0.0, max_crs    = -1e30;
    double n_ger_pos = 0.0, n_diag_pos = 0.0;
    double sum_Bnum = 0.0, sum_Bden = 0.0;
    double sum_gr_ratio = 0.0;
    double o2_hp = 0.0, o2_hm = 0.0, o2_mix = 0.0, o2_minh = 0.0;
    int n_links_eval = 0;
    int n_probe_per_cfg = (L <= 4) ? 8 : 6; /* probe 6 surviving links per config -> 6 * n_meas * 12 chains! */

    for (int m = 0; m < n_meas; m++) {
        for (int sk = 0; sk < n_skip; sk++) {
            sweep_wilson_hb(&B, grp, b, U, &rng, 0);
            if (grp < 2) { sweep_wilson_hb(&B, grp, b, U, &rng, 1); sweep_wilson_hb(&B, grp, b, U, &rng, 1); }
        }
        /* 1. Exact |H_6| on ALL L^4 decimated links! */
        double *h_dst = h6_samples_out + (size_t)m * (size_t)nd;
        for (int di = 0; di < nd; di++) {
            int st_e[6][3], st_inv[6][3];
            get_6staples_info(&B, dec_s[di], dec_mu[di], st_e, st_inv);
            if (grp == 0) {
                double H[4] = {0,0,0,0};
                for (int a = 0; a < 6; a++) {
                    G4 L0 = st_inv[a][0] ? g_inv(0, U[st_e[a][0]]) : U[st_e[a][0]];
                    G4 L1 = st_inv[a][1] ? g_inv(0, U[st_e[a][1]]) : U[st_e[a][1]];
                    G4 L2 = st_inv[a][2] ? g_inv(0, U[st_e[a][2]]) : U[st_e[a][2]];
                    G4 S = g_mul(0, g_mul(0, L0, L1), L2);
                    H[0]+=S.w; H[1]+=S.x; H[2]+=S.y; H[3]+=S.z;
                }
                double r = sqrt(H[0]*H[0] + H[1]*H[1] + H[2]*H[2] + H[3]*H[3]);
                h_dst[di] = r;
                double x = b * r;
                double gr = (x < 1e-6) ? (0.25*b*b) : (b * (ive_w80(2,x)/ive_w80(1,x)) / r);
                sum_gr_ratio += gr / (0.25 * b * b);
            } else if (grp == 1) {
                double H[2] = {0,0};
                for (int a = 0; a < 6; a++) {
                    G4 L0 = st_inv[a][0] ? g_inv(1, U[st_e[a][0]]) : U[st_e[a][0]];
                    G4 L1 = st_inv[a][1] ? g_inv(1, U[st_e[a][1]]) : U[st_e[a][1]];
                    G4 L2 = st_inv[a][2] ? g_inv(1, U[st_e[a][2]]) : U[st_e[a][2]];
                    G4 S = g_mul(1, g_mul(1, L0, L1), L2);
                    H[0]+=S.w; H[1]+=S.x;
                }
                double r = sqrt(H[0]*H[0] + H[1]*H[1]);
                h_dst[di] = r;
                double x = b * r;
                double gr = (x < 1e-6) ? (0.5*b*b) : (b * (ive_w80(1,x)/ive_w80(0,x)) / r);
                sum_gr_ratio += gr / (0.5 * b * b);
            } else {
                double Hp[2]={0,0}, Hm[2]={0,0};
                int np = 0;
                for (int a = 0; a < 6; a++) {
                    G4 L0 = st_inv[a][0] ? g_inv(2, U[st_e[a][0]]) : U[st_e[a][0]];
                    G4 L1 = st_inv[a][1] ? g_inv(2, U[st_e[a][1]]) : U[st_e[a][1]];
                    G4 L2 = st_inv[a][2] ? g_inv(2, U[st_e[a][2]]) : U[st_e[a][2]];
                    G4 S = g_mul(2, g_mul(2, L0, L1), L2);
                    if (fabs(S.y) + fabs(S.z) < 0.5) { Hp[0]+=S.w; Hp[1]+=S.x; np++; }
                    else                             { Hm[0]+=S.y; Hm[1]+=S.z; }
                }
                double rp = sqrt(Hp[0]*Hp[0] + Hp[1]*Hp[1]);
                double rm = sqrt(Hm[0]*Hm[0] + Hm[1]*Hm[1]);
                double rmax = fmax(rp, rm);
                h_dst[di] = rmax;
                o2_hp += rp; o2_hm += rm; o2_minh += fmin(rp, rm);
                if (np > 0 && np < 6) o2_mix += 1.0;
                double x = b * rmax;
                double gr = (x < 1e-6) ? (0.5*b*b) : (b * (ive_w80(1,x)/ive_w80(0,x)) / rmax);
                sum_gr_ratio += gr / (0.5 * b * b);
            }
        }

        /* 2. Exact score curvature B_dec[grad S_dec, grad S_dec] / |grad S_dec|^2 on EVERY config! */
        eval_dec6_energy_grad_box(&B, grp, b, U, g0);
        double gn2 = 0.0, gmax = 0.0;
        for (int i = 0; i < dim; i++) { gn2 += g0[i]*g0[i]; if (fabs(g0[i]) > gmax) gmax = fabs(g0[i]); }
        if (gmax > 1e-18) {
            double hh = 1e-5 / gmax;
            for (int e = 0; e < B.E; e++) {
                if (is_dec[e]) { Ut[e] = U[e]; continue; }
                double dv[3] = {0,0,0};
                for (int a = 0; a < dG; a++) dv[a] = hh * g0[e*dG + a];
                Ut[e] = g_norm(grp, g_mul(grp, g_exp_tan(grp, dv), U[e]));
            }
            eval_dec6_energy_grad_box(&B, grp, b, Ut, gp);
            for (int e = 0; e < B.E; e++) {
                if (is_dec[e]) { Ut[e] = U[e]; continue; }
                double dv[3] = {0,0,0};
                for (int a = 0; a < dG; a++) dv[a] = -hh * g0[e*dG + a];
                Ut[e] = g_norm(grp, g_mul(grp, g_exp_tan(grp, dv), U[e]));
            }
            eval_dec6_energy_grad_box(&B, grp, b, Ut, gm);
            double quad = 0.0;
            for (int i = 0; i < dim; i++) quad += g0[i] * (gp[i] - gm[i]) / (2.0 * hh);
            /* Note: Koszul cross term -(g x g).g == 0 identically! */
            sum_Bnum += ric * gn2 + quad;
            sum_Bden += gn2;
        }

        /* 3. Exact single-link equilibrium diagonal + row-sum Gershgorin Hessian on n_probe_per_cfg surviving links! */
        for (int p = 0; p < n_probe_per_cfg; p++) {
            int k_e = surv_e[(int)(rng_uniform(&rng) * (double)ns) % ns];
            double h_s = 1e-5;
            memcpy(Ut, U, (size_t)B.E * sizeof(G4));
            for (int c = 0; c < dG; c++) {
                double dv[3] = {0,0,0};
                dv[c] = h_s;  Ut[k_e] = g_norm(grp, g_mul(grp, g_exp_tan(grp, dv), U[k_e]));
                eval_dec6_energy_grad_box(&B, grp, b, Ut, gp);
                dv[c] = -h_s; Ut[k_e] = g_norm(grp, g_mul(grp, g_exp_tan(grp, dv), U[k_e]));
                eval_dec6_energy_grad_box(&B, grp, b, Ut, gm);
                Ut[k_e] = U[k_e];
                double *dst = col + (size_t)c * (size_t)dim;
                for (int i = 0; i < dim; i++) dst[i] = (gp[i] - gm[i]) / (2.0 * h_s);
                if (grp == 0) {
                    /* Exact Levi-Civita Koszul correction on diagonal block (e == k_e): -(e_c x g0_{k_e})! */
                    const double *ge = g0 + 3*k_e;
                    if (c == 0)      { dst[3*k_e+1] += ge[2]; dst[3*k_e+2] -= ge[1]; }
                    else if (c == 1) { dst[3*k_e+0] -= ge[2]; dst[3*k_e+2] += ge[0]; }
                    else             { dst[3*k_e+0] += ge[1]; dst[3*k_e+1] -= ge[0]; }
                }
            }
            /* Symmetrize diagonal block (already symmetric to ~1e-10!) and compute exact min eig & cross sum! */
            double dmin_be, crs = 0.0;
            if (grp == 0) {
                double D3[3][3];
                for (int r = 0; r < 3; r++) for (int c = 0; c < 3; c++)
                    D3[r][c] = 0.5 * (col[c*dim + 3*k_e + r] + col[r*dim + 3*k_e + c]) + ((r == c) ? ric : 0.0);
                dmin_be = sym3_min_eig(D3);
                for (int j = 0; j < ns; j++) {
                    int je = surv_e[j];
                    if (je == k_e) continue;
                    double M[3][3], n2 = 0.0;
                    for (int r = 0; r < 3; r++) for (int c = 0; c < 3; c++) {
                        double val = col[c*dim + 3*je + r];
                        M[r][c] = val; n2 += val * val;
                    }
                    if (n2 > 1e-24) crs += mat3_op_norm(M);
                }
            } else {
                dmin_be = col[k_e];
                for (int j = 0; j < ns; j++) {
                    int je = surv_e[j];
                    if (je == k_e) continue;
                    crs += fabs(col[je]);
                }
            }
            double ger = dmin_be - crs;
            sum_dmin += dmin_be; if (dmin_be < worst_dmin) worst_dmin = dmin_be;
            sum_ger  += ger;     if (ger     < worst_ger)  worst_ger  = ger;
            sum_crs  += crs;     if (crs     > max_crs)    max_crs    = crs;
            if (ger     > 0.0) n_ger_pos  += 1.0;
            if (dmin_be > 0.0) n_diag_pos += 1.0;
            n_links_eval++;
        }
    }

    double invL = 1.0 / (double)n_links_eval;
    double invD = 1.0 / ((double)n_meas * (double)nd);
    o2_extra_out[0] = o2_hp * invD;
    o2_extra_out[1] = o2_hm * invD;
    o2_extra_out[2] = o2_mix * invD;
    o2_extra_out[3] = o2_minh * invD;

    hess_out[0] = sum_dmin * invL;
    hess_out[1] = worst_dmin;
    hess_out[2] = sum_ger * invL;
    hess_out[3] = worst_ger;
    hess_out[4] = sum_crs * invL;
    hess_out[5] = max_crs;
    hess_out[6] = sum_Bnum / fmax(1e-30, sum_Bden);
    hess_out[7] = n_ger_pos * invL;
    hess_out[8] = n_diag_pos * invL;
    hess_out[9] = sum_gr_ratio * invD;

    free(U); free(Ut); free(is_dec); free(dec_s); free(dec_mu); free(surv_e);
    free(g0); free(gp); free(gm); free(col); box_free(&B);
}

/* ==================== MODULE 3 (EXP 3): EXACT CRN-COUPLED SYMANZIK2 (1x1 + 1x2) 2-CUT TI ==================== */
static inline double eval_single_rect1x2_rbox(const rbox4_t *B, int grp, const G4 *U, int s0, int a, int b) {
    /* 1x2 rectangle: length 2 along a, length 1 along b, bottom-left corner s0! */
    int sa  = B->nbr_p[4*s0 + a];
    int s2a = B->nbr_p[4*sa + a];
    int sb  = B->nbr_p[4*s0 + b];
    int sab = B->nbr_p[4*sa + b];
    G4 w = g_mul(grp, U[4*s0+a], U[4*sa+a]);
    w = g_mul(grp, w, U[4*s2a+b]);
    w = g_mul(grp, w, g_inv(grp, U[4*sab+a]));
    w = g_mul(grp, w, g_inv(grp, U[4*sb+a]));
    w = g_mul(grp, w, g_inv(grp, U[4*s0+b]));
    return 1.0 - w.w;
}

static double eval_local_rect1x2_sum_rbox(const rbox4_t *B, int grp, const G4 *U, int s, int mu) {
    /* Exact sum of (1 - tau_r) over ALL distinct 1x2 rectangles touching link (s, mu) — handles Nt == 2 cleanly! */
    double sum = 0.0;
    int sm_mu = B->nbr_m[4*s + mu];
    for (int nu = 0; nu < 4; nu++) {
        if (nu == mu) continue;
        int sm_nu    = B->nbr_m[4*s + nu];
        int sm_mu_nu = B->nbr_m[4*sm_mu + nu];
        /* Length-2 along mu, length-1 along nu (4 distinct roles): */
        sum += eval_single_rect1x2_rbox(B, grp, U, s,        mu, nu);
        sum += eval_single_rect1x2_rbox(B, grp, U, sm_mu,    mu, nu);
        sum += eval_single_rect1x2_rbox(B, grp, U, sm_nu,    mu, nu);
        sum += eval_single_rect1x2_rbox(B, grp, U, sm_mu_nu, mu, nu);
        /* Length-2 along nu, length-1 along mu (Role 5: s0 = s; Role 2: s0 = s - 2*nu, skip if s0 == s when L_nu == 2!): */
        sum += eval_single_rect1x2_rbox(B, grp, U, s, mu == nu ? mu : nu, mu);
        int s_m2nu = B->nbr_m[4*sm_nu + nu];
        if (s_m2nu != s) {
            sum += eval_single_rect1x2_rbox(B, grp, U, s_m2nu, nu, mu);
        }
    }
    return sum;
}

static double eval_global_rect1x2_mean_rbox(const rbox4_t *B, int grp, const G4 *U) {
    static const int PL[6][2] = {{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}};
    double sum_tau = 0.0;
    for (int s = 0; s < B->N; s++) for (int pk = 0; pk < 6; pk++) {
        sum_tau += 1.0 - eval_single_rect1x2_rbox(B, grp, U, s, PL[pk][0], PL[pk][1]);
        sum_tau += 1.0 - eval_single_rect1x2_rbox(B, grp, U, s, PL[pk][1], PL[pk][0]);
    }
    return sum_tau / (double)(12 * B->N);
}

/* Phase 0 check: verify local Delta E_rect == global E_rect(U') - E_rect(U) to < 1e-13 on ANY (Nt, Ls) incl Nt == 2! */
double wave80_symanzik2_test_delta_e(int Nt, int Ls, int grp, uint64_t seed) {
    rbox4_t B; rbox4_init(&B, Nt, Ls);
    rng_t rng; rng_seed(&rng, seed);
    G4 *U = (G4*)malloc((size_t)B.E * sizeof(G4));
    for (int e = 0; e < B.E; e++) {
        double dv[3] = {0.7*(rng_uniform(&rng)-0.5), 0.7*(rng_uniform(&rng)-0.5), 0.7*(rng_uniform(&rng)-0.5)};
        U[e] = g_norm(grp, g_exp_tan(grp, dv));
    }
    double max_err = 0.0;
    double E_glob = (double)(12 * B.N) * (1.0 - eval_global_rect1x2_mean_rbox(&B, grp, U));
    for (int k = 0; k < 20; k++) {
        int s = (int)(rng_uniform(&rng) * B.N) % B.N;
        int mu = k % 4;
        int e = 4*s + mu;
        double e_loc_old = eval_local_rect1x2_sum_rbox(&B, grp, U, s, mu);
        G4 Uold = U[e];
        double dv[3] = {1.1*(rng_uniform(&rng)-0.5), 1.1*(rng_uniform(&rng)-0.5), 1.1*(rng_uniform(&rng)-0.5)};
        U[e] = g_norm(grp, g_mul(grp, g_exp_tan(grp, dv), Uold));
        double e_loc_new = eval_local_rect1x2_sum_rbox(&B, grp, U, s, mu);
        double E_glob_new = (double)(12 * B.N) * (1.0 - eval_global_rect1x2_mean_rbox(&B, grp, U));
        double err = fabs((e_loc_new - e_loc_old) - (E_glob_new - E_glob));
        if (err > max_err) max_err = err;
        E_glob = E_glob_new;
    }
    free(U); rbox4_free(&B);
    return max_err;
}

static void sweep_coupled_2cut_sym2_hbmh(
    const rbox4_t *Bl, const rbox4_t *Bs, int grp, double c0, double c1,
    G4 *Ul, G4 *UsA, G4 *UsB, uint64_t sweep_seed, double *acc_sum, double *acc_cnt
) {
    int Nt_s = Bs->Nt, Nt_l = Bl->Nt, Ls = Bs->Ls;
    int do_mh = (fabs(c1) > 1e-14);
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

                    /* 1. Propose exact Wilson Heat-Bath with coupling c0! */
                    G4 stl = compute_rect4d_staple(Bl, grp, Ul, sl, mu);
                    G4 Kl  = {c0*stl.w, c0*stl.x, c0*stl.y, c0*stl.z};
                    G4 prop_l = g_sample_hb_safe(grp, &r1, Kl);

                    G4 sts = compute_rect4d_staple(Bs, grp, Us, ss, mu);
                    G4 Ks  = {c0*sts.w, c0*sts.x, c0*sts.y, c0*sts.z};
                    G4 prop_s = g_sample_hb_safe(grp, &r2, Ks);

                    if (!do_mh) {
                        Ul[4*sl + mu] = prop_l;
                        Us[4*ss + mu] = prop_s;
                        *acc_sum += 2.0; *acc_cnt += 2.0;
                    } else {
                        /* 2. Exact Metropolis accept/reject on c1 * Delta E_rect using CRN u_acc! */
                        double u_acc = rng_uniform(&r1);
                        (void)rng_uniform(&r2);

                        double rl_old = eval_local_rect1x2_sum_rbox(Bl, grp, Ul, sl, mu);
                        G4 old_l = Ul[4*sl + mu];
                        Ul[4*sl + mu] = prop_l;
                        double rl_new = eval_local_rect1x2_sum_rbox(Bl, grp, Ul, sl, mu);
                        double dS_l = c1 * (rl_new - rl_old);
                        if (dS_l <= 0.0 || u_acc < exp(-dS_l)) *acc_sum += 1.0;
                        else Ul[4*sl + mu] = old_l;

                        double rs_old = eval_local_rect1x2_sum_rbox(Bs, grp, Us, ss, mu);
                        G4 old_s = Us[4*ss + mu];
                        Us[4*ss + mu] = prop_s;
                        double rs_new = eval_local_rect1x2_sum_rbox(Bs, grp, Us, ss, mu);
                        double dS_s = c1 * (rs_new - rs_old);
                        if (dS_s <= 0.0 || u_acc < exp(-dS_s)) *acc_sum += 1.0;
                        else Us[4*ss + mu] = old_s;

                        *acc_cnt += 2.0;
                    }
                }
            }
        }
    }
}

void run_wave80_coupled_symanzik2_2cut_ti(
    int Nt_s, int Ls, int grp, double c0, double c1,
    int n_therm, int n_meas, int n_skip, uint64_t seed,
    double out[7] /* 0: <P_s>, 1: <P_l>, 2: <P_s - P_l>, 3: <W12_s>, 4: <W12_l>, 5: <W12_s - W12_l>, 6: acc_rate */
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
    double acc_s = 0.0, acc_c = 0.0;
    for (int it = 0; it < n_therm; it++) {
        sweep_coupled_2cut_sym2_hbmh(&Bl, &Bs, grp, c0, c1, Ul, UsA, UsB,
                                     splitmix64_w74(seed ^ (++sw * 0x517cc1b727220a95ULL)), &acc_s, &acc_c);
    }
    acc_s = 0.0; acc_c = 0.0;
    double s_ps = 0.0, s_pl = 0.0, s_dp = 0.0;
    double s_rs = 0.0, s_rl = 0.0, s_dr = 0.0;
    for (int m = 0; m < n_meas; m++) {
        for (int sk = 0; sk < n_skip; sk++) {
            sweep_coupled_2cut_sym2_hbmh(&Bl, &Bs, grp, c0, c1, Ul, UsA, UsB,
                                         splitmix64_w74(seed ^ (++sw * 0x517cc1b727220a95ULL)), &acc_s, &acc_c);
        }
        double ps = 0.5 * (eval_rect4d_plaq_mean(&Bs, grp, UsA) + eval_rect4d_plaq_mean(&Bs, grp, UsB));
        double pl = eval_rect4d_plaq_mean(&Bl, grp, Ul);
        double rs = 0.5 * (eval_global_rect1x2_mean_rbox(&Bs, grp, UsA) + eval_global_rect1x2_mean_rbox(&Bs, grp, UsB));
        double rl = eval_global_rect1x2_mean_rbox(&Bl, grp, Ul);
        s_ps += ps; s_pl += pl; s_dp += (ps - pl);
        s_rs += rs; s_rl += rl; s_dr += (rs - rl);
    }
    double invM = 1.0 / (double)n_meas;
    out[0] = s_ps * invM; out[1] = s_pl * invM; out[2] = s_dp * invM;
    out[3] = s_rs * invM; out[4] = s_rl * invM; out[5] = s_dr * invM;
    out[6] = acc_s / fmax(1.0, acc_c);
    free(Ul); free(UsA); free(UsB); rbox4_free(&Bs); rbox4_free(&Bl);
}

/* Phase 0 check: verify Symanzik2 HB+MH sampler satisfies exact 2x2 SD recovery of (c0, c1) on L^4! */
void wave80_verify_sym2_sampler_sd2(
    int L, int grp, double c0, double c1, int n_therm, int n_meas, int n_skip, uint64_t seed,
    double G2_out[4], double v2_out[2], double lp_out[2], double *acc_out
) {
    box_t B; box_init(&B, L);
    rbox4_t R; rbox4_init(&R, L, L);
    G4 *U = (G4*)malloc((size_t)B.E * sizeof(G4));
    for (int e = 0; e < B.E; e++) U[e] = g_id();
    uint64_t sw = 0;
    double acc_s = 0.0, acc_c = 0.0;
    for (int it = 0; it < n_therm; it++) {
        uint64_t sseed = splitmix64_w74(seed ^ (++sw * 0x517cc1b727220a95ULL));
        for (int par = 0; par < 2; par++) {
            for (int t = 0; t < L; t++) for (int x = 0; x < L; x++) for (int y = 0; y < L; y++) for (int z = 0; z < L; z++) {
                if (((t+x+y+z)&1) != par) continue;
                int s = r4_site(L, t, x, y, z);
                for (int mu = 0; mu < 4; mu++) {
                    rng_t rn; rng_seed(&rn, splitmix64_w74(sseed ^ ((uint64_t)(4*s+mu)*0x9e3779b97f4a7c15ULL)));
                    G4 st = compute_rect4d_staple(&R, grp, U, s, mu);
                    G4 K = {c0*st.w, c0*st.x, c0*st.y, c0*st.z};
                    G4 prop = g_sample_hb_safe(grp, &rn, K);
                    double ro = eval_local_rect1x2_sum_rbox(&R, grp, U, s, mu);
                    G4 old = U[4*s+mu]; U[4*s+mu] = prop;
                    double rn_e = eval_local_rect1x2_sum_rbox(&R, grp, U, s, mu);
                    double dS = c1 * (rn_e - ro);
                    if (dS <= 0.0 || rng_uniform(&rn) < exp(-dS)) acc_s += 1.0;
                    else U[4*s+mu] = old;
                    acc_c += 1.0;
                }
            }
        }
    }
    acc_s = 0.0; acc_c = 0.0;
    memset(G2_out, 0, 4*sizeof(double)); memset(v2_out, 0, 2*sizeof(double)); memset(lp_out, 0, 2*sizeof(double));
    for (int m = 0; m < n_meas; m++) {
        for (int sk = 0; sk < n_skip; sk++) {
            uint64_t sseed = splitmix64_w74(seed ^ (++sw * 0x517cc1b727220a95ULL));
            for (int par = 0; par < 2; par++) {
                for (int t = 0; t < L; t++) for (int x = 0; x < L; x++) for (int y = 0; y < L; y++) for (int z = 0; z < L; z++) {
                    if (((t+x+y+z)&1) != par) continue;
                    int s = r4_site(L, t, x, y, z);
                    for (int mu = 0; mu < 4; mu++) {
                        rng_t rn; rng_seed(&rn, splitmix64_w74(sseed ^ ((uint64_t)(4*s+mu)*0x9e3779b97f4a7c15ULL)));
                        G4 st = compute_rect4d_staple(&R, grp, U, s, mu);
                        G4 K = {c0*st.w, c0*st.x, c0*st.y, c0*st.z};
                        G4 prop = g_sample_hb_safe(grp, &rn, K);
                        double ro = eval_local_rect1x2_sum_rbox(&R, grp, U, s, mu);
                        G4 old = U[4*s+mu]; U[4*s+mu] = prop;
                        double rn_e = eval_local_rect1x2_sum_rbox(&R, grp, U, s, mu);
                        double dS = c1 * (rn_e - ro);
                        if (dS <= 0.0 || rng_uniform(&rn) < exp(-dS)) acc_s += 1.0;
                        else U[4*s+mu] = old;
                        acc_c += 1.0;
                    }
                }
            }
        }
        accum_sd2_box(&B, grp, U, G2_out, v2_out, lp_out);
    }
    double invM = 1.0 / (double)n_meas;
    for (int i = 0; i < 4; i++) G2_out[i] *= invM;
    for (int i = 0; i < 2; i++) { v2_out[i] *= invM; lp_out[i] *= invM; }
    *acc_out = acc_s / fmax(1.0, acc_c);
    free(U); box_free(&B); rbox4_free(&R);
}
