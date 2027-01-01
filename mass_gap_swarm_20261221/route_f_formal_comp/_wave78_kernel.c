/*
 * _wave78_kernel.c
 * ================
 * Wave 78 Unified C Kernel (Route F — Agent 6):
 *   1. Module 1 (EXP 1 — OpenAI `#322` Thermodynamic Pressure Density b(u; P)):
 *      Reuses Phase-0-verified CRN-coupled `run_wave74_coupled_2cut_ti(u, P, grp, b, ...)`!
 *   2. Module 2 (EXP 2 — Step-2 `16^4 -> 8^4 -> 4^4` RG-Stability of `xi_gf = 8.0` Equilibrium BE Convexity):
 *      - `wave78_sample_step2_uv_allgrp`: Thermalizes 16^4 at bare Wilson b_0, blocks Step 1 (16^4->8^4)
 *        via `SYM79_ISO4D + REGPOLAR(0.05)` to V1, blocks Step 2 (8^4->4^4) to V2, returns (V1, V2)!
 *   3. Module 3 (EXP 3 — Route C `MH3X` Exact Zero-KL Checkerboard 1-Link Decimation W_eff(H_6) = Z_1(b|H_6|)):
 *      - `run_wave78_checkerboard_H6`: On 8^4, measures exact 6-staple norm |H_6| distribution (min, p05,
 *        mean, max, Var(|H_6|), P(|H_6|<1), P(|H_6|<2)), exact 3 planar 1x2 rectangles & 12 orthogonal L-bents,
 *        exact algebraic identity E[|H_6|^2] == 6 + 6*E[rect] + 24*E[Lbent], and exact log Z_1(b|H_6|)!
 *   4. Module 4 (EXP 4 — Route A `MH1AJ` Coupled 1x2 & 2x2 Spatial-Plaquette Correlator Decay on 8x8^3):
 *      - `run_wave78_coupled_1x2_2x2_corr`: Strictly single-timeslice spatial 1x1, bare 1x2, bare 2x2,
 *        1-step-APE 1x2, and 1-step-APE 2x2 zero-momentum connected temporal correlators C(dt) for dt=0..4!
 *
 * Strictly inside: /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp/
 * Compile:
 *   cc -O3 -march=native -shared -fPIC -Wall -Wextra -Werror \
 *      -o _wave78_kernel.so _wave78_kernel.c -lm
 */

#include "_wave77_kernel.c"

/* ==================== MODULE 2 (EXP 2): STEP-2 `16^4 -> 8^4 -> 4^4` (V1, V2) SAMPLER ==================== */
void wave78_sample_step2_uv_allgrp(
    int grp, double b0, double kp1, double kp2, double eta,
    int n_therm, int n_snap, int n_skip, uint64_t seed,
    double *V1_out, double *V2_out,
    double *diag_out /* [n_snap, 6]: <P_U0>, <P_V1>, <P_V2>, min_M1, min_M2, pdef_V1_pi2 */
) {
    box_t B0, B1, B2;
    box_init(&B0, 16); box_init(&B1, 8); box_init(&B2, 4);
    rng_t rng; rng_seed(&rng, seed);
    G4 *U0 = (G4*)malloc((size_t)B0.E * sizeof(G4));
    G4 *V1 = (G4*)malloc((size_t)B1.E * sizeof(G4));
    G4 *V2 = (G4*)malloc((size_t)B2.E * sizeof(G4));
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
        double mm1 = 1.0, mm2 = 1.0;
        block_sym79_iso4d_regpolar_pin(&B0, &B1, grp, kp1, eta, U0, V1, &rng, &mm1, NULL);
        block_sym79_iso4d_regpolar_pin(&B1, &B2, grp, kp2, eta, V1, V2, &rng, &mm2, NULL);

        double d0[4], d1[4], d2[4];
        measure_basic_4d(&B0, grp, U0, d0);
        measure_basic_4d(&B1, grp, V1, d1);
        measure_basic_4d(&B2, grp, V2, d2);

        double *v1d = V1_out + (size_t)k * (size_t)(4 * B1.E);
        for (int e = 0; e < B1.E; e++) { v1d[4*e]=V1[e].w; v1d[4*e+1]=V1[e].x; v1d[4*e+2]=V1[e].y; v1d[4*e+3]=V1[e].z; }
        double *v2d = V2_out + (size_t)k * (size_t)(4 * B2.E);
        for (int e = 0; e < B2.E; e++) { v2d[4*e]=V2[e].w; v2d[4*e+1]=V2[e].x; v2d[4*e+2]=V2[e].y; v2d[4*e+3]=V2[e].z; }

        diag_out[6*k + 0] = 0.5*(d0[0]+d0[1]);
        diag_out[6*k + 1] = 0.5*(d1[0]+d1[1]);
        diag_out[6*k + 2] = 0.5*(d2[0]+d2[1]);
        diag_out[6*k + 3] = mm1;
        diag_out[6*k + 4] = mm2;
        diag_out[6*k + 5] = measure_pi2_defect_rate(&B1, grp, V1);
    }
    free(U0); free(V1); free(V2);
    box_free(&B0); box_free(&B1); box_free(&B2);
}

/* ==================== MODULE 3 (EXP 3): `MH3X` CHECKERBOARD 1-LINK DECIMATION |H_6| ==================== */
/* Exact log Z_1(x) = log(2 I_1(x)/x) for SU(2), log(I_0(x)) for U(1), log((I_0(x+)+I_0(x-))/2) for O(2)! */
static double log_bessel_I0_safe(double x) {
    if (x < 0.0) x = -x;
    if (x < 1e-12) return 0.25 * x * x;
    /* Exact log(I_0(x)) = x + log(e^{-x} I_0(x)) using stable series / Abramowitz-Stegun asymptotic */
    if (x < 18.0) {
        double sum = 1.0, term = 1.0, x2_4 = 0.25 * x * x;
        for (int k = 1; k <= 50; k++) {
            term *= x2_4 / ((double)k * (double)k);
            sum += term;
            if (term < 1e-16 * sum) break;
        }
        return log(sum);
    }
    double inv = 1.0 / (8.0 * x);
    double asym = 1.0 + inv * (1.0 + inv * (4.5 + inv * (37.5 + inv * (459.375 + inv * 7441.875))));
    return x - 0.5 * log(2.0 * M_PI * x) + log(asym);
}

static double log_Z1_su2_safe(double x) {
    if (x < 0.0) x = -x;
    if (x < 1e-10) return (x * x) / 8.0;
    if (x < 18.0) {
        /* 2 I_1(x)/x = sum_{k>=0} (x/2)^{2k} / (k! (k+1)!) */
        double sum = 1.0, term = 1.0, x2_4 = 0.25 * x * x;
        for (int k = 1; k <= 50; k++) {
            term *= x2_4 / ((double)k * (double)(k + 1));
            sum += term;
            if (term < 1e-16 * sum) break;
        }
        return log(sum);
    }
    double inv = 1.0 / (8.0 * x);
    double asym = 1.0 + inv * (-3.0 + inv * (-7.5 + inv * (-52.5 + inv * (-590.625))));
    return x + log(2.0) - log(x) - 0.5 * log(2.0 * M_PI * x) + log(asym);
}

/*
 * Measures exact 6-staple checkerboard decimation statistics on L^4 (all E = 4*L^4 links):
 *   out_stats[14]:
 *     0: min(|H_6|), 1: max(|H_6|), 2: E[|H_6|], 3: E[|H_6|^2], 4: Var(|H_6|),
 *     5: P(|H_6| < 1.0), 6: P(|H_6| < 2.0),
 *     7: E[rect_{1x2}] (3 opposite pairs), 8: E[L_bent] (12 orthogonal pairs),
 *     9: max_abs_identity_err (| |H_6|^2 - (6 + 6*rect_avg + 24*lbent_avg) |),
 *     10: E[log Z_1(b H_6)], 11: Var(log Z_1(b H_6)),
 *     12: E[max(r_+, r_-)] (for O(2) equals max branch norm; for SU2/U1 equals E[|H_6|]),
 *     13: <P_{1x1}>
 *   hist_out[600]: fine histogram of |H_6| in [0.0, 6.0] (bin width 0.01) for exact 5th percentile!
 */
void run_wave78_checkerboard_H6(
    int L, int grp, double b,
    int n_therm, int n_meas, int n_skip, uint64_t seed,
    double out_stats[14], double hist_out[600]
) {
    box_t B; box_init(&B, L);
    G4 *U = (G4*)malloc((size_t)B.E * sizeof(G4));
    for (int e = 0; e < B.E; e++) U[e] = g_id();
    rng_t rng; rng_seed(&rng, seed);

    for (int t = 0; t < n_therm; t++) {
        sweep_wilson_hb(&B, grp, b, U, &rng, 0);
        if (grp < 2) { sweep_wilson_hb(&B, grp, b, U, &rng, 1); sweep_wilson_hb(&B, grp, b, U, &rng, 1); }
    }

    double h_min = 1e9, h_max = -1.0;
    double s_h = 0.0, s_h2 = 0.0, s_rmax = 0.0;
    double s_rect = 0.0, s_lbent = 0.0, max_id_err = 0.0;
    double s_lz = 0.0, s_lz2 = 0.0, s_p = 0.0;
    long n_lt1 = 0, n_lt2 = 0, n_tot = 0;
    memset(hist_out, 0, 600 * sizeof(double));

    for (int m = 0; m < n_meas; m++) {
        for (int sk = 0; sk < n_skip; sk++) {
            sweep_wilson_hb(&B, grp, b, U, &rng, 0);
            if (grp < 2) { sweep_wilson_hb(&B, grp, b, U, &rng, 1); sweep_wilson_hb(&B, grp, b, U, &rng, 1); }
        }
        double d_b[4];
        measure_basic_4d(&B, grp, U, d_b);
        s_p += 0.5 * (d_b[0] + d_b[1]);

        for (int s = 0; s < B.N; s++) {
            for (int mu = 0; mu < 4; mu++) {
                int spm = B.nbr_p[4*s + mu];
                G4 st[6];
                int dir_idx[6]; /* 0,1,2 for the 3 transverse nu != mu */
                int k = 0;
                for (int nu = 0; nu < 4; nu++) {
                    if (nu == mu) continue;
                    int spn = B.nbr_p[4*s + nu], smn = B.nbr_m[4*s + nu], smn_pm = B.nbr_p[4*smn + mu];
                    /* Forward & backward staples S_a such that tau(U^dag S_a) == tau(P_a)! */
                    st[k]   = g_mul(grp, g_mul(grp, U[4*s+nu], U[4*spn+mu]), g_inv(grp, U[4*spm+nu]));
                    dir_idx[k] = k / 2;
                    st[k+1] = g_mul(grp, g_mul(grp, g_inv(grp, U[4*smn+nu]), U[4*smn+mu]), U[4*smn_pm+nu]);
                    dir_idx[k+1] = k / 2;
                    k += 2;
                }
                G4 H = {0.0, 0.0, 0.0, 0.0};
                for (int a = 0; a < 6; a++) { H.w += st[a].w; H.x += st[a].x; H.y += st[a].y; H.z += st[a].z; }
                double h2 = H.w*H.w + H.x*H.x + H.y*H.y + H.z*H.z;
                double h  = sqrt(fmax(0.0, h2));
                if (h < h_min) h_min = h;
                if (h > h_max) h_max = h;
                s_h += h; s_h2 += h2;
                if (h < 1.0) n_lt1++;
                if (h < 2.0) n_lt2++;
                int bi = (int)(h * 100.0);
                if (bi < 0) bi = 0;
                if (bi >= 600) bi = 599;
                hist_out[bi] += 1.0;

                /* Exact decomposition into 3 planar 1x2 rectangles & 12 orthogonal L-bents! */
                double r_sum = 0.0, l_sum = 0.0;
                for (int a = 0; a < 6; a++) {
                    for (int c = a + 1; c < 6; c++) {
                        /* Inner product Re(S_a^dag S_c) = st[a].w*st[c].w + ... = tau(S_a^dag S_c) for ALL 3 groups! */
                        double ip = st[a].w*st[c].w + st[a].x*st[c].x + st[a].y*st[c].y + st[a].z*st[c].z;
                        if (dir_idx[a] == dir_idx[c]) r_sum += ip;
                        else                          l_sum += ip;
                    }
                }
                double r_avg = r_sum / 3.0, l_avg = l_sum / 12.0;
                s_rect += r_avg; s_lbent += l_avg;
                double id_err = fabs(h2 - (6.0 + 2.0 * (r_sum + l_sum)));
                if (id_err > max_id_err) max_id_err = id_err;

                /* Exact log Z_1(b H_6)! */
                double lz = 0.0, rmax = h;
                if (grp == 0) {
                    lz = log_Z1_su2_safe(b * h);
                } else if (grp == 1) {
                    lz = log_bessel_I0_safe(b * h);
                } else {
                    double rp = hypot(H.w, H.x), rm = hypot(H.y, H.z);
                    rmax = (rp > rm) ? rp : rm;
                    double lp = log_bessel_I0_safe(b * rp);
                    double lm = log_bessel_I0_safe(b * rm);
                    double lmx = (lp > lm) ? lp : lm;
                    lz = lmx + log(0.5 * (exp(lp - lmx) + exp(lm - lmx)));
                }
                s_lz += lz; s_lz2 += lz * lz; s_rmax += rmax;
                n_tot++;
            }
        }
    }
    double invN = 1.0 / (double)n_tot;
    double mh = s_h * invN, mh2 = s_h2 * invN, mlz = s_lz * invN;
    out_stats[0]  = h_min;
    out_stats[1]  = h_max;
    out_stats[2]  = mh;
    out_stats[3]  = mh2;
    out_stats[4]  = fmax(0.0, mh2 - mh * mh);
    out_stats[5]  = (double)n_lt1 * invN;
    out_stats[6]  = (double)n_lt2 * invN;
    out_stats[7]  = s_rect * invN;
    out_stats[8]  = s_lbent * invN;
    out_stats[9]  = max_id_err;
    out_stats[10] = mlz;
    out_stats[11] = fmax(0.0, s_lz2 * invN - mlz * mlz);
    out_stats[12] = s_rmax * invN;
    out_stats[13] = s_p / (double)n_meas;
    for (int i = 0; i < 600; i++) hist_out[i] *= invN;
    free(U); box_free(&B);
}

/* ==================== MODULE 4 (EXP 4): `MH1AJ` COUPLED 1x2 & 2x2 SPATIAL CORRELATOR ==================== */
static void eval_3d_slice_1x1_1x2_2x2(int Ls, int grp, const G4 *Us, double res3[3]) {
    static const int PL3[3][2] = {{0,1},{0,2},{1,2}};
    double s11 = 0.0, s12 = 0.0, s22 = 0.0;
    for (int x = 0; x < Ls; x++) for (int y = 0; y < Ls; y++) for (int z = 0; z < Ls; z++) {
        int s = (x*Ls + y)*Ls + z;
        int c[3] = {x, y, z};
        for (int pk = 0; pk < 3; pk++) {
            int i = PL3[pk][0], j = PL3[pk][1];
            int ci[3]  = {c[0], c[1], c[2]}; ci[i] = (ci[i] + 1) % Ls;
            int c2i[3] = {c[0], c[1], c[2]}; c2i[i] = (c2i[i] + 2) % Ls;
            int cj[3]  = {c[0], c[1], c[2]}; cj[j] = (cj[j] + 1) % Ls;
            int c2j[3] = {c[0], c[1], c[2]}; c2j[j] = (c2j[j] + 2) % Ls;
            int cij[3]  = {ci[0], ci[1], ci[2]};   cij[j]  = (cij[j] + 1) % Ls;
            int c2ij[3] = {c2i[0], c2i[1], c2i[2]}; c2ij[j] = (c2ij[j] + 1) % Ls;
            int ci2j[3] = {ci[0], ci[1], ci[2]};   ci2j[j] = (ci2j[j] + 2) % Ls;

            int si   = (ci[0]*Ls   + ci[1])*Ls   + ci[2];
            int s2i  = (c2i[0]*Ls  + c2i[1])*Ls  + c2i[2];
            int sj   = (cj[0]*Ls   + cj[1])*Ls   + cj[2];
            int s2j  = (c2j[0]*Ls  + c2j[1])*Ls  + c2j[2];
            int sij  = (cij[0]*Ls  + cij[1])*Ls  + cij[2];
            int s2ij = (c2ij[0]*Ls + c2ij[1])*Ls + c2ij[2];
            int si2j = (ci2j[0]*Ls + ci2j[1])*Ls + ci2j[2];

            /* 1x1 plaquette */
            G4 p11 = g_mul(grp, g_mul(grp, Us[3*s+i], Us[3*si+j]),
                                g_mul(grp, g_inv(grp, Us[3*sj+i]), g_inv(grp, Us[3*s+j])));
            s11 += p11.w;

            /* 1x2 rectangle along (2 along i, 1 along j) */
            G4 bot2i = g_mul(grp, Us[3*s+i], Us[3*si+i]);
            G4 top2i = g_mul(grp, Us[3*sj+i], Us[3*sij+i]);
            G4 r21 = g_mul(grp, g_mul(grp, bot2i, Us[3*s2i+j]),
                                g_mul(grp, g_inv(grp, top2i), g_inv(grp, Us[3*s+j])));
            /* 1x2 rectangle along (1 along i, 2 along j) */
            G4 rgt2j = g_mul(grp, Us[3*si+j], Us[3*sij+j]);
            G4 lft2j = g_mul(grp, Us[3*s+j],  Us[3*sj+j]);
            G4 r12 = g_mul(grp, g_mul(grp, Us[3*s+i], rgt2j),
                                g_mul(grp, g_inv(grp, Us[3*s2j+i]), g_inv(grp, lft2j)));
            s12 += 0.5 * (r21.w + r12.w);

            /* 2x2 square */
            G4 rgt22 = g_mul(grp, Us[3*s2i+j], Us[3*s2ij+j]);
            G4 top22 = g_mul(grp, Us[3*s2j+i], Us[3*si2j+i]);
            G4 p22 = g_mul(grp, g_mul(grp, bot2i, rgt22),
                                g_mul(grp, g_inv(grp, top22), g_inv(grp, lft2j)));
            s22 += p22.w;
        }
    }
    double inv = 1.0 / (double)(3 * Ls * Ls * Ls);
    res3[0] = s11 * inv;
    res3[1] = s12 * inv;
    res3[2] = s22 * inv;
}

/*
 * Measures 5 strictly single-timeslice spatial loop channels on Lt x Ls^3:
 *   ch 0: bare 1x1, ch 1: bare 1x2, ch 2: bare 2x2, ch 3: 1-step-APE 1x2, ch 4: 1-step-APE 2x2!
 *   out_mean[5], out_corr[5 * (max_dt + 1)]
 */
void run_wave78_coupled_1x2_2x2_corr(
    int Lt, int Ls, int grp, double b,
    int n_therm, int n_meas, int n_skip, int max_dt, uint64_t seed,
    double out_mean[5], double *out_corr
) {
    rbox4_t B; rbox4_init(&B, Lt, Ls);
    G4 *U = (G4*)malloc((size_t)B.E * sizeof(G4));
    for (int e = 0; e < B.E; e++) U[e] = g_id();
    rng_t rng; rng_seed(&rng, seed);

    int Vs = Ls * Ls * Ls;
    G4 *Us0 = (G4*)malloc((size_t)(3 * Vs) * sizeof(G4));
    G4 *Us1 = (G4*)malloc((size_t)(3 * Vs) * sizeof(G4));
    double *O_ts = (double*)malloc((size_t)(5 * Lt) * sizeof(double));
    double sm[5] = {0, 0, 0, 0, 0};
    double *sc = (double*)calloc((size_t)(5 * (max_dt + 1)), sizeof(double));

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
                double rb[3], ra[3];
                eval_3d_slice_1x1_1x2_2x2(Ls, grp, Us0, rb);
                ape_smear_3d_slice(Ls, grp, 0.5, Us0, Us1);
                eval_3d_slice_1x1_1x2_2x2(Ls, grp, Us1, ra);
                O_ts[0*Lt + t] = rb[0];
                O_ts[1*Lt + t] = rb[1];
                O_ts[2*Lt + t] = rb[2];
                O_ts[3*Lt + t] = ra[1];
                O_ts[4*Lt + t] = ra[2];
            }
            for (int ch = 0; ch < 5; ch++) {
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
    for (int ch = 0; ch < 5; ch++) {
        out_mean[ch] = sm[ch] * invM;
        for (int dt = 0; dt <= max_dt; dt++) out_corr[ch*(max_dt + 1) + dt] = sc[ch*(max_dt + 1) + dt] * invM;
    }
    free(U); free(Us0); free(Us1); free(O_ts); free(sc); rbox4_free(&B);
}
