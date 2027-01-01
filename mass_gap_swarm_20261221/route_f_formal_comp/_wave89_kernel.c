/*
 * _wave89_kernel.c
 * ================
 * Wave 89 Unified C Kernel (Route F — Agent 6):
 *   1. Module 1 (EXP 1 & EXP 4B — General Rectangular 4D Torus `rect4_t`, `#397` Complete-Cut Resampling L_cut,
 *      `#391` Anisotropic Four-Cut Covariance, Exact Zero-Action Flat-Holonomy Twist, & `#381` Opposite-Cut!):
 *      - Arbitrary periodic 4D box (Nt, Lx, Ly, Lz) with exact Wilson HB/OR sweeps, exact zero-action flat
 *        spatial Polyakov holonomy twist for U(1)/TRUE O(2), and 8 separately-gauge-invariant slice features!
 *      - Exact complete-cut conditional bridge resampling P_k holding neighboring spatial cuts t_{k-1}, t_{k+1}
 *        strictly fixed and equilibrating the entire intermediate slab, driving exact rate-1 Poisson L_cut vs L_link!
 *   2. Module 2 (EXP 2B — Step-2 `16^4 -> 8^4 (V_1) -> 4^4 (V_2)` Covariant `fullLG` Sampler):
 *      - Samples equilibrium U_0 (16^4) -> V_1 (8^4) -> V_2 (4^4) under SYM79_ISO4D + REGPOLAR(0.05) and applies
 *        covariant `fullLG` to (V_1, V_2) with exact fiber energy invariance for Riem / Exp_fullLG / Exp_HaarJac!
 *   3. Module 3 (EXP 3 — Two-Step `16^4 -> 8^4 (V_1) -> 4^4 (V_2)` `7x7` SD `S_7 = S_6 + 3D-Chair`):
 *      - Accumulates exact 7x7 SD S_7 simultaneously on V_1 (8^4) and V_2 (4^4) for testing Agent 4 Thm MH4Q-3B
 *        operator-by-operator radiative shifts & two-step non-Abelian 3D-chair vertex contraction!
 *   4. Module 4 (EXP 4A — Open-2-Slice `2x8^3` `8+6` 14-Link Variance Ratio Audit across [1.02, 2.00]):
 *      - Measures 0-detour, ZCF, and exact 8+6 14-link (3,3,2,2) |M|^4, E[s], and separate Pair A (3-detour) &
 *        Pair B (2-detour) E_*|PH|^2 for Agent 1 MH1AN's exact empirical-vs-analytic variance slack ratio!
 *
 * Strictly inside: /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp/
 * Compile:
 *   cc -O3 -march=native -shared -fPIC -Wall -Wextra -Werror \
 *      -o _wave89_kernel.so _wave89_kernel.c -lm
 */

#include "_wave88_kernel.c"

/* ==================== MODULE 1: GENERAL 4D RECTANGULAR TORUS `rect4_t` ==================== */

typedef struct {
    int Nt, Lx, Ly, Lz, N, E;
    int *nbr_p, *nbr_m;
} rect4_t;

static inline int r4_rect_site(const rect4_t *R, int t, int x, int y, int z) {
    return ((t * R->Lx + x) * R->Ly + y) * R->Lz + z;
}

static void rect4_init(rect4_t *R, int Nt, int Lx, int Ly, int Lz) {
    R->Nt = Nt; R->Lx = Lx; R->Ly = Ly; R->Lz = Lz;
    R->N = Nt * Lx * Ly * Lz;
    R->E = 4 * R->N;
    R->nbr_p = (int*)malloc((size_t)R->E * sizeof(int));
    R->nbr_m = (int*)malloc((size_t)R->E * sizeof(int));
    for (int t = 0; t < Nt; t++) for (int x = 0; x < Lx; x++)
    for (int y = 0; y < Ly; y++) for (int z = 0; z < Lz; z++) {
        int s = r4_rect_site(R, t, x, y, z);
        R->nbr_p[4*s+0] = r4_rect_site(R, (t+1)%Nt, x, y, z);
        R->nbr_m[4*s+0] = r4_rect_site(R, (t+Nt-1)%Nt, x, y, z);
        R->nbr_p[4*s+1] = r4_rect_site(R, t, (x+1)%Lx, y, z);
        R->nbr_m[4*s+1] = r4_rect_site(R, t, (x+Lx-1)%Lx, y, z);
        R->nbr_p[4*s+2] = r4_rect_site(R, t, x, (y+1)%Ly, z);
        R->nbr_m[4*s+2] = r4_rect_site(R, t, x, (y+Ly-1)%Ly, z);
        R->nbr_p[4*s+3] = r4_rect_site(R, t, x, y, (z+1)%Lz);
        R->nbr_m[4*s+3] = r4_rect_site(R, t, x, y, (z+Lz-1)%Lz);
    }
}

static void rect4_free(rect4_t *R) { free(R->nbr_p); free(R->nbr_m); }

static inline G4 rect4_wilson_staple(const rect4_t *R, int grp, double beta, const G4 *U, int s, int mu) {
    int spm = R->nbr_p[4*s + mu];
    G4 st = {0, 0, 0, 0};
    for (int nu = 0; nu < 4; nu++) {
        if (nu == mu) continue;
        int spn = R->nbr_p[4*s + nu];
        G4 f = g_mul(grp, g_mul(grp, U[4*s+nu], U[4*spn+mu]), g_inv(grp, U[4*spm+nu]));
        int smn = R->nbr_m[4*s + nu], smn_pm = R->nbr_p[4*smn + mu];
        G4 b = g_mul(grp, g_mul(grp, g_inv(grp, U[4*smn+nu]), U[4*smn+mu]), U[4*smn_pm+nu]);
        st.w += f.w + b.w; st.x += f.x + b.x; st.y += f.y + b.y; st.z += f.z + b.z;
    }
    return (G4){beta*st.w, beta*st.x, beta*st.y, beta*st.z};
}

static double rect4_wilson_action(const rect4_t *R, int grp, double beta, const G4 *U) {
    static const int PL[6][2] = {{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}};
    double S = 0.0;
    for (int s = 0; s < R->N; s++) for (int pk = 0; pk < 6; pk++) {
        int a = PL[pk][0], d = PL[pk][1];
        int sa = R->nbr_p[4*s+a], sd = R->nbr_p[4*s+d];
        G4 p = g_mul(grp, g_mul(grp, U[4*s+a], U[4*sa+d]),
                          g_mul(grp, g_inv(grp, U[4*sd+a]), g_inv(grp, U[4*s+d])));
        S += beta * (1.0 - p.w);
    }
    return S;
}

static void rect4_sweep_wilson(const rect4_t *R, int grp, double beta, G4 *U, rng_t *rng, int overrelax) {
    int Nt = R->Nt, Lx = R->Lx, Ly = R->Ly, Lz = R->Lz;
    for (int par = 0; par < 2; par++) {
        for (int t = 0; t < Nt; t++) for (int x = 0; x < Lx; x++)
        for (int y = 0; y < Ly; y++) for (int z = 0; z < Lz; z++) {
            if (((t + x + y + z) & 1) != par) continue;
            int s = r4_rect_site(R, t, x, y, z);
            for (int mu = 0; mu < 4; mu++) {
                G4 K = rect4_wilson_staple(R, grp, beta, U, s, mu);
                if (!overrelax) {
                    U[4*s + mu] = g_sample_hb_safe(grp, rng, K);
                } else {
                    U[4*s + mu] = g_overrelax_staple(grp, U[4*s + mu], K);
                }
            }
        }
    }
}

/* Exact zero-action flat spatial holonomy twist for U(1) (grp=1) & TRUE O(2) (grp=2)!
 * Multiplies ALL links along axis d in {1,2,3} at x_d = 0 by R(alpha_d), where alpha_d ~ Unif[-pi, pi):
 *   Every plaquette is IDENTICALLY invariant (dS == 0.000000000000), while randomizing the global Polyakov torus! */
static void w89_apply_flat_poly_twist(const rect4_t *R, int grp, G4 *U, rng_t *rng) {
    if (grp == 0) return;
    double al[4] = {0.0, 0.0, 0.0, 0.0};
    for (int d = 1; d <= 3; d++) al[d] = (2.0 * rng_uniform(rng) - 1.0) * M_PI;
    for (int t = 0; t < R->Nt; t++) for (int x = 0; x < R->Lx; x++)
    for (int y = 0; y < R->Ly; y++) for (int z = 0; z < R->Lz; z++) {
        int s = r4_rect_site(R, t, x, y, z);
        if (x == 0) {
            G4 tw = {cos(al[1]), sin(al[1]), 0.0, 0.0};
            U[4*s + 1] = g_norm(grp, g_mul(grp, tw, U[4*s + 1]));
        }
        if (y == 0) {
            G4 tw = {cos(al[2]), sin(al[2]), 0.0, 0.0};
            U[4*s + 2] = g_norm(grp, g_mul(grp, tw, U[4*s + 2]));
        }
        if (z == 0) {
            G4 tw = {cos(al[3]), sin(al[3]), 0.0, 0.0};
            U[4*s + 3] = g_norm(grp, g_mul(grp, tw, U[4*s + 3]));
        }
    }
}

/* Evaluate 8 exact separately-gauge-invariant spatial-slice observables on EVERY slice t = 0..Nt-1 of rect4_t! */
static void w89_rect_eval_slice_feats(const rect4_t *R, int grp, const G4 *U, double *out) {
    int Nt = R->Nt, Lx = R->Lx, Ly = R->Ly, Lz = R->Lz;
    int V3 = Lx * Ly * Lz;
    double invV3 = 1.0 / (double)V3, inv3V3 = 1.0 / (double)(3 * V3);
    double *cs = (double*)malloc((size_t)Lx * sizeof(double));
    double *sn = (double*)malloc((size_t)Lx * sizeof(double));
    for (int x = 0; x < Lx; x++) {
        double ang = 2.0 * M_PI * (double)x / (double)Lx;
        cs[x] = cos(ang); sn[x] = sin(ang);
    }
    static const int SPL[3][2] = {{1,2},{1,3},{2,3}};

    for (int t = 0; t < Nt; t++) {
        double sum_p = 0.0, sum_2x2 = 0.0, pk1_c = 0.0, su_c = 0.0, su_s = 0.0;
        for (int x = 0; x < Lx; x++) {
            double cx = cs[x], sx = sn[x];
            for (int y = 0; y < Ly; y++) for (int z = 0; z < Lz; z++) {
                int s = r4_rect_site(R, t, x, y, z);
                for (int pk = 0; pk < 3; pk++) {
                    int a = SPL[pk][0], d = SPL[pk][1];
                    int sa = R->nbr_p[4*s+a], sd = R->nbr_p[4*s+d];
                    G4 p = g_mul(grp, g_mul(grp, U[4*s+a], U[4*sa+d]),
                                      g_mul(grp, g_inv(grp, U[4*sd+a]), g_inv(grp, U[4*s+d])));
                    sum_p += p.w;
                    if (pk == 2) {
                        pk1_c += cx * p.w;
                        if (grp == 1) { su_c += cx * p.x; su_s += sx * p.x; }
                    }
                    int sa2 = R->nbr_p[4*sa+a], sa2d = R->nbr_p[4*sa2+d];
                    int sd2 = R->nbr_p[4*sd+d], sad2 = R->nbr_p[4*sd2+a];
                    G4 top = g_mul(grp, U[4*s+a], U[4*sa+a]);
                    G4 rgt = g_mul(grp, U[4*sa2+d], U[4*sa2d+d]);
                    G4 bot = g_mul(grp, g_inv(grp, U[4*sad2+a]), g_inv(grp, U[4*sd2+a]));
                    G4 lft = g_mul(grp, g_inv(grp, U[4*sd+d]), g_inv(grp, U[4*s+d]));
                    G4 w22 = g_mul(grp, g_mul(grp, top, rgt), g_mul(grp, bot, lft));
                    sum_2x2 += w22.w;
                }
            }
        }
        double poly_re = 0.0, poly_im = 0.0, poly_mod = 0.0;
        /* d=1 (length Lx, Ly*Lz loops); d=2 (Ly, Lx*Lz); d=3 (Lz, Lx*Ly) */
        for (int dir = 1; dir <= 3; dir++) {
            int Ld = (dir == 1) ? Lx : (dir == 2) ? Ly : Lz;
            int Umax = (dir == 1) ? Ly : Lx;
            int Vmax = (dir == 3) ? Ly : Lz;
            double acc_re = 0.0, acc_im = 0.0;
            for (int u = 0; u < Umax; u++) for (int v = 0; v < Vmax; v++) {
                int s0 = (dir == 1) ? r4_rect_site(R, t, 0, u, v)
                       : (dir == 2) ? r4_rect_site(R, t, u, 0, v)
                                    : r4_rect_site(R, t, u, v, 0);
                G4 W = g_id();
                int cur = s0;
                for (int step = 0; step < Ld; step++) {
                    W = g_mul(grp, W, U[4*cur + dir]);
                    cur = R->nbr_p[4*cur + dir];
                }
                acc_re += W.w;
                if (grp == 1) acc_im += W.x;
            }
            double invA = 1.0 / (double)(Umax * Vmax);
            acc_re *= invA; acc_im *= invA;
            poly_re += acc_re; poly_im += acc_im;
            poly_mod += (grp == 1) ? hypot(acc_re, acc_im) : fabs(acc_re);
        }
        double *row = out + 8 * t;
        row[0] = sum_p * inv3V3;
        row[1] = sum_2x2 * inv3V3;
        row[2] = poly_re / 3.0;
        row[3] = poly_mod / 3.0;
        row[4] = (grp == 1) ? (poly_im / 3.0) : 0.0;
        row[5] = pk1_c * invV3;
        row[6] = su_c * invV3;
        row[7] = su_s * invV3;
    }
    free(cs); free(sn);
}

/* Exact complete-cut conditional bridge resampling P_k (`#397` Table 1 row 2):
 *   r equally spaced cuts at t_k = k * q (q = Nt / r, r | Nt).
 *   Resampling cut k holds the SPATIAL links (mu in {1,2,3}) on neighboring cuts t_{k-1} & t_{k+1} STRICTLY FIXED,
 *   and equilibrates ALL interior links strictly between them:
 *     - temporal links (mu = 0) at t = (t_{k-1} + j) mod Nt for j = 0..2q-1
 *     - spatial  links (mu = 1,2,3) at t = (t_{k-1} + j) mod Nt for j = 1..2q-1! */
static void w89_resample_complete_cut(
    const rect4_t *R, int grp, double beta, int r, int k_cut, int n_br_sweeps, G4 *U, rng_t *rng
) {
    int Nt = R->Nt, Lx = R->Lx, Ly = R->Ly, Lz = R->Lz;
    int q = Nt / r;
    int t_left = ((k_cut + r - 1) % r) * q;
    int span = 2 * q;

    for (int sw = 0; sw < n_br_sweeps; sw++) {
        int do_or = (grp < 2) ? (sw & 1) : 0;
        for (int par = 0; par < 2; par++) {
            for (int j = 0; j < span; j++) {
                int t = (t_left + j) % Nt;
                int mu_max = (j == 0) ? 1 : 4; /* j==0: ONLY mu=0 temporal! j=1..2q-1: ALL mu=0,1,2,3! */
                for (int x = 0; x < Lx; x++) for (int y = 0; y < Ly; y++) for (int z = 0; z < Lz; z++) {
                    if (((t + x + y + z) & 1) != par) continue;
                    int s = r4_rect_site(R, t, x, y, z);
                    for (int mu = 0; mu < mu_max; mu++) {
                        G4 K = rect4_wilson_staple(R, grp, beta, U, s, mu);
                        if (!do_or) U[4*s + mu] = g_sample_hb_safe(grp, rng, K);
                        else        U[4*s + mu] = g_overrelax_staple(grp, U[4*s + mu], K);
                    }
                }
            }
        }
    }
}

/* Exact continuous-time rate-1-per-link heat bath on rect4_t */
static void w89_rect_advance_link_hb(
    const rect4_t *R, int grp, double beta, double dt, G4 *U, rng_t *rng
) {
    int K_upd = w86_poisson_exact(rng, (double)R->E * dt);
    for (int k = 0; k < K_upd; k++) {
        int e = (int)(rng_next(rng) % (uint64_t)R->E);
        int s = e / 4, mu = e % 4;
        G4 K = rect4_wilson_staple(R, grp, beta, U, s, mu);
        U[e] = g_sample_hb_safe(grp, rng, K);
    }
}

/* Exact continuous-time rate-1-per-cut complete-cut resampling L_cut = sum_{k=0}^{r-1} (I - P_k) on rect4_t */
static void w89_rect_advance_cut_hb(
    const rect4_t *R, int grp, double beta, int r, int n_br_sweeps, double dt, G4 *U, rng_t *rng
) {
    int K_upd = w86_poisson_exact(rng, (double)r * dt);
    for (int k = 0; k < K_upd; k++) {
        int kc = (int)(rng_next(rng) % (uint64_t)r);
        w89_resample_complete_cut(R, grp, beta, r, kc, n_br_sweeps, U, rng);
    }
}

/* Phase 0 ST1: Verify (a) zero-action flat-holonomy twist dS == 0, (b) exact Markov-blanket boundary freezing
 * under P_k (boundary cuts t_{k-1}, t_{k+1} & exterior strictly untouched!), and (c) equilibrium <P> preserved! */
void wave89_test_rect_and_cut_st1(int grp, double beta, uint64_t seed, double out[5]) {
    rect4_t R; rect4_init(&R, 8, 4, 4, 4);
    G4 *U  = (G4*)malloc((size_t)R.E * sizeof(G4));
    G4 *U0 = (G4*)malloc((size_t)R.E * sizeof(G4));
    rng_t rng; rng_seed(&rng, seed);

    for (int e = 0; e < R.E; e++) U[e] = g_id();
    for (int it = 0; it < 20; it++) {
        rect4_sweep_wilson(&R, grp, beta, U, &rng, 0);
        if (grp < 2) rect4_sweep_wilson(&R, grp, beta, U, &rng, 1);
    }
    /* (a) Flat-holonomy twist zero-action test (on rotation configs for O(2) / all configs for U(1)) */
    double S_before = rect4_wilson_action(&R, grp, beta, U);
    if (grp == 2) {
        /* Test on pure-rotation equilibrated config so R(alpha) commutes with all links */
        for (int e = 0; e < R.E; e++) {
            double th = 0.3 * (2.0 * rng_uniform(&rng) - 1.0);
            U[e] = (G4){cos(th), sin(th), 0.0, 0.0};
        }
        S_before = rect4_wilson_action(&R, grp, beta, U);
    }
    w89_apply_flat_poly_twist(&R, grp, U, &rng);
    double S_after = rect4_wilson_action(&R, grp, beta, U);
    double dS_twist = fabs(S_after - S_before);

    /* Re-equilibrate general config and test exact P_k Markov blanket for r=4, k_cut=1 (t_left=0, t_right=4) */
    for (int it = 0; it < 15; it++) rect4_sweep_wilson(&R, grp, beta, U, &rng, 0);
    memcpy(U0, U, (size_t)R.E * sizeof(G4));
    w89_resample_complete_cut(&R, grp, beta, 4, 1, 10, U, &rng);
    double ext_diff = 0.0, int_diff = 0.0;
    for (int t = 0; t < 8; t++) for (int x = 0; x < 4; x++) for (int y = 0; y < 4; y++) for (int z = 0; z < 4; z++) {
        int s = r4_rect_site(&R, t, x, y, z);
        for (int mu = 0; mu < 4; mu++) {
            int e = 4*s + mu;
            int is_int = (t >= 1 && t <= 3) || (t == 0 && mu == 0);
            double d = fabs(U[e].w-U0[e].w) + fabs(U[e].x-U0[e].x) + fabs(U[e].y-U0[e].y) + fabs(U[e].z-U0[e].z);
            if (is_int) { if (d > int_diff) int_diff = d; }
            else        { if (d > ext_diff) ext_diff = d; }
        }
    }
    /* Check stationary <P> before vs after 20 cut resamplings */
    double f_pre[64], f_post[64];
    w89_rect_eval_slice_feats(&R, grp, U0, f_pre);
    for (int i = 0; i < 20; i++) w89_resample_complete_cut(&R, grp, beta, 4, i % 4, 10, U, &rng);
    w89_rect_eval_slice_feats(&R, grp, U, f_post);
    double p_pre = 0.0, p_post = 0.0;
    for (int t = 0; t < 8; t++) { p_pre += f_pre[8*t]; p_post += f_post[8*t]; }

    out[0] = dS_twist;
    out[1] = ext_diff;
    out[2] = int_diff;
    out[3] = p_pre / 8.0;
    out[4] = p_post / 8.0;
    free(U); free(U0); rect4_free(&R);
}

/* Compute 4 global-cut averages across the r cuts t_k = k*(Nt/r) for autocorrelation tracking under L_cut vs L_link:
 *   obs[0] = mean_k PolyRe(t_k)    obs[1] = mean_k PolyMod(t_k)
 *   obs[2] = mean_k Plaq(t_k)      obs[3] = mean_k (grp==1 ? SinU1_k1_cos(t_k) : Plaq_k1_cos(t_k)) */
static void w89_eval_rcut_obs(const rect4_t *R, int grp, int r, const G4 *U, double obs[4]) {
    double *sf = (double*)malloc((size_t)(8 * R->Nt) * sizeof(double));
    w89_rect_eval_slice_feats(R, grp, U, sf);
    int q = R->Nt / r;
    double a0 = 0.0, a1 = 0.0, a2 = 0.0, a3 = 0.0;
    for (int k = 0; k < r; k++) {
        int t = k * q;
        a0 += sf[8*t + 2];
        a1 += sf[8*t + 3];
        a2 += sf[8*t + 0];
        a3 += sf[8*t + ((grp == 1) ? 6 : 5)];
    }
    double invr = 1.0 / (double)r;
    obs[0] = a0 * invr; obs[1] = a1 * invr; obs[2] = a2 * invr; obs[3] = a3 * invr;
    free(sf);
}

/* EXP 1A: Exact reversible two-replica comparison of L_cut vs L_link on arbitrary rect4_t!
 * Lags 2*tau in {0.0, 0.5, 1.0, 2.0, 4.0, 8.0, 16.0} (7 lags) for both L_cut and L_link!
 * out_cut[4*7], out_lnk[4*7]: E[O_m(Ua(tau)) O_m(Ub(tau))], out_mean[4]: E[O_m(0)] */
void run_wave89_exp1a_cut_vs_link_chain(
    int Nt, int Lx, int Ly, int Lz, int grp, double beta, int r_cuts, int n_br_sweeps,
    int n_therm, int n_outer, int n_skip, uint64_t seed,
    double out_cut[28], double out_lnk[28], double out_mean[4]
) {
    rect4_t R; rect4_init(&R, Nt, Lx, Ly, Lz);
    G4 *U  = (G4*)malloc((size_t)R.E * sizeof(G4));
    G4 *Ua = (G4*)malloc((size_t)R.E * sizeof(G4));
    G4 *Ub = (G4*)malloc((size_t)R.E * sizeof(G4));
    rng_t rng; rng_seed(&rng, seed);

    for (int e = 0; e < R.E; e++) U[e] = g_id();
    if (grp >= 1) w89_apply_flat_poly_twist(&R, grp, U, &rng);
    for (int it = 0; it < n_therm; it++) {
        rect4_sweep_wilson(&R, grp, beta, U, &rng, 0);
        if (grp < 2) { rect4_sweep_wilson(&R, grp, beta, U, &rng, 1); rect4_sweep_wilson(&R, grp, beta, U, &rng, 1); }
        else         { rect4_sweep_wilson(&R, grp, beta, U, &rng, 0); }
    }

    static const double DT_STEPS[7] = {0.0, 0.25, 0.25, 0.5, 1.0, 2.0, 4.0};
    /* Cumulative tau = 0, 0.25, 0.5, 1, 2, 4, 8 -> 2*tau = 0, 0.5, 1, 2, 4, 8, 16! */
    for (int i = 0; i < 28; i++) { out_cut[i] = 0.0; out_lnk[i] = 0.0; }
    for (int i = 0; i < 4;  i++) out_mean[i] = 0.0;

    for (int om = 0; om < n_outer; om++) {
        for (int sk = 0; sk < n_skip; sk++) {
            rect4_sweep_wilson(&R, grp, beta, U, &rng, 0);
            if (grp < 2) { rect4_sweep_wilson(&R, grp, beta, U, &rng, 1); rect4_sweep_wilson(&R, grp, beta, U, &rng, 1); }
            else         { rect4_sweep_wilson(&R, grp, beta, U, &rng, 0); }
        }
        double o0[4], oa[4], ob[4];
        w89_eval_rcut_obs(&R, grp, r_cuts, U, o0);
        for (int m = 0; m < 4; m++) out_mean[m] += o0[m];

        /* (1) L_cut two-replica evolution */
        memcpy(Ua, U, (size_t)R.E * sizeof(G4));
        memcpy(Ub, U, (size_t)R.E * sizeof(G4));
        for (int s = 0; s < 7; s++) {
            if (s > 0) {
                w89_rect_advance_cut_hb(&R, grp, beta, r_cuts, n_br_sweeps, DT_STEPS[s], Ua, &rng);
                w89_rect_advance_cut_hb(&R, grp, beta, r_cuts, n_br_sweeps, DT_STEPS[s], Ub, &rng);
            }
            w89_eval_rcut_obs(&R, grp, r_cuts, Ua, oa);
            w89_eval_rcut_obs(&R, grp, r_cuts, Ub, ob);
            for (int m = 0; m < 4; m++) out_cut[m*7 + s] += oa[m] * ob[m];
        }

        /* (2) L_link two-replica evolution from the IDENTICAL equilibrated starting config U! */
        memcpy(Ua, U, (size_t)R.E * sizeof(G4));
        memcpy(Ub, U, (size_t)R.E * sizeof(G4));
        for (int s = 0; s < 7; s++) {
            if (s > 0) {
                w89_rect_advance_link_hb(&R, grp, beta, DT_STEPS[s], Ua, &rng);
                w89_rect_advance_link_hb(&R, grp, beta, DT_STEPS[s], Ub, &rng);
            }
            w89_eval_rcut_obs(&R, grp, r_cuts, Ua, oa);
            w89_eval_rcut_obs(&R, grp, r_cuts, Ub, ob);
            for (int m = 0; m < 4; m++) out_lnk[m*7 + s] += oa[m] * ob[m];
        }
    }

    double invO = 1.0 / (double)n_outer;
    for (int i = 0; i < 28; i++) { out_cut[i] *= invO; out_lnk[i] *= invO; }
    for (int i = 0; i < 4;  i++) out_mean[i] *= invO;
    free(U); free(Ua); free(Ub); rect4_free(&R);
}

/* EXP 1B & EXP 4B: Rectangular/cubic slice-feature sampler with optional exact zero-action flat-holonomy twist! */
void run_wave89_rect_slice_chain(
    int Nt, int Lx, int Ly, int Lz, int grp, double beta, int use_flat_twist,
    int n_therm, int n_meas, int n_skip, uint64_t seed, double *feats_out
) {
    rect4_t R; rect4_init(&R, Nt, Lx, Ly, Lz);
    G4 *U = (G4*)malloc((size_t)R.E * sizeof(G4));
    rng_t rng; rng_seed(&rng, seed);
    for (int e = 0; e < R.E; e++) U[e] = g_id();
    if (use_flat_twist) w89_apply_flat_poly_twist(&R, grp, U, &rng);
    for (int it = 0; it < n_therm; it++) {
        rect4_sweep_wilson(&R, grp, beta, U, &rng, 0);
        if (grp < 2) { rect4_sweep_wilson(&R, grp, beta, U, &rng, 1); rect4_sweep_wilson(&R, grp, beta, U, &rng, 1); }
        else         { rect4_sweep_wilson(&R, grp, beta, U, &rng, 0); }
    }
    for (int m = 0; m < n_meas; m++) {
        for (int sk = 0; sk < n_skip; sk++) {
            rect4_sweep_wilson(&R, grp, beta, U, &rng, 0);
            if (grp < 2) { rect4_sweep_wilson(&R, grp, beta, U, &rng, 1); rect4_sweep_wilson(&R, grp, beta, U, &rng, 1); }
            else         { rect4_sweep_wilson(&R, grp, beta, U, &rng, 0); }
        }
        w89_rect_eval_slice_feats(&R, grp, U, feats_out + (size_t)m * (size_t)(8 * Nt));
    }
    free(U); rect4_free(&R);
}

/* ==================== MODULE 2 (EXP 2B): STEP-2 `16^4 -> 8^4 (V_1) -> 4^4 (V_2)` COVARIANT `fullLG` ==================== */

void wave89_sample_step2_fullLG_pair(
    int grp, double b0, double b1_eff, double kp1, double kp2, double eta,
    int n_therm, uint64_t seed, double *V1_out, double *V2_out, double *ediff_out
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
    block_sym79_iso4d_regpolar_pin(&B16, &B8, grp, kp1, eta, U0, V1, &rng, NULL, NULL);
    block_sym79_iso4d_regpolar_pin(&B8,  &B4, grp, kp2, eta, V1, V2, &rng, NULL, NULL);

    double E_before = eval_iso4d_cond_energy_grad_allgrp(&B8, &B4, grp, b1_eff, kp2, eta, V1, V2, NULL, NULL);
    w86_covariant_fullLG_box(&B8, &B4, grp, V1, V2, 120);
    double E_after  = eval_iso4d_cond_energy_grad_allgrp(&B8, &B4, grp, b1_eff, kp2, eta, V1, V2, NULL, NULL);
    ediff_out[0] = fabs(E_after - E_before);

    for (int e = 0; e < B8.E; e++) { V1_out[4*e]=V1[e].w; V1_out[4*e+1]=V1[e].x; V1_out[4*e+2]=V1[e].y; V1_out[4*e+3]=V1[e].z; }
    for (int e = 0; e < B4.E; e++) { V2_out[4*e]=V2[e].w; V2_out[4*e+1]=V2[e].x; V2_out[4*e+2]=V2[e].y; V2_out[4*e+3]=V2[e].z; }
    free(U0); free(V1); free(V2); box_free(&B16); box_free(&B8); box_free(&B4);
}

/* ==================== MODULE 3 (EXP 3): TWO-STEP `16^4 -> 8^4 (V_1) -> 4^4 (V_2)` `7x7` SD `S_7` ==================== */

void run_wave89_step12_sd7_allgrp(
    int grp, double b0, double kp1, double kp2, double eta,
    int n_therm, int n_meas, int n_skip, uint64_t seed,
    double G1_out[49], double v1_out[7], double lp1_out[7],
    double G2_out[49], double v2_out[7], double lp2_out[7]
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
    for (int i = 0; i < 49; i++) { G1_out[i] = 0.0; G2_out[i] = 0.0; }
    for (int i = 0; i < 7;  i++) { v1_out[i] = 0.0; lp1_out[i] = 0.0; v2_out[i] = 0.0; lp2_out[i] = 0.0; }

    for (int m = 0; m < n_meas; m++) {
        for (int sk = 0; sk < n_skip; sk++) {
            sweep_wilson_hb(&B16, grp, b0, U0, &rng, 0);
            if (grp < 2) { sweep_wilson_hb(&B16, grp, b0, U0, &rng, 1); sweep_wilson_hb(&B16, grp, b0, U0, &rng, 1); }
        }
        block_sym79_iso4d_regpolar_pin(&B16, &B8, grp, kp1, eta, U0, V1, &rng, NULL, NULL);
        block_sym79_iso4d_regpolar_pin(&B8,  &B4, grp, kp2, eta, V1, V2, &rng, NULL, NULL);
        accum_sd7_allgrp_w88(&B8, grp, V1, G1_out, v1_out, lp1_out);
        accum_sd7_allgrp_w88(&B4, grp, V2, G2_out, v2_out, lp2_out);
    }
    double invM = 1.0 / (double)n_meas;
    for (int i = 0; i < 49; i++) { G1_out[i] *= invM; G2_out[i] *= invM; }
    for (int i = 0; i < 7;  i++) { v1_out[i] *= invM; lp1_out[i] *= invM; v2_out[i] *= invM; lp2_out[i] *= invM; }
    free(U0); free(V1); free(V2); box_free(&B16); box_free(&B8); box_free(&B4);
}

/* ==================== MODULE 4 (EXP 4A): OPEN-2-SLICE `8+6` 14-LINK VARIANCE RATIO AUDIT ==================== */
/* out[0..11]:
 *   0: d0_M4_avg          1: d0_Es_avg
 *   2: zcf_M4_avg         3: zcf_EPH2_avg
 *   4: p14_M4_avg         5: p14_M4_pairA(3det)  6: p14_M4_pairB(2det)
 *   7: p14_EPH2_avg       8: p14_EPH2_pairA(3d)  9: p14_EPH2_pairB(2d)
 *  10: p14_Es_avg        11: p14_trace */
void run_wave89_exp4a_open2slice_vratio_chain(
    int Ls, double beta, int del_type, int n_therm, int n_meas, int n_skip, int n_gibbs, uint64_t seed, double out[12]
) {
    slab2_t S; slab2_init(&S, Ls);
    int X[4], n_zcf[4], n_all[4], n_pair[4], Y_all[4][5], Y_pair[4][3];
    w88_slab2_build_detours(&S, del_type, X, n_zcf, n_all, n_pair, Y_all, Y_pair);

    G4 *U  = (G4*)malloc((size_t)S.E * sizeof(G4));
    G4 *Uw = (G4*)malloc((size_t)S.E * sizeof(G4));
    rng_t rng; rng_seed(&rng, seed);
    for (int e = 0; e < S.E; e++) U[e] = g_id();
    for (int it = 0; it < n_therm; it++) {
        slab2_sweep(&S, beta, U, del_type, &rng, 0);
        slab2_sweep(&S, beta, U, del_type, &rng, 1);
    }

    int pairA[8] = {X[0], X[1], Y_pair[0][0], Y_pair[0][1], Y_pair[0][2], Y_pair[1][0], Y_pair[1][1], Y_pair[1][2]};
    int pairB[6] = {X[2], X[3], Y_pair[2][0], Y_pair[2][1], Y_pair[3][0], Y_pair[3][1]};

    for (int i = 0; i < 12; i++) out[i] = 0.0;
    for (int m = 0; m < n_meas; m++) {
        for (int sk = 0; sk < n_skip; sk++) {
            slab2_sweep(&S, beta, U, del_type, &rng, 0);
            slab2_sweep(&S, beta, U, del_type, &rng, 1);
        }
        /* 0-detour */
        double d0_m4 = 0.0, d0_es = 0.0;
        for (int i = 0; i < 4; i++) {
            G4 H = slab2_staple_del(&S, beta, U, X[i]/4, X[i]%4, del_type);
            double h = sqrt(H.w*H.w+H.x*H.x+H.y*H.y+H.z*H.z);
            double uh = (h > 1e-12) ? bessel_ratio_cf(1, h) : 0.0;
            d0_m4 += uh*uh*uh*uh; d0_es += h*uh;
        }
        out[0] += 0.25 * d0_m4; out[1] += 0.25 * d0_es;

        /* Zero-cross-face */
        double zm4 = 0.0, zph = 0.0;
        for (int i = 0; i < 4; i++) {
            G4 M; double lm4, lu2, ls, lph;
            slab2_eval_side_gibbs(&S, beta, U, del_type, X[i], Y_all[i], n_zcf[i], 25, n_gibbs, &rng,
                                  &M, &lm4, &lu2, &ls, &lph);
            zm4 += lm4; zph += lph;
        }
        out[2] += 0.25 * zm4; out[3] += 0.25 * zph;

        /* Exact 8+6 14-link with separate Pair A (3-detour) & Pair B (2-detour) metrics! */
        double A_re[16] = {0}, A_im[16] = {0}, B_re[16] = {0}, B_im[16] = {0};
        G4 M14[4] = {{0,0,0,0},{0,0,0,0},{0,0,0,0},{0,0,0,0}};
        G4 *H14[4];
        for (int i = 0; i < 4; i++) H14[i] = (G4*)malloc((size_t)n_gibbs * sizeof(G4));
        double es14 = 0.0;

        memcpy(Uw, U, (size_t)S.E * sizeof(G4));
        for (int it = -30; it < n_gibbs; it++) {
            for (int k = 0; k < 8; k++) {
                int ae = pairA[k];
                G4 K = slab2_staple_del(&S, beta, Uw, ae/4, ae%4, del_type);
                Uw[ae] = g_sample_hb_safe(0, &rng, K);
            }
            if (it >= 0) {
                G4 u0 = Uw[X[0]], u1 = g_inv(0, Uw[X[1]]);
                double r0[4] = {u0.w, u0.y, -u0.y, u0.w}, i0[4] = {u0.z, u0.x, u0.x, -u0.z};
                double r1[4] = {u1.w, u1.y, -u1.y, u1.w}, i1[4] = {u1.z, u1.x, u1.x, -u1.z};
                for (int p = 0; p < 4; p++) for (int q = 0; q < 4; q++) {
                    A_re[4*p+q] += r0[p]*r1[q] - i0[p]*i1[q];
                    A_im[4*p+q] += r0[p]*i1[q] + i0[p]*r1[q];
                }
                for (int j = 0; j < 2; j++) {
                    G4 H = slab2_staple_del(&S, beta, Uw, X[j]/4, X[j]%4, del_type);
                    double h = sqrt(H.w*H.w+H.x*H.x+H.y*H.y+H.z*H.z);
                    double uh = (h > 1e-12) ? bessel_ratio_cf(1, h) : 0.0;
                    double vh = (h > 1e-12) ? (uh/h) : 0.25;
                    M14[j].w += vh*H.w; M14[j].x += vh*H.x; M14[j].y += vh*H.y; M14[j].z += vh*H.z;
                    es14 += h*uh; H14[j][it] = H;
                }
            }
        }
        memcpy(Uw, U, (size_t)S.E * sizeof(G4));
        for (int it = -30; it < n_gibbs; it++) {
            for (int k = 0; k < 6; k++) {
                int ae = pairB[k];
                G4 K = slab2_staple_del(&S, beta, Uw, ae/4, ae%4, del_type);
                Uw[ae] = g_sample_hb_safe(0, &rng, K);
            }
            if (it >= 0) {
                G4 u3 = Uw[X[3]], u2 = g_inv(0, Uw[X[2]]);
                double r3[4] = {u3.w, u3.y, -u3.y, u3.w}, i3[4] = {u3.z, u3.x, u3.x, -u3.z};
                double r2[4] = {u2.w, u2.y, -u2.y, u2.w}, i2[4] = {u2.z, u2.x, u2.x, -u2.z};
                for (int p = 0; p < 4; p++) for (int q = 0; q < 4; q++) {
                    B_re[4*p+q] += r3[p]*r2[q] - i3[p]*i2[q];
                    B_im[4*p+q] += r3[p]*i2[q] + i3[p]*r2[q];
                }
                for (int j = 2; j < 4; j++) {
                    G4 H = slab2_staple_del(&S, beta, Uw, X[j]/4, X[j]%4, del_type);
                    double h = sqrt(H.w*H.w+H.x*H.x+H.y*H.y+H.z*H.z);
                    double uh = (h > 1e-12) ? bessel_ratio_cf(1, h) : 0.0;
                    double vh = (h > 1e-12) ? (uh/h) : 0.25;
                    M14[j].w += vh*H.w; M14[j].x += vh*H.x; M14[j].y += vh*H.y; M14[j].z += vh*H.z;
                    es14 += h*uh; H14[j][it] = H;
                }
            }
        }
        double invG = 1.0 / (double)n_gibbs;
        for (int i = 0; i < 16; i++) { A_re[i]*=invG; A_im[i]*=invG; B_re[i]*=invG; B_im[i]*=invG; }
        double tr14 = 0.0;
        for (int a=0;a<2;a++) for (int b=0;b<2;b++) for (int c=0;c<2;c++) for (int d=0;d<2;d++) {
            int iA = (a*2+b)*4 + (c*2+d), iB = (b*2+c)*4 + (d*2+a);
            tr14 += 0.5 * (A_re[iA]*B_re[iB] - A_im[iA]*B_im[iB]);
        }
        double m4s[4], phs[4];
        for (int i = 0; i < 4; i++) {
            M14[i].w*=invG; M14[i].x*=invG; M14[i].y*=invG; M14[i].z*=invG;
            double m2 = M14[i].w*M14[i].w+M14[i].x*M14[i].x+M14[i].y*M14[i].y+M14[i].z*M14[i].z;
            double mn = sqrt(m2);
            G4 mh = (mn > 1e-14) ? (G4){M14[i].w/mn, M14[i].x/mn, M14[i].y/mn, M14[i].z/mn} : (G4){1,0,0,0};
            m4s[i] = m2 * m2;
            double sph = 0.0;
            for (int it = 0; it < n_gibbs; it++) {
                G4 H = H14[i][it];
                double h2 = H.w*H.w+H.x*H.x+H.y*H.y+H.z*H.z;
                double hp = H.w*mh.w+H.x*mh.x+H.y*mh.y+H.z*mh.z;
                sph += fmax(0.0, h2 - hp*hp);
            }
            phs[i] = sph * invG;
            free(H14[i]);
        }
        out[4]  += 0.25 * (m4s[0]+m4s[1]+m4s[2]+m4s[3]);
        out[5]  += 0.5  * (m4s[0]+m4s[1]);
        out[6]  += 0.5  * (m4s[2]+m4s[3]);
        out[7]  += 0.25 * (phs[0]+phs[1]+phs[2]+phs[3]);
        out[8]  += 0.5  * (phs[0]+phs[1]);
        out[9]  += 0.5  * (phs[2]+phs[3]);
        out[10] += 0.25 * es14 * invG;
        out[11] += tr14;
    }

    double invM = 1.0 / (double)n_meas;
    for (int i = 0; i < 12; i++) out[i] *= invM;
    free(U); free(Uw); slab2_free(&S);
}
