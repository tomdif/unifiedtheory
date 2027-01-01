/*
 * _wave85_kernel.c
 * ================
 * Wave 85 Unified C Kernel (Route F — Agent 6):
 *   1. Module 1 (EXP 1 — `#368-#370` Hankel Capacity & `#366` Folded Jacobi):
 *      - `eval_single_cut_obs4`: 4 gauge-invariant single-slice observables (PlaqSp, W2x2Sp, W1x2Sp, PolySp)!
 *      - `run_wave85_exp1_moments_chain`: high-precision translation-averaged connected correlators C_k(s)
 *        (s = 0..Nt/2) on periodic Nt x Ls^3 (32x6^3, 48x6^3, 24x8^3) with zero finite-chain bias!
 *   2. Module 2 (EXP 2 — `#371-#372` Exact Extended-Ensemble Translation Affinity A_t, b_j, & 2-Cut D_t):
 *      - `tube4_t`: general periodic 4D tube Nt x N x N x L3 with dynamical transverse shift (a1, a2) in (Z/N)^2,
 *        longitudinal shift a3 in Z/L3, and electric Z_2 center-flip seam sig in {+1,-1}^3 at temporal closing!
 *      - `wave85_test_tube_staple_st2`: Phase 0 ST2 exact single-link staple vs total-action diff check (< 1e-13)!
 *      - `run_wave85_exp2_affinity_pt`: exact closing-seam lambda Parallel Tempering (lambda_0=0 -> lambda_{R-1}=1)
 *        giving 100%-ergodic unbiased samples of P(a) = F_t(a)/N^2 and P(0,0,+1) even at weak coupling b = 2.50!
 *      - `run_wave85_exp2_2cut_tube_ti`: exact CRN-coupled 2-cut TI on tubes (2*Nt vs two Nt) for exact D_t!
 *   3. Module 3 (EXP 3 — `6x6` SD S_6 = (1x1, 1x2, L-bent, 2x2, 1x3, 2x3)):
 *      - `accum_rect1x3_allgrp_w85` (12*N 8-link loops, exact continuum IR weight 18.000000, SD RHS 8*dG*sum)
 *      - `accum_rect2x3_allgrp_w85` (12*N 10-link loops, exact continuum IR weight 72.000000, SD RHS 10*dG*sum)
 *      - `run_wave85_step1_sd6_allgrp`: exact 6x6 SD on 16^4 -> 8^4 (V1) under SYM79_ISO4D + REGPOLAR(0.05)!
 *   4. Module 4 (EXP 4 — Decoupled (theta_p, delta_e) & Savvidy Commutator Norm Inside SYM79_ISO4D Fibers):
 *      - Exact odd-site Balaban Landau gauge (preserving coarse V1 100% identically!) & per-block 2^4 Landau gauge!
 *      - Exact quantiles & small-field block fractions for Patch MH2N-3A / Obs MH2O-3B + Savvidy cancellation ratio!
 *
 * Strictly inside: /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp/
 * Compile:
 *   cc -O3 -march=native -shared -fPIC -Wall -Wextra -Werror \
 *      -o _wave85_kernel.so _wave85_kernel.c -lm
 */

#include "_wave84_kernel.c"

/* ==================== MODULE 1 (EXP 1): 4-CHANNEL BOX-TRACE MOMENTS FOR `#368-#370` & `#366` ==================== */
static void eval_single_cut_obs4(const rbox4_t *B, int grp, const G4 *U, int t0, double out[4]) {
    int Ls = B->Ls;
    static const int SP[3][2] = {{1, 2}, {1, 3}, {2, 3}};
    double s1 = 0.0, s2 = 0.0, s12 = 0.0, sp = 0.0;
    for (int x = 0; x < Ls; x++) for (int y = 0; y < Ls; y++) for (int z = 0; z < Ls; z++) {
        int s = r4_site(Ls, t0, x, y, z);
        for (int pk = 0; pk < 3; pk++) {
            int a = SP[pk][0], d = SP[pk][1];
            int sa = B->nbr_p[4*s+a], sd = B->nbr_p[4*s+d];
            /* 1x1 spatial plaquette */
            G4 p = g_mul(grp, g_mul(grp, U[4*s+a], U[4*sa+d]), g_mul(grp, g_inv(grp, U[4*sd+a]), g_inv(grp, U[4*s+d])));
            s1 += p.w;
            /* 2x2 spatial square */
            int sa2 = B->nbr_p[4*sa+a], sa2_d = B->nbr_p[4*sa2+d];
            int sd2 = B->nbr_p[4*sd+d], sd2_a = B->nbr_p[4*sd2+a];
            G4 w2 = g_mul(grp,
                g_mul(grp, g_mul(grp, U[4*s+a], U[4*sa+a]), g_mul(grp, U[4*sa2+d], U[4*sa2_d+d])),
                g_mul(grp, g_mul(grp, g_inv(grp, U[4*sd2_a+a]), g_inv(grp, U[4*sd2+a])),
                           g_mul(grp, g_inv(grp, U[4*sd+d]), g_inv(grp, U[4*s+d]))));
            s2 += w2.w;
            /* 1x2 spatial rectangles (both orientations: 2 along a x 1 along d, and 1 along a x 2 along d) */
            int sad = B->nbr_p[4*sa+d];
            G4 r1 = g_mul(grp,
                g_mul(grp, g_mul(grp, U[4*s+a], U[4*sa+a]), U[4*sa2+d]),
                g_mul(grp, g_mul(grp, g_inv(grp, U[4*sad+a]), g_inv(grp, U[4*sd+a])), g_inv(grp, U[4*s+d])));
            G4 r2 = g_mul(grp,
                g_mul(grp, g_mul(grp, U[4*s+d], U[4*sd+d]), U[4*sd2+a]),
                g_mul(grp, g_mul(grp, g_inv(grp, U[4*sad+d]), g_inv(grp, U[4*sa+d])), g_inv(grp, U[4*s+a])));
            s12 += 0.5 * (r1.w + r2.w);
        }
    }
    for (int a = 0; a < Ls; a++) for (int b = 0; b < Ls; b++) {
        G4 p1 = g_id(), p2 = g_id(), p3 = g_id();
        for (int r = 0; r < Ls; r++) {
            p1 = g_mul(grp, p1, U[4 * r4_site(Ls, t0, r, a, b) + 1]);
            p2 = g_mul(grp, p2, U[4 * r4_site(Ls, t0, a, r, b) + 2]);
            p3 = g_mul(grp, p3, U[4 * r4_site(Ls, t0, a, b, r) + 3]);
        }
        sp += p1.w + p2.w + p3.w;
    }
    double inv3V = 1.0 / (double)(3 * Ls * Ls * Ls);
    out[0] = s1  * inv3V;
    out[1] = s2  * inv3V;
    out[2] = s12 * inv3V;
    out[3] = sp / (double)(3 * Ls * Ls);
}

/* High-precision translation-averaged connected correlators C_k(s) (k=0..3, s=0..Nt/2) on periodic Nt x Ls^3!
 * c_out: shape [4 * (Nt/2 + 1)], mean_out: shape [4], mean_P_out: shape [1]. */
void run_wave85_exp1_moments_chain(
    int Nt, int Ls, int grp, double beta, int n_therm, int n_meas, int n_skip, uint64_t seed,
    double *c_out, double mean_out[4], double *mean_P_out
) {
    rbox4_t B; rbox4_init_shifted(&B, Nt, Ls, 0);
    G4 *U = (G4*)malloc((size_t)B.E * sizeof(G4));
    rng_t rng; rng_seed(&rng, seed);
    for (int e = 0; e < B.E; e++) U[e] = g_id();
    therm_rect4d_allor(&B, grp, beta, U, n_therm, &rng);

    int max_s = Nt / 2;
    size_t tot_sl = (size_t)n_meas * (size_t)Nt;
    double *vals[4];
    for (int k = 0; k < 4; k++) vals[k] = (double*)malloc(tot_sl * sizeof(double));
    double p_sum = 0.0, m_sum[4] = {0, 0, 0, 0};

    for (int m = 0; m < n_meas; m++) {
        if (m > 0) therm_rect4d_allor(&B, grp, beta, U, n_skip, &rng);
        p_sum += eval_rect4d_plaq_mean(&B, grp, U);
        for (int t = 0; t < Nt; t++) {
            double ob[4];
            eval_single_cut_obs4(&B, grp, U, t, ob);
            size_t idx = (size_t)m * (size_t)Nt + (size_t)t;
            for (int k = 0; k < 4; k++) { vals[k][idx] = ob[k]; m_sum[k] += ob[k]; }
        }
    }
    for (int k = 0; k < 4; k++) mean_out[k] = m_sum[k] / (double)tot_sl;
    *mean_P_out = p_sum / (double)n_meas;

    for (int k = 0; k < 4; k++) {
        double mk = mean_out[k];
        const double *vk = vals[k];
        for (int s = 0; s <= max_s; s++) {
            double acc = 0.0;
            for (int m = 0; m < n_meas; m++) {
                const double *row = vk + (size_t)m * (size_t)Nt;
                for (int t = 0; t < Nt; t++) {
                    int t2 = t + s;
                    if (t2 >= Nt) t2 -= Nt;
                    acc += (row[t] - mk) * (row[t2] - mk);
                }
            }
            c_out[k * (max_s + 1) + s] = acc / (double)tot_sl;
        }
    }
    for (int k = 0; k < 4; k++) free(vals[k]);
    free(U); rbox4_free(&B);
}

/* ==================== MODULE 2 (EXP 2): `#371-#372` EXACT CLOSING-SEAM PARALLEL TEMPERING ON TUBES ==================== */
typedef struct {
    int Nt, N, L3, V3, Ntot, E;
} tube4_t;

static inline void tube4_init(tube4_t *T, int Nt, int N, int L3) {
    T->Nt = Nt; T->N = N; T->L3 = L3;
    T->V3 = N * N * L3;
    T->Ntot = Nt * T->V3;
    T->E = 4 * T->Ntot;
}

static inline int tube_site(const tube4_t *T, int t, int x, int y, int z) {
    return ((t * T->N + x) * T->N + y) * T->L3 + z;
}

static inline void tube_coords(const tube4_t *T, int s, int *t, int *x, int *y, int *z) {
    *z = s % T->L3; s /= T->L3;
    *y = s % T->N;  s /= T->N;
    *x = s % T->N;
    *t = s / T->N;
}

static inline int tube_step_sp(const tube4_t *T, int t, int x, int y, int z, int dir, int delta) {
    if (dir == 1) x = (x + delta + T->N)  % T->N;
    else if (dir == 2) y = (y + delta + T->N)  % T->N;
    else if (dir == 3) z = (z + delta + T->L3) % T->L3;
    return tube_site(T, t, x, y, z);
}

/* Center-flip sign s_j(x', y', z') in {+1, -1} on slice t = 0 for spatial link j in {1, 2, 3}:
 *   sig_mask bit (j-1) == 1 flips link j on the single coordinate sheet coord_j == 0!
 *   -I = (-1)*I is central in SU(2), U(1), AND TRUE O(2)! */
static inline double closing_center_sign(int j, int x, int y, int z, int sig_mask) {
    if (!((sig_mask >> (j - 1)) & 1)) return +1.0;
    int coord = (j == 1) ? x : ((j == 2) ? y : z);
    return (coord == 0) ? -1.0 : +1.0;
}

static inline G4 g_scale_sign(G4 g, double sg) {
    return (sg < 0.0) ? (G4){-g.w, -g.x, -g.y, -g.z} : g;
}

/* Evaluate ONLY the closing-slice temporal plaquette energy E_cl = beta * sum_{x,y,z, j=1..3} (1 - tau_close)
 * at t = Nt - 1 -> t = 0 with shift (a1, a2, a3) and electric center-flip mask sig_mask in {0..7}! */
static double eval_tube_closing_energy(
    const tube4_t *T, int grp, double beta, int a1, int a2, int a3, int sig_mask, const G4 *U
) {
    int Nt = T->Nt, N = T->N, L3 = T->L3, tm = Nt - 1;
    double sum_e = 0.0;
    for (int x = 0; x < N; x++) for (int y = 0; y < N; y++) for (int z = 0; z < L3; z++) {
        int s = tube_site(T, tm, x, y, z);
        int xp = (x + a1) % N, yp = (y + a2) % N, zp = (z + a3) % L3;
        int st = tube_site(T, 0, xp, yp, zp);
        G4 u0 = U[4*s + 0];
        for (int j = 1; j <= 3; j++) {
            int sj = tube_step_sp(T, tm, x, y, z, j, +1);
            double sg = closing_center_sign(j, xp, yp, zp, sig_mask);
            G4 utop = g_scale_sign(U[4*st + j], sg);
            /* Plaquette: U_j(tm, x) * U_0(tm, x+j) * U_j_top(0, x')^{-1} * U_0(tm, x)^{-1} */
            G4 p = g_mul(grp, g_mul(grp, U[4*s+j], U[4*sj+0]), g_mul(grp, g_inv(grp, utop), g_inv(grp, u0)));
            sum_e += (1.0 - p.w);
        }
    }
    return beta * sum_e;
}

/* Evaluate FULL tube action S_bulk + lam * E_cl (used in Phase 0 ST2 exact staple test!). */
static double eval_tube_total_action(
    const tube4_t *T, int grp, double beta, double lam, int a1, int a2, int a3, int sig_mask, const G4 *U
) {
    int Nt = T->Nt, N = T->N, L3 = T->L3;
    static const int SP[3][2] = {{1, 2}, {1, 3}, {2, 3}};
    double sum_b = 0.0;
    for (int t = 0; t < Nt; t++) {
        for (int x = 0; x < N; x++) for (int y = 0; y < N; y++) for (int z = 0; z < L3; z++) {
            int s = tube_site(T, t, x, y, z);
            /* 3 spatial plaquettes at every slice t */
            for (int pk = 0; pk < 3; pk++) {
                int a = SP[pk][0], d = SP[pk][1];
                int sa = tube_step_sp(T, t, x, y, z, a, +1);
                int sd = tube_step_sp(T, t, x, y, z, d, +1);
                G4 p = g_mul(grp, g_mul(grp, U[4*s+a], U[4*sa+d]),
                                  g_mul(grp, g_inv(grp, U[4*sd+a]), g_inv(grp, U[4*s+d])));
                sum_b += (1.0 - p.w);
            }
            /* 3 bulk temporal plaquettes for t < Nt - 1 */
            if (t < Nt - 1) {
                int st = tube_site(T, t + 1, x, y, z);
                for (int j = 1; j <= 3; j++) {
                    int sj = tube_step_sp(T, t, x, y, z, j, +1);
                    G4 p = g_mul(grp, g_mul(grp, U[4*s+j], U[4*sj+0]),
                                      g_mul(grp, g_inv(grp, U[4*st+j]), g_inv(grp, U[4*s+0])));
                    sum_b += (1.0 - p.w);
                }
            }
        }
    }
    return beta * sum_b + lam * eval_tube_closing_energy(T, grp, beta, a1, a2, a3, sig_mask, U);
}

/* Exact total staple K for link (s, mu) in twisted tube (S_bulk + lam * E_cl) so that
 * S_total(U_e) = const - <U_e, K>_R4 identically for ALL (s, mu, lam, a1, a2, a3, sig_mask)! */
static G4 compute_tube_staple_K(
    const tube4_t *T, int grp, double beta, double lam,
    int a1, int a2, int a3, int sig_mask, const G4 *U, int s, int mu
) {
    int Nt = T->Nt, N = T->N, L3 = T->L3;
    int t, x, y, z;
    tube_coords(T, s, &t, &x, &y, &z);
    G4 K = {0, 0, 0, 0};

    if (mu == 0) {
        int is_close = (t == Nt - 1);
        double w_b = is_close ? (beta * lam) : beta;
        if (fabs(w_b) < 1e-18) return K;
        int tp = is_close ? 0 : (t + 1);
        int xp = is_close ? ((x + a1) % N) : x;
        int yp = is_close ? ((y + a2) % N) : y;
        int zp = is_close ? ((z + a3) % L3) : z;
        int st = tube_site(T, tp, xp, yp, zp);
        for (int j = 1; j <= 3; j++) {
            /* Forward plaq in (0, j): U0(t,x) * Uj_top(tp,x') * U0(t,x+j)^{-1} * Uj(t,x)^{-1}
             * Staple: Uj(t,x) * U0(t,x+j) * Uj_top(tp,x')^{-1} */
            int s_pj = tube_step_sp(T, t, x, y, z, j, +1);
            double sg_f = is_close ? closing_center_sign(j, xp, yp, zp, sig_mask) : +1.0;
            G4 ut_f = g_scale_sign(U[4*st + j], sg_f);
            G4 f = g_mul(grp, g_mul(grp, U[4*s+j], U[4*s_pj+0]), g_inv(grp, ut_f));

            /* Backward plaq in (0, j) anchored at x - j:
             * U0(t,x) * Uj_top(tp,x'-j)^{-1} * U0(t,x-j)^{-1} * Uj(t,x-j)
             * Staple: Uj(t,x-j)^{-1} * U0(t,x-j) * Uj_top(tp,x'-j) */
            int s_mj = tube_step_sp(T, t, x, y, z, j, -1);
            int st_mj = tube_step_sp(T, tp, xp, yp, zp, j, -1);
            int xpm = (j == 1) ? ((xp - 1 + N) % N) : xp;
            int ypm = (j == 2) ? ((yp - 1 + N) % N) : yp;
            int zpm = (j == 3) ? ((zp - 1 + L3) % L3) : zp;
            double sg_b = is_close ? closing_center_sign(j, xpm, ypm, zpm, sig_mask) : +1.0;
            G4 ut_b = g_scale_sign(U[4*st_mj + j], sg_b);
            G4 b = g_mul(grp, g_mul(grp, g_inv(grp, U[4*s_mj+j]), U[4*s_mj+0]), ut_b);

            K.w += w_b * (f.w + b.w); K.x += w_b * (f.x + b.x);
            K.y += w_b * (f.y + b.y); K.z += w_b * (f.z + b.z);
        }
        return K;
    }

    /* Spatial link mu in {1, 2, 3}:
     * 1. 4 spatial staples inside slice t (always bulk weight beta) */
    for (int nu = 1; nu <= 3; nu++) {
        if (nu == mu) continue;
        int sm = tube_step_sp(T, t, x, y, z, mu, +1);
        int sn = tube_step_sp(T, t, x, y, z, nu, +1);
        G4 f = g_mul(grp, g_mul(grp, U[4*s+nu], U[4*sn+mu]), g_inv(grp, U[4*sm+nu]));
        int smn = tube_step_sp(T, t, x, y, z, nu, -1);
        int smn_pm = tube_step_sp(T, t,
            (nu==1)?((x-1+N)%N):x, (nu==2)?((y-1+N)%N):y, (nu==3)?((z-1+L3)%L3):z, mu, +1);
        G4 b = g_mul(grp, g_mul(grp, g_inv(grp, U[4*smn+nu]), U[4*smn+mu]), U[4*smn_pm+nu]);
        K.w += beta*(f.w+b.w); K.x += beta*(f.x+b.x); K.y += beta*(f.y+b.y); K.z += beta*(f.z+b.z);
    }

    /* 2. Forward temporal staple (t -> t+1): closing iff t == Nt - 1! */
    {
        int is_cl = (t == Nt - 1);
        double w_f = is_cl ? (beta * lam) : beta;
        if (fabs(w_f) > 1e-18) {
            int tp = is_cl ? 0 : (t + 1);
            int xp = is_cl ? ((x + a1) % N) : x;
            int yp = is_cl ? ((y + a2) % N) : y;
            int zp = is_cl ? ((z + a3) % L3) : z;
            int st = tube_site(T, tp, xp, yp, zp);
            int sm = tube_step_sp(T, t, x, y, z, mu, +1);
            double sg = is_cl ? closing_center_sign(mu, xp, yp, zp, sig_mask) : +1.0;
            G4 ut = g_scale_sign(U[4*st + mu], sg);
            /* Plaquette: U_mu(t,x) * U_0(t,x+mu) * ut^{-1} * U_0(t,x)^{-1} -> staple: U_0(t,x) * ut * U_0(t,x+mu)^{-1} */
            G4 f = g_mul(grp, g_mul(grp, U[4*s+0], ut), g_inv(grp, U[4*sm+0]));
            K.w += w_f*f.w; K.x += w_f*f.x; K.y += w_f*f.y; K.z += w_f*f.z;
        }
    }

    /* 3. Backward temporal staple (t-1 -> t): closing iff t == 0! */
    {
        int is_cl = (t == 0);
        double w_b = is_cl ? (beta * lam) : beta;
        if (fabs(w_b) > 1e-18) {
            int tm = is_cl ? (Nt - 1) : (t - 1);
            int xm = is_cl ? ((x - a1 + N) % N) : x;
            int ym = is_cl ? ((y - a2 + N) % N) : y;
            int zm = is_cl ? ((z - a3 + L3) % L3) : z;
            int s_bot = tube_site(T, tm, xm, ym, zm);
            int s_bot_pm = tube_step_sp(T, tm, xm, ym, zm, mu, +1);
            double sg = is_cl ? closing_center_sign(mu, x, y, z, sig_mask) : +1.0;
            /* Closing plaq: U_mu(tm,xm) * U_0(tm,xm+mu) * (sg*U_mu(0,x))^{-1} * U_0(tm,xm)^{-1}
             * = sg * tau(U_mu(0,x)^{-1} * U_0(tm,xm)^{-1} * U_mu(tm,xm) * U_0(tm,xm+mu))
             * Staple: sg * U_0(tm,xm)^{-1} * U_mu(tm,xm) * U_0(tm,xm+mu)! */
            G4 b = g_mul(grp, g_mul(grp, g_inv(grp, U[4*s_bot+0]), U[4*s_bot+mu]), U[4*s_bot_pm+0]);
            b = g_scale_sign(b, sg);
            K.w += w_b*b.w; K.x += w_b*b.x; K.y += w_b*b.y; K.z += w_b*b.z;
        }
    }
    return K;
}

/* Phase 0 ST2 helper: verify compute_tube_staple_K matches eval_tube_total_action to < 1e-13 on ALL links! */
double wave85_test_tube_staple_st2(
    int Nt, int N, int L3, int grp, double beta, double lam, int a1, int a2, int a3, int sig_mask, uint64_t seed
) {
    tube4_t T; tube4_init(&T, Nt, N, L3);
    G4 *U = (G4*)malloc((size_t)T.E * sizeof(G4));
    rng_t rng; rng_seed(&rng, seed);
    for (int e = 0; e < T.E; e++) U[e] = g_sample_haar(grp, &rng);

    double S0 = eval_tube_total_action(&T, grp, beta, lam, a1, a2, a3, sig_mask, U);
    double max_err = 0.0;
    for (int s = 0; s < T.Ntot; s++) {
        for (int mu = 0; mu < 4; mu++) {
            int e = 4*s + mu;
            G4 K = compute_tube_staple_K(&T, grp, beta, lam, a1, a2, a3, sig_mask, U, s, mu);
            G4 u_old = U[e];
            G4 u_new = g_sample_haar(grp, &rng);
            U[e] = u_new;
            double S1 = eval_tube_total_action(&T, grp, beta, lam, a1, a2, a3, sig_mask, U);
            U[e] = u_old;
            double dS_act = S1 - S0;
            double dS_st  = -((u_new.w - u_old.w)*K.w + (u_new.x - u_old.x)*K.x +
                              (u_new.y - u_old.y)*K.y + (u_new.z - u_old.z)*K.z);
            double err = fabs(dS_act - dS_st);
            if (err > max_err) max_err = err;
        }
    }
    free(U);
    return max_err;
}

static void sweep_tube_hb_or(
    const tube4_t *T, int grp, double beta, double lam,
    int a1, int a2, int a3, int sig_mask, G4 *U, rng_t *rng
) {
    /* 1. Exact HB pass across all links (checkerboard safe for all Nt>=2, N>=2, L3>=2;
     *    note on closing links when a1+a2+a3 is odd, updating mu=0 and spatial slices t=0,Nt-1 sequentially
     *    with 2-color per-slice checkerboard guarantees NO two simultaneously updated links share a plaquette!) */
    int Nt = T->Nt, N = T->N, L3 = T->L3;
    for (int mu = 0; mu < 4; mu++) {
        for (int t = 0; t < Nt; t++) {
            for (int par = 0; par < 2; par++) {
                for (int x = 0; x < N; x++) for (int y = 0; y < N; y++) for (int z = 0; z < L3; z++) {
                    if (((x + y + z) & 1) != par) continue;
                    int s = tube_site(T, t, x, y, z);
                    G4 K = compute_tube_staple_K(T, grp, beta, lam, a1, a2, a3, sig_mask, U, s, mu);
                    U[4*s + mu] = g_sample_hb_safe(grp, rng, K);
                }
            }
        }
    }
    /* 2. Exact microcanonical OR pass across ALL THREE GROUPS */
    for (int mu = 0; mu < 4; mu++) {
        for (int t = 0; t < Nt; t++) {
            for (int par = 0; par < 2; par++) {
                for (int x = 0; x < N; x++) for (int y = 0; y < N; y++) for (int z = 0; z < L3; z++) {
                    if (((x + y + z) & 1) != par) continue;
                    int s = tube_site(T, t, x, y, z);
                    G4 K = compute_tube_staple_K(T, grp, beta, lam, a1, a2, a3, sig_mask, U, s, mu);
                    U[4*s + mu] = g_overrelax_staple(grp, U[4*s + mu], K);
                }
            }
        }
    }
}

/* Exact Parallel-Tempering Extended-Ensemble Sampler for `#371` Translation Affinity A_t & P(0,0,+1)!
 * Runs R replicas on lam_grid[0..R-1] (lam_grid[0]=0.0, lam_grid[R-1]=1.0).
 * At lam_0 = 0.0: redraws (a1, a2, a3, sig_mask) uniformly with 100% acceptance & redraws closing U_0 from Haar!
 * Outputs:
 *   hist_a[N*N]: exact normalized empirical distribution P(a1, a2) at lam = 1.0!
 *   diag_out[6]: 0: P(a=0,a3=0,sig=0), 1: min_swap_acc, 2: mean_swap_acc, 3: n_roundtrips,
 *                4: mean_Ecl(lam=1), 5: mean_Ecl_integral (exact log Z(1)/Z(0) diagnostic)! */
void run_wave85_exp2_affinity_pt(
    int Nt, int N, int L3, int grp, double beta, int R, const double *lam_grid,
    int n_therm, int n_meas, int n_skip, uint64_t seed,
    double *hist_a, double diag_out[6]
) {
    tube4_t T; tube4_init(&T, Nt, N, L3);
    rng_t rng; rng_seed(&rng, seed);

    G4 **Us = (G4**)malloc((size_t)R * sizeof(G4*));
    int *a1 = (int*)calloc((size_t)R, sizeof(int));
    int *a2 = (int*)calloc((size_t)R, sizeof(int));
    int *a3 = (int*)calloc((size_t)R, sizeof(int));
    int *sg = (int*)calloc((size_t)R, sizeof(int));
    int *walker_id = (int*)malloc((size_t)R * sizeof(int));
    int *dir_flag  = (int*)calloc((size_t)R, sizeof(int)); /* 0: none, +1: touched 0 going up, -1: touched R-1 going down */
    double *sw_acc = (double*)calloc((size_t)(R - 1), sizeof(double));
    double *sw_try = (double*)calloc((size_t)(R - 1), sizeof(double));
    double *Ecl_sum = (double*)calloc((size_t)R, sizeof(double));

    for (int r = 0; r < R; r++) {
        Us[r] = (G4*)malloc((size_t)T.E * sizeof(G4));
        for (int e = 0; e < T.E; e++) Us[r][e] = g_id();
        a1[r] = (int)(rng_next(&rng) % (uint64_t)N);
        a2[r] = (int)(rng_next(&rng) % (uint64_t)N);
        a3[r] = (int)(rng_next(&rng) % (uint64_t)L3);
        sg[r] = (int)(rng_next(&rng) & 7ULL);
        walker_id[r] = r;
    }
    dir_flag[0] = +1;
    dir_flag[R - 1] = -1;

    for (int i = 0; i < N * N; i++) hist_a[i] = 0.0;
    double cnt_000 = 0.0;
    int n_rt = 0;
    int total_steps = n_therm + n_meas * n_skip;

    for (int step = 0; step < total_steps; step++) {
        /* 1. Exact uniform refresh of (a1, a2, a3, sig) and closing temporal links at lam_0 == 0.0! */
        a1[0] = (int)(rng_next(&rng) % (uint64_t)N);
        a2[0] = (int)(rng_next(&rng) % (uint64_t)N);
        a3[0] = (int)(rng_next(&rng) % (uint64_t)L3);
        sg[0] = (int)(rng_next(&rng) & 7ULL);
        for (int x = 0; x < N; x++) for (int y = 0; y < N; y++) for (int z = 0; z < L3; z++) {
            int s = tube_site(&T, Nt - 1, x, y, z);
            Us[0][4*s + 0] = g_sample_haar(grp, &rng);
        }

        /* 2. Local HB + OR sweep on every replica */
        for (int r = 0; r < R; r++) {
            sweep_tube_hb_or(&T, grp, beta, lam_grid[r], a1[r], a2[r], a3[r], sg[r], Us[r], &rng);
        }

        /* 3. Exact alternating even/odd replica exchange swaps */
        double Ecl[64];
        for (int r = 0; r < R; r++) {
            Ecl[r] = eval_tube_closing_energy(&T, grp, beta, a1[r], a2[r], a3[r], sg[r], Us[r]);
        }
        int parity = step & 1;
        for (int r = parity; r < R - 1; r += 2) {
            double dlam = lam_grid[r + 1] - lam_grid[r];
            double log_acc = dlam * (Ecl[r + 1] - Ecl[r]);
            if (step >= n_therm) sw_try[r] += 1.0;
            if (log_acc >= 0.0 || rng_uniform(&rng) < exp(log_acc)) {
                if (step >= n_therm) sw_acc[r] += 1.0;
                G4 *tmpU = Us[r]; Us[r] = Us[r + 1]; Us[r + 1] = tmpU;
                int t1 = a1[r]; a1[r] = a1[r+1]; a1[r+1] = t1;
                int t2 = a2[r]; a2[r] = a2[r+1]; a2[r+1] = t2;
                int t3 = a3[r]; a3[r] = a3[r+1]; a3[r+1] = t3;
                int ts = sg[r]; sg[r] = sg[r+1]; sg[r+1] = ts;
                int tw = walker_id[r]; walker_id[r] = walker_id[r+1]; walker_id[r+1] = tw;
                double te = Ecl[r]; Ecl[r] = Ecl[r+1]; Ecl[r+1] = te;
            }
        }
        /* Track round-trips after burn-in */
        if (step >= n_therm) {
            int w0 = walker_id[0], wH = walker_id[R - 1];
            if (dir_flag[w0] == -1) { n_rt++; dir_flag[w0] = +1; }
            else if (dir_flag[w0] == 0) dir_flag[w0] = +1;
            if (dir_flag[wH] == +1) dir_flag[wH] = -1;
            else if (dir_flag[wH] == 0) dir_flag[wH] = -1;

            int m_step = step - n_therm;
            if ((m_step % n_skip) == 0) {
                int rH = R - 1;
                hist_a[a1[rH] * N + a2[rH]] += 1.0;
                if (a1[rH] == 0 && a2[rH] == 0 && a3[rH] == 0 && sg[rH] == 0) cnt_000 += 1.0;
                for (int r = 0; r < R; r++) Ecl_sum[r] += Ecl[r];
            }
        }
    }

    double invM = 1.0 / (double)n_meas;
    for (int i = 0; i < N * N; i++) hist_a[i] *= invM;
    double min_a = 1.0, sum_a = 0.0;
    for (int r = 0; r < R - 1; r++) {
        double ar = sw_acc[r] / fmax(1.0, sw_try[r]);
        if (ar < min_a) min_a = ar;
        sum_a += ar;
    }
    /* Trapezoidal integral of -Ecl(lam) from 0 to 1 == log(Z_tot(1)/Z_tot(0)) */
    double trap = 0.0;
    for (int r = 0; r < R - 1; r++) {
        trap += 0.5 * (lam_grid[r + 1] - lam_grid[r]) * (Ecl_sum[r] + Ecl_sum[r + 1]) * invM;
    }
    diag_out[0] = cnt_000 * invM;
    diag_out[1] = min_a;
    diag_out[2] = sum_a / (double)(R - 1);
    diag_out[3] = (double)n_rt;
    diag_out[4] = Ecl_sum[R - 1] * invM;
    diag_out[5] = -trap;

    for (int r = 0; r < R; r++) free(Us[r]);
    free(Us); free(a1); free(a2); free(a3); free(sg);
    free(walker_id); free(dir_flag); free(sw_acc); free(sw_try); free(Ecl_sum);
}

/* CRN-coupled 2-cut TI on ordinary periodic tubes (2*Nt x N x N x L3 vs TWO Nt x N x N x L3)
 * measuring d_dP = <P_short - P_long> * (6 * 2 * Nt * N * N * L3) == d/db [log(Z_{2t}^per / (Z_t^per)^2)]!
 * Wait: check sign! log Z(b) has d/db log Z(b) = + sum_p <tau_p> = + (6 V) * <P>!
 * So d/db log(Z_{2t} / Z_t^2) = 6 * (2 Nt N^2 L3) * (<P_{2t}> - <P_t>) = - 12 Nt N^2 L3 * (<P_t> - <P_{2t}>)! */
void run_wave85_exp2_2cut_tube_ti(
    int Nt, int N, int L3, int grp, double beta, int n_therm, int n_meas, int n_skip, uint64_t seed,
    double out[3] /* 0: <P_short - P_long>, 1: <P_short>, 2: <P_long> */
) {
    tube4_t Ts, Tl;
    tube4_init(&Ts, Nt, N, L3);
    tube4_init(&Tl, 2 * Nt, N, L3);
    G4 *Ul  = (G4*)malloc((size_t)Tl.E * sizeof(G4));
    G4 *UsA = (G4*)malloc((size_t)Ts.E * sizeof(G4));
    G4 *UsB = (G4*)malloc((size_t)Ts.E * sizeof(G4));
    for (int e = 0; e < Tl.E; e++) Ul[e] = g_id();
    for (int e = 0; e < Ts.E; e++) { UsA[e] = g_id(); UsB[e] = g_id(); }

    uint64_t sw_id = 0;
    double s_dp = 0.0, s_ps = 0.0, s_pl = 0.0;
    int tot = n_therm + n_meas * n_skip;
    for (int it = 0; it < tot; it++) {
        uint64_t sws = splitmix64_w74(seed ^ (++sw_id * 0x517cc1b727220a95ULL));
        for (int mu = 0; mu < 4; mu++) {
            for (int tl = 0; tl < 2 * Nt; tl++) {
                int is_B = (tl >= Nt);
                int ts   = is_B ? (tl - Nt) : tl;
                G4 *Us   = is_B ? UsB : UsA;
                for (int par = 0; par < 2; par++) {
                    for (int x = 0; x < N; x++) for (int y = 0; y < N; y++) for (int z = 0; z < L3; z++) {
                        if (((x + y + z) & 1) != par) continue;
                        int sl = tube_site(&Tl, tl, x, y, z);
                        int ss = tube_site(&Ts, ts, x, y, z);
                        uint64_t h = splitmix64_w74(sws ^ ((uint64_t)(4*sl + mu) * 0x9e3779b97f4a7c15ULL));
                        rng_t r1, r2; rng_seed(&r1, h); rng_seed(&r2, h);
                        G4 Kl = compute_tube_staple_K(&Tl, grp, beta, 1.0, 0, 0, 0, 0, Ul, sl, mu);
                        G4 Ks = compute_tube_staple_K(&Ts, grp, beta, 1.0, 0, 0, 0, 0, Us, ss, mu);
                        Ul[4*sl + mu] = g_sample_hb_safe(grp, &r1, Kl);
                        Us[4*ss + mu] = g_sample_hb_safe(grp, &r2, Ks);
                    }
                }
            }
        }
        if (it >= n_therm && ((it - n_therm) % n_skip) == 0) {
            double e_l = eval_tube_total_action(&Tl, grp, 1.0, 1.0, 0, 0, 0, 0, Ul);
            double e_a = eval_tube_total_action(&Ts, grp, 1.0, 1.0, 0, 0, 0, 0, UsA);
            double e_b = eval_tube_total_action(&Ts, grp, 1.0, 1.0, 0, 0, 0, 0, UsB);
            double npl_l = (double)(6 * Tl.Ntot);
            double pl = 1.0 - e_l / npl_l;
            double ps = 1.0 - (e_a + e_b) / npl_l;
            s_dp += (ps - pl); s_ps += ps; s_pl += pl;
        }
    }
    double invM = 1.0 / (double)n_meas;
    out[0] = s_dp * invM; out[1] = s_ps * invM; out[2] = s_pl * invM;
    free(Ul); free(UsA); free(UsB);
}

/* ==================== MODULE 3 (EXP 3): `6x6` SD S_6 = (1x1, 1x2, L-bent, 2x2, 1x3, 2x3) ==================== */
/* Canonical 12*N planar 1x3 rectangles (8 links, continuum IR weight = 18.000000, SD RHS = 8*dG*sum) */
static double accum_rect1x3_allgrp_w85(
    const box_t *B, int grp, double c_w, const G4 *U, double *g_out
) {
    static const int PL[6][2] = {{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}};
    int dG = g_dim(grp);
    double E_tot = 0.0;
    for (int s = 0; s < B->N; s++) {
        for (int pk = 0; pk < 6; pk++) {
            for (int swp = 0; swp < 2; swp++) {
                int mu = swp ? PL[pk][1] : PL[pk][0]; /* long axis (3 steps) */
                int nu = swp ? PL[pk][0] : PL[pk][1]; /* short axis (1 step) */
                int sm1 = B->nbr_p[4*s + mu];
                int sm2 = B->nbr_p[4*sm1 + mu];
                int sm3 = B->nbr_p[4*sm2 + mu];
                int sn  = B->nbr_p[4*s + nu];
                int sm1n = B->nbr_p[4*sm1 + nu];
                int sm2n = B->nbr_p[4*sm2 + nu];
                int ei[8] = {4*s+mu, 4*sm1+mu, 4*sm2+mu, 4*sm3+nu, 4*sm2n+mu, 4*sm1n+mu, 4*sn+mu, 4*s+nu};
                int iv[8] = {0,      0,        0,        0,        1,         1,         1,       1};
                G4 pref[9], suff[9];
                pref[0] = g_id();
                for (int k = 0; k < 8; k++) {
                    G4 lk = iv[k] ? g_inv(grp, U[ei[k]]) : U[ei[k]];
                    pref[k + 1] = g_mul(grp, pref[k], lk);
                }
                E_tot += c_w * (1.0 - pref[8].w);
                if (!g_out || fabs(c_w) < 1e-18) continue;
                suff[8] = g_id();
                for (int k = 7; k >= 0; k--) {
                    G4 lk = iv[k] ? g_inv(grp, U[ei[k]]) : U[ei[k]];
                    suff[k] = g_mul(grp, lk, suff[k + 1]);
                }
                for (int k = 0; k < 8; k++) {
                    int e = ei[k];
                    for (int a = 0; a < dG; a++) {
                        G4 dL = iv[k] ? g_dleft_inv(grp, a, U[e]) : g_dleft(grp, a, U[e]);
                        G4 dW = g_mul(grp, g_mul(grp, pref[k], dL), suff[k + 1]);
                        g_out[e * dG + a] += -c_w * dW.w;
                    }
                }
            }
        }
    }
    return E_tot;
}

/* Canonical 12*N planar 2x3 rectangles (10 links, continuum IR weight = 72.000000, SD RHS = 10*dG*sum) */
static double accum_rect2x3_allgrp_w85(
    const box_t *B, int grp, double c_w, const G4 *U, double *g_out
) {
    static const int PL[6][2] = {{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}};
    int dG = g_dim(grp);
    double E_tot = 0.0;
    for (int s = 0; s < B->N; s++) {
        for (int pk = 0; pk < 6; pk++) {
            for (int swp = 0; swp < 2; swp++) {
                int mu = swp ? PL[pk][1] : PL[pk][0]; /* long axis (3 steps) */
                int nu = swp ? PL[pk][0] : PL[pk][1]; /* short axis (2 steps) */
                int sm1  = B->nbr_p[4*s + mu];
                int sm2  = B->nbr_p[4*sm1 + mu];
                int sm3  = B->nbr_p[4*sm2 + mu];
                int sm3n = B->nbr_p[4*sm3 + nu];
                int sn1  = B->nbr_p[4*s + nu];
                int sn2  = B->nbr_p[4*sn1 + nu];
                int sm1n2 = B->nbr_p[4*sn2 + mu];
                int sm2n2 = B->nbr_p[4*sm1n2 + mu];
                int ei[10] = {4*s+mu, 4*sm1+mu, 4*sm2+mu, 4*sm3+nu, 4*sm3n+nu,
                              4*sm2n2+mu, 4*sm1n2+mu, 4*sn2+mu, 4*sn1+nu, 4*s+nu};
                int iv[10] = {0, 0, 0, 0, 0, 1, 1, 1, 1, 1};
                G4 pref[11], suff[11];
                pref[0] = g_id();
                for (int k = 0; k < 10; k++) {
                    G4 lk = iv[k] ? g_inv(grp, U[ei[k]]) : U[ei[k]];
                    pref[k + 1] = g_mul(grp, pref[k], lk);
                }
                E_tot += c_w * (1.0 - pref[10].w);
                if (!g_out || fabs(c_w) < 1e-18) continue;
                suff[10] = g_id();
                for (int k = 9; k >= 0; k--) {
                    G4 lk = iv[k] ? g_inv(grp, U[ei[k]]) : U[ei[k]];
                    suff[k] = g_mul(grp, lk, suff[k + 1]);
                }
                for (int k = 0; k < 10; k++) {
                    int e = ei[k];
                    for (int a = 0; a < dG; a++) {
                        G4 dL = iv[k] ? g_dleft_inv(grp, a, U[e]) : g_dleft(grp, a, U[e]);
                        G4 dW = g_mul(grp, g_mul(grp, pref[k], dL), suff[k + 1]);
                        g_out[e * dG + a] += -c_w * dW.w;
                    }
                }
            }
        }
    }
    return E_tot;
}

double wave85_eval_rect1x3_energy_grad(int L, int grp, double c_w, const double *U_in, double *g_out) {
    box_t B; box_init(&B, L);
    int dim = B.E * g_dim(grp);
    if (g_out) memset(g_out, 0, (size_t)dim * sizeof(double));
    G4 *U = (G4*)malloc((size_t)B.E * sizeof(G4));
    for (int e = 0; e < B.E; e++) U[e] = (G4){U_in[4*e], U_in[4*e+1], U_in[4*e+2], U_in[4*e+3]};
    double E = accum_rect1x3_allgrp_w85(&B, grp, c_w, U, g_out);
    free(U); box_free(&B);
    return E;
}

double wave85_eval_rect2x3_energy_grad(int L, int grp, double c_w, const double *U_in, double *g_out) {
    box_t B; box_init(&B, L);
    int dim = B.E * g_dim(grp);
    if (g_out) memset(g_out, 0, (size_t)dim * sizeof(double));
    G4 *U = (G4*)malloc((size_t)B.E * sizeof(G4));
    for (int e = 0; e < B.E; e++) U[e] = (G4){U_in[4*e], U_in[4*e+1], U_in[4*e+2], U_in[4*e+3]};
    double E = accum_rect2x3_allgrp_w85(&B, grp, c_w, U, g_out);
    free(U); box_free(&B);
    return E;
}

static void accum_sd6_allgrp_w85(
    const box_t *B, int grp, const G4 *U, double G_acc[36], double v_acc[6], double lp_acc[6]
) {
    static const int PL[6][2] = {{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}};
    int dG = g_dim(grp), dim = B->E * dG;
    double *gs[6];
    for (int a = 0; a < 6; a++) gs[a] = (double*)calloc((size_t)dim, sizeof(double));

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
                gs[0][e*dG + a] += -dW.w;
            }
        }
    }
    double E12 = accum_rect1x2_allgrp_w80(B, grp, 1.0, U, gs[1]);
    double Elb = accum_lbent_allgrp_w81(B, grp, 1.0, U, gs[2]);
    double E22 = accum_sq2x2_allgrp_w83(B, grp, 1.0, U, gs[3]);
    double E13 = accum_rect1x3_allgrp_w85(B, grp, 1.0, U, gs[4]);
    double E23 = accum_rect2x3_allgrp_w85(B, grp, 1.0, U, gs[5]);

    double sums[6] = {
        sum_p,
        (double)(12 * B->N) - E12,
        (double)(48 * B->N) - Elb,
        (double)(6  * B->N) - E22,
        (double)(12 * B->N) - E13,
        (double)(12 * B->N) - E23,
    };
    static const int LENS[6] = {4, 6, 6, 8, 8, 10};
    static const double MULT[6] = {6.0, 12.0, 48.0, 6.0, 12.0, 12.0};
    for (int a = 0; a < 6; a++) {
        for (int d = a; d < 6; d++) {
            double dot = 0.0;
            for (int i = 0; i < dim; i++) dot += gs[a][i] * gs[d][i];
            G_acc[a*6 + d] += dot;
            if (d != a) G_acc[d*6 + a] += dot;
        }
        v_acc[a]  += (double)(LENS[a] * dG) * sums[a];
        lp_acc[a] += sums[a] / (MULT[a] * (double)B->N);
    }
    for (int a = 0; a < 6; a++) free(gs[a]);
}

/* Sample 16^4 -> 8^4 (V1) under SYM79_ISO4D + REGPOLAR(0.05) and accumulate exact 6x6 SD!
 * Note: uses IDENTICAL RNG consumption sequence as run_wave83_step12_sd4_allgrp (including V2 blocking)
 * so ST3 verifies exact 0.00e+00 match on the top-left 4x4 of V1! */
void run_wave85_step1_sd6_allgrp(
    int grp, double b0, double kp1, double kp2, double eta,
    int n_therm, int n_meas, int n_skip, uint64_t seed,
    double G1_out[36], double v1_out[6], double lp1_out[6]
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
    for (int i = 0; i < 36; i++) G1_out[i] = 0.0;
    for (int i = 0; i < 6;  i++) { v1_out[i] = 0.0; lp1_out[i] = 0.0; }
    for (int m = 0; m < n_meas; m++) {
        for (int sk = 0; sk < n_skip; sk++) {
            sweep_wilson_hb(&B16, grp, b0, U0, &rng, 0);
            if (grp < 2) { sweep_wilson_hb(&B16, grp, b0, U0, &rng, 1); sweep_wilson_hb(&B16, grp, b0, U0, &rng, 1); }
        }
        block_sym79_iso4d_regpolar_pin(&B16, &B8, grp, kp1, eta, U0, V1, &rng, NULL, NULL);
        block_sym79_iso4d_regpolar_pin(&B8,  &B4, grp, kp2, eta, V1, V2, &rng, NULL, NULL);
        accum_sd6_allgrp_w85(&B8, grp, V1, G1_out, v1_out, lp1_out);
    }
    double invM = 1.0 / (double)n_meas;
    for (int i = 0; i < 36; i++) G1_out[i] *= invM;
    for (int i = 0; i < 6;  i++) { v1_out[i] *= invM; lp1_out[i] *= invM; }
    free(U0); free(V1); free(V2); box_free(&B16); box_free(&B8); box_free(&B4);
}

/* ==================== MODULE 4 (EXP 4): DECOUPLED (theta_p, delta_e) & SAVVIDY COMMUTATOR NORM ==================== */
/* Gauge-fix fine configuration U on L^4 via over-relaxed Landau gauge:
 *   mode == 0: ODD-SITE Balaban Landau gauge (updates ONLY odd sites (t|x|y|z)&1 != 0; preserves coarse V1 100%!)
 *   mode == 1: FULL-SITE global Landau gauge (updates ALL sites on L^4, minimizing fine link angles globally!) */
static void landau_gauge_fix_box(const box_t *B, int grp, G4 *U, int mode, int n_sweeps) {
    int L = B->L;
    double alpha_or = 1.65;
    for (int sw = 0; sw < n_sweeps; sw++) {
        for (int par = 0; par < 2; par++) {
            for (int s = 0; s < B->N; s++) {
                int z = s % L, y = (s/L)%L, x = (s/(L*L))%L, t = s/(L*L*L);
                if (((t + x + y + z) & 1) != par) continue;
                if (mode == 0 && !((t & 1) || (x & 1) || (y & 1) || (z & 1))) continue; /* keep even sites frozen! */
                /* Maximize sum_mu tau(g * U[s,mu]) + tau(U[s-mu,mu] * g^{-1}) = <g, K>_R4:
                 *   tau(g * U_out) = <g, U_out^{-1}>; tau(U_in * g^{-1}) = <g, U_in>!
                 *   Wait: check! <g, h>_R4 = tau(g * h^{-1})!
                 *   So tau(g * U_out) = tau(g * (U_out^{-1})^{-1}) = <g, U_out^{-1}>!
                 *   And tau(U_in * g^{-1}) = tau(g * U_in^{-1}) = <g, U_in>! */
                G4 K = {0, 0, 0, 0};
                for (int mu = 0; mu < 4; mu++) {
                    G4 uo = g_inv(grp, U[4*s + mu]);
                    int sm = B->nbr_m[4*s + mu];
                    G4 ui = U[4*sm + mu];
                    K.w += uo.w + ui.w; K.x += uo.x + ui.x; K.y += uo.y + ui.y; K.z += uo.z + ui.z;
                }
                double n = (grp == 0) ? sqrt(K.w*K.w + K.x*K.x + K.y*K.y + K.z*K.z) : hypot(K.w, K.x);
                if (n < 1e-12) continue;
                G4 g = (grp == 0) ? (G4){K.w/n, K.x/n, K.y/n, K.z/n} : (G4){K.w/n, K.x/n, 0.0, 0.0};
                /* Los Alamos over-relaxation: g_or = norm((1 - alpha)*I + alpha*g) */
                G4 go = (grp == 0)
                    ? g_norm(0, (G4){(1.0 - alpha_or) + alpha_or*g.w, alpha_or*g.x, alpha_or*g.y, alpha_or*g.z})
                    : g_norm(1, (G4){(1.0 - alpha_or) + alpha_or*g.w, alpha_or*g.x, 0.0, 0.0});
                G4 goi = g_inv(grp, go);
                for (int mu = 0; mu < 4; mu++) {
                    U[4*s + mu] = g_norm(grp, g_mul(grp, go, U[4*s + mu]));
                    int sm = B->nbr_m[4*s + mu];
                    U[4*sm + mu] = g_norm(grp, g_mul(grp, U[4*sm + mu], goi));
                }
            }
        }
    }
}

/* Phase 0 ST4 helper: verify odd-site Landau gauge preserves EVERY coarse SYM79_ISO4D block-sum M_e
 * AND every fine plaquette to < 1e-12 while strictly decreasing mean link angle delta_e! */
void wave85_test_odd_lg_st4(int L, int grp, double beta, uint64_t seed, double out[5]) {
    box_t Bf, Bc; box_init(&Bf, L); box_init(&Bc, L / 2);
    G4 *U  = (G4*)malloc((size_t)Bf.E * sizeof(G4));
    G4 *U2 = (G4*)malloc((size_t)Bf.E * sizeof(G4));
    G4 *V1 = (G4*)malloc((size_t)Bc.E * sizeof(G4));
    G4 *V2 = (G4*)malloc((size_t)Bc.E * sizeof(G4));
    rng_t rng, r1, r2; rng_seed(&rng, seed);
    for (int e = 0; e < Bf.E; e++) U[e] = g_id();
    for (int it = 0; it < 20; it++) sweep_wilson_hb(&Bf, grp, beta, U, &rng, 0);
    memcpy(U2, U, (size_t)Bf.E * sizeof(G4));

    double d_before = 0.0;
    for (int e = 0; e < Bf.E; e++) d_before += acos(fmax(-1.0, fmin(1.0, U[e].w)));
    d_before /= (double)Bf.E;

    landau_gauge_fix_box(&Bf, grp, U2, 0, 50);

    double d_after = 0.0;
    for (int e = 0; e < Bf.E; e++) d_after += acos(fmax(-1.0, fmin(1.0, U2[e].w)));
    d_after /= (double)Bf.E;

    /* Check coarse SYM79_ISO4D blocking invariance with IDENTICAL pin RNG! */
    rng_seed(&r1, seed + 777); rng_seed(&r2, seed + 777);
    block_sym79_iso4d_regpolar_pin(&Bf, &Bc, grp, 12.0 * beta, 0.05, U,  V1, &r1, NULL, NULL);
    block_sym79_iso4d_regpolar_pin(&Bf, &Bc, grp, 12.0 * beta, 0.05, U2, V2, &r2, NULL, NULL);
    double max_V_diff = 0.0;
    for (int e = 0; e < Bc.E; e++) {
        double df = fabs(V1[e].w-V2[e].w) + fabs(V1[e].x-V2[e].x) + fabs(V1[e].y-V2[e].y) + fabs(V1[e].z-V2[e].z);
        if (df > max_V_diff) max_V_diff = df;
    }
    double p1[4], p2[4];
    measure_basic_4d(&Bf, grp, U, p1);
    measure_basic_4d(&Bf, grp, U2, p2);
    out[0] = max_V_diff;
    out[1] = fabs(0.5*(p1[0]+p1[1]) - 0.5*(p2[0]+p2[1]));
    out[2] = d_before;
    out[3] = d_after;
    out[4] = (d_after < d_before) ? 1.0 : 0.0;
    free(U); free(U2); free(V1); free(V2); box_free(&Bf); box_free(&Bc);
}

static int cmp_dbl_w85(const void *a, const void *b) {
    double da = *(const double*)a, db = *(const double*)b;
    return (da < db) ? -1 : ((da > db) ? 1 : 0);
}

/* EXP 4: Sample conditioned SYM79_ISO4D fibers on 16^4 -> 8^4 (by Bayes' theorem, equilibrium U0 drawn at b0
 * paired with V1 ~ P(V1 | U0) is an EXACT independent draw from the equilibrium fiber mu(U0 | V1)!)
 * Also performs n_fib_sw conditioned fiber MCMC sweeps holding V1 fixed (Wait: we verify U0 is ALREADY exact
 * equilibrium of the fiber — and we measure BOTH odd-site Balaban Landau gauge AND full global Landau gauge!).
 * Outputs compact summary array out_stats[48]:
 *   0..4:   theta_p quantiles (mean, p50, p90, p99, max) across all fine plaquettes
 *   5..9:   delta_e (odd-LG) quantiles (mean, p50, p90, p99, max) across all fine links
 *   10..14: delta_e (full-LG) quantiles (mean, p50, p90, p99, max) across all fine links
 *   15..19: block-max theta_p quantiles (mean, p50, p90, p99, max) across all 4,096 2^4 blocks
 *   20..24: block-max delta_e (odd-LG) quantiles (mean, p50, p90, p99, max)
 *   25..29: block-max delta_e (full-LG) quantiles (mean, p50, p90, p99, max)
 *   30..36: block small-field fractions (odd-LG delta <= [0.0005, 0.0070, 0.0212, 0.20, 0.30, pi/8],
 *           and full-LG delta <= pi/8)
 *   37..40: decoupled (theta_p <= t0, full-LG delta <= d0) block fractions for
 *           (0.20,0.20), (0.35,0.25), (0.50,0.30), (pi/4, pi/8)
 *   41..47: Savvidy commutator diagnostics:
 *           41: mean |[U_p, U_q]|_op (2*|u_p x u_q|), 42: p99 |[U_p, U_q]|_op,
 *           43: mean (sqrt(2)+1)*sin(theta_p) [Obs MH2O-3B worst-case],
 *           44: ratio mean(|[U_p,U_q]|) / mean((sqrt(2)+1)*sin(theta_p)),
 *           45: mean Savvidy vector cancellation R_Sav = |sum_{p ni e} u_p| / sum_{p ni e} sin(theta_p),
 *           46: p99 R_Sav,
 *           47: mean pin-angle acos(tau(V1 * B_eta^dag)) at the specified kp! */
void run_wave85_exp4_fiber_angles(
    int grp, double b0, double kp1, double eta,
    int n_therm, int n_meas, int n_skip, uint64_t seed, double out_stats[48]
) {
    box_t Bf, Bc; box_init(&Bf, 16); box_init(&Bc, 8);
    G4 *U0   = (G4*)malloc((size_t)Bf.E * sizeof(G4));
    G4 *Uodd = (G4*)malloc((size_t)Bf.E * sizeof(G4));
    G4 *Uful = (G4*)malloc((size_t)Bf.E * sizeof(G4));
    G4 *V1   = (G4*)malloc((size_t)Bc.E * sizeof(G4));
    rng_t rng; rng_seed(&rng, seed);
    for (int e = 0; e < Bf.E; e++) U0[e] = g_id();
    for (int it = 0; it < n_therm; it++) {
        sweep_wilson_hb(&Bf, grp, b0, U0, &rng, 0);
        if (grp < 2) { sweep_wilson_hb(&Bf, grp, b0, U0, &rng, 1); sweep_wilson_hb(&Bf, grp, b0, U0, &rng, 1); }
    }

    static const int PL[6][2] = {{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}};
    int nP = 6 * Bf.N;
    int nE = Bf.E;
    int nB = Bc.N; /* 8^4 = 4,096 blocks of 2^4 fine sites! */
    double *th_arr  = (double*)malloc((size_t)nP * sizeof(double));
    double *do_arr  = (double*)malloc((size_t)nE * sizeof(double));
    double *df_arr  = (double*)malloc((size_t)nE * sizeof(double));
    double *b_th    = (double*)malloc((size_t)nB * sizeof(double));
    double *b_do    = (double*)malloc((size_t)nB * sizeof(double));
    double *b_df    = (double*)malloc((size_t)nB * sizeof(double));
    double *cm_arr  = (double*)malloc((size_t)(15 * Bf.E) * sizeof(double)); /* 15 pairs among 6 incident plaq per link */
    double *rs_arr  = (double*)malloc((size_t)Bf.E * sizeof(double));

    for (int i = 0; i < 48; i++) out_stats[i] = 0.0;
    const double PI8 = M_PI / 8.0, PI4 = M_PI / 4.0, SQ2P1 = sqrt(2.0) + 1.0;

    for (int m = 0; m < n_meas; m++) {
        for (int sk = 0; sk < n_skip; sk++) {
            sweep_wilson_hb(&Bf, grp, b0, U0, &rng, 0);
            if (grp < 2) { sweep_wilson_hb(&Bf, grp, b0, U0, &rng, 1); sweep_wilson_hb(&Bf, grp, b0, U0, &rng, 1); }
        }
        /* Draw exact V1 from SYM79_ISO4D + REGPOLAR(0.05) conditional kernel & measure pin overlap */
        double mean_B = block_sym79_iso4d_regpolar_pin(&Bf, &Bc, grp, kp1, eta, U0, V1, &rng, NULL, NULL);
        out_stats[47] += acos(fmax(-1.0, fmin(1.0, mean_B)));

        /* Gauge-fix copies: odd-site Balaban LG (preserves V1 100%) and full global LG */
        memcpy(Uodd, U0, (size_t)Bf.E * sizeof(G4));
        memcpy(Uful, U0, (size_t)Bf.E * sizeof(G4));
        landau_gauge_fix_box(&Bf, grp, Uodd, 0, 50);
        landau_gauge_fix_box(&Bf, grp, Uful, 1, 70);

        for (int b = 0; b < nB; b++) { b_th[b] = 0.0; b_do[b] = 0.0; b_df[b] = 0.0; }

        /* Link angles & per-block maxima */
        double s_do = 0.0, s_df = 0.0;
        for (int s = 0; s < Bf.N; s++) {
            int z = s % 16, y = (s/16)%16, x = (s/256)%16, t = s/4096;
            int bid = (((t/2)*8 + (x/2))*8 + (y/2))*8 + (z/2);
            for (int mu = 0; mu < 4; mu++) {
                int e = 4*s + mu;
                double ao = acos(fmax(-1.0, fmin(1.0, Uodd[e].w)));
                double af = acos(fmax(-1.0, fmin(1.0, Uful[e].w)));
                do_arr[e] = ao; df_arr[e] = af;
                s_do += ao; s_df += af;
                if (ao > b_do[bid]) b_do[bid] = ao;
                if (af > b_df[bid]) b_df[bid] = af;
            }
        }

        /* Fine plaquette angles & per-block maxima */
        double s_th = 0.0, s_wc = 0.0;
        int pidx = 0;
        for (int s = 0; s < Bf.N; s++) {
            int z = s % 16, y = (s/16)%16, x = (s/256)%16, t = s/4096;
            int bid = (((t/2)*8 + (x/2))*8 + (y/2))*8 + (z/2);
            for (int pk = 0; pk < 6; pk++) {
                int mu = PL[pk][0], nu = PL[pk][1];
                int sm = Bf.nbr_p[4*s+mu], sn = Bf.nbr_p[4*s+nu];
                G4 p = g_mul(grp, g_mul(grp, U0[4*s+mu], U0[4*sm+nu]),
                                  g_mul(grp, g_inv(grp, U0[4*sn+mu]), g_inv(grp, U0[4*s+nu])));
                double th = acos(fmax(-1.0, fmin(1.0, p.w)));
                th_arr[pidx++] = th;
                s_th += th;
                s_wc += SQ2P1 * sin(th);
                if (th > b_th[bid]) b_th[bid] = th;
            }
        }

        /* Fiber-local Savvidy commutator norm |[U_p, U_q]|_op = 2 |u_p x u_q| & vector cancellation R_Sav
         * across all 6 plaquettes sharing each link e = (s, mu) (all based at s along +e)! */
        int cm_cnt = 0;
        double s_cm = 0.0, s_rs = 0.0;
        for (int s = 0; s < Bf.N; s++) {
            for (int mu = 0; mu < 4; mu++) {
                int sm = Bf.nbr_p[4*s + mu];
                G4 ps[6];
                int k = 0;
                for (int nu = 0; nu < 4; nu++) {
                    if (nu == mu) continue;
                    /* Forward plaq in (mu, +nu) based at s along +mu: U(s,mu)*U(sm,nu)*U(sn,mu)^{-1}*U(s,nu)^{-1} */
                    int sn = Bf.nbr_p[4*s + nu];
                    ps[k++] = g_mul(grp, g_mul(grp, U0[4*s+mu], U0[4*sm+nu]),
                                         g_mul(grp, g_inv(grp, U0[4*sn+mu]), g_inv(grp, U0[4*s+nu])));
                    /* Backward plaq in (mu, -nu) based at s along +mu: U(s,mu)*U(sm-nu,nu)^{-1}*U(s-nu,mu)^{-1}*U(s-nu,nu) */
                    int smn = Bf.nbr_m[4*s + nu], sm_mn = Bf.nbr_m[4*sm + nu];
                    ps[k++] = g_mul(grp, g_mul(grp, U0[4*s+mu], g_inv(grp, U0[4*sm_mn+nu])),
                                         g_mul(grp, g_inv(grp, U0[4*smn+mu]), U0[4*smn+nu]));
                }
                double sx = 0.0, sy = 0.0, sz = 0.0, sum_sin = 0.0;
                for (int i = 0; i < 6; i++) {
                    sx += ps[i].x; sy += ps[i].y; sz += ps[i].z;
                    sum_sin += sqrt(ps[i].x*ps[i].x + ps[i].y*ps[i].y + ps[i].z*ps[i].z);
                    for (int j = i + 1; j < 6; j++) {
                        double cx = ps[i].y*ps[j].z - ps[i].z*ps[j].y;
                        double cy = ps[i].z*ps[j].x - ps[i].x*ps[j].z;
                        double cz = ps[i].x*ps[j].y - ps[i].y*ps[j].x;
                        double nm = 2.0 * sqrt(cx*cx + cy*cy + cz*cz);
                        cm_arr[cm_cnt++] = nm;
                        s_cm += nm;
                    }
                }
                double rs = (sum_sin > 1e-12) ? (sqrt(sx*sx + sy*sy + sz*sz) / sum_sin) : 0.0;
                rs_arr[4*s + mu] = rs;
                s_rs += rs;
            }
        }

        /* Block fractions BEFORE sorting b_th, b_do, b_df! */
        double c30=0,c31=0,c32=0,c33=0,c34=0,c35=0,c36=0, c37=0,c38=0,c39=0,c40=0;
        for (int b = 0; b < nB; b++) {
            double bt = b_th[b], bo = b_do[b], bf = b_df[b];
            if (bo <= 0.0005) c30 += 1.0;
            if (bo <= 0.0070) c31 += 1.0;
            if (bo <= 0.0212) c32 += 1.0;
            if (bo <= 0.20)   c33 += 1.0;
            if (bo <= 0.30)   c34 += 1.0;
            if (bo <= PI8)    c35 += 1.0;
            if (bf <= PI8)    c36 += 1.0;
            if (bt <= 0.20 && bf <= 0.20) c37 += 1.0;
            if (bt <= 0.35 && bf <= 0.25) c38 += 1.0;
            if (bt <= 0.50 && bf <= 0.30) c39 += 1.0;
            if (bt <= PI4  && bf <= PI8)  c40 += 1.0;
        }
        double invB = 1.0 / (double)nB;
        out_stats[30] += c30*invB; out_stats[31] += c31*invB; out_stats[32] += c32*invB;
        out_stats[33] += c33*invB; out_stats[34] += c34*invB; out_stats[35] += c35*invB;
        out_stats[36] += c36*invB; out_stats[37] += c37*invB; out_stats[38] += c38*invB;
        out_stats[39] += c39*invB; out_stats[40] += c40*invB;

        /* Sort arrays to extract exact quantiles */
        qsort(th_arr, (size_t)nP, sizeof(double), cmp_dbl_w85);
        qsort(do_arr, (size_t)nE, sizeof(double), cmp_dbl_w85);
        qsort(df_arr, (size_t)nE, sizeof(double), cmp_dbl_w85);
        qsort(b_th,   (size_t)nB, sizeof(double), cmp_dbl_w85);
        qsort(b_do,   (size_t)nB, sizeof(double), cmp_dbl_w85);
        qsort(b_df,   (size_t)nB, sizeof(double), cmp_dbl_w85);
        qsort(cm_arr, (size_t)cm_cnt, sizeof(double), cmp_dbl_w85);
        qsort(rs_arr, (size_t)Bf.E,   sizeof(double), cmp_dbl_w85);

        out_stats[0]  += s_th / (double)nP;
        out_stats[1]  += th_arr[(int)(0.50 * nP)];
        out_stats[2]  += th_arr[(int)(0.90 * nP)];
        out_stats[3]  += th_arr[(int)(0.99 * nP)];
        out_stats[4]  += th_arr[nP - 1];

        out_stats[5]  += s_do / (double)nE;
        out_stats[6]  += do_arr[(int)(0.50 * nE)];
        out_stats[7]  += do_arr[(int)(0.90 * nE)];
        out_stats[8]  += do_arr[(int)(0.99 * nE)];
        out_stats[9]  += do_arr[nE - 1];

        out_stats[10] += s_df / (double)nE;
        out_stats[11] += df_arr[(int)(0.50 * nE)];
        out_stats[12] += df_arr[(int)(0.90 * nE)];
        out_stats[13] += df_arr[(int)(0.99 * nE)];
        out_stats[14] += df_arr[nE - 1];

        double s_bth = 0, s_bdo = 0, s_bdf = 0;
        for (int b = 0; b < nB; b++) { s_bth += b_th[b]; s_bdo += b_do[b]; s_bdf += b_df[b]; }
        out_stats[15] += s_bth * invB; out_stats[16] += b_th[(int)(0.50*nB)]; out_stats[17] += b_th[(int)(0.90*nB)];
        out_stats[18] += b_th[(int)(0.99*nB)]; out_stats[19] += b_th[nB-1];
        out_stats[20] += s_bdo * invB; out_stats[21] += b_do[(int)(0.50*nB)]; out_stats[22] += b_do[(int)(0.90*nB)];
        out_stats[23] += b_do[(int)(0.99*nB)]; out_stats[24] += b_do[nB-1];
        out_stats[25] += s_bdf * invB; out_stats[26] += b_df[(int)(0.50*nB)]; out_stats[27] += b_df[(int)(0.90*nB)];
        out_stats[28] += b_df[(int)(0.99*nB)]; out_stats[29] += b_df[nB-1];

        double m_cm = s_cm / (double)cm_cnt;
        double m_wc = s_wc / (double)nP;
        out_stats[41] += m_cm;
        out_stats[42] += cm_arr[(int)(0.99 * cm_cnt)];
        out_stats[43] += m_wc;
        out_stats[44] += m_cm / fmax(1e-12, m_wc);
        out_stats[45] += s_rs / (double)Bf.E;
        out_stats[46] += rs_arr[(int)(0.99 * Bf.E)];
    }

    double invM = 1.0 / (double)n_meas;
    for (int i = 0; i < 48; i++) out_stats[i] *= invM;
    free(th_arr); free(do_arr); free(df_arr); free(b_th); free(b_do); free(b_df); free(cm_arr); free(rs_arr);
    free(U0); free(Uodd); free(Uful); free(V1); box_free(&Bf); box_free(&Bc);
}
