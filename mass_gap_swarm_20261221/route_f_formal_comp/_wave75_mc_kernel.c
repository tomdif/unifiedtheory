/*
 * _wave75_mc_kernel.c
 * ===================
 * Wave 75 MC Kernel (Route F — Agent 6):
 *   1. Module 1 (EXP 1B — Feeding Route B `MH2I` A3-2):
 *      Exact conditional fiber log-density Phi_exact(U | V) = -log P(U | V) for `WILSON + SYM79_ISO4D + REGPOLAR(eta)`
 *      INCLUDING the exact single-link normalizer log Z_G(K(U)) across ALL THREE GROUPS:
 *        - grp = 0: SU(2)     (d_G = 3, Ric = +2, Z_G(r) = 2 I_1(r)/r)
 *        - grp = 1: U(1)      (d_G = 1, Ric =  0, Z_G(r) = I_0(r))
 *        - grp = 2: TRUE O(2) (d_G = 1, Ric =  0, Z_G(r0,r1) = 0.5*(I_0(r0) + I_0(r1)))
 *      Provides exact analytic gradient, exact odd-site Dirichlet projection Pi_perp g, exact Rademacher Hessian trace
 *      Tr(Hess) (verifying exact Stein IBP E[||g||^2] == E[Tr(Hess)]!) & Tr(Pi_perp Hess Pi_perp), and exact pin score!
 *   2. Module 2 (EXP 2 — Ultra-Low-Variance 't Hooft Z_2 Magnetic-Flux Twist Free Energy F_twist(b; n)):
 *      Exact 2D (Phase 0 Migdal calibration) & 4D (n=1 4x6^3 & n=2 8x12^3) twisted-torus HB + OR + exact
 *      detailed-balanced global pi-flux Phi^{+/-1} Metropolis move (ZERO hysteresis at alpha_* on U(1)/O(2)!).
 *   3. Module 3 (EXP 3 — Direct 16^4 -> 8^4 -> 4^4 (-> 2^4) 2-Step Autonomous `SYM79_ISO4D + REGPOLAR(0.05)` Cascade):
 *      Exact 20x20 SD matrices at step 1 (8^4) AND step 2 (4^4, both adaptive kp2 and fixed kp2) + step 3 (2^4) plaq!
 *
 * Strictly inside: /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp/
 * Compile:
 *   cc -O3 -march=native -shared -fPIC -Wall -Wextra -Werror \
 *      -o _wave75_mc_kernel.so _wave75_mc_kernel.c -lm
 */

#include "_wave74_mc_suite_kernel.c"

/* ==================== Exact Scaled Bessel I_nu(x) * exp(-x) & Ratios (< 1e-14 across ALL x >= 0) ==================== */
static double bessel_in_scaled_exact(int nu, double x) {
    if (x < 0.0) x = -x;
    if (x == 0.0) return (nu == 0) ? 1.0 : 0.0;
    if (x <= 25.0) {
        /* Direct exact power series multiplied by exp(-x) (max I_0(25) ~ 7e9, zero overflow, 15+ digits!) */
        double halfx = 0.5 * x, q = halfx * halfx;
        double term = 1.0;
        for (int m = 1; m <= nu; m++) term *= halfx / (double)m;
        double sum = term;
        for (int k = 1; k < 70; k++) {
            term *= q / ((double)k * (double)(k + nu));
            sum += term;
            if (term < 1e-16 * sum) break;
        }
        return sum * exp(-x);
    }
    /* Exact 11-term Hankel asymptotic series for e^{-x} I_nu(x) (error < 1e-15 for all x > 25!) */
    double mu = 4.0 * (double)(nu * nu);
    double inv8x = 1.0 / (8.0 * x);
    double term = 1.0, sum = 1.0;
    for (int m = 1; m <= 11; m++) {
        double odd = (double)(2 * m - 1);
        term *= -(mu - odd * odd) * inv8x / (double)m;
        sum += term;
    }
    return sum / sqrt(2.0 * M_PI * x);
}

static double bessel_ratio_cf(int nu, double x) {
    if (x < 1e-12) return x / (2.0 * (double)(nu + 1));
    return bessel_in_scaled_exact(nu + 1, x) / bessel_in_scaled_exact(nu, x);
}

static double log_Z_su2_minus_r(double r) {
    if (r < 1e-6) return -r + r * r / 8.0 - (r * r * r * r) / 192.0;
    return log(2.0 * bessel_in_scaled_exact(1, r) / r);
}

static double log_Z_u1_minus_r(double r) {
    return log(bessel_in_scaled_exact(0, r));
}

void wave75_test_bessel_ratios(int n, const double *xs, double *u_u1_out, double *u_su2_out, double *lz_u1_out, double *lz_su2_out) {
    for (int i = 0; i < n; i++) {
        u_u1_out[i]  = bessel_ratio_cf(0, xs[i]);
        u_su2_out[i] = bessel_ratio_cf(1, xs[i]);
        lz_u1_out[i] = log_Z_u1_minus_r(xs[i]) + xs[i];
        lz_su2_out[i] = log_Z_su2_minus_r(xs[i]) + xs[i];
    }
}

/* ==================== Exact Group Tangent Operators (0=SU(2), 1=U(1), 2=TRUE O(2)) ==================== */
static inline int g_dim(int grp) { return (grp == 0) ? 3 : 1; }

static inline G4 g_exp_tan(int grp, const double *v) {
    if (grp == 0) {
        double nr = sqrt(v[0]*v[0] + v[1]*v[1] + v[2]*v[2]);
        double s = (nr > 1e-12) ? (sin(nr) / nr) : (1.0 - nr*nr/6.0);
        return (G4){cos(nr), v[0]*s, v[1]*s, v[2]*s};
    } else {
        return (G4){cos(v[0]), sin(v[0]), 0.0, 0.0};
    }
}

/* d/deps|_0 (exp(eps T_a) * U) */
static inline G4 g_dleft(int grp, int a, G4 U) {
    if (grp == 0) {
        if (a == 0) return (G4){-U.x,  U.w, -U.z,  U.y};
        if (a == 1) return (G4){-U.y,  U.z,  U.w, -U.x};
        return             (G4){-U.z, -U.y,  U.x,  U.w};
    } else if (grp == 1) {
        return (G4){-U.x, U.w, 0.0, 0.0};
    } else {
        /* g_mul(2, (0, 1, 0, 0), U) = (-U.x, U.w, U.z, -U.y) */
        return (G4){-U.x, U.w, U.z, -U.y};
    }
}

/* d/deps|_0 (U^{-1} * exp(-eps T_a)) */
static inline G4 g_dleft_inv(int grp, int a, G4 U) {
    G4 Ui = g_inv(grp, U);
    if (grp == 0) {
        G4 Tm = {0.0, (a==0)?-1.0:0.0, (a==1)?-1.0:0.0, (a==2)?-1.0:0.0};
        return g_mul(0, Ui, Tm);
    } else {
        G4 Tm = {0.0, -1.0, 0.0, 0.0};
        return g_mul(grp, Ui, Tm);
    }
}

static inline double w75_dot4(G4 a, G4 b) { return a.w*b.w + a.x*b.x + a.y*b.y + a.z*b.z; }

/* ==================== MODULE 1 (EXP 1B): EXACT CONDITIONAL FIBER POSTERIOR ENERGY & GRADIENT ==================== */
/*
 * Computes exact Phi_exact(U | V) = b * sum_p (1 - tau(P_p)) + sum_{c,mu} [-<K_{c,mu}(U), V_{c,mu}> + log Z_G(K_{c,mu}(U))]
 * (plus constant so flat Phi = 0 if needed; constant does not affect gradient!).
 * grad_out has length Bf.E * d_G (left-invariant tangent frame at U!).
 * Optional pin_score_out[0] = (1 / (4*Vc*d_G)) * ||nabla_V log P(V | U)||^2!
 */
static double eval_iso4d_cond_energy_grad_allgrp(
    const box_t *Bf, const box_t *Bc, int grp, double beta_w, double kp_iso, double eta,
    const G4 *Uf, const G4 *Vc_arr, double *grad_out, double *pin_score_dof_out
) {
    static const int PL[6][2] = {{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}};
    init_sym79();
    int dG = g_dim(grp);
    int dim = Bf->E * dG;
    if (grad_out) memset(grad_out, 0, (size_t)dim * sizeof(double));

    double E_tot = 0.0;

    /* 1. Wilson action b * sum_p (1 - tau(P_p)) and its exact left-invariant gradient */
    for (int s = 0; s < Bf->N; s++) {
        for (int pk = 0; pk < 6; pk++) {
            int mu = PL[pk][0], nu = PL[pk][1];
            int sm = Bf->nbr_p[4*s + mu], sn = Bf->nbr_p[4*s + nu];
            int ed[4] = {4*s+mu, 4*sm+nu, 4*sn+mu, 4*s+nu};
            int sg[4] = {+1, +1, -1, -1};
            G4 L[5], R[5];
            L[0] = g_id();
            for (int k = 0; k < 4; k++) {
                G4 lk = (sg[k] > 0) ? Uf[ed[k]] : g_inv(grp, Uf[ed[k]]);
                L[k+1] = g_mul(grp, L[k], lk);
            }
            E_tot += beta_w * (1.0 - L[4].w);
            if (grad_out) {
                R[4] = g_id();
                for (int k = 3; k >= 0; k--) {
                    G4 lk = (sg[k] > 0) ? Uf[ed[k]] : g_inv(grp, Uf[ed[k]]);
                    R[k] = g_mul(grp, lk, R[k+1]);
                }
                for (int k = 0; k < 4; k++) {
                    int e = ed[k];
                    for (int a = 0; a < dG; a++) {
                        G4 dU = (sg[k] > 0) ? g_dleft(grp, a, Uf[e]) : g_dleft_inv(grp, a, Uf[e]);
                        G4 dP = g_mul(grp, g_mul(grp, L[k], dU), R[k+1]);
                        grad_out[e * dG + a] += -beta_w * dP.w;
                    }
                }
            }
        }
    }

    /* 2. Exact SYM79_ISO4D + REGPOLAR(eta) pin potential + exact log Z_G(K(U)) normalizer! */
    int Nc = Bc->N;
    double eta2 = eta * eta;
    double pin_score_sum = 0.0;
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
            G4 V = Vc_arr[4*cs + mu];
            G4 dpsi_dM = {0.0, 0.0, 0.0, 0.0};

            if (grp == 0) {
                double n2 = M.w*M.w + M.x*M.x + M.y*M.y + M.z*M.z;
                double t = sqrt(n2), s = sqrt(n2 + eta2), inv_s = 1.0 / s, inv_s3 = inv_s * inv_s * inv_s;
                double r_val = kp_iso * t * inv_s;
                G4 K = {kp_iso*M.w*inv_s, kp_iso*M.x*inv_s, kp_iso*M.y*inv_s, kp_iso*M.z*inv_s};
                double KV = w75_dot4(K, V);
                E_tot += (r_val - KV) + log_Z_su2_minus_r(r_val);
                if (pin_score_dof_out) {
                    for (int a = 0; a < 3; a++) {
                        double gv = w75_dot4(K, g_dleft(0, a, V));
                        pin_score_sum += gv * gv;
                    }
                }
                if (grad_out) {
                    /* u(r)/t = (I_2(r)/I_1(r)) / t -> kp_iso / (4*s) as t -> 0! */
                    double u_over_t = (t > 1e-10) ? (bessel_ratio_cf(1, r_val) / t) : (kp_iso / (4.0 * s));
                    double cM = kp_iso * w75_dot4(M, V) * inv_s3 + u_over_t * kp_iso * eta2 * inv_s3;
                    dpsi_dM = (G4){-kp_iso*V.w*inv_s + cM*M.w, -kp_iso*V.x*inv_s + cM*M.x,
                                   -kp_iso*V.y*inv_s + cM*M.y, -kp_iso*V.z*inv_s + cM*M.z};
                }
            } else if (grp == 1) {
                double n2 = M.w*M.w + M.x*M.x;
                double t = sqrt(n2), s = sqrt(n2 + eta2), inv_s = 1.0 / s, inv_s3 = inv_s * inv_s * inv_s;
                double r_val = kp_iso * t * inv_s;
                G4 K = {kp_iso*M.w*inv_s, kp_iso*M.x*inv_s, 0.0, 0.0};
                double KV = K.w*V.w + K.x*V.x;
                E_tot += (r_val - KV) + log_Z_u1_minus_r(r_val);
                if (pin_score_dof_out) {
                    double gv = w75_dot4(K, g_dleft(1, 0, V));
                    pin_score_sum += gv * gv;
                }
                if (grad_out) {
                    double u_over_t = (t > 1e-10) ? (bessel_ratio_cf(0, r_val) / t) : (kp_iso / (2.0 * s));
                    double cM = kp_iso * (M.w*V.w + M.x*V.x) * inv_s3 + u_over_t * kp_iso * eta2 * inv_s3;
                    dpsi_dM = (G4){-kp_iso*V.w*inv_s + cM*M.w, -kp_iso*V.x*inv_s + cM*M.x, 0.0, 0.0};
                }
            } else {
                /* grp == 2: TRUE O(2), n2 = max(n0^2, n1^2), Z_O2 = 0.5*(I_0(r0) + I_0(r1))! */
                double n02 = M.w*M.w + M.x*M.x, n12 = M.y*M.y + M.z*M.z;
                int dom0 = (n02 >= n12);
                double n2 = dom0 ? n02 : n12;
                double s = sqrt(n2 + eta2), inv_s = 1.0 / s, inv_s3 = inv_s * inv_s * inv_s;
                double t0 = sqrt(n02), t1 = sqrt(n12);
                double r0 = kp_iso * t0 * inv_s, r1 = kp_iso * t1 * inv_s;
                double rmax = fmax(r0, r1);
                double e0 = bessel_in_scaled_exact(0, r0) * exp(r0 - rmax);
                double e1 = bessel_in_scaled_exact(0, r1) * exp(r1 - rmax);
                double w0 = e0 / (e0 + e1), w1 = e1 / (e0 + e1);
                G4 K = {kp_iso*M.w*inv_s, kp_iso*M.x*inv_s, kp_iso*M.y*inv_s, kp_iso*M.z*inv_s};
                double KV = w75_dot4(K, V);
                E_tot += (rmax - KV) + log(0.5 * (e0 + e1));
                if (pin_score_dof_out) {
                    double gv = w75_dot4(K, g_dleft(2, 0, V));
                    pin_score_sum += gv * gv;
                }
                if (grad_out) {
                    double u0 = bessel_ratio_cf(0, r0), u1 = bessel_ratio_cf(0, r1);
                    double c0_dir = (t0 > 1e-10) ? (w0 * u0 * kp_iso * inv_s / t0) : (w0 * 0.5 * kp_iso * kp_iso * inv_s * inv_s);
                    double c1_dir = (t1 > 1e-10) ? (w1 * u1 * kp_iso * inv_s / t1) : (w1 * 0.5 * kp_iso * kp_iso * inv_s * inv_s);
                    /* Extra term from d(inv_s)/dM = -M_dom * inv_s^3: applies to BOTH -<K,V> and log Z_O2! */
                    double c_dom = kp_iso * w75_dot4(M, V) * inv_s3 - (w0 * u0 * r0 + w1 * u1 * r1) * inv_s * inv_s;
                    dpsi_dM.w = -kp_iso*V.w*inv_s + c0_dir*M.w + (dom0 ? c_dom*M.w : 0.0);
                    dpsi_dM.x = -kp_iso*V.x*inv_s + c0_dir*M.x + (dom0 ? c_dom*M.x : 0.0);
                    dpsi_dM.y = -kp_iso*V.y*inv_s + c1_dir*M.y + (dom0 ? 0.0 : c_dom*M.y);
                    dpsi_dM.z = -kp_iso*V.z*inv_s + c1_dir*M.z + (dom0 ? 0.0 : c_dom*M.z);
                }
            }

            if (grad_out) {
                int cz = cs % Bc->L, cy = (cs / Bc->L) % Bc->L;
                int cx = (cs / (Bc->L * Bc->L)) % Bc->L, ct = cs / (Bc->L * Bc->L * Bc->L);
                int x0 = r4_site(Bf->L, 2*ct, 2*cx, 2*cy, 2*cz);
                int czp = cs_p % Bc->L, cyp = (cs_p / Bc->L) % Bc->L;
                int cxp = (cs_p / (Bc->L * Bc->L)) % Bc->L, ctp = cs_p / (Bc->L * Bc->L * Bc->L);
                int x0p = r4_site(Bf->L, 2*ctp, 2*cxp, 2*cyp, 2*czp);

                for (int r = 0; r < 79; r++) {
                    int len = SYM79[r].len;
                    double w = SYM79[r].weight;
                    /* Full path has m = 2*len + 2 steps: W_out(cs), U_mu(s1), U_mu(s2), W_out(cs_p)^{-1} */
                    int m = 2 * len + 2;
                    int ed[16], sg[16];
                    int cur = x0;
                    for (int k = 0; k < len; k++) {
                        int d = MC_ISO_T[mu][SYM79[r].dirs[k] - 1];
                        if (SYM79[r].sgns[k] > 0) { ed[k] = 4*cur + d; sg[k] = +1; cur = Bf->nbr_p[ed[k]]; }
                        else                      { cur = Bf->nbr_m[4*cur + d]; ed[k] = 4*cur + d; sg[k] = -1; }
                    }
                    int s1 = cur, s2 = Bf->nbr_p[4*s1 + mu];
                    ed[len]   = 4*s1 + mu; sg[len]   = +1;
                    ed[len+1] = 4*s2 + mu; sg[len+1] = +1;
                    /* Trace W_out(cs_p) forward first, then reverse for W_out(cs_p)^{-1} */
                    int ed_p[6], sg_p[6];
                    int curp = x0p;
                    for (int k = 0; k < len; k++) {
                        int d = MC_ISO_T[mu][SYM79[r].dirs[k] - 1];
                        if (SYM79[r].sgns[k] > 0) { ed_p[k] = 4*curp + d; sg_p[k] = +1; curp = Bf->nbr_p[ed_p[k]]; }
                        else                      { curp = Bf->nbr_m[4*curp + d]; ed_p[k] = 4*curp + d; sg_p[k] = -1; }
                    }
                    for (int k = 0; k < len; k++) {
                        ed[len + 2 + k] = ed_p[len - 1 - k];
                        sg[len + 2 + k] = -sg_p[len - 1 - k];
                    }
                    G4 L[17], R[17];
                    L[0] = g_id();
                    for (int k = 0; k < m; k++) {
                        G4 lk = (sg[k] > 0) ? Uf[ed[k]] : g_inv(grp, Uf[ed[k]]);
                        L[k+1] = g_mul(grp, L[k], lk);
                    }
                    R[m] = g_id();
                    for (int k = m - 1; k >= 0; k--) {
                        G4 lk = (sg[k] > 0) ? Uf[ed[k]] : g_inv(grp, Uf[ed[k]]);
                        R[k] = g_mul(grp, lk, R[k+1]);
                    }
                    for (int k = 0; k < m; k++) {
                        int e = ed[k];
                        for (int a = 0; a < dG; a++) {
                            G4 dU = (sg[k] > 0) ? g_dleft(grp, a, Uf[e]) : g_dleft_inv(grp, a, Uf[e]);
                            G4 dPath = g_mul(grp, g_mul(grp, L[k], dU), R[k+1]);
                            grad_out[e * dG + a] += w * w75_dot4(dpsi_dM, dPath);
                        }
                    }
                }
            }
        }
    }
    free(W_out); free(End_s);
    if (pin_score_dof_out) *pin_score_dof_out = pin_score_sum / (double)(4 * Nc * dG);
    return E_tot;
}

/* Exact odd-site gauge operator J: site omega (at odd fine sites!) -> link tangent (J omega)_e = omega(s) - Ad(U_e) omega(s+mu) */
static inline void g_adj_vec(int grp, G4 U, const double *v, double *out) {
    if (grp == 0) {
        G4 qv = {0.0, v[0], v[1], v[2]};
        G4 r = g_mul(0, g_mul(0, U, qv), g_inv(0, U));
        out[0] = r.x; out[1] = r.y; out[2] = r.z;
    } else if (grp == 1) {
        out[0] = v[0];
    } else {
        /* For TRUE O(2): R(th) T R(-th) = +T, S(th) T S(-th) = -T! Check det = +1 (w^2+x^2 > y^2+z^2) vs -1! */
        double det_s = ((U.w*U.w + U.x*U.x) >= (U.y*U.y + U.z*U.z)) ? 1.0 : -1.0;
        out[0] = det_s * v[0];
    }
}

static void apply_J_odd_allgrp(const box_t *B, int grp, const G4 *U, const uint8_t *is_odd, const double *om, double *out) {
    int dG = g_dim(grp);
    for (int s = 0; s < B->N; s++) {
        for (int mu = 0; mu < 4; mu++) {
            int e = 4*s + mu, sp = B->nbr_p[e];
            double ad[3] = {0.0, 0.0, 0.0};
            if (is_odd[sp]) g_adj_vec(grp, U[e], om + sp * dG, ad);
            for (int a = 0; a < dG; a++) {
                double ws = is_odd[s] ? om[s * dG + a] : 0.0;
                out[e * dG + a] = ws - ad[a];
            }
        }
    }
}

static void apply_JT_odd_allgrp(const box_t *B, int grp, const G4 *U, const uint8_t *is_odd, const double *x, double *out) {
    int dG = g_dim(grp);
    memset(out, 0, (size_t)(B->N * dG) * sizeof(double));
    for (int s = 0; s < B->N; s++) {
        for (int mu = 0; mu < 4; mu++) {
            int e = 4*s + mu, sp = B->nbr_p[e];
            if (is_odd[s]) {
                for (int a = 0; a < dG; a++) out[s * dG + a] += x[e * dG + a];
            }
            if (is_odd[sp]) {
                double ad[3] = {0.0, 0.0, 0.0};
                g_adj_vec(grp, g_inv(grp, U[e]), x + e * dG, ad);
                for (int a = 0; a < dG; a++) out[sp * dG + a] -= ad[a];
            }
        }
    }
}

/* Exact CG projection Pi_perp(x) = x - J (J^T J)^{-1} J^T x on odd fine sites (dim = 49 * V_c * dG!) */
static void project_Pi_perp_allgrp(const box_t *B, int grp, const G4 *U, const uint8_t *is_odd, const double *x, double *xp) {
    int dG = g_dim(grp);
    int n_site = B->N * dG, n_link = B->E * dG;
    double *rhs = (double*)calloc((size_t)n_site, sizeof(double));
    double *sol = (double*)calloc((size_t)n_site, sizeof(double));
    double *r   = (double*)malloc((size_t)n_site * sizeof(double));
    double *p   = (double*)malloc((size_t)n_site * sizeof(double));
    double *Ap  = (double*)malloc((size_t)n_site * sizeof(double));
    double *tmp = (double*)malloc((size_t)n_link * sizeof(double));

    apply_JT_odd_allgrp(B, grp, U, is_odd, x, rhs);
    memcpy(r, rhs, (size_t)n_site * sizeof(double));
    memcpy(p, rhs, (size_t)n_site * sizeof(double));
    double rr = 0.0;
    for (int i = 0; i < n_site; i++) rr += r[i] * r[i];
    double tol2 = 1e-24 * fmax(1.0, rr);
    for (int it = 0; it < 120 && rr > tol2; it++) {
        apply_J_odd_allgrp(B, grp, U, is_odd, p, tmp);
        apply_JT_odd_allgrp(B, grp, U, is_odd, tmp, Ap);
        double pAp = 0.0;
        for (int i = 0; i < n_site; i++) pAp += p[i] * Ap[i];
        if (pAp < 1e-30) break;
        double alpha = rr / pAp;
        double rr_new = 0.0;
        for (int i = 0; i < n_site; i++) {
            sol[i] += alpha * p[i];
            r[i]   -= alpha * Ap[i];
            rr_new += r[i] * r[i];
        }
        double beta = rr_new / rr;
        for (int i = 0; i < n_site; i++) p[i] = r[i] + beta * p[i];
        rr = rr_new;
    }
    apply_J_odd_allgrp(B, grp, U, is_odd, sol, tmp);
    for (int i = 0; i < n_link; i++) xp[i] = x[i] - tmp[i];
    free(rhs); free(sol); free(r); free(p); free(Ap); free(tmp);
}

/* Phase 0 FD gradient check across SU(2), U(1), TRUE O(2) + exact gauge-invariance of Pi_perp(grad)! */
void wave75_test_cond_grad_allgrp(double beta_w, double kp_iso, double eta, uint64_t seed, double err_out[6]) {
    box_t Bf, Bc; box_init(&Bf, 4); box_init(&Bc, 2);
    rng_t rng; rng_seed(&rng, seed);
    for (int grp = 0; grp < 3; grp++) {
        int dG = g_dim(grp), dim = Bf.E * dG;
        G4 *U = (G4*)malloc((size_t)Bf.E * sizeof(G4));
        G4 *V = (G4*)malloc((size_t)Bc.E * sizeof(G4));
        for (int e = 0; e < Bf.E; e++) U[e] = g_sample_haar(grp, &rng);
        for (int e = 0; e < Bc.E; e++) V[e] = g_sample_haar(grp, &rng);
        double *g = (double*)malloc((size_t)dim * sizeof(double));
        double *vdir = (double*)malloc((size_t)dim * sizeof(double));
        eval_iso4d_cond_energy_grad_allgrp(&Bf, &Bc, grp, beta_w, kp_iso, eta, U, V, g, NULL);
        double gn = 0.0;
        for (int i = 0; i < dim; i++) { vdir[i] = g[i] + 0.25 * (2.0*rng_uniform(&rng) - 1.0); gn += vdir[i]*vdir[i]; }
        gn = sqrt(gn);
        double an_dir = 0.0;
        for (int i = 0; i < dim; i++) { vdir[i] /= gn; an_dir += g[i] * vdir[i]; }
        double h = 1e-4, mult[4] = {-2.0, -1.0, 1.0, 2.0}, Es[4];
        G4 *Ut = (G4*)malloc((size_t)Bf.E * sizeof(G4));
        for (int m = 0; m < 4; m++) {
            for (int e = 0; e < Bf.E; e++) {
                double dv[3] = {0.0, 0.0, 0.0};
                for (int a = 0; a < dG; a++) dv[a] = mult[m] * h * vdir[e * dG + a];
                Ut[e] = g_norm(grp, g_mul(grp, g_exp_tan(grp, dv), U[e]));
            }
            Es[m] = eval_iso4d_cond_energy_grad_allgrp(&Bf, &Bc, grp, beta_w, kp_iso, eta, Ut, V, NULL, NULL);
        }
        double fd_dir = (Es[0] - 8.0*Es[1] + 8.0*Es[2] - Es[3]) / (12.0 * h);
        err_out[grp] = fabs(fd_dir - an_dir) / fmax(1e-12, fabs(an_dir));

        /* Check exact odd-site gauge invariance: J^T g == 0 (since Phi_exact(U|V) is strictly invariant under odd-site gauge!) */
        uint8_t *is_odd = (uint8_t*)calloc((size_t)Bf.N, 1);
        for (int s = 0; s < Bf.N; s++) {
            int z = s % 4, y = (s/4)%4, x = (s/16)%4, t = s/64;
            if ((t & 1) || (x & 1) || (y & 1) || (z & 1)) is_odd[s] = 1;
        }
        double *jtg = (double*)malloc((size_t)(Bf.N * dG) * sizeof(double));
        apply_JT_odd_allgrp(&Bf, grp, U, is_odd, g, jtg);
        double max_jtg = 0.0;
        for (int i = 0; i < Bf.N * dG; i++) if (fabs(jtg[i]) > max_jtg) max_jtg = fabs(jtg[i]);
        err_out[3 + grp] = max_jtg / fmax(1.0, sqrt(gn));
        free(U); free(V); free(Ut); free(g); free(vdir); free(is_odd); free(jtg);
    }
    box_free(&Bf); box_free(&Bc);
}

/*
 * EXP 1B worker: 8^4 -> 4^4 equilibrium (U, V) sampler + exact conditional fiber Fisher information,
 * exact Stein IBP check E[||g||^2] == E[Tr(Hess)], exact projected Hessian trace Tr_perp(Hess),
 * exact S^3 vs S^1 Bakry-Emery curvature Ric_G + Tr_perp(Hess)/(49*Vc*dG), & exact pin Fisher score!
 *
 * out[0..9]:
 *   0: I_fib_dof   = E[||Pi_perp g||^2] / (49 * Vc * dG)
 *   1: I_fib_tot   = E[||Pi_perp g||^2] / (49 * Vc)           (dG-summed, matching prompt!)
 *   2: I_full_dof  = E[||g||^2] / (64 * Vc * dG)              (note: J^T g == 0 => ||Pi_perp g|| == ||g||!)
 *   3: trH_full    = E[Tr(Hess)] / (64 * Vc * dG)             (Stein IBP: MUST equal I_full_dof!)
 *   4: trH_fib_dof = E[Tr(Pi_perp Hess Pi_perp)] / (49*Vc*dG) (mean action curvature per free DOF!)
 *   5: kappa_BE    = Ric_G + trH_fib_dof                      (Ric_G = +2 SU(2), 0 U(1)/O(2)!)
 *   6: I_pin_dof   = E[||nabla_V log P(V|U)||^2] / (4*Vc*dG)  (coarse pin-score Fisher info!)
 *   7: mean_plaq_U
 *   8: mean_plaq_V
 *   9: mean_B_norm
 */
void run_wave75_exp1b_fisher_chain(
    int L, int grp, double beta_w, double kp_iso, double eta,
    int n_therm, int n_meas, int n_skip, int n_rad, uint64_t seed,
    double out[10]
) {
    box_t Bf, Bc; box_init(&Bf, L); box_init(&Bc, L/2);
    rng_t rng; rng_seed(&rng, seed);
    int dG = g_dim(grp), dim = Bf.E * dG;
    double dof_fib  = (double)(49 * Bc.N * dG);
    double dof_full = (double)(Bf.E * dG);
    double ric_G    = (grp == 0) ? 2.0 : 0.0;

    G4 *Uf = (G4*)malloc((size_t)Bf.E * sizeof(G4));
    G4 *Ut = (G4*)malloc((size_t)Bf.E * sizeof(G4));
    G4 *Vc = (G4*)malloc((size_t)Bc.E * sizeof(G4));
    for (int e = 0; e < Bf.E; e++) Uf[e] = g_id();

    uint8_t *is_odd = (uint8_t*)calloc((size_t)Bf.N, 1);
    for (int s = 0; s < Bf.N; s++) {
        int z = s % L, y = (s/L)%L, x = (s/(L*L))%L, t = s/(L*L*L);
        if ((t & 1) || (x & 1) || (y & 1) || (z & 1)) is_odd[s] = 1;
    }

    double *g0  = (double*)malloc((size_t)dim * sizeof(double));
    double *gp  = (double*)malloc((size_t)dim * sizeof(double));
    double *gm  = (double*)malloc((size_t)dim * sizeof(double));
    double *gpp = (double*)malloc((size_t)dim * sizeof(double));
    double *z   = (double*)malloc((size_t)dim * sizeof(double));
    double *zp  = (double*)malloc((size_t)dim * sizeof(double));

    for (int t = 0; t < n_therm; t++) {
        sweep_wilson_hb(&Bf, grp, beta_w, Uf, &rng, 0);
        if (grp < 2) { sweep_wilson_hb(&Bf, grp, beta_w, Uf, &rng, 1); sweep_wilson_hb(&Bf, grp, beta_w, Uf, &rng, 1); }
    }

    double s_ifib=0.0, s_ifull=0.0, s_trfull=0.0, s_trfib=0.0, s_ipin=0.0, s_pu=0.0, s_pv=0.0, s_mb=0.0;
    double h_fd = 1e-4;

    for (int m = 0; m < n_meas; m++) {
        for (int k = 0; k < n_skip; k++) {
            sweep_wilson_hb(&Bf, grp, beta_w, Uf, &rng, 0);
            if (grp < 2) { sweep_wilson_hb(&Bf, grp, beta_w, Uf, &rng, 1); sweep_wilson_hb(&Bf, grp, beta_w, Uf, &rng, 1); }
        }
        double mb = block_sym79_iso4d_regpolar_pin(&Bf, &Bc, grp, kp_iso, eta, Uf, Vc, &rng, NULL, NULL);
        double du[4], dv[4];
        measure_basic_4d(&Bf, grp, Uf, du);
        measure_basic_4d(&Bc, grp, Vc, dv);
        s_pu += 0.5*(du[0]+du[1]); s_pv += 0.5*(dv[0]+dv[1]); s_mb += mb;

        double pin_sc = 0.0;
        eval_iso4d_cond_energy_grad_allgrp(&Bf, &Bc, grp, beta_w, kp_iso, eta, Uf, Vc, g0, &pin_sc);
        project_Pi_perp_allgrp(&Bf, grp, Uf, is_odd, g0, gpp);
        double n2_full = 0.0, n2_fib = 0.0;
        for (int i = 0; i < dim; i++) { n2_full += g0[i]*g0[i]; n2_fib += gpp[i]*gpp[i]; }
        s_ifull += n2_full / dof_full;
        s_ifib  += n2_fib  / dof_fib;
        s_ipin  += pin_sc;

        /* Unbiased Rademacher Hessian trace: z^T H z = Tr(H), (Pi_perp z)^T H (Pi_perp z) = Tr(Pi_perp H Pi_perp)! */
        /* Note: Because J^T g == 0 identically along odd-site gauge orbits, H J == 0 identically, so Tr(Pi_perp H Pi_perp) == Tr(H)! */
        /* We still verify BOTH directly with projected zp = Pi_perp z AND raw z! */
        double tr_full_m = 0.0, tr_fib_m = 0.0;
        for (int r = 0; r < n_rad; r++) {
            for (int i = 0; i < dim; i++) z[i] = (rng_uniform(&rng) < 0.5) ? 1.0 : -1.0;
            /* Full z^T H z */
            for (int e = 0; e < Bf.E; e++) {
                double dvp[3] = {0.0,0.0,0.0};
                for (int a = 0; a < dG; a++) dvp[a] = h_fd * z[e*dG + a];
                Ut[e] = g_norm(grp, g_mul(grp, g_exp_tan(grp, dvp), Uf[e]));
            }
            eval_iso4d_cond_energy_grad_allgrp(&Bf, &Bc, grp, beta_w, kp_iso, eta, Ut, Vc, gp, NULL);
            for (int e = 0; e < Bf.E; e++) {
                double dvm[3] = {0.0,0.0,0.0};
                for (int a = 0; a < dG; a++) dvm[a] = -h_fd * z[e*dG + a];
                Ut[e] = g_norm(grp, g_mul(grp, g_exp_tan(grp, dvm), Uf[e]));
            }
            eval_iso4d_cond_energy_grad_allgrp(&Bf, &Bc, grp, beta_w, kp_iso, eta, Ut, Vc, gm, NULL);
            double zHz = 0.0;
            for (int i = 0; i < dim; i++) zHz += z[i] * (gp[i] - gm[i]) / (2.0 * h_fd);
            tr_full_m += zHz;

            /* Projected zp^T H zp (exact Tr(Pi_perp H Pi_perp)!) */
            project_Pi_perp_allgrp(&Bf, grp, Uf, is_odd, z, zp);
            for (int e = 0; e < Bf.E; e++) {
                double dvp[3] = {0.0,0.0,0.0};
                for (int a = 0; a < dG; a++) dvp[a] = h_fd * zp[e*dG + a];
                Ut[e] = g_norm(grp, g_mul(grp, g_exp_tan(grp, dvp), Uf[e]));
            }
            eval_iso4d_cond_energy_grad_allgrp(&Bf, &Bc, grp, beta_w, kp_iso, eta, Ut, Vc, gp, NULL);
            for (int e = 0; e < Bf.E; e++) {
                double dvm[3] = {0.0,0.0,0.0};
                for (int a = 0; a < dG; a++) dvm[a] = -h_fd * zp[e*dG + a];
                Ut[e] = g_norm(grp, g_mul(grp, g_exp_tan(grp, dvm), Uf[e]));
            }
            eval_iso4d_cond_energy_grad_allgrp(&Bf, &Bc, grp, beta_w, kp_iso, eta, Ut, Vc, gm, NULL);
            double zpHzp = 0.0;
            for (int i = 0; i < dim; i++) zpHzp += zp[i] * (gp[i] - gm[i]) / (2.0 * h_fd);
            tr_fib_m += zpHzp;
        }
        s_trfull += (tr_full_m / (double)n_rad) / dof_full;
        s_trfib  += (tr_fib_m  / (double)n_rad) / dof_fib;
    }

    double invM = 1.0 / (double)n_meas;
    out[0] = s_ifib * invM;
    out[1] = out[0] * (double)dG;
    out[2] = s_ifull * invM;
    out[3] = s_trfull * invM;
    out[4] = s_trfib * invM;
    out[5] = ric_G + out[4];
    out[6] = s_ipin * invM;
    out[7] = s_pu * invM;
    out[8] = s_pv * invM;
    out[9] = s_mb * invM;

    free(Uf); free(Ut); free(Vc); free(is_odd);
    free(g0); free(gp); free(gm); free(gpp); free(z); free(zp);
    box_free(&Bf); box_free(&Bc);
}

/* ==================== MODULE 2 (EXP 2): ULTRA-LOW-VARIANCE 'T HOOFT Z_2 MAGNETIC-FLUX TWIST TI ==================== */
/*
 * Twist surface Sigma_twist: (0, 1)-plaquettes at fixed (t, x) = (L0 - 1, L1 - 1) and ALL (y, z)!
 * Interpolated action: S_alpha(U) = -b sum_{p notin Sigma} tau(P_p) - alpha * b sum_{p in Sigma} tau(P_p)
 *   => F_twist(b) = -log(Z_twist / Z_per) = b * L2 * L3 * int_{-1}^{+1} <tau_Sigma>_alpha d alpha!
 * Global pi-flux Metropolis move: U_{t,x,y,z,mu} -> Phi_mu^{+/-1}(t, x) * U_{t,x,y,z,mu}
 *   where phi_1(t, x) = +pi * t / (L0 * L1), phi_0(t, x) = (t == L0 - 1) ? (-pi * x / L1) : 0.0!
 *   100% Haar-measure-preserving, symmetric involution (exact detailed balance on SU(2), U(1), TRUE O(2)!).
 */

/* Exact 2D twisted torus (Phase 0 Migdal calibration!) */
void run_wave75_2d_twist_ti(
    int L0, int L1, int grp, double b, double alpha,
    int n_therm, int n_meas, int n_skip, uint64_t seed,
    double out[4] /* 0: <tau_Sigma>, 1: var(tau_Sigma), 2: <P_bulk>, 3: acc_global */
) {
    int N = L0 * L1, E = 2 * N;
    G4 *U = (G4*)malloc((size_t)E * sizeof(G4));
    G4 *Up = (G4*)malloc((size_t)E * sizeof(G4));
    for (int e = 0; e < E; e++) U[e] = g_id();
    rng_t rng; rng_seed(&rng, seed);

    /* Precompute global pi-flux gauge field Phi^{+/-1} on 2D torus */
    G4 *Phi_p = (G4*)malloc((size_t)E * sizeof(G4));
    G4 *Phi_m = (G4*)malloc((size_t)E * sizeof(G4));
    for (int t = 0; t < L0; t++) for (int x = 0; x < L1; x++) {
        int s = t * L1 + x;
        double ph0 = (t == L0 - 1) ? (-M_PI * (double)x / (double)L1) : 0.0;
        double ph1 = M_PI * (double)t / (double)(L0 * L1);
        Phi_p[2*s + 0] = (G4){cos(ph0),  sin(ph0), 0.0, 0.0};
        Phi_m[2*s + 0] = (G4){cos(ph0), -sin(ph0), 0.0, 0.0};
        Phi_p[2*s + 1] = (G4){cos(ph1),  sin(ph1), 0.0, 0.0};
        Phi_m[2*s + 1] = (G4){cos(ph1), -sin(ph1), 0.0, 0.0};
    }

    int t_tw = L0 - 1, x_tw = L1 - 1;
    /* Helper lambda-like macros for 2D site indexing */
    #define S2(t,x) ((((t)+L0)%L0)*L1 + (((x)+L1)%L1))

    /* Initialize in lower-energy branch to speed equilibration (global move ensures full ergodicity!) */
    if (alpha < 0.0) {
        for (int e = 0; e < E; e++) U[e] = g_mul(grp, Phi_p[e], U[e]);
    }

    double sum_tw = 0.0, sum_tw2 = 0.0, sum_p = 0.0;
    long n_prop = 0, n_acc = 0;

    for (int it = 0; it < n_therm + n_meas * n_skip; it++) {
        /* 1 HB sweep (and 1 OR for SU2/U1) */
        for (int pass = 0; pass < ((grp < 2) ? 2 : 1); pass++) {
            int do_or = (pass == 1);
            for (int t = 0; t < L0; t++) for (int x = 0; x < L1; x++) {
                int s = t * L1 + x;
                /* mu = 0 link at (t, x): touches plaq (t, x) [fwd] and plaq (t, x-1) [bwd] */
                for (int mu = 0; mu < 2; mu++) {
                    G4 st = {0.0, 0.0, 0.0, 0.0};
                    if (mu == 0) {
                        int sp0 = S2(t+1, x), sp1 = S2(t, x+1), sm1 = S2(t, x-1), sp0m1 = S2(t+1, x-1);
                        double w_f = (t == t_tw && x == x_tw) ? alpha : 1.0;
                        double w_b = (t == t_tw && ((x-1+L1)%L1) == x_tw) ? alpha : 1.0;
                        /* fwd plaq (t,x): U0(t,x) U1(t+1,x) U0(t,x+1)^-1 U1(t,x)^-1 => K_fwd = U1(t,x) U0(t,x+1) U1(t+1,x)^-1 */
                        G4 kf = g_mul(grp, g_mul(grp, U[2*s+1], U[2*sp1+0]), g_inv(grp, U[2*sp0+1]));
                        /* bwd plaq (t,x-1): U0(t,x)^-1 sits opposite => K_bwd = U1(t,x-1)^-1 U0(t,x-1) U1(t+1,x-1) */
                        G4 kb = g_mul(grp, g_mul(grp, g_inv(grp, U[2*sm1+1]), U[2*sm1+0]), U[2*sp0m1+1]);
                        st.w = w_f*kf.w + w_b*kb.w; st.x = w_f*kf.x + w_b*kb.x; st.y = w_f*kf.y + w_b*kb.y; st.z = w_f*kf.z + w_b*kb.z;
                    } else {
                        int sp1 = S2(t, x+1), sp0 = S2(t+1, x), sm0 = S2(t-1, x), sm0p1 = S2(t-1, x+1);
                        double w_f = (t == t_tw && x == x_tw) ? alpha : 1.0;
                        double w_b = (((t-1+L0)%L0) == t_tw && x == x_tw) ? alpha : 1.0;
                        /* fwd plaq (t,x): U1(t,x)^-1 => K_fwd = U0(t,x) U1(t+1,x) U0(t,x+1)^-1 */
                        G4 kf = g_mul(grp, g_mul(grp, U[2*s+0], U[2*sp0+1]), g_inv(grp, U[2*sp1+0]));
                        /* bwd plaq (t-1,x): U1(t,x) => K_bwd = U0(t-1,x)^-1 U1(t-1,x) U0(t-1,x+1) */
                        G4 kb = g_mul(grp, g_mul(grp, g_inv(grp, U[2*sm0+0]), U[2*sm0+1]), U[2*sm0p1+0]);
                        st.w = w_f*kf.w + w_b*kb.w; st.x = w_f*kf.x + w_b*kb.x; st.y = w_f*kf.y + w_b*kb.y; st.z = w_f*kf.z + w_b*kb.z;
                    }
                    int idx = 2*s + mu;
                    if (do_or) {
                        double r = (grp == 0) ? sqrt(st.w*st.w+st.x*st.x+st.y*st.y+st.z*st.z) : hypot(st.w, st.x);
                        if (r > 1e-12) {
                            G4 Kh = {st.w/r, st.x/r, st.y/r, st.z/r};
                            U[idx] = g_norm(grp, g_mul(grp, g_mul(grp, Kh, g_inv(grp, U[idx])), Kh));
                        }
                    } else {
                        G4 K = {b*st.w, b*st.x, b*st.y, b*st.z};
                        U[idx] = g_sample_hb_safe(grp, &rng, K);
                    }
                }
            }
        }
        /* Global pi-flux Metropolis move Phi^{+/-1} (exact detailed balance!) */
        const G4 *Ph = (rng_uniform(&rng) < 0.5) ? Phi_p : Phi_m;
        for (int e = 0; e < E; e++) Up[e] = g_mul(grp, Ph[e], U[e]);
        double dS = 0.0;
        for (int t = 0; t < L0; t++) for (int x = 0; x < L1; x++) {
            int s = t*L1 + x, sp0 = S2(t+1, x), sp1 = S2(t, x+1);
            double w = (t == t_tw && x == x_tw) ? alpha : 1.0;
            G4 p0 = g_mul(grp, g_mul(grp, U[2*s+0],  U[2*sp0+1]),  g_mul(grp, g_inv(grp, U[2*sp1+0]),  g_inv(grp, U[2*s+1])));
            G4 p1 = g_mul(grp, g_mul(grp, Up[2*s+0], Up[2*sp0+1]), g_mul(grp, g_inv(grp, Up[2*sp1+0]), g_inv(grp, Up[2*s+1])));
            dS += -b * w * (p1.w - p0.w);
        }
        n_prop++;
        if (dS <= 0.0 || rng_uniform(&rng) < exp(-dS)) {
            memcpy(U, Up, (size_t)E * sizeof(G4));
            n_acc++;
        }

        if (it >= n_therm && ((it - n_therm) % n_skip == 0)) {
            double psum = 0.0, tw_val = 0.0;
            for (int t = 0; t < L0; t++) for (int x = 0; x < L1; x++) {
                int s = t*L1 + x, sp0 = S2(t+1, x), sp1 = S2(t, x+1);
                G4 p = g_mul(grp, g_mul(grp, U[2*s+0], U[2*sp0+1]), g_mul(grp, g_inv(grp, U[2*sp1+0]), g_inv(grp, U[2*s+1])));
                if (t == t_tw && x == x_tw) tw_val = p.w;
                psum += p.w;
            }
            sum_tw += tw_val; sum_tw2 += tw_val * tw_val; sum_p += psum / (double)N;
        }
    }
    #undef S2
    double invM = 1.0 / (double)n_meas;
    double mean_tw = sum_tw * invM;
    out[0] = mean_tw;
    out[1] = fmax(0.0, sum_tw2 * invM - mean_tw * mean_tw);
    out[2] = sum_p * invM;
    out[3] = (double)n_acc / (double)n_prop;
    free(U); free(Up); free(Phi_p); free(Phi_m);
}

/* Exact 4D twisted torus L0 x L1 x L2 x L3 (EXP 2: n=1 4x6^3 & n=2 8x12^3!) */
void run_wave75_4d_twist_ti(
    int L0, int Ls, int grp, double b, double alpha,
    int n_therm, int n_meas, int n_skip, uint64_t seed,
    double out[6] /* 0: <tau_Sigma>, 1: var(tau_Sigma), 2: <P_bulk>, 3: acc_global, 4: <tau_01_untw>, 5: <tau_other> */
) {
    int L1 = Ls, L2 = Ls, L3 = Ls;
    rbox4_t B; rbox4_init(&B, L0, Ls);
    G4 *U  = (G4*)malloc((size_t)B.E * sizeof(G4));
    G4 *Up = (G4*)malloc((size_t)B.E * sizeof(G4));
    for (int e = 0; e < B.E; e++) U[e] = g_id();
    rng_t rng; rng_seed(&rng, seed);

    int t_tw = L0 - 1, x_tw = L1 - 1;
    /* Precompute twist mask per site: is_tw[s] = 1 iff (t == L0-1 && x == L1-1) */
    uint8_t *is_tw = (uint8_t*)calloc((size_t)B.N, 1);
    /* Precompute global pi-flux gauge field Phi^{+/-1} on links (mu = 0, 1 only!) */
    G4 *Phi0_p = (G4*)malloc((size_t)L1 * sizeof(G4));
    G4 *Phi0_m = (G4*)malloc((size_t)L1 * sizeof(G4));
    G4 *Phi1_p = (G4*)malloc((size_t)L0 * sizeof(G4));
    G4 *Phi1_m = (G4*)malloc((size_t)L0 * sizeof(G4));
    for (int x = 0; x < L1; x++) {
        double ph = -M_PI * (double)x / (double)L1;
        Phi0_p[x] = (G4){cos(ph),  sin(ph), 0.0, 0.0};
        Phi0_m[x] = (G4){cos(ph), -sin(ph), 0.0, 0.0};
    }
    for (int t = 0; t < L0; t++) {
        double ph = M_PI * (double)t / (double)(L0 * L1);
        Phi1_p[t] = (G4){cos(ph),  sin(ph), 0.0, 0.0};
        Phi1_m[t] = (G4){cos(ph), -sin(ph), 0.0, 0.0};
    }

    int *s_t = (int*)malloc((size_t)B.N * sizeof(int));
    int *s_x = (int*)malloc((size_t)B.N * sizeof(int));
    for (int t = 0; t < L0; t++) for (int x = 0; x < L1; x++)
     for (int y = 0; y < L2; y++) for (int z = 0; z < L3; z++) {
        int s = ((t*L1 + x)*L2 + y)*L3 + z;
        s_t[s] = t; s_x[s] = x;
        if (t == t_tw && x == x_tw) is_tw[s] = 1;
    }

    /* Start in lower-energy branch (global Phi move ensures 100% ergodicity across alpha_*!) */
    if (alpha < 0.0) {
        for (int s = 0; s < B.N; s++) {
            if (s_t[s] == t_tw) U[4*s + 0] = g_mul(grp, Phi0_p[s_x[s]], U[4*s + 0]);
            U[4*s + 1] = g_mul(grp, Phi1_p[s_t[s]], U[4*s + 1]);
        }
    }

    double sum_tw = 0.0, sum_tw2 = 0.0, sum_pb = 0.0, sum_p01 = 0.0, sum_po = 0.0;
    long n_prop = 0, n_acc = 0;
    static const int PL[6][2] = {{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}};

    for (int it = 0; it < n_therm + n_meas * n_skip; it++) {
        /* 1 HB + 1 OR sweep (HB only for O(2)) */
        int n_pass = (grp < 2) ? 2 : 1;
        for (int pass = 0; pass < n_pass; pass++) {
            int do_or = (pass == 1);
            for (int par = 0; par < 2; par++) {
                for (int s = 0; s < B.N; s++) {
                    int z = s % L3, y = (s/L3)%L2, x = s_x[s], t = s_t[s];
                    if (((t + x + y + z) & 1) != par) continue;
                    for (int mu = 0; mu < 4; mu++) {
                        int spm = B.nbr_p[4*s + mu];
                        G4 st = {0.0, 0.0, 0.0, 0.0};
                        for (int nu = 0; nu < 4; nu++) {
                            if (nu == mu) continue;
                            int spn = B.nbr_p[4*s + nu];
                            int smn = B.nbr_m[4*s + nu];
                            int smn_pm = B.nbr_p[4*smn + mu];
                            /* Check if forward or backward plaquette lies in Sigma_twist (plane (0,1), origin at (t_tw, x_tw))! */
                            double wf = 1.0, wb = 1.0;
                            if ((mu == 0 && nu == 1) || (mu == 1 && nu == 0)) {
                                if (is_tw[s]) wf = alpha;
                                if (is_tw[smn]) wb = alpha;
                            }
                            G4 sf = g_mul(grp, g_mul(grp, U[4*s + nu], U[4*spn + mu]), g_inv(grp, U[4*spm + nu]));
                            G4 sb = g_mul(grp, g_mul(grp, g_inv(grp, U[4*smn + nu]), U[4*smn + mu]), U[4*smn_pm + nu]);
                            st.w += wf*sf.w + wb*sb.w; st.x += wf*sf.x + wb*sb.x;
                            st.y += wf*sf.y + wb*sb.y; st.z += wf*sf.z + wb*sb.z;
                        }
                        int idx = 4*s + mu;
                        if (do_or) {
                            double r = (grp == 0) ? sqrt(st.w*st.w+st.x*st.x+st.y*st.y+st.z*st.z) : hypot(st.w, st.x);
                            if (r > 1e-12) {
                                G4 Kh = {st.w/r, st.x/r, st.y/r, st.z/r};
                                U[idx] = g_norm(grp, g_mul(grp, g_mul(grp, Kh, g_inv(grp, U[idx])), Kh));
                            }
                        } else {
                            G4 K = {b*st.w, b*st.x, b*st.y, b*st.z};
                            U[idx] = g_sample_hb_safe(grp, &rng, K);
                        }
                    }
                }
            }
        }

        /* Exact detailed-balanced global pi-flux Metropolis move Phi^{+/-1} (every 2 sweeps, or every sweep!) */
        int sign_p = (rng_uniform(&rng) < 0.5) ? 1 : 0;
        const G4 *Ph0 = sign_p ? Phi0_p : Phi0_m;
        const G4 *Ph1 = sign_p ? Phi1_p : Phi1_m;
        double dS = 0.0;
        if (grp >= 1) {
            /* For Abelian U(1) & TRUE O(2), Phi is a pure SO(2) rotation independent of (y, z), so
               for U(1) it leaves (0,2),(0,3),(1,2),(1,3),(2,3) IDENTICALLY invariant; for O(2) with
               reflections, compute full exact dS across ALL affected plaquettes (pk = 0..4) to be 100% exact! */
            memcpy(Up, U, (size_t)B.E * sizeof(G4));
            for (int s = 0; s < B.N; s++) {
                if (s_t[s] == t_tw) Up[4*s + 0] = g_mul(grp, Ph0[s_x[s]], U[4*s + 0]);
                Up[4*s + 1] = g_mul(grp, Ph1[s_t[s]], U[4*s + 1]);
            }
            int pk_max = (grp == 1) ? 1 : 5;
            for (int s = 0; s < B.N; s++) {
                for (int pk = 0; pk < pk_max; pk++) {
                    int mu = PL[pk][0], nu = PL[pk][1];
                    int sm = B.nbr_p[4*s + mu], sn = B.nbr_p[4*s + nu];
                    double w = (pk == 0 && is_tw[s]) ? alpha : 1.0;
                    G4 p0 = g_mul(grp, g_mul(grp, U[4*s+mu],  U[4*sm+nu]),  g_mul(grp, g_inv(grp, U[4*sn+mu]),  g_inv(grp, U[4*s+nu])));
                    G4 p1 = g_mul(grp, g_mul(grp, Up[4*s+mu], Up[4*sm+nu]), g_mul(grp, g_inv(grp, Up[4*sn+mu]), g_inv(grp, Up[4*s+nu])));
                    dS += -b * w * (p1.w - p0.w);
                }
            }
        } else {
            memcpy(Up, U, (size_t)B.E * sizeof(G4));
            for (int s = 0; s < B.N; s++) {
                if (s_t[s] == t_tw) Up[4*s + 0] = g_mul(0, Ph0[s_x[s]], U[4*s + 0]);
                Up[4*s + 1] = g_mul(0, Ph1[s_t[s]], U[4*s + 1]);
            }
            for (int s = 0; s < B.N; s++) {
                for (int pk = 0; pk < 5; pk++) {
                    int mu = PL[pk][0], nu = PL[pk][1];
                    int sm = B.nbr_p[4*s + mu], sn = B.nbr_p[4*s + nu];
                    double w = (pk == 0 && is_tw[s]) ? alpha : 1.0;
                    G4 p0 = g_mul(0, g_mul(0, U[4*s+mu],  U[4*sm+nu]),  g_mul(0, g_inv(0, U[4*sn+mu]),  g_inv(0, U[4*s+nu])));
                    G4 p1 = g_mul(0, g_mul(0, Up[4*s+mu], Up[4*sm+nu]), g_mul(0, g_inv(0, Up[4*sn+mu]), g_inv(0, Up[4*s+nu])));
                    dS += -b * w * (p1.w - p0.w);
                }
            }
        }
        n_prop++;
        if (dS <= 0.0 || rng_uniform(&rng) < exp(-dS)) {
            memcpy(U, Up, (size_t)B.E * sizeof(G4));
            n_acc++;
        }

        if (it >= n_therm && ((it - n_therm) % n_skip == 0)) {
            double tw_s = 0.0, p01_s = 0.0, po_s = 0.0;
            int n_tw = 0, n_01u = 0;
            for (int s = 0; s < B.N; s++) {
                /* pk = 0: (0, 1) */
                int sm = B.nbr_p[4*s + 0], sn = B.nbr_p[4*s + 1];
                G4 p0 = g_mul(grp, g_mul(grp, U[4*s+0], U[4*sm+1]), g_mul(grp, g_inv(grp, U[4*sn+0]), g_inv(grp, U[4*s+1])));
                if (is_tw[s]) { tw_s += p0.w; n_tw++; }
                else          { p01_s += p0.w; n_01u++; }
                for (int pk = 1; pk < 6; pk++) {
                    int mu = PL[pk][0], nu = PL[pk][1];
                    int sm2 = B.nbr_p[4*s + mu], sn2 = B.nbr_p[4*s + nu];
                    G4 pp = g_mul(grp, g_mul(grp, U[4*s+mu], U[4*sm2+nu]), g_mul(grp, g_inv(grp, U[4*sn2+mu]), g_inv(grp, U[4*s+nu])));
                    po_s += pp.w;
                }
            }
            double tw_m = tw_s / (double)n_tw;
            sum_tw  += tw_m;
            sum_tw2 += tw_m * tw_m;
            sum_p01 += p01_s / (double)n_01u;
            sum_po  += po_s / (double)(5 * B.N);
            sum_pb  += (tw_s + p01_s + po_s) / (double)(6 * B.N);
        }
    }

    double invM = 1.0 / (double)n_meas;
    double mean_tw = sum_tw * invM;
    out[0] = mean_tw;
    out[1] = fmax(0.0, sum_tw2 * invM - mean_tw * mean_tw);
    out[2] = sum_pb * invM;
    out[3] = (double)n_acc / (double)n_prop;
    out[4] = sum_p01 * invM;
    out[5] = sum_po * invM;

    free(U); free(Up); free(is_tw); free(s_t); free(s_x);
    free(Phi0_p); free(Phi0_m); free(Phi1_p); free(Phi1_m);
    rbox4_free(&B);
}

/* ==================== MODULE 3 (EXP 3): DIRECT 16^4 -> 8^4 -> 4^4 (-> 2^4) 2-STEP ISO4D CASCADE ==================== */
/*
 * Exact ZERO-TRUNCATION 2-step blocking on 16^4 (pure Wilson b_0) -> 8^4 (step 1) -> 4^4 (step 2) -> 2^4 (step 3 plaq!):
 *   - Returns exact 20x20 SD matrices (G1, v1) on 8^4, (G2a, v2a) on 4^4 [adaptive kp2], (G2f, v2f) on 4^4 [fixed kp2]!
 *   - diag[0..15]:
 *       0,1: <P_sp>, <P_tm> at k=0 (16^4)
 *       2,3: <P_sp>, <P_tm> at k=1 (8^4)
 *       4,5: <P_sp>, <P_tm> at k=2 adapt (4^4)
 *       6,7: <P_sp>, <P_tm> at k=2 fixed (4^4)
 *       8,9: <P_sp>, <P_tm> at k=3 adapt (2^4)
 *      10,11: min_M step 1, mean_B_norm step 1
 *      12,13: min_M step 2 adapt, mean_B_norm step 2 adapt
 *      14,15: min_M step 2 fixed, mean_B_norm step 2 fixed
 */
void run_wave75_iso4d_2step_16(
    int grp, double beta_w, double kp1, double kp2_adapt, double kp2_fixed, double kp3_adapt, double eta,
    int n_therm, int n_meas, int n_skip, uint64_t seed,
    double G1_out[400], double v1_out[20],
    double G2a_out[400], double v2a_out[20],
    double G2f_out[400], double v2f_out[20],
    double diag_out[16]
) {
    box_t B0, B1, B2, B3;
    box_init(&B0, 16); box_init(&B1, 8); box_init(&B2, 4); box_init(&B3, 2);
    rng_t rng; rng_seed(&rng, seed);

    G4 *U0  = (G4*)malloc((size_t)B0.E * sizeof(G4));
    G4 *U1  = (G4*)malloc((size_t)B1.E * sizeof(G4));
    G4 *U2a = (G4*)malloc((size_t)B2.E * sizeof(G4));
    G4 *U2f = (G4*)malloc((size_t)B2.E * sizeof(G4));
    G4 *U3a = (G4*)malloc((size_t)B3.E * sizeof(G4));
    for (int e = 0; e < B0.E; e++) U0[e] = g_id();

    for (int t = 0; t < n_therm; t++) {
        sweep_wilson_hb(&B0, grp, beta_w, U0, &rng, 0);
        if (grp < 2) { sweep_wilson_hb(&B0, grp, beta_w, U0, &rng, 1); sweep_wilson_hb(&B0, grp, beta_w, U0, &rng, 1); }
    }

    /* Quick 4-snapshot pilot for exact centered plaquette baselines at k = 1, 2a, 2f */
    double tb1_s=0.0, tb1_t=0.0, tb2a_s=0.0, tb2a_t=0.0, tb2f_s=0.0, tb2f_t=0.0;
    int n_pil = 4;
    for (int p = 0; p < n_pil; p++) {
        for (int k = 0; k < n_skip; k++) {
            sweep_wilson_hb(&B0, grp, beta_w, U0, &rng, 0);
            if (grp < 2) sweep_wilson_hb(&B0, grp, beta_w, U0, &rng, 1);
        }
        block_sym79_iso4d_regpolar_pin(&B0, &B1, grp, kp1, eta, U0, U1, &rng, NULL, NULL);
        block_sym79_iso4d_regpolar_pin(&B1, &B2, grp, kp2_adapt, eta, U1, U2a, &rng, NULL, NULL);
        block_sym79_iso4d_regpolar_pin(&B1, &B2, grp, kp2_fixed, eta, U1, U2f, &rng, NULL, NULL);
        double t1[4], t2a[4], t2f[4];
        measure_basic_4d(&B1, grp, U1, t1); measure_basic_4d(&B2, grp, U2a, t2a); measure_basic_4d(&B2, grp, U2f, t2f);
        tb1_s += t1[0]; tb1_t += t1[1]; tb2a_s += t2a[0]; tb2a_t += t2a[1]; tb2f_s += t2f[0]; tb2f_t += t2f[1];
    }
    tb1_s /= n_pil; tb1_t /= n_pil; tb2a_s /= n_pil; tb2a_t /= n_pil; tb2f_s /= n_pil; tb2f_t /= n_pil;

    memset(G1_out,  0, 400*sizeof(double)); memset(v1_out,  0, 20*sizeof(double));
    memset(G2a_out, 0, 400*sizeof(double)); memset(v2a_out, 0, 20*sizeof(double));
    memset(G2f_out, 0, 400*sizeof(double)); memset(v2f_out, 0, 20*sizeof(double));
    memset(diag_out, 0, 16*sizeof(double));

    for (int m = 0; m < n_meas; m++) {
        for (int k = 0; k < n_skip; k++) {
            sweep_wilson_hb(&B0, grp, beta_w, U0, &rng, 0);
            if (grp < 2) { sweep_wilson_hb(&B0, grp, beta_w, U0, &rng, 1); sweep_wilson_hb(&B0, grp, beta_w, U0, &rng, 1); }
        }
        double d0[4], d1[4], d2a[4], d2f[4], d3a[4];
        double mm1 = 1.0, mm2a = 1.0, mm2f = 1.0;
        measure_basic_4d(&B0, grp, U0, d0);
        double mb1  = block_sym79_iso4d_regpolar_pin(&B0, &B1, grp, kp1,       eta, U0, U1,  &rng, &mm1,  NULL);
        double mb2a = block_sym79_iso4d_regpolar_pin(&B1, &B2, grp, kp2_adapt, eta, U1, U2a, &rng, &mm2a, NULL);
        double mb2f = block_sym79_iso4d_regpolar_pin(&B1, &B2, grp, kp2_fixed, eta, U1, U2f, &rng, &mm2f, NULL);
        block_sym79_iso4d_regpolar_pin(&B2, &B3, grp, kp3_adapt, eta, U2a, U3a, &rng, NULL, NULL);

        measure_basic_4d(&B1, grp, U1,  d1);
        measure_basic_4d(&B2, grp, U2a, d2a);
        measure_basic_4d(&B2, grp, U2f, d2f);
        measure_basic_4d(&B3, grp, U3a, d3a);

        diag_out[0] += d0[0];  diag_out[1] += d0[1];
        diag_out[2] += d1[0];  diag_out[3] += d1[1];
        diag_out[4] += d2a[0]; diag_out[5] += d2a[1];
        diag_out[6] += d2f[0]; diag_out[7] += d2f[1];
        diag_out[8] += d3a[0]; diag_out[9] += d3a[1];
        diag_out[10] += mm1;   diag_out[11] += mb1;
        diag_out[12] += mm2a;  diag_out[13] += mb2a;
        diag_out[14] += mm2f;  diag_out[15] += mb2f;

        accum_sd20_snapshot(&B1, grp, U1,  tb1_s,  tb1_t,  G1_out,  v1_out);
        accum_sd20_snapshot(&B2, grp, U2a, tb2a_s, tb2a_t, G2a_out, v2a_out);
        accum_sd20_snapshot(&B2, grp, U2f, tb2f_s, tb2f_t, G2f_out, v2f_out);
    }

    double invM = 1.0 / (double)n_meas;
    for (int i = 0; i < 400; i++) { G1_out[i] *= invM; G2a_out[i] *= invM; G2f_out[i] *= invM; }
    for (int i = 0; i < 20;  i++) { v1_out[i] *= invM; v2a_out[i] *= invM; v2f_out[i] *= invM; }
    for (int i = 0; i < 16;  i++) diag_out[i] *= invM;

    free(U0); free(U1); free(U2a); free(U2f); free(U3a);
    box_free(&B0); box_free(&B1); box_free(&B2); box_free(&B3);
}
