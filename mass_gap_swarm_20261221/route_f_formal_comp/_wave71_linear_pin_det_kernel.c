/*
 * _wave71_linear_pin_det_kernel.c
 * ===============================
 * Wave 71 Deterministic Linear-Algebra Kernel for Polar-Cone-Free Smooth Linear Pinning (`sym27_linear_pin`):
 *
 * Exact Normalized Markov Kernel on SU(2):
 *   T_lin^{(b)}(U -> V) = prod_{ec} exp(b * kp_{ec} * V_{ec} . M_{ec}(U)) / Z_{SU(2)}(b * kp_{ec} * ||M_{ec}(U)||)
 *   where Z_{SU(2)}(r) = 2 I_1(r) / r is ENTIRE, STRICTLY POSITIVE, EVEN ANALYTIC on R,
 *   so - (1/b) ln T_lin^{(b)}(U -> V) is C^infty REAL-ANALYTIC EVERYWHERE on SU(2)^E — INCLUDING ||M|| = 0!!
 *
 * Shifted to vanish at flat U = I, V = I (and strictly >= 0 everywhere!):
 *   f_lin(r0, M, V) = (1/r0) [ ln Z_{SU(2)}(r0 ||M||) - ln Z_{SU(2)}(r0) ] + (1 - V . M),   r0 = b_reg * kp
 *   nabla_M f_lin   = r0 * phi(r0 ||M||) * M - V,   where phi(r) = I_2(r) / (r I_1(r)) -> 1/4 at r = 0!
 *   Tree limit (b_reg <= 0): f_tree(M, V) = ||M|| - V . M >= 0,  nabla_M f_tree = M/||M|| - V (bounded <= 2!).
 *
 * Strictly inside: /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp/
 * Compile:
 *   cc -O3 -march=native -shared -fPIC -Wall -Wextra -Werror \
 *      -o _wave71_linear_pin_det_kernel.so _wave71_linear_pin_det_kernel.c -lm
 */

#include "_wave70_balaban_jac_and_collar_kernel.c"

/* ==================== 1. EXACT 16-DIGIT SU(2) BESSEL logZ(r) AND phi(r) ==================== */
static inline void su2_logZ_and_phi(double r, double *logZ_out, double *phi_out) {
    if (r <= 25.0) {
        double x = 0.25 * r * r;
        double t1 = 1.0, s1 = 1.0;
        double t2 = 1.0, s2 = 1.0;
        for (int n = 1; n < 70; n++) {
            double dn = (double)n;
            t1 *= x / (dn * (dn + 1.0));
            s1 += t1;
            t2 *= x / (dn * (dn + 2.0));
            s2 += t2;
            if (t1 < 1e-17 * s1 && t2 < 1e-17 * s2) break;
        }
        *logZ_out = log(s1);
        *phi_out  = 0.25 * s2 / s1;
    } else {
        double inv = 1.0 / r;
        double a1 = 1.0, s1 = 1.0;
        double a2 = 1.0, s2 = 1.0;
        for (int k = 1; k <= 15; k++) {
            double odd = (double)(2 * k - 1);
            double odd2 = odd * odd;
            double fac = -inv / (8.0 * (double)k);
            a1 *= (4.0  - odd2) * fac;
            a2 *= (16.0 - odd2) * fac;
            s1 += a1;
            s2 += a2;
        }
        *logZ_out = r + log(2.0 * s1 / (r * sqrt(2.0 * M_PI * r)));
        *phi_out  = (s2 / s1) * inv;
    }
}

/* ==================== 2. EXACT 79-PATH COARSE SUM M_{ec}(U) & LINEAR PIN ENERGY/GRAD ==================== */
static inline G4 eval_coarse_M_single_rect(const rbox_t *Bf, const rbox_t *Bc, const G4 *U, int ec) {
    int cs = ec / 4, mu = ec % 4;
    int cz = cs % Bc->Lz, cy = (cs / Bc->Lz) % Bc->Ly;
    int cx = (cs / (Bc->Lz * Bc->Ly)) % Bc->Lx, ct = cs / (Bc->Lz * Bc->Ly * Bc->Lx);
    int x0 = rbox_site(Bf, 2*ct, 2*cx, 2*cy, 2*cz);
    int cs_p = Bc->nbr_p[ec];
    int pz = cs_p % Bc->Lz, py = (cs_p / Bc->Lz) % Bc->Ly;
    int px = (cs_p / (Bc->Lz * Bc->Ly)) % Bc->Lx, pt = cs_p / (Bc->Lz * Bc->Ly * Bc->Lx);
    int xp0 = rbox_site(Bf, 2*pt, 2*px, 2*py, 2*pz);
    G4 M = {0.0, 0.0, 0.0, 0.0};
    for (int r = 0; r < 79; r++) {
        int s1 = x0, sp1 = xp0;
        G4 w1 = eval_path_step_rect(Bf, U, x0,  SYM79[r].len, SYM79[r].dirs, SYM79[r].sgns, &s1);
        G4 w2 = eval_path_step_rect(Bf, U, xp0, SYM79[r].len, SYM79[r].dirs, SYM79[r].sgns, &sp1);
        int s2 = Bf->nbr_p[4*s1 + mu];
        G4 path = g_mul(g_mul(w1, g_mul(U[4*s1+mu], U[4*s2+mu])), g_inv(w2));
        double w = SYM79[r].weight;
        M.w += w*path.w; M.x += w*path.x; M.y += w*path.y; M.z += w*path.z;
    }
    return M;
}

static void accum_single_coarse_lin_pin_grad(
    const rbox_t *Bf, const rbox_t *Bc, double kp_sp, double kp_tm, double b_reg,
    const G4 *U, const G4 *V, int ec, double *grad
) {
    int cs = ec / 4, mu = ec % 4;
    double kp = (mu == 0) ? kp_tm : kp_sp;
    if (fabs(kp) < 1e-15) return;
    int cz = cs % Bc->Lz, cy = (cs / Bc->Lz) % Bc->Ly;
    int cx = (cs / (Bc->Lz * Bc->Ly)) % Bc->Lx, ct = cs / (Bc->Lz * Bc->Ly * Bc->Lx);
    int x0 = rbox_site(Bf, 2*ct, 2*cx, 2*cy, 2*cz);
    int cs_p = Bc->nbr_p[ec];
    int pz = cs_p % Bc->Lz, py = (cs_p / Bc->Lz) % Bc->Ly;
    int px = (cs_p / (Bc->Lz * Bc->Ly)) % Bc->Lx, pt = cs_p / (Bc->Lz * Bc->Ly * Bc->Lx);
    int xp0 = rbox_site(Bf, 2*pt, 2*px, 2*py, 2*pz);
    G4 M = eval_coarse_M_single_rect(Bf, Bc, U, ec);
    double nrm = sqrt(M.w*M.w + M.x*M.x + M.y*M.y + M.z*M.z);

    double coef_M;
    if (b_reg > 0.0) {
        double r0 = b_reg * kp;
        double lZ, phi;
        su2_logZ_and_phi(r0 * nrm, &lZ, &phi);
        coef_M = r0 * phi; /* C^infty smooth right through nrm = 0 (approaches r0/4)! */
    } else {
        coef_M = (nrm > 1e-14) ? (1.0 / nrm) : 0.0;
    }
    /* E_pin = kp * [ ... - V . M ], so dE_pin = -kp * Q . dM where Q = V - coef_M * M! */
    G4 Q = {V[ec].w - coef_M * M.w, V[ec].x - coef_M * M.x,
            V[ec].y - coef_M * M.y, V[ec].z - coef_M * M.z};
    G4 Qd = g_inv(Q);

    for (int r = 0; r < 79; r++) {
        int len = SYM79[r].len, ed[10], sg[10], m = 0, cur = x0;
        for (int k = 0; k < len; k++) {
            int d = SYM79[r].dirs[k], sgn = SYM79[r].sgns[k];
            if (sgn > 0) { ed[m]=4*cur+d; sg[m]=+1; cur=Bf->nbr_p[ed[m]]; }
            else         { cur=Bf->nbr_m[4*cur+d]; ed[m]=4*cur+d; sg[m]=-1; }
            m++;
        }
        ed[m]=4*cur+mu; sg[m]=+1; cur=Bf->nbr_p[ed[m]]; m++;
        ed[m]=4*cur+mu; sg[m]=+1; m++;
        int w2_ed[3], w2_sg[3]; cur = xp0;
        for (int k = 0; k < len; k++) {
            int d = SYM79[r].dirs[k], sgn = SYM79[r].sgns[k];
            if (sgn > 0) { w2_ed[k]=4*cur+d; w2_sg[k]=+1; cur=Bf->nbr_p[w2_ed[k]]; }
            else         { cur=Bf->nbr_m[4*cur+d]; w2_ed[k]=4*cur+d; w2_sg[k]=-1; }
        }
        for (int k = len - 1; k >= 0; k--) { ed[m]=w2_ed[k]; sg[m]=-w2_sg[k]; m++; }
        G4 g[10], L[11], R[11];
        L[0] = g_id();
        for (int k = 0; k < m; k++) { g[k] = (sg[k]>0) ? U[ed[k]] : g_inv(U[ed[k]]); L[k+1] = g_mul(L[k], g[k]); }
        R[m] = g_id();
        for (int k = m - 1; k >= 0; k--) R[k] = g_mul(g[k], R[k+1]);
        double sc = -kp * SYM79[r].weight;
        for (int k = 0; k < m; k++) {
            G4 QdL = g_mul(Qd, L[k]);
            G4 Mk = (sg[k]>0) ? g_mul(g_mul(g[k], R[k+1]), QdL)
                              : g_mul(g_mul(R[k+1], QdL), g[k]);
            double cf = sc * (double)sg[k];
            int base = ed[k] * 3;
            grad[base+0] += cf*(-Mk.x); grad[base+1] += cf*(-Mk.y); grad[base+2] += cf*(-Mk.z);
        }
    }
}

static double eval_lin_pin_energy_rect(
    const rbox_t *Bf, const rbox_t *Bc, double kp_sp, double kp_tm, double b_reg,
    const G4 *U, const G4 *V, double *min_M_out, double *sum_logM_out
) {
    init_sym79();
    double E_pin = 0.0, min_M = 1e30, sum_logM = 0.0;
    double lZ0_sp = 0.0, lZ0_tm = 0.0, phi_d = 0.0;
    if (b_reg > 0.0) {
        if (kp_sp > 1e-15) su2_logZ_and_phi(b_reg * kp_sp, &lZ0_sp, &phi_d);
        if (kp_tm > 1e-15) su2_logZ_and_phi(b_reg * kp_tm, &lZ0_tm, &phi_d);
    }
    for (int ec = 0; ec < Bc->E; ec++) {
        int mu = ec % 4;
        double kp = (mu == 0) ? kp_tm : kp_sp;
        if (fabs(kp) < 1e-15) continue;
        G4 M = eval_coarse_M_single_rect(Bf, Bc, U, ec);
        double nrm = sqrt(M.w*M.w + M.x*M.x + M.y*M.y + M.z*M.z);
        if (nrm < min_M) min_M = nrm;
        sum_logM += log(fmax(nrm, 1e-30));
        double vm = g_dot4(V[ec], M);
        if (b_reg > 0.0) {
            double r0 = b_reg * kp;
            double lZ0 = (mu == 0) ? lZ0_tm : lZ0_sp;
            double lZ, phi;
            su2_logZ_and_phi(r0 * nrm, &lZ, &phi);
            E_pin += kp * ((lZ - lZ0) / r0 + (1.0 - vm));
        } else {
            E_pin += kp * (nrm - vm);
        }
    }
    if (min_M_out) *min_M_out = min_M;
    if (sum_logM_out) *sum_logM_out = sum_logM;
    return E_pin;
}

static void eval_lin_fiber_grad_su2_rect(
    const rbox_t *Bf, const rbox_t *Bc, const double c14[14],
    double kp_sp, double kp_tm, double b_reg, const G4 *U, const G4 *V, double *grad
) {
    /* Fine action gradient (zero pinning), then add smooth linear pinning! */
    eval_fiber_grad_su2_rect(Bf, Bc, c14, 0.0, 0.0, U, V, grad);
    for (int ec = 0; ec < Bc->E; ec++) {
        accum_single_coarse_lin_pin_grad(Bf, Bc, kp_sp, kp_tm, b_reg, U, V, ec, grad);
    }
}

static void eval_lin_local_touch_grad_su2(
    const rbox_t *Bf, const rbox_t *Bc, const rf2c_t *f2c,
    const double c14[14], double kp_sp, double kp_tm, double b_reg, int use_base, int use_diag,
    const G4 *U, const G4 *V, int ef, double *grad
) {
    /* Fine action local-touch gradient (kp=0), then add linear pin coarse links touching ef! */
    eval_local_touch_grad_su2(Bf, Bc, f2c, c14, 0.0, 0.0, use_base, use_diag, U, V, ef, grad);
    for (int j = f2c->offs[ef]; j < f2c->offs[ef + 1]; j++) {
        accum_single_coarse_lin_pin_grad(Bf, Bc, kp_sp, kp_tm, b_reg, U, V, f2c->clist[j], grad);
    }
}

/* ==================== 3. EXPORTED ENERGY+GRAD & MONOTONE BB+NEWTON-CG SADDLE ==================== */
double wave71_lin_energy_and_grad(
    int Lt, int Lx, int Ly, int Lz, const double c14[14], double kp_sp, double kp_tm, double b_reg,
    const double *U_in, const double *V_in, double *grad_out, double diag_out[4]
) {
    rbox_t Bf, Bc; rbox_init(&Bf, Lt, Lx, Ly, Lz); rbox_init(&Bc, Lt/2, Lx/2, Ly/2, Lz/2);
    G4 *U = (G4*)malloc((size_t)Bf.E * sizeof(G4));
    G4 *V = (G4*)malloc((size_t)Bc.E * sizeof(G4));
    for (int e = 0; e < Bf.E; e++) U[e] = (G4){U_in[4*e], U_in[4*e+1], U_in[4*e+2], U_in[4*e+3]};
    for (int e = 0; e < Bc.E; e++) V[e] = (G4){V_in[4*e], V_in[4*e+1], V_in[4*e+2], V_in[4*e+3]};
    double S_f = eval_rp14_total_rect(&Bf, c14, U);
    double min_M = 1.0, sum_logM = 0.0;
    double S_p = eval_lin_pin_energy_rect(&Bf, &Bc, kp_sp, kp_tm, b_reg, U, V, &min_M, &sum_logM);
    if (grad_out) eval_lin_fiber_grad_su2_rect(&Bf, &Bc, c14, kp_sp, kp_tm, b_reg, U, V, grad_out);
    if (diag_out) { diag_out[0] = S_f; diag_out[1] = S_p; diag_out[2] = min_M; diag_out[3] = sum_logM; }
    free(U); free(V); rbox_free(&Bf); rbox_free(&Bc);
    return S_f + S_p;
}

void wave71_lin_bb_newton_saddle(
    int L, const double c14[14], double kp_sp, double kp_tm, double b_reg,
    const double *V_in, const double *U_init_opt,
    int bb_steps, int max_newton, double grad_tol,
    double *U_out, double info_out[8]
) {
    rbox_t Bf, Bc; rbox_init(&Bf, L, L, L, L); rbox_init(&Bc, L/2, L/2, L/2, L/2);
    int dim = 3 * Bf.E;
    uint8_t *is_odd = (uint8_t*)malloc((size_t)Bf.N);
    build_odd_mask(&Bf, is_odd);
    pperp_ws_t pws; pperp_ws_init(&pws, &Bf);

    G4 *U     = (G4*)malloc((size_t)Bf.E * sizeof(G4));
    G4 *U_try = (G4*)malloc((size_t)Bf.E * sizeof(G4));
    G4 *Ut    = (G4*)malloc((size_t)Bf.E * sizeof(G4));
    G4 *V     = (G4*)malloc((size_t)Bc.E * sizeof(G4));
    for (int e = 0; e < Bc.E; e++) V[e] = (G4){V_in[4*e], V_in[4*e+1], V_in[4*e+2], V_in[4*e+3]};
    if (U_init_opt) {
        for (int e = 0; e < Bf.E; e++) U[e] = (G4){U_init_opt[4*e], U_init_opt[4*e+1], U_init_opt[4*e+2], U_init_opt[4*e+3]};
    } else {
        for (int e = 0; e < Bf.E; e++) U[e] = g_id();
    }

    double *g      = (double*)malloc((size_t)dim * sizeof(double));
    double *g_prev = (double*)malloc((size_t)dim * sizeof(double));
    double *g_try  = (double*)malloc((size_t)dim * sizeof(double));
    double *gp     = (double*)malloc((size_t)dim * sizeof(double));
    double *gm     = (double*)malloc((size_t)dim * sizeof(double));
    double *p      = (double*)malloc((size_t)dim * sizeof(double));
    double *r      = (double*)malloc((size_t)dim * sizeof(double));
    double *d      = (double*)malloc((size_t)dim * sizeof(double));
    double *d_perp = (double*)malloc((size_t)dim * sizeof(double));
    double *Hd     = (double*)malloc((size_t)dim * sizeof(double));
    double *s_prev = (double*)calloc((size_t)dim, sizeof(double));

    double min_M = 1.0, sum_logM = 0.0;
    double S_f = eval_rp14_total_rect(&Bf, c14, U);
    double S_p = eval_lin_pin_energy_rect(&Bf, &Bc, kp_sp, kp_tm, b_reg, U, V, &min_M, &sum_logM);
    double E = S_f + S_p;
    eval_lin_fiber_grad_su2_rect(&Bf, &Bc, c14, kp_sp, kp_tm, b_reg, U, V, g);
    double ginf = 0.0; for (int i = 0; i < dim; i++) if (fabs(g[i]) > ginf) ginf = fabs(g[i]);

    /* Phase 1: Monotone Barzilai-Borwein pre-relaxation */
    double alpha_bb = 0.025;
    for (int it = 0; it < bb_steps && ginf > 1e-4; it++) {
        if (it > 0) {
            double ss = 0.0, sy = 0.0;
            for (int i = 0; i < dim; i++) {
                double yi = g[i] - g_prev[i];
                ss += s_prev[i] * s_prev[i];
                sy += s_prev[i] * yi;
            }
            if (sy > 1e-18) alpha_bb = ss / sy;
            else            alpha_bb = 0.02;
            if (alpha_bb > 0.5)  alpha_bb = 0.5;
            if (alpha_bb < 1e-5) alpha_bb = 1e-5;
        }
        double gn2 = 0.0; for (int i = 0; i < dim; i++) gn2 += g[i] * g[i];
        double step = alpha_bb;
        int accepted = 0;
        for (int ls = 0; ls < 12; ls++) {
            double max_ang = step * ginf;
            if (max_ang > 0.35) step *= 0.35 / max_ang;
            for (int e = 0; e < Bf.E; e++) {
                double ax = -step * g[3*e], ay = -step * g[3*e+1], az = -step * g[3*e+2];
                U_try[e] = g_norm(g_mul(g_exp_su2(ax, ay, az), U[e]));
            }
            double E_try = eval_rp14_total_rect(&Bf, c14, U_try)
                         + eval_lin_pin_energy_rect(&Bf, &Bc, kp_sp, kp_tm, b_reg, U_try, V, NULL, NULL);
            if (E_try <= E - 1e-4 * step * gn2) {
                for (int i = 0; i < dim; i++) { g_prev[i] = g[i]; s_prev[i] = -step * g[i]; }
                memcpy(U, U_try, (size_t)Bf.E * sizeof(G4));
                E = E_try;
                eval_lin_fiber_grad_su2_rect(&Bf, &Bc, c14, kp_sp, kp_tm, b_reg, U, V, g);
                ginf = 0.0; for (int i = 0; i < dim; i++) if (fabs(g[i]) > ginf) ginf = fabs(g[i]);
                accepted = 1;
                break;
            }
            step *= 0.5;
        }
        if (!accepted) break;
    }

    /* Phase 2: Exact Unit-Normalized Riemannian Newton-CG (converges to <= 1e-13..1e-15!) */
    int n_newt = 0, tot_cg = 0;
    double h_fd = 1e-5;
    for (int k = 0; k < max_newton; k++) {
        if (ginf <= grad_tol) break;
        n_newt++;
        project_P_perp_sparse(&Bf, U, is_odd, &pws, g, r, 1e-13);
        double gnorm = 0.0; for (int i = 0; i < dim; i++) gnorm += r[i] * r[i];
        gnorm = sqrt(gnorm);
        for (int i = 0; i < dim; i++) { r[i] = -r[i]; d[i] = r[i]; p[i] = 0.0; }
        double rr = gnorm * gnorm;
        double cg_tol = fmin(1e-3, fmax(1e-13, 0.02 * gnorm)) * gnorm;
        double shift = (ginf > 1e-2) ? fmin(2.0, 0.2 * ginf) : 0.0;

        for (int ci = 0; ci < 90; ci++) {
            if (sqrt(rr) <= cg_tol) break;
            project_P_perp_sparse(&Bf, U, is_odd, &pws, d, d_perp, 1e-13);
            double dn2 = 0.0; for (int i = 0; i < dim; i++) dn2 += d_perp[i] * d_perp[i];
            double dn = sqrt(dn2);
            if (dn < 1e-30) break;
            double inv_dn = 1.0 / dn;
            for (int e = 0; e < Bf.E; e++) {
                double s = h_fd * inv_dn;
                Ut[e] = g_norm(g_mul(g_exp_su2( s*d_perp[3*e],  s*d_perp[3*e+1],  s*d_perp[3*e+2]), U[e]));
            }
            eval_lin_fiber_grad_su2_rect(&Bf, &Bc, c14, kp_sp, kp_tm, b_reg, Ut, V, gp);
            for (int e = 0; e < Bf.E; e++) {
                double s = -h_fd * inv_dn;
                Ut[e] = g_norm(g_mul(g_exp_su2( s*d_perp[3*e],  s*d_perp[3*e+1],  s*d_perp[3*e+2]), U[e]));
            }
            eval_lin_fiber_grad_su2_rect(&Bf, &Bc, c14, kp_sp, kp_tm, b_reg, Ut, V, gm);
            double inv2h = 0.5 / h_fd;
            for (int e = 0; e < Bf.E; e++) {
                int b3 = 3*e;
                double gx = g[b3], gy = g[b3+1], gz = g[b3+2];
                double vx = d_perp[b3]*inv_dn, vy = d_perp[b3+1]*inv_dn, vz = d_perp[b3+2]*inv_dn;
                Hd[b3+0] = dn * ((gp[b3+0] - gm[b3+0])*inv2h + (gy*vz - gz*vy)) + shift * d_perp[b3+0];
                Hd[b3+1] = dn * ((gp[b3+1] - gm[b3+1])*inv2h + (gz*vx - gx*vz)) + shift * d_perp[b3+1];
                Hd[b3+2] = dn * ((gp[b3+2] - gm[b3+2])*inv2h + (gx*vy - gy*vx)) + shift * d_perp[b3+2];
            }
            project_P_perp_sparse(&Bf, U, is_odd, &pws, Hd, g_try, 1e-13);
            memcpy(Hd, g_try, (size_t)dim * sizeof(double));
            double dHd = 0.0; for (int i = 0; i < dim; i++) dHd += d_perp[i] * Hd[i];
            if (dHd <= 1e-20) {
                if (ci == 0) { for (int i = 0; i < dim; i++) p[i] = r[i] / fmax(1.0, gnorm); }
                break;
            }
            double alpha = rr / dHd;
            for (int i = 0; i < dim; i++) { p[i] += alpha * d_perp[i]; r[i] -= alpha * Hd[i]; }
            project_P_perp_sparse(&Bf, U, is_odd, &pws, r, g_try, 1e-13);
            memcpy(r, g_try, (size_t)dim * sizeof(double));
            double rr_new = 0.0; for (int i = 0; i < dim; i++) rr_new += r[i] * r[i];
            tot_cg++;
            if (sqrt(rr_new) <= cg_tol) break;
            double beta = rr_new / rr;
            for (int i = 0; i < dim; i++) d[i] = r[i] + beta * d[i];
            rr = rr_new;
        }

        double pmax = 0.0; for (int i = 0; i < dim; i++) if (fabs(p[i]) > pmax) pmax = fabs(p[i]);
        double step = (pmax > 0.4) ? (0.4 / pmax) : 1.0;
        for (int ls = 0; ls < 12; ls++) {
            for (int e = 0; e < Bf.E; e++) {
                U_try[e] = g_norm(g_mul(g_exp_su2(step*p[3*e], step*p[3*e+1], step*p[3*e+2]), U[e]));
            }
            double E_try = eval_rp14_total_rect(&Bf, c14, U_try)
                         + eval_lin_pin_energy_rect(&Bf, &Bc, kp_sp, kp_tm, b_reg, U_try, V, NULL, NULL);
            eval_lin_fiber_grad_su2_rect(&Bf, &Bc, c14, kp_sp, kp_tm, b_reg, U_try, V, g_try);
            double gn_try = 0.0; for (int i = 0; i < dim; i++) gn_try += g_try[i] * g_try[i];
            gn_try = sqrt(gn_try);
            if (E_try <= E + 1e-12 || (gnorm < 1e-4 && gn_try < gnorm)) {
                memcpy(U, U_try, (size_t)Bf.E * sizeof(G4));
                memcpy(g, g_try, (size_t)dim * sizeof(double));
                E = E_try;
                break;
            }
            step *= 0.5;
        }
        ginf = 0.0; for (int i = 0; i < dim; i++) if (fabs(g[i]) > ginf) ginf = fabs(g[i]);
    }

    S_f = eval_rp14_total_rect(&Bf, c14, U);
    S_p = eval_lin_pin_energy_rect(&Bf, &Bc, kp_sp, kp_tm, b_reg, U, V, &min_M, &sum_logM);
    E = S_f + S_p;
    for (int e = 0; e < Bf.E; e++) {
        U_out[4*e]=U[e].w; U_out[4*e+1]=U[e].x; U_out[4*e+2]=U[e].y; U_out[4*e+3]=U[e].z;
    }
    info_out[0] = E; info_out[1] = ginf; info_out[2] = (double)n_newt; info_out[3] = (double)tot_cg;
    info_out[4] = S_f; info_out[5] = S_p; info_out[6] = min_M; info_out[7] = sum_logM;

    free(is_odd); pperp_ws_free(&pws);
    free(U); free(U_try); free(Ut); free(V);
    free(g); free(g_prev); free(g_try); free(gp); free(gm);
    free(p); free(r); free(d); free(d_perp); free(Hd); free(s_prev);
    rbox_free(&Bf); rbox_free(&Bc);
}

/* ==================== 4. EXTERIOR COLLAR BALABAN-GF & RAW DIRICHLET MATVEC ==================== */
void wave71_lin_ext_balaban_gf_matvec(
    int L, const double c14[14], double kp_sp, double kp_tm, double b_reg,
    const double *U_in, const double *V_in, const double *g0_in,
    const int *active_edge, double xi_gf,
    const double *v_ext_in, double *w_ext_out
) {
    rbox_t Bf, Bc; rbox_init(&Bf, L, L, L, L); rbox_init(&Bc, L/2, L/2, L/2, L/2);
    int dim = 3 * Bf.E;
    uint8_t *is_odd = (uint8_t*)malloc((size_t)Bf.N);
    build_odd_mask(&Bf, is_odd);
    G4 *U  = (G4*)malloc((size_t)Bf.E * sizeof(G4));
    G4 *Ut = (G4*)malloc((size_t)Bf.E * sizeof(G4));
    G4 *V  = (G4*)malloc((size_t)Bc.E * sizeof(G4));
    for (int e = 0; e < Bf.E; e++) U[e] = (G4){U_in[4*e], U_in[4*e+1], U_in[4*e+2], U_in[4*e+3]};
    for (int e = 0; e < Bc.E; e++) V[e] = (G4){V_in[4*e], V_in[4*e+1], V_in[4*e+2], V_in[4*e+3]};

    double *v_full = (double*)calloc((size_t)dim, sizeof(double));
    int pos = 0;
    for (int e = 0; e < Bf.E; e++) {
        if (active_edge[e]) {
            v_full[3*e]   = v_ext_in[3*pos];
            v_full[3*e+1] = v_ext_in[3*pos+1];
            v_full[3*e+2] = v_ext_in[3*pos+2];
            pos++;
        }
    }
    double vn = 0.0; for (int i = 0; i < dim; i++) vn += v_full[i] * v_full[i];
    vn = sqrt(vn);
    if (vn < 1e-30) {
        memset(w_ext_out, 0, (size_t)(3 * pos) * sizeof(double));
        free(is_odd); free(U); free(Ut); free(V); free(v_full);
        rbox_free(&Bf); rbox_free(&Bc);
        return;
    }

    double *gp = (double*)malloc((size_t)dim * sizeof(double));
    double *gm = (double*)malloc((size_t)dim * sizeof(double));
    double h_fd = 1e-5, inv_vn = 1.0 / vn;
    for (int e = 0; e < Bf.E; e++) {
        double s = h_fd * inv_vn;
        Ut[e] = g_norm(g_mul(g_exp_su2( s*v_full[3*e],  s*v_full[3*e+1],  s*v_full[3*e+2]), U[e]));
    }
    eval_lin_fiber_grad_su2_rect(&Bf, &Bc, c14, kp_sp, kp_tm, b_reg, Ut, V, gp);
    for (int e = 0; e < Bf.E; e++) {
        double s = -h_fd * inv_vn;
        Ut[e] = g_norm(g_mul(g_exp_su2( s*v_full[3*e],  s*v_full[3*e+1],  s*v_full[3*e+2]), U[e]));
    }
    eval_lin_fiber_grad_su2_rect(&Bf, &Bc, c14, kp_sp, kp_tm, b_reg, Ut, V, gm);

    double *Hv = (double*)calloc((size_t)dim, sizeof(double));
    double inv2h = 0.5 / h_fd;
    for (int e = 0; e < Bf.E; e++) {
        if (!active_edge[e]) continue;
        int b3 = 3*e;
        double gx = g0_in[b3], gy = g0_in[b3+1], gz = g0_in[b3+2];
        double vx = v_full[b3]*inv_vn, vy = v_full[b3+1]*inv_vn, vz = v_full[b3+2]*inv_vn;
        Hv[b3+0] = vn * ((gp[b3+0] - gm[b3+0])*inv2h + (gy*vz - gz*vy));
        Hv[b3+1] = vn * ((gp[b3+1] - gm[b3+1])*inv2h + (gz*vx - gx*vz));
        Hv[b3+2] = vn * ((gp[b3+2] - gm[b3+2])*inv2h + (gx*vy - gy*vx));
    }

    if (xi_gf > 0.0) {
        double *jv  = (double*)calloc((size_t)(3 * Bf.N), sizeof(double));
        double *jjv = (double*)calloc((size_t)dim, sizeof(double));
        apply_JT_odd(&Bf, U, is_odd, v_full, jv);
        apply_J_odd(&Bf, U, is_odd, jv, jjv);
        for (int e = 0; e < Bf.E; e++) {
            if (!active_edge[e]) continue;
            Hv[3*e]   += xi_gf * jjv[3*e];
            Hv[3*e+1] += xi_gf * jjv[3*e+1];
            Hv[3*e+2] += xi_gf * jjv[3*e+2];
        }
        free(jv); free(jjv);
    }

    pos = 0;
    for (int e = 0; e < Bf.E; e++) {
        if (active_edge[e]) {
            w_ext_out[3*pos]   = Hv[3*e];
            w_ext_out[3*pos+1] = Hv[3*e+1];
            w_ext_out[3*pos+2] = Hv[3*e+2];
            pos++;
        }
    }
    free(is_odd); free(U); free(Ut); free(V); free(v_full); free(gp); free(gm); free(Hv);
    rbox_free(&Bf); rbox_free(&Bc);
}

/* ==================== 5. EXACT 1D-MODULATED ABELIAN SADDLE & 3D-BLOCH HESSIAN (1-LOOP AF!) ==================== */
double wave71_lin_eval_cell_abelian_grad_and_jac(
    int Lx, const double c14[14], double kp_sp, double kp_tm, double b_reg,
    const double *phi_cell_in, const double *theta_1d_in, int compute_jac,
    double *grad_cell_out, double *jac_cell_out, double *sum_logM_cell_out
) {
    rbox_t Bf, Bc; rbox_init(&Bf, 4, Lx, 4, 4); rbox_init(&Bc, 2, Lx/2, 2, 2);
    int D = 32 * Lx;
    G4 *U = (G4*)malloc((size_t)Bf.E * sizeof(G4));
    G4 *V = (G4*)malloc((size_t)Bc.E * sizeof(G4));
    for (int t=0; t<4; t++) for (int x=0; x<Lx; x++) for (int y=0; y<4; y++) for (int z=0; z<4; z++) {
        int s = rbox_site(&Bf, t, x, y, z);
        int bi = (((x*2 + (t&1))*2 + (y&1))*2 + (z&1))*4;
        for (int mu=0; mu<4; mu++) {
            double ph = phi_cell_in[bi + mu];
            U[4*s + mu] = (G4){cos(ph), 0.0, 0.0, sin(ph)};
        }
    }
    for (int ct=0; ct<2; ct++) for (int cx=0; cx<Bc.Lx; cx++) for (int cy=0; cy<2; cy++) for (int cz=0; cz<2; cz++) {
        int cs = rbox_site(&Bc, ct, cx, cy, cz);
        for (int mu=0; mu<4; mu++) {
            double th = theta_1d_in[cx*4 + mu];
            V[4*cs + mu] = (G4){cos(th), 0.0, 0.0, sin(th)};
        }
    }
    double sum_logM = 0.0;
    double S_f = eval_rp14_total_rect(&Bf, c14, U);
    double S_p = eval_lin_pin_energy_rect(&Bf, &Bc, kp_sp, kp_tm, b_reg, U, V, NULL, &sum_logM);
    double E_slice = (S_f + S_p) / 8.0;
    if (sum_logM_cell_out) *sum_logM_cell_out = sum_logM / 8.0;

    double *g = (double*)malloc((size_t)(3 * Bf.E) * sizeof(double));
    eval_lin_fiber_grad_su2_rect(&Bf, &Bc, c14, kp_sp, kp_tm, b_reg, U, V, g);
    for (int x=0; x<Lx; x++) for (int dt=0; dt<2; dt++) for (int dy=0; dy<2; dy++) for (int dz=0; dz<2; dz++) {
        int s = rbox_site(&Bf, dt, x, dy, dz);
        int bi = (((x*2 + dt)*2 + dy)*2 + dz)*4;
        for (int mu=0; mu<4; mu++) grad_cell_out[bi + mu] = g[3*(4*s + mu) + 2];
    }
    if (compute_jac && jac_cell_out) {
        double h = 1e-5, inv2h = 0.5 / h;
        double *gp = (double*)malloc((size_t)(3 * Bf.E) * sizeof(double));
        double *gm = (double*)malloc((size_t)(3 * Bf.E) * sizeof(double));
        for (int j = 0; j < D; j++) {
            int mu_j = j & 3, dz_j = (j>>2)&1, dy_j = (j>>3)&1, dt_j = (j>>4)&1, x_j = j>>5;
            double ph0 = phi_cell_in[j];
            for (int tc=0; tc<2; tc++) for (int yc=0; yc<2; yc++) for (int zc=0; zc<2; zc++) {
                int s = rbox_site(&Bf, 2*tc+dt_j, x_j, 2*yc+dy_j, 2*zc+dz_j);
                U[4*s + mu_j] = (G4){cos(ph0 + h), 0.0, 0.0, sin(ph0 + h)};
            }
            eval_lin_fiber_grad_su2_rect(&Bf, &Bc, c14, kp_sp, kp_tm, b_reg, U, V, gp);
            for (int tc=0; tc<2; tc++) for (int yc=0; yc<2; yc++) for (int zc=0; zc<2; zc++) {
                int s = rbox_site(&Bf, 2*tc+dt_j, x_j, 2*yc+dy_j, 2*zc+dz_j);
                U[4*s + mu_j] = (G4){cos(ph0 - h), 0.0, 0.0, sin(ph0 - h)};
            }
            eval_lin_fiber_grad_su2_rect(&Bf, &Bc, c14, kp_sp, kp_tm, b_reg, U, V, gm);
            for (int tc=0; tc<2; tc++) for (int yc=0; yc<2; yc++) for (int zc=0; zc<2; zc++) {
                int s = rbox_site(&Bf, 2*tc+dt_j, x_j, 2*yc+dy_j, 2*zc+dz_j);
                U[4*s + mu_j] = (G4){cos(ph0), 0.0, 0.0, sin(ph0)};
            }
            for (int x=0; x<Lx; x++) for (int dt=0; dt<2; dt++) for (int dy=0; dy<2; dy++) for (int dz=0; dz<2; dz++) {
                int s = rbox_site(&Bf, dt, x, dy, dz);
                int bi = (((x*2 + dt)*2 + dy)*2 + dz)*4;
                for (int mu=0; mu<4; mu++) {
                    int i = bi + mu;
                    jac_cell_out[(size_t)i * D + j] = (gp[3*(4*s+mu)+2] - gm[3*(4*s+mu)+2]) * inv2h;
                }
            }
        }
        free(gp); free(gm);
    }
    free(U); free(V); free(g); rbox_free(&Bf); rbox_free(&Bc);
    return E_slice;
}

void wave71_lin_extract_bloch_hess_real(
    int Lt, int Lx, int Ly, int Lz,
    const double c14[14], double kp_sp, double kp_tm, double b_reg,
    const double *phi_cell_in, const double *theta_1d_in, double h_fd,
    double *H_u1_out, double *H_wp_re_out, double *H_wp_im_out, double diag_errs[4]
) {
    rbox_t Bf, Bc; rbox_init(&Bf, Lt, Lx, Ly, Lz); rbox_init(&Bc, Lt/2, Lx/2, Ly/2, Lz/2);
    int Ltc = Bc.Lt, Lyc = Bc.Ly, Lzc = Bc.Lz;
    int Ncell = Ltc * Lyc * Lzc, D = 32 * Lx, dim = 3 * Bf.E;
    G4 *U = (G4*)malloc((size_t)Bf.E * sizeof(G4));
    G4 *V = (G4*)malloc((size_t)Bc.E * sizeof(G4));
    for (int t=0; t<Lt; t++) for (int x=0; x<Lx; x++) for (int y=0; y<Ly; y++) for (int z=0; z<Lz; z++) {
        int s = rbox_site(&Bf, t, x, y, z);
        int bi = (((x*2 + (t&1))*2 + (y&1))*2 + (z&1))*4;
        for (int mu=0; mu<4; mu++) {
            double ph = phi_cell_in[bi + mu];
            U[4*s + mu] = (G4){cos(ph), 0.0, 0.0, sin(ph)};
        }
    }
    for (int ct=0; ct<Ltc; ct++) for (int cx=0; cx<Bc.Lx; cx++) for (int cy=0; cy<Lyc; cy++) for (int cz=0; cz<Lzc; cz++) {
        int cs = rbox_site(&Bc, ct, cx, cy, cz);
        for (int mu=0; mu<4; mu++) {
            double th = theta_1d_in[cx*4 + mu];
            V[4*cs + mu] = (G4){cos(th), 0.0, 0.0, sin(th)};
        }
    }

    double *g0  = (double*)malloc((size_t)dim * sizeof(double));
    double *gp1 = (double*)malloc((size_t)dim * sizeof(double));
    double *gm1 = (double*)malloc((size_t)dim * sizeof(double));
    double *gp2 = (double*)malloc((size_t)dim * sizeof(double));
    double *gm2 = (double*)malloc((size_t)dim * sizeof(double));

    eval_lin_fiber_grad_su2_rect(&Bf, &Bc, c14, kp_sp, kp_tm, b_reg, U, V, g0);
    double g0_inf = 0.0;
    for (int i=0; i<dim; i++) { double ag = fabs(g0[i]); if (ag > g0_inf) g0_inf = ag; }

    int *ci_to_ef = (int*)malloc((size_t)(Ncell * D) * sizeof(int));
    for (int tc=0; tc<Ltc; tc++) for (int yc=0; yc<Lyc; yc++) for (int zc=0; zc<Lzc; zc++) {
        int c = (tc * Lyc + yc) * Lzc + zc;
        for (int x=0; x<Lx; x++) for (int dt=0; dt<2; dt++) for (int dy=0; dy<2; dy++) for (int dz=0; dz<2; dz++) {
            int s = rbox_site(&Bf, 2*tc + dt, x, 2*yc + dy, 2*zc + dz);
            int base_i = (((x*2 + dt)*2 + dy)*2 + dz)*4;
            for (int mu=0; mu<4; mu++) ci_to_ef[c * D + base_i + mu] = 4*s + mu;
        }
    }

    double inv12h = 1.0 / (12.0 * h_fd), h2 = 2.0 * h_fd;
    double max_decoup = 0.0;
    size_t stride_c = (size_t)D * (size_t)D;

    build_rsten14();
    rf2c_t f2c; build_rf2c_table(&Bf, &Bc, &f2c);
    int use_base = 0, use_diag = 0;
    for (int k=2; k<=7; k++) if (fabs(c14[k]) > 1e-14) use_base = 1;
    for (int k=8; k<=13; k++) if (fabs(c14[k]) > 1e-14) use_diag = 1;

    for (int j=0; j<D; j++) {
        int ej = ci_to_ef[0 * D + j];
        G4 u0 = U[ej];
        U[ej] = g_norm(g_mul(g_exp_su2(0.0, 0.0,  h_fd), u0)); eval_lin_local_touch_grad_su2(&Bf, &Bc, &f2c, c14, kp_sp, kp_tm, b_reg, use_base, use_diag, U, V, ej, gp1);
        U[ej] = g_norm(g_mul(g_exp_su2(0.0, 0.0, -h_fd), u0)); eval_lin_local_touch_grad_su2(&Bf, &Bc, &f2c, c14, kp_sp, kp_tm, b_reg, use_base, use_diag, U, V, ej, gm1);
        U[ej] = g_norm(g_mul(g_exp_su2(0.0, 0.0,  h2),   u0)); eval_lin_local_touch_grad_su2(&Bf, &Bc, &f2c, c14, kp_sp, kp_tm, b_reg, use_base, use_diag, U, V, ej, gp2);
        U[ej] = g_norm(g_mul(g_exp_su2(0.0, 0.0, -h2),   u0)); eval_lin_local_touch_grad_su2(&Bf, &Bc, &f2c, c14, kp_sp, kp_tm, b_reg, use_base, use_diag, U, V, ej, gm2);
        for (int c=0; c<Ncell; c++) {
            double *dst = H_u1_out + (size_t)c * stride_c;
            for (int i=0; i<D; i++) {
                int ei = ci_to_ef[c * D + i], b3 = 3*ei;
                double d0 = (-gp2[b3+0] + 8.0*gp1[b3+0] - 8.0*gm1[b3+0] + gm2[b3+0]) * inv12h;
                double d1 = (-gp2[b3+1] + 8.0*gp1[b3+1] - 8.0*gm1[b3+1] + gm2[b3+1]) * inv12h;
                double d2 = (-gp2[b3+2] + 8.0*gp1[b3+2] - 8.0*gm1[b3+2] + gm2[b3+2]) * inv12h;
                if (fabs(d0) > max_decoup) max_decoup = fabs(d0);
                if (fabs(d1) > max_decoup) max_decoup = fabs(d1);
                dst[(size_t)i * D + j] = d2;
            }
        }
        U[ej] = g_norm(g_mul(g_exp_su2( h_fd, 0.0, 0.0), u0)); eval_lin_local_touch_grad_su2(&Bf, &Bc, &f2c, c14, kp_sp, kp_tm, b_reg, use_base, use_diag, U, V, ej, gp1);
        U[ej] = g_norm(g_mul(g_exp_su2(-h_fd, 0.0, 0.0), u0)); eval_lin_local_touch_grad_su2(&Bf, &Bc, &f2c, c14, kp_sp, kp_tm, b_reg, use_base, use_diag, U, V, ej, gm1);
        U[ej] = g_norm(g_mul(g_exp_su2( h2,   0.0, 0.0), u0)); eval_lin_local_touch_grad_su2(&Bf, &Bc, &f2c, c14, kp_sp, kp_tm, b_reg, use_base, use_diag, U, V, ej, gp2);
        U[ej] = g_norm(g_mul(g_exp_su2(-h2,   0.0, 0.0), u0)); eval_lin_local_touch_grad_su2(&Bf, &Bc, &f2c, c14, kp_sp, kp_tm, b_reg, use_base, use_diag, U, V, ej, gm2);
        U[ej] = u0;
        for (int c=0; c<Ncell; c++) {
            double *dre = H_wp_re_out + (size_t)c * stride_c;
            double *dimv= H_wp_im_out + (size_t)c * stride_c;
            for (int i=0; i<D; i++) {
                int ei = ci_to_ef[c * D + i], b3 = 3*ei;
                double d0 = (-gp2[b3+0] + 8.0*gp1[b3+0] - 8.0*gm1[b3+0] + gm2[b3+0]) * inv12h;
                double d1 = (-gp2[b3+1] + 8.0*gp1[b3+1] - 8.0*gm1[b3+1] + gm2[b3+1]) * inv12h;
                double d2 = (-gp2[b3+2] + 8.0*gp1[b3+2] - 8.0*gm1[b3+2] + gm2[b3+2]) * inv12h;
                if (c == 0 && i == j) d1 += g0[b3+2];
                if (fabs(d2) > max_decoup) max_decoup = fabs(d2);
                dre[(size_t)i * D + j]  = d0;
                dimv[(size_t)i * D + j] = d1;
            }
        }
    }
    free_rf2c_table(&f2c);

    double max_u1_a = 0.0, max_wp_a = 0.0;
    for (int tc=0; tc<Ltc; tc++) for (int yc=0; yc<Lyc; yc++) for (int zc=0; zc<Lzc; zc++) {
        int c  = (tc * Lyc + yc) * Lzc + zc;
        int cm = (((Ltc - tc) % Ltc) * Lyc + ((Lyc - yc) % Lyc)) * Lzc + ((Lzc - zc) % Lzc);
        const double *u1a = H_u1_out    + (size_t)c  * stride_c, *u1b = H_u1_out    + (size_t)cm * stride_c;
        const double *rea = H_wp_re_out + (size_t)c  * stride_c, *reb = H_wp_re_out + (size_t)cm * stride_c;
        const double *ima = H_wp_im_out + (size_t)c  * stride_c, *imb = H_wp_im_out + (size_t)cm * stride_c;
        for (int i=0; i<D; i++) for (int j=0; j<D; j++) {
            double e1 = fabs(u1a[(size_t)i*D+j] - u1b[(size_t)j*D+i]);
            double e2 = fabs(rea[(size_t)i*D+j] - reb[(size_t)j*D+i]);
            double e3 = fabs(ima[(size_t)i*D+j] + imb[(size_t)j*D+i]);
            if (e1 > max_u1_a) max_u1_a = e1;
            if (e2 > max_wp_a) max_wp_a = e2;
            if (e3 > max_wp_a) max_wp_a = e3;
        }
    }
    diag_errs[0] = g0_inf; diag_errs[1] = max_decoup; diag_errs[2] = max_u1_a; diag_errs[3] = max_wp_a;
    free(U); free(V); free(g0); free(gp1); free(gm1); free(gp2); free(gm2); free(ci_to_ef);
    rbox_free(&Bf); rbox_free(&Bc);
}
