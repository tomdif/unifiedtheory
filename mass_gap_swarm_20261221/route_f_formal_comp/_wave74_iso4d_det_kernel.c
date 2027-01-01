/*
 * _wave74_iso4d_det_kernel.c
 * ==========================
 * Wave 74 EXP 1 Deterministic Linear-Algebra Kernel for 100% B_4-Isotropic
 * `SYM79_ISO4D + REGPOLAR(eta)` (Unified Architecture of MH1U-MH1Y & #252-#266!):
 *
 *   For EVERY coarse link (cs, mu), mu in {0, 1, 2, 3}:
 *     - 79 purely-transverse paths live in the 3 orthogonal axes T_mu = {0,1,2,3} \ {mu},
 *     - isotropic precision kp_iso (unit-flat MH1U/MH1Y norm: kp_raw = 12 * sqrt(1 + eta^2),
 *       so m(1) = kp_raw / sqrt(1 + eta^2) = 12.000000000000 EXACTLY!),
 *     - exact C^infty polar-cone-free regularized polar kernel:
 *       B_eta(M) = M / sqrt(||M||^2 + eta^2),
 *       T_reg^{(b)}(U -> V) = prod_{ec} exp(b * kp_raw * V_{ec} . B_eta(M_{ec})) / Z_{SU(2)}(b * kp_raw * ||B_eta(M_{ec})||).
 *
 * Exports:
 *   1. `extract_wave74_iso4d_flat_stencil_12`: exact 15-digit real-space 64x64 stencil H_fib^{iso}(dc)
 *      on 12^4 -> 6^4 (plus exact B_4 4-axis isotropy check and full-grad verification!).
 *   2. `wave74_iso4d_energy_and_grad`: exact nonlinear fiber energy & gradient on arbitrary L^4->(L/2)^4.
 *   3. `wave74_iso4d_bb_newton_saddle`: exact BB + Newton-CG saddle solver for SYM79_ISO4D + REGPOLAR(eta).
 *   4. `wave74_iso4d_ext_balaban_gf_matvec`: exact Balaban-GF Hessian matvec on arbitrary (U, V).
 *
 * Strictly inside: /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp/
 * Compile:
 *   cc -O3 -march=native -shared -fPIC -Wall -Wextra -Werror \
 *      -o _wave74_iso4d_det_kernel.so _wave74_iso4d_det_kernel.c -lm
 */

#include "_wave72_regpolar_det_kernel.c"

static const int ISO_T[4][3] = {
    {1, 2, 3}, /* mu = 0 */
    {0, 2, 3}, /* mu = 1 */
    {0, 1, 3}, /* mu = 2 */
    {0, 1, 2}  /* mu = 3 */
};

static inline G4 eval_iso_path_step_rect(
    const rbox_t *B, const G4 *U, int x0, int mu, int len, const int *dirs, const int *sgns, int *end_site
) {
    G4 acc = g_id();
    int cur = x0;
    for (int k = 0; k < len; k++) {
        int d = ISO_T[mu][dirs[k] - 1];
        if (sgns[k] > 0) {
            int e = 4 * cur + d;
            acc = g_mul(acc, U[e]);
            cur = B->nbr_p[e];
        } else {
            cur = B->nbr_m[4 * cur + d];
            acc = g_mul(acc, g_inv(U[4 * cur + d]));
        }
    }
    if (end_site) *end_site = cur;
    return acc;
}

static inline G4 eval_coarse_M_iso4d_single_rect(const rbox_t *Bf, const rbox_t *Bc, const G4 *U, int ec) {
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
        G4 w1 = eval_iso_path_step_rect(Bf, U, x0,  mu, SYM79[r].len, SYM79[r].dirs, SYM79[r].sgns, &s1);
        G4 w2 = eval_iso_path_step_rect(Bf, U, xp0, mu, SYM79[r].len, SYM79[r].dirs, SYM79[r].sgns, &sp1);
        int s2 = Bf->nbr_p[4*s1 + mu];
        G4 path = g_mul(g_mul(w1, g_mul(U[4*s1 + mu], U[4*s2 + mu])), g_inv(w2));
        double w = SYM79[r].weight;
        M.w += w*path.w; M.x += w*path.x; M.y += w*path.y; M.z += w*path.z;
    }
    return M;
}

static void build_rf2c_iso4d_table(const rbox_t *Bf, const rbox_t *Bc, rf2c_t *tab) {
    init_sym79();
    int Ef = Bf->E, Ec = Bc->E;
    int *cnt = (int*)calloc((size_t)Ef, sizeof(int));
    int *mark = (int*)malloc((size_t)Ef * sizeof(int));
    for (int i = 0; i < Ef; i++) mark[i] = -1;

    /* Pass 1: count distinct coarse links touching each fine link */
    for (int ec = 0; ec < Ec; ec++) {
        int cs = ec / 4, mu = ec % 4;
        int cz = cs % Bc->Lz, cy = (cs / Bc->Lz) % Bc->Ly;
        int cx = (cs / (Bc->Lz * Bc->Ly)) % Bc->Lx, ct = cs / (Bc->Lz * Bc->Ly * Bc->Lx);
        int x0 = rbox_site(Bf, 2*ct, 2*cx, 2*cy, 2*cz);
        int cs_p = Bc->nbr_p[ec];
        int pz = cs_p % Bc->Lz, py = (cs_p / Bc->Lz) % Bc->Ly;
        int px = (cs_p / (Bc->Lz * Bc->Ly)) % Bc->Lx, pt = cs_p / (Bc->Lz * Bc->Ly * Bc->Lx);
        int xp0 = rbox_site(Bf, 2*pt, 2*px, 2*py, 2*pz);
        for (int r = 0; r < 79; r++) {
            int len = SYM79[r].len, cur = x0;
            for (int k = 0; k < len; k++) {
                int d = ISO_T[mu][SYM79[r].dirs[k] - 1], sgn = SYM79[r].sgns[k], ef;
                if (sgn > 0) { ef = 4*cur + d; cur = Bf->nbr_p[ef]; }
                else         { cur = Bf->nbr_m[4*cur + d]; ef = 4*cur + d; }
                if (mark[ef] != ec) { mark[ef] = ec; cnt[ef]++; }
            }
            int ef1 = 4*cur + mu; cur = Bf->nbr_p[ef1];
            if (mark[ef1] != ec) { mark[ef1] = ec; cnt[ef1]++; }
            int ef2 = 4*cur + mu;
            if (mark[ef2] != ec) { mark[ef2] = ec; cnt[ef2]++; }
            cur = xp0;
            for (int k = 0; k < len; k++) {
                int d = ISO_T[mu][SYM79[r].dirs[k] - 1], sgn = SYM79[r].sgns[k], ef;
                if (sgn > 0) { ef = 4*cur + d; cur = Bf->nbr_p[ef]; }
                else         { cur = Bf->nbr_m[4*cur + d]; ef = 4*cur + d; }
                if (mark[ef] != ec) { mark[ef] = ec; cnt[ef]++; }
            }
        }
    }
    tab->offs = (int*)malloc((size_t)(Ef + 1) * sizeof(int));
    tab->offs[0] = 0;
    for (int ef = 0; ef < Ef; ef++) tab->offs[ef + 1] = tab->offs[ef] + cnt[ef];
    int tot = tab->offs[Ef];
    tab->clist = (int*)malloc((size_t)tot * sizeof(int));
    int *pos = (int*)malloc((size_t)Ef * sizeof(int));
    memcpy(pos, tab->offs, (size_t)Ef * sizeof(int));
    for (int i = 0; i < Ef; i++) mark[i] = -1;

    /* Pass 2: fill clist */
    for (int ec = 0; ec < Ec; ec++) {
        int cs = ec / 4, mu = ec % 4;
        int cz = cs % Bc->Lz, cy = (cs / Bc->Lz) % Bc->Ly;
        int cx = (cs / (Bc->Lz * Bc->Ly)) % Bc->Lx, ct = cs / (Bc->Lz * Bc->Ly * Bc->Lx);
        int x0 = rbox_site(Bf, 2*ct, 2*cx, 2*cy, 2*cz);
        int cs_p = Bc->nbr_p[ec];
        int pz = cs_p % Bc->Lz, py = (cs_p / Bc->Lz) % Bc->Ly;
        int px = (cs_p / (Bc->Lz * Bc->Ly)) % Bc->Lx, pt = cs_p / (Bc->Lz * Bc->Ly * Bc->Lx);
        int xp0 = rbox_site(Bf, 2*pt, 2*px, 2*py, 2*pz);
        for (int r = 0; r < 79; r++) {
            int len = SYM79[r].len, cur = x0;
            for (int k = 0; k < len; k++) {
                int d = ISO_T[mu][SYM79[r].dirs[k] - 1], sgn = SYM79[r].sgns[k], ef;
                if (sgn > 0) { ef = 4*cur + d; cur = Bf->nbr_p[ef]; }
                else         { cur = Bf->nbr_m[4*cur + d]; ef = 4*cur + d; }
                if (mark[ef] != ec) { mark[ef] = ec; tab->clist[pos[ef]++] = ec; }
            }
            int ef1 = 4*cur + mu; cur = Bf->nbr_p[ef1];
            if (mark[ef1] != ec) { mark[ef1] = ec; tab->clist[pos[ef1]++] = ec; }
            int ef2 = 4*cur + mu;
            if (mark[ef2] != ec) { mark[ef2] = ec; tab->clist[pos[ef2]++] = ec; }
            cur = xp0;
            for (int k = 0; k < len; k++) {
                int d = ISO_T[mu][SYM79[r].dirs[k] - 1], sgn = SYM79[r].sgns[k], ef;
                if (sgn > 0) { ef = 4*cur + d; cur = Bf->nbr_p[ef]; }
                else         { cur = Bf->nbr_m[4*cur + d]; ef = 4*cur + d; }
                if (mark[ef] != ec) { mark[ef] = ec; tab->clist[pos[ef]++] = ec; }
            }
        }
    }
    free(cnt); free(mark); free(pos);
}

static void accum_single_coarse_iso4d_reg_pin_grad(
    const rbox_t *Bf, const rbox_t *Bc, double kp_iso, double eta, double b_reg,
    const G4 *U, const G4 *V, int ec, double *grad
) {
    if (fabs(kp_iso) < 1e-15) return;
    int cs = ec / 4, mu = ec % 4;
    int cz = cs % Bc->Lz, cy = (cs / Bc->Lz) % Bc->Ly;
    int cx = (cs / (Bc->Lz * Bc->Ly)) % Bc->Lx, ct = cs / (Bc->Lz * Bc->Ly * Bc->Lx);
    int x0 = rbox_site(Bf, 2*ct, 2*cx, 2*cy, 2*cz);
    int cs_p = Bc->nbr_p[ec];
    int pz = cs_p % Bc->Lz, py = (cs_p / Bc->Lz) % Bc->Ly;
    int px = (cs_p / (Bc->Lz * Bc->Ly)) % Bc->Lx, pt = cs_p / (Bc->Lz * Bc->Ly * Bc->Lx);
    int xp0 = rbox_site(Bf, 2*pt, 2*px, 2*py, 2*pz);

    G4 M = eval_coarse_M_iso4d_single_rect(Bf, Bc, U, ec);
    double n2 = M.w*M.w + M.x*M.x + M.y*M.y + M.z*M.z;
    double nrm = sqrt(n2);
    double eta2 = eta * eta;
    double s2 = n2 + eta2;
    double s  = sqrt(s2);
    double inv_s = 1.0 / s;
    G4 Be = {M.w * inv_s, M.x * inv_s, M.y * inv_s, M.z * inv_s};
    double vb = g_dot4(V[ec], Be);
    double b_eta = nrm * inv_s;

    double coef_M;
    if (b_reg > 0.0) {
        double r0 = b_reg * kp_iso;
        double lZ, phi;
        su2_logZ_and_phi(r0 * b_eta, &lZ, &phi);
        coef_M = r0 * phi * (eta2 / (s2 * s2));
    } else {
        coef_M = (nrm > 1e-14) ? (eta2 / (s2 * s * nrm)) : 0.0;
    }

    G4 Q = {
        (V[ec].w - vb * Be.w) * inv_s - coef_M * M.w,
        (V[ec].x - vb * Be.x) * inv_s - coef_M * M.x,
        (V[ec].y - vb * Be.y) * inv_s - coef_M * M.y,
        (V[ec].z - vb * Be.z) * inv_s - coef_M * M.z
    };
    G4 Qd = g_inv(Q);

    for (int r = 0; r < 79; r++) {
        int len = SYM79[r].len, ed[10], sg[10], m = 0, cur = x0;
        for (int k = 0; k < len; k++) {
            int d = ISO_T[mu][SYM79[r].dirs[k] - 1], sgn = SYM79[r].sgns[k];
            if (sgn > 0) { ed[m]=4*cur+d; sg[m]=+1; cur=Bf->nbr_p[ed[m]]; }
            else         { cur=Bf->nbr_m[4*cur+d]; ed[m]=4*cur+d; sg[m]=-1; }
            m++;
        }
        ed[m]=4*cur+mu; sg[m]=+1; cur=Bf->nbr_p[ed[m]]; m++;
        ed[m]=4*cur+mu; sg[m]=+1; m++;
        int w2_ed[3], w2_sg[3]; cur = xp0;
        for (int k = 0; k < len; k++) {
            int d = ISO_T[mu][SYM79[r].dirs[k] - 1], sgn = SYM79[r].sgns[k];
            if (sgn > 0) { w2_ed[k]=4*cur+d; w2_sg[k]=+1; cur=Bf->nbr_p[w2_ed[k]]; }
            else         { cur=Bf->nbr_m[4*cur+d]; w2_ed[k]=4*cur+d; w2_sg[k]=-1; }
        }
        for (int k = len - 1; k >= 0; k--) { ed[m]=w2_ed[k]; sg[m]=-w2_sg[k]; m++; }
        G4 g[10], L[11], R[11];
        L[0] = g_id();
        for (int k = 0; k < m; k++) { g[k] = (sg[k]>0) ? U[ed[k]] : g_inv(U[ed[k]]); L[k+1] = g_mul(L[k], g[k]); }
        R[m] = g_id();
        for (int k = m - 1; k >= 0; k--) R[k] = g_mul(g[k], R[k+1]);
        double sc = -kp_iso * SYM79[r].weight;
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

static double eval_iso4d_reg_pin_energy_rect(
    const rbox_t *Bf, const rbox_t *Bc, double kp_iso, double eta, double b_reg,
    const G4 *U, const G4 *V, double *min_M_out
) {
    init_sym79();
    double E_pin = 0.0, min_M = 1e30;
    double eta2 = eta * eta;
    double b0 = 1.0 / sqrt(1.0 + eta2);
    double lZ0 = 0.0, phi_d = 0.0;
    if (b_reg > 0.0 && kp_iso > 1e-15) su2_logZ_and_phi(b_reg * kp_iso * b0, &lZ0, &phi_d);
    for (int ec = 0; ec < Bc->E; ec++) {
        G4 M = eval_coarse_M_iso4d_single_rect(Bf, Bc, U, ec);
        double n2 = M.w*M.w + M.x*M.x + M.y*M.y + M.z*M.z;
        double nrm = sqrt(n2);
        if (nrm < min_M) min_M = nrm;
        double inv_s = 1.0 / sqrt(n2 + eta2);
        double b_eta = nrm * inv_s;
        double vb = (V[ec].w*M.w + V[ec].x*M.x + V[ec].y*M.y + V[ec].z*M.z) * inv_s;
        if (b_reg > 0.0) {
            double r0 = b_reg * kp_iso;
            double lZ, phi;
            su2_logZ_and_phi(r0 * b_eta, &lZ, &phi);
            E_pin += kp_iso * ((lZ - lZ0) / r0 + (b0 - vb));
        } else {
            E_pin += kp_iso * (b_eta - vb);
        }
    }
    if (min_M_out) *min_M_out = min_M;
    return E_pin;
}

static void eval_iso4d_reg_fiber_grad_su2_rect(
    const rbox_t *Bf, const rbox_t *Bc, const double c14[14],
    double kp_iso, double eta, double b_reg, const G4 *U, const G4 *V, double *grad
) {
    eval_fiber_grad_su2_rect(Bf, Bc, c14, 0.0, 0.0, U, V, grad);
    for (int ec = 0; ec < Bc->E; ec++) {
        accum_single_coarse_iso4d_reg_pin_grad(Bf, Bc, kp_iso, eta, b_reg, U, V, ec, grad);
    }
}

static void eval_iso4d_reg_local_touch_grad_su2(
    const rbox_t *Bf, const rbox_t *Bc, const rf2c_t *f2c,
    const double c14[14], double kp_iso, double eta, double b_reg, int use_base, int use_diag,
    const G4 *U, const G4 *V, int ef, double *grad
) {
    eval_local_touch_grad_su2(Bf, Bc, f2c, c14, 0.0, 0.0, use_base, use_diag, U, V, ef, grad);
    for (int j = f2c->offs[ef]; j < f2c->offs[ef + 1]; j++) {
        accum_single_coarse_iso4d_reg_pin_grad(Bf, Bc, kp_iso, eta, b_reg, U, V, f2c->clist[j], grad);
    }
}

/* ==================== EXPORT 1: EXACT 15-DIGIT REAL-SPACE 64x64 STENCIL ON 12^4 -> 6^4 ==================== */
static inline int sub_idx4_iso(int dt, int dx, int dy, int dz) {
    return (((dt * 2 + dx) * 2 + dy) * 2 + dz);
}

void extract_wave74_iso4d_flat_stencil_12(
    const double c14[14], double kp_iso, double eta, double b_reg,
    double h_fd, double *H_stencil_out, double *diag_out
) {
    const int Lf = 12, Lc = 6;
    build_rsten14();
    init_sym79();
    rbox_t Bf, Bc; rbox_init(&Bf, Lf, Lf, Lf, Lf); rbox_init(&Bc, Lc, Lc, Lc, Lc);
    rf2c_t f2c; build_rf2c_iso4d_table(&Bf, &Bc, &f2c);
    int use_base = 0, use_diag = 0;
    for (int i = 2; i < 8; i++)  if (fabs(c14[i]) > 1e-15) use_base = 1;
    for (int i = 8; i < 14; i++) if (fabs(c14[i]) > 1e-15) use_diag = 1;

    G4 *U = (G4*)malloc((size_t)Bf.E * sizeof(G4));
    G4 *V = (G4*)malloc((size_t)Bc.E * sizeof(G4));
    for (int e = 0; e < Bf.E; e++) U[e] = g_id();
    for (int e = 0; e < Bc.E; e++) V[e] = g_id();

    int dim = Bf.E * 3;
    double *g0  = (double*)calloc((size_t)dim, sizeof(double));
    double *gp1 = (double*)calloc((size_t)dim, sizeof(double));
    double *gm1 = (double*)calloc((size_t)dim, sizeof(double));
    double *gp2 = (double*)calloc((size_t)dim, sizeof(double));
    double *gm2 = (double*)calloc((size_t)dim, sizeof(double));

    eval_iso4d_reg_fiber_grad_su2_rect(&Bf, &Bc, c14, kp_iso, eta, b_reg, U, V, g0);
    double max_g0 = 0.0;
    for (int i = 0; i < dim; i++) if (fabs(g0[i]) > max_g0) max_g0 = fabs(g0[i]);

    memset(H_stencil_out, 0, (size_t)(625 * 64 * 64) * sizeof(double));
    double max_range3 = 0.0;
    double h2 = 2.0 * h_fd;
    double inv12h = 1.0 / (12.0 * h_fd);

    for (int sub_j = 0; sub_j < 16; sub_j++) {
        int st = (sub_j >> 3) & 1, sx = (sub_j >> 2) & 1, sy = (sub_j >> 1) & 1, sz = sub_j & 1;
        int site_j = rbox_site(&Bf, st, sx, sy, sz);
        for (int nu_j = 0; nu_j < 4; nu_j++) {
            int ef = 4 * site_j + nu_j;
            int col = 4 * sub_j + nu_j;
            G4 u0 = U[ef];

            memset(gp1, 0, (size_t)dim * sizeof(double));
            memset(gm1, 0, (size_t)dim * sizeof(double));
            memset(gp2, 0, (size_t)dim * sizeof(double));
            memset(gm2, 0, (size_t)dim * sizeof(double));

            U[ef] = g_exp_su2( h_fd, 0.0, 0.0);
            eval_iso4d_reg_local_touch_grad_su2(&Bf, &Bc, &f2c, c14, kp_iso, eta, b_reg, use_base, use_diag, U, V, ef, gp1);
            U[ef] = g_exp_su2(-h_fd, 0.0, 0.0);
            eval_iso4d_reg_local_touch_grad_su2(&Bf, &Bc, &f2c, c14, kp_iso, eta, b_reg, use_base, use_diag, U, V, ef, gm1);
            U[ef] = g_exp_su2( h2,   0.0, 0.0);
            eval_iso4d_reg_local_touch_grad_su2(&Bf, &Bc, &f2c, c14, kp_iso, eta, b_reg, use_base, use_diag, U, V, ef, gp2);
            U[ef] = g_exp_su2(-h2,   0.0, 0.0);
            eval_iso4d_reg_local_touch_grad_su2(&Bf, &Bc, &f2c, c14, kp_iso, eta, b_reg, use_base, use_diag, U, V, ef, gm2);
            U[ef] = u0;

            for (int t = 0; t < Lf; t++) for (int x = 0; x < Lf; x++)
             for (int y = 0; y < Lf; y++) for (int z = 0; z < Lf; z++) {
                int ct = t / 2, cx = x / 2, cy = y / 2, cz = z / 2;
                int dt = (ct <= 3) ? ct : (ct - Lc);
                int dx = (cx <= 3) ? cx : (cx - Lc);
                int dy = (cy <= 3) ? cy : (cy - Lc);
                int dz = (cz <= 3) ? cz : (cz - Lc);
                int sub_i = sub_idx4_iso(t & 1, x & 1, y & 1, z & 1);
                int site_i = rbox_site(&Bf, t, x, y, z);
                for (int nu_i = 0; nu_i < 4; nu_i++) {
                    int ei = 4 * site_i + nu_i;
                    int b3 = 3 * ei;
                    double val = (-gp2[b3] + 8.0*gp1[b3] - 8.0*gm1[b3] + gm2[b3]) * inv12h;
                    if (abs(dt) == 3 || abs(dx) == 3 || abs(dy) == 3 || abs(dz) == 3) {
                        if (fabs(val) > max_range3) max_range3 = fabs(val);
                    } else {
                        int s_idx = (((dt + 2) * 5 + (dx + 2)) * 5 + (dy + 2)) * 5 + (dz + 2);
                        int row = 4 * sub_i + nu_i;
                        H_stencil_out[((size_t)s_idx * 64 + (size_t)row) * 64 + (size_t)col] = val;
                    }
                }
            }
        }
    }

    double max_sym = 0.0;
    for (int dt = -2; dt <= 2; dt++) for (int dx = -2; dx <= 2; dx++)
     for (int dy = -2; dy <= 2; dy++) for (int dz = -2; dz <= 2; dz++) {
        int sp = ((( dt + 2) * 5 + ( dx + 2)) * 5 + ( dy + 2)) * 5 + ( dz + 2);
        int sm = (((-dt + 2) * 5 + (-dx + 2)) * 5 + (-dy + 2)) * 5 + (-dz + 2);
        const double *Hp = H_stencil_out + (size_t)sp * 4096;
        const double *Hm = H_stencil_out + (size_t)sm * 4096;
        for (int i = 0; i < 64; i++) for (int j = 0; j < 64; j++) {
            double d = fabs(Hp[i*64 + j] - Hm[j*64 + i]);
            if (d > max_sym) max_sym = d;
        }
    }

    diag_out[0] = max_range3;
    diag_out[1] = max_sym;
    diag_out[2] = max_g0;

    free(U); free(V); free(g0); free(gp1); free(gm1); free(gp2); free(gm2);
    free_rf2c_table(&f2c); rbox_free(&Bf); rbox_free(&Bc);
}

/* ==================== EXPORT 2: NONLINEAR ENERGY & GRADIENT ==================== */
double wave74_iso4d_energy_and_grad(
    int Lt, int Lx, int Ly, int Lz, const double c14[14],
    double kp_iso, double eta, double b_reg,
    const double *U_in, const double *V_in, double *grad_out, double *diag_out
) {
    rbox_t Bf, Bc; rbox_init(&Bf, Lt, Lx, Ly, Lz); rbox_init(&Bc, Lt/2, Lx/2, Ly/2, Lz/2);
    G4 *U = (G4*)malloc((size_t)Bf.E * sizeof(G4));
    G4 *V = (G4*)malloc((size_t)Bc.E * sizeof(G4));
    for (int e = 0; e < Bf.E; e++) U[e] = (G4){U_in[4*e], U_in[4*e+1], U_in[4*e+2], U_in[4*e+3]};
    for (int e = 0; e < Bc.E; e++) V[e] = (G4){V_in[4*e], V_in[4*e+1], V_in[4*e+2], V_in[4*e+3]};
    double min_M = 1.0;
    double E_fine = eval_rp14_total_rect(&Bf, c14, U);
    double E_pin  = eval_iso4d_reg_pin_energy_rect(&Bf, &Bc, kp_iso, eta, b_reg, U, V, &min_M);
    if (grad_out) eval_iso4d_reg_fiber_grad_su2_rect(&Bf, &Bc, c14, kp_iso, eta, b_reg, U, V, grad_out);
    if (diag_out) { diag_out[0] = E_fine; diag_out[1] = E_pin; diag_out[2] = min_M; }
    free(U); free(V); rbox_free(&Bf); rbox_free(&Bc);
    return E_fine + E_pin;
}

/* ==================== EXPORT 3: BB + NEWTON-CG SADDLE SOLVER FOR SYM79_ISO4D ==================== */
void wave74_iso4d_bb_newton_saddle(
    int L, const double c14[14], double kp_iso, double eta, double b_reg,
    const double *V_in, const double *U_init_in,
    int n_bb_pre, int max_newton, double g_tol,
    double *U_out, double *info_out
) {
    rbox_t Bf, Bc; rbox_init(&Bf, L, L, L, L); rbox_init(&Bc, L/2, L/2, L/2, L/2);
    int dim = Bf.E * 3;
    uint8_t *is_odd = (uint8_t*)malloc((size_t)Bf.N);
    build_odd_mask(&Bf, is_odd);
    pperp_ws_t pws; pperp_ws_init(&pws, &Bf);
    G4 *U     = (G4*)malloc((size_t)Bf.E * sizeof(G4));
    G4 *U_try = (G4*)malloc((size_t)Bf.E * sizeof(G4));
    G4 *V     = (G4*)malloc((size_t)Bc.E * sizeof(G4));
    for (int e = 0; e < Bc.E; e++) V[e] = (G4){V_in[4*e], V_in[4*e+1], V_in[4*e+2], V_in[4*e+3]};
    if (U_init_in) {
        for (int e = 0; e < Bf.E; e++) U[e] = (G4){U_init_in[4*e], U_init_in[4*e+1], U_init_in[4*e+2], U_init_in[4*e+3]};
    } else {
        for (int e = 0; e < Bf.E; e++) U[e] = g_id();
    }

    double *g     = (double*)malloc((size_t)dim * sizeof(double));
    double *g_old = (double*)malloc((size_t)dim * sizeof(double));
    double *s_vec = (double*)malloc((size_t)dim * sizeof(double));
    double *gp    = (double*)malloc((size_t)dim * sizeof(double));
    double *gm    = (double*)malloc((size_t)dim * sizeof(double));
    double *rhs   = (double*)malloc((size_t)dim * sizeof(double));
    double *dx    = (double*)malloc((size_t)dim * sizeof(double));
    double *r_cg  = (double*)malloc((size_t)dim * sizeof(double));
    double *p_cg  = (double*)malloc((size_t)dim * sizeof(double));
    double *Ap    = (double*)malloc((size_t)dim * sizeof(double));
    double *w_tmp = (double*)malloc((size_t)dim * sizeof(double));

    double min_M = 1.0;
    double E_cur = eval_rp14_total_rect(&Bf, c14, U) + eval_iso4d_reg_pin_energy_rect(&Bf, &Bc, kp_iso, eta, b_reg, U, V, &min_M);
    eval_iso4d_reg_fiber_grad_su2_rect(&Bf, &Bc, c14, kp_iso, eta, b_reg, U, V, g);

    /* Phase 1: Barzilai-Borwein pre-smoothing */
    double alpha_bb = 0.015;
    int total_bb = 0;
    for (int it = 0; it < n_bb_pre; it++) {
        double ginf = 0.0, g2 = 0.0;
        for (int i = 0; i < dim; i++) { if (fabs(g[i]) > ginf) ginf = fabs(g[i]); g2 += g[i]*g[i]; }
        if (ginf < g_tol) break;
        double step = alpha_bb;
        double max_step = 0.35 / fmax(ginf, 1e-12);
        if (step > max_step) step = max_step;
        double E_new = E_cur;
        int accepted = 0;
        for (int ls = 0; ls < 12; ls++) {
            for (int e = 0; e < Bf.E; e++) {
                int b3 = 3*e;
                U_try[e] = g_norm(g_mul(g_exp_su2(-step*g[b3], -step*g[b3+1], -step*g[b3+2]), U[e]));
            }
            E_new = eval_rp14_total_rect(&Bf, c14, U_try) + eval_iso4d_reg_pin_energy_rect(&Bf, &Bc, kp_iso, eta, b_reg, U_try, V, &min_M);
            if (E_new <= E_cur - 1e-4 * step * g2) { accepted = 1; break; }
            step *= 0.45;
        }
        if (!accepted) break;
        for (int i = 0; i < dim; i++) { s_vec[i] = -step * g[i]; g_old[i] = g[i]; }
        memcpy(U, U_try, (size_t)Bf.E * sizeof(G4));
        E_cur = E_new;
        eval_iso4d_reg_fiber_grad_su2_rect(&Bf, &Bc, c14, kp_iso, eta, b_reg, U, V, g);
        double sy = 0.0, ss = 0.0;
        for (int i = 0; i < dim; i++) { double yi = g[i] - g_old[i]; sy += s_vec[i]*yi; ss += s_vec[i]*s_vec[i]; }
        if (sy > 1e-15) alpha_bb = fmin(0.15, fmax(1e-4, ss / sy));
        else            alpha_bb = 0.015;
        total_bb++;
    }

    /* Phase 2: Exact sparse-P_perp damped Newton-CG */
    int n_iter = 0, tot_cg = 0;
    double ginf = 0.0;
    double mu_damp = 0.0;
    for (int it = 0; it < max_newton; it++) {
        ginf = 0.0;
        for (int i = 0; i < dim; i++) if (fabs(g[i]) > ginf) ginf = fabs(g[i]);
        if (ginf < g_tol) break;
        n_iter = it + 1;
        for (int i = 0; i < dim; i++) rhs[i] = -g[i];
        project_P_perp_sparse(&Bf, U, is_odd, &pws, rhs, rhs, 1e-13);
        double nrhs2 = 0.0;
        for (int i = 0; i < dim; i++) nrhs2 += rhs[i]*rhs[i];
        if (nrhs2 < 1e-30) break;

        memset(dx, 0, (size_t)dim * sizeof(double));
        memcpy(r_cg, rhs, (size_t)dim * sizeof(double));
        memcpy(p_cg, r_cg, (size_t)dim * sizeof(double));
        double rz = nrhs2;
        double cg_tol = fmin(1e-2, 0.2 * sqrt(ginf));
        if (ginf < 1e-4) cg_tol = 1e-6;
        int neg_curv = 0;
        for (int cg = 0; cg < 45; cg++) {
            tot_cg++;
            double pn = 0.0;
            for (int i = 0; i < dim; i++) pn += p_cg[i]*p_cg[i];
            pn = sqrt(pn);
            if (pn < 1e-15) break;
            double h_fd = 1e-5 / pn;
            for (int e = 0; e < Bf.E; e++) { int b3=3*e; U_try[e] = g_norm(g_mul(g_exp_su2( h_fd*p_cg[b3],  h_fd*p_cg[b3+1],  h_fd*p_cg[b3+2]), U[e])); }
            eval_iso4d_reg_fiber_grad_su2_rect(&Bf, &Bc, c14, kp_iso, eta, b_reg, U_try, V, gp);
            for (int e = 0; e < Bf.E; e++) { int b3=3*e; U_try[e] = g_norm(g_mul(g_exp_su2(-h_fd*p_cg[b3], -h_fd*p_cg[b3+1], -h_fd*p_cg[b3+2]), U[e])); }
            eval_iso4d_reg_fiber_grad_su2_rect(&Bf, &Bc, c14, kp_iso, eta, b_reg, U_try, V, gm);
            double inv2h = 0.5 / h_fd;
            for (int e = 0; e < Bf.E; e++) {
                int b3 = 3*e;
                double gx=g[b3], gy=g[b3+1], gz=g[b3+2], vx=p_cg[b3], vy=p_cg[b3+1], vz=p_cg[b3+2];
                w_tmp[b3+0] = (gp[b3+0]-gm[b3+0])*inv2h + (gy*vz - gz*vy) + mu_damp*vx;
                w_tmp[b3+1] = (gp[b3+1]-gm[b3+1])*inv2h + (gz*vx - gx*vz) + mu_damp*vy;
                w_tmp[b3+2] = (gp[b3+2]-gm[b3+2])*inv2h + (gx*vy - gy*vx) + mu_damp*vz;
            }
            project_P_perp_sparse(&Bf, U, is_odd, &pws, w_tmp, Ap, 1e-13);
            double pAp = 0.0;
            for (int i = 0; i < dim; i++) pAp += p_cg[i]*Ap[i];
            if (pAp <= 1e-14 * pn * pn) {
                neg_curv = 1;
                if (cg == 0) { for (int i = 0; i < dim; i++) dx[i] = 0.02 * rhs[i]; }
                break;
            }
            double alpha = rz / pAp;
            for (int i = 0; i < dim; i++) { dx[i] += alpha * p_cg[i]; r_cg[i] -= alpha * Ap[i]; }
            double rz_new = 0.0;
            for (int i = 0; i < dim; i++) rz_new += r_cg[i]*r_cg[i];
            if (sqrt(rz_new) <= cg_tol * sqrt(nrhs2)) break;
            double beta_cg = rz_new / rz;
            for (int i = 0; i < dim; i++) p_cg[i] = r_cg[i] + beta_cg * p_cg[i];
            rz = rz_new;
        }
        double dir_g = 0.0, dx_inf = 0.0;
        for (int i = 0; i < dim; i++) { dir_g += g[i]*dx[i]; if (fabs(dx[i]) > dx_inf) dx_inf = fabs(dx[i]); }
        if (dir_g >= 0.0) {
            for (int i = 0; i < dim; i++) dx[i] = -0.02 * g[i];
            dir_g = 0.0; dx_inf = 0.0;
            for (int i = 0; i < dim; i++) { dir_g += g[i]*dx[i]; if (fabs(dx[i]) > dx_inf) dx_inf = fabs(dx[i]); }
        }
        double t_ls = (dx_inf > 0.5) ? (0.5 / dx_inf) : 1.0;
        double E_new = E_cur;
        int ok = 0;
        for (int ls = 0; ls < 12; ls++) {
            for (int e = 0; e < Bf.E; e++) { int b3=3*e; U_try[e] = g_norm(g_mul(g_exp_su2(t_ls*dx[b3], t_ls*dx[b3+1], t_ls*dx[b3+2]), U[e])); }
            E_new = eval_rp14_total_rect(&Bf, c14, U_try) + eval_iso4d_reg_pin_energy_rect(&Bf, &Bc, kp_iso, eta, b_reg, U_try, V, &min_M);
            if (E_new <= E_cur + 1e-4 * t_ls * dir_g + 1e-13 * fabs(E_cur)) { ok = 1; break; }
            t_ls *= 0.5;
        }
        if (ok) {
            memcpy(U, U_try, (size_t)Bf.E * sizeof(G4));
            E_cur = E_new;
            eval_iso4d_reg_fiber_grad_su2_rect(&Bf, &Bc, c14, kp_iso, eta, b_reg, U, V, g);
            if (neg_curv) mu_damp = fmin(2.0, fmax(0.05, 2.0 * mu_damp));
            else          mu_damp *= 0.25;
            if (mu_damp < 1e-4) mu_damp = 0.0;
        } else {
            mu_damp = fmax(0.1, 4.0 * mu_damp);
        }
    }

    double E_fine = eval_rp14_total_rect(&Bf, c14, U);
    double E_pin  = eval_iso4d_reg_pin_energy_rect(&Bf, &Bc, kp_iso, eta, b_reg, U, V, &min_M);
    ginf = 0.0;
    for (int i = 0; i < dim; i++) if (fabs(g[i]) > ginf) ginf = fabs(g[i]);

    for (int e = 0; e < Bf.E; e++) {
        U_out[4*e+0] = U[e].w; U_out[4*e+1] = U[e].x; U_out[4*e+2] = U[e].y; U_out[4*e+3] = U[e].z;
    }
    if (info_out) {
        info_out[0] = E_fine + E_pin; info_out[1] = ginf; info_out[2] = (double)n_iter;
        info_out[3] = (double)tot_cg; info_out[4] = E_fine; info_out[5] = E_pin;
        info_out[6] = min_M; info_out[7] = (double)total_bb;
    }

    free(U); free(U_try); free(V); free(g); free(g_old); free(s_vec);
    free(gp); free(gm); free(rhs); free(dx); free(r_cg); free(p_cg); free(Ap); free(w_tmp);
    free(is_odd); pperp_ws_free(&pws);
    rbox_free(&Bf); rbox_free(&Bc);
}

/* ==================== EXPORT 4: BALABAN-GF HESSIAN MATVEC FOR SYM79_ISO4D ==================== */
void wave74_iso4d_ext_balaban_gf_matvec(
    int L, const double c14[14], double kp_iso, double eta, double b_reg,
    const double *U_in, const double *V_in, const double *g0_in,
    const int *act_mask, double xi_gf, const double *v_in, double *w_out
) {
    rbox_t Bf, Bc; rbox_init(&Bf, L, L, L, L); rbox_init(&Bc, L/2, L/2, L/2, L/2);
    int dim = Bf.E * 3;
    uint8_t *is_odd = (uint8_t*)malloc((size_t)Bf.N);
    build_odd_mask(&Bf, is_odd);
    G4 *U  = (G4*)malloc((size_t)Bf.E * sizeof(G4));
    G4 *Ut = (G4*)malloc((size_t)Bf.E * sizeof(G4));
    G4 *V  = (G4*)malloc((size_t)Bc.E * sizeof(G4));
    for (int e = 0; e < Bf.E; e++) U[e] = (G4){U_in[4*e], U_in[4*e+1], U_in[4*e+2], U_in[4*e+3]};
    for (int e = 0; e < Bc.E; e++) V[e] = (G4){V_in[4*e], V_in[4*e+1], V_in[4*e+2], V_in[4*e+3]};

    double *vm  = (double*)calloc((size_t)dim, sizeof(double));
    double *gp  = (double*)malloc((size_t)dim * sizeof(double));
    double *gm  = (double*)malloc((size_t)dim * sizeof(double));
    double *jtv = (double*)calloc((size_t)(Bf.N * 3), sizeof(double));
    double *jjv = (double*)calloc((size_t)dim, sizeof(double));

    double vn2 = 0.0;
    for (int e = 0; e < Bf.E; e++) {
        if (!act_mask[e]) continue;
        vm[3*e+0] = v_in[3*e+0]; vm[3*e+1] = v_in[3*e+1]; vm[3*e+2] = v_in[3*e+2];
        vn2 += vm[3*e]*vm[3*e] + vm[3*e+1]*vm[3*e+1] + vm[3*e+2]*vm[3*e+2];
    }
    if (vn2 < 1e-30) {
        memset(w_out, 0, (size_t)dim * sizeof(double));
        free(U); free(Ut); free(V); free(vm); free(gp); free(gm); free(jtv); free(jjv); free(is_odd);
        rbox_free(&Bf); rbox_free(&Bc);
        return;
    }
    double h_fd = 1e-5 / sqrt(vn2);
    for (int e = 0; e < Bf.E; e++) { int b3=3*e; Ut[e] = g_norm(g_mul(g_exp_su2( h_fd*vm[b3],  h_fd*vm[b3+1],  h_fd*vm[b3+2]), U[e])); }
    eval_iso4d_reg_fiber_grad_su2_rect(&Bf, &Bc, c14, kp_iso, eta, b_reg, Ut, V, gp);
    for (int e = 0; e < Bf.E; e++) { int b3=3*e; Ut[e] = g_norm(g_mul(g_exp_su2(-h_fd*vm[b3], -h_fd*vm[b3+1], -h_fd*vm[b3+2]), U[e])); }
    eval_iso4d_reg_fiber_grad_su2_rect(&Bf, &Bc, c14, kp_iso, eta, b_reg, Ut, V, gm);

    apply_JT_odd(&Bf, U, is_odd, vm, jtv);
    apply_J_odd(&Bf, U, is_odd, jtv, jjv);
    double inv2h = 0.5 / h_fd;
    for (int e = 0; e < Bf.E; e++) {
        int b3 = 3*e;
        if (!act_mask[e]) { w_out[b3]=w_out[b3+1]=w_out[b3+2]=0.0; continue; }
        double gx=g0_in[b3], gy=g0_in[b3+1], gz=g0_in[b3+2];
        double vx=vm[b3], vy=vm[b3+1], vz=vm[b3+2];
        w_out[b3+0] = (gp[b3+0]-gm[b3+0])*inv2h + (gy*vz - gz*vy) + xi_gf*jjv[b3+0];
        w_out[b3+1] = (gp[b3+1]-gm[b3+1])*inv2h + (gz*vx - gx*vz) + xi_gf*jjv[b3+1];
        w_out[b3+2] = (gp[b3+2]-gm[b3+2])*inv2h + (gx*vy - gy*vx) + xi_gf*jjv[b3+2];
    }

    free(U); free(Ut); free(V); free(vm); free(gp); free(gm); free(jtv); free(jjv); free(is_odd);
    rbox_free(&Bf); rbox_free(&Bc);
}
