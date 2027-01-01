/*
 * _wave73_bloch_stencil_kernel.c
 * ==============================
 * Wave 73 EXP 1A Deterministic Linear-Algebra Kernel (ZERO MC Noise!):
 *   1. `extract_wave73_flat_stencil_12`: extracts the EXACT 15-digit real-space 64x64 cell-to-cell
 *      Hessian stencil H_fib(dc) for dc in {-2,-1,0,1,2}^4 (and checks |dc|_inf == 3 is identically 0!)
 *      directly from the nonlinear `eval_reg_local_touch_grad_su2` C kernel on a 12^4 -> 6^4 torus
 *      via 4th-order Richardson central FD at flat U = V = I (exact to ~1e-15 since odd derivatives vanish!).
 *   2. `eval_wave73_bloch_grid_c64`: given the compressed nonzero stencil H_gf(dc) (64x64) and
 *      J_odd(dc) (64x15), evaluates exact complex-strip 64x64 fine-Fourier-equivalent symbols
 *        H_gf^{fine}(p_r, m0) = D(m0) [ sum_{dc} exp(-i p_r . dc - 2 m0 . dc) H_gf(dc) ] D(m0)^{-1}
 *        J_f(p_r, m0), J_b(p_r, m0), Delta_odd(p_r, m0) = J_b * J_f
 *      across an arbitrary batch of coarse momenta p_r and complex shift vector m0[4] (fine-lattice rate;
 *      coarse-momentum shift is delta = 2 * m0)!
 *
 * Strictly inside: /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp/
 * Compile:
 *   cc -O3 -march=native -shared -fPIC -Wall -Wextra -Werror \
 *      -o _wave73_bloch_stencil_kernel.so _wave73_bloch_stencil_kernel.c -lm
 */

#include "_wave72_regpolar_det_kernel.c"

static inline int sub_idx4(int dt, int dx, int dy, int dz) {
    return (((dt * 2 + dx) * 2 + dy) * 2 + dz);
}

/*
 * Extract exact 64x64 real-space fiber Hessian stencil H_fib(dc) on a 12^4 -> 6^4 torus!
 *   H_stencil_out: shape [625, 64, 64] indexed by (((dt+2)*5 + (dx+2))*5 + (dy+2))*5 + (dz+2),
 *                  where dc = (dt, dx, dy, dz) in {-2,-1,0,1,2}^4 represents row_cell - col_cell!
 *   diag_out[0]: max |H_fib(dc)| for |dc|_inf == 3 (MUST be < 1e-13!)
 *   diag_out[1]: max |H_fib(-dc) - H_fib(dc)^T| symmetry error (MUST be < 1e-13!)
 *   diag_out[2]: max |grad(U=I, V=I)| (MUST be 0.0!)
 */
void extract_wave73_flat_stencil_12(
    const double c14[14], double kp_sp, double kp_tm, double eta, double b_reg,
    double h_fd, double *H_stencil_out, double *diag_out
) {
    const int Lf = 12, Lc = 6;
    build_rsten14();
    init_sym79();
    rbox_t Bf, Bc; rbox_init(&Bf, Lf, Lf, Lf, Lf); rbox_init(&Bc, Lc, Lc, Lc, Lc);
    rf2c_t f2c; build_rf2c_table(&Bf, &Bc, &f2c);
    int use_base = 0, use_diag = 0;
    for (int i = 2; i < 8; i++)  if (fabs(c14[i]) > 1e-15) use_base = 1;
    for (int i = 8; i < 14; i++) if (fabs(c14[i]) > 1e-15) use_diag = 1;

    G4 *U  = (G4*)malloc((size_t)Bf.E * sizeof(G4));
    G4 *V  = (G4*)malloc((size_t)Bc.E * sizeof(G4));
    for (int e = 0; e < Bf.E; e++) U[e] = g_id();
    for (int e = 0; e < Bc.E; e++) V[e] = g_id();

    int dim = Bf.E * 3;
    double *g0  = (double*)calloc((size_t)dim, sizeof(double));
    double *gp1 = (double*)calloc((size_t)dim, sizeof(double));
    double *gm1 = (double*)calloc((size_t)dim, sizeof(double));
    double *gp2 = (double*)calloc((size_t)dim, sizeof(double));
    double *gm2 = (double*)calloc((size_t)dim, sizeof(double));

    eval_reg_fiber_grad_su2_rect(&Bf, &Bc, c14, kp_sp, kp_tm, eta, b_reg, U, V, g0);
    double max_g0 = 0.0;
    for (int i = 0; i < dim; i++) if (fabs(g0[i]) > max_g0) max_g0 = fabs(g0[i]);

    memset(H_stencil_out, 0, (size_t)(625 * 64 * 64) * sizeof(double));
    double max_range3 = 0.0;

    /* Perturb each of the 64 fine links in coarse cell (0,0,0,0) along color a = 0 */
    double h2 = 2.0 * h_fd;
    double inv12h = 1.0 / (12.0 * h_fd);
    for (int sub_j = 0; sub_j < 16; sub_j++) {
        int st = (sub_j >> 3) & 1, sx = (sub_j >> 2) & 1, sy = (sub_j >> 1) & 1, sz = sub_j & 1;
        int site_j = rbox_site(&Bf, st, sx, sy, sz);
        for (int nu_j = 0; nu_j < 4; nu_j++) {
            int ef = 4 * site_j + nu_j;
            int col = 4 * sub_j + nu_j;
            G4 u0 = U[ef];

            /* Reset buffers only around touched entries? Just memset dim doubles (~0.5 MB, fast) */
            memset(gp1, 0, (size_t)dim * sizeof(double));
            memset(gm1, 0, (size_t)dim * sizeof(double));
            memset(gp2, 0, (size_t)dim * sizeof(double));
            memset(gm2, 0, (size_t)dim * sizeof(double));

            U[ef] = g_exp_su2( h_fd, 0.0, 0.0);
            eval_reg_local_touch_grad_su2(&Bf, &Bc, &f2c, c14, kp_sp, kp_tm, eta, b_reg, use_base, use_diag, U, V, ef, gp1);
            U[ef] = g_exp_su2(-h_fd, 0.0, 0.0);
            eval_reg_local_touch_grad_su2(&Bf, &Bc, &f2c, c14, kp_sp, kp_tm, eta, b_reg, use_base, use_diag, U, V, ef, gm1);
            U[ef] = g_exp_su2( h2,   0.0, 0.0);
            eval_reg_local_touch_grad_su2(&Bf, &Bc, &f2c, c14, kp_sp, kp_tm, eta, b_reg, use_base, use_diag, U, V, ef, gp2);
            U[ef] = g_exp_su2(-h2,   0.0, 0.0);
            eval_reg_local_touch_grad_su2(&Bf, &Bc, &f2c, c14, kp_sp, kp_tm, eta, b_reg, use_base, use_diag, U, V, ef, gm2);
            U[ef] = u0;

            /* Collect column values for all fine links in 12^4 */
            for (int t = 0; t < Lf; t++) for (int x = 0; x < Lf; x++)
             for (int y = 0; y < Lf; y++) for (int z = 0; z < Lf; z++) {
                int ct = t / 2, cx = x / 2, cy = y / 2, cz = z / 2;
                int dt = (ct <= 3) ? ct : (ct - Lc);
                int dx = (cx <= 3) ? cx : (cx - Lc);
                int dy = (cy <= 3) ? cy : (cy - Lc);
                int dz = (cz <= 3) ? cz : (cz - Lc);
                int sub_i = sub_idx4(t & 1, x & 1, y & 1, z & 1);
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

    /* Check exact real-space symmetry H(-dc) == H(dc)^T */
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

/*
 * Fast C batch evaluator of complex-strip 64x64 symbol H_gf^{fine}(p_r, m0) from compressed nonzero stencil!
 *   n_st:    number of nonzero coarse shifts dc
 *   dc_arr:  [n_st * 4] int shifts (dt, dx, dy, dz)
 *   H_arr:   [n_st * 4096] double matrices ALREADY pre-weighted by fine-coord similarity:
 *              H_w[k, i, j] = exp(-m0 . (2*dc[k] + s_i - s_j)) * H_gf(dc[k])[i, j]
 *   n_p:     number of coarse momenta p_r[q, 0..3]
 *   p_arr:   [n_p * 4] double real momenta
 *   out_re, out_im: [n_p * 4096] real and imaginary parts of H_gf^{fine}(p_r[q], m0)!
 */
void eval_wave73_bloch_batch_c64(
    int n_st, const int *dc_arr, const double *H_w_arr,
    int n_p, const double *p_arr,
    double *out_re, double *out_im
) {
    for (int q = 0; q < n_p; q++) {
        double pt = p_arr[4*q + 0], px = p_arr[4*q + 1], py = p_arr[4*q + 2], pz = p_arr[4*q + 3];
        double *re = out_re + (size_t)q * 4096;
        double *im = out_im + (size_t)q * 4096;
        memset(re, 0, 4096 * sizeof(double));
        memset(im, 0, 4096 * sizeof(double));
        for (int k = 0; k < n_st; k++) {
            double ang = -(pt * dc_arr[4*k + 0] + px * dc_arr[4*k + 1]
                         + py * dc_arr[4*k + 2] + pz * dc_arr[4*k + 3]);
            double cs = cos(ang), sn = sin(ang);
            const double *Hk = H_w_arr + (size_t)k * 4096;
            for (int m = 0; m < 4096; m++) {
                double v = Hk[m];
                re[m] += cs * v;
                im[m] += sn * v;
            }
        }
    }
}
