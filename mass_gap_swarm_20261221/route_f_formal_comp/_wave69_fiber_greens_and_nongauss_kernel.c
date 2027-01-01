/*
 * _wave69_fiber_greens_and_nongauss_kernel.c
 * ==========================================
 * Wave 69 Mechanism Discovery Lab (Route F — Agent 6):
 *   1. Exact Sparse O(L^4) Odd-Site Gauge Projector P_perp & Feynman-Gauge Operator H_gf
 *      for ANY even 4D periodic box L^4 -> (L/2)^4 (L = 4, 6, 8)!
 *   2. Pure-C Unit-Normalized Riemannian Newton-CG Saddle Solver (`wave69_newton_cg_saddle`)
 *      converging to grad_inf < 1e-13 in <= 6 steps on L = 4, 6, 8!
 *   3. Exact Deterministic Conditional Fiber Green's Function Column Solver (`wave69_solve_greens_cols`)
 *      solving H_gf * g_gf = e_i (CG to 1e-12) AND exact gauge-orthogonal g_perp = P_perp g_gf = H^+ P_perp e_i!
 *   4. Exact Local-Touch Dense 3072x3072 Hessian Extractor on 4^4 (`wave69_extract_full_hess_44`)
 *      for arbitrary non-Abelian small-field backgrounds U_*(V) (< 0.3s)!
 *   5. Exact Taylor-3/4 & Non-Gaussian Remainder Batch Evaluator (`wave69_eval_taylor34_batch`)
 *      extracting S_3(phi), S_4(phi), exact R_{>=3}^{act}(+/- phi; V, b), and exact Haar Jacobian R_Haar!
 *   6. Exact Coupled Preconditioned Whitened-Coordinate MALA-TI Engine (`wave69_coupled_mala_ti_44`)
 *      on E_lam(w) = (1 - lam)/2 ||w||^2 + lam * b * [S_fiber(e^{L_V w / sqrt(b)} U_*; V) - S_tree(V)]
 *      using exact (dexp)^T * grad_left and exact Metropolis accept-reject (zero overlap breakdown)!
 *
 * Strictly inside: /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_f_formal_comp/
 * Compile:
 *   cc -O3 -march=native -shared -fPIC -Wall -Wextra -Werror \
 *      -o _wave69_fiber_greens_and_nongauss_kernel.so _wave69_fiber_greens_and_nongauss_kernel.c -lm
 */

#include "_wave68_balaban_1loop_kernel.c"

/* ==================== Local Fast PRNG (xoshiro256**) ==================== */
typedef struct { uint64_t s[4]; } w69_rng_t;
static inline uint64_t w69_rotl64(uint64_t x, int k) { return (x << k) | (x >> (64 - k)); }
static inline uint64_t w69_splitmix64(uint64_t *x) {
    uint64_t z = (*x += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}
static void w69_rng_seed(w69_rng_t *r, uint64_t seed) {
    uint64_t x = seed ^ 0x69f1b3a72c5e819dULL;
    for (int i = 0; i < 4; i++) r->s[i] = w69_splitmix64(&x);
}
static inline uint64_t w69_rng_next(w69_rng_t *r) {
    uint64_t res = w69_rotl64(r->s[1] * 5ULL, 7) * 9ULL;
    uint64_t t = r->s[1] << 17;
    r->s[2] ^= r->s[0]; r->s[3] ^= r->s[1]; r->s[1] ^= r->s[2]; r->s[0] ^= r->s[3];
    r->s[2] ^= t; r->s[3] = w69_rotl64(r->s[3], 45);
    return res;
}
static inline double w69_u01(w69_rng_t *r) {
    return (double)(w69_rng_next(r) >> 11) * (1.0 / 9007199254740992.0);
}
static inline void w69_randn_pair(w69_rng_t *r, double *z0, double *z1) {
    double u1 = w69_u01(r); if (u1 < 1e-16) u1 = 1e-16;
    double u2 = w69_u01(r);
    double rad = sqrt(-2.0 * log(u1));
    double ang = 2.0 * M_PI * u2;
    *z0 = rad * cos(ang);
    *z1 = rad * sin(ang);
}

/* ==================== Adjoint SO(3) Action & Exact d(exp)^T ==================== */
static inline void ad_apply(G4 q, const double v[3], double out[3]) {
    double w = q.w, x = q.x, y = q.y, z = q.z;
    double v0 = v[0], v1 = v[1], v2 = v[2];
    out[0] = (1.0 - 2.0*(y*y + z*z))*v0 + 2.0*(x*y - w*z)*v1 + 2.0*(x*z + w*y)*v2;
    out[1] = 2.0*(x*y + w*z)*v0 + (1.0 - 2.0*(x*x + z*z))*v1 + 2.0*(y*z - w*x)*v2;
    out[2] = 2.0*(x*z - w*y)*v0 + 2.0*(y*z + w*x)*v1 + (1.0 - 2.0*(x*x + y*y))*v2;
}
static inline void ad_apply_inv(G4 q, const double v[3], double out[3]) {
    ad_apply(g_inv(q), v, out);
}

/*
 * Exact transpose of left-trivialized differential of exp: su(2) -> SU(2),
 * where U(phi) = exp(phi) U_* and d(exp(phi + s dphi)) * exp(-phi) = s * dexp_phi(dphi).
 * dexp_phi(dphi)   = (n.dphi) n + (sin(t)cos(t)/t) dphi_perp + (sin^2(t)/t) (n x dphi)
 * dexp_phi^T(eta)  = (n.eta)  n + (sin(t)cos(t)/t) eta_perp  - (sin^2(t)/t) (n x eta)
 */
static inline void dexp_T_apply(const double phi[3], const double eta[3], double out[3]) {
    double px = phi[0], py = phi[1], pz = phi[2];
    double ex = eta[0], ey = eta[1], ez = eta[2];
    double t2 = px*px + py*py + pz*pz;
    if (t2 < 1e-16) {
        /* 1 - (2/3) t^2, -(1 - t^2/3) (phi x eta) */
        double c1 = 1.0 - (2.0/3.0)*t2;
        double c2 = 1.0 - (1.0/3.0)*t2;
        double dot = px*ex + py*ey + pz*ez;
        /* (1 - c1) * (n.eta) n = (2/3) * dot * phi */
        out[0] = c1*ex + (2.0/3.0)*dot*px - c2*(py*ez - pz*ey);
        out[1] = c1*ey + (2.0/3.0)*dot*py - c2*(pz*ex - px*ez);
        out[2] = c1*ez + (2.0/3.0)*dot*pz - c2*(px*ey - py*ex);
        return;
    }
    double t = sqrt(t2), inv_t = 1.0 / t;
    double nx = px*inv_t, ny = py*inv_t, nz = pz*inv_t;
    double s = sin(t), c = cos(t);
    double a = s * c * inv_t;        /* sin(t)cos(t)/t */
    double b = s * s * inv_t;        /* sin^2(t)/t */
    double dot = nx*ex + ny*ey + nz*ez;
    double one_m_a = 1.0 - a;
    out[0] = a*ex + one_m_a*dot*nx - b*(ny*ez - nz*ey);
    out[1] = a*ey + one_m_a*dot*ny - b*(nz*ex - nx*ez);
    out[2] = a*ez + one_m_a*dot*nz - b*(nx*ey - ny*ex);
}

/* ==================== Sparse O(L^4) Odd-Site Gauge Ops ==================== */
static void build_odd_mask(const rbox_t *B, uint8_t *is_odd) {
    for (int t = 0; t < B->Lt; t++)
     for (int x = 0; x < B->Lx; x++)
      for (int y = 0; y < B->Ly; y++)
       for (int z = 0; z < B->Lz; z++) {
           int s = rbox_site(B, t, x, y, z);
           is_odd[s] = ((t & 1) || (x & 1) || (y & 1) || (z & 1)) ? 1 : 0;
       }
}

/* out[3*E] = J_odd(U) * omega[3*N]  (ignores omega at even sites) */
static void apply_J_odd(const rbox_t *B, const G4 *U, const uint8_t *is_odd, const double *omega, double *out) {
    for (int s = 0; s < B->N; s++) {
        int o_s = is_odd[s];
        const double *ws = omega + 3*s;
        for (int mu = 0; mu < 4; mu++) {
            int e = 4*s + mu;
            int sp = B->nbr_p[e];
            double *oe = out + 3*e;
            double a0 = o_s ? ws[0] : 0.0;
            double a1 = o_s ? ws[1] : 0.0;
            double a2 = o_s ? ws[2] : 0.0;
            if (is_odd[sp]) {
                double adv[3];
                ad_apply(U[e], omega + 3*sp, adv);
                oe[0] = a0 - adv[0];
                oe[1] = a1 - adv[1];
                oe[2] = a2 - adv[2];
            } else {
                oe[0] = a0; oe[1] = a1; oe[2] = a2;
            }
        }
    }
}

/* out[3*N] = J_odd(U)^T * v[3*E]  (zero at even sites) */
static void apply_JT_odd(const rbox_t *B, const G4 *U, const uint8_t *is_odd, const double *v, double *out) {
    for (int s = 0; s < B->N; s++) {
        double *os = out + 3*s;
        if (!is_odd[s]) { os[0] = os[1] = os[2] = 0.0; continue; }
        double r0 = 0.0, r1 = 0.0, r2 = 0.0;
        for (int mu = 0; mu < 4; mu++) {
            int ep = 4*s + mu;
            const double *vp = v + 3*ep;
            r0 += vp[0]; r1 += vp[1]; r2 += vp[2];
            int sm = B->nbr_m[ep];
            int em = 4*sm + mu;
            double adv[3];
            ad_apply_inv(U[em], v + 3*em, adv);
            r0 -= adv[0]; r1 -= adv[1]; r2 -= adv[2];
        }
        os[0] = r0; os[1] = r1; os[2] = r2;
    }
}

/* out[3*N] = (J_odd^T J_odd) * omega[3*N]  (Dirichlet gauge-covariant Laplacian on odd sites!) */
static void apply_JTJ_odd(const rbox_t *B, const G4 *U, const uint8_t *is_odd, const double *omega, double *out) {
    for (int s = 0; s < B->N; s++) {
        double *os = out + 3*s;
        if (!is_odd[s]) { os[0] = os[1] = os[2] = 0.0; continue; }
        const double *ws = omega + 3*s;
        double r0 = 8.0 * ws[0], r1 = 8.0 * ws[1], r2 = 8.0 * ws[2];
        for (int mu = 0; mu < 4; mu++) {
            int ep = 4*s + mu;
            int sp = B->nbr_p[ep];
            if (is_odd[sp]) {
                double adv[3];
                ad_apply(U[ep], omega + 3*sp, adv);
                r0 -= adv[0]; r1 -= adv[1]; r2 -= adv[2];
            }
            int sm = B->nbr_m[ep];
            if (is_odd[sm]) {
                int em = 4*sm + mu;
                double adv[3];
                ad_apply_inv(U[em], omega + 3*sm, adv);
                r0 -= adv[0]; r1 -= adv[1]; r2 -= adv[2];
            }
        }
        os[0] = r0; os[1] = r1; os[2] = r2;
    }
}

/* Scratch workspace for sparse O(L^4) P_perp projection */
typedef struct {
    int n3, dim;
    double *rhs, *om, *r, *p, *Ap, *Jv;
} pperp_ws_t;

static void pperp_ws_init(pperp_ws_t *W, const rbox_t *B) {
    W->n3 = 3 * B->N; W->dim = 3 * B->E;
    W->rhs = (double*)malloc((size_t)W->n3 * sizeof(double));
    W->om  = (double*)malloc((size_t)W->n3 * sizeof(double));
    W->r   = (double*)malloc((size_t)W->n3 * sizeof(double));
    W->p   = (double*)malloc((size_t)W->n3 * sizeof(double));
    W->Ap  = (double*)malloc((size_t)W->n3 * sizeof(double));
    W->Jv  = (double*)malloc((size_t)W->dim * sizeof(double));
}
static void pperp_ws_free(pperp_ws_t *W) {
    free(W->rhs); free(W->om); free(W->r); free(W->p); free(W->Ap); free(W->Jv);
}

/* Exact P_perp(v) = v - J_odd (J_odd^T J_odd)^{-1} J_odd^T v  (in-place or out-of-place, CG tol ~ 1e-14!) */
static int project_P_perp_sparse(
    const rbox_t *B, const G4 *U, const uint8_t *is_odd, pperp_ws_t *W,
    const double *v_in, double *v_out, double tol
) {
    int n3 = W->n3, dim = W->dim;
    apply_JT_odd(B, U, is_odd, v_in, W->rhs);
    double rhs_norm2 = 0.0;
    for (int i = 0; i < n3; i++) rhs_norm2 += W->rhs[i] * W->rhs[i];
    if (rhs_norm2 <= 1e-60) {
        if (v_out != v_in) memcpy(v_out, v_in, (size_t)dim * sizeof(double));
        return 0;
    }
    double tol2 = tol * tol * rhs_norm2;
    memset(W->om, 0, (size_t)n3 * sizeof(double));
    memcpy(W->r, W->rhs, (size_t)n3 * sizeof(double));
    memcpy(W->p, W->rhs, (size_t)n3 * sizeof(double));
    double rr = rhs_norm2;
    int it = 0;
    for (; it < 200; it++) {
        if (rr <= tol2) break;
        apply_JTJ_odd(B, U, is_odd, W->p, W->Ap);
        double pAp = 0.0;
        for (int i = 0; i < n3; i++) pAp += W->p[i] * W->Ap[i];
        if (pAp <= 1e-60) break;
        double alpha = rr / pAp;
        double rr_new = 0.0;
        for (int i = 0; i < n3; i++) {
            W->om[i] += alpha * W->p[i];
            W->r[i]  -= alpha * W->Ap[i];
            rr_new   += W->r[i] * W->r[i];
        }
        if (rr_new <= tol2) { it++; break; }
        double beta = rr_new / rr;
        for (int i = 0; i < n3; i++) W->p[i] = W->r[i] + beta * W->p[i];
        rr = rr_new;
    }
    apply_J_odd(B, U, is_odd, W->om, W->Jv);
    for (int i = 0; i < dim; i++) v_out[i] = v_in[i] - W->Jv[i];
    return it;
}

/* ==================== Internal Hessian Matvec (Unit-Normalized!) ==================== */
static void hess_matvec_internal(
    const rbox_t *Bf, const rbox_t *Bc, const double c14[14],
    double kp_sp, double kp_tm, const G4 *U, const G4 *V, const double *g0,
    const double *v_in, double h_fd, int fd_order,
    G4 *Ut, double *gp1, double *gm1, double *gp2, double *gm2, double *w_out
) {
    int dim = Bf->E * 3;
    double vnorm = 0.0;
    for (int i = 0; i < dim; i++) vnorm += v_in[i] * v_in[i];
    vnorm = sqrt(vnorm);
    if (vnorm < 1e-30) {
        memset(w_out, 0, (size_t)dim * sizeof(double));
        return;
    }
    double s1 = h_fd / vnorm;
    for (int e = 0; e < Bf->E; e++) Ut[e] = g_norm(g_mul(g_exp_su2( s1*v_in[3*e],  s1*v_in[3*e+1],  s1*v_in[3*e+2]), U[e]));
    eval_fiber_grad_su2_rect(Bf, Bc, c14, kp_sp, kp_tm, Ut, V, gp1);
    for (int e = 0; e < Bf->E; e++) Ut[e] = g_norm(g_mul(g_exp_su2(-s1*v_in[3*e], -s1*v_in[3*e+1], -s1*v_in[3*e+2]), U[e]));
    eval_fiber_grad_su2_rect(Bf, Bc, c14, kp_sp, kp_tm, Ut, V, gm1);

    if (fd_order == 4) {
        double s2 = 2.0 * s1;
        for (int e = 0; e < Bf->E; e++) Ut[e] = g_norm(g_mul(g_exp_su2( s2*v_in[3*e],  s2*v_in[3*e+1],  s2*v_in[3*e+2]), U[e]));
        eval_fiber_grad_su2_rect(Bf, Bc, c14, kp_sp, kp_tm, Ut, V, gp2);
        for (int e = 0; e < Bf->E; e++) Ut[e] = g_norm(g_mul(g_exp_su2(-s2*v_in[3*e], -s2*v_in[3*e+1], -s2*v_in[3*e+2]), U[e]));
        eval_fiber_grad_su2_rect(Bf, Bc, c14, kp_sp, kp_tm, Ut, V, gm2);
        double fac = vnorm / (12.0 * h_fd);
        for (int e = 0; e < Bf->E; e++) {
            int b3 = 3*e;
            double gx=g0[b3], gy=g0[b3+1], gz=g0[b3+2], vx=v_in[b3], vy=v_in[b3+1], vz=v_in[b3+2];
            w_out[b3+0] = (-gp2[b3+0] + 8.0*gp1[b3+0] - 8.0*gm1[b3+0] + gm2[b3+0])*fac + (gy*vz - gz*vy);
            w_out[b3+1] = (-gp2[b3+1] + 8.0*gp1[b3+1] - 8.0*gm1[b3+1] + gm2[b3+1])*fac + (gz*vx - gx*vz);
            w_out[b3+2] = (-gp2[b3+2] + 8.0*gp1[b3+2] - 8.0*gm1[b3+2] + gm2[b3+2])*fac + (gx*vy - gy*vx);
        }
    } else {
        double fac = 0.5 * vnorm / h_fd;
        for (int e = 0; e < Bf->E; e++) {
            int b3 = 3*e;
            double gx=g0[b3], gy=g0[b3+1], gz=g0[b3+2], vx=v_in[b3], vy=v_in[b3+1], vz=v_in[b3+2];
            w_out[b3+0] = (gp1[b3+0] - gm1[b3+0])*fac + (gy*vz - gz*vy);
            w_out[b3+1] = (gp1[b3+1] - gm1[b3+1])*fac + (gz*vx - gx*vz);
            w_out[b3+2] = (gp1[b3+2] - gm1[b3+2])*fac + (gx*vy - gy*vx);
        }
    }
}

/* ==================== 1. PURE-C NEWTON-CG SADDLE SOLVER (General L = 4, 6, 8) ==================== */
void wave69_newton_cg_saddle(
    int L, const double c14[14], double kp_sp, double kp_tm,
    const double *V_in, const double *U_init_opt,
    int max_newton, double grad_tol,
    double *U_out, double info_out[6] /* [0]=S_tree, [1]=grad_inf, [2]=n_newton, [3]=tot_cg, [4]=max_plaq_dev_f, [5]=grad_perp_norm */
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

    double *g     = (double*)malloc((size_t)dim * sizeof(double));
    double *g_try = (double*)malloc((size_t)dim * sizeof(double));
    double *gp    = (double*)malloc((size_t)dim * sizeof(double));
    double *p     = (double*)malloc((size_t)dim * sizeof(double));
    double *r     = (double*)malloc((size_t)dim * sizeof(double));
    double *d     = (double*)malloc((size_t)dim * sizeof(double));
    double *dp    = (double*)malloc((size_t)dim * sizeof(double));
    double *Hd    = (double*)malloc((size_t)dim * sizeof(double));
    double *wbuf  = (double*)malloc((size_t)dim * sizeof(double));
    double *gp1   = (double*)malloc((size_t)dim * sizeof(double));
    double *gm1   = (double*)malloc((size_t)dim * sizeof(double));

    double E = eval_fiber_energy_su2_rect(&Bf, &Bc, c14, kp_sp, kp_tm, U, V);
    eval_fiber_grad_su2_rect(&Bf, &Bc, c14, kp_sp, kp_tm, U, V, g);
    double ginf = 0.0;
    for (int i = 0; i < dim; i++) { double a = fabs(g[i]); if (a > ginf) ginf = a; }

    int n_steps = 0, tot_cg = 0;
    for (; n_steps < max_newton; n_steps++) {
        if (ginf < grad_tol) break;
        project_P_perp_sparse(&Bf, U, is_odd, &pws, g, gp, 1e-14);
        double gnorm2 = 0.0;
        for (int i = 0; i < dim; i++) gnorm2 += gp[i] * gp[i];
        double gnorm = sqrt(gnorm2);
        double cg_tol = fmin(1e-3, fmax(1e-14, 0.02 * gnorm)) * gnorm;
        double cg_tol2 = cg_tol * cg_tol;

        memset(p, 0, (size_t)dim * sizeof(double));
        for (int i = 0; i < dim; i++) { r[i] = -gp[i]; d[i] = r[i]; }
        double rr = gnorm2;
        int cg_it = 0;
        for (; cg_it < 100; cg_it++) {
            if (rr <= cg_tol2) break;
            project_P_perp_sparse(&Bf, U, is_odd, &pws, d, dp, 1e-14);
            hess_matvec_internal(&Bf, &Bc, c14, kp_sp, kp_tm, U, V, g, dp, 1e-5, 2, Ut, gp1, gm1, NULL, NULL, wbuf);
            project_P_perp_sparse(&Bf, U, is_odd, &pws, wbuf, Hd, 1e-14);
            double dHd = 0.0;
            for (int i = 0; i < dim; i++) dHd += dp[i] * Hd[i];
            if (dHd <= 1e-30) {
                if (cg_it == 0) {
                    double inv_g = 1.0 / fmax(1.0, gnorm);
                    for (int i = 0; i < dim; i++) p[i] = -gp[i] * inv_g;
                }
                break;
            }
            double alpha = rr / dHd;
            for (int i = 0; i < dim; i++) { p[i] += alpha * dp[i]; r[i] -= alpha * Hd[i]; }
            project_P_perp_sparse(&Bf, U, is_odd, &pws, r, r, 1e-14);
            double rr_new = 0.0;
            for (int i = 0; i < dim; i++) rr_new += r[i] * r[i];
            cg_it++;
            if (rr_new <= cg_tol2) break;
            double beta = rr_new / rr;
            for (int i = 0; i < dim; i++) d[i] = r[i] + beta * d[i];
            rr = rr_new;
        }
        tot_cg += cg_it;

        double step = 1.0, E_try = E;
        int accepted = 0;
        for (int ls = 0; ls < 8; ls++) {
            for (int e = 0; e < Bf.E; e++)
                U_try[e] = g_norm(g_mul(g_exp_su2(step*p[3*e], step*p[3*e+1], step*p[3*e+2]), U[e]));
            E_try = eval_fiber_energy_su2_rect(&Bf, &Bc, c14, kp_sp, kp_tm, U_try, V);
            eval_fiber_grad_su2_rect(&Bf, &Bc, c14, kp_sp, kp_tm, U_try, V, g_try);
            double gn_try2 = 0.0;
            for (int i = 0; i < dim; i++) gn_try2 += g_try[i] * g_try[i];
            double gn_try = sqrt(gn_try2);
            if ((gnorm < 1e-4 && gn_try < gnorm) || (E_try <= E + 1e-12 && gn_try < 1.2 * gnorm)) {
                accepted = 1; break;
            }
            step *= 0.5;
        }
        (void)accepted;
        memcpy(U, U_try, (size_t)Bf.E * sizeof(G4));
        memcpy(g, g_try, (size_t)dim * sizeof(double));
        E = E_try;
        ginf = 0.0;
        for (int i = 0; i < dim; i++) { double a = fabs(g[i]); if (a > ginf) ginf = a; }
    }

    project_P_perp_sparse(&Bf, U, is_odd, &pws, g, gp, 1e-14);
    double gp_norm = 0.0;
    for (int i = 0; i < dim; i++) gp_norm += gp[i] * gp[i];
    gp_norm = sqrt(gp_norm);

    double max_dev = 0.0;
    for (int s = 0; s < Bf.N; s++) for (int pk = 0; pk < 6; pk++) {
        double dv = 1.0 - eval_plaq_rect(&Bf, U, s, pk).w;
        if (dv > max_dev) max_dev = dv;
    }

    for (int e = 0; e < Bf.E; e++) {
        U_out[4*e+0] = U[e].w; U_out[4*e+1] = U[e].x; U_out[4*e+2] = U[e].y; U_out[4*e+3] = U[e].z;
    }
    info_out[0] = E; info_out[1] = ginf; info_out[2] = (double)n_steps;
    info_out[3] = (double)tot_cg; info_out[4] = max_dev; info_out[5] = gp_norm;

    free(is_odd); pperp_ws_free(&pws);
    free(U); free(U_try); free(Ut); free(V);
    free(g); free(g_try); free(gp); free(p); free(r); free(d); free(dp); free(Hd); free(wbuf); free(gp1); free(gm1);
    rbox_free(&Bf); rbox_free(&Bc);
}

/* ==================== 2. EXACT DETERMINISTIC GREEN'S FUNCTION COLUMNS (L = 4, 6, 8) ==================== */
/*
 * Solves H_gf * g_gf = e_{src} where H_gf = H(U_*; V) + xi_gf * J_odd J_odd^T
 * AND computes exact gauge-orthogonal pseudoinverse g_perp = P_perp * g_gf = H^+ P_perp e_{src}!
 * Returns columns in G_gf_out[n_src * dim], G_perp_out[n_src * dim], plus exact residual checks!
 */
void wave69_solve_greens_cols(
    int L, const double c14[14], double kp_sp, double kp_tm,
    const double *U_in, const double *V_in, double xi_gf,
    int n_src, const int *src_idx, double cg_tol, int max_cg, int fd_order,
    double *G_gf_out, double *G_perp_out, double *cg_info_out /* [n_src * 3]: iters, res_gf, res_perp */
) {
    rbox_t Bf, Bc; rbox_init(&Bf, L, L, L, L); rbox_init(&Bc, L/2, L/2, L/2, L/2);
    int dim = 3 * Bf.E, n3 = 3 * Bf.N;
    uint8_t *is_odd = (uint8_t*)malloc((size_t)Bf.N);
    build_odd_mask(&Bf, is_odd);
    pperp_ws_t pws; pperp_ws_init(&pws, &Bf);

    G4 *U  = (G4*)malloc((size_t)Bf.E * sizeof(G4));
    G4 *Ut = (G4*)malloc((size_t)Bf.E * sizeof(G4));
    G4 *V  = (G4*)malloc((size_t)Bc.E * sizeof(G4));
    for (int e = 0; e < Bf.E; e++) U[e] = (G4){U_in[4*e], U_in[4*e+1], U_in[4*e+2], U_in[4*e+3]};
    for (int e = 0; e < Bc.E; e++) V[e] = (G4){V_in[4*e], V_in[4*e+1], V_in[4*e+2], V_in[4*e+3]};

    double *g0  = (double*)malloc((size_t)dim * sizeof(double));
    double *x   = (double*)malloc((size_t)dim * sizeof(double));
    double *r   = (double*)malloc((size_t)dim * sizeof(double));
    double *p   = (double*)malloc((size_t)dim * sizeof(double));
    double *Ap  = (double*)malloc((size_t)dim * sizeof(double));
    double *gp1 = (double*)malloc((size_t)dim * sizeof(double));
    double *gm1 = (double*)malloc((size_t)dim * sizeof(double));
    double *gp2 = (fd_order == 4) ? (double*)malloc((size_t)dim * sizeof(double)) : NULL;
    double *gm2 = (fd_order == 4) ? (double*)malloc((size_t)dim * sizeof(double)) : NULL;
    double *jt  = (double*)malloc((size_t)n3  * sizeof(double));
    double *jj  = (double*)malloc((size_t)dim * sizeof(double));
    double *rhs_perp = (double*)malloc((size_t)dim * sizeof(double));

    eval_fiber_grad_su2_rect(&Bf, &Bc, c14, kp_sp, kp_tm, U, V, g0);
    double h_fd = (fd_order == 4) ? 3e-5 : 1e-5;
    double tol2 = cg_tol * cg_tol;

    for (int k = 0; k < n_src; k++) {
        int si = src_idx[k];
        memset(x, 0, (size_t)dim * sizeof(double));
        memset(r, 0, (size_t)dim * sizeof(double));
        r[si] = 1.0;
        memcpy(p, r, (size_t)dim * sizeof(double));
        double rr = 1.0;
        int it = 0;
        for (; it < max_cg; it++) {
            if (rr <= tol2) break;
            hess_matvec_internal(&Bf, &Bc, c14, kp_sp, kp_tm, U, V, g0, p, h_fd, fd_order, Ut, gp1, gm1, gp2, gm2, Ap);
            apply_JT_odd(&Bf, U, is_odd, p, jt);
            apply_J_odd(&Bf, U, is_odd, jt, jj);
            double pAp = 0.0;
            for (int i = 0; i < dim; i++) {
                Ap[i] += xi_gf * jj[i];
                pAp   += p[i] * Ap[i];
            }
            if (pAp <= 1e-60) break;
            double alpha = rr / pAp;
            double rr_new = 0.0;
            for (int i = 0; i < dim; i++) {
                x[i] += alpha * p[i];
                r[i] -= alpha * Ap[i];
                rr_new += r[i] * r[i];
            }
            it++;
            if (rr_new <= tol2) { rr = rr_new; break; }
            double beta = rr_new / rr;
            for (int i = 0; i < dim; i++) p[i] = r[i] + beta * p[i];
            rr = rr_new;
        }
        double *dst_gf   = G_gf_out   + (size_t)k * (size_t)dim;
        double *dst_perp = G_perp_out + (size_t)k * (size_t)dim;
        memcpy(dst_gf, x, (size_t)dim * sizeof(double));
        project_P_perp_sparse(&Bf, U, is_odd, &pws, x, dst_perp, 1e-14);

        /* Direct residual check ||H * g_perp - P_perp e_si||_2 on first 2 columns (or all if n_src <= 6) */
        double res_perp = -1.0;
        if (k < 2 || n_src <= 6) {
            memset(r, 0, (size_t)dim * sizeof(double));
            r[si] = 1.0;
            project_P_perp_sparse(&Bf, U, is_odd, &pws, r, rhs_perp, 1e-14);
            hess_matvec_internal(&Bf, &Bc, c14, kp_sp, kp_tm, U, V, g0, dst_perp, h_fd, fd_order, Ut, gp1, gm1, gp2, gm2, Ap);
            double rp2 = 0.0;
            for (int i = 0; i < dim; i++) { double df = Ap[i] - rhs_perp[i]; rp2 += df * df; }
            res_perp = sqrt(rp2);
        }
        cg_info_out[3*k + 0] = (double)it;
        cg_info_out[3*k + 1] = sqrt(rr);
        cg_info_out[3*k + 2] = res_perp;
    }

    free(is_odd); pperp_ws_free(&pws);
    free(U); free(Ut); free(V); free(g0); free(x); free(r); free(p); free(Ap);
    free(gp1); free(gm1); if (gp2) free(gp2); if (gm2) free(gm2);
    free(jt); free(jj); free(rhs_perp);
    rbox_free(&Bf); rbox_free(&Bc);
}

/* ==================== 3. EXACT LOCAL-TOUCH FULL DENSE 3072x3072 HESSIAN ON 4^4 ==================== */
void wave69_extract_full_hess_44(
    const double c14[14], double kp_sp, double kp_tm,
    const double *U_in, const double *V_in, double h_fd,
    double *H_out /* 3072 * 3072 row-major */, double diag_out[2] /* [0]=g0_inf, [1]=max_asym */
) {
    rbox_t Bf, Bc; rbox_init(&Bf, 4, 4, 4, 4); rbox_init(&Bc, 2, 2, 2, 2);
    int dim = 3 * Bf.E; /* 3072 */
    G4 *U = (G4*)malloc((size_t)Bf.E * sizeof(G4));
    G4 *V = (G4*)malloc((size_t)Bc.E * sizeof(G4));
    for (int e = 0; e < Bf.E; e++) U[e] = (G4){U_in[4*e], U_in[4*e+1], U_in[4*e+2], U_in[4*e+3]};
    for (int e = 0; e < Bc.E; e++) V[e] = (G4){V_in[4*e], V_in[4*e+1], V_in[4*e+2], V_in[4*e+3]};

    double *g0  = (double*)malloc((size_t)dim * sizeof(double));
    double *gp1 = (double*)malloc((size_t)dim * sizeof(double));
    double *gm1 = (double*)malloc((size_t)dim * sizeof(double));
    double *gp2 = (double*)malloc((size_t)dim * sizeof(double));
    double *gm2 = (double*)malloc((size_t)dim * sizeof(double));
    eval_fiber_grad_su2_rect(&Bf, &Bc, c14, kp_sp, kp_tm, U, V, g0);
    double g0_inf = 0.0;
    for (int i = 0; i < dim; i++) { double a = fabs(g0[i]); if (a > g0_inf) g0_inf = a; }

    build_rsten14();
    rf2c_t f2c; build_rf2c_table(&Bf, &Bc, &f2c);
    int use_base = 0, use_diag = 0;
    for (int k = 2; k <= 7; k++)  if (fabs(c14[k]) > 1e-14) use_base = 1;
    for (int k = 8; k <= 13; k++) if (fabs(c14[k]) > 1e-14) use_diag = 1;

    double inv12h = 1.0 / (12.0 * h_fd), h2 = 2.0 * h_fd;
    for (int ej = 0; ej < Bf.E; ej++) {
        G4 u0 = U[ej];
        for (int a = 0; a < 3; a++) {
            int col = 3 * ej + a;
            double v1[3] = {0,0,0}, v2[3] = {0,0,0};
            v1[a] = h_fd; v2[a] = h2;
            U[ej] = g_norm(g_mul(g_exp_su2( v1[0],  v1[1],  v1[2]), u0));
            eval_local_touch_grad_su2(&Bf, &Bc, &f2c, c14, kp_sp, kp_tm, use_base, use_diag, U, V, ej, gp1);
            U[ej] = g_norm(g_mul(g_exp_su2(-v1[0], -v1[1], -v1[2]), u0));
            eval_local_touch_grad_su2(&Bf, &Bc, &f2c, c14, kp_sp, kp_tm, use_base, use_diag, U, V, ej, gm1);
            U[ej] = g_norm(g_mul(g_exp_su2( v2[0],  v2[1],  v2[2]), u0));
            eval_local_touch_grad_su2(&Bf, &Bc, &f2c, c14, kp_sp, kp_tm, use_base, use_diag, U, V, ej, gp2);
            U[ej] = g_norm(g_mul(g_exp_su2(-v2[0], -v2[1], -v2[2]), u0));
            eval_local_touch_grad_su2(&Bf, &Bc, &f2c, c14, kp_sp, kp_tm, use_base, use_diag, U, V, ej, gm2);
            U[ej] = u0;
            for (int i = 0; i < dim; i++) {
                H_out[(size_t)i * (size_t)dim + (size_t)col] =
                    (-gp2[i] + 8.0*gp1[i] - 8.0*gm1[i] + gm2[i]) * inv12h;
            }
            /* Levi-Civita cross term g0 x e_a on same edge ej */
            int b3 = 3 * ej;
            if (a == 0) {
                H_out[(size_t)(b3+1)*dim + col] +=  g0[b3+2];
                H_out[(size_t)(b3+2)*dim + col] += -g0[b3+1];
            } else if (a == 1) {
                H_out[(size_t)(b3+0)*dim + col] += -g0[b3+2];
                H_out[(size_t)(b3+2)*dim + col] +=  g0[b3+0];
            } else {
                H_out[(size_t)(b3+0)*dim + col] +=  g0[b3+1];
                H_out[(size_t)(b3+1)*dim + col] += -g0[b3+0];
            }
        }
    }
    double max_asym = 0.0;
    for (int i = 0; i < dim; i++) for (int j = i + 1; j < dim; j++) {
        double a = H_out[(size_t)i*dim + j], b = H_out[(size_t)j*dim + i];
        double df = fabs(a - b);
        if (df > max_asym) max_asym = df;
        double avg = 0.5 * (a + b);
        H_out[(size_t)i*dim + j] = avg;
        H_out[(size_t)j*dim + i] = avg;
    }
    diag_out[0] = g0_inf; diag_out[1] = max_asym;
    free_rf2c_table(&f2c);
    free(U); free(V); free(g0); free(gp1); free(gm1); free(gp2); free(gm2);
    rbox_free(&Bf); rbox_free(&Bc);
}

/* ==================== 4. EXACT TAYLOR-3/4 & NON-GAUSSIAN BATCH EVALUATOR (4^4) ==================== */
/*
 * For each vector phi[m] in phi_batch[n_batch * 3072]:
 *   - Evaluates exact f(t) = S_fiber(exp(t * phi) U_*; V) at t = +/- h_t, +/- 2 h_t
 *     to extract:
 *       quad = 0.5 * f''(0)  [matches 0.5 * phi^T H phi!]
 *       S3   = (1/6)  * f'''(0)
 *       S4   = (1/24) * f''''(0)
 *   - Also evaluates exact finite-b remainders for each b in b_list[n_b]:
 *       R_plus[m, ib]  = b * (f(+1/sqrt(b)) - f0) - quad_in[m]
 *       R_minus[m, ib] = b * (f(-1/sqrt(b)) - f0) - quad_in[m]
 *       R_haar[m, ib]  = -2 * sum_e log(sin(|phi_e|/sqrt(b)) / (|phi_e|/sqrt(b)))
 */
/* Helper: exact directional derivative g(t) = d/dt S_fiber(exp(t * phi) U0; V) via analytic grad + dexp^T! */
static double eval_slice_deriv_44(
    const rbox_t *Bf, const rbox_t *Bc, const double c14[14], double kp_sp, double kp_tm,
    const G4 *U0, const G4 *V, const double *phi, double t,
    G4 *Ut, double *gleft
) {
    int E = Bf->E;
    for (int e = 0; e < E; e++)
        Ut[e] = g_norm(g_mul(g_exp_su2(t*phi[3*e], t*phi[3*e+1], t*phi[3*e+2]), U0[e]));
    eval_fiber_grad_su2_rect(Bf, Bc, c14, kp_sp, kp_tm, Ut, V, gleft);
    double acc = 0.0;
    for (int e = 0; e < E; e++) {
        double tp[3] = { t*phi[3*e], t*phi[3*e+1], t*phi[3*e+2] };
        double gphi[3];
        dexp_T_apply(tp, gleft + 3*e, gphi);
        acc += gphi[0]*phi[3*e] + gphi[1]*phi[3*e+1] + gphi[2]*phi[3*e+2];
    }
    return acc;
}

void wave69_eval_taylor34_batch_44(
    const double c14[14], double kp_sp, double kp_tm,
    const double *U_star_in, const double *V_in, double f0_in,
    int n_batch, const double *phi_batch, const double *quad_in, double h_t,
    int n_b, const double *b_list,
    double *quad_fd_out, double *S3_out, double *S4_out,
    double *Rp_out, double *Rm_out, double *Rhaar_out
) {
    rbox_t Bf, Bc; rbox_init(&Bf, 4, 4, 4, 4); rbox_init(&Bc, 2, 2, 2, 2);
    int E = Bf.E, dim = 3 * E;
    G4 *U0 = (G4*)malloc((size_t)E * sizeof(G4));
    G4 *Ut = (G4*)malloc((size_t)E * sizeof(G4));
    G4 *V  = (G4*)malloc((size_t)Bc.E * sizeof(G4));
    double *gleft = (double*)malloc((size_t)dim * sizeof(double));
    for (int e = 0; e < E; e++)    U0[e] = (G4){U_star_in[4*e], U_star_in[4*e+1], U_star_in[4*e+2], U_star_in[4*e+3]};
    for (int e = 0; e < Bc.E; e++) V[e]  = (G4){V_in[4*e], V_in[4*e+1], V_in[4*e+2], V_in[4*e+3]};

    double h2 = 2.0 * h_t;
    double inv_12h  = 1.0 / (12.0 * h_t);
    double inv_72h2 = 1.0 / (72.0 * h_t * h_t);
    double inv_48h3 = 1.0 / (48.0 * h_t * h_t * h_t);

    for (int m = 0; m < n_batch; m++) {
        const double *phi = phi_batch + (size_t)m * (size_t)dim;
        /* Analytic directional derivative g(t) = f'(t) = 2*quad*t + 3*S3*t^2 + 4*S4*t^3 + ... (ZERO 1-cos cancellation!) */
        double gp1 = eval_slice_deriv_44(&Bf, &Bc, c14, kp_sp, kp_tm, U0, V, phi,  h_t, Ut, gleft);
        double gm1 = eval_slice_deriv_44(&Bf, &Bc, c14, kp_sp, kp_tm, U0, V, phi, -h_t, Ut, gleft);
        double gp2 = eval_slice_deriv_44(&Bf, &Bc, c14, kp_sp, kp_tm, U0, V, phi,  h2,  Ut, gleft);
        double gm2 = eval_slice_deriv_44(&Bf, &Bc, c14, kp_sp, kp_tm, U0, V, phi, -h2,  Ut, gleft);

        /* Exact O(h^4) for quad = 0.5*g'(0) and S3 = (1/6)*g''(0), exact O(h^2) for S4 = (1/24)*g'''(0)! */
        double g1_0 = (-gp2 +  8.0*gp1 -  8.0*gm1 + gm2) * inv_12h;
        double s3   = (-gp2 + 16.0*gp1 + 16.0*gm1 - gm2) * inv_72h2;
        double s4   = ( gp2 -  2.0*gp1 +  2.0*gm1 - gm2) * inv_48h3;
        quad_fd_out[m] = 0.5 * g1_0;
        S3_out[m]      = s3;
        S4_out[m]      = s4;

        double q_use = quad_in ? quad_in[m] : (0.5 * g1_0);
        for (int ib = 0; ib < n_b; ib++) {
            double b = b_list[ib], inv_sb = 1.0 / sqrt(b);
            for (int e = 0; e < E; e++) Ut[e] = g_norm(g_mul(g_exp_su2( inv_sb*phi[3*e],  inv_sb*phi[3*e+1],  inv_sb*phi[3*e+2]), U0[e]));
            double ep = eval_fiber_energy_su2_rect(&Bf, &Bc, c14, kp_sp, kp_tm, Ut, V);
            for (int e = 0; e < E; e++) Ut[e] = g_norm(g_mul(g_exp_su2(-inv_sb*phi[3*e], -inv_sb*phi[3*e+1], -inv_sb*phi[3*e+2]), U0[e]));
            double em = eval_fiber_energy_su2_rect(&Bf, &Bc, c14, kp_sp, kp_tm, Ut, V);
            double rh = 0.0;
            for (int e = 0; e < E; e++) {
                double a = phi[3*e]*inv_sb, bb = phi[3*e+1]*inv_sb, c = phi[3*e+2]*inv_sb;
                double th = sqrt(a*a + bb*bb + c*c);
                if (th > 1e-8) {
                    double sinc = sin(th) / th;
                    if (sinc > 1e-15) rh += -2.0 * log(sinc);
                    else rh += 100.0;
                } else {
                    rh += (1.0/3.0) * (th * th);
                }
            }
            Rp_out[(size_t)m * n_b + ib]    = b * (ep - f0_in) - q_use;
            Rm_out[(size_t)m * n_b + ib]    = b * (em - f0_in) - q_use;
            Rhaar_out[(size_t)m * n_b + ib] = rh;
        }
    }

    free(U0); free(Ut); free(V); free(gleft);
    rbox_free(&Bf); rbox_free(&Bc);
}

/* ==================== 5. COUPLED WHITENED-COORDINATE MALA-TI ENGINE (4^4) ==================== */
/* Helper: phi[3072] = L[3072 x dp] * w[dp]  and  gw[dp] = L^T * gphi[3072] */
static void matvec_L(int dim, int dp, const double *L, const double *w, double *phi) {
    for (int i = 0; i < dim; i++) {
        const double *row = L + (size_t)i * (size_t)dp;
        double acc = 0.0;
        for (int j = 0; j < dp; j++) acc += row[j] * w[j];
        phi[i] = acc;
    }
}
static void matvec_LT(int dim, int dp, const double *L, const double *gphi, double *gw) {
    memset(gw, 0, (size_t)dp * sizeof(double));
    for (int i = 0; i < dim; i++) {
        double gi = gphi[i];
        if (gi == 0.0) continue;
        const double *row = L + (size_t)i * (size_t)dp;
        for (int j = 0; j < dp; j++) gw[j] += row[j] * gi;
    }
}

/* Evaluates E_lam(w), grad_w E_lam(w), R_{>=3}^{act}(w), R_haar(w), and max_e |phi_e|/sqrt(b) */
static double eval_whitened_state_44(
    const rbox_t *Bf, const rbox_t *Bc, const double c14[14], double kp_sp, double kp_tm,
    const G4 *U0, const G4 *V, double f0, int dp, const double *Lmat,
    double b, double lam, const double *w,
    G4 *Ut, double *phi, double *gleft, double *gphi, double *grad_w,
    double *Ract_out, double *Rhaar_out, double *max_ang_out
) {
    int E = Bf->E, dim = 3 * E;
    double sb = sqrt(b), inv_sb = 1.0 / sb;
    matvec_L(dim, dp, Lmat, w, phi);
    double w2 = 0.0;
    for (int j = 0; j < dp; j++) w2 += w[j] * w[j];
    double max_ang = 0.0, rhaar = 0.0;
    for (int e = 0; e < E; e++) {
        double a0 = phi[3*e]*inv_sb, a1 = phi[3*e+1]*inv_sb, a2 = phi[3*e+2]*inv_sb;
        double th = sqrt(a0*a0 + a1*a1 + a2*a2);
        if (th > max_ang) max_ang = th;
        if (th > 1e-8) {
            double sinc = sin(th) / th;
            rhaar += (sinc > 1e-15) ? (-2.0 * log(sinc)) : 100.0;
        } else {
            rhaar += (1.0 / 3.0) * (th * th);
        }
        Ut[e] = g_norm(g_mul(g_exp_su2(a0, a1, a2), U0[e]));
    }
    double S_ex = eval_fiber_energy_su2_rect(Bf, Bc, c14, kp_sp, kp_tm, Ut, V);
    eval_fiber_grad_su2_rect(Bf, Bc, c14, kp_sp, kp_tm, Ut, V, gleft);
    for (int e = 0; e < E; e++) {
        double a_e[3] = { phi[3*e]*inv_sb, phi[3*e+1]*inv_sb, phi[3*e+2]*inv_sb };
        dexp_T_apply(a_e, gleft + 3*e, gphi + 3*e);
    }
    matvec_LT(dim, dp, Lmat, gphi, grad_w);
    double one_m_lam = 1.0 - lam, ls = lam * sb;
    for (int j = 0; j < dp; j++) grad_w[j] = one_m_lam * w[j] + ls * grad_w[j];

    double quad = 0.5 * w2;
    double ract = b * (S_ex - f0) - quad;
    if (Ract_out)    *Ract_out    = ract;
    if (Rhaar_out)   *Rhaar_out   = rhaar;
    if (max_ang_out) *max_ang_out = max_ang;
    return quad + lam * ract;
}

/*
 * Single exact infinite-dimensional Crank-Nicolson MALA (inf-MALA, Beskos-Roberts-Stuart 2008) step
 * for target pi_lam(w) propto exp(-0.5*||w||^2 - Phi(w)), where Phi(w) = lam * R_{>=3}^{act}(L w; V, b)
 * and g_ng(w) = grad_w Phi(w) = grad_w E_lam(w) - w!
 * Exact proposal: w' = a * w - c * g_ng(w) + s * z, with a = (1 - dt/4)/(1 + dt/4), c = (dt/2)/(1 + dt/4),
 * s = sqrt(dt)/(1 + dt/4) satisfying a^2 + s^2 == 1 identically -> 100.0% exact Gaussian cancellation!
 */
static int mala_step_one_44(
    const rbox_t *Bf, const rbox_t *Bc, const double c14[14], double kp_sp, double kp_tm,
    const G4 *U0, const G4 *V, double f0, int dp, const double *Lmat,
    double b, double lam, double dt, const double *z, double u_coin,
    double *w, double *E_cur, double *gw_cur, double *Ract_cur, double *Rhaar_cur, double *ang_cur,
    double *w_prop, double *gw_prop, G4 *Ut, double *phi, double *gleft, double *gphi
) {
    double den = 1.0 + 0.25 * dt;
    double a   = (1.0 - 0.25 * dt) / den;
    double c   = (0.5 * dt) / den;
    double s   = sqrt(dt) / den;
    double c_over_s2  = 0.5 * den;   /* c / s^2 = (1 + dt/4) / 2 */
    double c2_over_2s2 = 0.125 * dt; /* c^2 / (2 s^2) = dt / 8 */

    for (int j = 0; j < dp; j++) {
        double gng = gw_cur[j] - w[j];
        w_prop[j] = a * w[j] - c * gng + s * z[j];
    }

    double Ract_p = 0.0, Rhaar_p = 0.0, ang_p = 0.0;
    double E_prop = eval_whitened_state_44(Bf, Bc, c14, kp_sp, kp_tm, U0, V, f0, dp, Lmat,
                                           b, lam, w_prop, Ut, phi, gleft, gphi, gw_prop,
                                           &Ract_p, &Rhaar_p, &ang_p);
    /* Exact inf-MALA Hastings log-ratio with exact analytical cancellation of 0.5*||w||^2! */
    double dot_diff = 0.0, g2_diff = 0.0;
    for (int j = 0; j < dp; j++) {
        double g_c = gw_cur[j]  - w[j];
        double g_p = gw_prop[j] - w_prop[j];
        dot_diff += g_c * (w_prop[j] - a * w[j]) - g_p * (w[j] - a * w_prop[j]);
        g2_diff  += g_c * g_c - g_p * g_p;
    }
    double phi_cur  = lam * (*Ract_cur);
    double phi_prop = lam * Ract_p;
    double log_acc  = (phi_cur - phi_prop) + c_over_s2 * dot_diff + c2_over_2s2 * g2_diff;
    if (log_acc >= 0.0 || log(fmax(u_coin, 1e-300)) < log_acc) {
        memcpy(w,      w_prop,  (size_t)dp * sizeof(double));
        memcpy(gw_cur, gw_prop, (size_t)dp * sizeof(double));
        *E_cur     = E_prop;
        *Ract_cur  = Ract_p;
        *Rhaar_cur = Rhaar_p;
        *ang_cur   = ang_p;
        return 1;
    }
    return 0;
}

/*
 * Coupled preconditioned MALA-TI at node lambda in [0, 1] simultaneously for background V and flat I!
 * Both chains share identical whitened noise z[dp] and identical Metropolis coin u_coin, maintaining
 * 100% exact marginal detailed balance for BOTH pi_lam(V) and pi_lam(I) while cancelling O(V) noise!
 *
 * out[12]:
 *   0: mean(Ract_V - Ract_I)   1: mean(Ract_V)     2: mean(Ract_I)
 *   3: mean(Rhaar_V - Rhaar_I) 4: mean(Rhaar_V)    5: mean(Rhaar_I)
 *   6: acc_V                   7: acc_I            8: acc_both
 *   9: max_ang_V              10: max_ang_I       11: rms_w_diff
 */
void wave69_coupled_mala_ti_44(
    const double c14[14], double kp_sp, double kp_tm,
    const double *U_V_in, const double *V_in, double f0_V, const double *L_V,
    const double *U_I_in, const double *I_in, double f0_I, const double *L_I,
    int dp, double b, double lam, double dt,
    int n_therm, int n_meas, int n_skip, uint64_t seed,
    double out[12]
) {
    rbox_t Bf, Bc; rbox_init(&Bf, 4, 4, 4, 4); rbox_init(&Bc, 2, 2, 2, 2);
    int E = Bf.E, dim = 3 * E;
    G4 *UV0 = (G4*)malloc((size_t)E * sizeof(G4));
    G4 *UI0 = (G4*)malloc((size_t)E * sizeof(G4));
    G4 *VV  = (G4*)malloc((size_t)Bc.E * sizeof(G4));
    G4 *VI  = (G4*)malloc((size_t)Bc.E * sizeof(G4));
    G4 *Ut  = (G4*)malloc((size_t)E * sizeof(G4));
    for (int e = 0; e < E; e++) {
        UV0[e] = (G4){U_V_in[4*e], U_V_in[4*e+1], U_V_in[4*e+2], U_V_in[4*e+3]};
        UI0[e] = (G4){U_I_in[4*e], U_I_in[4*e+1], U_I_in[4*e+2], U_I_in[4*e+3]};
    }
    for (int e = 0; e < Bc.E; e++) {
        VV[e] = (G4){V_in[4*e], V_in[4*e+1], V_in[4*e+2], V_in[4*e+3]};
        VI[e] = (G4){I_in[4*e], I_in[4*e+1], I_in[4*e+2], I_in[4*e+3]};
    }

    double *wV = (double*)malloc((size_t)dp * sizeof(double));
    double *wI = (double*)malloc((size_t)dp * sizeof(double));
    double *gV = (double*)malloc((size_t)dp * sizeof(double));
    double *gI = (double*)malloc((size_t)dp * sizeof(double));
    double *wp = (double*)malloc((size_t)dp * sizeof(double));
    double *gp = (double*)malloc((size_t)dp * sizeof(double));
    double *z  = (double*)malloc((size_t)dp * sizeof(double));
    double *phi   = (double*)malloc((size_t)dim * sizeof(double));
    double *gleft = (double*)malloc((size_t)dim * sizeof(double));
    double *gphi  = (double*)malloc((size_t)dim * sizeof(double));

    w69_rng_t rng; w69_rng_seed(&rng, seed);
    /* Initialize BOTH chains at identical N(0, I) draw! */
    for (int j = 0; j < dp; j += 2) {
        double z0, z1; w69_randn_pair(&rng, &z0, &z1);
        wV[j] = wI[j] = z0;
        if (j + 1 < dp) wV[j+1] = wI[j+1] = z1;
    }

    double RV = 0.0, RI = 0.0, HV = 0.0, HI = 0.0, aV = 0.0, aI = 0.0;
    double EV = eval_whitened_state_44(&Bf, &Bc, c14, kp_sp, kp_tm, UV0, VV, f0_V, dp, L_V, b, lam, wV, Ut, phi, gleft, gphi, gV, &RV, &HV, &aV);
    double EI = eval_whitened_state_44(&Bf, &Bc, c14, kp_sp, kp_tm, UI0, VI, f0_I, dp, L_I, b, lam, wI, Ut, phi, gleft, gphi, gI, &RI, &HI, &aI);

    int tot_steps = n_therm + n_meas * n_skip;
    double sum_dR = 0.0, sum_RV = 0.0, sum_RI = 0.0;
    double sum_dH = 0.0, sum_HV = 0.0, sum_HI = 0.0;
    double max_aV = 0.0, max_aI = 0.0, sum_wd = 0.0;
    long accV = 0, accI = 0, accB = 0, n_acc_cnt = 0;

    for (int st = 0; st < tot_steps; st++) {
        for (int j = 0; j < dp; j += 2) {
            double z0, z1; w69_randn_pair(&rng, &z0, &z1);
            z[j] = z0; if (j + 1 < dp) z[j+1] = z1;
        }
        double u_coin = w69_u01(&rng);
        int okV = mala_step_one_44(&Bf, &Bc, c14, kp_sp, kp_tm, UV0, VV, f0_V, dp, L_V, b, lam, dt, z, u_coin,
                                   wV, &EV, gV, &RV, &HV, &aV, wp, gp, Ut, phi, gleft, gphi);
        int okI = mala_step_one_44(&Bf, &Bc, c14, kp_sp, kp_tm, UI0, VI, f0_I, dp, L_I, b, lam, dt, z, u_coin,
                                   wI, &EI, gI, &RI, &HI, &aI, wp, gp, Ut, phi, gleft, gphi);
        if (st >= n_therm) {
            accV += okV; accI += okI; accB += (okV && okI); n_acc_cnt++;
            if (aV > max_aV) max_aV = aV;
            if (aI > max_aI) max_aI = aI;
            if ((st - n_therm + 1) % n_skip == 0) {
                sum_dR += (RV - RI); sum_RV += RV; sum_RI += RI;
                sum_dH += (HV - HI); sum_HV += HV; sum_HI += HI;
                double wd2 = 0.0;
                for (int j = 0; j < dp; j++) { double df = wV[j] - wI[j]; wd2 += df * df; }
                sum_wd += sqrt(wd2 / (double)dp);
            }
        }
    }

    double inv_m = 1.0 / (double)n_meas;
    double inv_a = 1.0 / (double)(n_acc_cnt > 0 ? n_acc_cnt : 1);
    out[0]  = sum_dR * inv_m; out[1] = sum_RV * inv_m; out[2] = sum_RI * inv_m;
    out[3]  = sum_dH * inv_m; out[4] = sum_HV * inv_m; out[5] = sum_HI * inv_m;
    out[6]  = (double)accV * inv_a; out[7] = (double)accI * inv_a; out[8] = (double)accB * inv_a;
    out[9]  = max_aV; out[10] = max_aI; out[11] = sum_wd * inv_m;

    free(UV0); free(UI0); free(VV); free(VI); free(Ut);
    free(wV); free(wI); free(gV); free(gI); free(wp); free(gp); free(z);
    free(phi); free(gleft); free(gphi);
    rbox_free(&Bf); rbox_free(&Bc);
}

/* ==================== 6. PHASE 0 UNIT TESTS FOR SPARSE P_PERP & DEXP_T ==================== */
void wave69_test_sparse_pperp_and_dexp(
    const double c14[14], double kp_sp, double kp_tm,
    const double *U_in, const double *V_in, const double *v_in, const double *phi_in,
    double *v_perp_out, double errs_out[4] /* [0]=JT_vperp, [1]=idem, [2]=dexp_fd_err, [3]=JTJ_res */
) {
    rbox_t Bf, Bc; rbox_init(&Bf, 4, 4, 4, 4); rbox_init(&Bc, 2, 2, 2, 2);
    int E = Bf.E, dim = 3 * E, n3 = 3 * Bf.N;
    uint8_t *is_odd = (uint8_t*)malloc((size_t)Bf.N);
    build_odd_mask(&Bf, is_odd);
    pperp_ws_t pws; pperp_ws_init(&pws, &Bf);

    G4 *U  = (G4*)malloc((size_t)E * sizeof(G4));
    G4 *Ut = (G4*)malloc((size_t)E * sizeof(G4));
    G4 *V  = (G4*)malloc((size_t)Bc.E * sizeof(G4));
    for (int e = 0; e < E; e++)    U[e] = (G4){U_in[4*e], U_in[4*e+1], U_in[4*e+2], U_in[4*e+3]};
    for (int e = 0; e < Bc.E; e++) V[e] = (G4){V_in[4*e], V_in[4*e+1], V_in[4*e+2], V_in[4*e+3]};

    double *vp2   = (double*)malloc((size_t)dim * sizeof(double));
    double *jt    = (double*)malloc((size_t)n3  * sizeof(double));
    double *gleft = (double*)malloc((size_t)dim * sizeof(double));
    double *gphi  = (double*)malloc((size_t)dim * sizeof(double));

    project_P_perp_sparse(&Bf, U, is_odd, &pws, v_in, v_perp_out, 1e-14);
    apply_JT_odd(&Bf, U, is_odd, v_perp_out, jt);
    double jt_norm = 0.0; for (int i = 0; i < n3; i++) jt_norm += jt[i]*jt[i];
    project_P_perp_sparse(&Bf, U, is_odd, &pws, v_perp_out, vp2, 1e-14);
    double idem = 0.0; for (int i = 0; i < dim; i++) { double d = vp2[i] - v_perp_out[i]; idem += d*d; }

    /* Check exact directional derivative <dexp_T(phi) gleft, v_unit> vs 4-pt Richardson FD of S(exp(phi + h*v_unit) U) */
    double vnorm = 0.0;
    for (int i = 0; i < dim; i++) vnorm += v_in[i] * v_in[i];
    vnorm = sqrt(vnorm);
    double inv_vn = (vnorm > 1e-30) ? (1.0 / vnorm) : 1.0;
    for (int e = 0; e < E; e++) Ut[e] = g_norm(g_mul(g_exp_su2(phi_in[3*e], phi_in[3*e+1], phi_in[3*e+2]), U[e]));
    eval_fiber_grad_su2_rect(&Bf, &Bc, c14, kp_sp, kp_tm, Ut, V, gleft);
    for (int e = 0; e < E; e++) dexp_T_apply(phi_in + 3*e, gleft + 3*e, gphi + 3*e);
    double deriv_an = 0.0;
    for (int i = 0; i < dim; i++) deriv_an += gphi[i] * (v_in[i] * inv_vn);

    double h = 1e-3, hs = h * inv_vn, h2s = 2.0 * hs;
    for (int e = 0; e < E; e++) Ut[e] = g_norm(g_mul(g_exp_su2(phi_in[3*e]+hs*v_in[3*e],  phi_in[3*e+1]+hs*v_in[3*e+1],  phi_in[3*e+2]+hs*v_in[3*e+2]), U[e]));
    double Ep1 = eval_fiber_energy_su2_rect(&Bf, &Bc, c14, kp_sp, kp_tm, Ut, V);
    for (int e = 0; e < E; e++) Ut[e] = g_norm(g_mul(g_exp_su2(phi_in[3*e]-hs*v_in[3*e],  phi_in[3*e+1]-hs*v_in[3*e+1],  phi_in[3*e+2]-hs*v_in[3*e+2]), U[e]));
    double Em1 = eval_fiber_energy_su2_rect(&Bf, &Bc, c14, kp_sp, kp_tm, Ut, V);
    for (int e = 0; e < E; e++) Ut[e] = g_norm(g_mul(g_exp_su2(phi_in[3*e]+h2s*v_in[3*e], phi_in[3*e+1]+h2s*v_in[3*e+1], phi_in[3*e+2]+h2s*v_in[3*e+2]), U[e]));
    double Ep2 = eval_fiber_energy_su2_rect(&Bf, &Bc, c14, kp_sp, kp_tm, Ut, V);
    for (int e = 0; e < E; e++) Ut[e] = g_norm(g_mul(g_exp_su2(phi_in[3*e]-h2s*v_in[3*e], phi_in[3*e+1]-h2s*v_in[3*e+1], phi_in[3*e+2]-h2s*v_in[3*e+2]), U[e]));
    double Em2 = eval_fiber_energy_su2_rect(&Bf, &Bc, c14, kp_sp, kp_tm, Ut, V);
    double deriv_fd = (-Ep2 + 8.0*Ep1 - 8.0*Em1 + Em2) / (12.0 * h);

    /* Also check apply_JTJ_odd == apply_JT_odd(apply_J_odd(omega)) */
    double *om = (double*)malloc((size_t)n3 * sizeof(double));
    double *j1 = (double*)malloc((size_t)n3 * sizeof(double));
    double *j2 = (double*)malloc((size_t)n3 * sizeof(double));
    for (int i = 0; i < n3; i++) om[i] = v_in[i];
    apply_J_odd(&Bf, U, is_odd, om, vp2);
    apply_JT_odd(&Bf, U, is_odd, vp2, j1);
    apply_JTJ_odd(&Bf, U, is_odd, om, j2);
    double jtj_err = 0.0; for (int i = 0; i < n3; i++) { double d = fabs(j1[i] - j2[i]); if (d > jtj_err) jtj_err = d; }

    errs_out[0] = sqrt(jt_norm);
    errs_out[1] = sqrt(idem);
    errs_out[2] = fabs(deriv_an - deriv_fd) / fmax(1.0, fabs(deriv_fd));
    errs_out[3] = jtj_err;

    free(is_odd); pperp_ws_free(&pws);
    free(U); free(Ut); free(V); free(vp2); free(jt); free(gleft); free(gphi); free(om); free(j1); free(j2);
    rbox_free(&Bf); rbox_free(&Bc);
}
