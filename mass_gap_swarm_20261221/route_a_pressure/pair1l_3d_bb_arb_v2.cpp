// pair1l_3d_bb_arb_v2.cpp — 100% Pure FLINT 3.6.0 `arb_t` Multithreaded O(h^2) Convex-Denominator Taylor 3D B&B
// Supports BOTH bounded no-contact domain (rmax = 4b) AND unbounded all-R^4xR^4 full-contact domain
// (adaptive quadrature N_quad, eta + dynamic series cutoffs + exact 2-line analytic tail pruner!).
// ZERO float64 trust, ZERO separability assumption!
// Compile:
//   clang++ -O3 -std=c++17 -pthread -Wall -Wextra -Werror -I/opt/homebrew/include -L/opt/homebrew/lib pair1l_3d_bb_arb_v2.cpp -lflint -o pair1l_3d_bb_arb_v2
//   clang++ -O2 -std=c++17 -pthread -fsanitize=undefined -Wall -Wextra -Werror -I/opt/homebrew/include -L/opt/homebrew/lib pair1l_3d_bb_arb_v2.cpp -lflint -o pair1l_3d_bb_arb_v2_ubsan

#include <flint/arb.h>
#include <flint/arf.h>
#include <flint/mag.h>
#include <atomic>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <thread>
#include <vector>

struct ArbVal {
    arb_t v;
    ArbVal() { arb_init(v); }
    ~ArbVal() { arb_clear(v); }
    ArbVal(const ArbVal& o) { arb_init(v); arb_set(v, o.v); }
    ArbVal& operator=(const ArbVal& o) { if (this != &o) arb_set(v, o.v); return *this; }
};

static inline void arb_set_q(arb_t out, slong num, slong den, slong prec) {
    arb_set_si(out, num);
    arb_div_si(out, out, den, prec);
}

static inline bool arb_le_strict(const arb_t a, const arb_t b) {
    arf_t au, bl;
    arf_init(au); arf_init(bl);
    arb_get_ubound_arf(au, a, 256);
    arb_get_lbound_arf(bl, b, 256);
    bool res = (arf_cmp(au, bl) <= 0);
    arf_clear(au); arf_clear(bl);
    return res;
}

static inline bool arb_gt_zero(const arb_t a) {
    return arb_is_positive(a) != 0;
}

static inline void arb_add_err_arb(arb_t x, const arb_t err_ub) {
    mag_t m;
    mag_init(m);
    arb_get_mag(m, err_ub);
    mag_add(arb_radref(x), arb_radref(x), m);
    mag_clear(m);
}

static int choose_M_Z(const arb_t r2) {
    arf_t u; arf_init(u);
    arb_get_ubound_arf(u, r2, 64);
    double x = arf_get_d(u, ARF_RND_UP) * 0.25;
    arf_clear(u);
    int M = 28;
    while ((double)M * (double)(M + 1) <= 2.5 * x + 10.0) M += 8;
    return M;
}

static int choose_M_i(const arb_t q2) {
    arf_t u; arf_init(u);
    arb_get_ubound_arf(u, q2, 64);
    double q = arf_get_d(u, ARF_RND_UP);
    arf_clear(u);
    int M = 24;
    while ((double)(2 * M) * (double)(2 * M - 1) <= 2.5 * q + 10.0) M += 8;
    return M;
}

static void series_Z1_G1_G1p(arb_t sz, arb_t sg, arb_t sp, const arb_t r2, slong prec) {
    int M = choose_M_Z(r2);
    arb_t x, tz, tg, tp, ax, rz, one_m_rz, tmp;
    arb_init(x); arb_init(tz); arb_init(tg); arb_init(tp);
    arb_init(ax); arb_init(rz); arb_init(one_m_rz); arb_init(tmp);

    arb_div_ui(x, r2, 4, prec);
    arb_one(sz); arb_one(tz);
    arb_set_q(sg, 1, 4, prec); arb_set(tg, sg);
    arb_set_q(sp, 1, 48, prec); arb_set(tp, sp);

    for (int k = 1; k < M; ++k) {
        arb_mul(tz, tz, x, prec); arb_div_ui(tz, tz, (ulong)k * (ulong)(k + 1), prec); arb_add(sz, sz, tz, prec);
        arb_mul(tg, tg, x, prec); arb_div_ui(tg, tg, (ulong)k * (ulong)(k + 2), prec); arb_add(sg, sg, tg, prec);
        arb_mul(tp, tp, x, prec); arb_div_ui(tp, tp, (ulong)k * (ulong)(k + 3), prec); arb_add(sp, sp, tp, prec);
    }

    arb_abs(ax, x);
    arb_div_ui(rz, ax, (ulong)M * (ulong)(M + 1), prec);
    arb_set_q(tmp, 1, 2, prec);
    if (!arb_le_strict(rz, tmp)) { fprintf(stderr, "series_Z1 tail ratio >= 1/2!\n"); exit(2); }
    arb_one(tmp); arb_sub(one_m_rz, tmp, rz, prec);
    arb_div(rz, rz, one_m_rz, prec);

    arb_abs(tmp, tz); arb_mul(tmp, tmp, rz, prec); arb_add_err_arb(sz, tmp);
    arb_abs(tmp, tg); arb_mul(tmp, tmp, rz, prec); arb_add_err_arb(sg, tmp);
    arb_abs(tmp, tp); arb_mul(tmp, tmp, rz, prec); arb_add_err_arb(sp, tmp);

    arb_clear(x); arb_clear(tz); arb_clear(tg); arb_clear(tp);
    arb_clear(ax); arb_clear(rz); arb_clear(one_m_rz); arb_clear(tmp);
}

static void series_i_all(arb_t s0, arb_t s1, arb_t s2, arb_t s3, const arb_t q2, slong prec) {
    int M = choose_M_i(q2);
    arb_t tev, todd, aq, r0, one_m_r0, tmp;
    arb_init(tev); arb_init(todd); arb_init(aq); arb_init(r0); arb_init(one_m_r0); arb_init(tmp);

    arb_one(s0);
    arb_set_q(s1, 1, 3, prec);
    arb_set_q(s2, 1, 3, prec);
    arb_set_q(s3, 1, 5, prec);
    arb_one(tev);

    for (int k = 1; k < M; ++k) {
        arb_mul(tev, tev, q2, prec);
        arb_div_ui(tev, tev, (ulong)(2 * k - 1) * (ulong)(2 * k), prec);
        arb_div_ui(todd, tev, (ulong)(2 * k + 1), prec);
        arb_add(s0, s0, todd, prec);
        arb_div_ui(tmp, todd, (ulong)(2 * k + 3), prec); arb_add(s1, s1, tmp, prec);
        arb_div_ui(tmp, tev,  (ulong)(2 * k + 3), prec); arb_add(s2, s2, tmp, prec);
        arb_div_ui(tmp, todd, (ulong)(2 * k + 5), prec); arb_add(s3, s3, tmp, prec);
    }

    arb_abs(aq, q2);
    arb_div_ui(r0, aq, (ulong)(2 * M) * (ulong)(2 * M - 1), prec);
    arb_set_q(tmp, 1, 2, prec);
    if (!arb_le_strict(r0, tmp)) { fprintf(stderr, "series_i tail ratio >= 1/2!\n"); exit(2); }
    arb_one(tmp); arb_sub(one_m_r0, tmp, r0, prec);
    arb_div(r0, r0, one_m_r0, prec);

    arb_abs(tmp, tev); arb_mul(tmp, tmp, r0, prec); arb_add_err_arb(s2, tmp);
    arb_abs(tmp, todd); arb_mul(tmp, tmp, r0, prec);
    arb_add_err_arb(s0, tmp); arb_add_err_arb(s1, tmp); arb_add_err_arb(s3, tmp);

    arb_clear(tev); arb_clear(todd); arb_clear(aq); arb_clear(r0); arb_clear(one_m_r0); arb_clear(tmp);
}

static void op_norm_5(arb_t out, const arb_t M[5], slong prec) {
    arb_t u, v, p, q, w2, uv2, pq2, s1v, s2v, aw2;
    arb_init(u); arb_init(v); arb_init(p); arb_init(q); arb_init(w2);
    arb_init(uv2); arb_init(pq2); arb_init(s1v); arb_init(s2v); arb_init(aw2);

    arb_sub(u, M[0], M[3], prec);
    arb_add(v, M[1], M[2], prec);
    arb_add(p, M[0], M[3], prec);
    arb_sub(q, M[1], M[2], prec);
    arb_mul_2exp_si(w2, M[4], 1);

    arb_sqr(uv2, u, prec); arb_addmul(uv2, v, v, prec);
    arb_sqr(pq2, p, prec); arb_addmul(pq2, q, q, prec);

    arf_t uvu, pqu, awu;
    arf_init(uvu); arf_init(pqu); arf_init(awu);
    arb_get_ubound_arf(uvu, uv2, prec);
    arb_get_ubound_arf(pqu, pq2, prec);
    if (arf_sgn(uvu) > 0) { arb_set_arf(s1v, uvu); arb_sqrt(s1v, s1v, prec); } else { arb_zero(s1v); }
    if (arf_sgn(pqu) > 0) { arb_set_arf(s2v, pqu); arb_sqrt(s2v, s2v, prec); } else { arb_zero(s2v); }
    arb_abs(aw2, w2);
    arb_get_ubound_arf(awu, aw2, prec);
    arb_set_arf(aw2, awu);
    arb_add(s2v, s2v, aw2, prec);
    arb_max(out, s1v, s2v, prec);

    arf_clear(uvu); arf_clear(pqu); arf_clear(awu);
    arb_clear(u); arb_clear(v); arb_clear(p); arb_clear(q); arb_clear(w2);
    arb_clear(uv2); arb_clear(pq2); arb_clear(s1v); arb_clear(s2v); arb_clear(aw2);
}

struct QuadCtx {
    int N_quad;
    slong prec;
    ArbVal eta, ch, ch2, e_fac;
    std::vector<ArbVal> ct, st2, w;

    QuadCtx(int nq, slong eta_n, slong eta_d, slong p) : N_quad(nq), prec(p), ct(nq), st2(nq), w(nq) {
        arb_set_q(eta.v, eta_n, eta_d, prec);
        arb_cosh(ch.v, eta.v, prec);
        arb_sqr(ch2.v, ch.v, prec);
        arb_t tmp, pi_a, th;
        arb_init(tmp); arb_init(pi_a); arb_init(th);
        arb_mul_si(tmp, eta.v, 2 * N_quad, prec);
        arb_exp(tmp, tmp, prec);
        arb_sub_ui(tmp, tmp, 1, prec);
        arb_set_ui(e_fac.v, 2);
        arb_div(e_fac.v, e_fac.v, tmp, prec);

        arb_const_pi(pi_a, prec);
        for (int m = 0; m < N_quad; ++m) {
            arb_set_q(th, 2 * m + 1, 2 * N_quad, prec);
            arb_mul(th, th, pi_a, prec);
            arb_cos(ct[m].v, th, prec);
            arb_sqr(tmp, ct[m].v, prec);
            arb_one(st2[m].v);
            arb_sub(st2[m].v, st2[m].v, tmp, prec);
            arb_mul_2exp_si(w[m].v, st2[m].v, 1);
            arb_div_ui(w[m].v, w[m].v, (ulong)N_quad, prec);
        }
        arb_clear(tmp); arb_clear(pi_a); arb_clear(th);
    }
};

static void eval_jet(
    arb_t M0[5], arb_t Ms[3][5], arb_t mu[3], arb_t Zrat,
    const arb_t r1, const arb_t a0, const arb_t a1,
    const arb_t b, const arb_t ell, const arb_t ell_t,
    const QuadCtx& qc
) {
    slong prec = qc.prec;
    arb_t a1_2, r1_2, b2, br1_2, lr1, lr1_2, ltb, ltb2, l2br1, la0, la1_2, la1;
    arb_init(a1_2); arb_init(r1_2); arb_init(b2); arb_init(br1_2);
    arb_init(lr1); arb_init(lr1_2); arb_init(ltb); arb_init(ltb2);
    arb_init(l2br1); arb_init(la0); arb_init(la1_2); arb_init(la1);

    arb_sqr(a1_2, a1, prec); arb_sqr(r1_2, r1, prec); arb_sqr(b2, b, prec);
    arb_mul(br1_2, b, r1, prec); arb_mul_2exp_si(br1_2, br1_2, 1);
    arb_mul(lr1, ell, r1, prec); arb_sqr(lr1_2, lr1, prec);
    arb_mul(ltb, ell_t, b, prec); arb_sqr(ltb2, ltb, prec);
    arb_mul(l2br1, ltb, lr1, prec); arb_mul_2exp_si(l2br1, l2br1, 1);
    arb_mul(la0, ell, a0, prec);
    arb_mul(la1, ell, a1, prec); arb_sqr(la1_2, la1, prec);

    arb_t Z2_b, Z2_l, mu1_n, mu0_n, mua_n;
    arb_init(Z2_b); arb_init(Z2_l); arb_init(mu1_n); arb_init(mu0_n); arb_init(mua_n);
    arb_zero(Z2_b); arb_zero(Z2_l); arb_zero(mu1_n); arb_zero(mu0_n); arb_zero(mua_n);
    for (int k = 0; k < 5; ++k) {
        arb_zero(M0[k]); arb_zero(Ms[0][k]); arb_zero(Ms[1][k]); arb_zero(Ms[2][k]);
    }

    arb_t R2, Z_R, G_R, Gp_R, q2, i0, i1q, i2, i3q, base, f0, bG, bGc, dfG, dG;
    arb_t c00, c01, c10, c11, cp, tmp, tmp2, R2l, Z_Rl, G_Rl, Gp_Rl, i0l, i1ql, i2l, i3ql, basel;
    arb_init(R2); arb_init(Z_R); arb_init(G_R); arb_init(Gp_R); arb_init(q2);
    arb_init(i0); arb_init(i1q); arb_init(i2); arb_init(i3q); arb_init(base);
    arb_init(f0); arb_init(bG); arb_init(bGc); arb_init(dfG); arb_init(dG);
    arb_init(c00); arb_init(c01); arb_init(c10); arb_init(c11); arb_init(cp);
    arb_init(tmp); arb_init(tmp2); arb_init(R2l); arb_init(Z_Rl); arb_init(G_Rl); arb_init(Gp_Rl);
    arb_init(i0l); arb_init(i1ql); arb_init(i2l); arb_init(i3ql); arb_init(basel);

    for (int m = 0; m < qc.N_quad; ++m) {
        const arb_t& ct = qc.ct[m].v;
        const arb_t& st2 = qc.st2[m].v;
        const arb_t& w = qc.w[m].v;

        arb_add(R2, r1_2, b2, prec); arb_addmul(R2, br1_2, ct, prec);
        series_Z1_G1_G1p(Z_R, G_R, Gp_R, R2, prec);
        arb_mul(q2, a1_2, st2, prec);
        series_i_all(i0, i1q, i2, i3q, q2, prec);

        arb_mul(tmp, a0, ct, prec); arb_exp(tmp, tmp, prec); arb_mul(base, w, tmp, prec);
        arb_mul(tmp, base, i0, prec); arb_addmul(Z2_b, tmp, Z_R, prec);

        arb_set(f0, r1); arb_addmul(f0, b, ct, prec);
        arb_mul(bG, base, G_R, prec);
        arb_mul(bGc, bG, ct, prec);

        arb_mul(tmp, f0, ct, prec); arb_mul(c00, tmp, i0, prec);
        arb_mul(tmp, f0, a1, prec); arb_mul(tmp, tmp, st2, prec); arb_mul(c01, tmp, i1q, prec);
        arb_mul(tmp, b, a1, prec); arb_mul(tmp, tmp, st2, prec); arb_mul(tmp, tmp, ct, prec); arb_mul(c10, tmp, i1q, prec);
        arb_mul(tmp, b, st2, prec); arb_mul(c11, tmp, i2, prec);
        arb_mul(cp, tmp, i1q, prec);

        arb_addmul(M0[0], bG, c00, prec); arb_addmul(M0[1], bG, c01, prec);
        arb_addmul(M0[2], bG, c10, prec); arb_addmul(M0[3], bG, c11, prec);
        arb_addmul(M0[4], bG, cp, prec);

        arb_mul(tmp, f0, Gp_R, prec); arb_mul_2exp_si(tmp, tmp, 1);
        arb_mul(dG, base, tmp, prec);
        arb_mul(tmp2, tmp, f0, prec); arb_add(tmp2, tmp2, G_R, prec); arb_mul(dfG, base, tmp2, prec);
        arb_mul(tmp, ct, i0, prec); arb_addmul(Ms[0][0], dfG, tmp, prec);
        arb_mul(tmp, a1, st2, prec); arb_mul(tmp, tmp, i1q, prec); arb_addmul(Ms[0][1], dfG, tmp, prec);
        arb_addmul(Ms[0][2], dG, c10, prec); arb_addmul(Ms[0][3], dG, c11, prec); arb_addmul(Ms[0][4], dG, cp, prec);

        arb_addmul(Ms[1][0], bGc, c00, prec); arb_addmul(Ms[1][1], bGc, c01, prec);
        arb_addmul(Ms[1][2], bGc, c10, prec); arb_addmul(Ms[1][3], bGc, c11, prec);
        arb_addmul(Ms[1][4], bGc, cp, prec);

        arb_addmul(Ms[2][0], bGc, c01, prec);
        arb_mul(tmp, f0, st2, prec); arb_mul(tmp, tmp, i2, prec); arb_addmul(Ms[2][1], bG, tmp, prec);
        arb_addmul(Ms[2][2], bGc, c11, prec);
        arb_mul(tmp, b, a1, prec); arb_mul(tmp, tmp, st2, prec); arb_mul(tmp, tmp, st2, prec);
        arb_mul(tmp2, tmp, i3q, prec); arb_addmul(Ms[2][3], bG, tmp2, prec);
        arb_sub(tmp2, i1q, i3q, prec); arb_mul_2exp_si(tmp2, tmp2, -1); arb_mul(tmp2, tmp, tmp2, prec);
        arb_addmul(Ms[2][4], bG, tmp2, prec);

        arb_add(R2l, lr1_2, ltb2, prec); arb_addmul(R2l, l2br1, ct, prec);
        series_Z1_G1_G1p(Z_Rl, G_Rl, Gp_Rl, R2l, prec);
        arb_mul(q2, la1_2, st2, prec);
        series_i_all(i0l, i1ql, i2l, i3ql, q2, prec);
        arb_mul(tmp, la0, ct, prec); arb_exp(tmp, tmp, prec); arb_mul(basel, w, tmp, prec);

        arb_mul(tmp, basel, i0l, prec);
        arb_addmul(Z2_l, tmp, Z_Rl, prec);
        arb_set(tmp2, lr1); arb_addmul(tmp2, ltb, ct, prec);
        arb_mul(tmp2, tmp2, G_Rl, prec);
        arb_addmul(mu1_n, tmp, tmp2, prec);
        arb_mul(tmp2, ct, Z_Rl, prec);
        arb_addmul(mu0_n, tmp, tmp2, prec);
        arb_mul(tmp, basel, la1, prec); arb_mul(tmp, tmp, st2, prec); arb_mul(tmp, tmp, i1ql, prec);
        arb_addmul(mua_n, tmp, Z_Rl, prec);
    }

    arb_t r2u, r1u, bu, ltu, lu, p1, p2, M_num, M_den, err_n, err_d;
    arb_init(r2u); arb_init(r1u); arb_init(bu); arb_init(ltu); arb_init(lu);
    arb_init(p1); arb_init(p2); arb_init(M_num); arb_init(M_den); arb_init(err_n); arb_init(err_d);

    arb_sqr(tmp, a0, prec); arb_addmul(tmp, a1, a1, prec);
    arf_t ubf; arf_init(ubf);
    arb_get_ubound_arf(ubf, tmp, prec);
    if (arf_sgn(ubf) > 0) { arb_set_arf(r2u, ubf); arb_sqrt(r2u, r2u, prec); } else { arb_zero(r2u); }
    arb_get_ubound_arf(ubf, r1, prec); arb_set_arf(r1u, ubf);
    arb_get_ubound_arf(ubf, b, prec); arb_set_arf(bu, ubf);
    arb_get_ubound_arf(ubf, ell_t, prec); arb_set_arf(ltu, ubf);
    arb_get_ubound_arf(ubf, ell, prec); arb_set_arf(lu, ubf);
    arf_clear(ubf);

    arb_mul(p1, bu, qc.ch.v, prec); arb_add(p1, p1, r1u, prec);
    arb_mul(tmp, r2u, qc.ch.v, prec); arb_add(tmp, tmp, p1, prec); arb_exp(M_num, tmp, prec);
    arb_add_ui(p1, p1, 1, prec); arb_sqr(p1, p1, prec);
    arb_mul(p2, r2u, qc.ch2.v, prec); arb_add_ui(p2, p2, 1, prec); arb_sqr(p2, p2, prec);
    arb_mul(M_num, M_num, p1, prec); arb_mul(M_num, M_num, p2, prec);
    arb_mul(M_num, M_num, qc.ch2.v, prec); arb_mul(M_num, M_num, qc.ch2.v, prec);
    arb_mul_2exp_si(M_num, M_num, 1);

    arb_mul(p1, ltu, bu, prec); arb_mul(p1, p1, qc.ch.v, prec); arb_addmul(p1, lu, r1u, prec);
    arb_mul(tmp, lu, r2u, prec); arb_mul(tmp, tmp, qc.ch.v, prec); arb_add(tmp, tmp, p1, prec); arb_exp(M_den, tmp, prec);
    arb_add_ui(p1, p1, 1, prec);
    arb_mul(p2, lu, r2u, prec); arb_mul(p2, p2, qc.ch2.v, prec); arb_add_ui(p2, p2, 1, prec);
    arb_mul(M_den, M_den, p1, prec); arb_mul(M_den, M_den, p2, prec);
    arb_mul(M_den, M_den, qc.ch2.v, prec); arb_mul_2exp_si(M_den, M_den, 1);

    arb_mul(err_n, M_num, qc.e_fac.v, prec);
    arb_mul(err_d, M_den, qc.e_fac.v, prec);
    arb_add_err_arb(Z2_b, err_n);
    arb_add_err_arb(Z2_l, err_d);
    arb_add_err_arb(mu1_n, err_d); arb_add_err_arb(mu0_n, err_d); arb_add_err_arb(mua_n, err_d);
    for (int k = 0; k < 5; ++k) {
        arb_add_err_arb(M0[k], err_n);
        arb_add_err_arb(Ms[0][k], err_n); arb_add_err_arb(Ms[1][k], err_n); arb_add_err_arb(Ms[2][k], err_n);
    }

    if (!arb_gt_zero(Z2_l)) { fprintf(stderr, "Z2_l not positive!\n"); exit(3); }
    for (int k = 0; k < 5; ++k) {
        arb_div(M0[k], M0[k], Z2_l, prec);
        arb_div(Ms[0][k], Ms[0][k], Z2_l, prec);
        arb_div(Ms[1][k], Ms[1][k], Z2_l, prec);
        arb_div(Ms[2][k], Ms[2][k], Z2_l, prec);
    }
    arb_div(mu[0], mu1_n, Z2_l, prec);
    arb_div(mu[1], mu0_n, Z2_l, prec);
    arb_div(mu[2], mua_n, Z2_l, prec);
    arb_div(Zrat, Z2_b, Z2_l, prec);

    arb_clear(a1_2); arb_clear(r1_2); arb_clear(b2); arb_clear(br1_2);
    arb_clear(lr1); arb_clear(lr1_2); arb_clear(ltb); arb_clear(ltb2);
    arb_clear(l2br1); arb_clear(la0); arb_clear(la1_2); arb_clear(la1);
    arb_clear(Z2_b); arb_clear(Z2_l); arb_clear(mu1_n); arb_clear(mu0_n); arb_clear(mua_n);
    arb_clear(R2); arb_clear(Z_R); arb_clear(G_R); arb_clear(Gp_R); arb_clear(q2);
    arb_clear(i0); arb_clear(i1q); arb_clear(i2); arb_clear(i3q); arb_clear(base);
    arb_clear(f0); arb_clear(bG); arb_clear(bGc); arb_clear(dfG); arb_clear(dG);
    arb_clear(c00); arb_clear(c01); arb_clear(c10); arb_clear(c11); arb_clear(cp);
    arb_clear(tmp); arb_clear(tmp2); arb_clear(R2l); arb_clear(Z_Rl); arb_clear(G_Rl); arb_clear(Gp_Rl);
    arb_clear(i0l); arb_clear(i1ql); arb_clear(i2l); arb_clear(i3ql); arb_clear(basel);
    arb_clear(r2u); arb_clear(r1u); arb_clear(bu); arb_clear(ltu); arb_clear(lu);
    arb_clear(p1); arb_clear(p2); arb_clear(M_num); arb_clear(M_den); arb_clear(err_n); arb_clear(err_d);
}

static void su2_c1_series(arb_t out, const arb_t r, slong prec) {
    arb_t r2, sz, sg, sp;
    arb_init(r2); arb_init(sz); arb_init(sg); arb_init(sp);
    arb_sqr(r2, r, prec);
    series_Z1_G1_G1p(sz, sg, sp, r2, prec);
    arb_div(out, sg, sz, prec);
    arb_mul(out, out, r, prec);
    arb_clear(r2); arb_clear(sz); arb_clear(sg); arb_clear(sp);
}

// Exact 2-line analytic upper bound on sup_{H in B} R_pair(H_X, H_Y; b, ell, ell_t):
//   R_pair <= min(c_1(r1_b + b), c_1(r2_b + b)) * exp(tm_pen - (ell - 1)*(lb1 + lb2))
// where lb(r_a, r_b) = sqrt(r_a^2 - b^2) * c_1(r_a - b) if r_a > b else -min(r_b, b),
// and tm_pen = 0 if a0_a >= 0 (by exact O(4) monomial positivity d/dbeta Z_2 >= 0 on r1,a0,a1 >= 0!),
// else (ell_t - 1) * b.
static void analytic_box_ub(
    arb_t out, const arb_t r1a, const arb_t r1b, const arb_t r2a, const arb_t r2b,
    bool nonneg_a0, const arb_t b, const arb_t ell, const arb_t ell_t, slong prec
) {
    arb_t lb1, lb2, tmp, tmp2, c1v, c2v, pref, ex;
    arb_init(lb1); arb_init(lb2); arb_init(tmp); arb_init(tmp2);
    arb_init(c1v); arb_init(c2v); arb_init(pref); arb_init(ex);

    auto f_lb = [&](arb_t res, const arb_t ra, const arb_t rb) {
        arb_sub(tmp, ra, b, prec);
        if (arb_gt_zero(tmp)) {
            su2_c1_series(c1v, tmp, prec);
            arb_add(tmp2, ra, b, prec);
            arb_mul(tmp2, tmp2, tmp, prec);
            arb_sqrt(tmp2, tmp2, prec);
            arb_mul(res, tmp2, c1v, prec);
        } else {
            arb_min(tmp2, rb, b, prec);
            arb_neg(res, tmp2);
        }
    };
    f_lb(lb1, r1a, r1b);
    f_lb(lb2, r2a, r2b);

    arb_add(tmp, r1b, b, prec); su2_c1_series(c1v, tmp, prec);
    arb_add(tmp, r2b, b, prec); su2_c1_series(c2v, tmp, prec);
    arb_min(pref, c1v, c2v, prec);

    if (nonneg_a0) {
        arb_zero(ex);
    } else {
        arb_sub_ui(tmp, ell_t, 1, prec); arb_mul(ex, tmp, b, prec);
    }
    arb_sub_ui(tmp, ell, 1, prec);
    arb_add(tmp2, lb1, lb2, prec);
    arb_submul(ex, tmp, tmp2, prec);
    arb_exp(ex, ex, prec);
    arb_mul(out, pref, ex, prec);

    arb_clear(lb1); arb_clear(lb2); arb_clear(tmp); arb_clear(tmp2);
    arb_clear(c1v); arb_clear(c2v); arb_clear(pref); arb_clear(ex);
}

struct Box3D {
    ArbVal r1a, r1b, a0a, a0b, a1a, a1b;
};

static Box3D make_box(const arb_t r1a, const arb_t r1b, const arb_t a0a, const arb_t a0b, const arb_t a1a, const arb_t a1b) {
    Box3D bx;
    arb_set(bx.r1a.v, r1a); arb_set(bx.r1b.v, r1b);
    arb_set(bx.a0a.v, a0a); arb_set(bx.a0b.v, a0b);
    arb_set(bx.a1a.v, a1a); arb_set(bx.a1b.v, a1b);
    return bx;
}

int main(int argc, char** argv) {
    if (argc >= 2 && std::strcmp(argv[1], "--point") == 0) {
        // --point prec b_n b_d l_n l_d lt_n lt_d r1_n r1_d a0_n a0_d a1_n a1_d [nq=24 eta_n=4 eta_d=5]
        if (argc < 15) return 1;
        slong prec = std::atol(argv[2]);
        int nq = (argc >= 16) ? std::atoi(argv[15]) : 24;
        slong eta_n = (argc >= 17) ? std::atol(argv[16]) : 4;
        slong eta_d = (argc >= 18) ? std::atol(argv[17]) : 5;
        QuadCtx qc(nq, eta_n, eta_d, prec);
        arb_t b, ell, ell_t, r1, a0, a1, M0[5], Ms[3][5], mu[3], Zrat, r0v;
        arb_init(b); arb_init(ell); arb_init(ell_t); arb_init(r1); arb_init(a0); arb_init(a1);
        arb_init(Zrat); arb_init(r0v);
        for (int k = 0; k < 5; ++k) { arb_init(M0[k]); for (int ax = 0; ax < 3; ++ax) arb_init(Ms[ax][k]); }
        for (int ax = 0; ax < 3; ++ax) arb_init(mu[ax]);
        arb_set_q(b, std::atol(argv[3]), std::atol(argv[4]), prec);
        arb_set_q(ell, std::atol(argv[5]), std::atol(argv[6]), prec);
        arb_set_q(ell_t, std::atol(argv[7]), std::atol(argv[8]), prec);
        arb_set_q(r1, std::atol(argv[9]), std::atol(argv[10]), prec);
        arb_set_q(a0, std::atol(argv[11]), std::atol(argv[12]), prec);
        arb_set_q(a1, std::atol(argv[13]), std::atol(argv[14]), prec);
        eval_jet(M0, Ms, mu, Zrat, r1, a0, a1, b, ell, ell_t, qc);
        op_norm_5(r0v, M0, prec);
        printf("POINT ");
        arb_printn(r0v, 35, ARB_STR_NO_RADIUS);
        printf(" ");
        arb_printn(Zrat, 35, ARB_STR_NO_RADIUS);
        printf("\n");
        return 0;
    }

    if (argc < 10) {
        fprintf(stderr, "Usage: %s prec b_num b_den l_num l_den lt_num lt_den targ_num targ_den [rmax_mult=4] [nthreads=8] [nq=24] [eta_n=4] [eta_d=5]\n", argv[0]);
        return 1;
    }
    slong prec = std::atol(argv[1]);
    slong b_num = std::atol(argv[2]), b_den = std::atol(argv[3]);
    slong l_num = std::atol(argv[4]), l_den = std::atol(argv[5]);
    slong lt_num = std::atol(argv[6]), lt_den = std::atol(argv[7]);
    slong t_num = std::atol(argv[8]), t_den = std::atol(argv[9]);
    slong rmax_mult = (argc >= 11) ? std::atol(argv[10]) : 4;
    int nthreads = (argc >= 12) ? std::atoi(argv[11]) : 8;
    int nq = (argc >= 13) ? std::atoi(argv[12]) : (rmax_mult > 8 ? 48 : 24);
    slong eta_n = (argc >= 14) ? std::atol(argv[13]) : (rmax_mult > 8 ? 1 : 4);
    slong eta_d = (argc >= 15) ? std::atol(argv[14]) : (rmax_mult > 8 ? 2 : 5);

    QuadCtx qc_outer(nq, eta_n, eta_d, prec);
    QuadCtx qc_inner(24, 4, 5, prec);
    ArbVal b_v, ell_v, ell_t_v, target_v, Rmax_v, Rmax2_v, r_split_v, r_split2_v;
    arb_set_q(b_v.v, b_num, b_den, prec);
    arb_set_q(ell_v.v, l_num, l_den, prec);
    arb_set_q(ell_t_v.v, lt_num, lt_den, prec);
    arb_set_q(target_v.v, t_num, t_den, prec);
    arb_mul_si(Rmax_v.v, b_v.v, rmax_mult, prec);
    arb_sqr(Rmax2_v.v, Rmax_v.v, prec);
    arb_set_si(r_split_v.v, 7);
    arb_set_si(r_split2_v.v, 49);

    std::vector<Box3D> init_boxes;
    int n0 = (rmax_mult > 8) ? 16 : 8;
    arb_t r1a, r1b, a0a, a0b, a1a, a1b;
    arb_init(r1a); arb_init(r1b); arb_init(a0a); arb_init(a0b); arb_init(a1a); arb_init(a1b);
    for (int i = 0; i < n0; ++i) {
        arb_mul_si(r1a, Rmax_v.v, i, prec); arb_div_si(r1a, r1a, n0, prec);
        arb_mul_si(r1b, Rmax_v.v, i + 1, prec); arb_div_si(r1b, r1b, n0, prec);
        for (int j = 0; j < 2 * n0; ++j) {
            arb_mul_si(a0a, Rmax_v.v, j - n0, prec); arb_div_si(a0a, a0a, n0, prec);
            arb_mul_si(a0b, Rmax_v.v, j + 1 - n0, prec); arb_div_si(a0b, a0b, n0, prec);
            for (int k = 0; k < n0; ++k) {
                arb_mul_si(a1a, Rmax_v.v, k, prec); arb_div_si(a1a, a1a, n0, prec);
                arb_mul_si(a1b, Rmax_v.v, k + 1, prec); arb_div_si(a1b, a1b, n0, prec);
                init_boxes.push_back(make_box(r1a, r1b, a0a, a0b, a1a, a1b));
            }
        }
    }
    arb_clear(r1a); arb_clear(r1b); arb_clear(a0a); arb_clear(a0b); arb_clear(a1a); arb_clear(a1b);

    std::atomic<size_t> next_idx(0);
    std::atomic<int> fail_flag(0);
    std::vector<long long> t_boxes(nthreads, 0);
    std::vector<ArbVal> t_max_ub(nthreads);
    std::vector<ArbVal> t_max_R0(nthreads);

    auto worker = [&](int tid) {
        arb_t M0[5], Ms[3][5], Gs[3][5], Mc[5], dMc[5], mu[3], Zrat, tmp;
        arb_t r1m, a0m, a1m, h1, h0, ha, delta, r0v, lin_ub, dM_ub, nv, dv, s_bnd, es, ed, rem2, ub;
        arb_t a0_min, a0_max, abs_a0a, abs_a0b, lhs_p, rhs_p;
        for (int k = 0; k < 5; ++k) {
            arb_init(M0[k]); arb_init(Mc[k]); arb_init(dMc[k]);
            for (int ax = 0; ax < 3; ++ax) { arb_init(Ms[ax][k]); arb_init(Gs[ax][k]); }
        }
        for (int ax = 0; ax < 3; ++ax) arb_init(mu[ax]);
        arb_init(Zrat); arb_init(tmp);
        arb_init(r1m); arb_init(a0m); arb_init(a1m); arb_init(h1); arb_init(h0); arb_init(ha);
        arb_init(delta); arb_init(r0v); arb_init(lin_ub); arb_init(dM_ub); arb_init(nv); arb_init(dv);
        arb_init(s_bnd); arb_init(es); arb_init(ed); arb_init(rem2); arb_init(ub);
        arb_init(a0_min); arb_init(a0_max); arb_init(abs_a0a); arb_init(abs_a0b); arb_init(lhs_p); arb_init(rhs_p);

        arb_zero(t_max_ub[tid].v);
        arb_zero(t_max_R0[tid].v);
        long long local_boxes = 0;
        std::vector<Box3D> stack;
        stack.reserve(4096);

        while (!fail_flag.load()) {
            size_t idx = next_idx.fetch_add(1);
            if (idx >= init_boxes.size()) break;
            stack.clear();
            stack.push_back(init_boxes[idx]);

            while (!stack.empty() && !fail_flag.load()) {
                Box3D bx = stack.back();
                stack.pop_back();

                arb_abs(abs_a0a, bx.a0a.v); arb_abs(abs_a0b, bx.a0b.v);
                arb_max(a0_max, abs_a0a, abs_a0b, prec);
                if (arb_gt_zero(bx.a0a.v)) arb_set(a0_min, bx.a0a.v);
                else if (arb_is_negative(bx.a0b.v)) arb_neg(a0_min, bx.a0b.v);
                else arb_zero(a0_min);

                arb_sqr(lhs_p, a0_min, prec); arb_addmul(lhs_p, bx.a1a.v, bx.a1a.v, prec);
                if (!arb_le_strict(lhs_p, Rmax2_v.v)) {
                    arb_sub(tmp, lhs_p, Rmax2_v.v, prec);
                    if (arb_gt_zero(tmp)) continue;
                }
                arb_sqr(rhs_p, a0_max, prec); arb_addmul(rhs_p, bx.a1b.v, bx.a1b.v, prec);
                arb_sqr(tmp, bx.r1a.v, prec);
                arb_sub(tmp, tmp, rhs_p, prec);
                if (arb_gt_zero(tmp)) continue;

                local_boxes++;

                // Fast exact analytic tail pruner (zero subdivision cost in outer region!):
                if (rmax_mult > 6) {
                    arb_t r2a_v, r2b_v; arb_init(r2a_v); arb_init(r2b_v);
                    if (arb_gt_zero(lhs_p)) arb_sqrt(r2a_v, lhs_p, prec); else arb_zero(r2a_v);
                    if (arb_gt_zero(rhs_p)) arb_sqrt(r2b_v, rhs_p, prec); else arb_zero(r2b_v);
                    bool nonneg_a0 = (arb_is_nonnegative(bx.a0a.v) != 0);
                    analytic_box_ub(ub, bx.r1a.v, bx.r1b.v, r2a_v, r2b_v, nonneg_a0, b_v.v, ell_v.v, ell_t_v.v, prec);
                    arb_clear(r2a_v); arb_clear(r2b_v);
                    if (arb_le_strict(ub, target_v.v)) {
                        arb_max(t_max_ub[tid].v, t_max_ub[tid].v, ub, prec);
                        continue;
                    }
                }

                arb_add(r1m, bx.r1a.v, bx.r1b.v, prec); arb_mul_2exp_si(r1m, r1m, -1);
                arb_add(a0m, bx.a0a.v, bx.a0b.v, prec); arb_mul_2exp_si(a0m, a0m, -1);
                arb_add(a1m, bx.a1a.v, bx.a1b.v, prec); arb_mul_2exp_si(a1m, a1m, -1);
                arb_sub(h1, bx.r1b.v, bx.r1a.v, prec); arb_mul_2exp_si(h1, h1, -1);
                arb_sub(h0, bx.a0b.v, bx.a0a.v, prec); arb_mul_2exp_si(h0, h0, -1);
                arb_sub(ha, bx.a1b.v, bx.a1a.v, prec); arb_mul_2exp_si(ha, ha, -1);

                arb_sqr(tmp, h0, prec); arb_addmul(tmp, ha, ha, prec);
                arb_sqrt(delta, tmp, prec);
                arb_add(delta, delta, h1, prec);

                const QuadCtx& qc_use = (arb_le_strict(bx.r1b.v, r_split_v.v) && arb_le_strict(rhs_p, r_split2_v.v)) ? qc_inner : qc_outer;
                eval_jet(M0, Ms, mu, Zrat, r1m, a0m, a1m, b_v.v, ell_v.v, ell_t_v.v, qc_use);
                op_norm_5(r0v, M0, prec);
                arb_max(t_max_R0[tid].v, t_max_R0[tid].v, r0v, prec);

                for (int ax = 0; ax < 3; ++ax) {
                    arb_mul(tmp, ell_v.v, mu[ax], prec);
                    for (int k = 0; k < 5; ++k) {
                        arb_set(Gs[ax][k], Ms[ax][k]);
                        arb_submul(Gs[ax][k], tmp, M0[k], prec);
                    }
                }

                arb_zero(lin_ub); arb_zero(dM_ub);
                for (int s1 = -1; s1 <= 1; s1 += 2) {
                    for (int s2 = -1; s2 <= 1; s2 += 2) {
                        for (int s3 = -1; s3 <= 1; s3 += 2) {
                            for (int k = 0; k < 5; ++k) {
                                arb_set(Mc[k], M0[k]);
                                arb_zero(dMc[k]);
                                if (s1 > 0) { arb_addmul(Mc[k], h1, Gs[0][k], prec); arb_addmul(dMc[k], h1, Ms[0][k], prec); }
                                else        { arb_submul(Mc[k], h1, Gs[0][k], prec); arb_submul(dMc[k], h1, Ms[0][k], prec); }
                                if (s2 > 0) { arb_addmul(Mc[k], h0, Gs[1][k], prec); arb_addmul(dMc[k], h0, Ms[1][k], prec); }
                                else        { arb_submul(Mc[k], h0, Gs[1][k], prec); arb_submul(dMc[k], h0, Ms[1][k], prec); }
                                if (s3 > 0) { arb_addmul(Mc[k], ha, Gs[2][k], prec); arb_addmul(dMc[k], ha, Ms[2][k], prec); }
                                else        { arb_submul(Mc[k], ha, Gs[2][k], prec); arb_submul(dMc[k], ha, Ms[2][k], prec); }
                            }
                            op_norm_5(nv, Mc, prec); arb_max(lin_ub, lin_ub, nv, prec);
                            op_norm_5(dv, dMc, prec); arb_max(dM_ub, dM_ub, dv, prec);
                        }
                    }
                }

                arb_abs(tmp, mu[0]); arb_mul(s_bnd, h1, tmp, prec);
                arb_abs(tmp, mu[1]); arb_addmul(s_bnd, h0, tmp, prec);
                arb_abs(tmp, mu[2]); arb_addmul(s_bnd, ha, tmp, prec);
                arb_mul(s_bnd, s_bnd, ell_v.v, prec);
                arb_exp(es, s_bnd, prec);

                arb_sub_ui(tmp, es, 1, prec);
                arb_sub(rem2, tmp, s_bnd, prec); arb_mul(rem2, rem2, r0v, prec);
                arb_addmul(rem2, tmp, dM_ub, prec);
                arb_exp(ed, delta, prec); arb_sub_ui(ed, ed, 1, prec); arb_sub(ed, ed, delta, prec);
                arb_mul(ed, ed, es, prec); arb_addmul(rem2, ed, Zrat, prec);

                arb_add(ub, lin_ub, rem2, prec);
                if (arb_le_strict(ub, target_v.v)) {
                    arb_max(t_max_ub[tid].v, t_max_ub[tid].v, ub, prec);
                    continue;
                }
                if (local_boxes > 800000) { fail_flag.store(1); break; }

                arf_t u1, u0, ua;
                arf_init(u1); arf_init(u0); arf_init(ua);
                arb_get_ubound_arf(u1, h1, prec);
                arb_get_ubound_arf(u0, h0, prec);
                arb_get_ubound_arf(ua, ha, prec);
                if (arf_cmp(u1, u0) >= 0 && arf_cmp(u1, ua) >= 0) {
                    stack.push_back(make_box(bx.r1a.v, r1m, bx.a0a.v, bx.a0b.v, bx.a1a.v, bx.a1b.v));
                    stack.push_back(make_box(r1m, bx.r1b.v, bx.a0a.v, bx.a0b.v, bx.a1a.v, bx.a1b.v));
                } else if (arf_cmp(u0, ua) >= 0) {
                    stack.push_back(make_box(bx.r1a.v, bx.r1b.v, bx.a0a.v, a0m, bx.a1a.v, bx.a1b.v));
                    stack.push_back(make_box(bx.r1a.v, bx.r1b.v, a0m, bx.a0b.v, bx.a1a.v, bx.a1b.v));
                } else {
                    stack.push_back(make_box(bx.r1a.v, bx.r1b.v, bx.a0a.v, bx.a0b.v, bx.a1a.v, a1m));
                    stack.push_back(make_box(bx.r1a.v, bx.r1b.v, bx.a0a.v, bx.a0b.v, a1m, bx.a1b.v));
                }
                arf_clear(u1); arf_clear(u0); arf_clear(ua);
            }
        }
        t_boxes[tid] = local_boxes;

        for (int k = 0; k < 5; ++k) {
            arb_clear(M0[k]); arb_clear(Mc[k]); arb_clear(dMc[k]);
            for (int ax = 0; ax < 3; ++ax) { arb_clear(Ms[ax][k]); arb_clear(Gs[ax][k]); }
        }
        for (int ax = 0; ax < 3; ++ax) arb_clear(mu[ax]);
        arb_clear(Zrat); arb_clear(tmp);
        arb_clear(r1m); arb_clear(a0m); arb_clear(a1m); arb_clear(h1); arb_clear(h0); arb_clear(ha);
        arb_clear(delta); arb_clear(r0v); arb_clear(lin_ub); arb_clear(dM_ub); arb_clear(nv); arb_clear(dv);
        arb_clear(s_bnd); arb_clear(es); arb_clear(ed); arb_clear(rem2); arb_clear(ub);
        arb_clear(a0_min); arb_clear(a0_max); arb_clear(abs_a0a); arb_clear(abs_a0b); arb_clear(lhs_p); arb_clear(rhs_p);
    };

    std::vector<std::thread> threads;
    for (int tid = 0; tid < nthreads; ++tid) threads.emplace_back(worker, tid);
    for (auto& th : threads) th.join();
    if (fail_flag.load()) { fprintf(stderr, "Worker exceeded box limit!\n"); return 4; }

    long long total_boxes = 0;
    arb_t max_ub, max_R0; arb_init(max_ub); arb_init(max_R0);
    arb_zero(max_ub); arb_zero(max_R0);
    for (int tid = 0; tid < nthreads; ++tid) {
        total_boxes += t_boxes[tid];
        arb_max(max_ub, max_ub, t_max_ub[tid].v, prec);
        arb_max(max_R0, max_R0, t_max_R0[tid].v, prec);
    }

    arb_t scaled; arb_init(scaled);
    arb_mul_ui(scaled, max_ub, 1000000UL, prec);
    arf_t su; arf_init(su);
    arb_get_ubound_arf(su, scaled, prec);
    fmpz_t ceil_int; fmpz_init(ceil_int);
    arf_get_fmpz(ceil_int, su, ARF_RND_CEIL);
    slong ceil_e6 = fmpz_get_si(ceil_int);

    if (!arb_le_strict(max_ub, target_v.v)) { fprintf(stderr, "Final check failed!\n"); return 5; }
    printf("CERTIFIED boxes=%lld ub_e6=%ld max_R0=%.6f\n", total_boxes, ceil_e6, arf_get_d(arb_midref(max_R0), ARF_RND_UP));

    fmpz_clear(ceil_int); arf_clear(su); arb_clear(scaled);
    arb_clear(max_ub); arb_clear(max_R0);
    return 0;
}
