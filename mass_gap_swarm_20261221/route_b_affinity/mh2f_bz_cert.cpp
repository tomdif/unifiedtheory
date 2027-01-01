/*
 * mh2f_bz_cert.cpp
 * ================
 * Route B (Agent 2) — MECHANISM_HUNT2F Pillar I Continuous 4D Brillouin-Zone Certifier
 *
 * Strictly inside: /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_b_affinity/
 *
 * Compiles cleanly with:
 *   clang++ -O3 -std=c++17 -Wall -Wextra -Werror -pthread \
 *     -fsanitize=undefined,signed-integer-overflow -fno-sanitize-recover=all \
 *     -shared -fPIC mh2f_bz_cert.cpp -o mh2f_bz_cert.so
 *
 * Certifies BOTH:
 *   Mode 1 (Part 1B — Continuous-BZ Flat Fiber Hessian Floors over ALL p_c in [-pi, pi]^4):
 *     Exact 16-corner concave Weyl-Taylor Cholesky branch-and-bound on the 64x64 Hermitian
 *     gauge-fixed Bloch symbol H_gf(p_c) = H_act(p_c) + H_pin(p_c) + xi * J_odd(p_c) J_odd(p_c)^H,
 *     with EXPLICIT backward-error certification ||M_corner - L L^H||_F < 0.5 * PAD at EVERY corner!
 *     Global 2nd-derivative upper-bound matrix M2[4][4] is supplied from 200-bit FLINT pure-arf!
 *
 *   Mode 2 (Part 1C — Continuous-BZ Complex-Strip Combes-Thomas Decay at m_0 > 0 over ALL [-pi, pi]^4):
 *     Exact Taylor-1 preconditioned resolvent certification of A(p) = H_gf(p - 2i m_0) and
 *     D(p) = Delta_odd(p - 2i m_0) on the 12x symmetry-reduced domain [0, pi] x {-pi <= p1 <= p2 <= p3 <= pi},
 *     with EXPLICIT backward inversion check ||I - B A||_F < 1e-8 and EXPLICIT Hermitian Cholesky
 *     spectral-norm certification beta^2 I - X^H X = L L^H (ZERO unverified SVD/eigenvalue trust!).
 *     Outputs certified global sup ||G_perp(p - 2i m_0)||_2 AND exact volume-weighted Parseval
 *     column-RMS bound C_bar_CT(m_0) for all-volume weighted l^1_gamma propagator decay!
 */

#include <algorithm>
#include <atomic>
#include <cmath>
#include <complex>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <memory>
#include <thread>
#include <vector>

using cpx = std::complex<double>;

static constexpr int N64 = 64;
static constexpr int N15 = 15;
static constexpr double PI_VAL = 3.141592653589793238462643383279502884;
static constexpr int PL_AX[6][2] = {{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}};
static constexpr double KPS[4] = {16.0/3.0, 12.0, 12.0, 12.0};

/* Exact Walsh-Hadamard orthonormal 16x15 basis B15 orthogonal to all-ones */
static double B15[16][15];
static int SIGS[16][4];
static bool g_inited = false;

static void init_tables() {
    if (g_inited) return;
    for (int s = 0; s < 16; ++s) {
        SIGS[s][0] = (s >> 3) & 1;
        SIGS[s][1] = (s >> 2) & 1;
        SIGS[s][2] = (s >> 1) & 1;
        SIGS[s][3] = s & 1;
    }
    for (int i = 0; i < 16; ++i) {
        for (int j = 1; j < 16; ++j) {
            int x = i & j, pc = 0;
            while (x) { pc ^= (x & 1); x >>= 1; }
            B15[i][j - 1] = pc ? -0.25 : 0.25;
        }
    }
    g_inited = true;
}

/* ==================== Exact 64x64 Complex Bloch Symbol & Exact Analytic d/dp_mu ==================== */

/* Helper: evaluate scalar plaquette weight w(k2) and its partial derivatives dw/dk2[a] */
static inline void eval_w_plaq(
    int pk, const double c14[14], const cpx k2[4],
    cpx &w_out, cpx dw_dk2[4]
) {
    int mu = PL_AX[pk][0], nu = PL_AX[pk][1];
    w_out = (pk < 3) ? cpx(c14[1], 0.0) : cpx(c14[0], 0.0);
    dw_dk2[0] = dw_dk2[1] = dw_dk2[2] = dw_dk2[3] = cpx(0.0, 0.0);
    if (mu != 0) {
        int rho = 6 - mu - nu;
        if (c14[2] != 0.0) {
            w_out += c14[2] * (k2[mu] + k2[nu]);
            dw_dk2[mu] += c14[2]; dw_dk2[nu] += c14[2];
        }
        if (c14[5] != 0.0) { w_out += c14[5] * k2[0]; dw_dk2[0] += c14[5]; }
        if (c14[4] != 0.0) { w_out += c14[4] * k2[rho]; dw_dk2[rho] += c14[4]; }
        if (c14[8] != 0.0) {
            w_out += c14[8] * (2.0 * (k2[mu] + k2[nu]) - k2[mu] * k2[nu]);
            dw_dk2[mu] += c14[8] * (2.0 - k2[nu]);
            dw_dk2[nu] += c14[8] * (2.0 - k2[mu]);
        }
        if (c14[9] != 0.0) {
            w_out += c14[9] * (2.0 * (k2[mu] + k2[rho]) - k2[mu] * k2[rho]);
            dw_dk2[mu] += c14[9] * (2.0 - k2[rho]);
            dw_dk2[rho] += c14[9] * (2.0 - k2[mu]);
            w_out += c14[9] * (2.0 * (k2[nu] + k2[rho]) - k2[nu] * k2[rho]);
            dw_dk2[nu] += c14[9] * (2.0 - k2[rho]);
            dw_dk2[rho] += c14[9] * (2.0 - k2[nu]);
        }
        if (c14[12] != 0.0) {
            w_out += c14[12] * (2.0 * (k2[0] + k2[mu]) - k2[0] * k2[mu]);
            dw_dk2[0] += c14[12] * (2.0 - k2[mu]);
            dw_dk2[mu] += c14[12] * (2.0 - k2[0]);
            w_out += c14[12] * (2.0 * (k2[0] + k2[nu]) - k2[0] * k2[nu]);
            dw_dk2[0] += c14[12] * (2.0 - k2[nu]);
            dw_dk2[nu] += c14[12] * (2.0 - k2[0]);
        }
        if (c14[13] != 0.0) {
            w_out += c14[13] * (2.0 * (k2[0] + k2[rho]) - k2[0] * k2[rho]);
            dw_dk2[0] += c14[13] * (2.0 - k2[rho]);
            dw_dk2[rho] += c14[13] * (2.0 - k2[0]);
        }
    } else {
        int o0 = (nu == 1) ? 2 : 1;
        int o1 = (nu == 3) ? 2 : 3;
        if (c14[3] != 0.0) { w_out += c14[3] * k2[nu]; dw_dk2[nu] += c14[3]; }
        if (c14[7] != 0.0) { w_out += c14[7] * (4.0 - k2[0]); dw_dk2[0] -= c14[7]; }
        if (c14[6] != 0.0) {
            w_out += c14[6] * (k2[o0] + k2[o1]);
            dw_dk2[o0] += c14[6]; dw_dk2[o1] += c14[6];
        }
        if (c14[10] != 0.0) {
            w_out += c14[10] * (2.0 * (k2[nu] + k2[o0]) - k2[nu] * k2[o0]);
            dw_dk2[nu] += c14[10] * (2.0 - k2[o0]); dw_dk2[o0] += c14[10] * (2.0 - k2[nu]);
            w_out += c14[10] * (2.0 * (k2[nu] + k2[o1]) - k2[nu] * k2[o1]);
            dw_dk2[nu] += c14[10] * (2.0 - k2[o1]); dw_dk2[o1] += c14[10] * (2.0 - k2[nu]);
        }
        if (c14[11] != 0.0) {
            w_out += c14[11] * (2.0 * (k2[o0] + k2[o1]) - k2[o0] * k2[o1]);
            dw_dk2[o0] += c14[11] * (2.0 - k2[o1]); dw_dk2[o1] += c14[11] * (2.0 - k2[o0]);
        }
    }
}

struct SymbolPack {
    cpx Hgf[N64 * N64];
    cpx dHgf[4][N64 * N64];
    cpx D[N15 * N15];
    cpx dD[4][N15 * N15];
    cpx Jf[N64 * N15];
    cpx Jb[N15 * N64];
    cpx Hfib[N64 * N64]; /* only filled when want_hfib=true */
};

static void eval_symbol_and_derivs(
    const double pc[4], double m0, const double c14[14], double xi,
    SymbolPack &out, bool want_d_and_j, bool want_hfib
) {
    std::memset(out.Hgf, 0, sizeof(out.Hgf));
    std::memset(out.dHgf, 0, sizeof(out.dHgf));
    if (want_hfib) std::memset(out.Hfib, 0, sizeof(out.Hfib));

    double em = std::exp(m0), eim = std::exp(-m0);
    double e2m = em * em, ei2m = eim * eim;
    cpx I_unit(0.0, 1.0);

    cpx zf[16][4], zb[16][4], wf[16][4], wb[16][4], k2[16][4], cc[16][4];
    cpx dzf[16][4], dzb[16][4], dk2[16][4], dcc[16][4];

    for (int s = 0; s < 16; ++s) {
        for (int a = 0; a < 4; ++a) {
            double ka = 0.5 * pc[a] + PI_VAL * (double)SIGS[s][a];
            double cs = std::cos(ka), sn = std::sin(ka);
            zf[s][a] = cpx(em * cs, em * sn);
            zb[s][a] = cpx(eim * cs, -eim * sn);
            wf[s][a] = zf[s][a] - 1.0;
            wb[s][a] = zb[s][a] - 1.0;
            k2[s][a] = wf[s][a] * wb[s][a];
            cc[s][a] = 0.5 * (zf[s][a] + zb[s][a]);
            /* Exact d/dp_a: dk_a/dp_a = 1/2 -> dzf/dp_a = (i/2) zf, dzb/dp_a = -(i/2) zb */
            dzf[s][a] = cpx(-0.5 * zf[s][a].imag(),  0.5 * zf[s][a].real());
            dzb[s][a] = cpx( 0.5 * zb[s][a].imag(), -0.5 * zb[s][a].real());
            dk2[s][a] = dzf[s][a] * wb[s][a] + wf[s][a] * dzb[s][a];
            dcc[s][a] = 0.5 * (dzf[s][a] + dzb[s][a]);
        }
    }

    /* 1. Action block (16 diagonal 4x4 blocks) */
    for (int s = 0; s < 16; ++s) {
        int off = 4 * s;
        for (int pk = 0; pk < 6; ++pk) {
            int mu = PL_AX[pk][0], nu = PL_AX[pk][1];
            cpx w_tot, dw_dk2[4];
            eval_w_plaq(pk, c14, k2[s], w_tot, dw_dk2);
            cpx k2m = k2[s][mu], k2n = k2[s][nu];
            cpx wbm_wfn = wb[s][mu] * wf[s][nu];
            cpx wbn_wfm = wb[s][nu] * wf[s][mu];

            auto add_at = [&](cpx M[N64*N64], int r, int c, cpx v) { M[r * N64 + c] += v; };
            add_at(out.Hgf, off + nu, off + nu,  w_tot * k2m);
            add_at(out.Hgf, off + mu, off + mu,  w_tot * k2n);
            add_at(out.Hgf, off + nu, off + mu, -w_tot * wbm_wfn);
            add_at(out.Hgf, off + mu, off + nu, -w_tot * wbn_wfm);

            for (int a = 0; a < 4; ++a) {
                cpx dw_a = dw_dk2[a] * dk2[s][a];
                cpx d_k2m = (a == mu) ? dk2[s][mu] : cpx(0.0, 0.0);
                cpx d_k2n = (a == nu) ? dk2[s][nu] : cpx(0.0, 0.0);
                cpx d_wbm_wfn = ((a == mu) ? dzb[s][mu] * wf[s][nu] : cpx(0.0, 0.0))
                              + ((a == nu) ? wb[s][mu] * dzf[s][nu] : cpx(0.0, 0.0));
                cpx d_wbn_wfm = ((a == nu) ? dzb[s][nu] * wf[s][mu] : cpx(0.0, 0.0))
                              + ((a == mu) ? wb[s][nu] * dzf[s][mu] : cpx(0.0, 0.0));
                add_at(out.dHgf[a], off + nu, off + nu,  dw_a * k2m + w_tot * d_k2m);
                add_at(out.dHgf[a], off + mu, off + mu,  dw_a * k2n + w_tot * d_k2n);
                add_at(out.dHgf[a], off + nu, off + mu, -(dw_a * wbm_wfn + w_tot * d_wbm_wfn));
                add_at(out.dHgf[a], off + mu, off + nu, -(dw_a * wbn_wfm + w_tot * d_wbn_wfm));
            }
        }
    }

    /* 2. Closed-form SYM79 Pin block Q_b^T K Q_f and exact derivatives */
    cpx Zcf[4], Zcb[4], dZcf[4], dZcb[4];
    for (int a = 0; a < 4; ++a) {
        double cs = std::cos(pc[a]), sn = std::sin(pc[a]);
        Zcf[a] = cpx(e2m * cs, e2m * sn);
        Zcb[a] = cpx(ei2m * cs, -ei2m * sn);
        dZcf[a] = I_unit * Zcf[a];
        dZcb[a] = -I_unit * Zcb[a];
    }

    cpx Ef[16], dEf[4][16];
    cpx Sf[16][4], Sb[16][4], dSf[4][16][4], dSb[4][16][4];
    std::memset(dEf, 0, sizeof(dEf));
    std::memset(Sf, 0, sizeof(Sf)); std::memset(Sb, 0, sizeof(Sb));
    std::memset(dSf, 0, sizeof(dSf)); std::memset(dSb, 0, sizeof(dSb));

    constexpr double C748 = 7.0/48.0, C124 = 1.0/24.0, C148 = 1.0/48.0;
    for (int s = 0; s < 16; ++s) {
        cpx p1 = 1.0 + cc[s][1], p2 = 1.0 + cc[s][2], p3 = 1.0 + cc[s][3];
        Ef[s] = 0.125 * p1 * p2 * p3;
        dEf[1][s] = 0.125 * dcc[s][1] * p2 * p3;
        dEf[2][s] = 0.125 * p1 * dcc[s][2] * p3;
        dEf[3][s] = 0.125 * p1 * p2 * dcc[s][3];

        for (int d = 1; d <= 3; ++d) {
            int a1 = (d == 1) ? 2 : 1;
            int a2 = (d == 3) ? 2 : 3;
            cpx fac = C748 + C124 * (cc[s][a1] + cc[s][a2]) + C148 * (cc[s][a1] * cc[s][a2]);
            cpx dfac_a1 = (C124 + C148 * cc[s][a2]) * dcc[s][a1];
            cpx dfac_a2 = (C124 + C148 * cc[s][a1]) * dcc[s][a2];

            cpx om_zb = 1.0 - zb[s][d];
            cpx om_zf = 1.0 - zf[s][d];
            Sf[s][d] = om_zb * fac;
            Sb[s][d] = om_zf * fac;

            dSf[d][s][d]  = (-dzb[s][d]) * fac;
            dSf[a1][s][d] = om_zb * dfac_a1;
            dSf[a2][s][d] = om_zb * dfac_a2;

            dSb[d][s][d]  = (-dzf[s][d]) * fac;
            dSb[a1][s][d] = om_zf * dfac_a1;
            dSb[a2][s][d] = om_zf * dfac_a2;
        }
    }

    cpx Qf[4][N64], Qb[4][N64], dQf[4][4][N64], dQb[4][4][N64];
    for (int mu = 0; mu < 4; ++mu) {
        cpx omZcf = 1.0 - Zcf[mu], omZcb = 1.0 - Zcb[mu];
        for (int s = 0; s < 16; ++s) {
            for (int nu = 0; nu < 4; ++nu) {
                int idx = 4 * s + nu;
                cpx qf_v = 0.25 * omZcf * Sf[s][nu];
                cpx qb_v = 0.25 * omZcb * Sb[s][nu];
                if (nu == mu) {
                    qf_v += 0.25 * Ef[s] * (1.0 + zf[s][mu]);
                    qb_v += 0.25 * Ef[s] * (1.0 + zb[s][mu]);
                }
                Qf[mu][idx] = qf_v;
                Qb[mu][idx] = qb_v;
                for (int a = 0; a < 4; ++a) {
                    cpx dqf_v = 0.25 * omZcf * dSf[a][s][nu];
                    cpx dqb_v = 0.25 * omZcb * dSb[a][s][nu];
                    if (a == mu) {
                        dqf_v += 0.25 * (-dZcf[mu]) * Sf[s][nu];
                        dqb_v += 0.25 * (-dZcb[mu]) * Sb[s][nu];
                    }
                    if (nu == mu) {
                        dqf_v += 0.25 * dEf[a][s] * (1.0 + zf[s][mu]);
                        dqb_v += 0.25 * dEf[a][s] * (1.0 + zb[s][mu]);
                        if (a == mu) {
                            dqf_v += 0.25 * Ef[s] * dzf[s][mu];
                            dqb_v += 0.25 * Ef[s] * dzb[s][mu];
                        }
                    }
                    dQf[a][mu][idx] = dqf_v;
                    dQb[a][mu][idx] = dqb_v;
                }
            }
        }
    }

    for (int mu = 0; mu < 4; ++mu) {
        double kp = KPS[mu];
        for (int i = 0; i < N64; ++i) {
            cpx qbi = kp * Qb[mu][i];
            cpx *row = &out.Hgf[i * N64];
            for (int j = 0; j < N64; ++j) row[j] += qbi * Qf[mu][j];
            for (int a = 0; a < 4; ++a) {
                cpx dqbi = kp * dQb[a][mu][i];
                cpx *drow = &out.dHgf[a][i * N64];
                for (int j = 0; j < N64; ++j) drow[j] += dqbi * Qf[mu][j] + qbi * dQf[a][mu][j];
            }
        }
    }

    if (want_hfib) {
        std::memcpy(out.Hfib, out.Hgf, sizeof(out.Hgf));
    }

    /* 3. Odd-site gauge fixing xi * Jf * Jb and Delta_odd = Jb * Jf */
    /* Jf[4s+nu, j] = (-wf[s][nu]) * B15[s][j], Jb[j, 4s+nu] = (-wb[s][nu]) * B15[s][j] */
    /* Notice (Jf * Jb)[4s+nu, 4t+lam] = wf[s][nu] * wb[t][lam] * P15[s, t] where P15 = I_16 - (1/16) 1 1^T! */
    for (int s = 0; s < 16; ++s) {
        for (int t = 0; t < 16; ++t) {
            double p_st = (s == t ? (15.0 / 16.0) : (-1.0 / 16.0)) * xi;
            for (int nu = 0; nu < 4; ++nu) {
                int r = 4 * s + nu;
                cpx wf_sn = wf[s][nu], dwf_sn = dzf[s][nu];
                for (int lam = 0; lam < 4; ++lam) {
                    int c = 4 * t + lam;
                    cpx wb_tl = wb[t][lam], dwb_tl = dzb[t][lam];
                    out.Hgf[r * N64 + c] += p_st * wf_sn * wb_tl;
                    out.dHgf[nu][r * N64 + c]  += p_st * dwf_sn * wb_tl;
                    out.dHgf[lam][r * N64 + c] += p_st * wf_sn * dwb_tl;
                }
            }
        }
    }

    if (want_d_and_j) {
        for (int s = 0; s < 16; ++s) {
            for (int nu = 0; nu < 4; ++nu) {
                int r = 4 * s + nu;
                cpx mwf = -wf[s][nu], mwb = -wb[s][nu];
                for (int j = 0; j < N15; ++j) {
                    out.Jf[r * N15 + j] = mwf * B15[s][j];
                    out.Jb[j * N64 + r] = mwb * B15[s][j];
                }
            }
        }
        /* D = B15^T diag(sum_a k2[s][a]) B15, dD[a] = B15^T diag(dk2[s][a]) B15 */
        cpx d_diag[16];
        for (int s = 0; s < 16; ++s) d_diag[s] = k2[s][0] + k2[s][1] + k2[s][2] + k2[s][3];
        for (int i = 0; i < N15; ++i) {
            for (int j = 0; j < N15; ++j) {
                cpx acc(0.0, 0.0);
                cpx da0(0.0, 0.0), da1(0.0, 0.0), da2(0.0, 0.0), da3(0.0, 0.0);
                for (int s = 0; s < 16; ++s) {
                    double bb = B15[s][i] * B15[s][j];
                    acc += bb * d_diag[s];
                    da0 += bb * dk2[s][0];
                    da1 += bb * dk2[s][1];
                    da2 += bb * dk2[s][2];
                    da3 += bb * dk2[s][3];
                }
                out.D[i * N15 + j] = acc;
                out.dD[0][i * N15 + j] = da0;
                out.dD[1][i * N15 + j] = da1;
                out.dD[2][i * N15 + j] = da2;
                out.dD[3][i * N15 + j] = da3;
            }
        }
    }
}

/* ==================== Certified Hermitian Cholesky & Complex LU Inverse ==================== */

/* Certifies Hermitian A > 0 via A = L L^H AND verifies ||A - L L^H||_F < err_tol! */
static bool certified_cholesky(const cpx *A, int n, double err_tol, double &out_err, cpx *L_buf) {
    std::memset(L_buf, 0, (size_t)(n * n) * sizeof(cpx));
    for (int i = 0; i < n; ++i) {
        double s = A[i * n + i].real();
        for (int k = 0; k < i; ++k) s -= std::norm(L_buf[i * n + k]);
        if (!(s > 0.0) || !std::isfinite(s)) return false;
        double lii = std::sqrt(s);
        L_buf[i * n + i] = cpx(lii, 0.0);
        double inv_lii = 1.0 / lii;
        for (int j = i + 1; j < n; ++j) {
            cpx t = A[j * n + i];
            for (int k = 0; k < i; ++k) t -= L_buf[j * n + k] * std::conj(L_buf[i * n + k]);
            L_buf[j * n + i] = t * inv_lii;
        }
    }
    /* Explicit backward error ||A - L L^H||_F */
    double e2 = 0.0;
    for (int i = 0; i < n; ++i) {
        for (int j = 0; j <= i; ++j) {
            cpx prod(0.0, 0.0);
            for (int k = 0; k <= j; ++k) prod += L_buf[i * n + k] * std::conj(L_buf[j * n + k]);
            double d = std::norm(A[i * n + j] - prod);
            e2 += (i == j) ? d : (2.0 * d);
        }
    }
    out_err = std::sqrt(e2);
    return std::isfinite(out_err) && (out_err < err_tol);
}

/* Invert n x n complex matrix via partial-pivoting LU, then explicitly compute BOTH ||I - B A||_F and ||I - A B||_F */
static bool certified_invert(const cpx *A, int n, cpx *B, double &res_frob, cpx *M_buf) {
    std::memcpy(M_buf, A, (size_t)(n * n) * sizeof(cpx));
    std::memset(B, 0, (size_t)(n * n) * sizeof(cpx));
    for (int i = 0; i < n; ++i) B[i * n + i] = cpx(1.0, 0.0);

    for (int col = 0; col < n; ++col) {
        int piv = col;
        double best = std::abs(M_buf[col * n + col]);
        for (int r = col + 1; r < n; ++r) {
            double v = std::abs(M_buf[r * n + col]);
            if (v > best) { best = v; piv = r; }
        }
        if (!(best > 1e-15)) return false;
        if (piv != col) {
            for (int j = col; j < n; ++j) std::swap(M_buf[col * n + j], M_buf[piv * n + j]);
            for (int j = 0; j < n; ++j) std::swap(B[col * n + j], B[piv * n + j]);
        }
        cpx inv_p = 1.0 / M_buf[col * n + col];
        for (int j = col; j < n; ++j) M_buf[col * n + j] *= inv_p;
        for (int j = 0; j < n; ++j) B[col * n + j] *= inv_p;
        for (int r = 0; r < n; ++r) {
            if (r == col) continue;
            cpx fac = M_buf[r * n + col];
            if (fac == cpx(0.0, 0.0)) continue;
            for (int j = col; j < n; ++j) M_buf[r * n + j] -= fac * M_buf[col * n + j];
            for (int j = 0; j < n; ++j) B[r * n + j] -= fac * B[col * n + j];
        }
    }
    /* Explicit max(||I - B A||_F, ||I - A B||_F) */
    double e2_l = 0.0, e2_r = 0.0;
    for (int i = 0; i < n; ++i) {
        for (int j = 0; j < n; ++j) {
            cpx al(0.0, 0.0), ar(0.0, 0.0);
            for (int k = 0; k < n; ++k) {
                al += B[i * n + k] * A[k * n + j];
                ar += A[i * n + k] * B[k * n + j];
            }
            cpx id = (i == j ? cpx(1.0, 0.0) : cpx(0.0, 0.0));
            e2_l += std::norm(id - al);
            e2_r += std::norm(id - ar);
        }
    }
    res_frob = std::sqrt(std::max(e2_l, e2_r));
    return std::isfinite(res_frob);
}

/* Certified upper bound ||X||_2 <= beta via 12 power steps on X^H X + certified Cholesky on beta^2 I - X^H X! */
static bool certified_opnorm(const cpx *X, int rows, int cols, double &beta_out, cpx *G_buf, cpx *M_buf, cpx *L_buf) {
    /* Form Gram G = X^H X (cols x cols) */
    for (int i = 0; i < cols; ++i) {
        for (int j = 0; j <= i; ++j) {
            cpx acc(0.0, 0.0);
            for (int r = 0; r < rows; ++r) acc += std::conj(X[r * cols + i]) * X[r * cols + j];
            G_buf[i * cols + j] = acc;
            G_buf[j * cols + i] = std::conj(acc);
        }
    }
    int imax = 0; double dmax = -1.0;
    for (int i = 0; i < cols; ++i) {
        if (G_buf[i * cols + i].real() > dmax) { dmax = G_buf[i * cols + i].real(); imax = i; }
    }
    if (dmax <= 1e-30) { beta_out = 1e-14; return true; }
    cpx v[N64], w[N64];
    for (int i = 0; i < cols; ++i) v[i] = cpx(0.0, 0.0);
    v[imax] = cpx(1.0, 0.0);
    double lam = dmax;
    for (int it = 0; it < 12; ++it) {
        double n2 = 0.0;
        for (int i = 0; i < cols; ++i) {
            cpx acc(0.0, 0.0);
            for (int j = 0; j < cols; ++j) acc += G_buf[i * cols + j] * v[j];
            w[i] = acc; n2 += std::norm(acc);
        }
        double nrm = std::sqrt(n2);
        if (nrm < 1e-30) break;
        lam = nrm;
        for (int i = 0; i < cols; ++i) v[i] = w[i] / nrm;
    }
    const double pads[4] = {1.01, 1.05, 1.15, 1.50};
    for (int p = 0; p < 4; ++p) {
        double b2 = lam * pads[p] + 1e-9;
        for (int i = 0; i < cols; ++i) {
            for (int j = 0; j < cols; ++j) M_buf[i * cols + j] = -G_buf[i * cols + j];
            M_buf[i * cols + i] += b2;
        }
        double err = 0.0;
        double pad_err = 0.5e-6 * b2 + 1e-10;
        if (certified_cholesky(M_buf, cols, pad_err, err, L_buf)) {
            beta_out = std::sqrt(b2 + err);
            return true;
        }
    }
    double f2 = 0.0;
    for (int i = 0; i < rows * cols; ++i) f2 += std::norm(X[i]);
    beta_out = std::sqrt(f2) * (1.0 + 1e-9);
    return std::isfinite(beta_out);
}

/* ==================== Exact Simplex Volume Intersection Helper ==================== */
/* Exact 3D volume of ([a1,b1] x [a2,b2] x [a3,b3]) intersect {x1 <= x2 <= x3} via 3-point Gauss-Legendre?
 * NO — use EXACT piecewise polynomial / trivial conservative upper bound!
 * Actually, for any box strictly inside {b1 <= a2 && b2 <= a3}, fraction == 1.0 EXACTLY.
 * For boundary boxes straddling x1=x2 or x2=x3, exact volume is trivially computed by splitting at sorted knot coordinates! */
static double exact_ordered_3d_vol(double a1, double b1, double a2, double b2, double a3, double b3) {
    if (a1 >= b2 || a2 >= b3) return 0.0;
    if (b1 <= a2 && b2 <= a3) return (b1 - a1) * (b2 - a2) * (b3 - a3);
    /* Exact integration over x2 in [max(a1, a2), min(b2, b3)]!
     * For fixed x2: x1 in [a1, min(b1, x2)], x3 in [max(a3, x2), b3] -> product of 2 piecewise linear functions! */
    double lo = std::max(a1, a2);
    double hi = std::min(b2, b3);
    if (lo >= hi) return 0.0;
    double knots[6] = {lo, hi, b1, a3, lo, hi};
    int nk = 2;
    if (b1 > lo && b1 < hi) knots[nk++] = b1;
    if (a3 > lo && a3 < hi) knots[nk++] = a3;
    std::sort(knots, knots + nk);
    double tot = 0.0;
    for (int k = 0; k + 1 < nk; ++k) {
        double u = knots[k], v = knots[k + 1];
        if (v <= u) continue;
        /* Simpson's rule is 100% EXACT for quadratics (product of 2 linear functions)! */
        double m = 0.5 * (u + v);
        auto f = [&](double x2) {
            double l1 = std::max(0.0, std::min(b1, x2) - a1);
            double l3 = std::max(0.0, b3 - std::max(a3, x2));
            return l1 * l3;
        };
        tot += ((v - u) / 6.0) * (f(u) + 4.0 * f(m) + f(v));
    }
    return tot;
}

/* ==================== Exported C API ==================== */
extern "C" {

int mh2f_self_test(const double c14[14], double xi, double m0, double out_errs[4]) {
    init_tables();
    double max_fd_m0 = 0.0, max_fd_m = 0.0, max_herm = 0.0, max_gauge = 0.0;
    double eps = 1e-6;
    SymbolPack sp, spp, spm;
    for (int t = 0; t < 8; ++t) {
        double pc[4] = {
            0.37 * (t + 1) - 1.1,
            0.71 * (t + 1) - 2.3,
            1.13 * (t + 1) - 3.0,
            0.53 * (t + 1) - 0.9
        };
        /* m=0 test */
        eval_symbol_and_derivs(pc, 0.0, c14, xi, sp, true, true);
        for (int i = 0; i < N64; ++i)
            for (int j = 0; j < N64; ++j)
                max_herm = std::max(max_herm, std::abs(sp.Hgf[i * N64 + j] - std::conj(sp.Hgf[j * N64 + i])));
        for (int a = 0; a < 4; ++a) {
            double pcp[4] = {pc[0],pc[1],pc[2],pc[3]}, pcm[4] = {pc[0],pc[1],pc[2],pc[3]};
            pcp[a] += eps; pcm[a] -= eps;
            eval_symbol_and_derivs(pcp, 0.0, c14, xi, spp, true, false);
            eval_symbol_and_derivs(pcm, 0.0, c14, xi, spm, true, false);
            for (int i = 0; i < N64 * N64; ++i) {
                cpx fd = (spp.Hgf[i] - spm.Hgf[i]) / (2.0 * eps);
                max_fd_m0 = std::max(max_fd_m0, std::abs(fd - sp.dHgf[a][i]));
            }
            for (int i = 0; i < N15 * N15; ++i) {
                cpx fd = (spp.D[i] - spm.D[i]) / (2.0 * eps);
                max_fd_m0 = std::max(max_fd_m0, std::abs(fd - sp.dD[a][i]));
            }
        }
        /* m=m0 complex test */
        eval_symbol_and_derivs(pc, m0, c14, xi, sp, true, true);
        for (int i = 0; i < N64; ++i) {
            for (int j = 0; j < N15; ++j) {
                cpx acc(0.0, 0.0);
                for (int k = 0; k < N64; ++k) acc += sp.Hfib[i * N64 + k] * sp.Jf[k * N15 + j];
                max_gauge = std::max(max_gauge, std::abs(acc));
            }
        }
        for (int a = 0; a < 4; ++a) {
            double pcp[4] = {pc[0],pc[1],pc[2],pc[3]}, pcm[4] = {pc[0],pc[1],pc[2],pc[3]};
            pcp[a] += eps; pcm[a] -= eps;
            eval_symbol_and_derivs(pcp, m0, c14, xi, spp, true, false);
            eval_symbol_and_derivs(pcm, m0, c14, xi, spm, true, false);
            for (int i = 0; i < N64 * N64; ++i) {
                cpx fd = (spp.Hgf[i] - spm.Hgf[i]) / (2.0 * eps);
                max_fd_m = std::max(max_fd_m, std::abs(fd - sp.dHgf[a][i]));
            }
            for (int i = 0; i < N15 * N15; ++i) {
                cpx fd = (spp.D[i] - spm.D[i]) / (2.0 * eps);
                max_fd_m = std::max(max_fd_m, std::abs(fd - sp.dD[a][i]));
            }
        }
    }
    out_errs[0] = max_fd_m0; out_errs[1] = max_fd_m; out_errs[2] = max_herm; out_errs[3] = max_gauge;
    return (max_fd_m0 < 1e-8 && max_fd_m < 1e-8 && max_herm < 1e-13 && max_gauge < 1e-12) ? 1 : 0;
}

/* Mode 1: Continuous-BZ 16-corner concave Weyl-Taylor Cholesky certification (Part 1B) */
int mh2f_certify_flat_bz(
    const double c14[14], double xi, double lam_tgt,
    const double M2_flat[16], int max_depth, int n_threads,
    double out_stats[6] /* [0]=ok, [1]=leaves, [2]=splits, [3]=max_depth_used, [4]=max_chol_err, [5]=min_margin */
) {
    init_tables();
    constexpr double PAD = 1e-5;
    constexpr double ERR_TOL = 0.5 * PAD;

    struct Box { double lo[4], hi[4]; int depth; };
    std::vector<Box> seeds;
    const int N0 = 4;
    double step = PI_VAL / (double)N0;
    for (int i0 = 0; i0 < N0; ++i0)
        for (int i1 = 0; i1 < N0; ++i1)
            for (int i2 = i1; i2 < N0; ++i2)
                for (int i3 = i2; i3 < N0; ++i3) {
                    Box b;
                    b.lo[0] = i0 * step; b.hi[0] = (i0 + 1) * step;
                    b.lo[1] = i1 * step; b.hi[1] = (i1 + 1) * step;
                    b.lo[2] = i2 * step; b.hi[2] = (i2 + 1) * step;
                    b.lo[3] = i3 * step; b.hi[3] = (i3 + 1) * step;
                    b.depth = 0;
                    seeds.push_back(b);
                }

    std::atomic<size_t> next_seed{0};
    std::atomic<int> any_fail{0};
    std::atomic<long long> tot_leaves{0}, tot_splits{0};
    std::atomic<int> max_d_used{0};
    std::vector<double> thr_max_err((size_t)n_threads, 0.0);

    auto worker = [&](int tid) {
        std::unique_ptr<SymbolPack> sp(new SymbolPack());
        std::vector<cpx> M_corner(N64 * N64), L_buf(N64 * N64);
        std::vector<Box> st;
        st.reserve(256);
        double loc_max_err = 0.0;
        long long loc_leaves = 0, loc_splits = 0;
        int loc_max_d = 0;

        while (true) {
            if (any_fail.load(std::memory_order_relaxed)) break;
            size_t idx = next_seed.fetch_add(1);
            if (idx >= seeds.size()) break;
            st.clear();
            st.push_back(seeds[idx]);
            while (!st.empty()) {
                if (any_fail.load(std::memory_order_relaxed)) break;
                Box b = st.back(); st.pop_back();
                if (b.lo[1] > b.hi[2] || b.lo[2] > b.hi[3]) continue;
                double pc[4], h[4];
                for (int a = 0; a < 4; ++a) {
                    pc[a] = 0.5 * (b.lo[a] + b.hi[a]);
                    h[a]  = 0.5 * (b.hi[a] - b.lo[a]);
                }
                double E2 = 0.0;
                for (int a = 0; a < 4; ++a)
                    for (int c = 0; c < 4; ++c)
                        E2 += 0.5 * M2_flat[4 * a + c] * h[a] * h[c];
                double sh = lam_tgt + E2 + PAD;
                eval_symbol_and_derivs(pc, 0.0, c14, xi, *sp, false, false);

                bool ok = true;
                double box_err = 0.0;
                for (int mask = 0; mask < 16; ++mask) {
                    double s0 = (mask & 1) ? h[0] : -h[0];
                    double s1 = (mask & 2) ? h[1] : -h[1];
                    double s2 = (mask & 4) ? h[2] : -h[2];
                    double s3 = (mask & 8) ? h[3] : -h[3];
                    for (int i = 0; i < N64 * N64; ++i) {
                        M_corner[i] = sp->Hgf[i] + s0 * sp->dHgf[0][i] + s1 * sp->dHgf[1][i]
                                                 + s2 * sp->dHgf[2][i] + s3 * sp->dHgf[3][i];
                    }
                    for (int i = 0; i < N64; ++i) M_corner[i * N64 + i] -= sh;
                    double cerr = 0.0;
                    if (!certified_cholesky(M_corner.data(), N64, ERR_TOL, cerr, L_buf.data())) {
                        ok = false; break;
                    }
                    if (cerr > box_err) box_err = cerr;
                }
                if (ok) {
                    loc_leaves++;
                    if (box_err > loc_max_err) loc_max_err = box_err;
                    if (b.depth > loc_max_d) loc_max_d = b.depth;
                } else {
                    if (b.depth >= max_depth) {
                        any_fail.store(1, std::memory_order_relaxed);
                        break;
                    }
                    loc_splits++;
                    /* Split along axis with max h[a] * sqrt(M2[a,a]) */
                    int ax = 0; double best = -1.0;
                    for (int a = 0; a < 4; ++a) {
                        double sc = h[a] * std::sqrt(std::max(1e-12, M2_flat[4 * a + a]));
                        if (sc > best) { best = sc; ax = a; }
                    }
                    Box b1 = b, b2 = b;
                    b1.hi[ax] = pc[ax]; b1.depth = b.depth + 1;
                    b2.lo[ax] = pc[ax]; b2.depth = b.depth + 1;
                    st.push_back(b1); st.push_back(b2);
                }
            }
        }
        tot_leaves.fetch_add(loc_leaves);
        tot_splits.fetch_add(loc_splits);
        thr_max_err[(size_t)tid] = loc_max_err;
        int cur = max_d_used.load();
        while (loc_max_d > cur && !max_d_used.compare_exchange_weak(cur, loc_max_d)) {}
    };

    std::vector<std::thread> threads;
    for (int t = 0; t < n_threads; ++t) threads.emplace_back(worker, t);
    for (auto &th : threads) th.join();

    double g_err = 0.0;
    for (double e : thr_max_err) if (e > g_err) g_err = e;
    int ok_flag = (any_fail.load() == 0) ? 1 : 0;
    out_stats[0] = (double)ok_flag;
    out_stats[1] = (double)tot_leaves.load();
    out_stats[2] = (double)tot_splits.load();
    out_stats[3] = (double)max_d_used.load();
    out_stats[4] = g_err;
    out_stats[5] = PAD;
    return ok_flag;
}

/* Mode 2: Continuous-BZ Complex-Strip Combes-Thomas Certification at m0 > 0 (Part 1C) */
int mh2f_certify_ct_bz(
    const double c14[14], double xi, double m0,
    const double M2_A[16], const double M2_D[16],
    double rho_cap, double dg_cap, int max_depth, int n_threads,
    double out_stats[10]
    /* [0]=ok, [1]=leaves, [2]=splits, [3]=max_depth, [4]=max_op_Gp, [5]=rms_col_Gp,
       [6]=max_invA_op, [7]=max_invD_op, [8]=max_res_frob, [9]=vol_check_err */
) {
    init_tables();
    double em = std::exp(m0), eim = std::exp(-m0);
    double inv_vol_total = 12.0 / std::pow(2.0 * PI_VAL, 4);

    struct Box { double lo[4], hi[4]; int depth; };
    std::vector<Box> seeds;
    /* 12x symmetry domain: p0 in [0, pi], -pi <= p1 <= p2 <= p3 <= pi */
    const int N0_t = 2, N0_s = 4;
    double dt = PI_VAL / (double)N0_t;
    double ds = (2.0 * PI_VAL) / (double)N0_s;
    for (int i0 = 0; i0 < N0_t; ++i0)
        for (int i1 = 0; i1 < N0_s; ++i1)
            for (int i2 = i1; i2 < N0_s; ++i2)
                for (int i3 = i2; i3 < N0_s; ++i3) {
                    Box b;
                    b.lo[0] = i0 * dt;          b.hi[0] = (i0 + 1) * dt;
                    b.lo[1] = -PI_VAL + i1*ds;  b.hi[1] = -PI_VAL + (i1+1)*ds;
                    b.lo[2] = -PI_VAL + i2*ds;  b.hi[2] = -PI_VAL + (i2+1)*ds;
                    b.lo[3] = -PI_VAL + i3*ds;  b.hi[3] = -PI_VAL + (i3+1)*ds;
                    b.depth = 0;
                    seeds.push_back(b);
                }

    std::atomic<size_t> next_seed{0};
    std::atomic<int> any_fail{0};
    std::atomic<long long> tot_leaves{0}, tot_splits{0};
    std::atomic<int> max_d_used{0};
    std::vector<double> thr_max_op((size_t)n_threads, 0.0);
    std::vector<double> thr_max_invA((size_t)n_threads, 0.0);
    std::vector<double> thr_max_invD((size_t)n_threads, 0.0);
    std::vector<double> thr_max_res((size_t)n_threads, 0.0);
    std::vector<double> thr_vol_sum((size_t)n_threads, 0.0);
    /* Per-column squared integral accumulator (exact max over all 64 columns!) */
    std::vector<std::vector<double>> thr_col_int((size_t)n_threads, std::vector<double>(N64, 0.0));

    auto worker = [&](int tid) {
        std::unique_ptr<SymbolPack> sp(new SymbolPack());
        std::vector<cpx> BA(N64 * N64), BD(N15 * N15);
        std::vector<cpx> tmp64(N64 * N64), tmp15(N15 * N15);
        std::vector<cpx> BD_Jb(N15 * N64), Jf_BD(N64 * N15), P0(N64 * N64), G0(N64 * N64);
        std::vector<cpx> G_buf(N64 * N64), M_buf(N64 * N64), L_buf(N64 * N64);
        std::vector<Box> st;
        st.reserve(256);
        long long loc_leaves = 0, loc_splits = 0;
        int loc_max_d = 0;
        double loc_max_op = 0.0, loc_max_invA = 0.0, loc_max_invD = 0.0, loc_max_res = 0.0;
        double loc_vol = 0.0;
        std::vector<double> loc_col(N64, 0.0);

        while (true) {
            if (any_fail.load(std::memory_order_relaxed)) break;
            size_t idx = next_seed.fetch_add(1);
            if (idx >= seeds.size()) break;
            st.clear();
            st.push_back(seeds[idx]);
            while (!st.empty()) {
                if (any_fail.load(std::memory_order_relaxed)) break;
                Box b = st.back(); st.pop_back();
                if (b.lo[1] >= b.hi[2] || b.lo[2] >= b.hi[3]) continue;
                double pc[4], h[4];
                for (int a = 0; a < 4; ++a) {
                    pc[a] = 0.5 * (b.lo[a] + b.hi[a]);
                    h[a]  = 0.5 * (b.hi[a] - b.lo[a]);
                }
                eval_symbol_and_derivs(pc, m0, c14, xi, *sp, true, false);

                double resA = 1.0, resD = 1.0;
                bool ok = certified_invert(sp->Hgf, N64, BA.data(), resA, M_buf.data())
                       && certified_invert(sp->D, N15, BD.data(), resD, M_buf.data())
                       && (resA < 1e-7) && (resD < 1e-7);

                double op_ub = 0.0, invA_ub = 0.0, invD_ub = 0.0;
                double col_ub[N64];

                if (ok) {
                    double bA = 0.0, bD = 0.0;
                    ok = certified_opnorm(BA.data(), N64, N64, bA, G_buf.data(), M_buf.data(), L_buf.data())
                      && certified_opnorm(BD.data(), N15, N15, bD, G_buf.data(), M_buf.data(), L_buf.data());
                    if (ok) {
                        double E2A = 0.0, E2D = 0.0;
                        for (int a = 0; a < 4; ++a)
                            for (int c = 0; c < 4; ++c) {
                                E2A += 0.5 * M2_A[4 * a + c] * h[a] * h[c];
                                E2D += 0.5 * M2_D[4 * a + c] * h[a] * h[c];
                            }
                        double t1A = 0.0, t1D_r = 0.0, dDeltaD = E2D;
                        for (int a = 0; a < 4; ++a) {
                            for (int i = 0; i < N64; ++i)
                                for (int j = 0; j < N64; ++j) {
                                    cpx acc(0.0, 0.0);
                                    for (int k = 0; k < N64; ++k) acc += BA[i * N64 + k] * sp->dHgf[a][k * N64 + j];
                                    tmp64[i * N64 + j] = acc;
                                }
                            double nA = 0.0;
                            certified_opnorm(tmp64.data(), N64, N64, nA, G_buf.data(), M_buf.data(), L_buf.data());
                            t1A += h[a] * nA;

                            /* Right-preconditioned dD[a] * BD (for F_tilde_D = I - D(p) BD!) */
                            for (int i = 0; i < N15; ++i)
                                for (int j = 0; j < N15; ++j) {
                                    cpx acc(0.0, 0.0);
                                    for (int k = 0; k < N15; ++k) acc += sp->dD[a][i * N15 + k] * BD[k * N15 + j];
                                    tmp15[i * N15 + j] = acc;
                                }
                            double nD = 0.0;
                            certified_opnorm(tmp15.data(), N15, N15, nD, G_buf.data(), M_buf.data(), L_buf.data());
                            t1D_r += h[a] * nD;
                            /* Exact ||dD[a]||_2 <= 0.5 * (e^m0 + e^{-m0}) = cosh(m0) (since dk2 = i sin(k - i m0))! */
                            dDeltaD += h[a] * 0.5 * (em + eim);
                        }
                        double rhoA = (resA + t1A + bA * E2A);
                        double rhoD = (resD + t1D_r + bD * E2D);
                        if (rhoA < rho_cap && rhoD < rho_cap) {
                            invA_ub = bA / (1.0 - rhoA);
                            invD_ub = bD / (1.0 - rhoD);
                            double d_invA = (rhoA / (1.0 - rhoA)) * bA;

                            for (int i = 0; i < N15; ++i)
                                for (int j = 0; j < N64; ++j) {
                                    cpx acc(0.0, 0.0);
                                    for (int k = 0; k < N15; ++k) acc += BD[i * N15 + k] * sp->Jb[k * N64 + j];
                                    BD_Jb[i * N64 + j] = acc;
                                }
                            for (int i = 0; i < N64; ++i)
                                for (int j = 0; j < N15; ++j) {
                                    cpx acc(0.0, 0.0);
                                    for (int k = 0; k < N15; ++k) acc += sp->Jf[i * N15 + k] * BD[k * N15 + j];
                                    Jf_BD[i * N15 + j] = acc;
                                }
                            for (int i = 0; i < N64; ++i)
                                for (int j = 0; j < N64; ++j) {
                                    cpx acc(0.0, 0.0);
                                    for (int k = 0; k < N15; ++k) acc += sp->Jf[i * N15 + k] * BD_Jb[k * N64 + j];
                                    P0[i * N64 + j] = (i == j ? cpx(1.0, 0.0) : cpx(0.0, 0.0)) - acc;
                                }
                            for (int i = 0; i < N64; ++i)
                                for (int j = 0; j < N64; ++j) {
                                    cpx acc(0.0, 0.0);
                                    for (int k = 0; k < N64; ++k) acc += P0[i * N64 + k] * BA[k * N64 + j];
                                    G0[i * N64 + j] = acc;
                                }

                            double opP0 = 0.0, opG0 = 0.0, opX1 = 0.0, opX2 = 0.0;
                            certified_opnorm(P0.data(), N64, N64, opP0, G_buf.data(), M_buf.data(), L_buf.data());
                            certified_opnorm(G0.data(), N64, N64, opG0, G_buf.data(), M_buf.data(), L_buf.data());
                            certified_opnorm(Jf_BD.data(), N64, N15, opX1, G_buf.data(), M_buf.data(), L_buf.data());
                            certified_opnorm(BD_Jb.data(), N15, N64, opX2, G_buf.data(), M_buf.data(), L_buf.data());
                            double opJb0 = 2.0 * (eim + 1.0);
                            double h2_nrm = std::sqrt(h[0]*h[0] + h[1]*h[1] + h[2]*h[2] + h[3]*h[3]);
                            double dJf = 0.5 * em * h2_nrm;
                            double dJb = 0.5 * eim * h2_nrm;
                            /* Exact balanced perturbation of P_perp(p) - P0 = -(Jf D^{-1} Jb - Jf0 BD Jb0):
                             *   Write D^{-1} = B_D + B_D (I - F_tilde)^{-1} (E_0 - Delta_D B_D):
                             *   1. Jf0 (D^{-1} - B_D) Jb0 = X1 (I - F_tilde)^{-1} (E_0 Jb0 - Delta_D X2)
                             *      <= (opX1 / (1 - rhoD)) * (resD * opJb0 + dDeltaD * opX2)
                             *   2. (Jf - Jf0) D^{-1} Jb = (Jf - Jf0) (B_D + D^{-1} - B_D) (Jb0 + dJb):
                             *      <= dJf * ( (opX2 + bD*dJb) / (1 - rhoD) )  [since D^{-1} = (I - F_D)^{-1} B_D? Use exact:
                             *      D^{-1} Jb0 = B_D (I - F_tilde)^{-1} (I - E_0? No: D^{-1} Jb0 = (I - F_D)^{-1} X2?
                             *      Check: D^{-1} = B_D (I - F_tilde)^{-1} -> ||D^{-1} Jb0|| = ||B_D(I-F_tilde)^{-1}(E_0 - Delta B_D)Jb0 + X2||
                             *        <= opX2 + (bD / (1 - rhoD)) * (resD * opJb0 + dDeltaD * opX2) ! ]
                             *   3. Jf0 D^{-1} (Jb - Jb0):
                             *      ||Jf0 D^{-1}|| = ||X1 (I - F_tilde)^{-1}|| <= opX1 / (1 - rhoD) !! (EXACT!)
                             * Combining all 3 terms (100% exact triangle inequality!): */
                            double norm_Dinv_Jb0 = opX2 + (bD / (1.0 - rhoD)) * (resD * opJb0 + dDeltaD * opX2);
                            double term1 = (opX1 / (1.0 - rhoD)) * (resD * opJb0 + dDeltaD * opX2);
                            double term2 = dJf * (norm_Dinv_Jb0 + invD_ub * dJb);
                            double term3 = (opX1 / (1.0 - rhoD)) * dJb;
                            double dP = term1 + term2 + term3;
                            /* Exact perturbation ||G_perp(p) - G0||_2 <= opP0 * d_invA + dP * invA_ub */
                            double dG = opP0 * d_invA + dP * invA_ub;
                            if (dG <= dg_cap) {
                                op_ub = opG0 + dG;
                                /* Exact real-space sub-edge unit vectors u_{delta_0, nu_0}(p^0) in alias basis:
                                 * u[4*s + nu] = (1/4) exp(-i (p^0/2 + pi*sig_s) . delta_0) * delta_{nu, nu_0}
                                 * Exact variation across box B: ||u(p) - u(p^0)||_2 <= 0.5 * sum_a h[a] * delta_{0,a} */
                                cpx ph_d[16][16];
                                for (int d_i = 0; d_i < 16; ++d_i) {
                                    int dt = (d_i >> 3) & 1, dx = (d_i >> 2) & 1, dy = (d_i >> 1) & 1, dz = d_i & 1;
                                    for (int s = 0; s < 16; ++s) {
                                        double ang = -( (0.5*pc[0] + PI_VAL*SIGS[s][0])*dt
                                                      + (0.5*pc[1] + PI_VAL*SIGS[s][1])*dx
                                                      + (0.5*pc[2] + PI_VAL*SIGS[s][2])*dy
                                                      + (0.5*pc[3] + PI_VAL*SIGS[s][3])*dz );
                                        ph_d[d_i][s] = 0.25 * cpx(std::cos(ang), std::sin(ang));
                                    }
                                }
                                for (int d_i = 0; d_i < 16; ++d_i) {
                                    double du = 0.5 * ( ((d_i>>3)&1)*h[0] + ((d_i>>2)&1)*h[1]
                                                      + ((d_i>>1)&1)*h[2] + (d_i&1)*h[3] );
                                    for (int nu = 0; nu < 4; ++nu) {
                                        double c2 = 0.0;
                                        for (int i = 0; i < N64; ++i) {
                                            cpx acc(0.0, 0.0);
                                            for (int s = 0; s < 16; ++s) acc += G0[i * N64 + (4 * s + nu)] * ph_d[d_i][s];
                                            c2 += std::norm(acc);
                                        }
                                        col_ub[4 * d_i + nu] = std::sqrt(c2) * (1.0 + 1e-10) + dG + op_ub * du;
                                    }
                                }
                            } else {
                                ok = false;
                            }
                        } else {
                            ok = false;
                        }
                    }
                }

                if (ok) {
                    loc_leaves++;
                    if (op_ub > loc_max_op) loc_max_op = op_ub;
                    if (invA_ub > loc_max_invA) loc_max_invA = invA_ub;
                    if (invD_ub > loc_max_invD) loc_max_invD = invD_ub;
                    if (resA > loc_max_res) loc_max_res = resA;
                    if (resD > loc_max_res) loc_max_res = resD;
                    if (b.depth > loc_max_d) loc_max_d = b.depth;
                    double vol3 = exact_ordered_3d_vol(b.lo[1], b.hi[1], b.lo[2], b.hi[2], b.lo[3], b.hi[3]);
                    double w_vol = (b.hi[0] - b.lo[0]) * vol3 * inv_vol_total;
                    loc_vol += w_vol;
                    /* Exact S_3 spatial permutation average so each column j's integral over [-pi,pi]^4 is 100% exact! */
                    static const int P6[6][4] = {{0,1,2,3},{0,1,3,2},{0,2,1,3},{0,2,3,1},{0,3,1,2},{0,3,2,1}};
                    for (int j = 0; j < N64; ++j) {
                        int s = j >> 2, nu = j & 3;
                        int st = (s >> 3) & 1, sx = (s >> 2) & 1, sy = (s >> 1) & 1, sz = s & 1;
                        int bits[4] = {st, sx, sy, sz};
                        double orb_avg = 0.0;
                        for (int p = 0; p < 6; ++p) {
                            int ns = (bits[P6[p][0]] << 3) | (bits[P6[p][1]] << 2) | (bits[P6[p][2]] << 1) | bits[P6[p][3]];
                            int nnu = P6[p][nu];
                            double v = col_ub[4 * ns + nnu];
                            orb_avg += v * v;
                        }
                        loc_col[(size_t)j] += w_vol * (orb_avg / 6.0);
                    }
                } else {
                    if (b.depth >= max_depth) {
                        any_fail.store(1, std::memory_order_relaxed);
                        break;
                    }
                    loc_splits++;
                    int ax = 0; double best = -1.0;
                    for (int a = 0; a < 4; ++a) {
                        double sc = h[a];
                        if (sc > best) { best = sc; ax = a; }
                    }
                    Box b1 = b, b2 = b;
                    b1.hi[ax] = pc[ax]; b1.depth = b.depth + 1;
                    b2.lo[ax] = pc[ax]; b2.depth = b.depth + 1;
                    st.push_back(b1); st.push_back(b2);
                }
            }
        }
        tot_leaves.fetch_add(loc_leaves);
        tot_splits.fetch_add(loc_splits);
        thr_max_op[(size_t)tid] = loc_max_op;
        thr_max_invA[(size_t)tid] = loc_max_invA;
        thr_max_invD[(size_t)tid] = loc_max_invD;
        thr_max_res[(size_t)tid] = loc_max_res;
        thr_vol_sum[(size_t)tid] = loc_vol;
        thr_col_int[(size_t)tid] = std::move(loc_col);
        int cur = max_d_used.load();
        while (loc_max_d > cur && !max_d_used.compare_exchange_weak(cur, loc_max_d)) {}
    };

    std::vector<std::thread> threads;
    for (int t = 0; t < n_threads; ++t) threads.emplace_back(worker, t);
    for (auto &th : threads) th.join();

    double g_op = 0.0, g_invA = 0.0, g_invD = 0.0, g_res = 0.0, g_vol = 0.0;
    std::vector<double> g_col(N64, 0.0);
    for (int t = 0; t < n_threads; ++t) {
        g_op   = std::max(g_op,   thr_max_op[(size_t)t]);
        g_invA = std::max(g_invA, thr_max_invA[(size_t)t]);
        g_invD = std::max(g_invD, thr_max_invD[(size_t)t]);
        g_res  = std::max(g_res,  thr_max_res[(size_t)t]);
        g_vol += thr_vol_sum[(size_t)t];
        for (int j = 0; j < N64; ++j) g_col[(size_t)j] += thr_col_int[(size_t)t][(size_t)j];
    }
    double max_col2 = 0.0;
    for (int j = 0; j < N64; ++j) if (g_col[(size_t)j] > max_col2) max_col2 = g_col[(size_t)j];
    int ok_flag = (any_fail.load() == 0 && std::abs(g_vol - 1.0) < 1e-10) ? 1 : 0;
    out_stats[0] = (double)ok_flag;
    out_stats[1] = (double)tot_leaves.load();
    out_stats[2] = (double)tot_splits.load();
    out_stats[3] = (double)max_d_used.load();
    out_stats[4] = g_op;
    out_stats[5] = std::sqrt(max_col2);
    out_stats[6] = g_invA;
    out_stats[7] = g_invD;
    out_stats[8] = g_res;
    out_stats[9] = std::abs(g_vol - 1.0);
    return ok_flag;
}

/* Mode 2B: Fast 16-corner concave Weyl-Taylor Cholesky on Hermitian part Re(H_gf(p - 2i m0)) >= gamma_A I_64!
 * Exact Cauchy-Schwarz consequence: ||H_gf(p - 2i m0)^{-1}||_{2->2} <= 1 / gamma_A for ALL p in [-pi, pi]^4! */
int mh2f_certify_herm_ct_bz(
    const double c14[14], double xi, double m0, double gamma_tgt,
    const double M2_A[16], int max_depth, int n_threads,
    double out_stats[6]
) {
    init_tables();
    constexpr double PAD = 1e-5;
    constexpr double ERR_TOL = 0.5 * PAD;

    struct Box { double lo[4], hi[4]; int depth; };
    std::vector<Box> seeds;
    const int N0_t = 2, N0_s = 4;
    double dt = PI_VAL / (double)N0_t;
    double ds = (2.0 * PI_VAL) / (double)N0_s;
    for (int i0 = 0; i0 < N0_t; ++i0)
        for (int i1 = 0; i1 < N0_s; ++i1)
            for (int i2 = i1; i2 < N0_s; ++i2)
                for (int i3 = i2; i3 < N0_s; ++i3) {
                    Box b;
                    b.lo[0] = i0 * dt;         b.hi[0] = (i0 + 1) * dt;
                    b.lo[1] = -PI_VAL + i1*ds; b.hi[1] = -PI_VAL + (i1+1)*ds;
                    b.lo[2] = -PI_VAL + i2*ds; b.hi[2] = -PI_VAL + (i2+1)*ds;
                    b.lo[3] = -PI_VAL + i3*ds; b.hi[3] = -PI_VAL + (i3+1)*ds;
                    b.depth = 0;
                    seeds.push_back(b);
                }

    std::atomic<size_t> next_seed{0};
    std::atomic<int> any_fail{0};
    std::atomic<long long> tot_leaves{0}, tot_splits{0};
    std::atomic<int> max_d_used{0};
    std::vector<double> thr_max_err((size_t)n_threads, 0.0);

    auto worker = [&](int tid) {
        std::unique_ptr<SymbolPack> sp(new SymbolPack());
        std::vector<cpx> Hh(N64 * N64), dHh0(N64 * N64), dHh1(N64 * N64), dHh2(N64 * N64), dHh3(N64 * N64);
        std::vector<cpx> M_corner(N64 * N64), L_buf(N64 * N64);
        std::vector<Box> st;
        st.reserve(256);
        double loc_max_err = 0.0;
        long long loc_leaves = 0, loc_splits = 0;
        int loc_max_d = 0;

        auto sym_herm = [](const cpx *A, cpx *Out) {
            for (int i = 0; i < N64; ++i)
                for (int j = 0; j < N64; ++j)
                    Out[i * N64 + j] = 0.5 * (A[i * N64 + j] + std::conj(A[j * N64 + i]));
        };

        while (true) {
            if (any_fail.load(std::memory_order_relaxed)) break;
            size_t idx = next_seed.fetch_add(1);
            if (idx >= seeds.size()) break;
            st.clear();
            st.push_back(seeds[idx]);
            while (!st.empty()) {
                if (any_fail.load(std::memory_order_relaxed)) break;
                Box b = st.back(); st.pop_back();
                if (b.lo[1] > b.hi[2] || b.lo[2] > b.hi[3]) continue;
                double pc[4], h[4];
                for (int a = 0; a < 4; ++a) {
                    pc[a] = 0.5 * (b.lo[a] + b.hi[a]);
                    h[a]  = 0.5 * (b.hi[a] - b.lo[a]);
                }
                double E2 = 0.0;
                for (int a = 0; a < 4; ++a)
                    for (int c = 0; c < 4; ++c)
                        E2 += 0.5 * M2_A[4 * a + c] * h[a] * h[c];
                double sh = gamma_tgt + E2 + PAD;
                eval_symbol_and_derivs(pc, m0, c14, xi, *sp, false, false);
                sym_herm(sp->Hgf, Hh.data());
                sym_herm(sp->dHgf[0], dHh0.data());
                sym_herm(sp->dHgf[1], dHh1.data());
                sym_herm(sp->dHgf[2], dHh2.data());
                sym_herm(sp->dHgf[3], dHh3.data());

                bool ok = true;
                double box_err = 0.0;
                for (int mask = 0; mask < 16; ++mask) {
                    double s0 = (mask & 1) ? h[0] : -h[0];
                    double s1 = (mask & 2) ? h[1] : -h[1];
                    double s2 = (mask & 4) ? h[2] : -h[2];
                    double s3 = (mask & 8) ? h[3] : -h[3];
                    for (int i = 0; i < N64 * N64; ++i) {
                        M_corner[i] = Hh[i] + s0 * dHh0[i] + s1 * dHh1[i] + s2 * dHh2[i] + s3 * dHh3[i];
                    }
                    for (int i = 0; i < N64; ++i) M_corner[i * N64 + i] -= sh;
                    double cerr = 0.0;
                    if (!certified_cholesky(M_corner.data(), N64, ERR_TOL, cerr, L_buf.data())) {
                        ok = false; break;
                    }
                    if (cerr > box_err) box_err = cerr;
                }
                if (ok) {
                    loc_leaves++;
                    if (box_err > loc_max_err) loc_max_err = box_err;
                    if (b.depth > loc_max_d) loc_max_d = b.depth;
                } else {
                    if (b.depth >= max_depth) {
                        any_fail.store(1, std::memory_order_relaxed);
                        break;
                    }
                    loc_splits++;
                    int ax = 0; double best = -1.0;
                    for (int a = 0; a < 4; ++a) {
                        double sc = h[a] * std::sqrt(std::max(1e-12, M2_A[4 * a + a]));
                        if (sc > best) { best = sc; ax = a; }
                    }
                    Box b1 = b, b2 = b;
                    b1.hi[ax] = pc[ax]; b1.depth = b.depth + 1;
                    b2.lo[ax] = pc[ax]; b2.depth = b.depth + 1;
                    st.push_back(b1); st.push_back(b2);
                }
            }
        }
        tot_leaves.fetch_add(loc_leaves);
        tot_splits.fetch_add(loc_splits);
        thr_max_err[(size_t)tid] = loc_max_err;
        int cur = max_d_used.load();
        while (loc_max_d > cur && !max_d_used.compare_exchange_weak(cur, loc_max_d)) {}
    };

    std::vector<std::thread> threads;
    for (int t = 0; t < n_threads; ++t) threads.emplace_back(worker, t);
    for (auto &th : threads) th.join();

    double g_err = 0.0;
    for (double e : thr_max_err) if (e > g_err) g_err = e;
    int ok_flag = (any_fail.load() == 0) ? 1 : 0;
    out_stats[0] = (double)ok_flag;
    out_stats[1] = (double)tot_leaves.load();
    out_stats[2] = (double)tot_splits.load();
    out_stats[3] = (double)max_d_used.load();
    out_stats[4] = g_err;
    out_stats[5] = PAD;
    return ok_flag;
}

} /* extern "C" */

#ifdef MH2F_STANDALONE_MAIN
int main() {
    const double rp8[14] = {1.0, 0.859689, 0.036314, -0.041229, -0.029403, -0.042058, -0.049868, 0.035078,
                            0, 0, 0, 0, 0, 0};
    double errs[4] = {0,0,0,0};
    int ok = mh2f_self_test(rp8, 3.5, 0.20, errs);
    std::printf("UBSAN_SELF_TEST ok=%d fd_m0=%.3e fd_m=%.3e herm=%.3e gauge=%.3e\n",
                ok, errs[0], errs[1], errs[2], errs[3]);
    return ok ? 0 : 1;
}
#endif

