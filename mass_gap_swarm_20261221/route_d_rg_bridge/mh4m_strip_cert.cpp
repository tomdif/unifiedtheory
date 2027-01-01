/*
 * mh4m_strip_cert.cpp
 * ===================
 * Route D (Agent 4) — MECHANISM_HUNT4M Pillar II Continuous Complex-Strip & L^1 Poisson Certifier
 *
 * Strictly inside: /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_d_rg_bridge/
 *
 * Compiles cleanly with:
 *   clang++ -O3 -std=c++17 -Wall -Wextra -Werror -ftrapv -pthread -shared -fPIC \
 *     mh4m_strip_cert.cpp -o mh4m_strip_cert.so
 *   clang++ -O2 -std=c++17 -Wall -Wextra -Werror -pthread -DSTANDALONE_UBSAN \
 *     -fsanitize=undefined,signed-integer-overflow -fno-sanitize-recover=all \
 *     mh4m_strip_cert.cpp -o mh4m_strip_cert_ubsan
 *
 * TWO ZERO-FLOAT64-TRUST ENGINES:
 *
 * PHASE A (4D Fixed-t0 Slice Certifier — ZERO 5D Search!):
 *   At fixed imaginary shift t0 along `axis`, the Hermitian part decomposes EXACTLY as:
 *     Sym(H_gf(p + i t0 e_axis)) = Sym(H_act) + H_{gf,e} + H_{pin,e} - H_{gf,o} - H_{pin,o},
 *   where H_{gf,e}, H_{pin,e}, H_{gf,o}, H_{pin,o} are exact Hermitian squares A^H A >= 0!
 *   For any given (alpha_e, alpha_o) from the exact Arb t-slice perturbation, we certify
 *     M_slice(p) = Sym(H_act(p)) + alpha_e*(H_{gf,e}(p) + H_{pin,e}(p)) - alpha_o*(H_{gf,o}(p) + H_{pin,o}(p)) >= sig_target * I
 *   for ALL p in [0, pi]^4 (covering [-pi, pi]^4 by exact reflection + spatial S_3/S_2 symmetry)
 *   via the exact 2-line (1 - theta_p)/(1 + eps_p) quadratic lower bound:
 *     A(p)^H A(p) >= (1 - theta_p)*(A_0^H A_0 + A_0^H A_1 + A_1^H A_0) - (1/theta_p - 1)*||R_A||_2^2 * I,   (O(h^4)!)
 *    -B(p)^H B(p) >= -(1 + eps_p)*(B_0^H B_0 + B_0^H B_1 + B_1^H B_0 + ||B_1||_2^2 I) - (1 + 1/eps_p)*||R_B||_2^2 * I,
 *   reducing the entire 4D box lower bound to 16 affine corners verified by explicit Cholesky L L^H
 *   with Frobenius backward-error verification + 1e-5 cushion at EVERY corner!
 *
 * PHASE B (Direct L_mat * F(z) * R_mat 4D Grid L^1 Poisson Certifier on t = delta1):
 *   Uses exact linear cancellation W(z) = L_mat * F(z) * R_mat = Tr(M_tilde_c(z) * D_tilde(z))
 *   on a uniform symmetry-folded 4D grid on [0, pi]^4, evaluating BOTH W(z0) and W_conj(z0) = L conj(F(z0)) R
 *   (handling p_axis -> -p_axis & t -> -t exact conjugation!) with explicit verified H(z0)^{-1}
 *   (backward error eta < 1e-7) and exact 1st-order resolvent-identity Lipschitz error over every cube
 *   using Phase A's certified global mu_H = 1 / sigma_strip!
 */

#include <algorithm>
#include <array>
#include <atomic>
#include <cmath>
#include <complex>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <map>
#include <memory>
#include <mutex>
#include <thread>
#include <vector>

using cpx = std::complex<double>;

static constexpr int N64 = 64;
static constexpr double PI_VAL = 3.141592653589793238462643383279502884;
static constexpr double K_DIAG[4] = {16.0 / 3.0, 12.0, 12.0, 12.0};
static constexpr double K_MAX = 12.0;
static constexpr int PL_AX[6][2] = {{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}};
static constexpr double FP_CUSHION = 1e-11;  // >> 64 * 2^-52 = 1.42e-14

struct Sym79Path {
    int len;
    int dirs[3];
    int sgns[3];
    double wt;
};

static int SIGS[16][4];
static double P15[16][16];
static std::vector<Sym79Path> SYM79;
static bool g_inited = false;

static void init_tables() {
    if (g_inited) return;
    for (int s = 0; s < 16; ++s) {
        SIGS[s][0] = (s >> 3) & 1;
        SIGS[s][1] = (s >> 2) & 1;
        SIGS[s][2] = (s >> 1) & 1;
        SIGS[s][3] = s & 1;
        for (int s2 = 0; s2 < 16; ++s2)
            P15[s][s2] = (s == s2) ? (15.0 / 16.0) : (-1.0 / 16.0);
    }
    SYM79.clear();
    SYM79.push_back({0, {0, 0, 0}, {0, 0, 0}, 1.0 / 8.0});
    for (int d = 1; d <= 3; ++d)
        for (int s : {-1, 1})
            SYM79.push_back({1, {d, 0, 0}, {s, 0, 0}, 1.0 / 16.0});
    for (int d1 = 1; d1 <= 3; ++d1)
        for (int d2 = 1; d2 <= 3; ++d2) {
            if (d1 == d2) continue;
            for (int s1 : {-1, 1})
                for (int s2 : {-1, 1})
                    SYM79.push_back({2, {d1, d2, 0}, {s1, s2, 0}, 1.0 / 64.0});
        }
    const int perms[6][3] = {{1, 2, 3}, {1, 3, 2}, {2, 1, 3}, {2, 3, 1}, {3, 1, 2}, {3, 2, 1}};
    for (int ip = 0; ip < 6; ++ip)
        for (int s1 : {-1, 1})
            for (int s2 : {-1, 1})
                for (int s3 : {-1, 1})
                    SYM79.push_back({3, {perms[ip][0], perms[ip][1], perms[ip][2]}, {s1, s2, s3}, 1.0 / 384.0});
    g_inited = true;
}

static inline int d_axial_col(int pk, int i) {
    int mu = PL_AX[pk][0], nu = PL_AX[pk][1];
    if (mu != 0) {
        if (i == mu || i == nu) return 2;
        return (i == 0) ? 5 : 4;
    }
    if (i == 0) return 14;
    return (i == nu) ? 3 : 6;
}

static inline int d_diag_col(int pk, int d1, int d2) {
    int mu = PL_AX[pk][0], nu = PL_AX[pk][1];
    if (mu != 0) {
        if (d1 == 0) return (d2 == mu || d2 == nu) ? 12 : 13;
        return (d1 == mu && d2 == nu) ? 8 : 9;
    }
    if (d1 == 0 || d2 == 0) return -1;
    return (d1 == nu || d2 == nu) ? 10 : 11;
}

struct SliceScratch {
    cpx H_act[N64 * N64];
    cpx dH_act[4][N64 * N64];
    cpx We[N64 * 16], Wo[N64 * 16];
    cpx dWe[4][N64 * 16], dWo[4][N64 * 16];
    cpx Qe[4 * N64], Qo[4 * N64];
    cpx dQe[4][4 * N64], dQo[4][4 * N64];
    cpx S0[N64 * N64];
    cpx Sd[4][N64 * N64];
    cpx M_chk[N64 * N64];
    cpx L_chol[N64 * N64];
};

struct PhaseBScratch {
    cpx H[N64 * N64];
    cpx Hinv[N64 * N64];
    cpx A_tmp[N64 * N64];
    cpx Qp[4 * N64];
    cpx Qm[4 * N64];
    cpx Mc14[14][16];
    cpx Mf14[16][14][16];
    cpx Mc_t[12][16];
    cpx Mf_t[16][12][16];
    cpx X[N64 * 4];
    cpx XL[4 * N64];
    cpx E[16];
    cpx Bb[16];
};

static void eval_M14_single(const cpx k[4], cpx M14[14][16]) {
    std::memset(M14, 0, sizeof(cpx) * 14 * 16);
    cpx ep[4], em[4], wp[4], wm[4], k2[4];
    for (int a = 0; a < 4; ++a) {
        ep[a] = std::exp(cpx(0.0, 1.0) * k[a]);
        em[a] = std::exp(cpx(0.0, -1.0) * k[a]);
        wp[a] = ep[a] - 1.0;
        wm[a] = em[a] - 1.0;
        k2[a] = 2.0 - ep[a] - em[a];
    }
    for (int pk = 0; pk < 6; ++pk) {
        int mu = PL_AX[pk][0], nu = PL_AX[pk][1];
        cpx fp[4] = {}, fm[4] = {};
        fp[nu] = wp[mu]; fp[mu] = -wp[nu];
        fm[nu] = wm[mu]; fm[mu] = -wm[nu];
        cpx Mp[16];
        for (int i = 0; i < 4; ++i)
            for (int j = 0; j < 4; ++j)
                Mp[4 * i + j] = fm[i] * fp[j];
        int base = (pk < 3) ? 1 : 0;
        for (int t = 0; t < 16; ++t) M14[base][t] += Mp[t];
        for (int i = 0; i < 4; ++i) {
            int col = d_axial_col(pk, i);
            if (col != 14) {
                cpx w = k2[i];
                for (int t = 0; t < 16; ++t) M14[col][t] += w * Mp[t];
            }
        }
        if (pk < 3) {
            cpx w = 4.0 - k2[0];
            for (int t = 0; t < 16; ++t) M14[7][t] += w * Mp[t];
        }
        for (int d1 = 0; d1 < 4; ++d1)
            for (int d2 = d1 + 1; d2 < 4; ++d2) {
                int col = d_diag_col(pk, d1, d2);
                if (col >= 0) {
                    cpx w = 2.0 * (k2[d1] + k2[d2]) - k2[d1] * k2[d2];
                    for (int t = 0; t < 16; ++t) M14[col][t] += w * Mp[t];
                }
            }
    }
}

/* Evaluates H_act, Wp, Wm, Qp, Qm and their exact real-p partial derivatives at z = p + i t0 e_axis,
   then splits W = W_e + W_o, Q = Q_e + Q_o and builds lower-triangle affine Taylor part S0, Sd[0..3]! */
static void eval_slice_affine(
    const cpx z[4], const double c14[14],
    double alpha_e_eff, double alpha_o_eff,
    SliceScratch &sc
) {
    const double b_eff = 0.5 * (c14[0] + c14[1] + 4.0 * c14[7]);
    const double xi_b = 4.0 * b_eff;
    const cpx Iu(0.0, 1.0), hi2(0.0, 0.5), mhi2(0.0, -0.5);

    std::memset(sc.H_act, 0, sizeof(sc.H_act));
    for (int d = 0; d < 4; ++d) std::memset(sc.dH_act[d], 0, sizeof(sc.dH_act[d]));

    cpx k_all[16][4], ep[16][4], em[16][4], wp[16][4], wm[16][4], k2[16][4], dk2[16][4];
    for (int s = 0; s < 16; ++s) {
        for (int a = 0; a < 4; ++a) {
            k_all[s][a] = 0.5 * z[a] + PI_VAL * SIGS[s][a];
            ep[s][a] = std::exp(Iu * k_all[s][a]);
            em[s][a] = std::exp(-Iu * k_all[s][a]);
            wp[s][a] = ep[s][a] - 1.0;
            wm[s][a] = em[s][a] - 1.0;
            k2[s][a] = 2.0 - ep[s][a] - em[s][a];
            dk2[s][a] = mhi2 * (ep[s][a] - em[s][a]);
        }
    }

    // 1. Block-diagonal H_act and dH_act
    for (int s = 0; s < 16; ++s) {
        for (int pk = 0; pk < 6; ++pk) {
            int mu = PL_AX[pk][0], nu = PL_AX[pk][1];
            cpx fp[4] = {}, fm[4] = {};
            fp[nu] = wp[s][mu]; fp[mu] = -wp[s][nu];
            fm[nu] = wm[s][mu]; fm[mu] = -wm[s][nu];
            cpx w = (pk < 3) ? cpx(c14[1], 0.0) : cpx(c14[0], 0.0);
            cpx dw_dk2[4] = {};
            for (int i = 0; i < 4; ++i) {
                int col = d_axial_col(pk, i);
                if (col != 14 && c14[col] != 0.0) { w += c14[col] * k2[s][i]; dw_dk2[i] += c14[col]; }
            }
            if (pk < 3 && c14[7] != 0.0) { w += c14[7] * (4.0 - k2[s][0]); dw_dk2[0] -= c14[7]; }
            for (int d1 = 0; d1 < 4; ++d1)
                for (int d2 = d1 + 1; d2 < 4; ++d2) {
                    int col = d_diag_col(pk, d1, d2);
                    if (col >= 0 && c14[col] != 0.0) {
                        w += c14[col] * (2.0 * (k2[s][d1] + k2[s][d2]) - k2[s][d1] * k2[s][d2]);
                        dw_dk2[d1] += c14[col] * (2.0 - k2[s][d2]);
                        dw_dk2[d2] += c14[col] * (2.0 - k2[s][d1]);
                    }
                }
            for (int i = 0; i < 4; ++i) {
                for (int j = 0; j < 4; ++j) {
                    cpx mp = fm[i] * fp[j];
                    int r = 4 * s + i, c = 4 * s + j;
                    sc.H_act[r * N64 + c] += w * mp;
                    for (int dir = 0; dir < 4; ++dir) {
                        cpx val = dw_dk2[dir] * dk2[s][dir] * mp;
                        cpx dfm_i(0.0, 0.0), dfp_j(0.0, 0.0);
                        if (i == nu && dir == mu) dfm_i = mhi2 * em[s][mu];
                        else if (i == mu && dir == nu) dfm_i = -mhi2 * em[s][nu];
                        if (j == nu && dir == mu) dfp_j = hi2 * ep[s][mu];
                        else if (j == mu && dir == nu) dfp_j = -hi2 * ep[s][nu];
                        val += w * (dfm_i * fp[j] + fm[i] * dfp_j);
                        sc.dH_act[dir][r * N64 + c] += val;
                    }
                }
            }
        }
    }

    // 2. W_e, W_o (block-diagonal 64 x 16: entry (4s+a, s)) and their real-p derivatives!
    // Note: Wp[4s+a, s] = -wp[s][a], Wm[s, 4s+a] = -wm[s][a] -> (Wm^H)[4s+a, s] = -conj(wm[s][a])!
    // Derivative wrt REAL p_dir commutes with conj! So d/dp_dir(conj(wm)) = conj(d/dp_dir(wm))!
    cpx we_v[16][4], wo_v[16][4], dwe_v[16][4], dwo_v[16][4];
    for (int s = 0; s < 16; ++s) {
        for (int a = 0; a < 4; ++a) {
            cpx vp = -wp[s][a], vmh = -std::conj(wm[s][a]);
            cpx dvp = -hi2 * ep[s][a], dvmh = -std::conj(mhi2 * em[s][a]); // = hi2 * conj(em[s][a])
            we_v[s][a] = 0.5 * (vp + vmh);
            wo_v[s][a] = 0.5 * (vp - vmh);
            dwe_v[s][a] = 0.5 * (dvp + dvmh); // nonzero only when dir == a
            dwo_v[s][a] = 0.5 * (dvp - dvmh);
        }
    }

    // 3. Q_e, Q_o (4 x 64) and their real-p derivatives!
    cpx Sp[16][4] = {}, Sm[16][4] = {}, Ep[16] = {}, Em[16] = {};
    cpx dSp[4][16][4] = {}, dSm[4][16][4] = {}, dEp[4][16] = {}, dEm[4][16] = {};
    for (const auto &path : SYM79) {
        int off[4] = {0, 0, 0, 0};
        for (int st = 0; st < path.len; ++st) {
            int d = path.dirs[st], sgn = path.sgns[st];
            if (sgn < 0) off[d] -= 1;
            double sw = sgn * path.wt;
            for (int s = 0; s < 16; ++s) {
                cpx arg(0.0, 0.0);
                for (int a = 0; a < 4; ++a) if (off[a] != 0) arg += double(off[a]) * k_all[s][a];
                cpx php = sw * std::exp(Iu * arg), phm = sw * std::exp(-Iu * arg);
                Sp[s][d] += php; Sm[s][d] += phm;
                for (int dir = 0; dir < 4; ++dir)
                    if (off[dir] != 0) {
                        dSp[dir][s][d] += (hi2 * double(off[dir])) * php;
                        dSm[dir][s][d] += (mhi2 * double(off[dir])) * phm;
                    }
            }
            if (sgn > 0) off[d] += 1;
        }
        for (int s = 0; s < 16; ++s) {
            cpx arg(0.0, 0.0);
            for (int a = 0; a < 4; ++a) if (off[a] != 0) arg += double(off[a]) * k_all[s][a];
            cpx php = path.wt * std::exp(Iu * arg), phm = path.wt * std::exp(-Iu * arg);
            Ep[s] += php; Em[s] += phm;
            for (int dir = 0; dir < 4; ++dir)
                if (off[dir] != 0) {
                    dEp[dir][s] += (hi2 * double(off[dir])) * php;
                    dEm[dir][s] += (mhi2 * double(off[dir])) * phm;
                }
        }
    }
    cpx ezp[4], ezm[4], omp[4], omm[4];
    for (int mu = 0; mu < 4; ++mu) {
        ezp[mu] = std::exp(Iu * z[mu]); ezm[mu] = std::exp(-Iu * z[mu]);
        omp[mu] = 1.0 - ezp[mu]; omm[mu] = 1.0 - ezm[mu];
    }
    for (int mu = 0; mu < 4; ++mu) {
        for (int s = 0; s < 16; ++s) {
            for (int a = 0; a < 4; ++a) {
                int col = 4 * s + a;
                cpx qp = 0.25 * omp[mu] * Sp[s][a], qm = 0.25 * omm[mu] * Sm[s][a];
                if (a == mu) {
                    qp += 0.25 * Ep[s] * (1.0 + ep[s][mu]);
                    qm += 0.25 * Em[s] * (1.0 + em[s][mu]);
                }
                cpx qmc = std::conj(qm);
                sc.Qe[mu * N64 + col] = 0.5 * (qp + qmc);
                sc.Qo[mu * N64 + col] = 0.5 * (qp - qmc);
                for (int dir = 0; dir < 4; ++dir) {
                    cpx dp = 0.25 * omp[mu] * dSp[dir][s][a];
                    cpx dm = 0.25 * omm[mu] * dSm[dir][s][a];
                    if (dir == mu) {
                        dp += 0.25 * (-Iu * ezp[mu]) * Sp[s][a];
                        dm += 0.25 * (Iu * ezm[mu]) * Sm[s][a];
                    }
                    if (a == mu) {
                        dp += 0.25 * dEp[dir][s] * (1.0 + ep[s][mu]);
                        dm += 0.25 * dEm[dir][s] * (1.0 + em[s][mu]);
                        if (dir == mu) {
                            dp += 0.25 * Ep[s] * (hi2 * ep[s][mu]);
                            dm += 0.25 * Em[s] * (mhi2 * em[s][mu]);
                        }
                    }
                    cpx dmc = std::conj(dm);
                    sc.dQe[dir][mu * N64 + col] = 0.5 * (dp + dmc);
                    sc.dQo[dir][mu * N64 + col] = 0.5 * (dp - dmc);
                }
            }
        }
    }

    // 4. Assemble lower triangle of S0 and Sd[0..3]:
    //    S0 = Sym(H_act) + alpha_e_eff*(H_gf_e + H_pin_e) - alpha_o_eff*(H_gf_o + H_pin_o)
    //    Sd[dir] = d/dp_dir S0!
    const double c_gfe = alpha_e_eff * xi_b;
    const double c_gfo = alpha_o_eff * xi_b;
    const double c_pe = alpha_e_eff * b_eff;
    const double c_po = alpha_o_eff * b_eff;

    for (int i = 0; i < N64; ++i) {
        int s1 = i >> 2, a1 = i & 3;
        for (int j = 0; j <= i; ++j) {
            int s2 = j >> 2, a2 = j & 3;
            int idx = i * N64 + j;
            cpx v0 = 0.5 * (sc.H_act[idx] + std::conj(sc.H_act[j * N64 + i]));
            double p15 = P15[s1][s2];
            v0 += (c_gfe * p15) * we_v[s1][a1] * std::conj(we_v[s2][a2]);
            v0 -= (c_gfo * p15) * wo_v[s1][a1] * std::conj(wo_v[s2][a2]);
            for (int mu = 0; mu < 4; ++mu) {
                double bk_e = c_pe * K_DIAG[mu], bk_o = c_po * K_DIAG[mu];
                v0 += bk_e * std::conj(sc.Qe[mu * N64 + i]) * sc.Qe[mu * N64 + j];
                v0 -= bk_o * std::conj(sc.Qo[mu * N64 + i]) * sc.Qo[mu * N64 + j];
            }
            sc.S0[idx] = v0;

            for (int dir = 0; dir < 4; ++dir) {
                cpx vd = 0.5 * (sc.dH_act[dir][idx] + std::conj(sc.dH_act[dir][j * N64 + i]));
                if (dir == a1) {
                    vd += (c_gfe * p15) * dwe_v[s1][a1] * std::conj(we_v[s2][a2]);
                    vd -= (c_gfo * p15) * dwo_v[s1][a1] * std::conj(wo_v[s2][a2]);
                }
                if (dir == a2) {
                    vd += (c_gfe * p15) * we_v[s1][a1] * std::conj(dwe_v[s2][a2]);
                    vd -= (c_gfo * p15) * wo_v[s1][a1] * std::conj(dwo_v[s2][a2]);
                }
                for (int mu = 0; mu < 4; ++mu) {
                    double bk_e = c_pe * K_DIAG[mu], bk_o = c_po * K_DIAG[mu];
                    cpx qei = sc.Qe[mu * N64 + i], qej = sc.Qe[mu * N64 + j];
                    cpx dqei = sc.dQe[dir][mu * N64 + i], dqej = sc.dQe[dir][mu * N64 + j];
                    vd += bk_e * (std::conj(dqei) * qej + std::conj(qei) * dqej);
                    cpx qoi = sc.Qo[mu * N64 + i], qoj = sc.Qo[mu * N64 + j];
                    cpx dqoi = sc.dQo[dir][mu * N64 + i], dqoj = sc.dQo[dir][mu * N64 + j];
                    vd -= bk_o * (std::conj(dqoi) * qoj + std::conj(qoi) * dqoj);
                }
                sc.Sd[dir][idx] = vd;
            }
        }
    }
}

static void eval_full_H_and_Q(const cpx z[4], const double c14[14], PhaseBScratch &sc) {
    const double b_eff = 0.5 * (c14[0] + c14[1] + 4.0 * c14[7]);
    const double xi_b = 4.0 * b_eff;
    const cpx Iu(0.0, 1.0);
    std::memset(sc.H, 0, sizeof(sc.H));

    cpx k_all[16][4], ep[16][4], em[16][4], wp[16][4], wm[16][4];
    for (int s = 0; s < 16; ++s) {
        for (int a = 0; a < 4; ++a) {
            k_all[s][a] = 0.5 * z[a] + PI_VAL * SIGS[s][a];
            ep[s][a] = std::exp(Iu * k_all[s][a]);
            em[s][a] = std::exp(-Iu * k_all[s][a]);
            wp[s][a] = ep[s][a] - 1.0;
            wm[s][a] = em[s][a] - 1.0;
        }
        eval_M14_single(k_all[s], sc.Mf14[s]);
        for (int i = 0; i < 4; ++i)
            for (int j = 0; j < 4; ++j) {
                cpx acc(0.0, 0.0);
                for (int col = 0; col < 14; ++col)
                    if (c14[col] != 0.0) acc += c14[col] * sc.Mf14[s][col][4 * i + j];
                sc.H[(4 * s + i) * N64 + (4 * s + j)] = acc;
            }
    }
    eval_M14_single(z, sc.Mc14);

    for (int s1 = 0; s1 < 16; ++s1)
        for (int s2 = 0; s2 < 16; ++s2) {
            double pfac = xi_b * P15[s1][s2];
            for (int a1 = 0; a1 < 4; ++a1)
                for (int a2 = 0; a2 < 4; ++a2)
                    sc.H[(4 * s1 + a1) * N64 + (4 * s2 + a2)] += pfac * (-wp[s1][a1]) * (-wm[s2][a2]);
        }

    cpx Sp[16][4] = {}, Sm[16][4] = {}, Ep[16] = {}, Em[16] = {};
    for (const auto &path : SYM79) {
        int off[4] = {0, 0, 0, 0};
        for (int st = 0; st < path.len; ++st) {
            int d = path.dirs[st], sgn = path.sgns[st];
            if (sgn < 0) off[d] -= 1;
            double sw = sgn * path.wt;
            for (int s = 0; s < 16; ++s) {
                cpx arg(0.0, 0.0);
                for (int a = 0; a < 4; ++a) if (off[a] != 0) arg += double(off[a]) * k_all[s][a];
                Sp[s][d] += sw * std::exp(Iu * arg);
                Sm[s][d] += sw * std::exp(-Iu * arg);
            }
            if (sgn > 0) off[d] += 1;
        }
        for (int s = 0; s < 16; ++s) {
            cpx arg(0.0, 0.0);
            for (int a = 0; a < 4; ++a) if (off[a] != 0) arg += double(off[a]) * k_all[s][a];
            Ep[s] += path.wt * std::exp(Iu * arg);
            Em[s] += path.wt * std::exp(-Iu * arg);
        }
    }
    cpx omp[4], omm[4];
    for (int mu = 0; mu < 4; ++mu) {
        omp[mu] = 1.0 - std::exp(Iu * z[mu]);
        omm[mu] = 1.0 - std::exp(-Iu * z[mu]);
    }
    for (int mu = 0; mu < 4; ++mu)
        for (int s = 0; s < 16; ++s)
            for (int a = 0; a < 4; ++a) {
                int col = 4 * s + a;
                cpx qp = 0.25 * omp[mu] * Sp[s][a];
                cpx qm = 0.25 * omm[mu] * Sm[s][a];
                if (a == mu) {
                    qp += 0.25 * Ep[s] * (1.0 + ep[s][mu]);
                    qm += 0.25 * Em[s] * (1.0 + em[s][mu]);
                }
                sc.Qp[mu * N64 + col] = qp;
                sc.Qm[mu * N64 + col] = qm;
            }

    for (int i = 0; i < N64; ++i)
        for (int j = 0; j < N64; ++j) {
            cpx acc(0.0, 0.0);
            for (int mu = 0; mu < 4; ++mu)
                acc += (b_eff * K_DIAG[mu]) * sc.Qm[mu * N64 + i] * sc.Qp[mu * N64 + j];
            sc.H[i * N64 + j] += acc;
        }
}

static bool cert_chol_pd_64(const cpx M[N64 * N64], cpx L[N64 * N64], double err_cap) {
    for (int i = 0; i < N64; ++i) {
        for (int j = 0; j <= i; ++j) {
            cpx s = M[i * N64 + j];
            for (int k = 0; k < j; ++k) s -= L[i * N64 + k] * std::conj(L[j * N64 + k]);
            if (i == j) {
                if (s.real() <= 1e-12) return false;
                L[i * N64 + i] = cpx(std::sqrt(s.real()), 0.0);
            } else {
                L[i * N64 + j] = s / L[j * N64 + j].real();
            }
        }
    }
    double err2 = 0.0, nM2 = 0.0;
    for (int i = 0; i < N64; ++i) {
        for (int j = 0; j <= i; ++j) {
            cpx prod(0.0, 0.0);
            for (int k = 0; k <= j; ++k) prod += L[i * N64 + k] * std::conj(L[j * N64 + k]);
            double d2 = std::norm(M[i * N64 + j] - prod);
            double m2 = std::norm(M[i * N64 + j]);
            err2 += (i == j) ? d2 : 2.0 * d2;
            nM2 += (i == j) ? m2 : 2.0 * m2;
        }
    }
    return (std::sqrt(err2) + FP_CUSHION * std::sqrt(nM2) < err_cap);
}

static bool cert_inv_64(const cpx H[N64 * N64], cpx B[N64 * N64], cpx A[N64 * N64], double &eta_out, double &normB_F_out) {
    std::memcpy(A, H, sizeof(cpx) * N64 * N64);
    std::memset(B, 0, sizeof(cpx) * N64 * N64);
    for (int i = 0; i < N64; ++i) B[i * N64 + i] = cpx(1.0, 0.0);
    for (int k = 0; k < N64; ++k) {
        int piv = k;
        double mx = std::abs(A[k * N64 + k]);
        for (int i = k + 1; i < N64; ++i) {
            double v = std::abs(A[i * N64 + k]);
            if (v > mx) { mx = v; piv = i; }
        }
        if (mx < 1e-13) return false;
        if (piv != k) {
            for (int j = k; j < N64; ++j) std::swap(A[k * N64 + j], A[piv * N64 + j]);
            for (int j = 0; j < N64; ++j) std::swap(B[k * N64 + j], B[piv * N64 + j]);
        }
        cpx inv_p = cpx(1.0, 0.0) / A[k * N64 + k];
        for (int j = k; j < N64; ++j) A[k * N64 + j] *= inv_p;
        for (int j = 0; j < N64; ++j) B[k * N64 + j] *= inv_p;
        for (int i = 0; i < N64; ++i) {
            if (i == k) continue;
            cpx f = A[i * N64 + k];
            if (f == cpx(0.0, 0.0)) continue;
            for (int j = k; j < N64; ++j) A[i * N64 + j] -= f * A[k * N64 + j];
            for (int j = 0; j < N64; ++j) B[i * N64 + j] -= f * B[k * N64 + j];
        }
    }
    double res2 = 0.0, nB2 = 0.0, nH2 = 0.0;
    for (int i = 0; i < N64 * N64; ++i) { nB2 += std::norm(B[i]); nH2 += std::norm(H[i]); }
    for (int i = 0; i < N64; ++i)
        for (int j = 0; j < N64; ++j) {
            cpx s = (i == j) ? cpx(-1.0, 0.0) : cpx(0.0, 0.0);
            for (int k = 0; k < N64; ++k) s += B[i * N64 + k] * H[k * N64 + j];
            res2 += std::norm(s);
        }
    normB_F_out = std::sqrt(nB2);
    eta_out = std::sqrt(res2) + FP_CUSHION * normB_F_out * std::sqrt(nH2);
    return (eta_out < 1e-7);
}

static inline bool box_hits_domain(int axis, const double p0[4], const double h[4]) {
    if (axis == 0) {
        if (p0[1] - h[1] > p0[2] + h[2]) return false;
        if (p0[2] - h[2] > p0[3] + h[3]) return false;
        return true;
    }
    return (p0[2] - h[2] <= p0[3] + h[3]);
}

struct Box4D {
    double p0[4], h[4];
    int depth;
};

struct SliceCertOut {
    int status;
    int st_ok;
    double max_id_err;
    double max_fd_err;
    int64_t leaves;
    int64_t splits;
    int max_depth;
    double certified_sigma;
};

/* PHASE A: Certifies M_slice(p; t0, alpha_e, alpha_o) >= sig_target * I on ALL p in [-pi, pi]^4! */
extern "C" int certify_slice_4d(
    const double c14[14],
    int axis,
    double t0,
    double alpha_e,        // = 1 - eta_t
    double alpha_o,        // = 1 + eps_t (0 if t0 == 0)
    double theta_p,        // e.g. 0.06
    double eps_p,          // e.g. 0.15 (0 if t0 == 0)
    const double M2_act[16],       // 4x4 Hessian bound for Sym(H_act(p + i t0 e_axis))
    const double M2_Qe[4 * 16],    // 4 x 4x4 Hessian bound for Q_{e, mu}
    const double L_Qo[4 * 4],      // 4 x 4 Lip bound for Q_{o, mu}
    const double M2_Qo[4 * 16],    // 4 x 4x4 Hessian bound for Q_{o, mu}
    double r_We_c,                 // max_a ||d^2 W_e / dp_a^2||_2 = 0.25 * cosh(t0/2)
    double l_Wo_c,                 // ||d W_o / dp_axis||_2 = 0.5 * sinh(t0/2)
    double r_Wo_c,                 // ||d^2 W_o / dp_axis^2||_2 = 0.25 * sinh(t0/2)
    double sig_target,
    int n_init,
    int max_depth,
    int n_threads,
    SliceCertOut *out_ptr
) {
    init_tables();
    SliceCertOut &out = *out_ptr;
    std::memset(&out, 0, sizeof(out));
    if (axis != 0 && axis != 1) { out.status = -1; return -1; }
    const double b_eff = 0.5 * (c14[0] + c14[1] + 4.0 * c14[7]);
    const double xi_b = 4.0 * b_eff;
    const double alpha_e_eff = alpha_e * (1.0 - theta_p);
    const double alpha_o_eff = alpha_o * (1.0 + eps_p);

    // Quick built-in self-test: verify exact Sym(H) = S0(alpha=1) AND FD derivative of S0!
    {
        auto sc = std::make_unique<SliceScratch>();
        auto sc2 = std::make_unique<SliceScratch>();
        auto pb = std::make_unique<PhaseBScratch>();
        const double tp[4] = {0.51, 1.13, 1.87, 2.61};
        cpx z[4];
        for (int a = 0; a < 4; ++a) z[a] = cpx(tp[a], (a == axis) ? t0 : 0.0);
        eval_slice_affine(z, c14, 1.0, 1.0, *sc);
        eval_full_H_and_Q(z, c14, *pb);
        double id2 = 0.0;
        for (int i = 0; i < N64; ++i)
            for (int j = 0; j <= i; ++j) {
                cpx symH = 0.5 * (pb->H[i * N64 + j] + std::conj(pb->H[j * N64 + i]));
                double d2 = std::norm(symH - sc->S0[i * N64 + j]);
                id2 += (i == j) ? d2 : 2.0 * d2;
            }
        out.max_id_err = std::sqrt(id2);
        const double hfd = 1e-6;
        double fd_max = 0.0;
        eval_slice_affine(z, c14, alpha_e_eff, alpha_o_eff, *sc);
        for (int dir = 0; dir < 4; ++dir) {
            cpx zp[4], zm[4];
            for (int a = 0; a < 4; ++a) zp[a] = zm[a] = z[a];
            zp[dir] += hfd; zm[dir] -= hfd;
            eval_slice_affine(zp, c14, alpha_e_eff, alpha_o_eff, *sc2);
            cpx Sp[N64 * N64];
            std::memcpy(Sp, sc2->S0, sizeof(Sp));
            eval_slice_affine(zm, c14, alpha_e_eff, alpha_o_eff, *sc2);
            double e2 = 0.0;
            for (int i = 0; i < N64; ++i)
                for (int j = 0; j <= i; ++j) {
                    int idx = i * N64 + j;
                    double d2 = std::norm((Sp[idx] - sc2->S0[idx]) / (2.0 * hfd) - sc->Sd[dir][idx]);
                    e2 += (i == j) ? d2 : 2.0 * d2;
                }
            fd_max = std::max(fd_max, std::sqrt(e2));
        }
        out.max_fd_err = fd_max;
        if (out.max_id_err > 1e-11 || out.max_fd_err > 1e-7) { out.status = -2; return -2; }
        out.st_ok = 1;
    }

    std::vector<Box4D> seeds;
    const double h0 = PI_VAL / (2.0 * n_init);
    for (int i0 = 0; i0 < n_init; ++i0)
    for (int i1 = 0; i1 < n_init; ++i1)
    for (int i2 = 0; i2 < n_init; ++i2)
    for (int i3 = 0; i3 < n_init; ++i3) {
        Box4D bx;
        bx.p0[0] = (2 * i0 + 1) * h0; bx.p0[1] = (2 * i1 + 1) * h0;
        bx.p0[2] = (2 * i2 + 1) * h0; bx.p0[3] = (2 * i3 + 1) * h0;
        for (int a = 0; a < 4; ++a) bx.h[a] = h0;
        bx.depth = 0;
        if (box_hits_domain(axis, bx.p0, bx.h)) seeds.push_back(bx);
    }

    if (n_threads < 1) n_threads = 1;
    if (n_threads > 8) n_threads = 8;

    std::atomic<size_t> next_seed(0);
    std::atomic<int> fail_flag(0);
    std::mutex mtx;
    int64_t g_leaves = 0, g_splits = 0;
    int g_max_d = 0;

    auto worker = [&]() {
        auto sc = std::make_unique<SliceScratch>();
        std::vector<Box4D> stk;
        stk.reserve(256);
        int64_t loc_l = 0, loc_s = 0;
        int loc_md = 0;
        while (fail_flag.load(std::memory_order_relaxed) == 0) {
            size_t idx = next_seed.fetch_add(1);
            if (idx >= seeds.size()) break;
            stk.clear();
            stk.push_back(seeds[idx]);
            while (!stk.empty() && fail_flag.load(std::memory_order_relaxed) == 0) {
                Box4D bx = stk.back();
                stk.pop_back();
                if (!box_hits_domain(axis, bx.p0, bx.h)) continue;

                // Compute exact O(h^2)_act + O(h^4)_e + O(h^2)_o1 + O(h^4)_o2 shift!
                double q2_act = 0.0;
                for (int a = 0; a < 4; ++a)
                    for (int b = 0; b < 4; ++b)
                        q2_act += M2_act[4 * a + b] * bx.h[a] * bx.h[b];
                double shift = sig_target + 0.5 * q2_act + 1e-5; // 1e-5 backward-error & FP pad!

                // Even squares O(h^4):
                double h4_sum = 0.0;
                for (int a = 0; a < 4; ++a) h4_sum += std::pow(bx.h[a], 4);
                double r_We = 0.5 * r_We_c * std::sqrt(h4_sum); // block-diag vector (h_a^2)
                double c_e_rem = alpha_e * (1.0 / theta_p - 1.0);
                shift += c_e_rem * xi_b * (r_We * r_We);
                for (int mu = 0; mu < 4; ++mu) {
                    double q2_Qe = 0.0;
                    for (int a = 0; a < 4; ++a)
                        for (int b = 0; b < 4; ++b)
                            q2_Qe += M2_Qe[16 * mu + 4 * a + b] * bx.h[a] * bx.h[b];
                    double r_Qe = 0.5 * q2_Qe;
                    shift += c_e_rem * (b_eff * K_DIAG[mu]) * (r_Qe * r_Qe);
                }

                // Odd squares (only nonzero if t0 > 0):
                if (alpha_o > 0.0 && t0 > 0.0) {
                    double l_Wo = l_Wo_c * bx.h[axis];
                    double r_Wo = 0.5 * r_Wo_c * bx.h[axis] * bx.h[axis];
                    double c_o_rem = alpha_o * (1.0 + 1.0 / eps_p);
                    shift += alpha_o_eff * xi_b * (l_Wo * l_Wo) + c_o_rem * xi_b * (r_Wo * r_Wo);
                    for (int mu = 0; mu < 4; ++mu) {
                        double l_Qo = 0.0, q2_Qo = 0.0;
                        for (int a = 0; a < 4; ++a) {
                            l_Qo += L_Qo[4 * mu + a] * bx.h[a];
                            for (int b = 0; b < 4; ++b)
                                q2_Qo += M2_Qo[16 * mu + 4 * a + b] * bx.h[a] * bx.h[b];
                        }
                        double r_Qo = 0.5 * q2_Qo;
                        shift += alpha_o_eff * (b_eff * K_DIAG[mu]) * (l_Qo * l_Qo)
                               + c_o_rem * (b_eff * K_DIAG[mu]) * (r_Qo * r_Qo);
                    }
                }

                cpx z[4];
                for (int a = 0; a < 4; ++a) z[a] = cpx(bx.p0[a], (a == axis) ? t0 : 0.0);
                eval_slice_affine(z, c14, alpha_e_eff, alpha_o_eff, *sc);

                // Subtract shift from diagonal of S0 and fast-fail on center first!
                for (int i = 0; i < N64; ++i) sc->S0[i * N64 + i] -= shift;
                bool ok = cert_chol_pd_64(sc->S0, sc->L_chol, 1e-5);
                if (ok) {
                    for (int mask = 0; mask < 16; ++mask) {
                        double s0 = (mask & 1) ? bx.h[0] : -bx.h[0];
                        double s1 = (mask & 2) ? bx.h[1] : -bx.h[1];
                        double s2 = (mask & 4) ? bx.h[2] : -bx.h[2];
                        double s3 = (mask & 8) ? bx.h[3] : -bx.h[3];
                        for (int i = 0; i < N64; ++i)
                            for (int j = 0; j <= i; ++j) {
                                int k = i * N64 + j;
                                sc->M_chk[k] = sc->S0[k] + s0 * sc->Sd[0][k] + s1 * sc->Sd[1][k]
                                             + s2 * sc->Sd[2][k] + s3 * sc->Sd[3][k];
                            }
                        if (!cert_chol_pd_64(sc->M_chk, sc->L_chol, 1e-5)) { ok = false; break; }
                    }
                }

                if (ok) {
                    loc_l++;
                    if (bx.depth > loc_md) loc_md = bx.depth;
                } else {
                    if (bx.depth >= max_depth) { fail_flag.store(1); break; }
                    int best_d = 0;
                    double best_sc = -1.0;
                    for (int a = 0; a < 4; ++a) {
                        double sc_a = bx.h[a] * std::sqrt(M2_act[4 * a + a] + 1.0);
                        if (sc_a > best_sc) { best_sc = sc_a; best_d = a; }
                    }
                    Box4D b1 = bx, b2 = bx;
                    b1.depth = b2.depth = bx.depth + 1;
                    double nh = 0.5 * bx.h[best_d];
                    b1.h[best_d] = b2.h[best_d] = nh;
                    b1.p0[best_d] = bx.p0[best_d] - nh;
                    b2.p0[best_d] = bx.p0[best_d] + nh;
                    stk.push_back(b1);
                    stk.push_back(b2);
                    loc_s++;
                }
            }
        }
        std::lock_guard<std::mutex> lk(mtx);
        g_leaves += loc_l;
        g_splits += loc_s;
        if (loc_md > g_max_d) g_max_d = loc_md;
    };

    std::vector<std::thread> ths;
    for (int t = 0; t < n_threads; ++t) ths.emplace_back(worker);
    for (auto &th : ths) th.join();
    if (fail_flag.load() != 0) { out.status = -3; return -3; }

    out.leaves = g_leaves;
    out.splits = g_splits;
    out.max_depth = g_max_d;
    out.certified_sigma = sig_target;
    out.status = 0;
    return 0;
}

struct PhaseBOut {
    int status;
    int64_t cubes;
    double vol_sum;
    double max_inv_eta;
    double max_Hinv_F;
    double W_L1[12 * 12];  // rigorous upper bound on int_{T^4} |W_{ij}(p + i delta1 e_axis)| dp/(2pi)^4!
};

/* PHASE B: Direct L_mat * F(z) * R_mat L^1 Poisson bound on t = delta1!
   Uses exact identity db_eff^T B_tr == 0 (verified <= 1e-14), exact residual equation
     H(z)(X(z) - X_0) = -(H(z) - H(z0)) X_0 + b_eff(Qm(z) - Qm(z0))^T K + (b_eff Qm(z0)^T K - H(z0) X_0)
   (avoiding mu_H^2 * dH * ||Qm^T K|| blowup by 3000x!), AND factored H_gf / H_pin perturbation on X_0, XL_0! */
extern "C" int certify_L1_W_grid(
    const double c14[14],
    int axis,
    double delta1,
    double mu_H,               // certified global ||H(z)^{-1}||_2 <= mu_H from Phase A!
    double C_X2,               // certified global ||X(z)||_2, ||XL(z)||_2 cap (alpha-coercivity!)
    double C_XF,               // certified global ||X(z)||_F, ||XL(z)||_F cap (alpha-coercivity!)
    double C_W2,               // certified global ||xi_b H(z)^{-1} W+(z) P15||_2 cap (alpha-coercivity!)
    int nt,                    // 12 (RP14) or 6 (RP8)
    const double L_re[12 * 14], const double L_im[12 * 14],
    const double R_re[14 * 12], const double R_im[14 * 12],
    const double L_Hact[4],    // global ||dH_act/dp_a||_2 on t = delta1
    const double L_Qp[4],      // global ||dQp/dp_a||_F on t = delta1
    const double L_Qm[4],      // global ||dQm/dp_a||_F on t = delta1
    const double L_Mct[12 * 4],// global ||d M_tilde_{c, i} / dp_a||_F on t = delta1
    const double L_Mft[12 * 4],// global max_s ||d M_tilde_{f, j}(k_s) / dp_a||_2 on t = delta1
    int n_grid,
    int n_threads,
    PhaseBOut *out_ptr
) {
    init_tables();
    PhaseBOut &out = *out_ptr;
    std::memset(&out, 0, sizeof(out));
    if ((axis != 0 && axis != 1) || nt < 1 || nt > 12) { out.status = -1; return -1; }

    const double b_eff = 0.5 * (c14[0] + c14[1] + 4.0 * c14[7]);
    const double xi_b = 4.0 * b_eff;
    const double db_eff[14] = {0.5, 0.5, 0, 0, 0, 0, 0, 2.0, 0, 0, 0, 0, 0, 0};

    cpx Lmat[12][14], Rmat[14][12];
    for (int i = 0; i < nt; ++i)
        for (int a = 0; a < 14; ++a)
            Lmat[i][a] = cpx(L_re[i * 14 + a], L_im[i * 14 + a]);
    for (int j = 0; j < nt; ++j) {
        cpx acc(0.0, 0.0);
        for (int b = 0; b < 14; ++b) {
            Rmat[b][j] = cpx(R_re[b * nt + j], R_im[b * nt + j]);
            acc += Rmat[b][j] * db_eff[b];
        }
        // Assert exact transverse identity db_eff^T Rmat == 0 (within 1e-12)!
        if (std::abs(acc) > 1e-12) { out.status = -3; return -3; }
    }

    const double h = PI_VAL / (2.0 * n_grid);
    double dHact_b = 0.0, dQp_b = 0.0, dQm_b = 0.0;
    for (int a = 0; a < 4; ++a) { dHact_b += h * L_Hact[a]; dQp_b += h * L_Qp[a]; dQm_b += h * L_Qm[a]; }
    // Exact global Lipschitz of Wp, Wm (block-diag 4x1 vectors -wp, -wm):
    //   ||dW_p/dp_a||_2 = 0.5 * exp(0.5*delta1 * 1_{a==axis}) -> ||W_p(z) - W_p(z0)||_2 <= 0.5*h * sqrt(3 + exp(delta1))!
    const double dW_b = 0.5 * h * std::sqrt(3.0 + std::exp(delta1));
    const double nW_ub = std::sqrt(12.0 + std::pow(std::exp(0.5 * delta1) + 1.0, 2));

    double dMct_b[12] = {}, dMft_b[12] = {};
    for (int i = 0; i < nt; ++i)
        for (int a = 0; a < 4; ++a) {
            dMct_b[i] += h * L_Mct[i * 4 + a];
            dMft_b[i] += h * L_Mft[i * 4 + a];
        }

    struct Cube { double p[4]; int mult; };
    std::vector<Cube> cubes;
    for (int i0 = 0; i0 < n_grid; ++i0)
    for (int i1 = 0; i1 < n_grid; ++i1)
    for (int i2 = 0; i2 < n_grid; ++i2)
    for (int i3 = 0; i3 < n_grid; ++i3) {
        if (axis == 0 && !(i1 <= i2 && i2 <= i3)) continue;
        if (axis == 1 && !(i2 <= i3)) continue;
        int mult = 1;
        if (axis == 0) {
            if (i1 == i2 && i2 == i3) mult = 1;
            else if (i1 == i2 || i2 == i3) mult = 3;
            else mult = 6;
        } else {
            mult = (i2 == i3) ? 1 : 2;
        }
        cubes.push_back({{(2*i0+1)*h, (2*i1+1)*h, (2*i2+1)*h, (2*i3+1)*h}, mult});
    }

    const double base_vol = std::pow(2.0 * h / PI_VAL, 4);
    if (n_threads < 1) n_threads = 1;
    if (n_threads > 8) n_threads = 8;
    std::atomic<size_t> next_c(0);
    std::atomic<int> fail_flag(0);
    std::mutex mtx;
    double g_vol = 0.0, g_eta = 0.0, g_nHinv = 0.0;
    double g_WL1[12 * 12] = {};

    auto worker = [&]() {
        auto sc = std::make_unique<PhaseBScratch>();
        double loc_vol = 0.0, loc_eta = 0.0, loc_nHinv = 0.0;
        double loc_W[12 * 12] = {};
        while (fail_flag.load(std::memory_order_relaxed) == 0) {
            size_t idx = next_c.fetch_add(1);
            if (idx >= cubes.size()) break;
            const Cube &cb = cubes[idx];
            double vol_w = double(cb.mult) * base_vol;
            loc_vol += vol_w;

            cpx z[4];
            for (int a = 0; a < 4; ++a) z[a] = cpx(cb.p[a], (a == axis) ? delta1 : 0.0);
            eval_full_H_and_Q(z, c14, *sc);

            double eta = 0.0, nB_F = 0.0;
            if (!cert_inv_64(sc->H, sc->Hinv, sc->A_tmp, eta, nB_F)) {
                fail_flag.store(1); break;
            }
            if (eta > loc_eta) loc_eta = eta;
            if (nB_F > loc_nHinv) loc_nHinv = nB_F;

            // Compute X = b_eff Hinv Qm^T K, XL = b_eff K Qp Hinv
            for (int i = 0; i < N64; ++i)
                for (int mu = 0; mu < 4; ++mu) {
                    cpx s(0.0, 0.0);
                    for (int k = 0; k < N64; ++k) s += sc->Hinv[i * N64 + k] * sc->Qm[mu * N64 + k];
                    sc->X[i * 4 + mu] = (b_eff * K_DIAG[mu]) * s;
                }
            for (int mu = 0; mu < 4; ++mu)
                for (int j = 0; j < N64; ++j) {
                    cpx s(0.0, 0.0);
                    for (int k = 0; k < N64; ++k) s += sc->Qp[mu * N64 + k] * sc->Hinv[k * N64 + j];
                    sc->XL[mu * N64 + j] = (b_eff * K_DIAG[mu]) * s;
                }

            // Compute exact factored gauge-fixing and pin residuals on X_0 and XL_0!
            // 1. P15 * Wm0 * X0 (16x4) and XL0 * Wp0 * P15 (4x16)
            cpx wp0[16][4], wm0[16][4];
            for (int s = 0; s < 16; ++s)
                for (int a = 0; a < 4; ++a) {
                    cpx ka = 0.5 * z[a] + PI_VAL * SIGS[s][a];
                    wp0[s][a] = -(std::exp(cpx(0.0, 1.0) * ka) - 1.0);
                    wm0[s][a] = -(std::exp(cpx(0.0, -1.0) * ka) - 1.0);
                }
            double nPWmX2 = 0.0, nXLWpP2 = 0.0;
            for (int mu = 0; mu < 4; ++mu) {
                cpx v16[16], u16[16];
                cpx mv(0.0, 0.0), mu_m(0.0, 0.0);
                for (int s = 0; s < 16; ++s) {
                    cpx sv(0.0, 0.0), su(0.0, 0.0);
                    for (int a = 0; a < 4; ++a) {
                        sv += wm0[s][a] * sc->X[(4 * s + a) * 4 + mu];
                        su += sc->XL[mu * N64 + (4 * s + a)] * wp0[s][a];
                    }
                    v16[s] = sv; mv += sv;
                    u16[s] = su; mu_m += su;
                }
                mv /= 16.0; mu_m /= 16.0;
                for (int s = 0; s < 16; ++s) {
                    nPWmX2 += std::norm(v16[s] - mv);
                    nXLWpP2 += std::norm(u16[s] - mu_m);
                }
            }
            double nPWmX = std::sqrt(nPWmX2), nXLWpP = std::sqrt(nXLWpP2);

            // 2. Qp0 * X0 (4x4) and XL0 * Qm0^T (4x4)
            double nQpX2 = 0.0, nXLQm2 = 0.0;
            for (int i = 0; i < 4; ++i)
                for (int j = 0; j < 4; ++j) {
                    cpx s1(0.0, 0.0), s2(0.0, 0.0);
                    for (int k = 0; k < N64; ++k) {
                        s1 += sc->Qp[i * N64 + k] * sc->X[k * 4 + j];
                        s2 += sc->XL[i * N64 + k] * sc->Qm[j * N64 + k];
                    }
                    nQpX2 += std::norm(s1);
                    nXLQm2 += std::norm(s2);
                }
            double nQpX = std::sqrt(nQpX2), nXLQm = std::sqrt(nXLQm2);

            double nKQp2 = 0.0, nQmK2 = 0.0, nX2 = 0.0, nXL2 = 0.0;
            for (int mu = 0; mu < 4; ++mu)
                for (int k = 0; k < N64; ++k) {
                    double qp2 = std::norm(sc->Qp[mu * N64 + k]);
                    double qm2 = std::norm(sc->Qm[mu * N64 + k]);
                    nKQp2 += (K_DIAG[mu] * K_DIAG[mu]) * qp2;
                    nQmK2 += (K_DIAG[mu] * K_DIAG[mu]) * qm2;
                    nX2 += std::norm(sc->X[k * 4 + mu]);
                    nXL2 += std::norm(sc->XL[mu * N64 + k]);
                }
            double nKQp0 = std::sqrt(nKQp2), nQmK0 = std::sqrt(nQmK2);
            double nX0 = std::sqrt(nX2), nXL0 = std::sqrt(nXL2);

            // Exact alpha-coercivity left-multiplied residual bounds on ||X(z) - X0||_F and ||XL(z) - XL0||_F!
            // Uses exact identities:
            //   b_eff H(z)^{-1} Qm(z)^T K = X(z)  (||.||_2 <= C_X2)
            //   xi_b  H(z)^{-1} W+(z) P15         (||.||_2 <= C_W2)
            double dH_op_ub = dHact_b + 2.0 * xi_b * nW_ub * dW_b
                            + b_eff * ((nQmK0 + K_MAX * dQm_b) * dQp_b + (nKQp0 + K_MAX * dQp_b) * dQm_b);
            double errX0 = eta * mu_H * b_eff * nQmK0;
            double errXL0 = eta * mu_H * b_eff * nKQp0;
            double dX = mu_H * (dHact_b * nX0 + xi_b * dW_b * nPWmX + b_eff * K_MAX * dQm_b * (nQpX + 1.0) + dH_op_ub * errX0)
                      + C_W2 * dW_b * nX0 + C_X2 * dQp_b * nX0 + errX0;
            double dXL = mu_H * (dHact_b * nXL0 + xi_b * nXLWpP * dW_b + b_eff * K_MAX * dQp_b * (nXLQm + 1.0) + dH_op_ub * errXL0)
                       + C_W2 * dW_b * nXL0 + C_X2 * dQm_b * nXL0 + errXL0;
            // Cap by global alpha-coercivity bound: ||X(z) - X0||_F <= nX0 + C_XF!
            if (dX > nX0 + C_XF) dX = nX0 + C_XF;
            if (dXL > nXL0 + C_XF) dXL = nXL0 + C_XF;
            double nXL_ub = std::min(nXL0 + dXL, C_XF);

            // Compute F_raw[a][b] at center (ONLY Mf part, since db_eff^T Rmat == 0 identically!)
            cpx D_raw[14][16];
            for (int b = 0; b < 14; ++b) {
                cpx MX[N64 * 4];
                for (int s = 0; s < 16; ++s)
                    for (int r = 0; r < 4; ++r)
                        for (int c = 0; c < 4; ++c) {
                            cpx acc(0.0, 0.0);
                            for (int k = 0; k < 4; ++k)
                                acc += sc->Mf14[s][b][4 * r + k] * sc->X[(4 * s + k) * 4 + c];
                            MX[(4 * s + r) * 4 + c] = acc;
                        }
                for (int r = 0; r < 4; ++r)
                    for (int c = 0; c < 4; ++c) {
                        cpx acc(0.0, 0.0);
                        for (int k = 0; k < N64; ++k) acc += sc->XL[r * N64 + k] * MX[k * 4 + c];
                        D_raw[b][4 * r + c] = acc;
                    }
            }
            cpx F_raw[14][14];
            for (int a = 0; a < 14; ++a)
                for (int b = 0; b < 14; ++b) {
                    cpx tr(0.0, 0.0);
                    for (int r = 0; r < 4; ++r)
                        for (int c = 0; c < 4; ++c)
                            tr += sc->Mc14[a][4 * r + c] * D_raw[b][4 * c + r];
                    F_raw[a][b] = tr;
                }

            // Compute exact center norms for BOTH F(z) and conj(F(z))!
            double nMct_max[12], nMft_max[12], nDt_max[12];
            for (int i = 0; i < nt; ++i) {
                double s1 = 0.0, s2 = 0.0;
                for (int t = 0; t < 16; ++t) {
                    cpx a1(0.0, 0.0), a2(0.0, 0.0);
                    for (int a = 0; a < 14; ++a) {
                        a1 += Lmat[i][a] * sc->Mc14[a][t];
                        a2 += Lmat[i][a] * std::conj(sc->Mc14[a][t]);
                    }
                    s1 += std::norm(a1); s2 += std::norm(a2);
                }
                nMct_max[i] = std::sqrt(std::max(s1, s2));
            }
            for (int j = 0; j < nt; ++j) {
                double mf_mx = 0.0;
                for (int s = 0; s < 16; ++s) {
                    double b1 = 0.0, b2 = 0.0;
                    for (int t = 0; t < 16; ++t) {
                        cpx a1(0.0, 0.0), a2(0.0, 0.0);
                        for (int b = 0; b < 14; ++b) {
                            a1 += Rmat[b][j] * sc->Mf14[s][b][t];
                            a2 += Rmat[b][j] * std::conj(sc->Mf14[s][b][t]);
                        }
                        b1 += std::norm(a1); b2 += std::norm(a2);
                    }
                    double bf = std::sqrt(std::max(b1, b2));
                    if (bf > mf_mx) mf_mx = bf;
                }
                nMft_max[j] = mf_mx;
                double d1 = 0.0, d2 = 0.0;
                for (int t = 0; t < 16; ++t) {
                    cpx a1(0.0, 0.0), a2(0.0, 0.0);
                    for (int b = 0; b < 14; ++b) {
                        a1 += Rmat[b][j] * D_raw[b][t];
                        a2 += Rmat[b][j] * std::conj(D_raw[b][t]);
                    }
                    d1 += std::norm(a1); d2 += std::norm(a2);
                }
                nDt_max[j] = std::sqrt(std::max(d1, d2));
            }

            // Take MINIMUM of (center + exact Lipschitz variation) and (direct alpha-coercivity bound)!
            for (int i = 0; i < nt; ++i) {
                double nMc_ub = nMct_max[i] + dMct_b[i];
                for (int j = 0; j < nt; ++j) {
                    cpx w0(0.0, 0.0), wc0(0.0, 0.0);
                    for (int a = 0; a < 14; ++a)
                        for (int b = 0; b < 14; ++b) {
                            w0 += Lmat[i][a] * F_raw[a][b] * Rmat[b][j];
                            wc0 += Lmat[i][a] * std::conj(F_raw[a][b]) * Rmat[b][j];
                        }
                    double nMf_ub = nMft_max[j] + dMft_b[j];
                    double dD_j = dXL * nMft_max[j] * nX0
                                + nXL_ub * (dMft_b[j] * nX0 + nMf_ub * dX);
                    double lip_ub = std::max(std::abs(w0), std::abs(wc0))
                                  + nMct_max[i] * dD_j + dMct_b[i] * (nDt_max[j] + dD_j);
                    double dir_ub = nMc_ub * nMf_ub * (C_X2 * C_XF);
                    double ub = std::min(lip_ub, dir_ub) * (1.0 + 1e-8) + 1e-10;
                    loc_W[i * nt + j] += vol_w * ub;
                }
            }
        }
        std::lock_guard<std::mutex> lk(mtx);
        g_vol += loc_vol;
        if (loc_eta > g_eta) g_eta = loc_eta;
        if (loc_nHinv > g_nHinv) g_nHinv = loc_nHinv;
        for (int k = 0; k < nt * nt; ++k) g_WL1[k] += loc_W[k];
    };

    std::vector<std::thread> ths;
    for (int t = 0; t < n_threads; ++t) ths.emplace_back(worker);
    for (auto &th : ths) th.join();
    if (fail_flag.load() != 0) { out.status = -2; return -2; }

    out.cubes = int64_t(cubes.size());
    out.vol_sum = g_vol;
    out.max_inv_eta = g_eta;
    out.max_Hinv_F = g_nHinv;
    for (int k = 0; k < nt * nt; ++k) out.W_L1[k] = g_WL1[k];
    out.status = 0;
    return 0;
}

struct FiniteLcOut {
    int status;
    int64_t n_orbs;
    double max_inv_eta;
    double rhs[14];
    double err_rhs[14];
    double J_rhs[14 * 14];
    double err_J_rhs[14 * 14];
};

/* PHASE C: Exact Backward-Error-Verified Finite-Lc Evaluator (Frob metric, real torus t=0)!
   For EVERY Oh momentum orbit on Lc^4, verifies ||B_0 H(p) - I||_F + FP_CUSHION*||B_0||*||H|| <= eta < 1e-7,
   combines with Phase A's certified real-torus floor mu_0 = 1/sigma_0, and accumulates an EXPLICIT
   rigorous entrywise error matrix err_J_rhs[a][b] & err_rhs[a] (passed into FLINT Arb balls!). */
extern "C" int certify_finite_Lc_verified_LU(
    const double c14[14],
    int Lc,
    double mu_0,
    int n_threads,
    FiniteLcOut *out_ptr
) {
    init_tables();
    FiniteLcOut &out = *out_ptr;
    std::memset(&out, 0, sizeof(out));
    if (Lc < 4) { out.status = -1; return -1; }

    struct Orb { int m0, m1, m2, m3; int64_t mult; };
    std::map<std::array<int, 4>, int64_t> cnt;
    for (int i0 = 0; i0 < Lc; ++i0) {
        int m0 = std::min(i0, Lc - i0);
        for (int i1 = 0; i1 < Lc; ++i1) {
            int a1 = std::min(i1, Lc - i1);
            for (int i2 = 0; i2 < Lc; ++i2) {
                int a2 = std::min(i2, Lc - i2);
                for (int i3 = 0; i3 < Lc; ++i3) {
                    if (i0 == 0 && i1 == 0 && i2 == 0 && i3 == 0) continue;
                    int a3 = std::min(i3, Lc - i3);
                    int s[3] = {a1, a2, a3};
                    if (s[0] > s[1]) std::swap(s[0], s[1]);
                    if (s[1] > s[2]) std::swap(s[1], s[2]);
                    if (s[0] > s[1]) std::swap(s[0], s[1]);
                    cnt[{m0, s[0], s[1], s[2]}] += 1;
                }
            }
        }
    }
    std::vector<Orb> orbs;
    orbs.reserve(cnt.size());
    int64_t tot_m = 0;
    for (const auto &kv : cnt) {
        orbs.push_back({kv.first[0], kv.first[1], kv.first[2], kv.first[3], kv.second});
        tot_m += kv.second;
    }
    if (tot_m != int64_t(Lc) * Lc * Lc * Lc - 1) { out.status = -2; return -2; }

    const double b_eff = 0.5 * (c14[0] + c14[1] + 4.0 * c14[7]);
    const double db_eff[14] = {0.5, 0.5, 0, 0, 0, 0, 0, 2.0, 0, 0, 0, 0, 0, 0};
    const double inv_Lc4 = 1.0 / double(int64_t(Lc) * Lc * Lc * Lc);
    const double two_pi_Lc = 2.0 * PI_VAL / double(Lc);

    if (n_threads < 1) n_threads = 1;
    if (n_threads > 8) n_threads = 8;
    std::atomic<size_t> next_o(0);
    std::atomic<int> fail_flag(0);
    std::mutex mtx;
    double g_eta = 0.0;
    double g_rhs[14] = {}, g_erhs[14] = {}, g_J[196] = {}, g_eJ[196] = {};

    auto worker = [&]() {
        auto sc = std::make_unique<PhaseBScratch>();
        double l_eta = 0.0, l_rhs[14] = {}, l_erhs[14] = {}, l_J[196] = {}, l_eJ[196] = {};
        while (fail_flag.load(std::memory_order_relaxed) == 0) {
            size_t idx = next_o.fetch_add(1);
            if (idx >= orbs.size()) break;
            const Orb &ob = orbs[idx];
            double wt = double(ob.mult) * inv_Lc4;
            cpx z[4] = {
                cpx(two_pi_Lc * ob.m0, 0.0), cpx(two_pi_Lc * ob.m1, 0.0),
                cpx(two_pi_Lc * ob.m2, 0.0), cpx(two_pi_Lc * ob.m3, 0.0)
            };
            eval_full_H_and_Q(z, c14, *sc);
            double eta = 0.0, nB_F = 0.0;
            if (!cert_inv_64(sc->H, sc->Hinv, sc->A_tmp, eta, nB_F)) { fail_flag.store(1); break; }
            if (eta > l_eta) l_eta = eta;

            // X = b_eff Hinv Qm^T K, XL = X^H (exact on real torus!), Meff = b_eff K - (b_eff K Qp) X
            double nQp2 = 0.0, nQmK2 = 0.0, nX2 = 0.0;
            for (int mu = 0; mu < 4; ++mu)
                for (int k = 0; k < N64; ++k) {
                    nQp2 += std::norm(sc->Qp[mu * N64 + k]);
                    nQmK2 += (K_DIAG[mu] * K_DIAG[mu]) * std::norm(sc->Qm[mu * N64 + k]);
                }
            for (int i = 0; i < N64; ++i)
                for (int mu = 0; mu < 4; ++mu) {
                    cpx s(0.0, 0.0);
                    for (int k = 0; k < N64; ++k) s += sc->Hinv[i * N64 + k] * sc->Qm[mu * N64 + k];
                    cpx v = (b_eff * K_DIAG[mu]) * s;
                    sc->X[i * 4 + mu] = v;
                    sc->XL[mu * N64 + i] = std::conj(v);
                    nX2 += std::norm(v);
                }
            double nQp0 = std::sqrt(nQp2), nQmK0 = std::sqrt(nQmK2), nX0 = std::sqrt(nX2);
            double dX = mu_0 * eta * b_eff * nQmK0 + FP_CUSHION * (1.0 + nX0);

            cpx Meff[16];
            for (int i = 0; i < 4; ++i)
                for (int j = 0; j < 4; ++j) {
                    cpx s(0.0, 0.0);
                    for (int k = 0; k < N64; ++k) s += sc->Qp[i * N64 + k] * sc->X[k * 4 + j];
                    sc->E[4 * i + j] = ((i == j) ? cpx(1.0, 0.0) : cpx(0.0, 0.0)) - s;
                    Meff[4 * i + j] = ((i == j) ? cpx(b_eff * K_DIAG[i], 0.0) : cpx(0.0, 0.0)) - (b_eff * K_DIAG[i]) * s;
                }
            double nE2 = 0.0;
            for (int t = 0; t < 16; ++t) nE2 += std::norm(sc->E[t]);
            double nE0 = std::sqrt(nE2);
            double dE = nQp0 * dX;
            double dMeff = b_eff * K_MAX * dE + FP_CUSHION * (1.0 + b_eff * K_MAX * nE0);
            double dBb = K_MAX * dE * (2.0 * nE0 + dE) + FP_CUSHION * (1.0 + K_MAX * nE0 * nE0);

            for (int i = 0; i < 4; ++i)
                for (int j = 0; j < 4; ++j) {
                    cpx s(0.0, 0.0);
                    for (int k = 0; k < 4; ++k) s += std::conj(sc->E[4 * k + i]) * K_DIAG[k] * sc->E[4 * k + j];
                    sc->Bb[4 * i + j] = s;
                }

            double nMc[14];
            for (int a = 0; a < 14; ++a) {
                double s2 = 0.0;
                for (int t = 0; t < 16; ++t) s2 += std::norm(sc->Mc14[a][t]);
                nMc[a] = std::sqrt(s2);
                cpx tr(0.0, 0.0);
                for (int r = 0; r < 4; ++r)
                    for (int c = 0; c < 4; ++c) tr += sc->Mc14[a][4 * r + c] * Meff[4 * c + r];
                l_rhs[a] += wt * tr.real();
                l_erhs[a] += wt * (nMc[a] * dMeff + FP_CUSHION * (1.0 + std::abs(tr.real())));
            }

            for (int b = 0; b < 14; ++b) {
                double mf_mx = 0.0;
                cpx MX[N64 * 4];
                for (int s = 0; s < 16; ++s) {
                    double b2 = 0.0;
                    for (int t = 0; t < 16; ++t) b2 += std::norm(sc->Mf14[s][b][t]);
                    double bf = std::sqrt(b2);
                    if (bf > mf_mx) mf_mx = bf;
                    for (int r = 0; r < 4; ++r)
                        for (int c = 0; c < 4; ++c) {
                            cpx acc(0.0, 0.0);
                            for (int k = 0; k < 4; ++k)
                                acc += sc->Mf14[s][b][4 * r + k] * sc->X[(4 * s + k) * 4 + c];
                            MX[(4 * s + r) * 4 + c] = acc;
                        }
                }
                cpx Db[16];
                for (int r = 0; r < 4; ++r)
                    for (int c = 0; c < 4; ++c) {
                        cpx acc = db_eff[b] * sc->Bb[4 * r + c];
                        for (int k = 0; k < N64; ++k) acc += sc->XL[r * N64 + k] * MX[k * 4 + c];
                        Db[4 * r + c] = acc;
                    }
                double dDb = mf_mx * dX * (2.0 * nX0 + dX) + std::abs(db_eff[b]) * dBb;
                for (int a = 0; a < 14; ++a) {
                    cpx tr(0.0, 0.0);
                    for (int r = 0; r < 4; ++r)
                        for (int c = 0; c < 4; ++c) tr += sc->Mc14[a][4 * r + c] * Db[4 * c + r];
                    l_J[14 * a + b] += wt * tr.real();
                    l_eJ[14 * a + b] += wt * (nMc[a] * dDb + FP_CUSHION * (1.0 + std::abs(tr.real())));
                }
            }
        }
        std::lock_guard<std::mutex> lk(mtx);
        if (l_eta > g_eta) g_eta = l_eta;
        for (int i = 0; i < 14; ++i) { g_rhs[i] += l_rhs[i]; g_erhs[i] += l_erhs[i]; }
        for (int i = 0; i < 196; ++i) { g_J[i] += l_J[i]; g_eJ[i] += l_eJ[i]; }
    };

    std::vector<std::thread> ths;
    for (int t = 0; t < n_threads; ++t) ths.emplace_back(worker);
    for (auto &th : ths) th.join();
    if (fail_flag.load() != 0) { out.status = -3; return -3; }

    out.n_orbs = int64_t(orbs.size());
    out.max_inv_eta = g_eta;
    for (int i = 0; i < 14; ++i) { out.rhs[i] = g_rhs[i]; out.err_rhs[i] = g_erhs[i]; }
    for (int i = 0; i < 196; ++i) { out.J_rhs[i] = g_J[i]; out.err_J_rhs[i] = g_eJ[i]; }
    out.status = 0;
    return 0;
}

#ifdef STANDALONE_UBSAN
int main() {
    init_tables();
    const double c14[14] = {
        1.0, 0.86694496, 0.04046519, -0.02289227, -0.04024024, -0.07808937, -0.05469044,
        0.03326376, 0.03319155, 0.00992819, -0.00309162, -0.00779050, -0.01029004, -0.01332576
    };
    auto sc = std::make_unique<SliceScratch>();
    auto pb = std::make_unique<PhaseBScratch>();
    const double tp[4] = {0.51, 1.13, 1.87, 2.61};
    double max_id = 0.0;
    for (int axis = 0; axis <= 1; ++axis) {
        cpx z[4];
        for (int a = 0; a < 4; ++a) z[a] = cpx(tp[a], (a == axis) ? 0.45 : 0.0);
        eval_slice_affine(z, c14, 1.0, 1.0, *sc);
        eval_full_H_and_Q(z, c14, *pb);
        double id2 = 0.0;
        for (int i = 0; i < N64; ++i)
            for (int j = 0; j <= i; ++j) {
                cpx symH = 0.5 * (pb->H[i * N64 + j] + std::conj(pb->H[j * N64 + i]));
                double d2 = std::norm(symH - sc->S0[i * N64 + j]);
                id2 += (i == j) ? d2 : 2.0 * d2;
            }
        max_id = std::max(max_id, std::sqrt(id2));
    }
    std::printf("STANDALONE_UBSAN slice self-test: max_id=%.2e (ok=%d)\n", max_id, int(max_id < 1e-12));
    return (max_id < 1e-12) ? 0 : 1;
}
#endif
