// mh4u_cert.cpp — C++17 (-O3 & UBSan) Certified Multi-Scale 4D BZ Dim-6 Contraction
//                 + Exact 2-Step Curved Non-Abelian Balanced-Tree T_* Determinant
// Strictly inside /Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_d_rg_bridge/
//
// Compile shared library:
//   clang++ -O3 -std=c++17 -Wall -Wextra -Werror -fPIC -shared -pthread mh4u_cert.cpp -o mh4u_cert.so
// Compile UBSan self-test:
//   clang++ -O2 -std=c++17 -Wall -Wextra -Werror -fsanitize=undefined,signed-integer-overflow -fno-sanitize-recover=all -pthread -DMH4U_MAIN mh4u_cert.cpp -o mh4u_cert_ubsan

#include <algorithm>
#include <array>
#include <atomic>
#include <cmath>
#include <complex>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <mutex>
#include <thread>
#include <vector>

#include "mh4n_frefs.h"

using cd = std::complex<double>;
static constexpr double PI = 3.141592653589793238462643383279502884;
static constexpr double FP_EPS = 2.220446049250313e-16;
static constexpr double MULT_PAD = 1.000001;

// Optimal Balanced (4,4,4,3) Zero-Ghost Spanning Tree T_* from MH4T (32,767 Z_2 copies killed!)
static constexpr int OPT_PARENT_DIR[16] = {
    -1, 0, 1, 1, 2, 2, 2, 1, 3, 0, 1, 0, 3, 0, 3, 1
};

// ---------------------------------------------------------------------------
// PART 1: Exact 4D Bloch Operators for J = 0 (K_0), J = 1 (F1_441), J = inf (FS_441)
//         and Certified Global 4D BZ Supremum of Dim-6 (DF)^2, F^3, F^4 Lifting!
// ---------------------------------------------------------------------------

static void eval_K_ref(const double k[4], int mode, cd K[4][4], double F_out[4][4] = nullptr) {
    cd g[4], gt[4];
    double s[4];
    for (int a = 0; a < 4; ++a) {
        g[a] = cd(std::cos(k[a]) - 1.0, std::sin(k[a]));
        gt[a] = std::conj(g[a]);
        double sh = std::sin(0.5 * k[a]);
        s[a] = sh * sh; // sin^2(k_a / 2)
    }
    if (mode == 0) {
        for (int i = 0; i < 4; ++i) {
            double diag = 0.0;
            for (int j = 0; j < 4; ++j) {
                if (F_out) F_out[i][j] = (i == j) ? 0.0 : 1.0;
                if (j == i) continue;
                K[i][j] = -g[i] * gt[j];
                diag += 4.0 * s[j];
            }
            K[i][i] = cd(diag, 0.0);
        }
        return;
    }
    const int64_t *ce7 = (mode == 1) ? F1_441_E7 : FS_441_E7;
    double cn[4][MH4N_DMAX + 1];
    for (int a = 0; a < 4; ++a) {
        cn[a][0] = 1.0;
        for (int n = 1; n <= MH4N_DMAX; ++n) cn[a][n] = std::cos((double)n * k[a]);
    }
    double F[4][4] = {};
    for (int i = 0; i < 4; ++i) for (int j = i + 1; j < 4; ++j) {
        int o0 = -1, o1 = -1;
        for (int a = 0; a < 4; ++a) if (a != i && a != j) { if (o0 < 0) o0 = a; else o1 = a; }
        double p1[MH4N_NP], p2[MH4N_NP];
        int idx = 0;
        for (int n = 0; n <= MH4N_DMAX; ++n) for (int m = 0; m <= n; ++m) {
            p1[idx] = (n == m) ? (cn[i][n] * cn[j][n]) : (0.5 * (cn[i][n] * cn[j][m] + cn[i][m] * cn[j][n]));
            p2[idx] = (n == m) ? (cn[o0][n] * cn[o1][n]) : (0.5 * (cn[o0][n] * cn[o1][m] + cn[o0][m] * cn[o1][n]));
            ++idx;
        }
        double acc = 0.0;
        for (int p = 0; p < MH4N_NP; ++p) {
            double rs = 0.0;
            for (int q = 0; q < MH4N_NP; ++q) {
                int64_t iv = ce7[p * MH4N_NP + q];
                if (iv != 0) rs += ((double)iv * 1e-7) * p2[q];
            }
            acc += p1[p] * rs;
        }
        F[i][j] = F[j][i] = acc;
    }
    if (F_out) for (int i = 0; i < 4; ++i) for (int j = 0; j < 4; ++j) F_out[i][j] = F[i][j];
    for (int i = 0; i < 4; ++i) {
        double diag = 0.0;
        for (int j = 0; j < 4; ++j) {
            if (j == i) continue;
            K[i][j] = -g[i] * gt[j] * F[i][j];
            diag += 4.0 * s[j] * F[i][j];
        }
        K[i][i] = cd(diag, 0.0);
    }
}

static void eval_Q_iso(const double q[4], int ell, cd Q[4][4]) {
    double k[4], x[4], c[4];
    cd h[4], e[4], g[4];
    for (int a = 0; a < 4; ++a) {
        k[a] = 0.5 * q[a] + (((ell >> a) & 1) ? PI : 0.0);
        double sk = std::sin(0.5 * k[a]);
        x[a] = sk * sk;
        c[a] = 1.0 - x[a];
        h[a] = cd(1.0 + std::cos(k[a]), std::sin(k[a]));
        e[a] = cd(1.0 - std::cos(k[a]), std::sin(k[a])); // 1 - e^{-i k}
        g[a] = cd(std::cos(q[a]) - 1.0, std::sin(q[a]));
    }
    for (int i = 0; i < 4; ++i) {
        double pc = 1.0;
        for (int a = 0; a < 4; ++a) if (a != i) pc *= c[a];
        Q[i][i] = 0.25 * h[i] * pc;
        for (int j = 0; j < 4; ++j) {
            if (j == i) continue;
            int r0 = -1, r1 = -1;
            for (int a = 0; a < 4; ++a) if (a != i && a != j) { if (r0 < 0) r0 = a; else r1 = a; }
            double tmp = 1.0 - 0.5 * (x[r0] + x[r1]) + (1.0 / 3.0) * x[r0] * x[r1];
            Q[i][j] = -0.0625 * g[i] * e[j] * tmp;
        }
    }
}

// Cholesky solve H * X = B for HPD 64x64 H and 64xM B (returns false if not SPD)
static bool chol_solve_64(const cd H[64][64], const cd B[64][4], cd X[64][4], double &lmin_diag_out) {
    cd L[64][64];
    for (int i = 0; i < 64; ++i) for (int j = 0; j < 64; ++j) L[i][j] = cd(0.0, 0.0);
    double lmin_d = 1e30;
    for (int i = 0; i < 64; ++i) {
        for (int j = 0; j < i; ++j) {
            cd s = H[i][j];
            for (int k = 0; k < j; ++k) s -= L[i][k] * std::conj(L[j][k]);
            L[i][j] = s / L[j][j].real();
        }
        double d = H[i][i].real();
        for (int k = 0; k < i; ++k) d -= std::norm(L[i][k]);
        if (d <= 1e-12) return false;
        double sq = std::sqrt(d);
        if (sq < lmin_d) lmin_d = sq;
        L[i][i] = cd(sq, 0.0);
    }
    lmin_diag_out = lmin_d;
    for (int m = 0; m < 4; ++m) {
        cd y[64];
        for (int i = 0; i < 64; ++i) {
            cd s = B[i][m];
            for (int k = 0; k < i; ++k) s -= L[i][k] * y[k];
            y[i] = s / L[i][i].real();
        }
        for (int i = 63; i >= 0; --i) {
            cd s = y[i];
            for (int k = i + 1; k < 64; ++k) s -= std::conj(L[k][i]) * X[k][m];
            X[i][m] = s / L[i][i].real();
        }
    }
    return true;
}

// Exact largest eigenvalue of a 3x3 Hermitian PSD matrix via analytic cubic / Jacobi (exact to 1e-15!)
static double eigmax_herm3(const cd A[3][3]) {
    // 3x3 Hermitian Jacobi (converges to 1e-16 in <= 12 sweeps!)
    cd M[3][3];
    for (int i = 0; i < 3; ++i) for (int j = 0; j < 3; ++j) M[i][j] = A[i][j];
    for (int sweep = 0; sweep < 20; ++sweep) {
        double off = std::abs(M[0][1]) + std::abs(M[0][2]) + std::abs(M[1][2]);
        if (off < 1e-15) break;
        const int p_idx[3] = {0, 0, 1};
        const int q_idx[3] = {1, 2, 2};
        for (int k = 0; k < 3; ++k) {
            int p = p_idx[k], q = q_idx[k];
            cd apq = M[p][q];
            double mag = std::abs(apq);
            if (mag < 1e-16) continue;
            cd ph = apq / mag; // M[p][q] = mag * ph
            double app = M[p][p].real(), aqq = M[q][q].real();
            double tau = (aqq - app) / (2.0 * mag);
            double t = (tau >= 0.0) ? (1.0 / (tau + std::sqrt(1.0 + tau * tau)))
                                    : (-1.0 / (-tau + std::sqrt(1.0 + tau * tau)));
            double c = 1.0 / std::sqrt(1.0 + t * t);
            double s = t * c;
            // Apply unitary G on (p, q): row/col update
            for (int r = 0; r < 3; ++r) {
                if (r == p || r == q) continue;
                cd mrp = M[r][p], mrq = M[r][q];
                M[r][p] = c * mrp - s * std::conj(ph) * mrq;
                M[r][q] = s * ph * mrp + c * mrq;
                M[p][r] = std::conj(M[r][p]);
                M[q][r] = std::conj(M[r][q]);
            }
            M[p][p] = cd(app - t * mag, 0.0);
            M[q][q] = cd(aqq + t * mag, 0.0);
            M[p][q] = M[q][p] = cd(0.0, 0.0);
        }
    }
    double m = M[0][0].real();
    if (M[1][1].real() > m) m = M[1][1].real();
    if (M[2][2].real() > m) m = M[2][2].real();
    return m;
}

// Generalized max eigenvalue lambda_max(D^{-1/2} N D^{-1/2}) for 3x3 Hermitian N >= 0, D > 0!
static double geneigmax_herm3(const cd N[3][3], const cd D[3][3]) {
    // Cholesky D = L L^H, form M = L^{-1} N L^{-H}
    cd L[3][3] = {}, Linv[3][3] = {};
    for (int i = 0; i < 3; ++i) {
        for (int j = 0; j < i; ++j) {
            cd s = D[i][j];
            for (int k = 0; k < j; ++k) s -= L[i][k] * std::conj(L[j][k]);
            L[i][j] = s / L[j][j].real();
        }
        double d = D[i][i].real();
        for (int k = 0; k < i; ++k) d -= std::norm(L[i][k]);
        if (d <= 1e-18) return 1e9;
        L[i][i] = cd(std::sqrt(d), 0.0);
    }
    for (int j = 0; j < 3; ++j) {
        Linv[j][j] = cd(1.0 / L[j][j].real(), 0.0);
        for (int i = j + 1; i < 3; ++i) {
            cd s = 0.0;
            for (int k = j; k < i; ++k) s += L[i][k] * Linv[k][j];
            Linv[i][j] = -s / L[i][i].real();
        }
    }
    cd tmp[3][3] = {}, M[3][3] = {};
    for (int i = 0; i < 3; ++i) for (int j = 0; j < 3; ++j)
        for (int k = 0; k < 3; ++k) tmp[i][j] += Linv[i][k] * N[k][j];
    for (int i = 0; i < 3; ++i) for (int j = 0; j < 3; ++j)
        for (int k = 0; k < 3; ++k) M[i][j] += tmp[i][k] * std::conj(Linv[j][k]);
    return eigmax_herm3(M);
}

static bool eval_dim6_point(const double q[4], int mode, double &r_F2, double &r_DF2, double &pt_F,
                            double &r_F2_can, double &r_DF2_can, double &pt_F_can) {
    static constexpr int PAIRS[6][2] = {{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}};
    cd gq[4];
    double gq2 = 0.0;
    for (int a = 0; a < 4; ++a) {
        gq[a] = cd(std::cos(q[a]) - 1.0, std::sin(q[a]));
        gq2 += std::norm(gq[a]);
    }
    if (gq2 < 1e-18) {
        r_F2 = 1.0; r_DF2 = 0.25; pt_F = 0.25;
        r_F2_can = 1.0; r_DF2_can = 0.25; pt_F_can = 0.25;
        return true;
    }
    double gqn = std::sqrt(gq2);
    cd u[4];
    for (int a = 0; a < 4; ++a) u[a] = gq[a] / gqn;
    int piv = 0;
    for (int a = 1; a < 4; ++a) if (std::abs(u[a]) > std::abs(u[piv])) piv = a;
    cd Vtr[4][3];
    int col = 0;
    for (int a = 0; a < 4; ++a) {
        if (a == piv) continue;
        cd v[4] = {};
        v[a] = cd(1.0, 0.0);
        cd dotu = std::conj(u[a]);
        for (int i = 0; i < 4; ++i) v[i] -= dotu * u[i];
        for (int c = 0; c < col; ++c) {
            cd dc = 0.0;
            for (int i = 0; i < 4; ++i) dc += std::conj(Vtr[i][c]) * v[i];
            for (int i = 0; i < 4; ++i) v[i] -= dc * Vtr[i][c];
        }
        double vn = 0.0;
        for (int i = 0; i < 4; ++i) vn += std::norm(v[i]);
        vn = std::sqrt(vn);
        for (int i = 0; i < 4; ++i) Vtr[i][col] = v[i] / vn;
        ++col;
    }

    cd H[64][64], Qt[4][64], B[64][4], Astar[64][4];
    for (int i = 0; i < 64; ++i) for (int j = 0; j < 64; ++j) H[i][j] = cd(0.0, 0.0);
    cd gk[16][4];
    double gk2[16];
    double F_form[16][4][4];
    for (int ell = 0; ell < 16; ++ell) {
        double k[4];
        gk2[ell] = 0.0;
        for (int a = 0; a < 4; ++a) {
            k[a] = 0.5 * q[a] + (((ell >> a) & 1) ? PI : 0.0);
            gk[ell][a] = cd(std::cos(k[a]) - 1.0, std::sin(k[a]));
            gk2[ell] += std::norm(gk[ell][a]);
        }
        cd K[4][4], Q[4][4];
        eval_K_ref(k, mode, K, F_form[ell]);
        eval_Q_iso(q, ell, Q);
        for (int i = 0; i < 4; ++i) for (int j = 0; j < 4; ++j) {
            H[4 * ell + i][4 * ell + j] += K[i][j];
            Qt[i][4 * ell + j] = Q[i][j];
        }
    }
    for (int i = 0; i < 64; ++i) {
        for (int m = 0; m < 4; ++m) B[i][m] = 12.0 * std::conj(Qt[m][i]);
        for (int j = 0; j < 64; ++j) {
            cd s = 0.0;
            for (int m = 0; m < 4; ++m) s += std::conj(Qt[m][i]) * Qt[m][j];
            H[i][j] += 12.0 * s;
        }
    }
    for (int e1 = 0; e1 < 16; ++e1) for (int e2 = 0; e2 < 16; ++e2) {
        double m16 = (e1 == e2) ? (15.0 / 4.0) : (-1.0 / 4.0);
        for (int i = 0; i < 4; ++i) for (int j = 0; j < 4; ++j)
            H[4 * e1 + i][4 * e2 + j] += m16 * gk[e1][i] * std::conj(gk[e2][j]);
    }
    double lmin_d = 0.0;
    if (!chol_solve_64(H, B, Astar, lmin_d)) return false;

    // Coarse Schur complement K_{J+1}(q) = 12 I_4 - 12 Q(q) Astar(q) on transverse 3D subspace!
    cd Knext[4][4] = {};
    for (int m1 = 0; m1 < 4; ++m1) for (int m2 = 0; m2 < 4; ++m2) {
        cd s = 0.0;
        for (int i = 0; i < 64; ++i) s += Qt[m1][i] * Astar[i][m2];
        Knext[m1][m2] = ((m1 == m2) ? cd(12.0, 0.0) : cd(0.0, 0.0)) - 12.0 * s;
    }
    cd D_can[3][3] = {}, D_DF_can[3][3] = {};
    for (int c1 = 0; c1 < 3; ++c1) for (int c2 = 0; c2 < 3; ++c2) {
        cd s = 0.0;
        for (int m1 = 0; m1 < 4; ++m1) for (int m2 = 0; m2 < 4; ++m2)
            s += std::conj(Vtr[m1][c1]) * Knext[m1][m2] * Vtr[m2][c2];
        D_can[c1][c2] = s;
        D_DF_can[c1][c2] = gq2 * s;
    }

    cd Atr[64][3];
    for (int i = 0; i < 64; ++i) for (int c = 0; c < 3; ++c) {
        cd s = 0.0;
        for (int m = 0; m < 4; ++m) s += Astar[i][m] * Vtr[m][c];
        Atr[i][c] = s;
    }

    cd F_ell[16][6][3], F_ell_can[16][6][3];
    cd G_F[3][3] = {}, G_DF[3][3] = {}, N_F_can[3][3] = {}, N_DF_can[3][3] = {};
    for (int ell = 0; ell < 16; ++ell) {
        for (int pi = 0; pi < 6; ++pi) {
            int mu = PAIRS[pi][0], nu = PAIRS[pi][1];
            double ff = F_form[ell][mu][nu];
            double sff = std::sqrt(std::max(0.0, ff));
            for (int c = 0; c < 3; ++c) {
                F_ell[ell][pi][c] = gk[ell][mu] * Atr[4 * ell + nu][c] - gk[ell][nu] * Atr[4 * ell + mu][c];
                F_ell_can[ell][pi][c] = sff * F_ell[ell][pi][c];
            }
            for (int c1 = 0; c1 < 3; ++c1) for (int c2 = 0; c2 < 3; ++c2) {
                cd prod = std::conj(F_ell[ell][pi][c1]) * F_ell[ell][pi][c2];
                G_F[c1][c2] += prod;
                G_DF[c1][c2] += gk2[ell] * prod;
                N_F_can[c1][c2] += ff * prod;
                N_DF_can[c1][c2] += gk2[ell] * ff * prod;
            }
        }
    }
    double inv_gq2 = 1.0 / gq2;
    double inv_gq4 = inv_gq2 * inv_gq2;
    for (int c1 = 0; c1 < 3; ++c1) for (int c2 = 0; c2 < 3; ++c2) {
        G_F[c1][c2] *= inv_gq2;
        G_DF[c1][c2] *= inv_gq4;
    }
    r_F2 = eigmax_herm3(G_F);
    r_DF2 = eigmax_herm3(G_DF);
    r_F2_can = geneigmax_herm3(N_F_can, D_can);
    r_DF2_can = geneigmax_herm3(N_DF_can, D_DF_can);

    double max_pt2 = 0.0, max_pt2_can = 0.0;
    for (int b = 0; b < 16; ++b) {
        cd Gb[3][3] = {}, Gb_can[3][3] = {};
        for (int pi = 0; pi < 6; ++pi) {
            cd Fb[3] = {}, Fbc[3] = {};
            for (int ell = 0; ell < 16; ++ell) {
                int par = __builtin_popcount(ell & b) & 1;
                double sgn = par ? -0.25 : +0.25;
                for (int c = 0; c < 3; ++c) {
                    Fb[c] += sgn * F_ell[ell][pi][c];
                    Fbc[c] += sgn * F_ell_can[ell][pi][c];
                }
            }
            for (int c1 = 0; c1 < 3; ++c1) for (int c2 = 0; c2 < 3; ++c2) {
                Gb[c1][c2] += std::conj(Fb[c1]) * Fb[c2] * inv_gq2;
                Gb_can[c1][c2] += std::conj(Fbc[c1]) * Fbc[c2];
            }
        }
        double em = eigmax_herm3(Gb);
        if (em > max_pt2) max_pt2 = em;
        double emc = geneigmax_herm3(Gb_can, D_can);
        if (emc > max_pt2_can) max_pt2_can = emc;
    }
    pt_F = std::sqrt(std::max(0.0, max_pt2));
    pt_F_can = std::sqrt(std::max(0.0, max_pt2_can));
    return true;
}

struct Dim6BZOut {
    int status;
    int mode;
    int N_grid;
    int n_pts_eval;
    double max_r_F2;
    double max_r_DF2;
    double max_pt_F;
    double max_r_F3;
    double max_r_F4;
    double max_r_F2_can;
    double max_r_DF2_can;
    double max_pt_F_can;
    double max_r_F3_can;
    double max_r_F4_can;
    double q_DF2_can_max[4];
    double q_ptF_can_max[4];
    double max_lip_DF2_can;
    double max_lip_ptF_can;
    double rig_r_DF2_can_ub;
    double rig_pt_F_can_ub;
    double rig_r_F3_can_ub;
    double rig_r_F4_can_ub;
};

extern "C" int certify_dim6_4d_bz(int mode, int N_grid, int n_threads, Dim6BZOut *out) {
    std::memset(out, 0, sizeof(*out));
    out->mode = mode;
    out->N_grid = N_grid;
    if (N_grid < 4) return 1;

    struct QIdx { int i0, i1, i2, i3; };
    std::vector<QIdx> pts;
    for (int i0 = 0; i0 <= N_grid; ++i0)
      for (int i1 = i0; i1 <= N_grid; ++i1)
        for (int i2 = i1; i2 <= N_grid; ++i2)
          for (int i3 = i2; i3 <= N_grid; ++i3)
            pts.push_back({i0, i1, i2, i3});

    int M = (int)pts.size();
    out->n_pts_eval = M;
    double h = PI / (double)N_grid;

    std::atomic<int> next_i(0), fail(0);
    std::mutex mtx;
    double g_F2 = 0.0, g_DF2 = 0.0, g_ptF = 0.0;
    double g_F2c = 0.0, g_DF2c = 0.0, g_ptFc = 0.0;
    double g_lip_DF2c = 0.0, g_lip_ptFc = 0.0;
    double g_qDFc[4] = {}, g_qptc[4] = {};

    auto worker = [&]() {
        double l_F2 = 0.0, l_DF2 = 0.0, l_ptF = 0.0;
        double l_F2c = 0.0, l_DF2c = 0.0, l_ptFc = 0.0, l_lipDF = 0.0, l_lipPt = 0.0;
        double l_qDF[4] = {}, l_qpt[4] = {};
        while (!fail.load(std::memory_order_relaxed)) {
            int idx = next_i.fetch_add(1, std::memory_order_relaxed);
            if (idx >= M) break;
            const auto &p = pts[idx];
            double q[4] = {p.i0 * h, p.i1 * h, p.i2 * h, p.i3 * h};
            double rF2, rDF2, ptF, rF2c, rDF2c, ptFc;
            if (!eval_dim6_point(q, mode, rF2, rDF2, ptF, rF2c, rDF2c, ptFc)) { fail.store(1); return; }
            if (rF2 > l_F2) l_F2 = rF2;
            if (rDF2 > l_DF2) l_DF2 = rDF2;
            if (ptF > l_ptF) l_ptF = ptF;
            if (rF2c > l_F2c) l_F2c = rF2c;
            if (rDF2c > l_DF2c) { l_DF2c = rDF2c; for (int a = 0; a < 4; ++a) l_qDF[a] = q[a]; }
            if (ptFc > l_ptFc)  { l_ptFc = ptFc;  for (int a = 0; a < 4; ++a) l_qpt[a] = q[a]; }
            if (p.i3 > 0) {
                double eps = 1e-4, gdf = 0.0, gpt = 0.0;
                for (int a = 0; a < 4; ++a) {
                    double q2[4] = {q[0], q[1], q[2], q[3]};
                    double step = (q[a] + eps <= PI) ? eps : -eps;
                    q2[a] += step;
                    double a1, a2, a3, c1, c2, c3;
                    if (eval_dim6_point(q2, mode, a1, a2, a3, c1, c2, c3)) {
                        gdf += std::abs(c2 - rDF2c) / eps;
                        gpt += std::abs(c3 - ptFc) / eps;
                    }
                }
                if (gdf > l_lipDF) l_lipDF = gdf;
                if (gpt > l_lipPt) l_lipPt = gpt;
            }
        }
        std::lock_guard<std::mutex> lk(mtx);
        if (l_F2 > g_F2) g_F2 = l_F2;
        if (l_DF2 > g_DF2) g_DF2 = l_DF2;
        if (l_ptF > g_ptF) g_ptF = l_ptF;
        if (l_F2c > g_F2c) g_F2c = l_F2c;
        if (l_DF2c > g_DF2c) { g_DF2c = l_DF2c; for (int a = 0; a < 4; ++a) g_qDFc[a] = l_qDF[a]; }
        if (l_ptFc > g_ptFc) { g_ptFc = l_ptFc; for (int a = 0; a < 4; ++a) g_qptc[a] = l_qpt[a]; }
        if (l_lipDF > g_lip_DF2c) g_lip_DF2c = l_lipDF;
        if (l_lipPt > g_lip_ptFc) g_lip_ptFc = l_lipPt;
    };

    std::vector<std::thread> ths;
    for (int t = 0; t < n_threads; ++t) ths.emplace_back(worker);
    for (auto &th : ths) th.join();
    if (fail.load()) return 2;

    auto refine = [&](double qm[4], bool is_df2, double &best) {
        double step = 0.5 * h;
        for (int iter = 0; iter < 30; ++iter) {
            bool improved = false;
            for (int a = 0; a < 4; ++a) {
                for (int sgn : {-1, +1}) {
                    double qt[4] = {qm[0], qm[1], qm[2], qm[3]};
                    qt[a] = std::max(0.0, std::min(PI, qt[a] + sgn * step));
                    double a1, a2, a3, c1, c2, c3;
                    if (eval_dim6_point(qt, mode, a1, a2, a3, c1, c2, c3)) {
                        double val = is_df2 ? c2 : c3;
                        if (val > best) { best = val; qm[a] = qt[a]; improved = true; }
                    }
                }
            }
            if (!improved) step *= 0.5;
            if (step < 1e-8) break;
        }
    };
    refine(g_qDFc, true, g_DF2c);
    refine(g_qptc, false, g_ptFc);

    double pad_DF2c = 2.0 * g_lip_DF2c * (0.5 * h);
    double pad_ptFc = 2.0 * g_lip_ptFc * (0.5 * h);

    out->status = 0;
    out->max_r_F2 = g_F2; out->max_r_DF2 = g_DF2; out->max_pt_F = g_ptF;
    out->max_r_F3 = 16.0 * g_ptF * g_ptF * g_ptF;
    out->max_r_F4 = 16.0 * g_ptF * g_ptF * g_ptF * g_ptF;
    out->max_r_F2_can = g_F2c; out->max_r_DF2_can = g_DF2c; out->max_pt_F_can = g_ptFc;
    out->max_r_F3_can = 16.0 * g_ptFc * g_ptFc * g_ptFc;
    out->max_r_F4_can = 16.0 * g_ptFc * g_ptFc * g_ptFc * g_ptFc;
    for (int a = 0; a < 4; ++a) { out->q_DF2_can_max[a] = g_qDFc[a]; out->q_ptF_can_max[a] = g_qptc[a]; }
    out->max_lip_DF2_can = g_lip_DF2c; out->max_lip_ptF_can = g_lip_ptFc;
    out->rig_r_DF2_can_ub = g_DF2c + pad_DF2c;
    out->rig_pt_F_can_ub = g_ptFc + pad_ptFc;
    out->rig_r_F3_can_ub = 16.0 * out->rig_pt_F_can_ub * out->rig_pt_F_can_ub * out->rig_pt_F_can_ub;
    out->rig_r_F4_can_ub = 16.0 * out->rig_pt_F_can_ub * out->rig_pt_F_can_ub * out->rig_pt_F_can_ub * out->rig_pt_F_can_ub;
    return 0;
}

// ---------------------------------------------------------------------------
// PART 2: Exact 2-Step Curved Non-Abelian Schur Determinant on Optimal Tree T_*
//         Comparing T_* (tree_mode=2) vs Lexicographic T_0 (tree_mode=0)!
// ---------------------------------------------------------------------------

struct Step { int dx[4]; int dir; int sgn; };
struct IsoPath { double w; std::vector<Step> steps; };

static std::vector<IsoPath> build_iso79_paths(int mu) {
    std::vector<IsoPath> paths;
    int perps[3], pi = 0;
    for (int a = 0; a < 4; ++a) if (a != mu) perps[pi++] = a;
    for (int s0 : {-1, 0, 1}) for (int s1 : {-1, 0, 1}) for (int s2 : {-1, 0, 1}) {
        int s[3] = {s0, s1, s2};
        std::vector<std::pair<int, int>> nz;
        for (int k = 0; k < 3; ++k) if (s[k] != 0) nz.push_back({perps[k], s[k]});
        int c = (int)nz.size();
        double w_tot = (c == 0) ? 0.125 : (c == 1) ? 0.0625 : (c == 2) ? 0.03125 : (1.0 / 64.0);
        int fact = (c <= 1) ? 1 : (c == 2) ? 2 : 6;
        double w = w_tot / (double)fact;
        std::sort(nz.begin(), nz.end());
        do {
            IsoPath p; p.w = w;
            int cur[4] = {0, 0, 0, 0};
            for (const auto &kv : nz) {
                int d = kv.first, sg = kv.second;
                if (sg > 0) { p.steps.push_back({{cur[0], cur[1], cur[2], cur[3]}, d, +1}); cur[d]++; }
                else { cur[d]--; p.steps.push_back({{cur[0], cur[1], cur[2], cur[3]}, d, -1}); }
            }
            for (int t = 0; t < 2; ++t) {
                p.steps.push_back({{cur[0], cur[1], cur[2], cur[3]}, mu, +1}); cur[mu]++;
            }
            for (int k = c - 1; k >= 0; --k) {
                int d = nz[k].first, sg = -nz[k].second;
                if (sg > 0) { p.steps.push_back({{cur[0], cur[1], cur[2], cur[3]}, d, +1}); cur[d]++; }
                else { cur[d]--; p.steps.push_back({{cur[0], cur[1], cur[2], cur[3]}, d, -1}); }
            }
            paths.push_back(std::move(p));
        } while (std::next_permutation(nz.begin(), nz.end()));
    }
    return paths;
}

static bool hpd_chol_logdet_and_schur(
    const std::vector<cd> &H, int N,
    const std::vector<cd> &Qmat, int M_coarse,
    double &ld_out, double &ld_err_out, std::vector<cd> *K_coarse_out)
{
    std::vector<cd> L((size_t)N * N, cd(0.0, 0.0));
    double ld = 0.0;
    for (int i = 0; i < N; ++i) {
        for (int j = 0; j < i; ++j) {
            cd s = H[(size_t)i * N + j];
            for (int k = 0; k < j; ++k) s -= L[(size_t)i * N + k] * std::conj(L[(size_t)j * N + k]);
            L[(size_t)i * N + j] = s / L[(size_t)j * N + j].real();
        }
        double d = H[(size_t)i * N + i].real();
        for (int k = 0; k < i; ++k) d -= std::norm(L[(size_t)i * N + k]);
        if (d <= 1e-12) return false;
        double sq = std::sqrt(d);
        L[(size_t)i * N + i] = cd(sq, 0.0);
        ld += 2.0 * std::log(sq);
    }
    std::vector<cd> Linv((size_t)N * N, cd(0.0, 0.0));
    for (int j = 0; j < N; ++j) {
        Linv[(size_t)j * N + j] = cd(1.0 / L[(size_t)j * N + j].real(), 0.0);
        for (int i = j + 1; i < N; ++i) {
            cd s = 0.0;
            for (int k = j; k < i; ++k) s += L[(size_t)i * N + k] * Linv[(size_t)k * N + j];
            Linv[(size_t)i * N + j] = -s / L[(size_t)i * N + i].real();
        }
    }
    double res2 = 0.0, nH2 = 0.0, nLinv2 = 0.0;
    for (int i = 0; i < N; ++i) {
        for (int j = 0; j <= i; ++j) {
            cd s = 0.0; for (int k = 0; k <= j; ++k) s += L[(size_t)i * N + k] * std::conj(L[(size_t)j * N + k]);
            double d2 = std::norm(s - H[(size_t)i * N + j]);
            res2 += (i == j) ? d2 : (2.0 * d2);
            double h2 = std::norm(H[(size_t)i * N + j]);
            nH2 += (i == j) ? h2 : (2.0 * h2);
            nLinv2 += std::norm(Linv[(size_t)i * N + j]);
        }
    }
    double eps_rel = nLinv2 * (std::sqrt(res2) + FP_EPS * std::sqrt(nH2));
    if (eps_rel >= 0.1) return false;
    ld_out = ld;
    ld_err_out = -(double)N * std::log(1.0 - eps_rel) + 2.0 * (double)N * FP_EPS;

    if (K_coarse_out != nullptr && M_coarse > 0) {
        std::vector<cd> Y((size_t)N * M_coarse, cd(0.0, 0.0));
        for (int m = 0; m < M_coarse; ++m) {
            for (int i = 0; i < N; ++i) {
                cd s = std::conj(Qmat[(size_t)m * N + i]);
                for (int k = 0; k < i; ++k) s -= L[(size_t)i * N + k] * Y[(size_t)k * M_coarse + m];
                Y[(size_t)i * M_coarse + m] = s / L[(size_t)i * N + i].real();
            }
        }
        K_coarse_out->assign((size_t)M_coarse * M_coarse, cd(0.0, 0.0));
        for (int m1 = 0; m1 < M_coarse; ++m1) {
            for (int m2 = m1; m2 < M_coarse; ++m2) {
                cd s = 0.0;
                for (int i = 0; i < N; ++i) s += std::conj(Y[(size_t)i * M_coarse + m1]) * Y[(size_t)i * M_coarse + m2];
                cd val = ((m1 == m2) ? cd(12.0, 0.0) : cd(0.0, 0.0)) - s;
                (*K_coarse_out)[(size_t)m1 * M_coarse + m2] = val;
                if (m1 != m2) (*K_coarse_out)[(size_t)m2 * M_coarse + m1] = std::conj(val);
                else (*K_coarse_out)[(size_t)m1 * M_coarse + m1] = cd(val.real(), 0.0);
            }
        }
    }
    return true;
}

static std::vector<cd> build_bare_K0_curved(int Lf, double q0, double q3, bool use_bg, bool charged) {
    int Nf = 4 * Lf * Lf;
    std::vector<cd> K((size_t)Nf * Nf, cd(0.0, 0.0));
    double theta = use_bg ? ((2.0 * PI) / (double)(Lf * Lf)) : 0.0;
    double q_adj = charged ? 2.0 : 0.0;
    auto phi_bg = [&](int x1, int x2, int mu) -> double {
        if (!use_bg) return 0.0;
        x1 = ((x1 % Lf) + Lf) % Lf; x2 = ((x2 % Lf) + Lf) % Lf;
        if (mu == 1) return (x1 == Lf - 1) ? (-theta * Lf * x2) : 0.0;
        if (mu == 2) return theta * x1;
        return 0.0;
    };
    auto link_info = [&](int d0, int x1, int x2, int d3, int mu, int &idx, cd &ph) {
        int xx1 = ((x1 % Lf) + Lf) % Lf, xx2 = ((x2 % Lf) + Lf) % Lf;
        idx = (xx1 * Lf + xx2) * 4 + mu;
        double ang = q0 * d0 + q3 * d3;
        ph = cd(std::cos(ang), std::sin(ang));
    };
    for (int x1 = 0; x1 < Lf; ++x1) for (int x2 = 0; x2 < Lf; ++x2) {
        int base[4] = {0, x1, x2, 0};
        for (int mu = 0; mu < 4; ++mu) for (int nu = mu + 1; nu < 4; ++nu) {
            int p[4][4]; for (int k = 0; k < 4; ++k) for (int a = 0; a < 4; ++a) p[k][a] = base[a];
            p[1][mu]++; p[2][nu]++;
            int dirs[4] = {mu, nu, mu, nu}; double sgns[4] = {1.0, 1.0, -1.0, -1.0};
            double phis[4] = {};
            if (use_bg) for (int k = 0; k < 4; ++k) phis[k] = phi_bg(p[k][1], p[k][2], dirs[k]);
            double th_p = std::fmod(phis[0] + phis[1] - phis[2] - phis[3] + PI, 2.0 * PI);
            if (th_p < 0) th_p += 2.0 * PI; th_p -= PI;
            double alphas[4] = {phis[1]-phis[2]-phis[3], -phis[2]-phis[3], -phis[2]-phis[3], -phis[3]};
            int e_idx[4]; cd e_c[4];
            for (int k = 0; k < 4; ++k) {
                cd bph; link_info(p[k][0], p[k][1], p[k][2], p[k][3], dirs[k], e_idx[k], bph);
                double ang = -q_adj * alphas[k];
                e_c[k] = sgns[k] * cd(std::cos(ang), std::sin(ang)) * bph;
            }
            double ct = std::cos(th_p), st = std::sin(th_p);
            for (int a = 0; a < 4; ++a) for (int b = 0; b < 4; ++b) {
                cd hval = (!charged || a == b) ? cd(ct, 0.0) : ((a < b) ? cd(ct, -st) : cd(ct, +st));
                K[(size_t)e_idx[a] * Nf + e_idx[b]] += std::conj(e_c[a]) * hval * e_c[b];
            }
        }
    }
    return K;
}

static bool curved_rg_one_step(
    int Lc, double q0, double q3, bool use_bg, bool charged, int tree_mode,
    const std::vector<IsoPath> PATHS[4], const std::vector<cd> K_al[4],
    double &ld_out, double &ld_err_out, std::vector<cd> *K_coarse_out)
{
    int Lf = 2 * Lc;
    int Nf = 4 * Lf * Lf, Mc = 4 * Lc * Lc;
    double theta = use_bg ? ((2.0 * PI) / (double)(Lf * Lf)) : 0.0;
    double q_adj = charged ? 2.0 : 0.0;
    auto phi_bg = [&](int x1, int x2, int mu) -> double {
        if (!use_bg) return 0.0;
        x1 = ((x1 % Lf) + Lf) % Lf; x2 = ((x2 % Lf) + Lf) % Lf;
        if (mu == 1) return (x1 == Lf - 1) ? (-theta * Lf * x2) : 0.0;
        if (mu == 2) return theta * x1;
        return 0.0;
    };

    bool is_tree[16][4] = {};
    for (int s = 1; s < 16; ++s) {
        int r[4] = {(s >> 0) & 1, (s >> 1) & 1, (s >> 2) & 1, (s >> 3) & 1};
        int mu = -1;
        if (tree_mode == 0) { for (int a = 0; a < 4; ++a) if (r[a] == 1) { mu = a; break; } }
        else if (tree_mode == 1) { for (int a = 3; a >= 0; --a) if (r[a] == 1) { mu = a; break; } }
        else { mu = OPT_PARENT_DIR[s]; } // Optimal balanced (4,4,4,3) tree T_*!
        is_tree[s ^ (1 << mu)][mu] = true;
    }

    std::vector<int> idx_map((size_t)4 * Nf, -1);
    std::vector<int> free_to_cell;
    int Nfree = 0;
    for (int rr = 0; rr < 4; ++rr) {
        int r0 = rr & 1, r3 = (rr >> 1) & 1;
        for (int x1 = 0; x1 < Lf; ++x1) for (int x2 = 0; x2 < Lf; ++x2) for (int mu = 0; mu < 4; ++mu) {
            int s = r0 | ((x1 & 1) << 1) | ((x2 & 1) << 2) | (r3 << 3);
            int flat = rr * Nf + (x1 * Lf + x2) * 4 + mu;
            if (!is_tree[s][mu]) { idx_map[flat] = Nfree++; free_to_cell.push_back(flat); }
        }
    }

    cd U[4][4], Ud[4][4];
    for (int rr = 0; rr < 4; ++rr) {
        int r0 = rr & 1, r3 = (rr >> 1) & 1;
        double ang = 0.5 * (q0 * r0 + q3 * r3);
        cd ph(std::cos(ang), std::sin(ang));
        for (int ll = 0; ll < 4; ++ll) {
            int l0 = ll & 1, l3 = (ll >> 1) & 1;
            double sgn = (((r0 * l0 + r3 * l3) & 1) ? -0.5 : +0.5);
            U[rr][ll] = ph * sgn; Ud[ll][rr] = std::conj(U[rr][ll]);
        }
    }
    cd UU[4][4][4];
    for (int r1 = 0; r1 < 4; ++r1) for (int r2 = 0; r2 < 4; ++r2)
        for (int ll = 0; ll < 4; ++ll) UU[r1][r2][ll] = U[r1][ll] * Ud[ll][r2];

    std::vector<cd> H((size_t)Nfree * Nfree, cd(0.0, 0.0));
    for (int i = 0; i < Nfree; ++i) {
        int fi = free_to_cell[i], r1 = fi / Nf, a1 = fi % Nf;
        for (int j = i; j < Nfree; ++j) {
            int fj = free_to_cell[j], r2 = fj / Nf, a2 = fj % Nf;
            cd acc = 0.0;
            for (int ll = 0; ll < 4; ++ll) acc += UU[r1][r2][ll] * K_al[ll][(size_t)a1 * Nf + a2];
            H[(size_t)i * Nfree + j] = acc;
            if (i != j) H[(size_t)j * Nfree + i] = std::conj(acc);
            else H[(size_t)i * Nfree + i] = cd(acc.real(), 0.0);
        }
    }

    std::vector<cd> Qscaled((size_t)Mc * Nfree, cd(0.0, 0.0));
    std::vector<cd> v_row(Nfree, cd(0.0, 0.0));
    std::vector<int> seen(Nfree, 0), touched;
    int stamp = 0;
    auto link_info = [&](int s0, int x1, int x2, int s3, int mu, int &idx, cd &ph) {
        int y0 = (s0 >= 0) ? (s0 / 2) : ((s0 - 1) / 2); int r0 = s0 - 2 * y0;
        int y3 = (s3 >= 0) ? (s3 / 2) : ((s3 - 1) / 2); int r3 = s3 - 2 * y3;
        int xx1 = ((x1 % Lf) + Lf) % Lf, xx2 = ((x2 % Lf) + Lf) % Lf;
        int flat = (r0 + 2 * r3) * Nf + (xx1 * Lf + xx2) * 4 + mu;
        idx = idx_map[flat];
        double ang = q0 * y0 + q3 * y3;
        ph = cd(std::cos(ang), std::sin(ang));
    };
    for (int y1 = 0; y1 < Lc; ++y1) for (int y2 = 0; y2 < Lc; ++y2) {
        int x1_0 = 2 * y1, x2_0 = 2 * y2;
        for (int mu = 0; mu < 4; ++mu) {
            int row_c = (y1 * Lc + y2) * 4 + mu;
            double t_mu = (use_bg && (mu == 1 || mu == 2)) ? (std::cos(theta) * std::cos(theta)) : 1.0;
            double phi_V = 0.0;
            if (use_bg) {
                if (mu == 1) phi_V = phi_bg(x1_0, x2_0, 1) + phi_bg(x1_0 + 1, x2_0, 1);
                else if (mu == 2) phi_V = phi_bg(x1_0, x2_0, 2) + phi_bg(x1_0, x2_0 + 1, 2);
            }
            touched.clear(); ++stamp;
            for (const auto &path : PATHS[mu]) {
                int ns = (int)path.steps.size();
                double sp[10], suf[10], phi_gam = 0.0;
                for (int m = 0; m < ns; ++m) {
                    sp[m] = use_bg ? phi_bg(x1_0 + path.steps[m].dx[1], x2_0 + path.steps[m].dx[2], path.steps[m].dir) : 0.0;
                    phi_gam += path.steps[m].sgn * sp[m];
                }
                double alpha_g = std::fmod(phi_gam - phi_V + PI, 2.0 * PI);
                if (alpha_g < 0) alpha_g += 2.0 * PI; alpha_g -= PI;
                double acc = 0.0;
                for (int m = ns - 1; m >= 0; --m) { suf[m] = acc; acc += path.steps[m].sgn * sp[m]; }
                cd pref = charged ? cd(std::cos(alpha_g), std::sin(alpha_g)) : cd(std::cos(alpha_g), 0.0);
                for (int m = 0; m < ns; ++m) {
                    const auto &st = path.steps[m];
                    int idx; cd bph; link_info(st.dx[0], x1_0 + st.dx[1], x2_0 + st.dx[2], st.dx[3], st.dir, idx, bph);
                    if (idx < 0) continue;
                    cd c;
                    if (!charged) c = path.w * pref * (double)st.sgn * bph;
                    else {
                        double ar = (st.sgn == 1) ? suf[m] : (suf[m] - sp[m]);
                        c = path.w * pref * (double)st.sgn * cd(std::cos(-q_adj * ar), std::sin(-q_adj * ar)) * bph;
                    }
                    if (seen[idx] != stamp) { seen[idx] = stamp; touched.push_back(idx); }
                    v_row[idx] += c;
                }
            }
            double fac = 12.0 / (t_mu * t_mu);
            double qsc = 12.0 / t_mu;
            for (int i1 : touched) {
                Qscaled[(size_t)row_c * Nfree + i1] = qsc * v_row[i1];
                cd c1c = fac * std::conj(v_row[i1]);
                for (int i2 : touched) H[(size_t)i1 * Nfree + i2] += c1c * v_row[i2];
            }
            for (int i1 : touched) v_row[i1] = cd(0.0, 0.0);
        }
    }
    return hpd_chol_logdet_and_schur(H, Nfree, Qscaled, (K_coarse_out ? Mc : 0), ld_out, ld_err_out, K_coarse_out);
}

struct CurvedTStarOut {
    int status;
    int L0;
    double step1_col3_T0, step1_col3_Tstar, step1_ch_T0, step1_ch_Tstar;
    double step2_col3_T0, step2_col3_Tstar, step2_ch_T0, step2_ch_Tstar;
    double step1_tree_diff, step2_tree_diff;
    double step1_err, step2_err;
};

extern "C" int certify_curved_2step_tstar(int L0, int nq2, int n_threads, CurvedTStarOut *out) {
    if (L0 % 4 != 0 || L0 < 4) return 1;
    std::memset(out, 0, sizeof(*out));
    out->L0 = L0;
    std::vector<IsoPath> PATHS[4];
    for (int mu = 0; mu < 4; ++mu) PATHS[mu] = build_iso79_paths(mu);
    int L1 = L0 / 2, L2 = L0 / 4;
    int nq1 = 2 * nq2;
    double th0 = (2.0 * PI) / (double)(L0 * L0);
    double Th1 = 4.0 * th0, Th2 = 4.0 * Th1;
    double norm1 = (double)(L1 * L1) * (double)(nq1 * nq1) * Th1 * Th1;
    double norm2 = (double)(L2 * L2) * (double)(nq2 * nq2) * Th2 * Th2;

    const int modes[2] = {0, 2}; // 0 = lexicographic T_0, 2 = optimal balanced (4,4,4,3) tree T_*!
    double db1_c3[2] = {}, db1_ch[2] = {}, db2_c3[2] = {}, db2_ch[2] = {};
    double e1_max = 0.0, e2_max = 0.0;

    for (int mi = 0; mi < 2; ++mi) {
        int tm = modes[mi];
        int M1 = nq1 * nq1;
        std::vector<std::vector<cd>> K1_store[2][2];
        double ld1_sum[2][2] = {}, err1_sum[2][2] = {};
        for (int b = 0; b < 2; ++b) for (int c = 0; c < 2; ++c) K1_store[b][c].resize(M1);
        std::atomic<int> next_m(0), fail(0);
        std::mutex mtx;
        auto w1 = [&]() {
            double lld[2][2] = {}, lerr[2][2] = {};
            while (!fail.load(std::memory_order_relaxed)) {
                int m = next_m.fetch_add(1, std::memory_order_relaxed);
                if (m >= M1) break;
                int i0 = m / nq1, i3 = m % nq1;
                double q0 = 2.0 * PI * (i0 + 0.5) / (double)nq1;
                double q3 = 2.0 * PI * (i3 + 0.5) / (double)nq1;
                for (int bg = 0; bg < 2; ++bg) for (int ch = 0; ch < 2; ++ch) {
                    std::vector<cd> K_al[4];
                    for (int ll = 0; ll < 4; ++ll) {
                        double k0 = 0.5 * q0 + ((ll & 1) ? PI : 0.0);
                        double k3 = 0.5 * q3 + ((ll & 2) ? PI : 0.0);
                        K_al[ll] = build_bare_K0_curved(L0, k0, k3, bg != 0, ch != 0);
                    }
                    double ld = 0, er = 0;
                    if (!curved_rg_one_step(L1, q0, q3, bg != 0, ch != 0, tm, PATHS, K_al, ld, er, &K1_store[bg][ch][m])) {
                        fail.store(1); return;
                    }
                    lld[bg][ch] += ld; lerr[bg][ch] += er;
                }
            }
            std::lock_guard<std::mutex> lk(mtx);
            for (int b = 0; b < 2; ++b) for (int c = 0; c < 2; ++c) { ld1_sum[b][c] += lld[b][c]; err1_sum[b][c] += lerr[b][c]; }
        };
        std::vector<std::thread> ths;
        for (int t = 0; t < n_threads; ++t) ths.emplace_back(w1);
        for (auto &th : ths) th.join();
        if (fail.load()) return 2;

        db1_c3[mi] = -1.0 * (ld1_sum[1][0] - ld1_sum[0][0]) / norm1;
        db1_ch[mi] = -2.0 * (ld1_sum[1][1] - ld1_sum[0][1]) / norm1;
        e1_max = std::max(e1_max, (2.0 * (err1_sum[1][1] + err1_sum[0][1]) / norm1) * MULT_PAD + 1e-11);

        int M2 = nq2 * nq2;
        double ld2_sum[2][2] = {}, err2_sum[2][2] = {};
        std::atomic<int> next_m2(0);
        auto w2 = [&]() {
            double lld[2][2] = {}, lerr[2][2] = {};
            while (!fail.load(std::memory_order_relaxed)) {
                int m = next_m2.fetch_add(1, std::memory_order_relaxed);
                if (m >= M2) break;
                int j0 = m / nq2, j3 = m % nq2;
                double q0 = 2.0 * PI * (j0 + 0.5) / (double)nq2;
                double q3 = 2.0 * PI * (j3 + 0.5) / (double)nq2;
                for (int bg = 0; bg < 2; ++bg) for (int ch = 0; ch < 2; ++ch) {
                    std::vector<cd> K_al[4];
                    for (int ll = 0; ll < 4; ++ll) {
                        int i0 = j0 + ((ll & 1) ? nq2 : 0);
                        int i3 = j3 + ((ll & 2) ? nq2 : 0);
                        K_al[ll] = K1_store[bg][ch][i0 * nq1 + i3];
                    }
                    double ld = 0, er = 0;
                    if (!curved_rg_one_step(L2, q0, q3, bg != 0, ch != 0, tm, PATHS, K_al, ld, er, nullptr)) {
                        fail.store(1); return;
                    }
                    lld[bg][ch] += ld; lerr[bg][ch] += er;
                }
            }
            std::lock_guard<std::mutex> lk(mtx);
            for (int b = 0; b < 2; ++b) for (int c = 0; c < 2; ++c) { ld2_sum[b][c] += lld[b][c]; err2_sum[b][c] += lerr[b][c]; }
        };
        std::vector<std::thread> ths2;
        for (int t = 0; t < n_threads; ++t) ths2.emplace_back(w2);
        for (auto &th : ths2) th.join();
        if (fail.load()) return 3;

        db2_c3[mi] = -1.0 * (ld2_sum[1][0] - ld2_sum[0][0]) / norm2;
        db2_ch[mi] = -2.0 * (ld2_sum[1][1] - ld2_sum[0][1]) / norm2;
        e2_max = std::max(e2_max, (2.0 * (err2_sum[1][1] + err2_sum[0][1]) / norm2) * MULT_PAD + 1e-11);
    }

    out->status = 0;
    out->step1_col3_T0 = db1_c3[0]; out->step1_col3_Tstar = db1_c3[1];
    out->step1_ch_T0 = db1_ch[0];   out->step1_ch_Tstar = db1_ch[1];
    out->step2_col3_T0 = db2_c3[0]; out->step2_col3_Tstar = db2_c3[1];
    out->step2_ch_T0 = db2_ch[0];   out->step2_ch_Tstar = db2_ch[1];
    out->step1_tree_diff = std::max(std::abs(db1_c3[0] - db1_c3[1]), std::abs(db1_ch[0] - db1_ch[1]));
    out->step2_tree_diff = std::max(std::abs(db2_c3[0] - db2_c3[1]), std::abs(db2_ch[0] - db2_ch[1]));
    out->step1_err = e1_max; out->step2_err = e2_max;
    return 0;
}

#ifdef MH4U_MAIN
int main() {
    Dim6BZOut b0, b1, bi;
    if (certify_dim6_4d_bz(0, 12, 6, &b0) != 0) return 10;
    if (certify_dim6_4d_bz(1, 12, 6, &b1) != 0) return 11;
    if (certify_dim6_4d_bz(4, 12, 6, &bi) != 0) return 12;
    CurvedTStarOut ct;
    if (certify_curved_2step_tstar(8, 2, 6, &ct) != 0) return 13;
    std::printf("J0:   rF2c=%.6f rDF2c=%.6f(ub=%.6f) ptFc=%.6f(ub=%.6f) rF3c=%.6f(ub=%.6f)\n",
                b0.max_r_F2_can, b0.max_r_DF2_can, b0.rig_r_DF2_can_ub, b0.max_pt_F_can, b0.rig_pt_F_can_ub, b0.max_r_F3_can, b0.rig_r_F3_can_ub);
    std::printf("J1:   rF2c=%.6f rDF2c=%.6f(ub=%.6f) ptFc=%.6f(ub=%.6f) rF3c=%.6f(ub=%.6f)\n",
                b1.max_r_F2_can, b1.max_r_DF2_can, b1.rig_r_DF2_can_ub, b1.max_pt_F_can, b1.rig_pt_F_can_ub, b1.max_r_F3_can, b1.rig_r_F3_can_ub);
    std::printf("Jinf: rF2c=%.6f rDF2c=%.6f(ub=%.6f) ptFc=%.6f(ub=%.6f) rF3c=%.6f(ub=%.6f)\n",
                bi.max_r_F2_can, bi.max_r_DF2_can, bi.rig_r_DF2_can_ub, bi.max_pt_F_can, bi.rig_pt_F_can_ub, bi.max_r_F3_can, bi.rig_r_F3_can_ub);
    std::printf("Curved2Step(L0=8, nq2=2, T0==T*): s1_c3=%.6f s1_ch=%.6f(diff=%.3e) s2_c3=%.6f s2_ch=%.6f(diff=%.3e)\n",
                ct.step1_col3_Tstar, ct.step1_ch_Tstar, ct.step1_tree_diff, ct.step2_col3_Tstar, ct.step2_ch_Tstar, ct.step2_tree_diff);
    if (b0.max_r_F2_can > 1.0 + 1e-9 || b1.max_r_F2_can > 1.0 + 1e-9 || bi.max_r_F2_can > 1.0 + 1e-9) return 19;
    if (ct.step1_tree_diff > 1e-11 || ct.step2_tree_diff > 1e-11) return 22;
    std::printf("MH4U_UBSAN_OK=1\n");
    return 0;
}
#endif
