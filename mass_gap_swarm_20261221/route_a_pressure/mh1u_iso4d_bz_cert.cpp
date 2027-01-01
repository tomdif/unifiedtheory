
#include <array>
#include <cassert>
#include <cmath>
#include <complex>
#include <iostream>
#include <vector>
using namespace std;
using C = complex<double>;
using Mat64 = array<array<C, 64>, 64>;

static constexpr int PL_AX[6][2] = {{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}};
static int SIGS[16][4];
static double P15[16][16];

struct Path79 {
    int len;
    int dirs[3];
    int sgns[3];
    double wt;
};
static vector<Path79> SYM_ISO[4];
static double M2[4][4];
static double LAM_TARGET = 1.60;

static void init_tables() {
    for (int s = 0; s < 16; ++s) {
        SIGS[s][0] = (s >> 3) & 1;
        SIGS[s][1] = (s >> 2) & 1;
        SIGS[s][2] = (s >> 1) & 1;
        SIGS[s][3] = s & 1;
    }
    for (int i = 0; i < 16; ++i)
        for (int j = 0; j < 16; ++j)
            P15[i][j] = ((i == j) ? 1.0 : 0.0) - 1.0 / 16.0;
    for (int mu = 0; mu < 4; ++mu) {
        int ax[3], k = 0;
        for (int d = 0; d < 4; ++d) if (d != mu) ax[k++] = d;
        SYM_ISO[mu].push_back({0, {0,0,0}, {0,0,0}, 1.0/8.0});
        for (int i = 0; i < 3; ++i)
            for (int s : {-1, 1})
                SYM_ISO[mu].push_back({1, {ax[i],0,0}, {s,0,0}, 1.0/16.0});
        for (int i = 0; i < 3; ++i)
            for (int j = 0; j < 3; ++j) if (i != j)
                for (int s1 : {-1, 1})
                    for (int s2 : {-1, 1})
                        SYM_ISO[mu].push_back({2, {ax[i],ax[j],0}, {s1,s2,0}, 1.0/64.0});
        int perms[6][3] = {{0,1,2},{0,2,1},{1,0,2},{1,2,0},{2,0,1},{2,1,0}};
        for (int p = 0; p < 6; ++p)
            for (int s1 : {-1, 1})
                for (int s2 : {-1, 1})
                    for (int s3 : {-1, 1})
                        SYM_ISO[mu].push_back({3, {ax[perms[p][0]], ax[perms[p][1]], ax[perms[p][2]]}, {s1,s2,s3}, 1.0/384.0});
        assert(SYM_ISO[mu].size() == 79);
    }
}

static void eval_H_and_dH(const double p[4], Mat64 &H, Mat64 dH[4]) {
    for (int i = 0; i < 64; ++i)
        for (int j = 0; j < 64; ++j) {
            H[i][j] = C(0.0, 0.0);
            for (int a = 0; a < 4; ++a) dH[a][i][j] = C(0.0, 0.0);
        }
    double k_all[16][4];
    C eik[16][4], w[16][4], dw[16][4];
    for (int s = 0; s < 16; ++s) {
        for (int a = 0; a < 4; ++a) {
            double ka = 0.5 * p[a] + M_PI * SIGS[s][a];
            k_all[s][a] = ka;
            double cs = cos(ka), sn = sin(ka);
            eik[s][a] = C(cs, sn);
            w[s][a] = C(cs - 1.0, sn);
            dw[s][a] = C(-0.5 * sn, 0.5 * cs);
        }
    }
    // 1. Wilson plaquettes (block-diagonal in s)
    for (int s = 0; s < 16; ++s) {
        for (int pk = 0; pk < 6; ++pk) {
            int mu = PL_AX[pk][0], nu = PL_AX[pk][1];
            C f[2] = {-w[s][nu], w[s][mu]};
            C df_mu[2] = {C(0,0), dw[s][mu]};
            C df_nu[2] = {-dw[s][nu], C(0,0)};
            int idx[2] = {4*s + mu, 4*s + nu};
            for (int r1 = 0; r1 < 2; ++r1)
                for (int r2 = 0; r2 < 2; ++r2) {
                    int i1 = idx[r1], i2 = idx[r2];
                    H[i1][i2] += conj(f[r1]) * f[r2];
                    dH[mu][i1][i2] += conj(df_mu[r1]) * f[r2] + conj(f[r1]) * df_mu[r2];
                    dH[nu][i1][i2] += conj(df_nu[r1]) * f[r2] + conj(f[r1]) * df_nu[r2];
                }
        }
    }
    // 2. Odd-site gauge fixing 4 * J_odd J_odd^H
    for (int s1 = 0; s1 < 16; ++s1)
        for (int s2 = 0; s2 < 16; ++s2) {
            double c4 = 4.0 * P15[s1][s2];
            for (int a1 = 0; a1 < 4; ++a1) {
                C w1 = w[s1][a1], dw1 = dw[s1][a1];
                int i1 = 4*s1 + a1;
                for (int a2 = 0; a2 < 4; ++a2) {
                    C w2c = conj(w[s2][a2]), dw2c = conj(dw[s2][a2]);
                    int i2 = 4*s2 + a2;
                    H[i1][i2] += c4 * w1 * w2c;
                    dH[a1][i1][i2] += c4 * dw1 * w2c;
                    dH[a2][i1][i2] += c4 * w1 * dw2c;
                }
            }
        }
    // 3. SYM79_ISO4D polar pin 12 * sum_mu q_mu^* q_mu^T
    for (int mu = 0; mu < 4; ++mu) {
        C S_p[16][4], dS_p[4][16][4], E_e[16], dE_e[4][16];
        for (int s = 0; s < 16; ++s) {
            E_e[s] = C(0,0);
            for (int a = 0; a < 4; ++a) {
                S_p[s][a] = C(0,0); dE_e[a][s] = C(0,0);
                for (int d = 0; d < 4; ++d) dS_p[a][s][d] = C(0,0);
            }
        }
        for (const auto &pt : SYM_ISO[mu]) {
            int off[4] = {0,0,0,0};
            for (int j = 0; j < pt.len; ++j) {
                int d = pt.dirs[j], sgn = pt.sgns[j];
                if (sgn < 0) off[d]--;
                double swt = (sgn > 0) ? pt.wt : -pt.wt;
                for (int s = 0; s < 16; ++s) {
                    double ang = off[0]*k_all[s][0] + off[1]*k_all[s][1] + off[2]*k_all[s][2] + off[3]*k_all[s][3];
                    C term = swt * C(cos(ang), sin(ang));
                    S_p[s][d] += term;
                    C iterm(-term.imag(), term.real());
                    for (int a = 0; a < 4; ++a) if (off[a] != 0) dS_p[a][s][d] += (0.5 * off[a]) * iterm;
                }
                if (sgn > 0) off[d]++;
            }
            for (int s = 0; s < 16; ++s) {
                double ang = off[0]*k_all[s][0] + off[1]*k_all[s][1] + off[2]*k_all[s][2] + off[3]*k_all[s][3];
                C term = pt.wt * C(cos(ang), sin(ang));
                E_e[s] += term;
                C iterm(-term.imag(), term.real());
                for (int a = 0; a < 4; ++a) if (off[a] != 0) dE_e[a][s] += (0.5 * off[a]) * iterm;
            }
        }
        C ep(cos(p[mu]), sin(p[mu]));
        C fac = 0.25 * (C(1.0, 0.0) - ep);
        C dfac = 0.25 * C(sin(p[mu]), -cos(p[mu]));
        C q[64], dq[4][64];
        for (int s = 0; s < 16; ++s) {
            for (int d = 0; d < 4; ++d) {
                int i = 4*s + d;
                q[i] = fac * S_p[s][d];
                for (int a = 0; a < 4; ++a) dq[a][i] = fac * dS_p[a][s][d];
                dq[mu][i] += dfac * S_p[s][d];
            }
            int im = 4*s + mu;
            C f2 = 0.25 * (C(1.0, 0.0) + eik[s][mu]);
            C df2 = 0.25 * dw[s][mu];
            q[im] += E_e[s] * f2;
            for (int a = 0; a < 4; ++a) dq[a][im] += dE_e[a][s] * f2;
            dq[mu][im] += E_e[s] * df2;
        }
        for (int i = 0; i < 64; ++i)
            for (int j = 0; j < 64; ++j) {
                H[i][j] += 12.0 * conj(q[i]) * q[j];
                for (int a = 0; a < 4; ++a)
                    dH[a][i][j] += 12.0 * (conj(dq[a][i]) * q[j] + conj(q[i]) * dq[a][j]);
            }
    }
}

static bool cholesky_cert(const Mat64 &A, double shift) {
    static constexpr double FP_PAD = 1e-6;
    double sh = shift + FP_PAD;
    static double Lr[64][64], Li[64][64];
    for (int i = 0; i < 64; ++i) {
        for (int j = 0; j <= i; ++j) {
            double sr = A[i][j].real() - ((i == j) ? sh : 0.0);
            double si = (i == j) ? 0.0 : A[i][j].imag();
            for (int k = 0; k < j; ++k) {
                sr -= (Lr[i][k]*Lr[j][k] + Li[i][k]*Li[j][k]);
                si -= (Li[i][k]*Lr[j][k] - Lr[i][k]*Li[j][k]);
            }
            if (i == j) {
                if (!(sr > 1e-9)) return false;
                Lr[i][i] = sqrt(sr); Li[i][i] = 0.0;
            } else {
                double inv = 1.0 / Lr[j][j];
                Lr[i][j] = sr * inv; Li[i][j] = si * inv;
            }
        }
    }
    double err2 = 0.0;
    for (int i = 0; i < 64; ++i)
        for (int j = 0; j <= i; ++j) {
            double pr = 0.0, pi = 0.0;
            for (int k = 0; k <= j; ++k) {
                pr += Lr[i][k]*Lr[j][k] + Li[i][k]*Li[j][k];
                pi += Li[i][k]*Lr[j][k] - Lr[i][k]*Li[j][k];
            }
            double dr = (A[i][j].real() - ((i == j) ? sh : 0.0)) - pr;
            double di = ((i == j) ? 0.0 : A[i][j].imag()) - pi;
            err2 += ((i == j) ? 1.0 : 2.0) * (dr*dr + di*di);
        }
    return sqrt(err2) < 0.5 * FP_PAD;
}

struct Box { double c[4], h[4]; int depth; };

int main() {
    init_tables();
    for (int i = 0; i < 4; ++i)
        for (int j = 0; j < 4; ++j)
            assert(cin >> M2[i][j]);
    assert(cin >> LAM_TARGET);

    // Self-check exact Hermiticity and analytic derivatives vs FD!
    {
        double p0[4] = {0.73, 1.19, 1.87, 2.41};
        Mat64 H0, dH0[4], Hp, Hm, dummy[4];
        eval_H_and_dH(p0, H0, dH0);
        double max_h = 0.0, max_fd = 0.0;
        for (int i = 0; i < 64; ++i)
            for (int j = 0; j < 64; ++j)
                max_h = max(max_h, abs(H0[i][j] - conj(H0[j][i])));
        constexpr double eps = 1e-6;
        for (int a = 0; a < 4; ++a) {
            double pp[4] = {p0[0],p0[1],p0[2],p0[3]}, pm[4] = {p0[0],p0[1],p0[2],p0[3]};
            pp[a] += eps; pm[a] -= eps;
            eval_H_and_dH(pp, Hp, dummy); eval_H_and_dH(pm, Hm, dummy);
            for (int i = 0; i < 64; ++i)
                for (int j = 0; j < 64; ++j)
                    max_fd = max(max_fd, abs(dH0[a][i][j] - (Hp[i][j] - Hm[i][j]) / (2.0 * eps)));
        }
        assert(max_h < 1e-12 && max_fd < 1e-7);
    }

    // Seed B_4 Weyl simplex 0 <= p3 <= p2 <= p1 <= p0 <= pi (exact 1/384th of [-pi, pi]^4!)
    vector<Box> stk;
    constexpr int N0 = 4;
    double step = M_PI / N0;
    for (int i0 = 0; i0 < N0; ++i0)
        for (int i1 = 0; i1 <= i0; ++i1)
            for (int i2 = 0; i2 <= i1; ++i2)
                for (int i3 = 0; i3 <= i2; ++i3) {
                    Box b;
                    b.c[0] = (i0 + 0.5)*step; b.c[1] = (i1 + 0.5)*step;
                    b.c[2] = (i2 + 0.5)*step; b.c[3] = (i3 + 0.5)*step;
                    b.h[0] = b.h[1] = b.h[2] = b.h[3] = 0.5*step;
                    b.depth = 0;
                    stk.push_back(b);
                }

    long long leaves = 0;
    int max_depth = 0;
    Mat64 H, dH[4], Hc;
    while (!stk.empty()) {
        Box b = stk.back(); stk.pop_back();
        double rem = 0.0;
        for (int i = 0; i < 4; ++i)
            for (int j = 0; j < 4; ++j)
                rem += 0.5 * M2[i][j] * b.h[i] * b.h[j];
        eval_H_and_dH(b.c, H, dH);
        bool ok = false;
        // Fast short-circuit 1: if center alone fails, split immediately without testing 16 corners!
        if (cholesky_cert(H, LAM_TARGET + rem)) {
            // Fast short-circuit 2: if center beats rem + sum_a h_a ||dH_a||_F, accept in 1 Cholesky!
            double lin_fro = 0.0;
            for (int a = 0; a < 4; ++a) {
                double f2 = 0.0;
                for (int i = 0; i < 64; ++i)
                    for (int j = 0; j < 64; ++j)
                        f2 += norm(dH[a][i][j]);
                lin_fro += b.h[a] * sqrt(f2);
            }
            if (cholesky_cert(H, LAM_TARGET + rem + lin_fro)) {
                ok = true;
            } else {
                ok = true;
                for (int mask = 0; mask < 16; ++mask) {
                    double s[4];
                    for (int a = 0; a < 4; ++a) s[a] = ((mask >> a) & 1) ? b.h[a] : -b.h[a];
                    for (int i = 0; i < 64; ++i)
                        for (int j = 0; j <= i; ++j) {
                            C v = H[i][j] + s[0]*dH[0][i][j] + s[1]*dH[1][i][j] + s[2]*dH[2][i][j] + s[3]*dH[3][i][j];
                            Hc[i][j] = v; Hc[j][i] = conj(v);
                        }
                    if (!cholesky_cert(Hc, LAM_TARGET + rem)) { ok = false; break; }
                }
            }
        }
        if (ok) {
            leaves++;
            if (b.depth > max_depth) max_depth = b.depth;
        } else {
            assert(b.depth < 24);
            // Split along axis with largest h[a]
            int ax = 0;
            for (int a = 1; a < 4; ++a) if (b.h[a] > b.h[ax]) ax = a;
            Box b1 = b, b2 = b;
            b1.h[ax] *= 0.5; b2.h[ax] *= 0.5;
            b1.c[ax] -= b1.h[ax]; b2.c[ax] += b2.h[ax];
            b1.depth++; b2.depth++;
            // Exact B_4 Weyl-chamber pruning: keep child only if it intersects 0 <= p3 <= p2 <= p1 <= p0 <= pi!
            auto intersects_weyl = [](const Box &x) {
                for (int a = 0; a < 3; ++a)
                    if (x.c[a] + x.h[a] < x.c[a+1] - x.h[a+1] - 1e-12) return false;
                return true;
            };
            if (intersects_weyl(b1)) stk.push_back(b1);
            if (intersects_weyl(b2)) stk.push_back(b2);
        }
    }
    cout << leaves << " " << max_depth << "\n";
    return 0;
}
