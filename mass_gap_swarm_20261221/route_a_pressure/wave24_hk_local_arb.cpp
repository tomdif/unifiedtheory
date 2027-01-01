// Wave 24: Native C++17 + FLINT 3.6.0 (160-bit Arb) multi-threaded continuous
// local certifier for 4D SU(2) Heat-Kernel lattice gauge theory K_b(U).
//
// Upgrades over wave23_hk_local_arb.cpp:
//   - Patch A23-1 built-in: check_c2_4_arb uses exact um = (u_lo + u_hi)/2.
//   - Exact O(3) harmonic (l=0 + l=1 + l=2) 8-term Schur complement on C_max
//     (Lemma 24.4): replaces the loose Hperp = H_11+H_22+H_33 bound by the
//     exact identity sum_{k,l} u_k u_l H_{kl} = (1/3)H_perp + sum_{a=0}^4 c_a(u) S_a
//     with sum c_a(u)^2 = 2/3, verified in 160-bit FLINT Arb with ZERO S^2 caps.
//
// Certifies continuously over [b_lo, b_hi] x {0 <= alpha <= beta <= pi, 0 <= gamma <= pi}:
//   1. Z_{<=2} > 0.75 (strictly positive 3-staple normalizer),
//   2. r_1 <= r_max (first-moment norm),
//   3. sup_rho < sup_rho_cap (density ceiling via tangent majorant),
//   4. lambda_min(Sigma) >= lam_min_u (second-moment lower eigenvalue),
//   5. c_2^{(3)} = ||E[R(U)]||_op <= c2_3_tgt (3-staple adjoint expectation),
//   6. R9 = lambda_max(E[R_vec R_vec^T]) <= R9_tgt (3-staple adjoint covariance),
//   7. C_le2 <= C_tgt * w(r_2)/w(r_1) (13x13 Schur, MIRACLE_13 rank-1 Eckart-Young,
//      1-piece linear weight w(r) = 1 + c_w*r, 2-endpoint global convexity),
//   8. T_le1 <= T_tgt and R_le1 <= R_tgt (4x4 Schur, operator-monotonicity + 2-endpoint),
//   9. c_2^{(4)} = sup_{G4} ||E_{mu4}[R(U)]||_op <= c2_4_tgt (6x6 Schur via
//      M9 = (1/3)I_9 + (M9 - (1/3)I_9) decomposition from 3-staple moments).
//
// Every certified inequality is verified in FLINT arb_t / arb_mat_t with
// rigorous outward rounding (160-bit on all constants, midpoints, and Phase-2
// SPD congruence certificates; 64-bit FLINT outward balls for derivative error
// norm upper bounds). Zero floating-point trust in any certified inequality.
//
// Compile:
//   c++ -std=c++17 -O3 -Wall -Wextra -I/opt/homebrew/include -L/opt/homebrew/lib \
//       wave23_hk_local_arb.cpp -lflint -pthread -o wave23_hk_local_arb

#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <map>
#include <mutex>
#include <sstream>
#include <string>
#include <thread>
#include <vector>

#include <flint/arb.h>
#include <flint/arb_mat.h>
#include <flint/arf.h>
#include <flint/fmpq.h>
#include <flint/fmpz.h>

static constexpr slong PREC = 160;
static constexpr slong PDER = 64;
static constexpr int N_MON5 = 126;
static constexpr int N_MONW = 84;

struct Arb {
    arb_t v;
    Arb() { arb_init(v); }
    explicit Arb(int x) { arb_init(v); arb_set_si(v, x); }
    explicit Arb(slong x) { arb_init(v); arb_set_si(v, x); }
    explicit Arb(double x) { arb_init(v); arb_set_d(v, x); }
    explicit Arb(const char* s) {
        arb_init(v);
        if (arb_set_str(v, s, PREC) != 0) {
            std::fprintf(stderr, "Bad arb_set_str: %s\n", s);
            std::exit(2);
        }
    }
    Arb(const Arb& o) { arb_init(v); arb_set(v, o.v); }
    Arb& operator=(const Arb& o) { if (this != &o) arb_set(v, o.v); return *this; }
    Arb(Arb&& o) noexcept { arb_init(v); arb_swap(v, o.v); }
    Arb& operator=(Arb&& o) noexcept { if (this != &o) arb_swap(v, o.v); return *this; }
    ~Arb() { arb_clear(v); }
};

struct ArbMat {
    arb_mat_t m;
    int r, c;
    ArbMat(int rr = 1, int cc = 1) : r(rr), c(cc) { arb_mat_init(m, rr, cc); }
    ArbMat(const ArbMat& o) : r(o.r), c(o.c) { arb_mat_init(m, r, c); arb_mat_set(m, o.m); }
    ArbMat& operator=(const ArbMat& o) {
        if (this != &o) {
            arb_mat_clear(m);
            r = o.r; c = o.c;
            arb_mat_init(m, r, c);
            arb_mat_set(m, o.m);
        }
        return *this;
    }
    ~ArbMat() { arb_mat_clear(m); }
};

static inline double arb_mid_d(const arb_t x) { return arf_get_d(arb_midref(x), ARF_RND_NEAR); }
static inline double arb_ub_d(const arb_t x) {
    arf_t u; arf_init(u); arb_get_ubound_arf(u, x, PREC);
    double r = arf_get_d(u, ARF_RND_UP); arf_clear(u); return r;
}
static inline double arb_lb_d(const arb_t x) {
    arf_t l; arf_init(l); arb_get_lbound_arf(l, x, PREC);
    double r = arf_get_d(l, ARF_RND_DOWN); arf_clear(l); return r;
}
static inline double arb_rad_d(const arb_t x) { return mag_get_d(arb_radref(x)); }
static inline void arb_upper_exact(arb_t out, const arb_t x, slong prec = PREC) {
    arf_t u; arf_init(u); arb_get_ubound_arf(u, x, prec); arb_set_arf(out, u); arf_clear(u);
}
static inline void arb_lower_exact(arb_t out, const arb_t x, slong prec = PREC) {
    arf_t l; arf_init(l); arb_get_lbound_arf(l, x, prec); arb_set_arf(out, l); arf_clear(l);
}

static Arb hk_geom_tail(int n0, int p_pow, const Arb& b_hi) {
    // Rigorous upper bound for sum_{n >= n0} (n+1)^p_pow * exp(-n(n+2)/(2*b_hi))
    Arb t1, t2, c0, r, num, den, out;
    arb_set_si(t1.v, -n0 * (n0 + 2)); arb_mul_2exp_si(t2.v, b_hi.v, 1);
    arb_div(t1.v, t1.v, t2.v, PREC); arb_exp(c0.v, t1.v, PREC);
    arb_set_si(t1.v, n0 + 1); arb_pow_ui(t1.v, t1.v, (ulong)p_pow, PREC);
    arb_mul(num.v, t1.v, c0.v, PREC);

    arb_set_si(t1.v, -(2 * n0 + 3)); arb_div(t1.v, t1.v, t2.v, PREC); arb_exp(r.v, t1.v, PREC);
    arb_set_si(t1.v, n0 + 2); arb_div_si(t1.v, t1.v, n0 + 1, PREC);
    arb_pow_ui(t1.v, t1.v, (ulong)p_pow, PREC); arb_mul(r.v, r.v, t1.v, PREC);
    arb_set_si(den.v, 1); arb_sub(den.v, den.v, r.v, PREC);
    if (!arb_is_positive(den.v)) { std::fprintf(stderr, "hk_geom_tail ratio >= 1\n"); std::exit(3); }
    arb_div(out.v, num.v, den.v, PREC); arb_upper_exact(out.v, out.v);
    return out;
}
static inline void arb_abs_upper(arb_t out, const arb_t x, slong prec = PREC) {
    arb_t a; arb_init(a); arb_abs(a, x); arb_upper_exact(out, a, prec); arb_clear(a);
}
static inline void arb_add_err_upper(arb_t out, const arb_t mid, const arb_t err_nonneg) {
    mag_t rad; mag_init(rad); arb_get_mag(rad, err_nonneg);
    arb_set(out, mid); arb_add_error_mag(out, rad); mag_clear(rad);
}
static inline void arb_set_interval(arb_t out, const arb_t lo, const arb_t hi) {
    arb_t m, h; arb_init(m); arb_init(h);
    arb_add(m, lo, hi, PREC); arb_mul_2exp_si(m, m, -1);
    arb_sub(h, hi, lo, PREC); arb_mul_2exp_si(h, h, -1);
    arb_add_err_upper(out, m, h);
    arb_clear(m); arb_clear(h);
}
static inline bool arb_strict_gt(const arb_t a, const arb_t b) { return arb_gt(a, b) != 0; }
static inline bool arb_strict_lt(const arb_t a, const arb_t b) { return arb_lt(a, b) != 0; }

struct Term { Arb c; int idx; };

struct GlobalTables {
    std::array<std::array<int, 4>, N_MON5> mons5;
    std::map<std::array<int, 4>, int> mon5_idx;
    std::array<std::array<int, 3>, N_MONW> monsW;
    std::map<std::array<int, 3>, int> monW_idx;
    ArbMat T84;
    std::vector<std::array<int, 4>> prod_map;
    std::array<int, 4> x_idxs;
    std::array<std::vector<Term>, 13> phi_idx;
    std::array<std::vector<Term>, 9> R_idx;
    std::array<std::array<std::vector<Term>, 9>, 9> R9_f;
    std::array<std::array<std::vector<Term>, 13>, 13> pair_f;
    std::array<std::array<std::vector<Term>, 13>, 4> x_phi_f;
    std::array<std::array<std::array<std::vector<Term>, 13>, 13>, 4> triple_f;
    std::array<std::array<std::vector<Term>, 13>, 10> xx_phi_f;
    std::array<std::array<std::array<std::vector<Term>, 13>, 13>, 10> quad_f;
    std::array<std::array<std::vector<Term>, 9>, 4> x_R_f;
    int ab_to_id[4][4];
    int ab_xidx[10];

    static int64_t dfact(int n) { int64_t r = 1; for (int i = n; i > 0; i -= 2) r *= i; return r; }
    static int64_t fact(int n) { int64_t r = 1; for (int i = 2; i <= n; ++i) r *= i; return r; }

    void init() {
        int idx = 0;
        for (int deg = 0; deg < 6; ++deg)
            for (int a0 = deg; a0 >= 0; --a0)
                for (int a1 = deg - a0; a1 >= 0; --a1)
                    for (int a2 = deg - a0 - a1; a2 >= 0; --a2) {
                        std::array<int, 4> e = {a0, a1, a2, deg - a0 - a1 - a2};
                        mon5_idx[e] = idx; mons5[idx++] = e;
                    }
        idx = 0;
        for (int deg = 0; deg < 7; ++deg)
            for (int a0 = deg; a0 >= 0; --a0)
                for (int a1 = deg - a0; a1 >= 0; --a1) {
                    std::array<int, 3> e = {a0, a1, deg - a0 - a1};
                    monW_idx[e] = idx; monsW[idx++] = e;
                }
        T84 = ArbMat(N_MONW, N_MON5);
        fmpq_t q; fmpq_init(q);
        for (int r = 0; r < N_MONW; ++r)
            for (int c = 0; c < N_MON5; ++c) {
                int a0 = monsW[r][0] + mons5[c][0], a1 = monsW[r][1] + mons5[c][1],
                    a2 = monsW[r][2] + mons5[c][2], a3 = mons5[c][3];
                if ((a0 & 1) || (a1 & 1) || (a2 & 1) || (a3 & 1)) {
                    arb_zero(arb_mat_entry(T84.m, r, c));
                } else {
                    int k0 = a0/2, k1 = a1/2, k2 = a2/2, k3 = a3/2, K = k0+k1+k2+k3;
                    int64_t num = dfact(2*k0-1)*dfact(2*k1-1)*dfact(2*k2-1)*dfact(2*k3-1);
                    int64_t den = (int64_t(1) << K) * fact(K + 1);
                    fmpq_set_si(q, num, den);
                    arb_set_fmpq(arb_mat_entry(T84.m, r, c), q, PREC);
                }
            }
        fmpq_clear(q);

        const std::vector<std::array<int, 3>> t1 = {{0,0,0},{1,0,0},{2,0,0}};
        const std::vector<std::array<int, 3>> t2 = {{0,0,0},{1,0,0},{0,1,0},{2,0,0},{1,1,0},{0,2,0}};
        const std::vector<std::array<int, 3>> t3 = {{0,0,0},{1,0,0},{0,1,0},{0,0,1},{2,0,0},{1,1,0},{1,0,1},{0,2,0},{0,1,1},{0,0,2}};
        for (int i1 = 0; i1 < 3; ++i1)
            for (int i2 = 0; i2 < 6; ++i2)
                for (int i3 = 0; i3 < 10; ++i3) {
                    std::array<int, 3> e = {t1[i1][0]+t2[i2][0]+t3[i3][0], t1[i1][1]+t2[i2][1]+t3[i3][1], t1[i1][2]+t2[i2][2]+t3[i3][2]};
                    prod_map.push_back({i1, i2, i3, monW_idx[e]});
                }

        Arb s12, s6, s2i, s2, t;
        arb_set_si(t.v, 12); arb_sqrt(t.v, t.v, PREC); arb_inv(s12.v, t.v, PREC);
        arb_set_si(t.v, 6);  arb_sqrt(t.v, t.v, PREC); arb_inv(s6.v, t.v, PREC);
        arb_set_si(t.v, 2);  arb_sqrt(s2.v, t.v, PREC); arb_inv(s2i.v, s2.v, PREC);
        auto neg = [](const Arb& x) { Arb r; arb_neg(r.v, x.v); return r; };
        auto mul_i = [](const Arb& x, int k) { Arb r; arb_mul_si(r.v, x.v, k, PREC); return r; };

        using RawTerm = std::pair<Arb, std::array<int, 4>>;
        std::array<std::vector<RawTerm>, 13> phi_raw = {{
            {{Arb(1), {1,0,0,0}}}, {{Arb(1), {0,1,0,0}}}, {{Arb(1), {0,0,1,0}}}, {{Arb(1), {0,0,0,1}}},
            {{mul_i(s12, 3), {2,0,0,0}}, {neg(s12), {0,2,0,0}}, {neg(s12), {0,0,2,0}}, {neg(s12), {0,0,0,2}}},
            {{mul_i(s6, 2), {0,2,0,0}}, {neg(s6), {0,0,2,0}}, {neg(s6), {0,0,0,2}}},
            {{s2i, {0,0,2,0}}, {neg(s2i), {0,0,0,2}}},
            {{s2, {1,1,0,0}}}, {{s2, {1,0,1,0}}}, {{s2, {1,0,0,1}}},
            {{s2, {0,1,1,0}}}, {{s2, {0,1,0,1}}}, {{s2, {0,0,1,1}}}
        }};
        std::array<std::vector<RawTerm>, 9> R_raw = {{
            {{Arb(1),{0,0,0,0}}, {Arb(-2),{0,0,2,0}}, {Arb(-2),{0,0,0,2}}},
            {{Arb(2),{0,1,1,0}}, {Arb(-2),{1,0,0,1}}},
            {{Arb(2),{0,1,0,1}}, {Arb(2),{1,0,1,0}}},
            {{Arb(2),{0,1,1,0}}, {Arb(2),{1,0,0,1}}},
            {{Arb(1),{0,0,0,0}}, {Arb(-2),{0,2,0,0}}, {Arb(-2),{0,0,0,2}}},
            {{Arb(2),{0,0,1,1}}, {Arb(-2),{1,1,0,0}}},
            {{Arb(2),{0,1,0,1}}, {Arb(-2),{1,0,1,0}}},
            {{Arb(2),{0,0,1,1}}, {Arb(2),{1,1,0,0}}},
            {{Arb(1),{0,0,0,0}}, {Arb(-2),{0,2,0,0}}, {Arb(-2),{0,0,2,0}}}
        }};
        std::array<std::vector<RawTerm>, 4> x_raw;
        for (int a = 0; a < 4; ++a) {
            std::array<int, 4> e = {a==0, a==1, a==2, a==3};
            x_raw[a] = {{Arb(1), e}}; x_idxs[a] = mon5_idx[e];
        }
        auto add_e = [](std::array<int, 4> a, std::array<int, 4> b) {
            return std::array<int, 4>{a[0]+b[0], a[1]+b[1], a[2]+b[2], a[3]+b[3]};
        };
        auto combine = [&](const std::vector<RawTerm>& t1v, const std::vector<RawTerm>& t2v) {
            std::map<std::array<int, 4>, Arb> acc; Arb prod;
            for (auto& a : t1v)
                for (auto& b : t2v) {
                    auto e = add_e(a.second, b.second);
                    arb_mul(prod.v, a.first.v, b.first.v, PREC);
                    auto it = acc.find(e);
                    if (it == acc.end()) acc.emplace(e, prod);
                    else arb_add(it->second.v, it->second.v, prod.v, PREC);
                }
            std::vector<Term> out;
            for (auto& kv : acc) if (!arb_is_zero(kv.second.v)) out.push_back({kv.second, mon5_idx[kv.first]});
            return out;
        };
        for (int i = 0; i < 13; ++i) for (auto& a : phi_raw[i]) phi_idx[i].push_back({a.first, mon5_idx[a.second]});
        for (int i = 0; i < 9; ++i) for (auto& a : R_raw[i]) R_idx[i].push_back({a.first, mon5_idx[a.second]});
        for (int i = 0; i < 9; ++i) for (int j = 0; j < 9; ++j) R9_f[i][j] = combine(R_raw[i], R_raw[j]);
        for (int i = 0; i < 13; ++i) for (int j = 0; j < 13; ++j) pair_f[i][j] = combine(phi_raw[i], phi_raw[j]);
        for (int a = 0; a < 4; ++a) {
            for (int i = 0; i < 13; ++i) x_phi_f[a][i] = combine(x_raw[a], phi_raw[i]);
            for (int i = 0; i < 9; ++i) x_R_f[a][i] = combine(x_raw[a], R_raw[i]);
            for (int i = 0; i < 13; ++i)
                for (int j = 0; j < 13; ++j) {
                    std::vector<RawTerm> sh;
                    for (auto& p : phi_raw[j]) sh.push_back({p.first, add_e(p.second, x_raw[a][0].second)});
                    triple_f[a][i][j] = combine(phi_raw[i], sh);
                }
        }
        int id = 0;
        for (int a = 0; a < 4; ++a)
            for (int b = a; b < 4; ++b) {
                ab_to_id[a][b] = ab_to_id[b][a] = id;
                auto eab = add_e(x_raw[a][0].second, x_raw[b][0].second);
                ab_xidx[id] = mon5_idx[eab];
                std::vector<RawTerm> xab = {{Arb(1), eab}};
                for (int i = 0; i < 13; ++i) xx_phi_f[id][i] = combine(xab, phi_raw[i]);
                for (int i = 0; i < 13; ++i)
                    for (int j = i; j < 13; ++j) {
                        if (i >= 4 && j >= 4) continue;
                        std::vector<RawTerm> sh;
                        for (auto& p : phi_raw[j]) sh.push_back({p.first, add_e(p.second, eab)});
                        quad_f[id][i][j] = quad_f[id][j][i] = combine(phi_raw[i], sh);
                    }
                ++id;
            }
    }
};

static GlobalTables G;

static inline void eval_poly(arb_t out, const std::vector<Term>& terms, const Arb* vec, slong prec = PREC) {
    arb_zero(out);
    for (const auto& t : terms) arb_addmul(out, t.c.v, vec[t.idx].v, prec);
}

// Fast double helpers (untrusted oracle for Phase 1 and congruence preconditioner V ONLY!)
static double min_eig_sym_d(const double* A_in, int n) {
    double a[13][13];
    for (int i = 0; i < n; ++i) for (int j = 0; j < n; ++j) a[i][j] = 0.5*(A_in[i*n+j]+A_in[j*n+i]);
    for (int iter = 0; iter < 50; ++iter) {
        double mx = 0.0; int p = 0, q = 1;
        for (int i = 0; i < n; ++i) for (int j = i+1; j < n; ++j) { double v = std::fabs(a[i][j]); if (v > mx) { mx = v; p = i; q = j; } }
        if (mx < 1e-13) break;
        double diff = a[q][q] - a[p][p], t;
        if (std::fabs(a[p][q]) < std::fabs(diff) * 1e-36) t = a[p][q] / diff;
        else { double phi = 0.5*diff/a[p][q]; t = 1.0/(std::fabs(phi)+std::sqrt(phi*phi+1.0)); if (phi < 0.0) t = -t; }
        double c = 1.0/std::sqrt(1.0+t*t), s = t*c, tau = s/(1.0+c), h = t*a[p][q];
        a[p][p] -= h; a[q][q] += h; a[p][q] = a[q][p] = 0.0;
        for (int r = 0; r < n; ++r) {
            if (r == p || r == q) continue;
            double arp = a[r][p], arq = a[r][q];
            a[r][p] = a[p][r] = arp - s*(arq + tau*arp);
            a[r][q] = a[q][r] = arq + s*(arp - tau*arq);
        }
    }
    double mn = a[0][0];
    for (int i = 1; i < n; ++i) if (a[i][i] < mn) mn = a[i][i];
    return mn;
}

static double max_abs_eig_sym_d(const double* A_in, int n) {
    double a[13][13];
    for (int i = 0; i < n; ++i) for (int j = 0; j < n; ++j) a[i][j] = 0.5*(A_in[i*n+j]+A_in[j*n+i]);
    for (int iter = 0; iter < 50; ++iter) {
        double mx = 0.0; int p = 0, q = 1;
        for (int i = 0; i < n; ++i) for (int j = i+1; j < n; ++j) { double v = std::fabs(a[i][j]); if (v > mx) { mx = v; p = i; q = j; } }
        if (mx < 1e-13) break;
        double diff = a[q][q] - a[p][p], phi = 0.5*diff/a[p][q];
        double t = 1.0/(std::fabs(phi)+std::sqrt(phi*phi+1.0)); if (phi < 0.0) t = -t;
        double c = 1.0/std::sqrt(1.0+t*t), s = t*c, tau = s/(1.0+c), h = t*a[p][q];
        a[p][p] -= h; a[q][q] += h; a[p][q] = a[q][p] = 0.0;
        for (int r = 0; r < n; ++r) {
            if (r == p || r == q) continue;
            double arp = a[r][p], arq = a[r][q];
            a[r][p] = a[p][r] = arp - s*(arq + tau*arp);
            a[r][q] = a[q][r] = arq + s*(arp - tau*arq);
        }
    }
    double mx = 0.0;
    for (int i = 0; i < n; ++i) mx = std::max(mx, std::fabs(a[i][i]));
    return mx;
}

static bool chol_inv_d(const double* A_in, double* Linv_out, double* inv_out, int n) {
    double L[13][13] = {};
    for (int i = 0; i < n; ++i)
        for (int j = 0; j <= i; ++j) {
            double s = 0.5*(A_in[i*n+j] + A_in[j*n+i]);
            for (int k = 0; k < j; ++k) s -= L[i][k] * L[j][k];
            if (i == j) { if (s <= 1e-12) return false; L[i][j] = std::sqrt(s); }
            else L[i][j] = s / L[j][j];
        }
    double Linv[13][13] = {};
    for (int i = 0; i < n; ++i) {
        Linv[i][i] = 1.0 / L[i][i];
        for (int j = 0; j < i; ++j) {
            double s = 0.0;
            for (int k = j; k < i; ++k) s -= L[i][k] * Linv[k][j];
            Linv[i][j] = s / L[i][i];
        }
    }
    if (Linv_out) for (int i = 0; i < n; ++i) for (int j = 0; j < n; ++j) Linv_out[i*n+j] = Linv[i][j];
    if (inv_out)
        for (int i = 0; i < n; ++i)
            for (int j = 0; j < n; ++j) {
                double s = 0.0;
                for (int k = std::max(i, j); k < n; ++k) s += Linv[k][i] * Linv[k][j];
                inv_out[i*n+j] = s;
            }
    return true;
}

static void fast_norm_ub(arb_t out, const arb_mat_t M, slong prec = PDER) {
    int n = arb_mat_nrows(M);
    Arb frob2(0), max_row(0), a, rs, fr;
    for (int i = 0; i < n; ++i) {
        arb_zero(rs.v);
        for (int j = 0; j < n; ++j) {
            arb_abs_upper(a.v, arb_mat_entry(M, i, j), prec);
            arb_addmul(frob2.v, a.v, a.v, prec);
            arb_add(rs.v, rs.v, a.v, prec);
        }
        if (arb_gt(rs.v, max_row.v)) arb_set(max_row.v, rs.v);
    }
    arb_sqrt(fr.v, frob2.v, prec);
    arb_upper_exact(fr.v, fr.v, prec);
    arb_upper_exact(max_row.v, max_row.v, prec);
    arb_set(out, arb_lt(fr.v, max_row.v) ? fr.v : max_row.v);
}

static bool is_spd_arb(const arb_mat_t M, slong prec = PREC) {
    int n = arb_mat_nrows(M);
    ArbMat L(n, n);
    return arb_mat_cho(L.m, M, prec) != 0;
}

// Fast 100% rigorous congruence SPD + inverse upper-bound certificate:
// Returns true iff ||I - Va * M * Va^T||_inf <= eps < 1 (exact Arb Gershgorin),
// certifying M >> 0 AND M^{-1} <= (1/(1-eps)) * Va^T * Va!
static bool cong_pd_arb(const arb_mat_t M, ArbMat& Va, Arb& inv_scale, slong prec = PREC) {
    int n = arb_mat_nrows(M);
    double Mf[169], Vf[169];
    for (int i = 0; i < n; ++i)
        for (int j = 0; j < n; ++j) Mf[i*n + j] = arb_mid_d(arb_mat_entry(M, i, j));
    if (!chol_inv_d(Mf, Vf, nullptr, n)) return false;
    Va = ArbMat(n, n);
    for (int i = 0; i < n; ++i)
        for (int j = 0; j < n; ++j) arb_set_d(arb_mat_entry(Va.m, i, j), Vf[i*n + j]);
    ArbMat T(n, n), Vt(n, n), H(n, n);
    arb_mat_mul(T.m, Va.m, M, prec);
    arb_mat_transpose(Vt.m, Va.m);
    arb_mat_mul(H.m, T.m, Vt.m, prec);
    Arb mx(0), s, d, t1;
    for (int i = 0; i < n; ++i) {
        arb_set_si(t1.v, 1); arb_sub(d.v, t1.v, arb_mat_entry(H.m, i, i), prec);
        arb_abs_upper(s.v, d.v, prec);
        for (int j = 0; j < n; ++j) {
            if (i == j) continue;
            arb_abs_upper(d.v, arb_mat_entry(H.m, i, j), prec);
            arb_add(s.v, s.v, d.v, prec);
        }
        arb_upper_exact(s.v, s.v, prec);
        if (arb_gt(s.v, mx.v)) mx = s;
    }
    Arb one(1);
    if (!arb_strict_lt(mx.v, one.v)) return false;
    arb_sub(t1.v, one.v, mx.v, prec);
    arb_inv(inv_scale.v, t1.v, prec);
    arb_upper_exact(inv_scale.v, inv_scale.v, prec);
    return true;
}

static void op_norm_sym_ub(arb_t out, const arb_mat_t M, slong prec = PREC) {
    int n = arb_mat_nrows(M);
    double Mf[169];
    Arb rad2(0), r_ij, rad_f;
    ArbMat M_mid(n, n);
    arf_t ra; arf_init(ra);
    for (int i = 0; i < n; ++i)
        for (int j = 0; j < n; ++j) {
            const arb_struct* e = arb_mat_entry(M, i, j);
            Mf[i*n + j] = arb_mid_d(e);
            arb_set_arf(arb_mat_entry(M_mid.m, i, j), arb_midref(e));
            arf_set_mag(ra, arb_radref(e)); arb_set_arf(r_ij.v, ra);
            arb_addmul(rad2.v, r_ij.v, r_ij.v, prec);
        }
    arf_clear(ra);
    arb_sqrt(rad_f.v, rad2.v, prec); arb_upper_exact(rad_f.v, rad_f.v, prec);
    double c_est = max_abs_eig_sym_d(Mf, n) * 1.002 + 1e-6;
    Arb c(c_est);
    ArbMat P1(n, n), P2(n, n);
    for (int attempt = 0; attempt < 25; ++attempt) {
        for (int i = 0; i < n; ++i)
            for (int j = 0; j < n; ++j) {
                arb_neg(arb_mat_entry(P1.m, i, j), arb_mat_entry(M_mid.m, i, j));
                arb_set(arb_mat_entry(P2.m, i, j), arb_mat_entry(M_mid.m, i, j));
                if (i == j) {
                    arb_add(arb_mat_entry(P1.m, i, j), arb_mat_entry(P1.m, i, j), c.v, prec);
                    arb_add(arb_mat_entry(P2.m, i, j), arb_mat_entry(P2.m, i, j), c.v, prec);
                }
            }
        if (is_spd_arb(P1.m, prec) && is_spd_arb(P2.m, prec)) {
            arb_add(out, c.v, rad_f.v, prec); arb_upper_exact(out, out, prec); return;
        }
        Arb f105("1.05"), f1e4("1e-4");
        arb_mul(c.v, c.v, f105.v, prec); arb_add(c.v, c.v, f1e4.v, prec);
    }
    fast_norm_ub(out, M, prec);
}

struct SliceConstants {
    Arb b_lo, b_hi;
    Arb c0_tan, c1_tan, dZ_orth, dom_fac, dom_lo;
    Arb delta_r, delta_lam, delta_c2, delta_c2_4_num;
    Arb u_hi, c2_hi, c3_hi, eps_K3;
    Arb aD_C, aD_T, aD_R, aD_c24;
    Arb delta_C, delta_T, delta_R;
    Arb ep3, ep4, Q4_ub;
};

struct SliceConfig {
    Arb b_lo, b_hi, R_MAX, C_W, W_0, W_X;
    Arb C_TGT, T_TGT, R_TGT, LAM_MIN_U, C2_3_TGT, R9_TGT, C2_4_TGT, SUP_RHO_CAP, C1_TAN;
};

static int64_t chi_L6_pow6(int k) {
    std::map<int, int64_t> mult;
    for (int j = 0; j <= k; ++j) {
        int a = 2 * j;
        for (int m = std::abs(a - k); m <= a + k; m += 2) mult[m] += 1;
    }
    int64_t s = 0; for (auto& kv : mult) s += kv.second * kv.second; return s;
}

static SliceConstants compute_slice_constants(const SliceConfig& cfg) {
    SliceConstants sc;
    sc.b_lo = cfg.b_lo; sc.b_hi = cfg.b_hi;
    Arb b_iv; arb_set_interval(b_iv.v, cfg.b_lo.v, cfg.b_hi.v);

    std::array<Arb, 25> c_hi; Arb t1, t2;
    for (int n = 0; n < 25; ++n) {
        arb_set_si(t1.v, -n*(n+2)); arb_mul_2exp_si(t2.v, cfg.b_hi.v, 1);
        arb_div(t1.v, t1.v, t2.v, PREC); arb_exp(c_hi[n].v, t1.v, PREC); arb_upper_exact(c_hi[n].v, c_hi[n].v);
    }
    sc.u_hi = c_hi[1]; sc.c2_hi = c_hi[2]; sc.c3_hi = c_hi[3];
    sc.c1_tan = cfg.C1_TAN; sc.c0_tan = Arb("-10");
    Arb M_ratio(1), M_ratio_lo(1), eps_K3(0), eps5 = hk_geom_tail(25, 2, cfg.b_hi);
    for (int n = 5; n < 25; ++n) { arb_set_si(t1.v, (n+1)*(n+1)); arb_addmul(eps5.v, t1.v, c_hi[n].v, PREC); }
    arb_upper_exact(eps5.v, eps5.v);

    Arb u_i, c2_i, c3_i, c4_i;
    auto set_c_iv = [&](Arb& out, int n) {
        arb_set_si(t1.v, -n*(n+2)); arb_mul_2exp_si(t2.v, b_iv.v, 1);
        arb_div(t1.v, t1.v, t2.v, PREC); arb_exp(out.v, t1.v, PREC);
    };
    set_c_iv(u_i, 1); set_c_iv(c2_i, 2); set_c_iv(c3_i, 3); set_c_iv(c4_i, 4);

    for (int i = 0; i < 128; ++i) {
        Arb t_iv, tm, th, tsq, t4, kle2, dK, kf, lv, ri, ri_lo, adk;
        arb_set_si(tm.v, -128+2*i+1); arb_div_si(tm.v, tm.v, 128, PREC);
        arb_set_si(th.v, 1); arb_div_si(th.v, th.v, 128, PREC);
        arb_add_err_upper(t_iv.v, tm.v, th.v);
        arb_sqr(tsq.v, t_iv.v, PREC); arb_sqr(t4.v, tsq.v, PREC);

        arb_mul_si(t1.v, tsq.v, 4, PREC); arb_sub_si(t1.v, t1.v, 1, PREC);
        arb_mul_si(t2.v, c2_i.v, 3, PREC); arb_mul(t1.v, t1.v, t2.v, PREC);
        arb_mul_si(t2.v, u_i.v, 4, PREC); arb_mul(t2.v, t2.v, t_iv.v, PREC);
        arb_add(kle2.v, t1.v, t2.v, PREC); arb_add_si(kle2.v, kle2.v, 1, PREC);

        arb_mul(t1.v, t_iv.v, tsq.v, PREC); arb_mul_si(t1.v, t1.v, 8, PREC);
        arb_mul_si(t2.v, t_iv.v, 4, PREC); arb_sub(t1.v, t1.v, t2.v, PREC);
        arb_mul_si(t2.v, c3_i.v, 4, PREC); arb_mul(dK.v, t1.v, t2.v, PREC);
        arb_mul_si(t1.v, t4.v, 16, PREC); arb_mul_si(t2.v, tsq.v, 12, PREC);
        arb_sub(t1.v, t1.v, t2.v, PREC); arb_add_si(t1.v, t1.v, 1, PREC);
        arb_mul_si(t2.v, c4_i.v, 5, PREC); arb_addmul(dK.v, t1.v, t2.v, PREC);
        arb_add_err_upper(dK.v, dK.v, eps5.v);

        arb_add(kf.v, kle2.v, dK.v, PREC);
        arb_log(lv.v, kf.v, PREC); arb_submul(lv.v, sc.c1_tan.v, t_iv.v, PREC);
        arb_upper_exact(lv.v, lv.v); if (arb_gt(lv.v, sc.c0_tan.v)) sc.c0_tan = lv;

        arb_div(ri.v, dK.v, kle2.v, PREC); arb_add_si(ri.v, ri.v, 1, PREC);
        arb_upper_exact(t1.v, ri.v); if (arb_gt(t1.v, M_ratio.v)) M_ratio = t1;
        arb_lower_exact(ri_lo.v, ri.v); if (arb_lt(ri_lo.v, M_ratio_lo.v)) M_ratio_lo = ri_lo;

        arb_abs_upper(adk.v, dK.v); if (arb_gt(adk.v, eps_K3.v)) eps_K3 = adk;
    }
    Arb pad("1e-5"); arb_add(sc.c0_tan.v, sc.c0_tan.v, pad.v, PREC); arb_upper_exact(sc.c0_tan.v, sc.c0_tan.v);
    sc.eps_K3 = eps_K3;

    Arb l2d_tail = hk_geom_tail(25, 2, cfg.b_hi), l2d, l2le2;
    arb_sqr(l2d.v, l2d_tail.v, PREC);
    for (int n = 3; n < 25; ++n) {
        arb_sqr(t1.v, c_hi[n].v, PREC); arb_mul_si(t1.v, t1.v, (n+1)*(n+1), PREC); arb_add(l2d.v, l2d.v, t1.v, PREC);
    }
    arb_sqrt(l2d.v, l2d.v, PREC); arb_upper_exact(l2d.v, l2d.v);
    arb_sqr(t1.v, sc.u_hi.v, PREC); arb_mul_si(t1.v, t1.v, 4, PREC);
    arb_sqr(t2.v, sc.c2_hi.v, PREC); arb_mul_si(t2.v, t2.v, 9, PREC);
    arb_add(l2le2.v, t1.v, t2.v, PREC); arb_add_si(l2le2.v, l2le2.v, 1, PREC);
    arb_sqrt(l2le2.v, l2le2.v, PREC); arb_upper_exact(l2le2.v, l2le2.v);

    std::array<Arb, 10> L4, L6; Arb q14, q16;
    arb_set_si(t1.v, 1); arb_div_si(q14.v, t1.v, 4, PREC); arb_div_si(q16.v, t1.v, 6, PREC);
    for (int k = 0; k < 10; ++k) {
        arb_set_si(t1.v, k+1); arb_pow(L4[k].v, t1.v, q14.v, PREC); arb_upper_exact(L4[k].v, L4[k].v);
        arb_set_si(t1.v, chi_L6_pow6(k)); arb_pow(L6[k].v, t1.v, q16.v, PREC); arb_upper_exact(L6[k].v, L6[k].v);
    }

    Arb cg_ge3, chi2_part, chi1_part, tail23;
    arb_mul_si(t1.v, sc.u_hi.v, 12, PREC); arb_mul(t1.v, t1.v, sc.c2_hi.v, PREC);
    arb_mul(t1.v, t1.v, L4[1].v, PREC); arb_mul(t1.v, t1.v, L4[2].v, PREC);
    arb_mul_si(t2.v, sc.c2_hi.v, 3, PREC); arb_mul(t2.v, t2.v, L4[2].v, PREC); arb_sqr(t2.v, t2.v, PREC);
    arb_add(cg_ge3.v, t1.v, t2.v, PREC); arb_upper_exact(cg_ge3.v, cg_ge3.v);

    arb_mul_si(t1.v, eps_K3.v, 3, PREC); arb_mul(t1.v, t1.v, l2d.v, PREC); arb_mul(t1.v, t1.v, l2le2.v, PREC);
    arb_sqr(t2.v, l2d.v, PREC); arb_mul(t2.v, t2.v, eps_K3.v, PREC);
    arb_add(tail23.v, t1.v, t2.v, PREC); arb_upper_exact(tail23.v, tail23.v);

    arb_mul_si(sc.dZ_orth.v, l2d.v, 3, PREC); arb_mul(sc.dZ_orth.v, sc.dZ_orth.v, cg_ge3.v, PREC);
    arb_add(sc.dZ_orth.v, sc.dZ_orth.v, tail23.v, PREC); arb_upper_exact(sc.dZ_orth.v, sc.dZ_orth.v);

    Arb Z_min("0.75"), Z_full_min;
    arb_sub(Z_full_min.v, Z_min.v, sc.dZ_orth.v, PREC); arb_lower_exact(Z_full_min.v, Z_full_min.v);

    arb_pow_ui(t1.v, M_ratio.v, 3, PREC);
    arb_div(t2.v, sc.dZ_orth.v, Z_full_min.v, PREC); arb_add_si(t2.v, t2.v, 1, PREC);
    arb_mul(sc.dom_fac.v, t1.v, t2.v, PREC); arb_upper_exact(sc.dom_fac.v, sc.dom_fac.v);

    arb_pow_ui(t1.v, M_ratio_lo.v, 3, PREC);
    arb_add(t2.v, Z_min.v, sc.dZ_orth.v, PREC); arb_div(t2.v, Z_min.v, t2.v, PREC);
    arb_mul(sc.dom_lo.v, t1.v, t2.v, PREC); arb_lower_exact(sc.dom_lo.v, sc.dom_lo.v);

    arb_mul_si(t1.v, sc.u_hi.v, 2, PREC); arb_mul(t1.v, t1.v, L4[1].v, PREC); arb_sqr(t1.v, t1.v, PREC);
    arb_mul_si(t2.v, sc.c2_hi.v, 6, PREC); arb_add(chi2_part.v, t1.v, t2.v, PREC);
    arb_add(chi2_part.v, chi2_part.v, cg_ge3.v, PREC); arb_upper_exact(chi2_part.v, chi2_part.v);

    Arb num_r, num_d2;
    arb_mul_si(num_r.v, l2d.v, 3, PREC); arb_mul(num_r.v, num_r.v, chi2_part.v, PREC); arb_add(num_r.v, num_r.v, tail23.v, PREC);
    arb_mul(t1.v, cfg.R_MAX.v, sc.dZ_orth.v, PREC); arb_add(t1.v, num_r.v, t1.v, PREC);
    arb_div(sc.delta_r.v, t1.v, Z_full_min.v, PREC); arb_upper_exact(sc.delta_r.v, sc.delta_r.v);

    arb_mul_si(t1.v, sc.u_hi.v, 4, PREC); arb_add(chi1_part.v, t1.v, chi2_part.v, PREC); arb_upper_exact(chi1_part.v, chi1_part.v);
    arb_mul_si(num_d2.v, l2d.v, 3, PREC); arb_mul(num_d2.v, num_d2.v, chi1_part.v, PREC); arb_add(num_d2.v, num_d2.v, tail23.v, PREC);
    arb_upper_exact(num_d2.v, num_d2.v);

    arb_add(t1.v, num_d2.v, sc.dZ_orth.v, PREC); arb_mul_2exp_si(t1.v, t1.v, -1);
    arb_div(sc.delta_lam.v, t1.v, Z_full_min.v, PREC); arb_upper_exact(sc.delta_lam.v, sc.delta_lam.v);

    arb_mul(t1.v, cfg.C2_3_TGT.v, sc.dZ_orth.v, PREC); arb_add(t1.v, num_d2.v, t1.v, PREC);
    arb_div(sc.delta_c2.v, t1.v, Z_full_min.v, PREC); arb_upper_exact(sc.delta_c2.v, sc.delta_c2.v);

    std::array<Arb, 25> ep; for (int n = 0; n < 25; ++n) ep[n] = Arb(1);
    Arb s_all = hk_geom_tail(25, 2, cfg.b_hi), s_ge10 = hk_geom_tail(25, 3, cfg.b_hi), ep_tail;
    for (int k = 0; k < 25; ++k) {
        arb_set_si(t1.v, (k+1)*(k+1)); arb_addmul(s_all.v, t1.v, c_hi[k].v, PREC);
        if (k >= 10) { arb_set_si(t1.v, (k+1)*(k+1)*(k+1)); arb_addmul(s_ge10.v, t1.v, c_hi[k].v, PREC); }
    }
    arb_sqr(t1.v, s_all.v, PREC); arb_mul(ep_tail.v, t1.v, s_ge10.v, PREC); arb_mul_si(ep_tail.v, ep_tail.v, 3, PREC);

    for (int n = 3; n < 8; ++n) {
        Arb s_ep = ep_tail, sqn1; arb_set_si(sqn1.v, n+1); arb_sqrt(sqn1.v, sqn1.v, PREC);
        for (int k1 = 0; k1 < 10; ++k1)
            for (int k2 = 0; k2 < 10; ++k2)
                for (int k3 = 0; k3 < 10; ++k3) {
                    if (k1+k2+k3 < n) continue;
                    int ks[3] = {k1, k2, k3}; std::sort(ks, ks+3); Arb val;
                    if (ks[0] == 0 && ks[1] == 0) {
                        if (ks[2] != n) continue;
                        arb_set_si(t1.v, 1); arb_div_si(val.v, t1.v, n+1, PREC);
                    } else if (ks[0] == 0) {
                        if (std::abs(ks[1]-ks[2]) > n || ks[1]+ks[2] < n || ((ks[1]+ks[2]-n)&1)) continue;
                        arb_mul(val.v, L4[ks[1]].v, L4[ks[2]].v, PREC); arb_div(val.v, val.v, sqn1.v, PREC);
                    } else {
                        if ((k1+k2+k3-n)&1) continue;
                        arb_mul(t1.v, L6[k1].v, L6[k2].v, PREC); arb_mul(t1.v, t1.v, L6[k3].v, PREC);
                        arb_set_si(t2.v, (ks[0]+1)*(ks[1]+1));
                        if (arb_lt(t2.v, t1.v)) arb_set(t1.v, t2.v);
                        arb_div(val.v, t1.v, sqn1.v, PREC);
                    }
                    arb_set_si(t1.v, (k1+1)*(k2+1)*(k3+1));
                    arb_mul(t1.v, t1.v, c_hi[k1].v, PREC); arb_mul(t1.v, t1.v, c_hi[k2].v, PREC); arb_mul(t1.v, t1.v, c_hi[k3].v, PREC);
                    arb_addmul(s_ep.v, t1.v, val.v, PREC);
                }
        arb_div(s_ep.v, s_ep.v, Z_full_min.v, PREC); arb_upper_exact(s_ep.v, s_ep.v);
        Arb one(1); ep[n] = arb_lt(s_ep.v, one.v) ? s_ep : one;
    }
    sc.ep3 = ep[3]; sc.ep4 = ep[4];

    Arb a_q[14]; a_q[0] = Arb(1); a_q[1] = cfg.R_MAX; a_q[2] = cfg.C2_3_TGT;
    for (int j = 3; j < 14; ++j) a_q[j] = ep[j];
    Arb q_num, q_den(1), q_den_sub = hk_geom_tail(13, 2, cfg.b_hi);
    arb_mul_si(q_num.v, sc.c2_hi.v, 3, PREC);
    for (int j = 1; j < 13; ++j) {
        Arb a4, sk(0); arb_pow_ui(a4.v, a_q[j].v, 4, PREC);
        for (int k = std::abs(j-2); k <= j+2; k += 2) { arb_set_si(t1.v, k+1); arb_addmul(sk.v, t1.v, c_hi[k].v, PREC); }
        arb_mul_si(t1.v, a4.v, j+1, PREC); arb_addmul(q_num.v, t1.v, sk.v, PREC);
        arb_mul_si(t1.v, a4.v, (j+1)*(j+1), PREC); arb_addmul(q_den.v, t1.v, c_hi[j].v, PREC);
        arb_addmul(q_den_sub.v, t1.v, c_hi[j].v, PREC);
    }
    Arb lo4(1); arb_sub(lo4.v, lo4.v, q_den_sub.v, PREC);
    if (!arb_is_positive(lo4.v)) { std::fprintf(stderr, "Q4 denominator lo4 <= 0\n"); std::exit(3); }
    // For j >= 13: (j+1) s_j a_j^4 <= 3*(j+1)^2 c_{j-2} <= 3*(14/12)^2 * (j-1)^2 c_{j-2}
    Arb qtail = hk_geom_tail(11, 2, cfg.b_hi);
    arb_mul_si(qtail.v, qtail.v, 3 * 14 * 14, PREC); arb_div_si(qtail.v, qtail.v, 12 * 12, PREC);
    arb_add(q_num.v, q_num.v, qtail.v, PREC);
    arb_div(sc.Q4_ub.v, q_num.v, q_den.v, PREC); arb_add_si(sc.Q4_ub.v, sc.Q4_ub.v, 1, PREC); arb_upper_exact(sc.Q4_ub.v, sc.Q4_ub.v);
    if (!arb_strict_lt(sc.Q4_ub.v, Arb(2).v)) { std::fprintf(stderr, "Q4_ub >= 2\n"); std::exit(3); }

    Arb tail_AD_base = hk_geom_tail(25, 2, cfg.b_hi);
    Arb tail_AD_C = tail_AD_base, tail_AD_T = tail_AD_base, tail_AD_R = tail_AD_base;
    for (int n = 3; n < 25; ++n) {
        arb_set_si(t1.v, (n+1)*(n+1)); arb_mul(t1.v, t1.v, c_hi[n].v, PREC);
        arb_addmul(tail_AD_C.v, t1.v, ep[n].v, PREC);
        arb_sqr(t2.v, ep[n].v, PREC); arb_addmul(tail_AD_T.v, t1.v, t2.v, PREC);
        arb_mul(t2.v, t2.v, ep[n].v, PREC); arb_addmul(tail_AD_R.v, t1.v, t2.v, PREC);
    }
    arb_upper_exact(tail_AD_C.v, tail_AD_C.v); arb_upper_exact(tail_AD_T.v, tail_AD_T.v); arb_upper_exact(tail_AD_R.v, tail_AD_R.v);

    Arb q025("0.25");
    arb_sub(t1.v, cfg.LAM_MIN_U.v, sc.delta_lam.v, PREC); arb_sub(t1.v, q025.v, t1.v, PREC);
    arb_mul_si(t1.v, t1.v, 12, PREC); arb_mul(t1.v, t1.v, sc.c2_hi.v, PREC); arb_add(t1.v, t1.v, tail_AD_C.v, PREC);
    arb_set_si(sc.aD_C.v, 1); arb_sub(sc.aD_C.v, sc.aD_C.v, t1.v, PREC); arb_lower_exact(sc.aD_C.v, sc.aD_C.v);

    arb_sqr(t1.v, cfg.C2_3_TGT.v, PREC); arb_mul_si(t1.v, t1.v, 9, PREC); arb_mul(t1.v, t1.v, sc.c2_hi.v, PREC);
    arb_add(t1.v, t1.v, tail_AD_T.v, PREC); arb_set_si(sc.aD_T.v, 1); arb_sub(sc.aD_T.v, sc.aD_T.v, t1.v, PREC); arb_lower_exact(sc.aD_T.v, sc.aD_T.v);

    arb_pow_ui(t1.v, cfg.C2_3_TGT.v, 3, PREC); arb_mul_si(t1.v, t1.v, 9, PREC); arb_mul(t1.v, t1.v, sc.c2_hi.v, PREC);
    arb_add(t1.v, t1.v, tail_AD_R.v, PREC); arb_set_si(sc.aD_R.v, 1); arb_sub(sc.aD_R.v, sc.aD_R.v, t1.v, PREC); arb_lower_exact(sc.aD_R.v, sc.aD_R.v);

    arb_mul_si(t1.v, sc.u_hi.v, 4, PREC); arb_mul(t1.v, t1.v, sc.delta_r.v, PREC);
    arb_sub(sc.aD_c24.v, sc.aD_C.v, t1.v, PREC); arb_lower_exact(sc.aD_c24.v, sc.aD_c24.v);

    Arb inf_ZC, inf_ZT, inf_ZR;
    arb_mul_si(t1.v, sc.u_hi.v, 4, PREC); arb_mul(t1.v, t1.v, cfg.R_MAX.v, PREC);
    arb_sub(inf_ZC.v, sc.aD_C.v, t1.v, PREC); arb_lower_exact(inf_ZC.v, inf_ZC.v);
    arb_mul(t1.v, t1.v, cfg.R_MAX.v, PREC); arb_sub(inf_ZT.v, sc.aD_T.v, t1.v, PREC); arb_lower_exact(inf_ZT.v, inf_ZT.v);
    arb_mul(t1.v, t1.v, cfg.R_MAX.v, PREC); arb_sub(inf_ZR.v, sc.aD_R.v, t1.v, PREC); arb_lower_exact(inf_ZR.v, inf_ZR.v);
    if (!arb_is_positive(inf_ZC.v) || !arb_is_positive(inf_ZT.v) || !arb_is_positive(inf_ZR.v)) { std::fprintf(stderr, "inf_Z<=0\n"); std::exit(3); }

    arb_div(t1.v, cfg.SUP_RHO_CAP.v, inf_ZC.v, PREC); arb_mul(sc.delta_C.v, t1.v, sc.c3_hi.v, PREC); arb_upper_exact(sc.delta_C.v, sc.delta_C.v);
    Arb mxT = c_hi[15], mxR = c_hi[15];
    for (int n = 3; n < 15; ++n) {
        arb_mul(t1.v, c_hi[n].v, ep[n].v, PREC); arb_upper_exact(t1.v, t1.v); if (arb_gt(t1.v, mxT.v)) mxT = t1;
        arb_mul(t1.v, t1.v, ep[n].v, PREC); arb_upper_exact(t1.v, t1.v); if (arb_gt(t1.v, mxR.v)) mxR = t1;
    }
    arb_mul_si(t1.v, sc.c2_hi.v, 3, PREC); arb_mul(t1.v, t1.v, cfg.C2_3_TGT.v, PREC); arb_mul(t1.v, t1.v, cfg.R9_TGT.v, PREC);
    arb_addmul(t1.v, cfg.SUP_RHO_CAP.v, mxT.v, PREC); arb_div(sc.delta_T.v, t1.v, inf_ZT.v, PREC); arb_upper_exact(sc.delta_T.v, sc.delta_T.v);
    arb_mul_si(t1.v, sc.c2_hi.v, 3, PREC); arb_sqr(t2.v, cfg.C2_3_TGT.v, PREC); arb_mul(t1.v, t1.v, t2.v, PREC); arb_mul(t1.v, t1.v, cfg.R9_TGT.v, PREC);
    arb_addmul(t1.v, cfg.SUP_RHO_CAP.v, mxR.v, PREC); arb_div(sc.delta_R.v, t1.v, inf_ZR.v, PREC); arb_upper_exact(sc.delta_R.v, sc.delta_R.v);

    // Sharp delta_c2_4_num:
    // Term 1: delta_c2
    // Term 2: 4*u_hi * (3*(4*c3/sqrt(3) + L2_diff * chi1_part) + tail23 + sqrt(1 - 3*lam_min_u)*dZ_orth) / Z_full_min
    //   (since |f_1| <= |t|, ||f_1||_{L2} <= 1/sqrt(3), and |E_{<=2}[f_1]| <= sqrt(E_{<=2}[t^2]) <= sqrt(1 - 3*lam_min_u))
    // Term 3: min(eps_K3, (sup_rho / sqrt(3)) * L2_diff)
    Arb s3, ef1_ub, diff_n1, t_n3_b, t_n3_a;
    arb_set_si(s3.v, 3); arb_sqrt(s3.v, s3.v, PREC);
    arb_mul_si(t1.v, cfg.LAM_MIN_U.v, 3, PREC); arb_set_si(ef1_ub.v, 1); arb_sub(ef1_ub.v, ef1_ub.v, t1.v, PREC);
    if (!arb_is_positive(ef1_ub.v)) { std::fprintf(stderr, "1 - 3*lam_min_u <= 0\n"); std::exit(3); }
    arb_sqrt(ef1_ub.v, ef1_ub.v, PREC); arb_upper_exact(ef1_ub.v, ef1_ub.v);
    arb_mul_si(t1.v, sc.c3_hi.v, 4, PREC); arb_div(t1.v, t1.v, s3.v, PREC);
    arb_addmul(t1.v, l2d.v, chi1_part.v, PREC);
    arb_mul_si(t1.v, t1.v, 3, PREC); arb_add(t1.v, t1.v, tail23.v, PREC);
    arb_addmul(t1.v, ef1_ub.v, sc.dZ_orth.v, PREC);
    arb_div(diff_n1.v, t1.v, Z_full_min.v, PREC);
    arb_mul_si(t2.v, sc.u_hi.v, 4, PREC); arb_mul(diff_n1.v, diff_n1.v, t2.v, PREC);
    arb_div(t_n3_b.v, cfg.SUP_RHO_CAP.v, s3.v, PREC); arb_mul(t_n3_b.v, t_n3_b.v, l2d.v, PREC);
    t_n3_a = arb_lt(t_n3_b.v, eps_K3.v) ? t_n3_b : eps_K3;
    arb_add(sc.delta_c2_4_num.v, sc.delta_c2.v, diff_n1.v, PREC);
    arb_add(sc.delta_c2_4_num.v, sc.delta_c2_4_num.v, t_n3_a.v, PREC);
    arb_upper_exact(sc.delta_c2_4_num.v, sc.delta_c2_4_num.v);
    return sc;
}

static void coeff_vec(const Arb& b, const Arb& al, const Arb& be, const Arb& ga,
                      Arb* C, Arb* dCb, Arb* dCa, Arb* dCbe, Arb* dCga, slong prec = PREC) {
    Arb u, c2, du, dc2, b2, t1, t2;
    arb_sqr(b2.v, b.v, prec);
    arb_set_si(t1.v, -3); arb_mul_2exp_si(t2.v, b.v, 1); arb_div(t1.v, t1.v, t2.v, prec); arb_exp(u.v, t1.v, prec);
    arb_set_si(t1.v, -8); arb_div(t1.v, t1.v, t2.v, prec); arb_exp(c2.v, t1.v, prec);
    arb_mul_si(t1.v, u.v, 3, prec); arb_mul_2exp_si(t2.v, b2.v, 1); arb_div(du.v, t1.v, t2.v, prec);
    arb_mul_si(t1.v, c2.v, 8, prec); arb_div(dc2.v, t1.v, t2.v, prec);

    Arb a0, a1, a2, da0, da1, da2;
    arb_mul_si(t1.v, c2.v, 3, prec); arb_set_si(a0.v, 1); arb_sub(a0.v, a0.v, t1.v, prec);
    arb_mul_si(a1.v, u.v, 4, prec); arb_mul_si(a2.v, c2.v, 12, prec);
    arb_mul_si(da0.v, dc2.v, -3, prec); arb_mul_si(da1.v, du.v, 4, prec); arb_mul_si(da2.v, dc2.v, 12, prec);

    Arb ca, sa, cb, sb, cg, sg;
    arb_sin_cos(sa.v, ca.v, al.v, prec); arb_sin_cos(sb.v, cb.v, be.v, prec); arb_sin_cos(sg.v, cg.v, ga.v, prec);
    Arb u0 = cb, u1, u2, du0b, du1b, du2b, du1g, du2g;
    arb_mul(u1.v, sb.v, cg.v, prec); arb_mul(u2.v, sb.v, sg.v, prec);
    arb_neg(du0b.v, sb.v); arb_mul(du1b.v, cb.v, cg.v, prec); arb_mul(du2b.v, cb.v, sg.v, prec);
    arb_mul(du1g.v, sb.v, sg.v, prec); arb_neg(du1g.v, du1g.v); arb_mul(du2g.v, sb.v, cg.v, prec);
    Arb ca2, sa2, u02, u12, u22;
    arb_sqr(ca2.v, ca.v, prec); arb_sqr(sa2.v, sa.v, prec);
    arb_sqr(u02.v, u0.v, prec); arb_sqr(u12.v, u1.v, prec); arb_sqr(u22.v, u2.v, prec);

    Arb c1[3] = {a0, a1, a2}, dc1b[3] = {da0, da1, da2}, c2v[6], dc2b[6], dc2a[6];
    c2v[0] = a0; arb_mul(c2v[1].v, a1.v, ca.v, prec); arb_mul(c2v[2].v, a1.v, sa.v, prec);
    arb_mul(c2v[3].v, a2.v, ca2.v, prec); arb_mul(t1.v, ca.v, sa.v, prec); arb_mul_2exp_si(t2.v, a2.v, 1);
    arb_mul(c2v[4].v, t2.v, t1.v, prec); arb_mul(c2v[5].v, a2.v, sa2.v, prec);
    dc2b[0] = da0; arb_mul(dc2b[1].v, da1.v, ca.v, prec); arb_mul(dc2b[2].v, da1.v, sa.v, prec);
    arb_mul(dc2b[3].v, da2.v, ca2.v, prec); arb_mul_2exp_si(t2.v, da2.v, 1);
    arb_mul(dc2b[4].v, t2.v, t1.v, prec); arb_mul(dc2b[5].v, da2.v, sa2.v, prec);
    arb_zero(dc2a[0].v); arb_mul(dc2a[1].v, a1.v, sa.v, prec); arb_neg(dc2a[1].v, dc2a[1].v);
    arb_mul(dc2a[2].v, a1.v, ca.v, prec); arb_mul_2exp_si(t2.v, a2.v, 1);
    arb_mul(dc2a[3].v, t2.v, t1.v, prec); arb_neg(dc2a[3].v, dc2a[3].v);
    arb_sub(t1.v, ca2.v, sa2.v, prec); arb_mul(dc2a[4].v, t2.v, t1.v, prec); arb_neg(dc2a[5].v, dc2a[3].v);

    Arb c3v[10], dc3b[10], dc3be[10], dc3ga[10];
    auto fill3 = [&](Arb* dst, const Arb& k0, const Arb& k1, const Arb& k2) {
        dst[0] = k0; arb_mul(dst[1].v, k1.v, u0.v, prec); arb_mul(dst[2].v, k1.v, u1.v, prec); arb_mul(dst[3].v, k1.v, u2.v, prec);
        arb_mul(dst[4].v, k2.v, u02.v, prec); Arb k22; arb_mul_2exp_si(k22.v, k2.v, 1);
        arb_mul(t1.v, u0.v, u1.v, prec); arb_mul(dst[5].v, k22.v, t1.v, prec);
        arb_mul(t1.v, u0.v, u2.v, prec); arb_mul(dst[6].v, k22.v, t1.v, prec);
        arb_mul(dst[7].v, k2.v, u12.v, prec); arb_mul(t1.v, u1.v, u2.v, prec); arb_mul(dst[8].v, k22.v, t1.v, prec);
        arb_mul(dst[9].v, k2.v, u22.v, prec);
    };
    fill3(c3v, a0, a1, a2); fill3(dc3b, da0, da1, da2);
    Arb a22; arb_mul_2exp_si(a22.v, a2.v, 1);
    arb_zero(dc3be[0].v); arb_mul(dc3be[1].v, a1.v, du0b.v, prec); arb_mul(dc3be[2].v, a1.v, du1b.v, prec); arb_mul(dc3be[3].v, a1.v, du2b.v, prec);
    arb_mul(t1.v, u0.v, du0b.v, prec); arb_mul(dc3be[4].v, a22.v, t1.v, prec);
    arb_mul(t1.v, du0b.v, u1.v, prec); arb_addmul(t1.v, u0.v, du1b.v, prec); arb_mul(dc3be[5].v, a22.v, t1.v, prec);
    arb_mul(t1.v, du0b.v, u2.v, prec); arb_addmul(t1.v, u0.v, du2b.v, prec); arb_mul(dc3be[6].v, a22.v, t1.v, prec);
    arb_mul(t1.v, u1.v, du1b.v, prec); arb_mul(dc3be[7].v, a22.v, t1.v, prec);
    arb_mul(t1.v, du1b.v, u2.v, prec); arb_addmul(t1.v, u1.v, du2b.v, prec); arb_mul(dc3be[8].v, a22.v, t1.v, prec);
    arb_mul(t1.v, u2.v, du2b.v, prec); arb_mul(dc3be[9].v, a22.v, t1.v, prec);

    arb_zero(dc3ga[0].v); arb_zero(dc3ga[1].v); arb_mul(dc3ga[2].v, a1.v, du1g.v, prec); arb_mul(dc3ga[3].v, a1.v, du2g.v, prec);
    arb_zero(dc3ga[4].v); arb_mul(t1.v, u0.v, du1g.v, prec); arb_mul(dc3ga[5].v, a22.v, t1.v, prec);
    arb_mul(t1.v, u0.v, du2g.v, prec); arb_mul(dc3ga[6].v, a22.v, t1.v, prec);
    arb_mul(t1.v, u1.v, du1g.v, prec); arb_mul(dc3ga[7].v, a22.v, t1.v, prec);
    arb_mul(t1.v, du1g.v, u2.v, prec); arb_addmul(t1.v, u1.v, du2g.v, prec); arb_mul(dc3ga[8].v, a22.v, t1.v, prec);
    arb_mul(t1.v, u2.v, du2g.v, prec); arb_mul(dc3ga[9].v, a22.v, t1.v, prec);

    for (int i = 0; i < N_MONW; ++i) { arb_zero(C[i].v); arb_zero(dCb[i].v); arb_zero(dCa[i].v); arb_zero(dCbe[i].v); arb_zero(dCga[i].v); }
    Arb v12, v13, v23;
    for (const auto& pm : G.prod_map) {
        int i1 = pm[0], i2 = pm[1], i3 = pm[2], w = pm[3];
        arb_mul(v12.v, c1[i1].v, c2v[i2].v, prec); arb_mul(v13.v, c1[i1].v, c3v[i3].v, prec); arb_mul(v23.v, c2v[i2].v, c3v[i3].v, prec);
        arb_addmul(C[w].v, v12.v, c3v[i3].v, prec);
        arb_addmul(dCb[w].v, dc1b[i1].v, v23.v, prec); arb_addmul(dCb[w].v, dc2b[i2].v, v13.v, prec); arb_addmul(dCb[w].v, dc3b[i3].v, v12.v, prec);
        arb_addmul(dCa[w].v, dc2a[i2].v, v13.v, prec); arb_addmul(dCbe[w].v, dc3be[i3].v, v12.v, prec); arb_addmul(dCga[w].v, dc3ga[i3].v, v12.v, prec);
    }
}

struct BoxMoms { Arb mid[N_MON5], iv[N_MON5], dm[4][N_MON5], hs[4], Z_iv; };

static bool box_moms_full(const Arb& b0, const Arb& b1, const Arb& a0, const Arb& a1,
                          const Arb& be0, const Arb& be1, const Arb& g0, const Arb& g1, BoxMoms& out) {
    Arb bm, am, bem, gm, hb, ha, hbe, hg;
    arb_add(bm.v, b0.v, b1.v, PREC); arb_mul_2exp_si(bm.v, bm.v, -1); arb_sub(hb.v, b1.v, b0.v, PREC); arb_mul_2exp_si(hb.v, hb.v, -1);
    arb_add(am.v, a0.v, a1.v, PREC); arb_mul_2exp_si(am.v, am.v, -1); arb_sub(ha.v, a1.v, a0.v, PREC); arb_mul_2exp_si(ha.v, ha.v, -1);
    arb_add(bem.v, be0.v, be1.v, PREC); arb_mul_2exp_si(bem.v, bem.v, -1); arb_sub(hbe.v, be1.v, be0.v, PREC); arb_mul_2exp_si(hbe.v, hbe.v, -1);
    arb_add(gm.v, g0.v, g1.v, PREC); arb_mul_2exp_si(gm.v, gm.v, -1); arb_sub(hg.v, g1.v, g0.v, PREC); arb_mul_2exp_si(hg.v, hg.v, -1);
    out.hs[0] = hb; out.hs[1] = ha; out.hs[2] = hbe; out.hs[3] = hg;

    Arb biv, aiv, beiv, giv;
    arb_add_err_upper(biv.v, bm.v, hb.v); arb_add_err_upper(aiv.v, am.v, ha.v);
    arb_add_err_upper(beiv.v, bem.v, hbe.v); arb_add_err_upper(giv.v, gm.v, hg.v);

    Arb Cm[N_MONW], d1[N_MONW], d2[N_MONW], d3[N_MONW], d4[N_MONW], tmp[N_MONW];
    coeff_vec(bm, am, bem, gm, Cm, d1, d2, d3, d4, PREC);
    coeff_vec(biv, aiv, beiv, giv, tmp, d1, d2, d3, d4, PDER);

    ArbMat L(5, N_MONW), R(5, N_MON5);
    for (int i = 0; i < N_MONW; ++i) {
        arb_set(arb_mat_entry(L.m, 0, i), Cm[i].v);
        arb_set(arb_mat_entry(L.m, 1, i), d1[i].v); arb_set(arb_mat_entry(L.m, 2, i), d2[i].v);
        arb_set(arb_mat_entry(L.m, 3, i), d3[i].v); arb_set(arb_mat_entry(L.m, 4, i), d4[i].v);
    }
    arb_mat_mul(R.m, L.m, G.T84.m, PREC);

    Arb Zm, Z_err(0), ab;
    arb_set(Zm.v, arb_mat_entry(R.m, 0, 0));
    for (int p = 0; p < 4; ++p) { arb_abs_upper(ab.v, arb_mat_entry(R.m, p+1, 0), PDER); arb_addmul(Z_err.v, out.hs[p].v, ab.v, PDER); }
    arb_add_err_upper(out.Z_iv.v, Zm.v, Z_err.v);
    if (!arb_is_positive(out.Z_iv.v)) return false;

    Arb invZ, dZ_over_Z[4];
    arb_inv(invZ.v, out.Z_iv.v, PDER);
    for (int p = 0; p < 4; ++p) arb_mul(dZ_over_Z[p].v, arb_mat_entry(R.m, p+1, 0), invZ.v, PDER);

    Arb Nm, N_err, N_iv, M_mid, M_iv, M_iv2, d, err_j;
    for (int j = 0; j < N_MON5; ++j) {
        arb_set(Nm.v, arb_mat_entry(R.m, 0, j));
        arb_zero(N_err.v);
        for (int p = 0; p < 4; ++p) { arb_abs_upper(ab.v, arb_mat_entry(R.m, p+1, j), PDER); arb_addmul(N_err.v, out.hs[p].v, ab.v, PDER); }
        arb_add_err_upper(N_iv.v, Nm.v, N_err.v);
        arb_div(M_mid.v, Nm.v, Zm.v, PREC); out.mid[j] = M_mid;
        arb_mul(M_iv.v, N_iv.v, invZ.v, PDER);
        arb_zero(err_j.v);
        for (int p = 0; p < 4; ++p) {
            arb_mul(d.v, arb_mat_entry(R.m, p+1, j), invZ.v, PDER);
            arb_submul(d.v, M_iv.v, dZ_over_Z[p].v, PDER);
            arb_abs_upper(ab.v, d.v, PDER); arb_addmul(err_j.v, out.hs[p].v, ab.v, PDER);
        }
        arb_add_err_upper(M_iv2.v, M_mid.v, err_j.v);
        const Arb& M_use = (arb_rad_d(M_iv2.v) < arb_rad_d(M_iv.v)) ? M_iv2 : M_iv;
        arb_zero(err_j.v);
        for (int p = 0; p < 4; ++p) {
            arb_mul(d.v, arb_mat_entry(R.m, p+1, j), invZ.v, PDER);
            arb_submul(d.v, M_use.v, dZ_over_Z[p].v, PDER);
            out.dm[p][j] = d;
            arb_abs_upper(ab.v, d.v, PDER); arb_addmul(err_j.v, out.hs[p].v, ab.v, PDER);
        }
        arb_add_err_upper(out.iv[j].v, M_mid.v, err_j.v);
    }
    return true;
}

struct Blocks {
    ArbMat G0, Wq, Gk[4], H00, Hperp, H0k[3], S5[5];
    explicit Blocks(int d = 13) : G0(d, d), Wq(d, d), H00(d, d), Hperp(d, d) {
        for (int k = 0; k < 4; ++k) Gk[k] = ArbMat(d, d);
        for (int k = 0; k < 3; ++k) H0k[k] = ArbMat(d, d);
        if (d == 13) {
            for (int a = 0; a < 5; ++a) S5[a] = ArbMat(d, d);
        }
    }
};

static void conj_rank1(ArbMat& dst, const ArbMat& M, const Arb* wc, const Arb& alpha, int dim, slong prec) {
    if (arb_is_zero(alpha.v)) { arb_mat_set(dst.m, M.m); return; }
    Arb u[13], s(0), a2s, t1, cross, ww;
    for (int i = 0; i < dim; ++i) {
        arb_zero(u[i].v);
        for (int j = 0; j < dim; ++j) arb_addmul(u[i].v, arb_mat_entry(M.m, i, j), wc[j].v, prec);
        arb_addmul(s.v, wc[i].v, u[i].v, prec);
    }
    arb_sqr(a2s.v, alpha.v, prec); arb_mul(a2s.v, a2s.v, s.v, prec);
    for (int i = 0; i < dim; ++i)
        for (int j = i; j < dim; ++j) {
            arb_set(t1.v, arb_mat_entry(M.m, i, j));
            arb_mul(cross.v, u[i].v, wc[j].v, prec); arb_addmul(cross.v, wc[i].v, u[j].v, prec);
            arb_addmul(t1.v, alpha.v, cross.v, prec);
            arb_mul(ww.v, wc[i].v, wc[j].v, prec); arb_addmul(t1.v, a2s.v, ww.v, prec);
            arb_set(arb_mat_entry(dst.m, i, j), t1.v);
            if (i != j) arb_set(arb_mat_entry(dst.m, j, i), t1.v);
        }
}

static void build_blocks_dim(const Arb* vec, const Arb* sc, const Arb* wc, const Arb& p_alpha,
                             const Arb Qc[4][4], int dim, bool is_deriv,
                             const Arb* dsc, const Arb* mb, Blocks& out, slong prec) {
    Arb ev_phi[13], eb_phi[13], t1, t2, scij, dscij, ep;
    for (int i = 0; i < dim; ++i) {
        eval_poly(ev_phi[i].v, G.phi_idx[i], vec, prec);
        if (is_deriv && dsc) eval_poly(eb_phi[i].v, G.phi_idx[i], mb, prec);
    }
    ArbMat M(dim, dim), Wqm(dim, dim);
    for (int i = 0; i < dim; ++i)
        for (int j = i; j < dim; ++j) {
            eval_poly(ep.v, G.pair_f[i][j], vec, prec);
            arb_mul(scij.v, sc[i].v, sc[j].v, prec); arb_mul(t1.v, scij.v, ep.v, prec);
            if (is_deriv && dsc) {
                Arb epb, vi, vj; eval_poly(epb.v, G.pair_f[i][j], mb, prec);
                arb_mul(dscij.v, dsc[i].v, sc[j].v, prec); arb_addmul(dscij.v, sc[i].v, dsc[j].v, prec);
                arb_addmul(t1.v, dscij.v, epb.v, prec);
                arb_mul(vi.v, dsc[i].v, eb_phi[i].v, prec); arb_addmul(vi.v, sc[i].v, ev_phi[i].v, prec);
                arb_mul(vj.v, dsc[j].v, eb_phi[j].v, prec); arb_addmul(vj.v, sc[j].v, ev_phi[j].v, prec);
                arb_submul(t1.v, vi.v, wc[j].v, prec); arb_submul(t1.v, wc[i].v, vj.v, prec);
            } else if (is_deriv) {
                arb_mul(t2.v, sc[i].v, ev_phi[i].v, prec); arb_submul(t1.v, t2.v, wc[j].v, prec);
                arb_mul(t2.v, sc[j].v, ev_phi[j].v, prec); arb_submul(t1.v, wc[i].v, t2.v, prec);
            } else {
                arb_mul(t2.v, sc[i].v, ev_phi[i].v, prec); arb_submul(t1.v, t2.v, wc[j].v, prec);
                arb_mul(t2.v, sc[j].v, ev_phi[j].v, prec); arb_submul(t1.v, wc[i].v, t2.v, prec);
                arb_addmul(t1.v, wc[i].v, wc[j].v, prec);
            }
            arb_set(arb_mat_entry(M.m, i, j), t1.v); if (i != j) arb_set(arb_mat_entry(M.m, j, i), t1.v);
            if (dim == 13 && i >= 4 && j >= 4) {
                arb_set(arb_mat_entry(Wqm.m, i, j), t1.v); if (i != j) arb_set(arb_mat_entry(Wqm.m, j, i), t1.v);
            }
        }
    conj_rank1(out.G0, M, wc, p_alpha, dim, prec);
    if (dim == 13) conj_rank1(out.Wq, Wqm, wc, p_alpha, dim, prec); else arb_mat_zero(out.Wq.m);

    ArbMat Ga_raw[4];
    for (int a = 0; a < 4; ++a) {
        Ga_raw[a] = ArbMat(dim, dim); int xa = G.x_idxs[a]; Arb ev_xp[13], eb_xp[13];
        for (int i = 0; i < dim; ++i) {
            eval_poly(ev_xp[i].v, G.x_phi_f[a][i], vec, prec);
            if (is_deriv && dsc) eval_poly(eb_xp[i].v, G.x_phi_f[a][i], mb, prec);
        }
        for (int i = 0; i < dim; ++i)
            for (int j = i; j < dim; ++j) {
                eval_poly(ep.v, G.triple_f[a][i][j], vec, prec);
                arb_mul(scij.v, sc[i].v, sc[j].v, prec); arb_mul(t1.v, scij.v, ep.v, prec);
                if (is_deriv && dsc) {
                    Arb epb, vi, vj; eval_poly(epb.v, G.triple_f[a][i][j], mb, prec);
                    arb_mul(dscij.v, dsc[i].v, sc[j].v, prec); arb_addmul(dscij.v, sc[i].v, dsc[j].v, prec);
                    arb_addmul(t1.v, dscij.v, epb.v, prec);
                    arb_mul(vi.v, dsc[i].v, eb_xp[i].v, prec); arb_addmul(vi.v, sc[i].v, ev_xp[i].v, prec);
                    arb_mul(vj.v, dsc[j].v, eb_xp[j].v, prec); arb_addmul(vj.v, sc[j].v, ev_xp[j].v, prec);
                    arb_submul(t1.v, vi.v, wc[j].v, prec); arb_submul(t1.v, wc[i].v, vj.v, prec);
                } else {
                    arb_mul(t2.v, sc[i].v, ev_xp[i].v, prec); arb_submul(t1.v, t2.v, wc[j].v, prec);
                    arb_mul(t2.v, sc[j].v, ev_xp[j].v, prec); arb_submul(t1.v, wc[i].v, t2.v, prec);
                }
                arb_mul(t2.v, wc[i].v, wc[j].v, prec); arb_addmul(t1.v, vec[xa].v, t2.v, prec);
                arb_set(arb_mat_entry(M.m, i, j), t1.v); if (i != j) arb_set(arb_mat_entry(M.m, j, i), t1.v);
            }
        conj_rank1(Ga_raw[a], M, wc, p_alpha, dim, prec);
    }
    for (int k = 0; k < 4; ++k) {
        arb_mat_zero(out.Gk[k].m);
        for (int a = 0; a < 4; ++a)
            for (int i = 0; i < dim; ++i)
                for (int j = 0; j < dim; ++j)
                    arb_addmul(arb_mat_entry(out.Gk[k].m, i, j), Qc[k][a].v, arb_mat_entry(Ga_raw[a].m, i, j), prec);
    }

    ArbMat Hab_raw[10];
    for (int id = 0; id < 10; ++id) {
        Hab_raw[id] = ArbMat(dim, dim); int xab = G.ab_xidx[id]; Arb ev_xx[13], eb_xx[13];
        for (int i = 0; i < dim; ++i) {
            eval_poly(ev_xx[i].v, G.xx_phi_f[id][i], vec, prec);
            if (is_deriv && dsc) eval_poly(eb_xx[i].v, G.xx_phi_f[id][i], mb, prec);
        }
        arb_mat_zero(M.m);
        for (int i = 0; i < dim; ++i)
            for (int j = i; j < dim; ++j) {
                if (i >= 4 && j >= 4) continue;
                eval_poly(ep.v, G.quad_f[id][i][j], vec, prec);
                arb_mul(scij.v, sc[i].v, sc[j].v, prec); arb_mul(t1.v, scij.v, ep.v, prec);
                if (is_deriv && dsc) {
                    Arb epb, vi, vj; eval_poly(epb.v, G.quad_f[id][i][j], mb, prec);
                    arb_mul(dscij.v, dsc[i].v, sc[j].v, prec); arb_addmul(dscij.v, sc[i].v, dsc[j].v, prec);
                    arb_addmul(t1.v, dscij.v, epb.v, prec);
                    arb_mul(vi.v, dsc[i].v, eb_xx[i].v, prec); arb_addmul(vi.v, sc[i].v, ev_xx[i].v, prec);
                    arb_mul(vj.v, dsc[j].v, eb_xx[j].v, prec); arb_addmul(vj.v, sc[j].v, ev_xx[j].v, prec);
                    arb_submul(t1.v, vi.v, wc[j].v, prec); arb_submul(t1.v, wc[i].v, vj.v, prec);
                } else {
                    arb_mul(t2.v, sc[i].v, ev_xx[i].v, prec); arb_submul(t1.v, t2.v, wc[j].v, prec);
                    arb_mul(t2.v, sc[j].v, ev_xx[j].v, prec); arb_submul(t1.v, wc[i].v, t2.v, prec);
                }
                arb_mul(t2.v, wc[i].v, wc[j].v, prec); arb_addmul(t1.v, vec[xab].v, t2.v, prec);
                arb_set(arb_mat_entry(M.m, i, j), t1.v); if (i != j) arb_set(arb_mat_entry(M.m, j, i), t1.v);
            }
        conj_rank1(Hab_raw[id], M, wc, p_alpha, dim, prec);
    }

    arb_mat_zero(out.H00.m);
    for (int a = 0; a < 4; ++a)
        for (int b = 0; b < 4; ++b) {
            arb_mul(t1.v, Qc[0][a].v, Qc[0][b].v, prec); int id = G.ab_to_id[a][b];
            for (int i = 0; i < dim; ++i)
                for (int j = 0; j < dim; ++j)
                    arb_addmul(arb_mat_entry(out.H00.m, i, j), t1.v, arb_mat_entry(Hab_raw[id].m, i, j), prec);
        }
    arb_mat_zero(out.Hperp.m);
    for (int a = 0; a < 4; ++a) arb_mat_add(out.Hperp.m, out.Hperp.m, Hab_raw[G.ab_to_id[a][a]].m, prec);
    arb_mat_sub(out.Hperp.m, out.Hperp.m, out.H00.m, prec);
    for (int k = 0; k < 3; ++k) {
        arb_mat_zero(out.H0k[k].m);
        for (int a = 0; a < 4; ++a)
            for (int b = 0; b < 4; ++b) {
                arb_mul(t1.v, Qc[0][a].v, Qc[k+1][b].v, prec); int id = G.ab_to_id[a][b];
                for (int i = 0; i < dim; ++i)
                    for (int j = 0; j < dim; ++j)
                        arb_addmul(arb_mat_entry(out.H0k[k].m, i, j), t1.v, arb_mat_entry(Hab_raw[id].m, i, j), prec);
            }
    }
    if (dim == 13) {
        static const int kl_k[6] = {1, 1, 1, 2, 2, 3};
        static const int kl_l[6] = {1, 2, 3, 2, 3, 3};
        ArbMat Hkl[6];
        for (int m = 0; m < 6; ++m) {
            Hkl[m] = ArbMat(13, 13);
            arb_mat_zero(Hkl[m].m);
            int kk = kl_k[m], ll = kl_l[m];
            for (int a = 0; a < 4; ++a)
                for (int b = 0; b < 4; ++b) {
                    arb_mul(t1.v, Qc[kk][a].v, Qc[ll][b].v, prec); int id = G.ab_to_id[a][b];
                    for (int i = 0; i < 13; ++i)
                        for (int j = 0; j < 13; ++j)
                            arb_addmul(arb_mat_entry(Hkl[m].m, i, j), t1.v, arb_mat_entry(Hab_raw[id].m, i, j), prec);
                }
        }
        Arb s2, inv_s2, inv_s6;
        arb_set_si(t1.v, 2); arb_sqrt(s2.v, t1.v, prec);
        arb_inv(inv_s2.v, s2.v, prec);
        arb_set_si(t1.v, 6); arb_sqrt(t2.v, t1.v, prec); arb_inv(inv_s6.v, t2.v, prec);
        // S0 = (H11 - H22)/sqrt(2), S1 = (H11 + H22 - 2*H33)/sqrt(6), S2 = sqrt(2)*H12, S3 = sqrt(2)*H13, S4 = sqrt(2)*H23
        arb_mat_sub(out.S5[0].m, Hkl[0].m, Hkl[3].m, prec); arb_mat_scalar_mul_arb(out.S5[0].m, out.S5[0].m, inv_s2.v, prec);
        arb_mat_add(out.S5[1].m, Hkl[0].m, Hkl[3].m, prec);
        for (int i = 0; i < 13; ++i)
            for (int j = 0; j < 13; ++j) {
                arb_mul_2exp_si(t1.v, arb_mat_entry(Hkl[5].m, i, j), 1);
                arb_sub(arb_mat_entry(out.S5[1].m, i, j), arb_mat_entry(out.S5[1].m, i, j), t1.v, prec);
            }
        arb_mat_scalar_mul_arb(out.S5[1].m, out.S5[1].m, inv_s6.v, prec);
        arb_mat_scalar_mul_arb(out.S5[2].m, Hkl[1].m, s2.v, prec);
        arb_mat_scalar_mul_arb(out.S5[3].m, Hkl[2].m, s2.v, prec);
        arb_mat_scalar_mul_arb(out.S5[4].m, Hkl[4].m, s2.v, prec);
    }
}

struct FastCache {
    Arb G0_op, G0_n, DH_n, DH3_n, H0k_n, eG0, eWq, eGk[4], eH00, eHp, eH0k[3], eS5_tot;
    double eG0_p[4], G0_f[169], Wq_f[169], Gk_f[4][169], H00_f[169], Hp_f[169], H0k_f[3][169], S5_f[5][169];
};

static void prep_fast_cache(int dim, const Blocks& bm, const Blocks der[4], const Arb hs[4], FastCache& fc) {
    Arb fn, t1, eDH(0), eDH3(0), one3; ArbMat dH(dim, dim), dH3(dim, dim), Hp3(dim, dim);
    arb_set_si(t1.v, 1); arb_div_si(one3.v, t1.v, 3, PDER);
    arb_zero(fc.eG0.v); arb_zero(fc.eWq.v); arb_zero(fc.eH00.v); arb_zero(fc.eHp.v); arb_zero(fc.eS5_tot.v);
    for (int k = 0; k < 4; ++k) arb_zero(fc.eGk[k].v);
    for (int k = 0; k < 3; ++k) arb_zero(fc.eH0k[k].v);
    Arb eS5[5]; for (int a = 0; a < 5; ++a) arb_zero(eS5[a].v);
    for (int p = 0; p < 4; ++p) {
        op_norm_sym_ub(fn.v, der[p].G0.m, PDER); arb_mul(t1.v, hs[p].v, fn.v, PDER);
        fc.eG0_p[p] = arb_mid_d(t1.v); arb_add(fc.eG0.v, fc.eG0.v, t1.v, PDER);
        fast_norm_ub(fn.v, der[p].Wq.m, PDER); arb_addmul(fc.eWq.v, hs[p].v, fn.v, PDER);
        for (int k = 0; k < 4; ++k) { fast_norm_ub(fn.v, der[p].Gk[k].m, PDER); arb_addmul(fc.eGk[k].v, hs[p].v, fn.v, PDER); }
        fast_norm_ub(fn.v, der[p].H00.m, PDER); arb_addmul(fc.eH00.v, hs[p].v, fn.v, PDER);
        op_norm_sym_ub(fn.v, der[p].Hperp.m, PDER); arb_addmul(fc.eHp.v, hs[p].v, fn.v, PDER);
        for (int k = 0; k < 3; ++k) { fast_norm_ub(fn.v, der[p].H0k[k].m, PDER); arb_addmul(fc.eH0k[k].v, hs[p].v, fn.v, PDER); }
        arb_mat_sub(dH.m, der[p].H00.m, der[p].Hperp.m, PDER);
        fast_norm_ub(fn.v, dH.m, PDER); arb_addmul(eDH.v, hs[p].v, fn.v, PDER);
        if (dim == 13) {
            arb_mat_scalar_mul_arb(Hp3.m, der[p].Hperp.m, one3.v, PDER);
            arb_mat_sub(dH3.m, der[p].H00.m, Hp3.m, PDER);
            fast_norm_ub(fn.v, dH3.m, PDER); arb_addmul(eDH3.v, hs[p].v, fn.v, PDER);
            for (int a = 0; a < 5; ++a) {
                op_norm_sym_ub(fn.v, der[p].S5[a].m, PDER);
                arb_addmul(eS5[a].v, hs[p].v, fn.v, PDER);
            }
        }
    }
    arb_upper_exact(fc.eG0.v, fc.eG0.v); arb_upper_exact(fc.eWq.v, fc.eWq.v);
    arb_upper_exact(fc.eH00.v, fc.eH00.v); arb_upper_exact(fc.eHp.v, fc.eHp.v);
    for (int k = 0; k < 4; ++k) arb_upper_exact(fc.eGk[k].v, fc.eGk[k].v);
    for (int k = 0; k < 3; ++k) arb_upper_exact(fc.eH0k[k].v, fc.eH0k[k].v);
    if (dim == 13) {
        Arb s_sq(0), two3;
        for (int a = 0; a < 5; ++a) { arb_upper_exact(eS5[a].v, eS5[a].v); arb_addmul(s_sq.v, eS5[a].v, eS5[a].v, PDER); }
        arb_set_si(t1.v, 2); arb_div_si(two3.v, t1.v, 3, PDER);
        arb_mul(s_sq.v, s_sq.v, two3.v, PDER);
        arb_sqrt(fc.eS5_tot.v, s_sq.v, PDER); arb_upper_exact(fc.eS5_tot.v, fc.eS5_tot.v);
    }

    op_norm_sym_ub(fc.G0_op.v, bm.G0.m, PDER); arb_add(fc.G0_op.v, fc.G0_op.v, fc.eG0.v, PDER); arb_upper_exact(fc.G0_op.v, fc.G0_op.v);
    op_norm_sym_ub(fc.G0_n.v, bm.Gk[0].m, PDER); arb_add(fc.G0_n.v, fc.G0_n.v, fc.eGk[0].v, PDER); arb_upper_exact(fc.G0_n.v, fc.G0_n.v);
    arb_mat_sub(dH.m, bm.H00.m, bm.Hperp.m, PDER);
    op_norm_sym_ub(fc.DH_n.v, dH.m, PDER); arb_add(fc.DH_n.v, fc.DH_n.v, eDH.v, PDER); arb_upper_exact(fc.DH_n.v, fc.DH_n.v);
    if (dim == 13) {
        arb_mat_scalar_mul_arb(Hp3.m, bm.Hperp.m, one3.v, PDER);
        arb_mat_sub(dH3.m, bm.H00.m, Hp3.m, PDER);
        op_norm_sym_ub(fc.DH3_n.v, dH3.m, PDER); arb_add(fc.DH3_n.v, fc.DH3_n.v, eDH3.v, PDER); arb_upper_exact(fc.DH3_n.v, fc.DH3_n.v);
    }
    arb_zero(fc.H0k_n.v);
    for (int k = 0; k < 3; ++k) {
        op_norm_sym_ub(t1.v, bm.H0k[k].m, PDER); arb_add(t1.v, t1.v, fc.eH0k[k].v, PDER);
        arb_addmul(fc.H0k_n.v, t1.v, t1.v, PDER);
    }
    arb_sqrt(fc.H0k_n.v, fc.H0k_n.v, PDER); arb_upper_exact(fc.H0k_n.v, fc.H0k_n.v);

    for (int i = 0; i < dim; ++i)
        for (int j = 0; j < dim; ++j) {
            int ij = i*dim + j;
            fc.G0_f[ij] = arb_mid_d(arb_mat_entry(bm.G0.m, i, j));
            fc.Wq_f[ij] = arb_mid_d(arb_mat_entry(bm.Wq.m, i, j));
            for (int k = 0; k < 4; ++k) fc.Gk_f[k][ij] = arb_mid_d(arb_mat_entry(bm.Gk[k].m, i, j));
            fc.H00_f[ij] = arb_mid_d(arb_mat_entry(bm.H00.m, i, j));
            fc.Hp_f[ij] = arb_mid_d(arb_mat_entry(bm.Hperp.m, i, j));
            for (int k = 0; k < 3; ++k) fc.H0k_f[k][ij] = arb_mid_d(arb_mat_entry(bm.H0k[k].m, i, j));
            if (dim == 13) {
                for (int a = 0; a < 5; ++a) fc.S5_f[a][ij] = arb_mid_d(arb_mat_entry(bm.S5[a].m, i, j));
            }
        }
}

struct VLeaf { Arb va, vb; int ss_idx; int tau_idx; double ev; };
static const char* SS_STRS[4] = {"0", "0.3", "0.6", "1"};
static const double SS_VALS[4] = {0.0, 0.3, 0.6, 1.0};
static const int TAU1_NUM[4] = {45, 60, 75, 90};
static const double TAU1_VALS[4] = {0.45, 0.60, 0.75, 0.90};

static bool fast_phase1(int dim, const FastCache& fc, const Arb& aD_lo, const Arb& kap,
                        const Arb& lam_le2, int max_vd, std::vector<VLeaf>& leaves) {
    leaves.clear();
    double eG0 = arb_mid_d(fc.eG0.v), eWq = arb_mid_d(fc.eWq.v), eGk[4], eH0k[3];
    for (int k = 0; k < 4; ++k) eGk[k] = arb_mid_d(fc.eGk[k].v);
    double eH00 = arb_mid_d(fc.eH00.v), eHp = arb_mid_d(fc.eHp.v), eS5t = arb_mid_d(fc.eS5_tot.v);
    for (int k = 0; k < 3; ++k) eH0k[k] = arb_mid_d(fc.eH0k[k].v);
    double aD_f = arb_mid_d(aD_lo.v), kap_f = arb_mid_d(kap.v), lam_f = arb_mid_d(lam_le2.v);
    double G0n_f = arb_mid_d(fc.G0_n.v), DHn_f = arb_mid_d((dim == 13 ? fc.DH3_n : fc.DH_n).v), H0kn_f = arb_mid_d(fc.H0k_n.v);

    struct VItem { Arb va, vb; int vd; };
    std::vector<VItem> vstack;
    for (int i = 0; i < 8; ++i) {
        Arb a, b; arb_set_si(a.v, -8+2*i); arb_mul_2exp_si(a.v, a.v, -3);
        arb_set_si(b.v, -8+2*(i+1)); arb_mul_2exp_si(b.v, b.v, -3);
        vstack.push_back({a, b, 0});
    }
    double R_f[169], Rinv_f[169], Ak_f[3][169], S_base[169], S_l1[169], S_l2[169], S_f[169], tmp[169];
    while (!vstack.empty()) {
        VItem cur = vstack.back(); vstack.pop_back();
        if (leaves.size() + vstack.size() > 96) return false;
        double va_f = arb_mid_d(cur.va.v), vb_f = arb_mid_d(cur.vb.v), vm_f = 0.5*(va_f+vb_f), vr_f = 0.5*(vb_f-va_f);
        double sig_f = (va_f*vb_f > 0.0) ? std::sqrt(std::max(0.0, 1.0 - std::pow(std::min(std::fabs(va_f), std::fabs(vb_f)), 2))) : 1.0;
        double v0sq_min = (va_f*vb_f <= 0.0) ? 0.0 : std::min(va_f*va_f, vb_f*vb_f), v0sq_max = std::max(va_f*va_f, vb_f*vb_f);
        double vm2_f = 0.5*(v0sq_min+v0sq_max), vr2_f = 0.5*(v0sq_max-v0sq_min);
        double sig2_f = 1.0 - v0sq_min;

        int best_ss = -1, best_tau = 0; double best_ev = -9.9;
        auto eval_cand = [&](double ss_f, double vr_use, double vr2_use, double vm2_use, double sig_use, double sig2_use, int& out_tau) -> double {
            out_tau = 0;
            double wm1 = 1.0/(aD_f-kap_f), ws = 1.0/(aD_f+kap_f*ss_f), wps = -kap_f/std::pow(aD_f+kap_f*ss_f, 2);
            double q2 = (wm1-ws-wps*(-1.0-ss_f))/std::pow(-1.0-ss_f, 2), q0 = ws-wps*ss_f+q2*ss_f*ss_f, q1 = wps-2.0*q2*ss_f;
            double s_ak = 0.0;
            for (int k = 0; k < 3; ++k) s_ak += std::pow(std::fabs(q1)*eGk[k+1] + 2.0*q2*std::fabs(vm_f)*eH0k[k], 2);
            double hp_c = (dim == 13) ? ((1.0 - vm2_use) / 3.0) : (1.0 - vm2_use);
            double err = std::fabs(q0)*eG0 + q2*eWq + std::fabs(q1)*std::fabs(vm_f)*eGk[0]
                       + q2*(vm2_use*eH00 + hp_c*eHp) + sig_use*std::sqrt(s_ak)
                       + ((dim == 13) ? (q2*sig2_use*eS5t) : 0.0);
            double scal = std::fabs(q1)*vr_use*G0n_f + q2*vr2_use*DHn_f + q2*2.0*vr_use*sig_use*H0kn_f + err;
            for (int i = 0; i < dim; ++i)
                for (int j = 0; j < dim; ++j) {
                    int ij = i*dim + j;
                    double mb = q0*fc.G0_f[ij] + q2*fc.Wq_f[ij] + q1*vm_f*fc.Gk_f[0][ij] + q2*(vm2_use*fc.H00_f[ij] + hp_c*fc.Hp_f[ij]);
                    R_f[ij] = ((i == j) ? (lam_f - scal) : 0.0) - mb;
                }
            if (!chol_inv_d(R_f, nullptr, Rinv_f, dim)) return -9.9;
            for (int i = 0; i < dim*dim; ++i) S_l1[i] = 0.0;
            for (int k = 0; k < 3; ++k) {
                for (int ij = 0; ij < dim*dim; ++ij) Ak_f[k][ij] = sig_use*(q1*fc.Gk_f[k+1][ij] + 2.0*q2*vm_f*fc.H0k_f[k][ij]);
                for (int i = 0; i < dim; ++i)
                    for (int j = 0; j < dim; ++j) { double s = 0.0; for (int m = 0; m < dim; ++m) s += Rinv_f[i*dim+m]*Ak_f[k][m*dim+j]; tmp[i*dim+j] = s; }
                for (int i = 0; i < dim; ++i)
                    for (int j = 0; j < dim; ++j) { double s = 0.0; for (int m = 0; m < dim; ++m) s += Ak_f[k][i*dim+m]*tmp[m*dim+j]; S_l1[i*dim+j] += s; }
            }
            if (dim != 13) {
                for (int i = 0; i < dim*dim; ++i) S_f[i] = R_f[i] - S_l1[i];
                return min_eig_sym_d(S_f, dim);
            }
            for (int i = 0; i < 169; ++i) S_l2[i] = 0.0;
            double c_l2 = (2.0 / 3.0) * std::pow(q2 * sig2_use, 2);
            for (int a = 0; a < 5; ++a) {
                for (int i = 0; i < 13; ++i)
                    for (int j = 0; j < 13; ++j) { double s = 0.0; for (int m = 0; m < 13; ++m) s += Rinv_f[i*13+m]*fc.S5_f[a][m*13+j]; tmp[i*13+j] = s; }
                for (int i = 0; i < 13; ++i)
                    for (int j = 0; j < 13; ++j) { double s = 0.0; for (int m = 0; m < 13; ++m) s += fc.S5_f[a][i*13+m]*tmp[m*13+j]; S_l2[i*13+j] += c_l2 * s; }
            }
            double bev = -9.9;
            for (int ti = 0; ti < 4; ++ti) {
                double inv_t1 = 1.0 / TAU1_VALS[ti], inv_t2 = 1.0 / (1.0 - TAU1_VALS[ti]);
                for (int ij = 0; ij < 169; ++ij) S_f[ij] = R_f[ij] - inv_t1*S_l1[ij] - inv_t2*S_l2[ij];
                double ev = min_eig_sym_d(S_f, 13);
                if (ev > bev) { bev = ev; out_tau = ti; }
            }
            (void)S_base;
            return bev;
        };
        for (int si = 0; si < 4; ++si) {
            int ti = 0;
            double ev = eval_cand(SS_VALS[si], vr_f, vr2_f, vm2_f, sig_f, sig2_f, ti);
            if (ev > best_ev) { best_ev = ev; best_ss = si; best_tau = ti; }
        }
        if (best_ev < 5e-5) {
            double sig0 = std::sqrt(std::max(0.0, 1.0-vm_f*vm_f)), bev0 = -9.9;
            for (int si = 0; si < 4; ++si) { int ti = 0; double ev0 = eval_cand(SS_VALS[si], 0.0, 0.0, vm_f*vm_f, sig0, 1.0-vm_f*vm_f, ti); if (ev0 > bev0) bev0 = ev0; }
            if (bev0 <= 1e-5 || cur.vd >= max_vd) return false;
            Arb vm_a; arb_add(vm_a.v, cur.va.v, cur.vb.v, PREC); arb_mul_2exp_si(vm_a.v, vm_a.v, -1);
            vstack.push_back({vm_a, cur.vb, cur.vd+1}); vstack.push_back({cur.va, vm_a, cur.vd+1});
        } else {
            leaves.push_back({cur.va, cur.vb, best_ss, best_tau, best_ev});
        }
    }
    std::sort(leaves.begin(), leaves.end(), [](const VLeaf& a, const VLeaf& b) { return a.ev < b.ev; });
    return true;
}

static bool fast_phase2(int dim, const Blocks& bm, const FastCache& fc, const Arb& aD_lo, const Arb& kap,
                        const Arb& lam_le2, const std::vector<VLeaf>& leaves) {
    ArbMat W_mat(dim, dim), Bk(dim, dim), Va(dim, dim), VB(dim, dim), VBt(dim, dim), P(dim, dim), S_sum(dim, dim), S_l2(dim, dim), S_mat(dim, dim);
    Arb vm, vr, sig, sig2, v0sq_min, v0sq_max, vm2, vr2, wm1, ws, wps, q2, q0, q1, t1, t2, err_a, scal, inv_scale;
    Arb one3; arb_set_si(t1.v, 1); arb_div_si(one3.v, t1.v, 3, PREC);
    for (const auto& lf : leaves) {
        arb_add(vm.v, lf.va.v, lf.vb.v, PREC); arb_mul_2exp_si(vm.v, vm.v, -1);
        arb_sub(vr.v, lf.vb.v, lf.va.v, PREC); arb_mul_2exp_si(vr.v, vr.v, -1);
        Arb abs_a, abs_b; arb_abs(abs_a.v, lf.va.v); arb_abs(abs_b.v, lf.vb.v);
        if (arb_strict_gt(lf.va.v, Arb(0).v) || arb_strict_lt(lf.vb.v, Arb(0).v)) {
            const Arb& mn = arb_lt(abs_a.v, abs_b.v) ? abs_a : abs_b;
            arb_sqr(v0sq_min.v, mn.v, PREC); arb_lower_exact(v0sq_min.v, v0sq_min.v);
            arb_set_si(t2.v, 1); arb_sub(sig2.v, t2.v, v0sq_min.v, PREC); arb_upper_exact(sig2.v, sig2.v);
            arb_sqrt(sig.v, sig2.v, PREC); arb_upper_exact(sig.v, sig.v);
        } else { sig = Arb(1); sig2 = Arb(1); v0sq_min = Arb(0); }
        const Arb& mx = arb_gt(abs_a.v, abs_b.v) ? abs_a : abs_b;
        arb_sqr(v0sq_max.v, mx.v, PREC); arb_upper_exact(v0sq_max.v, v0sq_max.v);
        arb_add(vm2.v, v0sq_min.v, v0sq_max.v, PREC); arb_mul_2exp_si(vm2.v, vm2.v, -1);
        arb_sub(vr2.v, v0sq_max.v, v0sq_min.v, PREC); arb_mul_2exp_si(vr2.v, vr2.v, -1);

        Arb ss(SS_STRS[lf.ss_idx]);
        arb_sub(t1.v, aD_lo.v, kap.v, PREC); arb_inv(wm1.v, t1.v, PREC);
        arb_mul(t1.v, kap.v, ss.v, PREC); arb_add(t1.v, aD_lo.v, t1.v, PREC); arb_inv(ws.v, t1.v, PREC);
        arb_sqr(t2.v, t1.v, PREC); arb_neg(wps.v, kap.v); arb_div(wps.v, wps.v, t2.v, PREC);

        Arb m1_ss; arb_set_si(t1.v, -1); arb_sub(m1_ss.v, t1.v, ss.v, PREC);
        arb_sub(t1.v, wm1.v, ws.v, PREC); arb_submul(t1.v, wps.v, m1_ss.v, PREC);
        arb_sqr(t2.v, m1_ss.v, PREC); arb_div(q2.v, t1.v, t2.v, PREC);
        if (!arb_is_positive(q2.v)) return false;
        arb_sqr(t1.v, ss.v, PREC); arb_mul(q0.v, q2.v, t1.v, PREC); arb_add(q0.v, q0.v, ws.v, PREC); arb_submul(q0.v, wps.v, ss.v, PREC);
        arb_mul_2exp_si(t1.v, q2.v, 1); arb_mul(t1.v, t1.v, ss.v, PREC); arb_sub(q1.v, wps.v, t1.v, PREC);

        Arb aq0, aq1, avm, s_ak(0), one_m_vm2, hp_coeff;
        arb_abs_upper(aq0.v, q0.v); arb_abs_upper(aq1.v, q1.v); arb_abs_upper(avm.v, vm.v);
        arb_set_si(one_m_vm2.v, 1); arb_sub(one_m_vm2.v, one_m_vm2.v, vm2.v, PREC);
        if (dim == 13) arb_mul(hp_coeff.v, one_m_vm2.v, one3.v, PREC); else hp_coeff = one_m_vm2;
        for (int k = 0; k < 3; ++k) {
            arb_mul(t1.v, aq1.v, fc.eGk[k+1].v, PREC);
            arb_mul_2exp_si(t2.v, q2.v, 1); arb_mul(t2.v, t2.v, avm.v, PREC);
            arb_addmul(t1.v, t2.v, fc.eH0k[k].v, PREC); arb_addmul(s_ak.v, t1.v, t1.v, PREC);
        }
        arb_sqrt(s_ak.v, s_ak.v, PREC);
        arb_mul(err_a.v, aq0.v, fc.eG0.v, PREC); arb_addmul(err_a.v, q2.v, fc.eWq.v, PREC);
        arb_mul(t1.v, aq1.v, avm.v, PREC); arb_addmul(err_a.v, t1.v, fc.eGk[0].v, PREC);
        arb_mul(t1.v, vm2.v, fc.eH00.v, PREC); arb_addmul(t1.v, hp_coeff.v, fc.eHp.v, PREC);
        arb_addmul(err_a.v, q2.v, t1.v, PREC); arb_addmul(err_a.v, sig.v, s_ak.v, PREC);
        if (dim == 13) {
            arb_mul(t1.v, q2.v, sig2.v, PREC);
            arb_addmul(err_a.v, t1.v, fc.eS5_tot.v, PREC);
        }
        arb_upper_exact(err_a.v, err_a.v);

        arb_mul(scal.v, aq1.v, vr.v, PREC); arb_mul(scal.v, scal.v, fc.G0_n.v, PREC);
        arb_mul(t1.v, q2.v, vr2.v, PREC); arb_addmul(scal.v, t1.v, (dim == 13 ? fc.DH3_n : fc.DH_n).v, PREC);
        arb_mul_2exp_si(t1.v, q2.v, 1); arb_mul(t1.v, t1.v, vr.v, PREC); arb_mul(t1.v, t1.v, sig.v, PREC);
        arb_addmul(scal.v, t1.v, fc.H0k_n.v, PREC); arb_add(scal.v, scal.v, err_a.v, PREC); arb_upper_exact(scal.v, scal.v);

        Arb diag_shift, q1vm, q2vm2, q2hp;
        arb_sub(diag_shift.v, lam_le2.v, scal.v, PREC);
        arb_mul(q1vm.v, q1.v, vm.v, PREC); arb_mul(q2vm2.v, q2.v, vm2.v, PREC); arb_mul(q2hp.v, q2.v, hp_coeff.v, PREC);
        for (int i = 0; i < dim; ++i)
            for (int j = 0; j < dim; ++j) {
                arb_mul(t1.v, q0.v, arb_mat_entry(bm.G0.m, i, j), PREC);
                arb_addmul(t1.v, q2.v, arb_mat_entry(bm.Wq.m, i, j), PREC);
                arb_addmul(t1.v, q1vm.v, arb_mat_entry(bm.Gk[0].m, i, j), PREC);
                arb_addmul(t1.v, q2vm2.v, arb_mat_entry(bm.H00.m, i, j), PREC);
                arb_addmul(t1.v, q2hp.v, arb_mat_entry(bm.Hperp.m, i, j), PREC);
                arb_neg(arb_mat_entry(W_mat.m, i, j), t1.v);
                if (i == j) arb_add(arb_mat_entry(W_mat.m, i, j), arb_mat_entry(W_mat.m, i, j), diag_shift.v, PREC);
            }

        // Fast 160-bit congruence certificate: W >> 0 and W^{-1} <= inv_scale * Va^T Va
        if (!cong_pd_arb(W_mat.m, Va, inv_scale, PREC)) return false;
        arb_mat_zero(S_sum.m);
        Arb q1s, q2vs; arb_mul(q1s.v, sig.v, q1.v, PREC);
        arb_mul_2exp_si(q2vs.v, q2.v, 1); arb_mul(q2vs.v, q2vs.v, vm.v, PREC); arb_mul(q2vs.v, q2vs.v, sig.v, PREC);
        for (int k = 0; k < 3; ++k) {
            for (int i = 0; i < dim; ++i)
                for (int j = 0; j < dim; ++j) {
                    arb_mul(arb_mat_entry(Bk.m, i, j), q1s.v, arb_mat_entry(bm.Gk[k+1].m, i, j), PREC);
                    arb_addmul(arb_mat_entry(Bk.m, i, j), q2vs.v, arb_mat_entry(bm.H0k[k].m, i, j), PREC);
                }
            arb_mat_mul(VB.m, Va.m, Bk.m, PREC);
            arb_mat_transpose(VBt.m, VB.m);
            arb_mat_mul(P.m, VBt.m, VB.m, PREC);
            arb_mat_add(S_sum.m, S_sum.m, P.m, PREC);
        }
        if (dim == 13) {
            Arb inv_t1, inv_t2, c_l2;
            arb_set_si(t1.v, 100); arb_div_si(inv_t1.v, t1.v, TAU1_NUM[lf.tau_idx], PREC);
            arb_div_si(inv_t2.v, t1.v, 100 - TAU1_NUM[lf.tau_idx], PREC);
            arb_mul(t1.v, inv_scale.v, inv_t1.v, PREC);
            arb_mat_scalar_mul_arb(S_sum.m, S_sum.m, t1.v, PREC);

            arb_mat_zero(S_l2.m);
            for (int a = 0; a < 5; ++a) {
                arb_mat_mul(VB.m, Va.m, bm.S5[a].m, PREC);
                arb_mat_transpose(VBt.m, VB.m);
                arb_mat_mul(P.m, VBt.m, VB.m, PREC);
                arb_mat_add(S_l2.m, S_l2.m, P.m, PREC);
            }
            arb_mul(t1.v, q2.v, sig2.v, PREC); arb_sqr(c_l2.v, t1.v, PREC);
            arb_mul_si(c_l2.v, c_l2.v, 2, PREC); arb_div_si(c_l2.v, c_l2.v, 3, PREC);
            arb_mul(c_l2.v, c_l2.v, inv_scale.v, PREC); arb_mul(c_l2.v, c_l2.v, inv_t2.v, PREC);
            arb_mat_scalar_mul_arb(S_l2.m, S_l2.m, c_l2.v, PREC);
            arb_mat_add(S_sum.m, S_sum.m, S_l2.m, PREC);
        } else {
            arb_mat_scalar_mul_arb(S_sum.m, S_sum.m, inv_scale.v, PREC);
        }
        arb_mat_sub(S_mat.m, W_mat.m, S_sum.m, PREC);
        if (!is_spd_arb(S_mat.m, PREC)) return false;
    }
    return true;
}

// Fast 6x6 Schur check for 4-staple c_2^{(4)} <= C2_4_TGT using M9 = (1/3)I_9 + (M9 - (1/3)I_9)!
static bool check_c2_4_arb(const BoxMoms& bm, const Arb Qc[4][4], const Arb& r1_mid, const Arb& r1_err_box,
                           const Arb& M9_dev_ub, const Arb& b0, const Arb& b1,
                           const SliceConfig& cfg, const SliceConstants& sc, double c24_ax[4]) {
    ArbMat F0(3, 3), Fa[4], Fk[4], dF(3, 3);
    for (int a = 0; a < 4; ++a) { Fa[a] = ArbMat(3, 3); Fk[a] = ArbMat(3, 3); }
    for (int i = 0; i < 9; ++i) {
        eval_poly(arb_mat_entry(F0.m, i/3, i%3), G.R_idx[i], bm.mid, PREC);
        for (int a = 0; a < 4; ++a) eval_poly(arb_mat_entry(Fa[a].m, i/3, i%3), G.x_R_f[a][i], bm.mid, PREC);
    }
    for (int k = 0; k < 4; ++k) {
        arb_mat_zero(Fk[k].m);
        for (int a = 0; a < 4; ++a)
            for (int r = 0; r < 3; ++r)
                for (int c = 0; c < 3; ++c)
                    arb_addmul(arb_mat_entry(Fk[k].m, r, c), Qc[k][a].v, arb_mat_entry(Fa[a].m, r, c), PREC);
    }
    Arb eF0(0), eFk[4], fn, t1, t2;
    for (int k = 0; k < 4; ++k) arb_zero(eFk[k].v);
    for (int p = 0; p < 4; ++p) {
        for (int i = 0; i < 9; ++i) eval_poly(arb_mat_entry(dF.m, i/3, i%3), G.R_idx[i], bm.dm[p], PDER);
        fast_norm_ub(fn.v, dF.m, PDER); arb_mul(t1.v, bm.hs[p].v, fn.v, PDER);
        c24_ax[p] = arb_mid_d(t1.v); arb_add(eF0.v, eF0.v, t1.v, PDER);
        ArbMat dFa[4];
        for (int a = 0; a < 4; ++a) {
            dFa[a] = ArbMat(3, 3);
            for (int i = 0; i < 9; ++i) eval_poly(arb_mat_entry(dFa[a].m, i/3, i%3), G.x_R_f[a][i], bm.dm[p], PDER);
        }
        for (int k = 0; k < 4; ++k) {
            arb_mat_zero(dF.m);
            for (int a = 0; a < 4; ++a)
                for (int r = 0; r < 3; ++r)
                    for (int c = 0; c < 3; ++c)
                        arb_addmul(arb_mat_entry(dF.m, r, c), Qc[k][a].v, arb_mat_entry(dFa[a].m, r, c), PDER);
            fast_norm_ub(fn.v, dF.m, PDER); arb_mul(t1.v, bm.hs[p].v, fn.v, PDER);
            c24_ax[p] += 0.8 * arb_mid_d(t1.v); arb_add(eFk[k].v, eFk[k].v, t1.v, PDER);
        }
    }
    Arb um, u_lo, u_hi, du_box;
    arb_set_si(t1.v, -3); arb_mul_2exp_si(t2.v, b0.v, 1); arb_div(t1.v, t1.v, t2.v, PREC); arb_exp(u_lo.v, t1.v, PREC);
    arb_set_si(t1.v, -3); arb_mul_2exp_si(t2.v, b1.v, 1); arb_div(t1.v, t1.v, t2.v, PREC); arb_exp(u_hi.v, t1.v, PREC);
    // Patch A23-1: exact midpoint (u_lo + u_hi)/2 guarantees |u(b) - um| <= (u_hi - u_lo)/2 for all b in [b0, b1].
    arb_add(um.v, u_lo.v, u_hi.v, PREC); arb_mul_2exp_si(um.v, um.v, -1);
    arb_sub(du_box.v, u_hi.v, u_lo.v, PREC); arb_mul_2exp_si(du_box.v, du_box.v, -1); arb_upper_exact(du_box.v, du_box.v);
    c24_ax[0] += 4.0 * arb_mid_d(du_box.v);

    Arb nFk[4], nFperp(0), eFperp(0);
    for (int k = 0; k < 4; ++k) { fast_norm_ub(nFk[k].v, Fk[k].m, PDER); arb_add(nFk[k].v, nFk[k].v, eFk[k].v, PDER); }
    for (int k = 1; k < 4; ++k) { arb_addmul(nFperp.v, nFk[k].v, nFk[k].v, PDER); arb_addmul(eFperp.v, eFk[k].v, eFk[k].v, PDER); }
    arb_sqrt(nFperp.v, nFperp.v, PDER); arb_upper_exact(nFperp.v, nFperp.v);
    arb_sqrt(eFperp.v, eFperp.v, PDER); arb_upper_exact(eFperp.v, eFperp.v);

    // Exact q2_tail = 3*c2_hi*(1/3 + sqrt(3)*M9_dev_ub) + delta_c2_4_num
    Arb s3, one3, q2_tail;
    arb_set_si(s3.v, 3); arb_sqrt(s3.v, s3.v, PREC);
    arb_set_si(t1.v, 1); arb_div_si(one3.v, t1.v, 3, PREC);
    arb_mul(t1.v, s3.v, M9_dev_ub.v, PREC); arb_add(t1.v, t1.v, one3.v, PREC);
    arb_mul_si(t2.v, sc.c2_hi.v, 3, PREC); arb_mul(q2_tail.v, t2.v, t1.v, PREC);
    arb_add(q2_tail.v, q2_tail.v, sc.delta_c2_4_num.v, PREC); arb_upper_exact(q2_tail.v, q2_tail.v);

    // Adaptive v0 subdivision (start at 8 subintervals, split up to depth 3 -> max 64!)
    struct V6 { Arb va, vb; int d; };
    std::vector<V6> st;
    for (int vi = 0; vi < 8; ++vi) {
        Arb va, vb; arb_set_si(va.v, -8+2*vi); arb_mul_2exp_si(va.v, va.v, -3);
        arb_set_si(vb.v, -8+2*(vi+1)); arb_mul_2exp_si(vb.v, vb.v, -3);
        st.push_back({va, vb, 0});
    }
    ArbMat M0(6, 6), B6(6, 6), Va(6, 6), VB(6, 6), VBt(6, 6), P6(6, 6), Ssum(6, 6), S6(6, 6);
    Arb inv_sc;
    while (!st.empty()) {
        V6 cur = st.back(); st.pop_back();
        Arb vm, vr, sig, abs_a, abs_b;
        arb_add(vm.v, cur.va.v, cur.vb.v, PREC); arb_mul_2exp_si(vm.v, vm.v, -1);
        arb_sub(vr.v, cur.vb.v, cur.va.v, PREC); arb_mul_2exp_si(vr.v, vr.v, -1);
        arb_abs(abs_a.v, cur.va.v); arb_abs(abs_b.v, cur.vb.v);
        if (arb_strict_gt(cur.va.v, Arb(0).v) || arb_strict_lt(cur.vb.v, Arb(0).v)) {
            const Arb& mn = arb_lt(abs_a.v, abs_b.v) ? abs_a : abs_b;
            arb_sqr(t1.v, mn.v, PREC); arb_set_si(t2.v, 1); arb_sub(t1.v, t2.v, t1.v, PREC);
            arb_sqrt(sig.v, t1.v, PREC); arb_upper_exact(sig.v, sig.v);
        } else sig = Arb(1);

        Arb den_lo;
        if (arb_ge(cur.va.v, Arb(0).v)) {
            arb_sub(t1.v, r1_mid.v, r1_err_box.v, PREC); if (!arb_is_positive(t1.v)) arb_zero(t1.v);
            arb_mul_si(t2.v, u_lo.v, 4, PREC); arb_mul(t2.v, t2.v, t1.v, PREC); arb_mul(t2.v, t2.v, cur.va.v, PREC);
            arb_add(den_lo.v, sc.aD_c24.v, t2.v, PREC);
        } else {
            arb_add(t1.v, r1_mid.v, r1_err_box.v, PREC);
            arb_mul_si(t2.v, u_hi.v, 4, PREC); arb_mul(t2.v, t2.v, t1.v, PREC); arb_mul(t2.v, t2.v, cur.va.v, PREC);
            arb_add(den_lo.v, sc.aD_c24.v, t2.v, PREC);
        }
        arb_lower_exact(den_lo.v, den_lo.v);

        Arb avm, err_num, lam_allow; arb_abs_upper(avm.v, vm.v);
        arb_mul(t1.v, avm.v, eFk[0].v, PREC); arb_addmul(t1.v, vr.v, nFk[0].v, PREC); arb_addmul(t1.v, sig.v, eFperp.v, PREC);
        arb_mul_si(t2.v, u_hi.v, 4, PREC); arb_mul(err_num.v, t2.v, t1.v, PREC);
        arb_mul(t1.v, avm.v, nFk[0].v, PREC); arb_addmul(t1.v, sig.v, nFperp.v, PREC);
        arb_mul_si(t2.v, du_box.v, 4, PREC); arb_addmul(err_num.v, t2.v, t1.v, PREC);
        arb_add(err_num.v, err_num.v, eF0.v, PREC); arb_add(err_num.v, err_num.v, q2_tail.v, PREC); arb_upper_exact(err_num.v, err_num.v);
        arb_mul(lam_allow.v, cfg.C2_4_TGT.v, den_lo.v, PREC); arb_sub(lam_allow.v, lam_allow.v, err_num.v, PREC);
        arb_lower_exact(lam_allow.v, lam_allow.v);

        bool pass_leaf = false;
        if (arb_is_positive(den_lo.v) && arb_is_positive(lam_allow.v)) {
            arb_mat_zero(M0.m);
            for (int i = 0; i < 6; ++i) arb_set(arb_mat_entry(M0.m, i, i), lam_allow.v);
            Arb f4uvm; arb_mul_si(f4uvm.v, um.v, 4, PREC); arb_mul(f4uvm.v, f4uvm.v, vm.v, PREC);
            for (int r = 0; r < 3; ++r)
                for (int c = 0; c < 3; ++c) {
                    arb_set(t1.v, arb_mat_entry(F0.m, r, c)); arb_addmul(t1.v, f4uvm.v, arb_mat_entry(Fk[0].m, r, c), PREC);
                    arb_set(arb_mat_entry(M0.m, r, c+3), t1.v); arb_set(arb_mat_entry(M0.m, c+3, r), t1.v);
                }
            if (cong_pd_arb(M0.m, Va, inv_sc, PREC)) {
                arb_mat_zero(Ssum.m);
                Arb f4us; arb_mul_si(f4us.v, um.v, 4, PREC); arb_mul(f4us.v, f4us.v, sig.v, PREC);
                for (int k = 1; k < 4; ++k) {
                    arb_mat_zero(B6.m);
                    for (int r = 0; r < 3; ++r)
                        for (int c = 0; c < 3; ++c) {
                            arb_mul(t1.v, f4us.v, arb_mat_entry(Fk[k].m, r, c), PREC);
                            arb_set(arb_mat_entry(B6.m, r, c+3), t1.v); arb_set(arb_mat_entry(B6.m, c+3, r), t1.v);
                        }
                    arb_mat_mul(VB.m, Va.m, B6.m, PREC); arb_mat_transpose(VBt.m, VB.m);
                    arb_mat_mul(P6.m, VBt.m, VB.m, PREC); arb_mat_add(Ssum.m, Ssum.m, P6.m, PREC);
                }
                arb_mat_scalar_mul_arb(Ssum.m, Ssum.m, inv_sc.v, PREC);
                arb_mat_sub(S6.m, M0.m, Ssum.m, PREC);
                if (is_spd_arb(S6.m, PREC)) pass_leaf = true;
            }
        }
        if (!pass_leaf) {
            if (cur.d >= 4) return false;
            st.push_back({vm, cur.vb, cur.d+1}); st.push_back({cur.va, vm, cur.d+1});
        }
    }
    return true;
}

struct BoxResult { bool ok; const char* why; bool has_ax; double ax[4]; };

static BoxResult verify_box_lin(const Arb& b0, const Arb& b1, const Arb& a0, const Arb& a1,
                                const Arb& be0, const Arb& be1, const Arb& g0, const Arb& g1,
                                const SliceConfig& cfg, const SliceConstants& sc) {
    BoxMoms bm;
    if (!box_moms_full(b0, b1, a0, a1, be0, be1, g0, g1, bm)) return {false, "Z", false, {}};
    if (!arb_strict_gt(bm.Z_iv.v, Arb("0.75").v)) return {false, "Z_min", false, {}};

    Arb m1_mid[4], m1_iv[4], r1_sq_m(0), r1_sq_err(0), m1_err(0), m1_p[4], t1, t2;
    for (int a = 0; a < 4; ++a) {
        m1_mid[a] = bm.mid[G.x_idxs[a]]; m1_iv[a] = bm.iv[G.x_idxs[a]];
        arb_addmul(r1_sq_m.v, m1_mid[a].v, m1_mid[a].v, PREC);
    }
    for (int p = 0; p < 4; ++p) {
        Arb dot(0), n2(0);
        for (int a = 0; a < 4; ++a) {
            arb_addmul(dot.v, m1_iv[a].v, bm.dm[p][G.x_idxs[a]].v, PDER);
            arb_abs_upper(t1.v, bm.dm[p][G.x_idxs[a]].v, PDER); arb_addmul(n2.v, t1.v, t1.v, PDER);
        }
        arb_mul_2exp_si(dot.v, dot.v, 1); arb_abs_upper(dot.v, dot.v, PDER); arb_addmul(r1_sq_err.v, bm.hs[p].v, dot.v, PDER);
        arb_sqrt(n2.v, n2.v, PDER); arb_mul(m1_p[p].v, bm.hs[p].v, n2.v, PDER);
        arb_upper_exact(m1_p[p].v, m1_p[p].v); arb_add(m1_err.v, m1_err.v, m1_p[p].v, PREC);
    }
    Arb r1_mid_s, r1_ub_sq, r1_ub_lin, r1_box_ub, r1_hi;
    arb_sqrt(r1_mid_s.v, r1_sq_m.v, PREC);
    arb_add(t1.v, r1_sq_m.v, r1_sq_err.v, PREC); arb_upper_exact(t1.v, t1.v); arb_sqrt(r1_ub_sq.v, t1.v, PREC); arb_upper_exact(r1_ub_sq.v, r1_ub_sq.v);
    arb_add(r1_ub_lin.v, r1_mid_s.v, m1_err.v, PREC); arb_upper_exact(r1_ub_lin.v, r1_ub_lin.v);
    r1_box_ub = arb_lt(r1_ub_sq.v, r1_ub_lin.v) ? r1_ub_sq : r1_ub_lin;
    arb_add(r1_hi.v, r1_box_ub.v, sc.delta_r.v, PREC); arb_upper_exact(r1_hi.v, r1_hi.v);
    if (arb_gt(r1_hi.v, cfg.R_MAX.v)) {
        BoxResult br{false, "r1", true, {}}; for (int p = 0; p < 4; ++p) br.ax[p] = arb_mid_d(m1_p[p].v); return br;
    }

    Arb a_iv, be_iv, g_iv, ca, sa, cb, sb, cg, sg, s0, s1, s2v, Sn, sr;
    arb_set_interval(a_iv.v, a0.v, a1.v); arb_set_interval(be_iv.v, be0.v, be1.v); arb_set_interval(g_iv.v, g0.v, g1.v);
    arb_sin_cos(sa.v, ca.v, a_iv.v, PDER); arb_sin_cos(sb.v, cb.v, be_iv.v, PDER); arb_sin_cos(sg.v, cg.v, g_iv.v, PDER);
    arb_add(s0.v, ca.v, cb.v, PDER); arb_add_si(s0.v, s0.v, 1, PDER);
    arb_mul(t1.v, sb.v, cg.v, PDER); arb_add(s1.v, sa.v, t1.v, PDER); arb_mul(s2v.v, sb.v, sg.v, PDER);
    arb_sqr(t1.v, s0.v, PDER); arb_sqr(t2.v, s1.v, PDER); arb_add(Sn.v, t1.v, t2.v, PDER);
    arb_sqr(t1.v, s2v.v, PDER); arb_add(Sn.v, Sn.v, t1.v, PDER); arb_upper_exact(Sn.v, Sn.v, PDER); arb_sqrt(Sn.v, Sn.v, PDER);
    arb_mul_si(t1.v, sc.c0_tan.v, 3, PDER); arb_addmul(t1.v, sc.c1_tan.v, Sn.v, PDER);
    arb_exp(t1.v, t1.v, PDER); arb_sub(t2.v, bm.Z_iv.v, sc.dZ_orth.v, PDER); arb_div(sr.v, t1.v, t2.v, PDER);
    if (!arb_strict_lt(sr.v, cfg.SUP_RHO_CAP.v)) return {false, "sup_rho", false, {}};

    ArbMat Sig_m(4, 4), dSig(4, 4); Arb Sig_err(0), fn; double sig_ax[4];
    for (int i = 0; i < 4; ++i) for (int j = 0; j < 4; ++j) arb_set(arb_mat_entry(Sig_m.m, i, j), bm.mid[G.ab_xidx[G.ab_to_id[i][j]]].v);
    for (int p = 0; p < 4; ++p) {
        for (int i = 0; i < 4; ++i) for (int j = 0; j < 4; ++j) arb_set(arb_mat_entry(dSig.m, i, j), bm.dm[p][G.ab_xidx[G.ab_to_id[i][j]]].v);
        op_norm_sym_ub(fn.v, dSig.m, PDER); arb_mul(t1.v, bm.hs[p].v, fn.v, PDER);
        sig_ax[p] = arb_mid_d(t1.v); arb_add(Sig_err.v, Sig_err.v, t1.v, PDER);
    }
    arb_add(t1.v, cfg.LAM_MIN_U.v, Sig_err.v, PREC);
    for (int i = 0; i < 4; ++i) arb_sub(arb_mat_entry(Sig_m.m, i, i), arb_mat_entry(Sig_m.m, i, i), t1.v, PREC);
    if (!is_spd_arb(Sig_m.m, PREC)) return {false, "lam_min", true, {sig_ax[0], sig_ax[1], sig_ax[2], sig_ax[3]}};

    ArbMat M2_m(3, 3), dM2(3, 3), M2T(3, 3), M2TM2(3, 3); Arb M2_err(0); double m2_ax[4];
    for (int i = 0; i < 9; ++i) eval_poly(arb_mat_entry(M2_m.m, i/3, i%3), G.R_idx[i], bm.mid, PREC);
    for (int p = 0; p < 4; ++p) {
        for (int i = 0; i < 9; ++i) eval_poly(arb_mat_entry(dM2.m, i/3, i%3), G.R_idx[i], bm.dm[p], PDER);
        fast_norm_ub(fn.v, dM2.m, PDER); arb_mul(t1.v, bm.hs[p].v, fn.v, PDER);
        m2_ax[p] = arb_mid_d(t1.v); arb_add(M2_err.v, M2_err.v, t1.v, PDER);
    }
    Arb c2_lim; arb_sub(c2_lim.v, cfg.C2_3_TGT.v, sc.delta_c2.v, PREC); arb_sub(c2_lim.v, c2_lim.v, M2_err.v, PREC);
    if (!arb_is_positive(c2_lim.v)) return {false, "c2_3", true, {m2_ax[0], m2_ax[1], m2_ax[2], m2_ax[3]}};
    arb_mat_transpose(M2T.m, M2_m.m); arb_mat_mul(M2TM2.m, M2T.m, M2_m.m, PREC); arb_sqr(t1.v, c2_lim.v, PREC);
    arb_mat_neg(M2TM2.m, M2TM2.m); for (int i = 0; i < 3; ++i) arb_add(arb_mat_entry(M2TM2.m, i, i), arb_mat_entry(M2TM2.m, i, i), t1.v, PREC);
    if (!is_spd_arb(M2TM2.m, PREC)) return {false, "c2_3", true, {m2_ax[0], m2_ax[1], m2_ax[2], m2_ax[3]}};

    ArbMat M9_m(9, 9), dM9(9, 9); Arb M9_err(0); double m9_ax[4] = {};
    for (int i = 0; i < 9; ++i) for (int j = i; j < 9; ++j) {
        eval_poly(arb_mat_entry(M9_m.m, i, j), G.R9_f[i][j], bm.mid, PREC);
        if (i != j) arb_set(arb_mat_entry(M9_m.m, j, i), arb_mat_entry(M9_m.m, i, j));
    }
    for (int p = 0; p < 4; ++p) {
        for (int i = 0; i < 9; ++i) for (int j = i; j < 9; ++j) {
            eval_poly(arb_mat_entry(dM9.m, i, j), G.R9_f[i][j], bm.dm[p], PDER);
            if (i != j) arb_set(arb_mat_entry(dM9.m, j, i), arb_mat_entry(dM9.m, i, j));
        }
        op_norm_sym_ub(fn.v, dM9.m, PDER); arb_mul(t1.v, bm.hs[p].v, fn.v, PDER);
        m9_ax[p] = arb_mid_d(t1.v); arb_add(M9_err.v, M9_err.v, t1.v, PDER);
    }
    Arb r9_lim; arb_div(r9_lim.v, cfg.R9_TGT.v, sc.dom_fac.v, PREC); arb_sub(r9_lim.v, r9_lim.v, M9_err.v, PREC);
    ArbMat R9_chk(9, 9); arb_mat_neg(R9_chk.m, M9_m.m);
    for (int i = 0; i < 9; ++i) arb_add(arb_mat_entry(R9_chk.m, i, i), arb_mat_entry(R9_chk.m, i, i), r9_lim.v, PREC);
    if (!is_spd_arb(R9_chk.m, PREC)) return {false, "R9", true, {m9_ax[0], m9_ax[1], m9_ax[2], m9_ax[3]}};

    Arb m1_c[4], r1_mc(0), Qc[4][4];
    for (int a = 0; a < 4; ++a) { arb_set_arf(m1_c[a].v, arb_midref(m1_mid[a].v)); arb_addmul(r1_mc.v, m1_c[a].v, m1_c[a].v, PREC); }
    arb_sqrt(r1_mc.v, r1_mc.v, PREC);
    if (arb_mid_d(r1_mc.v) > 1e-6) {
        Arb uh[4], un2(0);
        for (int a = 0; a < 4; ++a) arb_div(uh[a].v, m1_c[a].v, r1_mc.v, PREC);
        arb_sub_si(uh[0].v, uh[0].v, 1, PREC);
        for (int a = 0; a < 4; ++a) arb_addmul(un2.v, uh[a].v, uh[a].v, PREC);
        if (arb_mid_d(un2.v) > 1e-12) {
            for (int i = 0; i < 4; ++i) for (int j = 0; j < 4; ++j) {
                arb_mul(t1.v, uh[i].v, uh[j].v, PREC); arb_mul_2exp_si(t1.v, t1.v, 1);
                arb_div(t1.v, t1.v, un2.v, PREC); arb_neg(Qc[i][j].v, t1.v);
                if (i == j) arb_add_si(Qc[i][j].v, Qc[i][j].v, 1, PREC);
            }
        } else for (int i = 0; i < 4; ++i) for (int j = 0; j < 4; ++j) Qc[i][j] = Arb(i == j ? 1 : 0);
    } else for (int i = 0; i < 4; ++i) for (int j = 0; j < 4; ++j) Qc[i][j] = Arb(i == j ? 1 : 0);

    Arb b_mid, b_iv, um, c2m, u_hi, uiv, c2iv;
    arb_add(b_mid.v, b0.v, b1.v, PREC); arb_mul_2exp_si(b_mid.v, b_mid.v, -1); arb_set_interval(b_iv.v, b0.v, b1.v);
    auto set_exp = [&](Arb& dst, int num, const Arb& bv, slong pr) {
        arb_set_si(t1.v, num); arb_mul_2exp_si(t2.v, bv.v, 1); arb_div(t1.v, t1.v, t2.v, pr); arb_exp(dst.v, t1.v, pr);
    };
    set_exp(um, -3, b_mid, PREC); set_exp(c2m, -8, b_mid, PREC); set_exp(u_hi, -3, b1, PREC);
    set_exp(uiv, -3, b_iv, PDER); set_exp(c2iv, -8, b_iv, PDER);

    Arb sc_m[13], sc_iv[13], dsc_iv[13], wc[13], w2(0), p_alpha(0);
    Arb s4um, s12c2m, s4uiv, s12c2iv, d0, d4, biv2;
    arb_mul_si(t1.v, um.v, 4, PREC); arb_sqrt(s4um.v, t1.v, PREC);
    arb_mul_si(t1.v, c2m.v, 12, PREC); arb_sqrt(s12c2m.v, t1.v, PREC);
    arb_mul_si(t1.v, uiv.v, 4, PDER); arb_sqrt(s4uiv.v, t1.v, PDER);
    arb_mul_si(t1.v, c2iv.v, 12, PDER); arb_sqrt(s12c2iv.v, t1.v, PDER);
    arb_sqr(biv2.v, b_iv.v, PDER);
    arb_mul_si(t1.v, s4uiv.v, 3, PDER); arb_mul_2exp_si(t2.v, biv2.v, 2); arb_div(d0.v, t1.v, t2.v, PDER);
    arb_mul_si(t1.v, s12c2iv.v, 2, PDER); arb_div(d4.v, t1.v, biv2.v, PDER);
    for (int i = 0; i < 4; ++i) { sc_m[i] = s4um; sc_iv[i] = s4uiv; dsc_iv[i] = d0; }
    for (int i = 4; i < 13; ++i) { sc_m[i] = s12c2m; sc_iv[i] = s12c2iv; dsc_iv[i] = d4; }
    for (int i = 0; i < 13; ++i) {
        eval_poly(t1.v, G.phi_idx[i], bm.mid, PREC); arb_mul(t1.v, sc_m[i].v, t1.v, PREC);
        arb_set_arf(wc[i].v, arb_midref(t1.v)); arb_addmul(w2.v, wc[i].v, wc[i].v, PREC);
    }
    if (!arb_strict_lt(w2.v, Arb("0.99").v)) return {false, "w2", false, {}};
    if (arb_mid_d(w2.v) > 1e-12) {
        arb_set_si(t1.v, 1); arb_sub(t1.v, t1.v, w2.v, PREC); arb_sqrt(t1.v, t1.v, PREC);
        arb_inv(t1.v, t1.v, PREC); arb_sub_si(t1.v, t1.v, 1, PREC); arb_div(p_alpha.v, t1.v, w2.v, PREC);
    }

    Blocks blk13(13), der13[4];
    build_blocks_dim(bm.mid, sc_m, wc, p_alpha, Qc, 13, false, nullptr, nullptr, blk13, PREC);
    for (int p = 0; p < 4; ++p) {
        der13[p] = Blocks(13);
        build_blocks_dim(bm.dm[p], sc_iv, wc, p_alpha, Qc, 13, true, p==0 ? dsc_iv : nullptr, p==0 ? bm.iv : nullptr, der13[p], PDER);
    }
    FastCache fc13; prep_fast_cache(13, blk13, der13, bm.hs, fc13);

    Arb w_r1, lam_0, lam_x, kap_x;
    arb_mul(w_r1.v, cfg.C_W.v, r1_hi.v, PREC); arb_add_si(w_r1.v, w_r1.v, 1, PREC); arb_upper_exact(w_r1.v, w_r1.v);
    arb_mul(t1.v, w_r1.v, sc.dom_fac.v, PREC);
    arb_mul(t2.v, cfg.C_TGT.v, cfg.W_0.v, PREC); arb_div(lam_0.v, t2.v, t1.v, PREC); arb_lower_exact(lam_0.v, lam_0.v);
    arb_div(t2.v, fc13.G0_op.v, sc.aD_C.v, PREC);
    if (!arb_strict_lt(t2.v, lam_0.v)) {
        BoxResult br{false, "C_0", true, {}};
        for (int p = 0; p < 4; ++p) br.ax[p] = fc13.eG0_p[p] + 0.08 * arb_mid_d(m1_p[p].v);
        return br;
    }
    arb_mul(t2.v, cfg.C_TGT.v, cfg.W_X.v, PREC); arb_div(lam_x.v, t2.v, t1.v, PREC); arb_lower_exact(lam_x.v, lam_x.v);
    arb_mul_si(kap_x.v, u_hi.v, 4, PREC); arb_mul(kap_x.v, kap_x.v, cfg.R_MAX.v, PREC); arb_upper_exact(kap_x.v, kap_x.v);

    std::vector<VLeaf> lvs_c;
    if (!fast_phase1(13, fc13, sc.aD_C, kap_x, lam_x, 5, lvs_c)) {
        BoxResult br{false, "C_max", true, {}}; for (int p = 0; p < 4; ++p) br.ax[p] = fc13.eG0_p[p]; return br;
    }

    Blocks blk_tr[2], der_tr[2][4]; FastCache fc_tr[2]; Arb kap_tr[2], lam_tr[2]; std::vector<VLeaf> lvs_tr[2];
    const char* tr_tags[2] = {"T", "R"};
    const Arb* tr_aD[2] = {&sc.aD_T, &sc.aD_R}; const Arb* tr_tgt[2] = {&cfg.T_TGT, &cfg.R_TGT};
    for (int ti = 0; ti < 2; ++ti) {
        Arb c_eff; arb_mul_si(c_eff.v, u_hi.v, 4, PREC); arb_mul(c_eff.v, c_eff.v, cfg.R_MAX.v, PREC);
        if (ti == 1) arb_mul(c_eff.v, c_eff.v, cfg.R_MAX.v, PREC);
        arb_upper_exact(c_eff.v, c_eff.v);
        Arb sc4[4], wc4[4], w2_4(0), p4(0), s_ce; arb_sqrt(s_ce.v, c_eff.v, PREC);
        for (int a = 0; a < 4; ++a) { sc4[a] = s_ce; arb_mul(t1.v, s_ce.v, m1_c[a].v, PREC); arb_set_arf(wc4[a].v, arb_midref(t1.v)); arb_addmul(w2_4.v, wc4[a].v, wc4[a].v, PREC); }
        if (arb_mid_d(w2_4.v) > 1e-12) {
            arb_set_si(t1.v, 1); arb_sub(t1.v, t1.v, w2_4.v, PREC); arb_sqrt(t1.v, t1.v, PREC);
            arb_inv(t1.v, t1.v, PREC); arb_sub_si(t1.v, t1.v, 1, PREC); arb_div(p4.v, t1.v, w2_4.v, PREC);
        }
        blk_tr[ti] = Blocks(4); build_blocks_dim(bm.mid, sc4, wc4, p4, Qc, 4, false, nullptr, nullptr, blk_tr[ti], PREC);
        for (int p = 0; p < 4; ++p) { der_tr[ti][p] = Blocks(4); build_blocks_dim(bm.dm[p], sc4, wc4, p4, Qc, 4, true, nullptr, nullptr, der_tr[ti][p], PDER); }
        prep_fast_cache(4, blk_tr[ti], der_tr[ti], bm.hs, fc_tr[ti]);
        arb_mul(kap_tr[ti].v, c_eff.v, cfg.R_MAX.v, PREC); arb_upper_exact(kap_tr[ti].v, kap_tr[ti].v);
        arb_div(lam_tr[ti].v, tr_tgt[ti]->v, sc.dom_fac.v, PREC); arb_lower_exact(lam_tr[ti].v, lam_tr[ti].v);
        arb_div(t2.v, fc_tr[ti].G0_op.v, tr_aD[ti]->v, PREC);
        if (!arb_strict_lt(t2.v, lam_tr[ti].v)) {
            BoxResult br{false, ti==0 ? "T_0" : "R_0", true, {}}; for (int p = 0; p < 4; ++p) br.ax[p] = fc_tr[ti].eG0_p[p]; return br;
        }
        if (!fast_phase1(4, fc_tr[ti], *tr_aD[ti], kap_tr[ti], lam_tr[ti], 5, lvs_tr[ti])) {
            BoxResult br{false, tr_tags[ti], true, {}}; for (int p = 0; p < 4; ++p) br.ax[p] = fc_tr[ti].eG0_p[p]; return br;
        }
    }

    Arb one3, M9_dev_ub; arb_set_si(t1.v, 1); arb_div_si(one3.v, t1.v, 3, PREC);
    ArbMat Dhi(9, 9), Dlo(9, 9);
    arb_mat_scalar_mul_arb(Dhi.m, M9_m.m, sc.dom_fac.v, PDER);
    arb_mat_scalar_mul_arb(Dlo.m, M9_m.m, sc.dom_lo.v, PDER);
    for (int i = 0; i < 9; ++i) {
        arb_sub(arb_mat_entry(Dhi.m, i, i), arb_mat_entry(Dhi.m, i, i), one3.v, PDER);
        arb_sub(arb_mat_entry(Dlo.m, i, i), arb_mat_entry(Dlo.m, i, i), one3.v, PDER);
    }
    Arb d_hi, d_lo;
    op_norm_sym_ub(d_hi.v, Dhi.m, PDER); arb_addmul(d_hi.v, sc.dom_fac.v, M9_err.v, PDER); arb_upper_exact(d_hi.v, d_hi.v);
    op_norm_sym_ub(d_lo.v, Dlo.m, PDER); arb_addmul(d_lo.v, sc.dom_lo.v, M9_err.v, PDER); arb_upper_exact(d_lo.v, d_lo.v);
    M9_dev_ub = arb_gt(d_hi.v, d_lo.v) ? d_hi : d_lo;

    double c24_ax[4] = {};
    if (!check_c2_4_arb(bm, Qc, r1_mid_s, m1_err, M9_dev_ub, b0, b1, cfg, sc, c24_ax)) {
        BoxResult br{false, "c2_4", true, {c24_ax[0], c24_ax[1], c24_ax[2], c24_ax[3]}};
        return br;
    }

    if (!fast_phase2(13, blk13, fc13, sc.aD_C, kap_x, lam_x, lvs_c)) {
        BoxResult br{false, "C_max_arb", true, {}}; for (int p = 0; p < 4; ++p) br.ax[p] = fc13.eG0_p[p]; return br;
    }
    for (int ti = 0; ti < 2; ++ti) {
        if (!fast_phase2(4, blk_tr[ti], fc_tr[ti], *tr_aD[ti], kap_tr[ti], lam_tr[ti], lvs_tr[ti])) {
            BoxResult br{false, ti==0 ? "T_arb" : "R_arb", true, {}}; for (int p = 0; p < 4; ++p) br.ax[p] = fc_tr[ti].eG0_p[p]; return br;
        }
    }
    return {true, "OK", false, {}};
}

int main(int argc, char** argv) {
    if (argc < 18) {
        std::fprintf(stderr, "Usage: %s b_lo b_hi r_max cw_n cw_d C_tgt T_tgt R_tgt lam_min c2_3 R9 c2_4 sup_rho c1_tan N0 Ng n_threads\n", argv[0]);
        return 1;
    }
    G.init();
    SliceConfig cfg;
    cfg.b_lo = Arb(argv[1]); cfg.b_hi = Arb(argv[2]); cfg.R_MAX = Arb(argv[3]);
    int cw_n = std::atoi(argv[4]), cw_d = std::atoi(argv[5]);
    arb_set_si(cfg.C_W.v, cw_n); arb_div_si(cfg.C_W.v, cfg.C_W.v, cw_d, PREC);
    cfg.W_0 = Arb(1);
    arb_mul(cfg.W_X.v, cfg.C_W.v, cfg.R_MAX.v, PREC); arb_add_si(cfg.W_X.v, cfg.W_X.v, 1, PREC); arb_lower_exact(cfg.W_X.v, cfg.W_X.v);
    cfg.C_TGT = Arb(argv[6]); cfg.T_TGT = Arb(argv[7]); cfg.R_TGT = Arb(argv[8]);
    cfg.LAM_MIN_U = Arb(argv[9]); cfg.C2_3_TGT = Arb(argv[10]); cfg.R9_TGT = Arb(argv[11]);
    cfg.C2_4_TGT = Arb(argv[12]); cfg.SUP_RHO_CAP = Arb(argv[13]); cfg.C1_TAN = Arb(argv[14]);
    int N0 = std::atoi(argv[15]), Ng = std::atoi(argv[16]), n_threads = std::atoi(argv[17]);

    SliceConstants sc = compute_slice_constants(cfg);
    Arb C_tot, T_tot, R_tot;
    arb_add(C_tot.v, cfg.C_TGT.v, sc.delta_C.v, PREC); arb_upper_exact(C_tot.v, C_tot.v);
    arb_add(T_tot.v, cfg.T_TGT.v, sc.delta_T.v, PREC); arb_upper_exact(T_tot.v, T_tot.v);
    arb_add(R_tot.v, cfg.R_TGT.v, sc.delta_R.v, PREC); arb_upper_exact(R_tot.v, R_tot.v);

    std::vector<std::array<int, 3>> tasks;
    for (int i = 0; i < N0; ++i) for (int j = i; j < N0; ++j) for (int k = 0; k < Ng; ++k) tasks.push_back({i, j, k});

    std::atomic<size_t> next_task{0};
    std::atomic<bool> failed{false};
    std::atomic<int64_t> total_passed{0}, total_splits{0};
    std::atomic<int> global_max_d{0};
    std::string fail_msg;
    std::map<std::string, int64_t> global_why;
    std::mutex mtx;

    auto t0 = std::chrono::steady_clock::now();
    Arb pi_a; arb_const_pi(pi_a.v, PREC);

    auto worker = [&]() {
        struct Node { Arb b0, b1, a0, a1, be0, be1, g0, g1; int d; };
        std::vector<Node> stack; stack.reserve(64);
        std::map<std::string, int64_t> loc_why;
        while (!failed.load(std::memory_order_relaxed)) {
            size_t tid = next_task.fetch_add(1);
            if (tid >= tasks.size()) break;
            auto [i, j, k] = tasks[tid];
            auto div_pi = [&](int m, int den) { Arb r; arb_mul_si(r.v, pi_a.v, m, PREC); arb_div_si(r.v, r.v, den, PREC); return r; };
            stack.clear();
            stack.push_back({cfg.b_lo, cfg.b_hi, div_pi(i, N0), div_pi(i+1, N0), div_pi(j, N0), div_pi(j+1, N0), div_pi(k, Ng), div_pi(k+1, Ng), 0});
            int64_t passed = 0, splits = 0; int max_d = 0;
            while (!stack.empty() && !failed.load(std::memory_order_relaxed)) {
                Node cur = stack.back(); stack.pop_back();
                BoxResult br = verify_box_lin(cur.b0, cur.b1, cur.a0, cur.a1, cur.be0, cur.be1, cur.g0, cur.g1, cfg, sc);
                if (br.ok) { ++passed; if (cur.d > max_d) max_d = cur.d; }
                else {
                    ++splits;
                    loc_why[br.why] += 1;
                    if (cur.d >= 24 || splits > 40000) {
                        failed.store(true);
                        std::lock_guard<std::mutex> lk(mtx);
                        if (fail_msg.empty()) {
                            std::ostringstream oss;
                            oss << "FAIL box(" << i << "," << j << "," << k << ") d=" << cur.d << " splits=" << splits << " why=" << br.why;
                            fail_msg = oss.str();
                        }
                        break;
                    }
                    int axis = 0;
                    if (br.has_ax && std::max({br.ax[0], br.ax[1], br.ax[2], br.ax[3]}) > 0.0) {
                        double scs[4] = {br.ax[1], br.ax[2], br.ax[3], br.ax[0]};
                        axis = int(std::max_element(scs, scs+4) - scs);
                    } else {
                        double da = arb_mid_d(cur.a1.v)-arb_mid_d(cur.a0.v), dbe = arb_mid_d(cur.be1.v)-arb_mid_d(cur.be0.v);
                        double dg = (arb_mid_d(cur.g1.v)-arb_mid_d(cur.g0.v))*std::min(1.0, arb_mid_d(cur.be1.v)+0.10);
                        double db = (arb_mid_d(cur.b1.v)-arb_mid_d(cur.b0.v))*5.0;
                        double scs[4] = {da, dbe, dg, db};
                        axis = int(std::max_element(scs, scs+4) - scs);
                    }
                    Arb m;
                    if (axis == 0) {
                        arb_add(m.v, cur.a0.v, cur.a1.v, PREC); arb_mul_2exp_si(m.v, m.v, -1);
                        if (!arb_gt(m.v, cur.be1.v)) stack.push_back({cur.b0, cur.b1, m, cur.a1, cur.be0, cur.be1, cur.g0, cur.g1, cur.d+1});
                        stack.push_back({cur.b0, cur.b1, cur.a0, m, cur.be0, cur.be1, cur.g0, cur.g1, cur.d+1});
                    } else if (axis == 1) {
                        arb_add(m.v, cur.be0.v, cur.be1.v, PREC); arb_mul_2exp_si(m.v, m.v, -1);
                        stack.push_back({cur.b0, cur.b1, cur.a0, cur.a1, m, cur.be1, cur.g0, cur.g1, cur.d+1});
                        if (!arb_gt(cur.a0.v, m.v)) stack.push_back({cur.b0, cur.b1, cur.a0, cur.a1, cur.be0, m, cur.g0, cur.g1, cur.d+1});
                    } else if (axis == 2) {
                        arb_add(m.v, cur.g0.v, cur.g1.v, PREC); arb_mul_2exp_si(m.v, m.v, -1);
                        stack.push_back({cur.b0, cur.b1, cur.a0, cur.a1, cur.be0, cur.be1, m, cur.g1, cur.d+1});
                        stack.push_back({cur.b0, cur.b1, cur.a0, cur.a1, cur.be0, cur.be1, cur.g0, m, cur.d+1});
                    } else {
                        arb_add(m.v, cur.b0.v, cur.b1.v, PREC); arb_mul_2exp_si(m.v, m.v, -1);
                        stack.push_back({m, cur.b1, cur.a0, cur.a1, cur.be0, cur.be1, cur.g0, cur.g1, cur.d+1});
                        stack.push_back({cur.b0, m, cur.a0, cur.a1, cur.be0, cur.be1, cur.g0, cur.g1, cur.d+1});
                    }
                }
            }
            total_passed.fetch_add(passed); total_splits.fetch_add(splits);
            int cur_md = global_max_d.load();
            while (max_d > cur_md && !global_max_d.compare_exchange_weak(cur_md, max_d)) {}
        }
        std::lock_guard<std::mutex> lk(mtx);
        for (const auto& kv : loc_why) global_why[kv.first] += kv.second;
    };

    std::vector<std::thread> ths;
    for (int t = 0; t < n_threads; ++t) ths.emplace_back(worker);
    for (auto& th : ths) th.join();

    double elapsed = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    std::ostringstream woss; woss << "{";
    bool first_w = true;
    for (const auto& kv : global_why) {
        if (!first_w) woss << ",";
        first_w = false; woss << "\"" << kv.first << "\":" << kv.second;
    }
    woss << "}";
    std::printf(
        "{\"ok\":%s,\"b_lo\":\"%s\",\"b_hi\":\"%s\",\"elapsed_s\":%.3f,"
        "\"leaves\":%lld,\"splits\":%lld,\"max_d\":%d,"
        "\"C_tot\":%.12f,\"T_tot\":%.12f,\"R_tot\":%.12f,"
        "\"delta_C\":%.12f,\"delta_T\":%.12f,\"delta_R\":%.12f,"
        "\"c2_4_ub\":%.12f,\"delta_c24\":%.12f,\"Q4_ub\":%.12f,\"ep3\":%.8f,\"ep4\":%.8f,"
        "\"aD_C\":%.8f,\"dom_fac\":%.8f,\"dom_lo\":%.8f,\"why_counts\":%s,\"fail\":\"%s\"}\n",
        failed.load() ? "false" : "true", argv[1], argv[2], elapsed,
        (long long)total_passed.load(), (long long)total_splits.load(), global_max_d.load(),
        arb_ub_d(C_tot.v), arb_ub_d(T_tot.v), arb_ub_d(R_tot.v),
        arb_ub_d(sc.delta_C.v), arb_ub_d(sc.delta_T.v), arb_ub_d(sc.delta_R.v),
        arb_ub_d(cfg.C2_4_TGT.v), arb_ub_d(sc.delta_c2_4_num.v), arb_ub_d(sc.Q4_ub.v), arb_ub_d(sc.ep3.v), arb_ub_d(sc.ep4.v),
        arb_lb_d(sc.aD_C.v), arb_ub_d(sc.dom_fac.v), arb_lb_d(sc.dom_lo.v), woss.str().c_str(), fail_msg.c_str()
    );
    return failed.load() ? 1 : 0;
}
