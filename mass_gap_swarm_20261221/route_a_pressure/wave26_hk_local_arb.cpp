// Wave 26: Native C++17 + FLINT 3.6.0 (160-bit Arb) multi-threaded continuous
// 6-bin local certifier for 4D SU(2) Heat-Kernel lattice gauge theory K_b(U),
// featuring the EXACT Degree-2 SO(4)-Equivariant Hyperbolic Boost Q_t(u) <= S(u)^{-2}
// (Core A26-1, eliminating conj_rank1 and slashing C_glob from 0.2288 -> ~0.205!).
//
// Compile:
//   c++ -std=c++17 -O3 -Wall -Wextra -Werror -I/opt/homebrew/include \
//       -L/opt/homebrew/lib wave26_hk_local_arb.cpp -lflint -pthread -o wave26_hk_local_arb

#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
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
static constexpr slong P2 = 80;
static constexpr slong PDER = 64;
static constexpr int N_MON5 = 126;
static constexpr int N_MONW = 84;
static constexpr int NB = 6;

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
// Pure-arf outward-rounded integer millionths: ceil(x_upper * 1e6) with ZERO double!
static inline int64_t arb_ceil_millionths(const arb_t x) {
    if (!arb_is_finite(x)) { std::fprintf(stderr, "Non-finite arb in arb_ceil_millionths\n"); std::exit(4); }
    arb_t s; arb_init(s);
    arb_mul_si(s, x, 1000000L, PREC);
    arf_t u; arf_init(u);
    arb_get_ubound_arf(u, s, PREC);
    arf_ceil(u, u);
    slong res = arf_get_si(u, ARF_RND_CEIL);
    arf_clear(u); arb_clear(s);
    return (int64_t)res;
}
// Safe nonnegative sqrt: clamps lower bound of x at 0 using exact positive upper endpoint
// sqrt(u) so intervals touching 0 NEVER produce nan!
static inline void arb_sqrt_nonneg(arb_t out, const arb_t x, slong prec = PREC) {
    if (!arb_is_finite(x)) { arb_indeterminate(out); return; }
    if (arb_is_nonnegative(x)) {
        arb_sqrt(out, x, prec);
        return;
    }
    arf_t u; arf_init(u);
    arb_get_ubound_arf(u, x, prec);
    if (arf_sgn(u) <= 0) {
        arb_zero(out);
    } else {
        arb_t u_a, su, h; arb_init(u_a); arb_init(su); arb_init(h);
        arb_set_arf(u_a, u);          // exact strictly positive point ball (radius 0)
        arb_sqrt(su, u_a, prec);      // strictly finite positive ball
        arb_upper_exact(su, su, prec);
        arb_mul_2exp_si(h, su, -1);   // midpoint su/2, radius >= su/2 covers [0, su]
        mag_t rad; mag_init(rad);
        arb_get_mag(rad, h);
        arb_set(out, h);
        arb_add_error_mag(out, rad);
        mag_clear(rad); arb_clear(u_a); arb_clear(su); arb_clear(h);
    }
    arf_clear(u);
}

static Arb hk_geom_tail(int n0, int p_pow, const Arb& b_hi) {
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

static bool is_spd_shift_d(const double* A_in, int n, double shift) {
    double L[13][13];
    for (int i = 0; i < n; ++i)
        for (int j = 0; j <= i; ++j) {
            double s = (i == j) ? (A_in[i*n+i] - shift) : 0.5*(A_in[i*n+j] + A_in[j*n+i]);
            for (int k = 0; k < j; ++k) s -= L[i][k] * L[j][k];
            if (i == j) { if (s <= 0.0) return false; L[i][j] = std::sqrt(s); }
            else L[i][j] = s / L[j][j];
        }
    return true;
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
    arb_sqrt_nonneg(fr.v, frob2.v, prec);
    arb_upper_exact(fr.v, fr.v, prec);
    arb_upper_exact(max_row.v, max_row.v, prec);
    arb_set(out, arb_lt(fr.v, max_row.v) ? fr.v : max_row.v);
}

static bool is_spd_arb(const arb_mat_t M, slong prec = PREC) {
    int n = arb_mat_nrows(M);
    ArbMat L(n, n);
    return arb_mat_cho(L.m, M, prec) != 0;
}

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
    arb_sqrt_nonneg(rad_f.v, rad2.v, prec); arb_upper_exact(rad_f.v, rad_f.v, prec);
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

struct SliceConfig {
    std::string b_lo_s, b_hi_s;
    Arb b_lo, b_hi, R_MAX;
    Arb RHO[NB + 1];          // RHO[0] = 0, RHO[NB] = R_MAX
    Arb R_BIN[NB];            // Fixed boost bin radius r_bar[i] (r_bar[0] = 0)
    Arb T_REG[5];             // Piecewise-constant symmetric boost t(v_0) on 5 regions:
                              // [-1,-0.75], (-0.75,-0.5], (-0.5,0], (0,0.5], (0.5,1] (when i>=1, j>=1)
    Arb T_ZERO;               // Constant boost for pairs involving bin 0 (independent of v_0 / v_1!)
    Arb MU2_BIN[NB];          // full-K_b c_2^{(3)} upper bound per bin
    Arb LSIG_BIN[NB];         // full-K_b lam_min(Sigma) lower bound per bin
    Arb LCOV_BIN[NB];         // full-K_b lam_min(Cov) lower bound per bin
    Arb PHI4_BIN[NB][3];      // Phi4(p_1; eta in {0, 0.10, 0.20}) upper bound per bin
    Arb G_C_TGT[NB][NB];      // one-sided MIRACLE_13 upper bound for X in bin i, Y in bin j
    Arb R9_TGT, C2_4_TGT, SUP_RHO_CAP, C1_TAN;
    int N0, Ng, n_threads;
};

struct SliceConstants {
    Arb b_lo, b_hi;
    Arb c0_tan, c1_tan, dZ_orth, dom_fac, dom_lo;
    Arb delta_r, delta_lam, delta_cov, delta_c2, delta_c2_4_num;
    Arb u_hi, c2_lo, c2_hi, c3_hi, eps_K3;
    Arb tail_AD_C, tail_AD_T, tail_AD_R;
    Arb aD_lin[NB], aD_cov[NB], beta2[NB], kap_C[NB], inf_ZC[NB];
    Arb r_full_lo[NB], r_full_hi[NB], r_full_max;
    Arb aD_c24;
    Arb c_max_phi4;
    Arb a1_reg[6], a2_reg[6]; // Exact degree-2 minorant for 5 v0-regions (0..4) + bin-0 constant (5)!
    bool has_reg_boost;
    Arb mxT, mxR;
    Arb ep3, ep4, Q4_ub;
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
    arb_set_si(t1.v, -8); arb_mul_2exp_si(t2.v, cfg.b_lo.v, 1);
    arb_div(t1.v, t1.v, t2.v, PREC); arb_exp(sc.c2_lo.v, t1.v, PREC); arb_lower_exact(sc.c2_lo.v, sc.c2_lo.v);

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
    arb_sqrt_nonneg(l2d.v, l2d.v, PREC); arb_upper_exact(l2d.v, l2d.v);
    arb_sqr(t1.v, sc.u_hi.v, PREC); arb_mul_si(t1.v, t1.v, 4, PREC);
    arb_sqr(t2.v, sc.c2_hi.v, PREC); arb_mul_si(t2.v, t2.v, 9, PREC);
    arb_add(l2le2.v, t1.v, t2.v, PREC); arb_add_si(l2le2.v, l2le2.v, 1, PREC);
    arb_sqrt_nonneg(l2le2.v, l2le2.v, PREC); arb_upper_exact(l2le2.v, l2le2.v);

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

    // Exact self-evident delta_lam: (v.X)^2 = (1 + chi_2(X v^{-1}))/4 => |E_full[(v.X)^2] - E_{<=2}[(v.X)^2]|
    // <= (num_d2/4 + 3*dZ_orth/4) / Z_full_min.
    arb_mul_si(t1.v, sc.dZ_orth.v, 3, PREC); arb_add(t1.v, num_d2.v, t1.v, PREC); arb_mul_2exp_si(t1.v, t1.v, -2);
    arb_div(sc.delta_lam.v, t1.v, Z_full_min.v, PREC); arb_upper_exact(sc.delta_lam.v, sc.delta_lam.v);

    // Full-K_b partner bin endpoints: for any config with r_1^{<=2} in [RHO[j], RHO[j+1]],
    // its true full-K_b mean length r_1^{full} lies in [max(0, RHO[j] - delta_r), RHO[j+1] + delta_r]!
    for (int j = 0; j < NB; ++j) {
        arb_sub(sc.r_full_lo[j].v, cfg.RHO[j].v, sc.delta_r.v, PREC);
        arb_lower_exact(sc.r_full_lo[j].v, sc.r_full_lo[j].v);
        if (!arb_is_positive(sc.r_full_lo[j].v)) arb_zero(sc.r_full_lo[j].v);
        arb_add(sc.r_full_hi[j].v, cfg.RHO[j+1].v, sc.delta_r.v, PREC);
        arb_upper_exact(sc.r_full_hi[j].v, sc.r_full_hi[j].v);
    }
    sc.r_full_max = sc.r_full_hi[NB - 1];

    // Exact delta_cov = delta_lam + (R_MAX + r_full_max) * delta_r
    arb_add(t1.v, cfg.R_MAX.v, sc.r_full_max.v, PREC);
    arb_mul(t1.v, t1.v, sc.delta_r.v, PREC);
    arb_add(sc.delta_cov.v, sc.delta_lam.v, t1.v, PREC); arb_upper_exact(sc.delta_cov.v, sc.delta_cov.v);

    Arb mu2_max = cfg.MU2_BIN[0];
    Arb lsig_min = cfg.LSIG_BIN[0];
    for (int i = 1; i < NB; ++i) {
        if (arb_gt(cfg.MU2_BIN[i].v, mu2_max.v)) mu2_max = cfg.MU2_BIN[i];
        if (arb_lt(cfg.LSIG_BIN[i].v, lsig_min.v)) lsig_min = cfg.LSIG_BIN[i];
    }
    arb_mul(t1.v, mu2_max.v, sc.dZ_orth.v, PREC); arb_add(t1.v, num_d2.v, t1.v, PREC);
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

    // Q4_ub using full-K_b r_full_max and mu2_max
    Arb a_q[14]; a_q[0] = Arb(1); a_q[1] = sc.r_full_max; a_q[2] = mu2_max;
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
    Arb qtail = hk_geom_tail(11, 2, cfg.b_hi);
    arb_mul_si(qtail.v, qtail.v, 3 * 14 * 14, PREC); arb_div_si(qtail.v, qtail.v, 12 * 12, PREC);
    arb_add(q_num.v, q_num.v, qtail.v, PREC);
    arb_div(sc.Q4_ub.v, q_num.v, q_den.v, PREC); arb_add_si(sc.Q4_ub.v, sc.Q4_ub.v, 1, PREC); arb_upper_exact(sc.Q4_ub.v, sc.Q4_ub.v);
    if (!arb_strict_lt(sc.Q4_ub.v, Arb(2).v)) { std::fprintf(stderr, "Q4_ub >= 2\n"); std::exit(3); }

    Arb tail_AD_base = hk_geom_tail(25, 2, cfg.b_hi);
    sc.tail_AD_C = tail_AD_base; sc.tail_AD_T = tail_AD_base; sc.tail_AD_R = tail_AD_base;
    for (int n = 3; n < 25; ++n) {
        arb_set_si(t1.v, (n+1)*(n+1)); arb_mul(t1.v, t1.v, c_hi[n].v, PREC);
        arb_addmul(sc.tail_AD_C.v, t1.v, ep[n].v, PREC);
        arb_sqr(t2.v, ep[n].v, PREC); arb_addmul(sc.tail_AD_T.v, t1.v, t2.v, PREC);
        arb_mul(t2.v, t2.v, ep[n].v, PREC); arb_addmul(sc.tail_AD_R.v, t1.v, t2.v, PREC);
    }
    arb_upper_exact(sc.tail_AD_C.v, sc.tail_AD_C.v);
    arb_upper_exact(sc.tail_AD_T.v, sc.tail_AD_T.v);
    arb_upper_exact(sc.tail_AD_R.v, sc.tail_AD_R.v);

    // Per-bin denominators aD_lin[j], aD_cov[j], beta2[j], kap_C[j], inf_ZC[j]
    // Note: LSIG_BIN[j], LCOV_BIN[j], MU2_BIN[j] are ALREADY full-K_b bounds!
    Arb q025("0.25");
    for (int j = 0; j < NB; ++j) {
        // Linear k=2 penalty: min(12*c2_hi*(0.25 - LSIG_BIN[j]), 9*c2_hi*MU2_BIN[j])
        arb_sub(t1.v, q025.v, cfg.LSIG_BIN[j].v, PREC); arb_mul_si(t1.v, t1.v, 12, PREC); arb_mul(t1.v, t1.v, sc.c2_hi.v, PREC);
        arb_mul_si(t2.v, cfg.MU2_BIN[j].v, 9, PREC); arb_mul(t2.v, t2.v, sc.c2_hi.v, PREC);
        Arb pen_lin = arb_lt(t1.v, t2.v) ? t1 : t2;
        arb_add(t1.v, pen_lin.v, sc.tail_AD_C.v, PREC);
        arb_set_si(sc.aD_lin[j].v, 1); arb_sub(sc.aD_lin[j].v, sc.aD_lin[j].v, t1.v, PREC);
        arb_lower_exact(sc.aD_lin[j].v, sc.aD_lin[j].v);

        // Quadratic k=2 lower bound: 1 - 3*c2_hi*(1 - 4*LCOV_BIN[j]) - tail_AD_C + 12*c2_lo*RHO[j]^2 * s^2
        arb_mul_si(t1.v, cfg.LCOV_BIN[j].v, 4, PREC); arb_set_si(t2.v, 1); arb_sub(t1.v, t2.v, t1.v, PREC);
        arb_mul_si(t1.v, t1.v, 3, PREC); arb_mul(t1.v, t1.v, sc.c2_hi.v, PREC);
        arb_add(t1.v, t1.v, sc.tail_AD_C.v, PREC);
        arb_set_si(sc.aD_cov[j].v, 1); arb_sub(sc.aD_cov[j].v, sc.aD_cov[j].v, t1.v, PREC);
        arb_lower_exact(sc.aD_cov[j].v, sc.aD_cov[j].v);

        arb_sqr(t1.v, sc.r_full_lo[j].v, PREC); arb_mul_si(t1.v, t1.v, 12, PREC); arb_mul(sc.beta2[j].v, t1.v, sc.c2_lo.v, PREC);
        arb_lower_exact(sc.beta2[j].v, sc.beta2[j].v);

        arb_mul_si(sc.kap_C[j].v, sc.u_hi.v, 4, PREC); arb_mul(sc.kap_C[j].v, sc.kap_C[j].v, sc.r_full_hi[j].v, PREC);
        arb_upper_exact(sc.kap_C[j].v, sc.kap_C[j].v);

        // Rigorous inf D_X for partner in bin j: max(aD_lin[j] - kap_C[j], aD_cov[j] - kap_C[j] + beta2[j])
        // (Notice for quadratic a + kap*s + beta2*s^2 on [-1,1], derivative kap + 2*beta2*s >= kap - 2*beta2 > 0
        //  whenever kap > 2*beta2, so minimum on [-1,1] is at s = -1! Check kap > 2*beta2 explicitly!)
        Arb iz_lin, iz_cov;
        arb_sub(iz_lin.v, sc.aD_lin[j].v, sc.kap_C[j].v, PREC); arb_lower_exact(iz_lin.v, iz_lin.v);
        arb_mul_2exp_si(t1.v, sc.beta2[j].v, 1);
        if (arb_strict_gt(sc.kap_C[j].v, t1.v)) {
            arb_sub(iz_cov.v, sc.aD_cov[j].v, sc.kap_C[j].v, PREC);
            arb_add(iz_cov.v, iz_cov.v, sc.beta2[j].v, PREC);
            arb_lower_exact(iz_cov.v, iz_cov.v);
        } else {
            // If 2*beta2 >= kap, min on [-1,1] is aD_cov - kap^2/(4*beta2) (or just fall back to iz_lin!)
            iz_cov = iz_lin;
        }
        sc.inf_ZC[j] = arb_gt(iz_cov.v, iz_lin.v) ? iz_cov : iz_lin;
        if (!arb_is_positive(sc.inf_ZC[j].v)) { std::fprintf(stderr, "inf_ZC[%d] <= 0\n", j); std::exit(3); }
    }

    // Global aD_c24 using worst aD_lin over all bins (for single-plaquette 4-staple c2_4 check)
    Arb aD_c24_min = sc.aD_lin[0];
    for (int j = 1; j < NB; ++j) if (arb_lt(sc.aD_lin[j].v, aD_c24_min.v)) aD_c24_min = sc.aD_lin[j];
    arb_mul_si(t1.v, sc.u_hi.v, 4, PREC); arb_mul(t1.v, t1.v, sc.delta_r.v, PREC);
    arb_sub(sc.aD_c24.v, aD_c24_min.v, t1.v, PREC); arb_lower_exact(sc.aD_c24.v, sc.aD_c24.v);

    // c_max_phi4 = 4 * u_hi * r_full_max
    arb_mul_si(sc.c_max_phi4.v, sc.u_hi.v, 4, PREC); arb_mul(sc.c_max_phi4.v, sc.c_max_phi4.v, sc.r_full_max.v, PREC);
    arb_upper_exact(sc.c_max_phi4.v, sc.c_max_phi4.v);

    sc.mxT = c_hi[15]; sc.mxR = c_hi[15];
    for (int n = 3; n < 15; ++n) {
        arb_mul(t1.v, c_hi[n].v, ep[n].v, PREC); arb_upper_exact(t1.v, t1.v); if (arb_gt(t1.v, sc.mxT.v)) sc.mxT = t1;
        arb_mul(t1.v, t1.v, ep[n].v, PREC); arb_upper_exact(t1.v, t1.v); if (arb_gt(t1.v, sc.mxR.v)) sc.mxR = t1;
    }

    // Sharp delta_c2_4_num (exact Wave 24 formula using global lsig_min)
    Arb s3, ef1_ub, diff_n1, t_n3_b, t_n3_a;
    arb_set_si(s3.v, 3); arb_sqrt(s3.v, s3.v, PREC);
    arb_mul_si(t1.v, lsig_min.v, 3, PREC); arb_set_si(ef1_ub.v, 1); arb_sub(ef1_ub.v, ef1_ub.v, t1.v, PREC);
    if (!arb_is_positive(ef1_ub.v)) { std::fprintf(stderr, "1 - 3*lsig_min <= 0\n"); std::exit(3); }
    arb_sqrt_nonneg(ef1_ub.v, ef1_ub.v, PREC); arb_upper_exact(ef1_ub.v, ef1_ub.v);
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

    // Exact degree-2 universal minorant Q_t(u) = I + a1*K(u) + a2*K(u)^2 <= exp(2*t*K(u))
    // for all 5 v0-regions (0..4) and bin-0 constant boost (5):
    Arb r_bmax = cfg.R_BIN[0];
    for (int i = 1; i < NB; ++i) if (arb_gt(cfg.R_BIN[i].v, r_bmax.v)) r_bmax = cfg.R_BIN[i];
    sc.has_reg_boost = false;
    for (int rg = 0; rg < 6; ++rg) {
        const Arb& t_rg = (rg < 5) ? cfg.T_REG[rg] : cfg.T_ZERO;
        if (arb_is_positive(t_rg.v) && arb_is_positive(r_bmax.v)) {
            if (rg < 5) sc.has_reg_boost = true;
            Arb Y_b, e_mY, c2_q, Y2;
            arb_mul_2exp_si(sc.a1_reg[rg].v, t_rg.v, 1);
            arb_mul_2exp_si(t1.v, r_bmax.v, 1);
            arb_mul(Y_b.v, sc.a1_reg[rg].v, t1.v, PREC);
            arb_upper_exact(Y_b.v, Y_b.v);
            arb_neg(t1.v, Y_b.v); arb_exp(e_mY.v, t1.v, PREC);
            arb_sub_si(t1.v, e_mY.v, 1, PREC); arb_add(t1.v, t1.v, Y_b.v, PREC);
            arb_sqr(Y2.v, Y_b.v, PREC); arb_div(c2_q.v, t1.v, Y2.v, PREC);
            arb_sqr(t1.v, sc.a1_reg[rg].v, PREC); arb_mul(sc.a2_reg[rg].v, t1.v, c2_q.v, PREC);
            arb_lower_exact(sc.a2_reg[rg].v, sc.a2_reg[rg].v);
            if (!arb_is_positive(sc.a2_reg[rg].v)) { std::fprintf(stderr, "a2_reg[%d] <= 0\n", rg); std::exit(3); }
        } else {
            arb_zero(sc.a1_reg[rg].v); arb_zero(sc.a2_reg[rg].v);
        }
    }
    if (sc.has_reg_boost) {
        for (int i = 1; i < NB; ++i) {
            if (!arb_is_positive(sc.r_full_lo[i].v)) {
                std::fprintf(stderr, "has_reg_boost requires r_full_lo[%d] > 0\n", i); std::exit(3);
            }
        }
    }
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
        fast_norm_ub(fn.v, der[p].Hperp.m, PDER); arb_addmul(fc.eHp.v, hs[p].v, fn.v, PDER);
        for (int k = 0; k < 3; ++k) { fast_norm_ub(fn.v, der[p].H0k[k].m, PDER); arb_addmul(fc.eH0k[k].v, hs[p].v, fn.v, PDER); }
        arb_mat_sub(dH.m, der[p].H00.m, der[p].Hperp.m, PDER);
        fast_norm_ub(fn.v, dH.m, PDER); arb_addmul(eDH.v, hs[p].v, fn.v, PDER);
        if (dim == 13) {
            arb_mat_scalar_mul_arb(Hp3.m, der[p].Hperp.m, one3.v, PDER);
            arb_mat_sub(dH3.m, der[p].H00.m, Hp3.m, PDER);
            fast_norm_ub(fn.v, dH3.m, PDER); arb_addmul(eDH3.v, hs[p].v, fn.v, PDER);
            for (int a = 0; a < 5; ++a) {
                fast_norm_ub(fn.v, der[p].S5[a].m, PDER);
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
        arb_sqrt_nonneg(fc.eS5_tot.v, s_sq.v, PDER); arb_upper_exact(fc.eS5_tot.v, fc.eS5_tot.v);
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
    arb_sqrt_nonneg(fc.H0k_n.v, fc.H0k_n.v, PDER); arb_upper_exact(fc.H0k_n.v, fc.H0k_n.v);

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

struct BoostData {
    Arb a1_reg[6], a2_reg[6], nK0, nK0sq, nKdiff, nK0k;
    ArbMat Wbase, K[4], K0sq, Ktr, K0k[3], KS5[5];
    double a1_f[6], a2_f[6], nK0_f, nK0sq_f, nKdiff_f, nK0k_f;
    double Wb_f[169], K_f[4][169], K0sq_f[169], Ktr_f[169], K0k_f[3][169], KS5_f[5][169];
    BoostData() : Wbase(13, 13), K0sq(13, 13), Ktr(13, 13) {
        for (int a = 0; a < 4; ++a) K[a] = ArbMat(13, 13);
        for (int k = 0; k < 3; ++k) K0k[k] = ArbMat(13, 13);
        for (int a = 0; a < 5; ++a) KS5[a] = ArbMat(13, 13);
    }
};

static void fill_K_vec(ArbMat& Kmat, const Arb qv[4], slong prec) {
    // Exact 13x13 symmetric SO(4)-equivariant generator K(u) = [[0, P(u)], [P(u)^T, 0]]
    // normalized so ||P(u)||_op == ||u||_2 identically!
    arb_mat_zero(Kmat.m);
    Arb c_sc, t1, s12, s6, s2i, c0, c1, c2, c3;
    arb_set_si(t1.v, 3); arb_sqrt(t1.v, t1.v, prec); arb_set_si(c_sc.v, 2); arb_div(c_sc.v, c_sc.v, t1.v, prec);
    arb_set_si(t1.v, 12); arb_sqrt(t1.v, t1.v, prec); arb_div(s12.v, c_sc.v, t1.v, prec);
    arb_set_si(t1.v, 6);  arb_sqrt(t1.v, t1.v, prec); arb_div(s6.v, c_sc.v, t1.v, prec);
    arb_set_si(t1.v, 2);  arb_sqrt(t1.v, t1.v, prec); arb_div(s2i.v, c_sc.v, t1.v, prec);
    auto set_p = [&](int r, int c, const Arb& val) {
        arb_set(arb_mat_entry(Kmat.m, r, 4 + c), val.v);
        arb_set(arb_mat_entry(Kmat.m, 4 + c, r), val.v);
    };
    // Row 0: [3*s12*u0, 0, 0, s2i*u1, s2i*u2, s2i*u3, 0, 0, 0]
    arb_mul_si(c0.v, s12.v, 3, prec); arb_mul(t1.v, c0.v, qv[0].v, prec); set_p(0, 0, t1);
    arb_mul(t1.v, s2i.v, qv[1].v, prec); set_p(0, 3, t1);
    arb_mul(t1.v, s2i.v, qv[2].v, prec); set_p(0, 4, t1);
    arb_mul(t1.v, s2i.v, qv[3].v, prec); set_p(0, 5, t1);
    // Row 1: [-s12*u1, 2*s6*u1, 0, s2i*u0, 0, 0, s2i*u2, s2i*u3, 0]
    arb_mul(t1.v, s12.v, qv[1].v, prec); arb_neg(t1.v, t1.v); set_p(1, 0, t1);
    arb_mul_2exp_si(c1.v, s6.v, 1); arb_mul(t1.v, c1.v, qv[1].v, prec); set_p(1, 1, t1);
    arb_mul(t1.v, s2i.v, qv[0].v, prec); set_p(1, 3, t1);
    arb_mul(t1.v, s2i.v, qv[2].v, prec); set_p(1, 6, t1);
    arb_mul(t1.v, s2i.v, qv[3].v, prec); set_p(1, 7, t1);
    // Row 2: [-s12*u2, -s6*u2, s2i*u2, 0, s2i*u0, 0, s2i*u1, 0, s2i*u3]
    arb_mul(t1.v, s12.v, qv[2].v, prec); arb_neg(t1.v, t1.v); set_p(2, 0, t1);
    arb_mul(t1.v, s6.v, qv[2].v, prec); arb_neg(t1.v, t1.v); set_p(2, 1, t1);
    arb_mul(t1.v, s2i.v, qv[2].v, prec); set_p(2, 2, t1);
    arb_mul(t1.v, s2i.v, qv[0].v, prec); set_p(2, 4, t1);
    arb_mul(t1.v, s2i.v, qv[1].v, prec); set_p(2, 6, t1);
    arb_mul(t1.v, s2i.v, qv[3].v, prec); set_p(2, 8, t1);
    // Row 3: [-s12*u3, -s6*u3, -s2i*u3, 0, 0, s2i*u0, 0, s2i*u1, s2i*u2]
    arb_mul(t1.v, s12.v, qv[3].v, prec); arb_neg(t1.v, t1.v); set_p(3, 0, t1);
    arb_mul(t1.v, s6.v, qv[3].v, prec); arb_neg(t1.v, t1.v); set_p(3, 1, t1);
    arb_mul(t1.v, s2i.v, qv[3].v, prec); arb_neg(t1.v, t1.v); set_p(3, 2, t1);
    arb_mul(t1.v, s2i.v, qv[0].v, prec); set_p(3, 5, t1);
    arb_mul(t1.v, s2i.v, qv[1].v, prec); set_p(3, 7, t1);
    arb_mul(t1.v, s2i.v, qv[2].v, prec); set_p(3, 8, t1);
    (void)c2; (void)c3;
}

static void build_boost_data(const Arb Qc[4][4], const Arb wc[13], const SliceConstants& sc, BoostData& bd) {
    for (int rg = 0; rg < 6; ++rg) {
        bd.a1_reg[rg] = sc.a1_reg[rg]; bd.a2_reg[rg] = sc.a2_reg[rg];
        bd.a1_f[rg] = arb_mid_d(bd.a1_reg[rg].v); bd.a2_f[rg] = arb_mid_d(bd.a2_reg[rg].v);
    }
    Arb t1, t2;
    // Wbase = I_13 - wc * wc^T (exact rank-1 whitening absorbed into RHS!)
    for (int i = 0; i < 13; ++i)
        for (int j = 0; j < 13; ++j) {
            arb_mul(t1.v, wc[i].v, wc[j].v, P2); arb_neg(t1.v, t1.v);
            if (i == j) arb_add_si(t1.v, t1.v, 1, P2);
            arb_set(arb_mat_entry(bd.Wbase.m, i, j), t1.v);
            bd.Wb_f[i*13 + j] = arb_mid_d(t1.v);
        }
    for (int a = 0; a < 4; ++a) fill_K_vec(bd.K[a], Qc[a], P2);
    arb_mat_mul(bd.K0sq.m, bd.K[0].m, bd.K[0].m, P2);
    ArbMat M11(13, 13), M22(13, 13), M33(13, 13), M12(13, 13), M13(13, 13), M23(13, 13), Ptmp(13, 13), Ptmp2(13, 13);
    arb_mat_mul(M11.m, bd.K[1].m, bd.K[1].m, P2);
    arb_mat_mul(M22.m, bd.K[2].m, bd.K[2].m, P2);
    arb_mat_mul(M33.m, bd.K[3].m, bd.K[3].m, P2);
    arb_mat_add(bd.Ktr.m, M11.m, M22.m, P2); arb_mat_add(bd.Ktr.m, bd.Ktr.m, M33.m, P2);
    auto sym_prod = [&](ArbMat& dst, const ArbMat& A, const ArbMat& B) {
        arb_mat_mul(Ptmp.m, A.m, B.m, P2);
        arb_mat_transpose(Ptmp2.m, Ptmp.m);
        arb_mat_add(dst.m, Ptmp.m, Ptmp2.m, P2);
        for (int i = 0; i < 13; ++i)
            for (int j = 0; j < 13; ++j) arb_mul_2exp_si(arb_mat_entry(dst.m, i, j), arb_mat_entry(dst.m, i, j), -1);
    };
    for (int k = 0; k < 3; ++k) sym_prod(bd.K0k[k], bd.K[0], bd.K[k + 1]);
    sym_prod(M12, bd.K[1], bd.K[2]); sym_prod(M13, bd.K[1], bd.K[3]); sym_prod(M23, bd.K[2], bd.K[3]);

    Arb s2, inv_s2, inv_s6;
    arb_set_si(t1.v, 2); arb_sqrt(s2.v, t1.v, P2); arb_inv(inv_s2.v, s2.v, P2);
    arb_set_si(t1.v, 6); arb_sqrt(t2.v, t1.v, P2); arb_inv(inv_s6.v, t2.v, P2);
    arb_mat_sub(bd.KS5[0].m, M11.m, M22.m, P2); arb_mat_scalar_mul_arb(bd.KS5[0].m, bd.KS5[0].m, inv_s2.v, P2);
    arb_mat_add(bd.KS5[1].m, M11.m, M22.m, P2);
    for (int i = 0; i < 13; ++i)
        for (int j = 0; j < 13; ++j) {
            arb_mul_2exp_si(t1.v, arb_mat_entry(M33.m, i, j), 1);
            arb_sub(arb_mat_entry(bd.KS5[1].m, i, j), arb_mat_entry(bd.KS5[1].m, i, j), t1.v, P2);
        }
    arb_mat_scalar_mul_arb(bd.KS5[1].m, bd.KS5[1].m, inv_s6.v, P2);
    arb_mat_scalar_mul_arb(bd.KS5[2].m, M12.m, s2.v, P2);
    arb_mat_scalar_mul_arb(bd.KS5[3].m, M13.m, s2.v, P2);
    arb_mat_scalar_mul_arb(bd.KS5[4].m, M23.m, s2.v, P2);

    // Exact certified operator norms of K0, K0^2, K0^2 - Ktr/3, and sqrt(sum ||K0k||^2)
    Arb one3; arb_set_si(t1.v, 1); arb_div_si(one3.v, t1.v, 3, PDER);
    ArbMat Kdiff(13, 13);
    arb_mat_scalar_mul_arb(Ptmp.m, bd.Ktr.m, one3.v, PDER);
    arb_mat_sub(Kdiff.m, bd.K0sq.m, Ptmp.m, PDER);
    op_norm_sym_ub(bd.nK0.v, bd.K[0].m, PDER);
    op_norm_sym_ub(bd.nK0sq.v, bd.K0sq.m, PDER);
    op_norm_sym_ub(bd.nKdiff.v, Kdiff.m, PDER);
    arb_zero(bd.nK0k.v);
    for (int k = 0; k < 3; ++k) {
        op_norm_sym_ub(t1.v, bd.K0k[k].m, PDER);
        arb_addmul(bd.nK0k.v, t1.v, t1.v, PDER);
    }
    arb_sqrt_nonneg(bd.nK0k.v, bd.nK0k.v, PDER); arb_upper_exact(bd.nK0k.v, bd.nK0k.v);
    bd.nK0_f = arb_ub_d(bd.nK0.v); bd.nK0sq_f = arb_ub_d(bd.nK0sq.v);
    bd.nKdiff_f = arb_ub_d(bd.nKdiff.v); bd.nK0k_f = arb_ub_d(bd.nK0k.v);

    for (int i = 0; i < 13; ++i)
        for (int j = 0; j < 13; ++j) {
            int ij = i*13 + j;
            for (int a = 0; a < 4; ++a) bd.K_f[a][ij] = arb_mid_d(arb_mat_entry(bd.K[a].m, i, j));
            bd.K0sq_f[ij] = arb_mid_d(arb_mat_entry(bd.K0sq.m, i, j));
            bd.Ktr_f[ij] = arb_mid_d(arb_mat_entry(bd.Ktr.m, i, j));
            for (int k = 0; k < 3; ++k) bd.K0k_f[k][ij] = arb_mid_d(arb_mat_entry(bd.K0k[k].m, i, j));
            for (int a = 0; a < 5; ++a) bd.KS5_f[a][ij] = arb_mid_d(arb_mat_entry(bd.KS5[a].m, i, j));
        }
}

struct VLeaf { Arb va, vb; int n_rg; int rgs[6]; int ss_idx[6]; int tau_idx[6]; };
static const char* SS_STRS[4] = {"0", "0.3", "0.6", "1"};
static const double SS_VALS[4] = {0.0, 0.3, 0.6, 1.0};
static const int TAU1_NUM[4] = {45, 60, 75, 90};
static const double TAU1_VALS[4] = {0.45, 0.60, 0.75, 0.90};
static const int REG_NUM[6] = {-4, -3, -2, 0, 2, 4}; // Exact dyadic boundaries / 4: -1, -0.75, -0.5, 0, 0.5, 1

static void get_overlap_regs(const Arb& va, const Arb& vb, const Arb* dv_arb, int fixed_reg, int& n_rg, int rgs[6]) {
    if (fixed_reg >= 0) {
        n_rg = 1; rgs[0] = fixed_reg; return;
    }
    Arb v_lo_ov, v_hi_ov, rb_lo, rb_hi;
    if (dv_arb != nullptr) {
        arb_sub(v_lo_ov.v, va.v, dv_arb->v, PREC); arb_lower_exact(v_lo_ov.v, v_lo_ov.v);
        arb_add(v_hi_ov.v, vb.v, dv_arb->v, PREC); arb_upper_exact(v_hi_ov.v, v_hi_ov.v);
    } else {
        arb_lower_exact(v_lo_ov.v, va.v);
        arb_upper_exact(v_hi_ov.v, vb.v);
    }
    n_rg = 0;
    for (int rg = 0; rg < 5; ++rg) {
        arb_set_si(rb_lo.v, REG_NUM[rg]);   arb_mul_2exp_si(rb_lo.v, rb_lo.v, -2);
        arb_set_si(rb_hi.v, REG_NUM[rg+1]); arb_mul_2exp_si(rb_hi.v, rb_hi.v, -2);
        if (!arb_strict_gt(v_lo_ov.v, rb_hi.v) && !arb_strict_lt(v_hi_ov.v, rb_lo.v)) {
            rgs[n_rg++] = rg;
        }
    }
    if (n_rg == 0) {
        // Fallback safety: include all 5 regions
        for (int rg = 0; rg < 5; ++rg) rgs[rg] = rg;
        n_rg = 5;
    }
}

// Supports BOTH linear (beta2 = 0) and exact quadratic denominator w(s) = 1 / (aD + kap*s + beta2*s^2),
// AND optional exact Degree-2 SO(4)-Equivariant Hyperbolic Boost Q_t(u) - wc*wc^T with 5-region piecewise t(v0)
// and exact [va - dv, vb + dv] region overlap certification!
static bool fast_phase1(int dim, const FastCache& fc, const Arb& aD_lo, const Arb& kap, const Arb& beta2,
                        const Arb& lam_le2, int max_vd, std::vector<VLeaf>& leaves,
                        const BoostData* bd = nullptr, double r_bi_f = 0.0, double r_bj_f = 0.0,
                        double delta_u_f = 0.0, int fixed_reg = 5, const Arb* dv_arb = nullptr) {
    leaves.clear();
    double eG0 = arb_mid_d(fc.eG0.v), eWq = arb_mid_d(fc.eWq.v), eGk[4], eH0k[3];
    for (int k = 0; k < 4; ++k) eGk[k] = arb_mid_d(fc.eGk[k].v);
    double eH00 = arb_mid_d(fc.eH00.v), eHp = arb_mid_d(fc.eHp.v), eS5t = arb_mid_d(fc.eS5_tot.v);
    for (int k = 0; k < 3; ++k) eH0k[k] = arb_mid_d(fc.eH0k[k].v);
    double aD_f = arb_mid_d(aD_lo.v), kap_f = arb_mid_d(kap.v), b2_f = arb_mid_d(beta2.v), lam_f = arb_mid_d(lam_le2.v);
    double G0n_f = arb_mid_d(fc.G0_n.v), DHn_f = arb_mid_d((dim == 13 ? fc.DH3_n : fc.DH_n).v), H0kn_f = arb_mid_d(fc.H0k_n.v);

    struct VItem { Arb va, vb; int vd; };
    std::vector<VItem> vstack;
    if (bd != nullptr && fixed_reg < 0) {
        for (int i = 0; i < 5; ++i) {
            Arb a, b; arb_set_si(a.v, REG_NUM[i]); arb_mul_2exp_si(a.v, a.v, -2);
            arb_set_si(b.v, REG_NUM[i+1]); arb_mul_2exp_si(b.v, b.v, -2);
            vstack.push_back({a, b, 0});
        }
    } else {
        for (int i = 0; i < 4; ++i) {
            Arb a, b; arb_set_si(a.v, -4+2*i); arb_mul_2exp_si(a.v, a.v, -2);
            arb_set_si(b.v, -4+2*(i+1)); arb_mul_2exp_si(b.v, b.v, -2);
            vstack.push_back({a, b, 0});
        }
    }
    double R_f[169], Rinv_f[169], Ak_f[3][169], S5e_f[169], S_l1[169], S_l2[169], S_f[169], tmp[169];
    while (!vstack.empty()) {
        VItem cur = vstack.back(); vstack.pop_back();
        if (leaves.size() + vstack.size() > 96) return false;
        double va_f = arb_mid_d(cur.va.v), vb_f = arb_mid_d(cur.vb.v), vm_f = 0.5*(va_f+vb_f), vr_f = 0.5*(vb_f-va_f);
        double sig_f = (va_f*vb_f > 0.0) ? std::sqrt(std::max(0.0, 1.0 - std::pow(std::min(std::fabs(va_f), std::fabs(vb_f)), 2))) : 1.0;
        double v0sq_min = (va_f*vb_f <= 0.0) ? 0.0 : std::min(va_f*va_f, vb_f*vb_f), v0sq_max = std::max(va_f*va_f, vb_f*vb_f);
        double vm2_f = 0.5*(v0sq_min+v0sq_max), vr2_f = 0.5*(v0sq_max-v0sq_min);
        double sig2_f = 1.0 - v0sq_min;

        static const int SS_ORD[4] = {1, 2, 0, 3};
        static const int TAU_ORD[4] = {2, 1, 3, 0};
        auto check_cand = [&](int rg, double ss_f, double vr_use, double vr2_use, double vm2_use, double sig_use, double sig2_use, double shift, int& out_tau) -> bool {
            out_tau = 0;
            double dm1 = aD_f - kap_f + b2_f;
            double ds = aD_f + kap_f * ss_f + b2_f * ss_f * ss_f;
            if (dm1 <= 0.0 || ds <= 0.0) return false;
            double wm1 = 1.0 / dm1, ws = 1.0 / ds, wps = -(kap_f + 2.0 * b2_f * ss_f) / (ds * ds);
            double q2 = (wm1 - ws - wps*(-1.0 - ss_f)) / std::pow(-1.0 - ss_f, 2);
            double q0 = ws - wps*ss_f + q2*ss_f*ss_f, q1 = wps - 2.0*q2*ss_f;
            if (q2 <= 1e-12) return false;
            double a0_m_a1 = q2 * (kap_f - 2.0 * b2_f * (1.0 - ss_f)) + q1 * b2_f;
            if (a0_m_a1 <= 1e-9) return false;
            double s_ak = 0.0;
            for (int k = 0; k < 3; ++k) s_ak += std::pow(std::fabs(q1)*eGk[k+1] + 2.0*q2*std::fabs(vm_f)*eH0k[k], 2);
            double hp_c = (dim == 13) ? ((1.0 - vm2_use) / 3.0) : (1.0 - vm2_use);
            double err = std::fabs(q0)*eG0 + q2*eWq + std::fabs(q1)*std::fabs(vm_f)*eGk[0]
                       + q2*(vm2_use*eH00 + hp_c*eHp) + sig_use*std::sqrt(s_ak)
                       + ((dim == 13) ? (q2*sig2_use*eS5t) : 0.0);
            double scal = std::fabs(q1)*vr_use*G0n_f + q2*vr2_use*DHn_f + q2*2.0*vr_use*sig_use*H0kn_f + err;
            double u0m = r_bi_f - r_bj_f * vm_f;
            double u0sq_m = r_bi_f*r_bi_f - 2.0*r_bi_f*r_bj_f*vm_f + r_bj_f*r_bj_f*vm2_use;
            double rj2 = r_bj_f * r_bj_f;
            double a1_v = (bd != nullptr) ? bd->a1_f[rg] : 0.0;
            double a2_v = (bd != nullptr) ? bd->a2_f[rg] : 0.0;
            if (bd != nullptr && a1_v > 0.0) {
                double sb = a1_v * r_bj_f * vr_use * bd->nK0_f
                          + a2_v * (2.0 * r_bi_f * r_bj_f * vr_use * bd->nK0sq_f
                                    + rj2 * vr2_use * bd->nKdiff_f
                                    + 2.0 * rj2 * vr_use * sig_use * bd->nK0k_f)
                          + (a1_v + 2.0 * a2_v * (r_bi_f + r_bj_f)) * delta_u_f;
                scal += lam_f * sb;
            }
            for (int i = 0; i < dim; ++i)
                for (int j = 0; j < dim; ++j) {
                    int ij = i*dim + j;
                    double mb = q0*fc.G0_f[ij] + q2*fc.Wq_f[ij] + q1*vm_f*fc.Gk_f[0][ij] + q2*(vm2_use*fc.H00_f[ij] + hp_c*fc.Hp_f[ij]);
                    if (bd != nullptr) {
                        double rhs = bd->Wb_f[ij];
                        if (a1_v > 0.0) {
                            rhs += a1_v*u0m*bd->K_f[0][ij]
                                 + a2_v*(u0sq_m*bd->K0sq_f[ij] + (rj2*(1.0 - vm2_use)/3.0)*bd->Ktr_f[ij]);
                        }
                        R_f[ij] = lam_f * rhs - ((i == j) ? scal : 0.0) - mb;
                    } else {
                        R_f[ij] = ((i == j) ? (lam_f - scal) : 0.0) - mb;
                    }
                }
            if (!chol_inv_d(R_f, nullptr, Rinv_f, dim)) return false;
            for (int i = 0; i < dim*dim; ++i) S_l1[i] = 0.0;
            for (int k = 0; k < 3; ++k) {
                for (int ij = 0; ij < dim*dim; ++ij) {
                    double ak = q1*fc.Gk_f[k+1][ij] + 2.0*q2*vm_f*fc.H0k_f[k][ij];
                    if (bd != nullptr && a1_v > 0.0) ak += lam_f * r_bj_f * (a1_v*bd->K_f[k+1][ij] + 2.0*a2_v*u0m*bd->K0k_f[k][ij]);
                    Ak_f[k][ij] = sig_use * ak;
                }
                for (int i = 0; i < dim; ++i)
                    for (int j = 0; j < dim; ++j) { double s = 0.0; for (int m = 0; m < dim; ++m) s += Rinv_f[i*dim+m]*Ak_f[k][m*dim+j]; tmp[i*dim+j] = s; }
                for (int i = 0; i < dim; ++i)
                    for (int j = 0; j < dim; ++j) { double s = 0.0; for (int m = 0; m < dim; ++m) s += Ak_f[k][i*dim+m]*tmp[m*dim+j]; S_l1[i*dim+j] += s; }
            }
            if (dim != 13) {
                for (int i = 0; i < dim*dim; ++i) S_f[i] = R_f[i] - S_l1[i];
                return is_spd_shift_d(S_f, dim, shift);
            }
            for (int i = 0; i < 169; ++i) S_l2[i] = 0.0;
            double c_l2 = (2.0 / 3.0) * sig2_use * sig2_use;
            double b_s5 = (bd != nullptr && a1_v > 0.0) ? (lam_f * a2_v * rj2) : 0.0;
            for (int a = 0; a < 5; ++a) {
                for (int ij = 0; ij < 169; ++ij) S5e_f[ij] = q2 * fc.S5_f[a][ij] - ((b_s5 > 0.0) ? (b_s5 * bd->KS5_f[a][ij]) : 0.0);
                for (int i = 0; i < 13; ++i)
                    for (int j = 0; j < 13; ++j) { double s = 0.0; for (int m = 0; m < 13; ++m) s += Rinv_f[i*13+m]*S5e_f[m*13+j]; tmp[i*13+j] = s; }
                for (int i = 0; i < 13; ++i)
                    for (int j = 0; j < 13; ++j) { double s = 0.0; for (int m = 0; m < 13; ++m) s += S5e_f[i*13+m]*tmp[m*13+j]; S_l2[i*13+j] += c_l2 * s; }
            }
            for (int tk = 0; tk < 4; ++tk) {
                int ti = TAU_ORD[tk];
                double inv_t1 = 1.0 / TAU1_VALS[ti], inv_t2 = 1.0 / (1.0 - TAU1_VALS[ti]);
                for (int ij = 0; ij < 169; ++ij) S_f[ij] = R_f[ij] - inv_t1*S_l1[ij] - inv_t2*S_l2[ij];
                if (is_spd_shift_d(S_f, 13, shift)) { out_tau = ti; return true; }
            }
            return false;
        };

        int n_rg = 1, rgs[6] = {5, 0, 0, 0, 0, 0};
        if (bd != nullptr) get_overlap_regs(cur.va, cur.vb, dv_arb, fixed_reg, n_rg, rgs);

        VLeaf lf; lf.va = cur.va; lf.vb = cur.vb; lf.n_rg = n_rg;
        bool all_ok = true;
        for (int ri = 0; ri < n_rg; ++ri) {
            int rg = rgs[ri]; lf.rgs[ri] = rg;
            int pass_ss = -1, pass_tau = 0;
            for (int sk = 0; sk < 4; ++sk) {
                int si = SS_ORD[sk], ti = 0;
                if (check_cand(rg, SS_VALS[si], vr_f, vr2_f, vm2_f, sig_f, sig2_f, 5e-5, ti)) {
                    pass_ss = si; pass_tau = ti; break;
                }
            }
            if (pass_ss < 0) { all_ok = false; break; }
            lf.ss_idx[ri] = pass_ss; lf.tau_idx[ri] = pass_tau;
        }
        if (!all_ok) {
            double sig0 = std::sqrt(std::max(0.0, 1.0-vm_f*vm_f));
            bool ok0 = false;
            if (cur.vd < max_vd) {
                ok0 = true;
                for (int ri = 0; ri < n_rg; ++ri) {
                    int rg = rgs[ri]; bool ok_r = false;
                    for (int sk = 0; sk < 4; ++sk) {
                        int si = SS_ORD[sk], ti = 0;
                        if (check_cand(rg, SS_VALS[si], 0.0, 0.0, vm_f*vm_f, sig0, 1.0-vm_f*vm_f, 1e-5, ti)) { ok_r = true; break; }
                    }
                    if (!ok_r) { ok0 = false; break; }
                }
            }
            if (!ok0) return false;
            Arb vm_a; arb_add(vm_a.v, cur.va.v, cur.vb.v, PREC); arb_mul_2exp_si(vm_a.v, vm_a.v, -1);
            vstack.push_back({vm_a, cur.vb, cur.vd+1}); vstack.push_back({cur.va, vm_a, cur.vd+1});
        } else {
            leaves.push_back(lf);
        }
    }
    return true;
}

static bool fast_phase2(int dim, const Blocks& bm, const FastCache& fc, const Arb& aD_lo, const Arb& kap, const Arb& beta2,
                        const Arb& lam_le2, const std::vector<VLeaf>& leaves,
                        const BoostData* bd = nullptr, const Arb* r_bi = nullptr, const Arb* r_bj = nullptr,
                        const Arb* delta_u = nullptr, int fixed_reg = 5, const Arb* dv_arb = nullptr) {
    ArbMat W_mat(dim, dim), Bk(dim, dim), S5e(dim, dim), Va(dim, dim), VB(dim, dim), VBt(dim, dim), P(dim, dim), S_sum(dim, dim), S_l2(dim, dim), S_mat(dim, dim);
    Arb vm, vr, sig, sig2, v0sq_min, v0sq_max, vm2, vr2, wm1, ws, wps, q2, q0, q1, t1, t2, err_a, scal, inv_scale;
    Arb one3; arb_set_si(t1.v, 1); arb_div_si(one3.v, t1.v, 3, PREC);
    arb_sub(t1.v, aD_lo.v, kap.v, PREC);
    if (!arb_is_positive(t1.v) || !arb_is_nonnegative(beta2.v)) return false;

    Arb rbi_v(0), rbj_v(0), du_v(0), rj2_v(0), ri2_v(0), rirj2_v(0), rsum_v(0);
    if (bd != nullptr) {
        rbi_v = *r_bi; rbj_v = *r_bj; du_v = *delta_u;
        arb_sqr(rj2_v.v, rbj_v.v, PREC); arb_sqr(ri2_v.v, rbi_v.v, PREC);
        arb_mul(rirj2_v.v, rbi_v.v, rbj_v.v, PREC); arb_mul_2exp_si(rirj2_v.v, rirj2_v.v, 1);
        arb_add(rsum_v.v, rbi_v.v, rbj_v.v, PREC);
    }

    for (const auto& lf : leaves) {
        // Self-verify exact overlap regions in 160-bit Arb!
        if (bd != nullptr) {
            int req_n = 0, req_rgs[6];
            get_overlap_regs(lf.va, lf.vb, dv_arb, fixed_reg, req_n, req_rgs);
            if (lf.n_rg < req_n) return false;
            for (int ri = 0; ri < req_n; ++ri) {
                bool found = false;
                for (int k = 0; k < lf.n_rg; ++k) if (lf.rgs[k] == req_rgs[ri]) { found = true; break; }
                if (!found) return false;
            }
        }
        arb_add(vm.v, lf.va.v, lf.vb.v, PREC); arb_mul_2exp_si(vm.v, vm.v, -1);
        arb_sub(vr.v, lf.vb.v, lf.va.v, PREC); arb_mul_2exp_si(vr.v, vr.v, -1);
        Arb abs_a, abs_b; arb_abs(abs_a.v, lf.va.v); arb_abs(abs_b.v, lf.vb.v);
        if (arb_strict_gt(lf.va.v, Arb(0).v) || arb_strict_lt(lf.vb.v, Arb(0).v)) {
            const Arb& mn = arb_lt(abs_a.v, abs_b.v) ? abs_a : abs_b;
            arb_sqr(v0sq_min.v, mn.v, PREC); arb_lower_exact(v0sq_min.v, v0sq_min.v);
            arb_set_si(t2.v, 1); arb_sub(sig2.v, t2.v, v0sq_min.v, PREC); arb_upper_exact(sig2.v, sig2.v);
            arb_sqrt_nonneg(sig.v, sig2.v, PREC); arb_upper_exact(sig.v, sig.v);
        } else { sig = Arb(1); sig2 = Arb(1); v0sq_min = Arb(0); }
        const Arb& mx = arb_gt(abs_a.v, abs_b.v) ? abs_a : abs_b;
        arb_sqr(v0sq_max.v, mx.v, PREC); arb_upper_exact(v0sq_max.v, v0sq_max.v);
        arb_add(vm2.v, v0sq_min.v, v0sq_max.v, PREC); arb_mul_2exp_si(vm2.v, vm2.v, -1);
        arb_sub(vr2.v, v0sq_max.v, v0sq_min.v, PREC); arb_mul_2exp_si(vr2.v, vr2.v, -1);

        for (int rki = 0; rki < lf.n_rg; ++rki) {
            int rg = lf.rgs[rki];
            int ss_i = lf.ss_idx[rki], tau_i = lf.tau_idx[rki];

            Arb ss(SS_STRS[ss_i]), ds;
            arb_sub(t1.v, aD_lo.v, kap.v, PREC); arb_add(t1.v, t1.v, beta2.v, PREC);
            if (!arb_is_positive(t1.v)) return false;
            arb_inv(wm1.v, t1.v, PREC);
            arb_sqr(t2.v, ss.v, PREC); arb_mul(ds.v, beta2.v, t2.v, PREC);
            arb_addmul(ds.v, kap.v, ss.v, PREC); arb_add(ds.v, ds.v, aD_lo.v, PREC);
            if (!arb_is_positive(ds.v)) return false;
            arb_inv(ws.v, ds.v, PREC);
            arb_mul_2exp_si(t1.v, beta2.v, 1); arb_mul(t1.v, t1.v, ss.v, PREC); arb_add(t1.v, t1.v, kap.v, PREC);
            arb_neg(t1.v, t1.v); arb_sqr(t2.v, ds.v, PREC); arb_div(wps.v, t1.v, t2.v, PREC);

            Arb m1_ss; arb_set_si(t1.v, -1); arb_sub(m1_ss.v, t1.v, ss.v, PREC);
            arb_sub(t1.v, wm1.v, ws.v, PREC); arb_submul(t1.v, wps.v, m1_ss.v, PREC);
            arb_sqr(t2.v, m1_ss.v, PREC); arb_div(q2.v, t1.v, t2.v, PREC);
            if (!arb_is_positive(q2.v)) return false;
            arb_sqr(t1.v, ss.v, PREC); arb_mul(q0.v, q2.v, t1.v, PREC); arb_add(q0.v, q0.v, ws.v, PREC); arb_submul(q0.v, wps.v, ss.v, PREC);
            arb_mul_2exp_si(t1.v, q2.v, 1); arb_mul(t1.v, t1.v, ss.v, PREC); arb_sub(q1.v, wps.v, t1.v, PREC);

            Arb one_m_ss, a0_m_a1;
            arb_set_si(t1.v, 1); arb_sub(one_m_ss.v, t1.v, ss.v, PREC);
            arb_mul_2exp_si(t1.v, beta2.v, 1); arb_mul(t1.v, t1.v, one_m_ss.v, PREC);
            arb_sub(t1.v, kap.v, t1.v, PREC);
            arb_mul(a0_m_a1.v, q2.v, t1.v, PREC);
            arb_addmul(a0_m_a1.v, q1.v, beta2.v, PREC);
            if (!arb_is_positive(a0_m_a1.v)) return false;

            Arb aq0, aq1, avm, s_ak(0), one_m_vm2, hp_coeff;
            arb_abs_upper(aq0.v, q0.v); arb_abs_upper(aq1.v, q1.v); arb_abs_upper(avm.v, vm.v);
            arb_set_si(one_m_vm2.v, 1); arb_sub(one_m_vm2.v, one_m_vm2.v, vm2.v, PREC);
            if (dim == 13) arb_mul(hp_coeff.v, one_m_vm2.v, one3.v, PREC); else hp_coeff = one_m_vm2;
            for (int k = 0; k < 3; ++k) {
                arb_mul(t1.v, aq1.v, fc.eGk[k+1].v, PREC);
                arb_mul_2exp_si(t2.v, q2.v, 1); arb_mul(t2.v, t2.v, avm.v, PREC);
                arb_addmul(t1.v, t2.v, fc.eH0k[k].v, PREC); arb_addmul(s_ak.v, t1.v, t1.v, PREC);
            }
            arb_sqrt_nonneg(s_ak.v, s_ak.v, PREC);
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
            arb_addmul(scal.v, t1.v, fc.H0k_n.v, PREC); arb_add(scal.v, scal.v, err_a.v, PREC);

            bool boost_on = (bd != nullptr) && arb_is_positive(bd->a1_reg[rg].v);
            Arb u0m, u0sq_m, c_k0, c_k0sq, c_ktr, c_bk1, c_bk2, c_s5b;
            if (boost_on) {
                const Arb& a1_rg = bd->a1_reg[rg];
                const Arb& a2_rg = bd->a2_reg[rg];
                arb_set(u0m.v, rbi_v.v); arb_submul(u0m.v, rbj_v.v, vm.v, PREC);
                arb_set(u0sq_m.v, ri2_v.v); arb_submul(u0sq_m.v, rirj2_v.v, vm.v, PREC); arb_addmul(u0sq_m.v, rj2_v.v, vm2.v, PREC);
                Arb sb, sb2;
                arb_mul(sb.v, a1_rg.v, rbj_v.v, PREC); arb_mul(sb.v, sb.v, vr.v, PREC); arb_mul(sb.v, sb.v, bd->nK0.v, PREC);
                arb_mul(sb2.v, rirj2_v.v, vr.v, PREC); arb_mul(sb2.v, sb2.v, bd->nK0sq.v, PREC);
                arb_mul(t1.v, rj2_v.v, vr2.v, PREC); arb_addmul(sb2.v, t1.v, bd->nKdiff.v, PREC);
                arb_mul_2exp_si(t1.v, rj2_v.v, 1); arb_mul(t1.v, t1.v, vr.v, PREC); arb_mul(t1.v, t1.v, sig.v, PREC);
                arb_addmul(sb2.v, t1.v, bd->nK0k.v, PREC);
                arb_addmul(sb.v, a2_rg.v, sb2.v, PREC);
                arb_mul_2exp_si(t1.v, a2_rg.v, 1); arb_mul(t1.v, t1.v, rsum_v.v, PREC); arb_add(t1.v, t1.v, a1_rg.v, PREC);
                arb_addmul(sb.v, t1.v, du_v.v, PREC);
                arb_addmul(scal.v, lam_le2.v, sb.v, PREC);

                arb_mul(c_k0.v, lam_le2.v, a1_rg.v, P2); arb_mul(c_k0.v, c_k0.v, u0m.v, P2);
                arb_mul(c_k0sq.v, lam_le2.v, a2_rg.v, P2); arb_mul(c_k0sq.v, c_k0sq.v, u0sq_m.v, P2);
                arb_mul(c_ktr.v, lam_le2.v, a2_rg.v, P2); arb_mul(c_ktr.v, c_ktr.v, rj2_v.v, P2); arb_mul(c_ktr.v, c_ktr.v, hp_coeff.v, P2);
                arb_mul(c_bk1.v, lam_le2.v, rbj_v.v, P2); arb_mul(c_bk1.v, c_bk1.v, sig.v, P2); arb_mul(c_bk1.v, c_bk1.v, a1_rg.v, P2);
                arb_mul(c_bk2.v, lam_le2.v, rbj_v.v, P2); arb_mul(c_bk2.v, c_bk2.v, sig.v, P2);
                arb_mul_2exp_si(t1.v, a2_rg.v, 1); arb_mul(t1.v, t1.v, u0m.v, P2); arb_mul(c_bk2.v, c_bk2.v, t1.v, P2);
                arb_mul(c_s5b.v, lam_le2.v, a2_rg.v, P2); arb_mul(c_s5b.v, c_s5b.v, rj2_v.v, P2);
            }
            arb_upper_exact(scal.v, scal.v);

            Arb lam_s, q1vm, q2vm2, q2hp;
            arb_sub(lam_s.v, lam_le2.v, scal.v, P2);
            arb_mul(q1vm.v, q1.v, vm.v, P2); arb_mul(q2vm2.v, q2.v, vm2.v, P2); arb_mul(q2hp.v, q2.v, hp_coeff.v, P2);
            for (int i = 0; i < dim; ++i)
                for (int j = 0; j < dim; ++j) {
                    arb_mul(t1.v, q0.v, arb_mat_entry(bm.G0.m, i, j), P2);
                    arb_addmul(t1.v, q2.v, arb_mat_entry(bm.Wq.m, i, j), P2);
                    arb_addmul(t1.v, q1vm.v, arb_mat_entry(bm.Gk[0].m, i, j), P2);
                    arb_addmul(t1.v, q2vm2.v, arb_mat_entry(bm.H00.m, i, j), P2);
                    arb_addmul(t1.v, q2hp.v, arb_mat_entry(bm.Hperp.m, i, j), P2);
                    arb_neg(t1.v, t1.v);
                    if (bd != nullptr) {
                        arb_addmul(t1.v, lam_le2.v, arb_mat_entry(bd->Wbase.m, i, j), P2);
                        if (boost_on) {
                            arb_addmul(t1.v, c_k0.v, arb_mat_entry(bd->K[0].m, i, j), P2);
                            arb_addmul(t1.v, c_k0sq.v, arb_mat_entry(bd->K0sq.m, i, j), P2);
                            arb_addmul(t1.v, c_ktr.v, arb_mat_entry(bd->Ktr.m, i, j), P2);
                        }
                        if (i == j) arb_sub(t1.v, t1.v, scal.v, P2);
                    } else {
                        if (i == j) arb_add(t1.v, t1.v, lam_s.v, P2);
                    }
                    arb_set(arb_mat_entry(W_mat.m, i, j), t1.v);
                }
            if (!cong_pd_arb(W_mat.m, Va, inv_scale, P2)) return false;

            arb_mat_zero(S_sum.m);
            Arb q1s, q2vms2; arb_mul(q1s.v, q1.v, sig.v, P2);
            arb_mul_2exp_si(q2vms2.v, q2.v, 1); arb_mul(q2vms2.v, q2vms2.v, vm.v, P2); arb_mul(q2vms2.v, q2vms2.v, sig.v, P2);
            for (int k = 0; k < 3; ++k) {
                for (int i = 0; i < dim; ++i)
                    for (int j = 0; j < dim; ++j) {
                        arb_mul(t1.v, q1s.v, arb_mat_entry(bm.Gk[k+1].m, i, j), P2);
                        arb_addmul(t1.v, q2vms2.v, arb_mat_entry(bm.H0k[k].m, i, j), P2);
                        if (boost_on) {
                            arb_addmul(t1.v, c_bk1.v, arb_mat_entry(bd->K[k+1].m, i, j), P2);
                            arb_addmul(t1.v, c_bk2.v, arb_mat_entry(bd->K0k[k].m, i, j), P2);
                        }
                        arb_set(arb_mat_entry(Bk.m, i, j), t1.v);
                    }
                arb_mat_mul(VB.m, Va.m, Bk.m, P2); arb_mat_transpose(VBt.m, VB.m);
                arb_mat_mul(P.m, VBt.m, VB.m, P2); arb_mat_add(S_sum.m, S_sum.m, P.m, P2);
            }
            if (dim == 13) {
                Arb inv_t1, inv_t2;
                arb_set_si(t1.v, 100); arb_div_si(inv_t1.v, t1.v, TAU1_NUM[tau_i], P2);
                arb_div_si(inv_t2.v, t1.v, 100 - TAU1_NUM[tau_i], P2);
                arb_mul(t1.v, inv_scale.v, inv_t1.v, P2);
                arb_mat_scalar_mul_arb(S_sum.m, S_sum.m, t1.v, P2);
                arb_mat_zero(S_l2.m);
                for (int a = 0; a < 5; ++a) {
                    for (int i = 0; i < 13; ++i)
                        for (int j = 0; j < 13; ++j) {
                            arb_mul(t1.v, q2.v, arb_mat_entry(bm.S5[a].m, i, j), P2);
                            if (boost_on) arb_submul(t1.v, c_s5b.v, arb_mat_entry(bd->KS5[a].m, i, j), P2);
                            arb_set(arb_mat_entry(S5e.m, i, j), t1.v);
                        }
                    arb_mat_mul(VB.m, Va.m, S5e.m, P2); arb_mat_transpose(VBt.m, VB.m);
                    arb_mat_mul(P.m, VBt.m, VB.m, P2); arb_mat_add(S_l2.m, S_l2.m, P.m, P2);
                }
                Arb c_l2; arb_sqr(c_l2.v, sig2.v, P2);
                arb_mul_si(c_l2.v, c_l2.v, 2, P2); arb_div_si(c_l2.v, c_l2.v, 3, P2);
                arb_mul(c_l2.v, c_l2.v, inv_scale.v, P2); arb_mul(c_l2.v, c_l2.v, inv_t2.v, P2);
                arb_mat_scalar_mul_arb(S_l2.m, S_l2.m, c_l2.v, P2);
                arb_mat_add(S_sum.m, S_sum.m, S_l2.m, P2);
            } else {
                arb_mat_scalar_mul_arb(S_sum.m, S_sum.m, inv_scale.v, P2);
            }
            arb_mat_sub(S_mat.m, W_mat.m, S_sum.m, P2);
            if (!is_spd_arb(S_mat.m, P2)) return false;
        }
    }
    return true;
}

// Fast 6x6 Schur check for 4-staple c_2^{(4)} <= C2_4_TGT (with Patch A23-1!)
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
    // Patch A23-1: exact midpoint (u_lo + u_hi)/2
    arb_add(um.v, u_lo.v, u_hi.v, PREC); arb_mul_2exp_si(um.v, um.v, -1);
    arb_sub(du_box.v, u_hi.v, u_lo.v, PREC); arb_mul_2exp_si(du_box.v, du_box.v, -1); arb_upper_exact(du_box.v, du_box.v);
    c24_ax[0] += 4.0 * arb_mid_d(du_box.v);

    Arb nFk[4], nFperp(0), eFperp(0);
    for (int k = 0; k < 4; ++k) { fast_norm_ub(nFk[k].v, Fk[k].m, PDER); arb_add(nFk[k].v, nFk[k].v, eFk[k].v, PDER); }
    for (int k = 1; k < 4; ++k) { arb_addmul(nFperp.v, nFk[k].v, nFk[k].v, PDER); arb_addmul(eFperp.v, eFk[k].v, eFk[k].v, PDER); }
    arb_sqrt_nonneg(nFperp.v, nFperp.v, PDER); arb_upper_exact(nFperp.v, nFperp.v);
    arb_sqrt_nonneg(eFperp.v, eFperp.v, PDER); arb_upper_exact(eFperp.v, eFperp.v);

    Arb s3, one3, q2_tail;
    arb_set_si(s3.v, 3); arb_sqrt(s3.v, s3.v, PREC);
    arb_set_si(t1.v, 1); arb_div_si(one3.v, t1.v, 3, PREC);
    arb_mul(t1.v, s3.v, M9_dev_ub.v, PREC); arb_add(t1.v, t1.v, one3.v, PREC);
    arb_mul_si(t2.v, sc.c2_hi.v, 3, PREC); arb_mul(q2_tail.v, t2.v, t1.v, PREC);
    arb_add(q2_tail.v, q2_tail.v, sc.delta_c2_4_num.v, PREC); arb_upper_exact(q2_tail.v, q2_tail.v);

    struct V6 { Arb va, vb; int d; };
    std::vector<V6> st;
    for (int vi = 0; vi < 4; ++vi) {
        Arb va, vb; arb_set_si(va.v, -4+2*vi); arb_mul_2exp_si(va.v, va.v, -2);
        arb_set_si(vb.v, -4+2*(vi+1)); arb_mul_2exp_si(vb.v, vb.v, -2);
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
            arb_sqrt_nonneg(sig.v, t1.v, PREC); arb_upper_exact(sig.v, sig.v);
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
            if (cong_pd_arb(M0.m, Va, inv_sc, P2)) {
                arb_mat_zero(Ssum.m);
                Arb f4us; arb_mul_si(f4us.v, um.v, 4, P2); arb_mul(f4us.v, f4us.v, sig.v, P2);
                for (int k = 1; k < 4; ++k) {
                    arb_mat_zero(B6.m);
                    for (int r = 0; r < 3; ++r)
                        for (int c = 0; c < 3; ++c) {
                            arb_mul(t1.v, f4us.v, arb_mat_entry(Fk[k].m, r, c), P2);
                            arb_set(arb_mat_entry(B6.m, r, c+3), t1.v); arb_set(arb_mat_entry(B6.m, c+3, r), t1.v);
                        }
                    arb_mat_mul(VB.m, Va.m, B6.m, P2); arb_mat_transpose(VBt.m, VB.m);
                    arb_mat_mul(P6.m, VBt.m, VB.m, P2); arb_mat_add(Ssum.m, Ssum.m, P6.m, P2);
                }
                arb_mat_scalar_mul_arb(Ssum.m, Ssum.m, inv_sc.v, P2);
                arb_mat_sub(S6.m, M0.m, Ssum.m, P2);
                if (is_spd_arb(S6.m, P2)) pass_leaf = true;
            }
        }
        if (!pass_leaf) {
            if (cur.d >= 4) return false;
            st.push_back({vm, cur.vb, cur.d+1}); st.push_back({cur.va, vm, cur.d+1});
        }
    }
    return true;
}

struct BoxResult { bool ok; const char* why; bool has_ax; double ax[4]; int fail_j; double r1_m; };

static BoxResult verify_box_lin(const Arb& b0, const Arb& b1, const Arb& a0, const Arb& a1,
                                const Arb& be0, const Arb& be1, const Arb& g0, const Arb& g1,
                                const SliceConfig& cfg, const SliceConstants& sc) {
    BoxMoms bm;
    if (!box_moms_full(b0, b1, a0, a1, be0, be1, g0, g1, bm)) return {false, "Z", false, {}, -1, 0.0};
    if (!arb_strict_gt(bm.Z_iv.v, Arb("0.75").v)) return {false, "Z_min", false, {}, -1, 0.0};

    // 1. Exact full-K_b enclosure [r1_lo, r1_hi] of r_1 = |E_full[X]|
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
        arb_sqrt_nonneg(n2.v, n2.v, PDER); arb_mul(m1_p[p].v, bm.hs[p].v, n2.v, PDER);
        arb_upper_exact(m1_p[p].v, m1_p[p].v); arb_add(m1_err.v, m1_err.v, m1_p[p].v, PREC);
    }
    Arb r1_mid_s, r1_ub_sq, r1_ub_lin, r1_box_ub, r1_le2_lo;
    arb_sqrt_nonneg(r1_mid_s.v, r1_sq_m.v, PREC);
    arb_add(t1.v, r1_sq_m.v, r1_sq_err.v, PREC); arb_upper_exact(t1.v, t1.v);
    arb_sqrt_nonneg(r1_ub_sq.v, t1.v, PREC); arb_upper_exact(r1_ub_sq.v, r1_ub_sq.v);
    arb_add(r1_ub_lin.v, r1_mid_s.v, m1_err.v, PREC); arb_upper_exact(r1_ub_lin.v, r1_ub_lin.v);
    r1_box_ub = arb_lt(r1_ub_sq.v, r1_ub_lin.v) ? r1_ub_sq : r1_ub_lin;
    if (arb_gt(r1_box_ub.v, cfg.R_MAX.v)) {
        BoxResult br{false, "r1", true, {}, -1, arb_mid_d(r1_mid_s.v)}; for (int p = 0; p < 4; ++p) br.ax[p] = arb_mid_d(m1_p[p].v); return br;
    }
    arb_sub(r1_le2_lo.v, r1_mid_s.v, m1_err.v, PREC);
    arb_lower_exact(r1_le2_lo.v, r1_le2_lo.v);
    if (!arb_is_positive(r1_le2_lo.v)) arb_zero(r1_le2_lo.v);

    // Exact bin overlap on r_1^{<=2} in [r1_le2_lo, r1_box_ub] (shrinks to a point under bisection!)
    int i_lo = NB, i_hi = -1;
    for (int i = 0; i < NB; ++i) {
        if (!arb_strict_lt(r1_box_ub.v, cfg.RHO[i].v) && !arb_strict_gt(r1_le2_lo.v, cfg.RHO[i+1].v)) {
            if (i < i_lo) i_lo = i;
            if (i > i_hi) i_hi = i;
        }
    }
    if (i_lo > i_hi) { i_lo = 0; i_hi = NB - 1; }

    // 2. Density ceiling sup_rho < SUP_RHO_CAP
    Arb a_iv, be_iv, g_iv, ca, sa, cb, sb, cg, sg, s0, s1, s2v, Sn, sr;
    arb_set_interval(a_iv.v, a0.v, a1.v); arb_set_interval(be_iv.v, be0.v, be1.v); arb_set_interval(g_iv.v, g0.v, g1.v);
    arb_sin_cos(sa.v, ca.v, a_iv.v, PDER); arb_sin_cos(sb.v, cb.v, be_iv.v, PDER); arb_sin_cos(sg.v, cg.v, g_iv.v, PDER);
    arb_add(s0.v, ca.v, cb.v, PDER); arb_add_si(s0.v, s0.v, 1, PDER);
    arb_mul(t1.v, sb.v, cg.v, PDER); arb_add(s1.v, sa.v, t1.v, PDER); arb_mul(s2v.v, sb.v, sg.v, PDER);
    arb_sqr(t1.v, s0.v, PDER); arb_sqr(t2.v, s1.v, PDER); arb_add(Sn.v, t1.v, t2.v, PDER);
    arb_sqr(t1.v, s2v.v, PDER); arb_add(Sn.v, Sn.v, t1.v, PDER); arb_upper_exact(Sn.v, Sn.v, PDER);
    arb_sqrt_nonneg(Sn.v, Sn.v, PDER);
    arb_mul_si(t1.v, sc.c0_tan.v, 3, PDER); arb_addmul(t1.v, sc.c1_tan.v, Sn.v, PDER);
    arb_exp(t1.v, t1.v, PDER); arb_sub(t2.v, bm.Z_iv.v, sc.dZ_orth.v, PDER); arb_div(sr.v, t1.v, t2.v, PDER);
    if (!arb_strict_lt(sr.v, cfg.SUP_RHO_CAP.v)) return {false, "sup_rho", false, {}, -1, arb_mid_d(r1_mid_s.v)};

    // 3. Per-bin full-K_b LSIG_BIN[i] and LCOV_BIN[i] checks
    Arb lsig_req = cfg.LSIG_BIN[i_lo], lcov_req = cfg.LCOV_BIN[i_lo], mu2_req = cfg.MU2_BIN[i_lo];
    for (int i = i_lo + 1; i <= i_hi; ++i) {
        if (arb_gt(cfg.LSIG_BIN[i].v, lsig_req.v)) lsig_req = cfg.LSIG_BIN[i];
        if (arb_gt(cfg.LCOV_BIN[i].v, lcov_req.v)) lcov_req = cfg.LCOV_BIN[i];
        if (arb_lt(cfg.MU2_BIN[i].v, mu2_req.v)) mu2_req = cfg.MU2_BIN[i];
    }

    ArbMat Sig_m(4, 4), Cov_m(4, 4), dSig(4, 4); Arb Sig_err(0), fn; double sig_ax[4];
    for (int i = 0; i < 4; ++i)
        for (int j = 0; j < 4; ++j) {
            arb_set(arb_mat_entry(Sig_m.m, i, j), bm.mid[G.ab_xidx[G.ab_to_id[i][j]]].v);
            arb_mul(t1.v, m1_mid[i].v, m1_mid[j].v, PREC);
            arb_sub(arb_mat_entry(Cov_m.m, i, j), arb_mat_entry(Sig_m.m, i, j), t1.v, PREC);
        }
    for (int p = 0; p < 4; ++p) {
        for (int i = 0; i < 4; ++i) for (int j = 0; j < 4; ++j) arb_set(arb_mat_entry(dSig.m, i, j), bm.dm[p][G.ab_xidx[G.ab_to_id[i][j]]].v);
        op_norm_sym_ub(fn.v, dSig.m, PDER); arb_mul(t1.v, bm.hs[p].v, fn.v, PDER);
        sig_ax[p] = arb_mid_d(t1.v); arb_add(Sig_err.v, Sig_err.v, t1.v, PDER);
    }
    arb_add(t1.v, lsig_req.v, sc.delta_lam.v, PREC); arb_add(t1.v, t1.v, Sig_err.v, PREC);
    ArbMat Sig_chk = Sig_m;
    for (int i = 0; i < 4; ++i) arb_sub(arb_mat_entry(Sig_chk.m, i, i), arb_mat_entry(Sig_chk.m, i, i), t1.v, PREC);
    if (!is_spd_arb(Sig_chk.m, PREC)) {
        BoxResult br{false, "lsig_bin", true, {}, i_lo, arb_mid_d(r1_mid_s.v)};
        for (int p = 0; p < 4; ++p) br.ax[p] = sig_ax[p] + (i_lo < i_hi ? 0.5 * arb_mid_d(m1_p[p].v) : 0.0);
        return br;
    }
    // Cov_err <= Sig_err + 2 * r1_box_ub * m1_err (exact: ||m(x)m(x)^T - m(mid)m(mid)^T|| <= 2 * r1_box_ub * m1_err!)
    Arb Cov_err;
    arb_mul(t1.v, r1_box_ub.v, m1_err.v, PREC); arb_mul_2exp_si(t1.v, t1.v, 1);
    arb_add(Cov_err.v, Sig_err.v, t1.v, PREC); arb_upper_exact(Cov_err.v, Cov_err.v);
    arb_add(t1.v, lcov_req.v, sc.delta_cov.v, PREC); arb_add(t1.v, t1.v, Cov_err.v, PREC);
    ArbMat Cov_chk = Cov_m;
    for (int i = 0; i < 4; ++i) arb_sub(arb_mat_entry(Cov_chk.m, i, i), arb_mat_entry(Cov_chk.m, i, i), t1.v, PREC);
    if (!is_spd_arb(Cov_chk.m, PREC)) {
        BoxResult br{false, "lcov_bin", true, {}, i_lo, arb_mid_d(r1_mid_s.v)};
        for (int p = 0; p < 4; ++p) br.ax[p] = sig_ax[p] + arb_mid_d(m1_p[p].v);
        return br;
    }

    // 4. Per-bin full-K_b MU2_BIN[i] check
    ArbMat M2_m(3, 3), dM2(3, 3), M2T(3, 3), M2TM2(3, 3); Arb M2_err(0); double m2_ax[4];
    for (int i = 0; i < 9; ++i) eval_poly(arb_mat_entry(M2_m.m, i/3, i%3), G.R_idx[i], bm.mid, PREC);
    for (int p = 0; p < 4; ++p) {
        for (int i = 0; i < 9; ++i) eval_poly(arb_mat_entry(dM2.m, i/3, i%3), G.R_idx[i], bm.dm[p], PDER);
        fast_norm_ub(fn.v, dM2.m, PDER); arb_mul(t1.v, bm.hs[p].v, fn.v, PDER);
        m2_ax[p] = arb_mid_d(t1.v); arb_add(M2_err.v, M2_err.v, t1.v, PDER);
    }
    Arb c2_lim; arb_sub(c2_lim.v, mu2_req.v, sc.delta_c2.v, PREC); arb_sub(c2_lim.v, c2_lim.v, M2_err.v, PREC);
    if (!arb_is_positive(c2_lim.v)) {
        BoxResult br{false, "mu2_bin", true, {}, i_lo, arb_mid_d(r1_mid_s.v)};
        for (int p = 0; p < 4; ++p) br.ax[p] = m2_ax[p] + (i_lo < i_hi ? 0.5 * arb_mid_d(m1_p[p].v) : 0.0);
        return br;
    }
    arb_mat_transpose(M2T.m, M2_m.m); arb_mat_mul(M2TM2.m, M2T.m, M2_m.m, PREC); arb_sqr(t1.v, c2_lim.v, PREC);
    arb_mat_neg(M2TM2.m, M2TM2.m); for (int i = 0; i < 3; ++i) arb_add(arb_mat_entry(M2TM2.m, i, i), arb_mat_entry(M2TM2.m, i, i), t1.v, PREC);
    if (!is_spd_arb(M2TM2.m, PREC)) {
        BoxResult br{false, "mu2_bin", true, {}, i_lo, arb_mid_d(r1_mid_s.v)};
        for (int p = 0; p < 4; ++p) br.ax[p] = m2_ax[p] + (i_lo < i_hi ? 0.5 * arb_mid_d(m1_p[p].v) : 0.0);
        return br;
    }

    // 5. Global R9 check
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
    if (!is_spd_arb(R9_chk.m, PREC)) return {false, "R9", true, {m9_ax[0], m9_ax[1], m9_ax[2], m9_ax[3]}, -1, arb_mid_d(r1_mid_s.v)};

    // Householder orthogonal basis Qc aligning axis 0 with m1_c
    Arb m1_c[4], r1_mc(0), Qc[4][4];
    for (int a = 0; a < 4; ++a) { arb_set_arf(m1_c[a].v, arb_midref(m1_mid[a].v)); arb_addmul(r1_mc.v, m1_c[a].v, m1_c[a].v, PREC); }
    arb_sqrt_nonneg(r1_mc.v, r1_mc.v, PREC);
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

    // 6. Build 13x13 MIRACLE_13 blocks and check ALL 5 partner bins j = 0..4!
    Arb b_mid, b_iv, um, c2m, u_hi, uiv, c2iv;
    arb_add(b_mid.v, b0.v, b1.v, PREC); arb_mul_2exp_si(b_mid.v, b_mid.v, -1); arb_set_interval(b_iv.v, b0.v, b1.v);
    auto set_exp = [&](Arb& dst, int num, const Arb& bv, slong pr) {
        arb_set_si(t1.v, num); arb_mul_2exp_si(t2.v, bv.v, 1); arb_div(t1.v, t1.v, t2.v, pr); arb_exp(dst.v, t1.v, pr);
    };
    set_exp(um, -3, b_mid, PREC); set_exp(c2m, -8, b_mid, PREC); set_exp(u_hi, -3, b1, PREC);
    set_exp(uiv, -3, b_iv, PDER); set_exp(c2iv, -8, b_iv, PDER);

    Arb sc_m[13], sc_iv[13], dsc_iv[13], wc[13], w2(0), p_alpha(0);
    Arb s4um, s12c2m, s4uiv, s12c2iv, d0, d4, biv2;
    arb_mul_si(t1.v, um.v, 4, PREC); arb_sqrt_nonneg(s4um.v, t1.v, PREC);
    arb_mul_si(t1.v, c2m.v, 12, PREC); arb_sqrt_nonneg(s12c2m.v, t1.v, PREC);
    arb_mul_si(t1.v, uiv.v, 4, PDER); arb_sqrt_nonneg(s4uiv.v, t1.v, PDER);
    arb_mul_si(t1.v, c2iv.v, 12, PDER); arb_sqrt_nonneg(s12c2iv.v, t1.v, PDER);
    arb_sqr(biv2.v, b_iv.v, PDER);
    arb_mul_si(t1.v, s4uiv.v, 3, PDER); arb_mul_2exp_si(t2.v, biv2.v, 2); arb_div(d0.v, t1.v, t2.v, PDER);
    arb_mul_si(t1.v, s12c2iv.v, 2, PDER); arb_div(d4.v, t1.v, biv2.v, PDER);
    for (int i = 0; i < 4; ++i) { sc_m[i] = s4um; sc_iv[i] = s4uiv; dsc_iv[i] = d0; }
    for (int i = 4; i < 13; ++i) { sc_m[i] = s12c2m; sc_iv[i] = s12c2iv; dsc_iv[i] = d4; }
    for (int i = 0; i < 13; ++i) {
        eval_poly(t1.v, G.phi_idx[i], bm.mid, PREC); arb_mul(t1.v, sc_m[i].v, t1.v, PREC);
        arb_set_arf(wc[i].v, arb_midref(t1.v)); arb_addmul(w2.v, wc[i].v, wc[i].v, PREC);
    }
    if (!arb_strict_lt(w2.v, Arb("0.99").v)) return {false, "w2", false, {}, -1, arb_mid_d(r1_mid_s.v)};
    if (arb_mid_d(w2.v) > 1e-12) {
        arb_set_si(t1.v, 1); arb_sub(t1.v, t1.v, w2.v, PREC); arb_sqrt_nonneg(t1.v, t1.v, PREC);
        arb_inv(t1.v, t1.v, PREC); arb_sub_si(t1.v, t1.v, 1, PREC); arb_div(p_alpha.v, t1.v, w2.v, PREC);
    }

    // 6. Build UNWHITENED 13x13 blocks (p_alpha = 0!) + exact SO(4) BoostData (Q_t(u) - wc*wc^T)!
    Arb zero_a(0);
    Blocks blk13(13), der13[4];
    build_blocks_dim(bm.mid, sc_m, wc, zero_a, Qc, 13, false, nullptr, nullptr, blk13, P2);
    for (int p = 0; p < 4; ++p) {
        der13[p] = Blocks(13);
        build_blocks_dim(bm.dm[p], sc_iv, wc, zero_a, Qc, 13, true, p==0 ? dsc_iv : nullptr, p==0 ? bm.iv : nullptr, der13[p], PDER);
    }
    FastCache fc13; prep_fast_cache(13, blk13, der13, bm.hs, fc13);
    BoostData bd; build_boost_data(Qc, wc, sc, bd);

    Arb lam_c[NB][NB], kap_box[NB], dv_box[NB], delta_u[NB];
    bool use_quad_c[NB][NB];
    std::vector<VLeaf> lvs_c[NB][NB];
    for (int j = 0; j < NB; ++j) {
        arb_mul_si(kap_box[j].v, u_hi.v, 4, PREC); arb_mul(kap_box[j].v, kap_box[j].v, sc.r_full_hi[j].v, PREC);
        arb_upper_exact(kap_box[j].v, kap_box[j].v);
    }
    Arb two_a(2);
    bool any_boost = sc.has_reg_boost || arb_is_positive(sc.a1_reg[5].v);
    for (int bi = i_lo; bi <= i_hi; ++bi) {
        if (bi == 0 || !any_boost) {
            arb_zero(dv_box[bi].v); arb_zero(delta_u[bi].v);
        } else {
            Arb denom = arb_gt(sc.r_full_lo[bi].v, r1_mc.v) ? sc.r_full_lo[bi] : r1_mc;
            if (!arb_is_positive(denom.v)) {
                BoxResult br{false, "du_den", true, {}, bi, arb_mid_d(r1_mid_s.v)};
                for (int p = 0; p < 4; ++p) br.ax[p] = arb_mid_d(m1_p[p].v);
                return br;
            }
            arb_add(t1.v, m1_err.v, sc.delta_r.v, PREC); arb_mul_2exp_si(t1.v, t1.v, 1);
            arb_div(dv_box[bi].v, t1.v, denom.v, PREC); arb_upper_exact(dv_box[bi].v, dv_box[bi].v);
            if (arb_gt(dv_box[bi].v, two_a.v)) dv_box[bi] = two_a;
            arb_mul(delta_u[bi].v, cfg.R_BIN[bi].v, dv_box[bi].v, PREC); arb_upper_exact(delta_u[bi].v, delta_u[bi].v);
        }
        double rbi_f = arb_mid_d(cfg.R_BIN[bi].v);
        double du_f = arb_ub_d(delta_u[bi].v);
        for (int j = NB - 1; j >= 0; --j) {
            arb_div(lam_c[bi][j].v, cfg.G_C_TGT[bi][j].v, sc.dom_fac.v, PREC); arb_lower_exact(lam_c[bi][j].v, lam_c[bi][j].v);
            double rbj_f = arb_mid_d(cfg.R_BIN[j].v);
            int freg = (bi == 0 || j == 0 || !sc.has_reg_boost) ? 5 : -1;
            const Arb* dv_ptr = (freg < 0) ? &dv_box[bi] : nullptr;
            use_quad_c[bi][j] = false;
            bool ok_p1 = false;
            if (arb_is_positive(sc.beta2[j].v)) {
                if (fast_phase1(13, fc13, sc.aD_cov[j], kap_box[j], sc.beta2[j], lam_c[bi][j], 5, lvs_c[bi][j], &bd, rbi_f, rbj_f, du_f, freg, dv_ptr)) {
                    use_quad_c[bi][j] = true; ok_p1 = true;
                }
            }
            if (!ok_p1) {
                if (fast_phase1(13, fc13, sc.aD_lin[j], kap_box[j], zero_a, lam_c[bi][j], 5, lvs_c[bi][j], &bd, rbi_f, rbj_f, du_f, freg, dv_ptr)) {
                    use_quad_c[bi][j] = false; ok_p1 = true;
                }
            }
            if (!ok_p1) {
                BoxResult br{false, "G_C", true, {}, bi * 10 + j, arb_mid_d(r1_mid_s.v)};
                for (int p = 0; p < 4; ++p) br.ax[p] = fc13.eG0_p[p] + (i_lo < i_hi ? 0.35 * arb_mid_d(m1_p[p].v) : 0.25 * arb_mid_d(m1_p[p].v));
                return br;
            }
        }
    }

    // 7. Build SINGLE 4x4 Phi4 block at c_max_phi4 and check eta in {0, 0.10, 0.20}!
    Arb sc4[4], wc4[4], w2_4(0), p4(0), s_cm;
    arb_sqrt_nonneg(s_cm.v, sc.c_max_phi4.v, PREC);
    for (int a = 0; a < 4; ++a) {
        sc4[a] = s_cm; arb_mul(t1.v, s_cm.v, m1_c[a].v, PREC);
        arb_set_arf(wc4[a].v, arb_midref(t1.v)); arb_addmul(w2_4.v, wc4[a].v, wc4[a].v, PREC);
    }
    if (!arb_strict_lt(w2_4.v, Arb("0.99").v)) return {false, "w2_4", false, {}, -1, arb_mid_d(r1_mid_s.v)};
    if (arb_mid_d(w2_4.v) > 1e-12) {
        arb_set_si(t1.v, 1); arb_sub(t1.v, t1.v, w2_4.v, PREC); arb_sqrt_nonneg(t1.v, t1.v, PREC);
        arb_inv(t1.v, t1.v, PREC); arb_sub_si(t1.v, t1.v, 1, PREC); arb_div(p4.v, t1.v, w2_4.v, PREC);
    }
    Blocks blk4(4), der4[4];
    build_blocks_dim(bm.mid, sc4, wc4, p4, Qc, 4, false, nullptr, nullptr, blk4, PREC);
    for (int p = 0; p < 4; ++p) {
        der4[p] = Blocks(4);
        build_blocks_dim(bm.dm[p], sc4, wc4, p4, Qc, 4, true, nullptr, nullptr, der4[p], PDER);
    }
    FastCache fc4; prep_fast_cache(4, blk4, der4, bm.hs, fc4);

    Arb phi4_lam[3];
    for (int ei = 0; ei < 3; ++ei) {
        Arb tgt_e = cfg.PHI4_BIN[i_lo][ei];
        for (int i = i_lo + 1; i <= i_hi; ++i) if (arb_lt(cfg.PHI4_BIN[i][ei].v, tgt_e.v)) tgt_e = cfg.PHI4_BIN[i][ei];
        arb_mul(t1.v, tgt_e.v, sc.c_max_phi4.v, PREC);
        arb_div(phi4_lam[ei].v, t1.v, sc.dom_fac.v, PREC);
        arb_lower_exact(phi4_lam[ei].v, phi4_lam[ei].v);
    }
    if (!arb_strict_lt(fc4.G0_op.v, phi4_lam[0].v)) {
        BoxResult br{false, "phi4_0", true, {}, i_lo, arb_mid_d(r1_mid_s.v)};
        for (int p = 0; p < 4; ++p) br.ax[p] = fc4.eG0_p[p] + (i_lo < i_hi ? 0.3 * arb_mid_d(m1_p[p].v) : 0.0);
        return br;
    }
    Arb one_a(1), eta1("0.10"), eta2("0.20");
    std::vector<VLeaf> lvs_p1, lvs_p2;
    if (!fast_phase1(4, fc4, one_a, eta1, zero_a, phi4_lam[1], 5, lvs_p1)) {
        BoxResult br{false, "phi4_1", true, {}, i_lo, arb_mid_d(r1_mid_s.v)};
        for (int p = 0; p < 4; ++p) br.ax[p] = fc4.eG0_p[p] + (i_lo < i_hi ? 0.3 * arb_mid_d(m1_p[p].v) : 0.0);
        return br;
    }
    if (!fast_phase1(4, fc4, one_a, eta2, zero_a, phi4_lam[2], 5, lvs_p2)) {
        BoxResult br{false, "phi4_2", true, {}, i_lo, arb_mid_d(r1_mid_s.v)};
        for (int p = 0; p < 4; ++p) br.ax[p] = fc4.eG0_p[p] + (i_lo < i_hi ? 0.3 * arb_mid_d(m1_p[p].v) : 0.0);
        return br;
    }

    // 8. 4-staple c_2^{(4)} check (6x6 Schur + Patch A23-1)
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
        BoxResult br{false, "c2_4", true, {c24_ax[0], c24_ax[1], c24_ax[2], c24_ax[3]}, -1, arb_mid_d(r1_mid_s.v)};
        return br;
    }

    // 9. Rigorous 160-bit Arb Phase 2 verification for ALL boosted G_C[bi][j] and Phi4(0.10), Phi4(0.20)!
    for (int bi = i_lo; bi <= i_hi; ++bi) {
        for (int j = 0; j < NB; ++j) {
            const Arb& aD_u = use_quad_c[bi][j] ? sc.aD_cov[j] : sc.aD_lin[j];
            const Arb& b2_u = use_quad_c[bi][j] ? sc.beta2[j] : zero_a;
            int freg = (bi == 0 || j == 0 || !sc.has_reg_boost) ? 5 : -1;
            const Arb* dv_ptr = (freg < 0) ? &dv_box[bi] : nullptr;
            if (!fast_phase2(13, blk13, fc13, aD_u, kap_box[j], b2_u, lam_c[bi][j], lvs_c[bi][j], &bd, &cfg.R_BIN[bi], &cfg.R_BIN[j], &delta_u[bi], freg, dv_ptr)) {
                BoxResult br{false, "G_C_arb", true, {}, bi * 10 + j, arb_mid_d(r1_mid_s.v)};
                for (int p = 0; p < 4; ++p) br.ax[p] = fc13.eG0_p[p] + (i_lo < i_hi ? 0.35 * arb_mid_d(m1_p[p].v) : 0.25 * arb_mid_d(m1_p[p].v));
                return br;
            }
        }
    }
    if (!fast_phase2(4, blk4, fc4, one_a, eta1, zero_a, phi4_lam[1], lvs_p1)) {
        BoxResult br{false, "phi4_1_arb", true, {}, i_lo, arb_mid_d(r1_mid_s.v)}; for (int p = 0; p < 4; ++p) br.ax[p] = fc4.eG0_p[p]; return br;
    }
    if (!fast_phase2(4, blk4, fc4, one_a, eta2, zero_a, phi4_lam[2], lvs_p2)) {
        BoxResult br{false, "phi4_2_arb", true, {}, i_lo, arb_mid_d(r1_mid_s.v)}; for (int p = 0; p < 4; ++p) br.ax[p] = fc4.eG0_p[p]; return br;
    }
    return {true, "OK", false, {}, -1, arb_mid_d(r1_mid_s.v)};
}

static SliceConfig load_config(const char* path) {
    std::ifstream in(path);
    if (!in) { std::fprintf(stderr, "Cannot open config file: %s\n", path); std::exit(2); }
    std::map<std::string, std::string> kv;
    std::string key, val;
    while (in >> key) {
        if (key.empty() || key[0] == '#') { std::getline(in, val); continue; }
        std::getline(in, val);
        size_t p = val.find_first_not_of(" \t");
        kv[key] = (p == std::string::npos) ? "" : val.substr(p);
    }
    auto get_s = [&](const std::string& k) -> std::string {
        auto it = kv.find(k);
        if (it == kv.end()) { std::fprintf(stderr, "Missing config key: %s\n", k.c_str()); std::exit(2); }
        return it->second;
    };
    auto parse_vec = [&](const std::string& k, int n, Arb* dst) {
        std::istringstream iss(get_s(k));
        for (int i = 0; i < n; ++i) {
            std::string tok;
            if (!(iss >> tok)) { std::fprintf(stderr, "Short vector for key %s\n", k.c_str()); std::exit(2); }
            dst[i] = Arb(tok.c_str());
        }
    };
    SliceConfig cfg;
    cfg.b_lo_s = get_s("b_lo"); cfg.b_hi_s = get_s("b_hi");
    cfg.b_lo = Arb(cfg.b_lo_s.c_str()); cfg.b_hi = Arb(cfg.b_hi_s.c_str());
    cfg.R_MAX = Arb(get_s("r_max").c_str());
    parse_vec("rho", NB + 1, cfg.RHO);
    parse_vec("r_bin", NB, cfg.R_BIN);
    parse_vec("t_reg", 5, cfg.T_REG);
    cfg.T_ZERO = Arb(get_s("t_zero").c_str());
    parse_vec("mu2_bin", NB, cfg.MU2_BIN);
    parse_vec("lsig_bin", NB, cfg.LSIG_BIN);
    parse_vec("lcov_bin", NB, cfg.LCOV_BIN);
    for (int i = 0; i < NB; ++i) {
        parse_vec("phi4_bin_" + std::to_string(i), 3, cfg.PHI4_BIN[i]);
        parse_vec("g_c_tgt_" + std::to_string(i), NB, cfg.G_C_TGT[i]);
    }
    cfg.R9_TGT = Arb(get_s("R9").c_str());
    cfg.C2_4_TGT = Arb(get_s("c2_4").c_str());
    cfg.SUP_RHO_CAP = Arb(get_s("sup_rho").c_str());
    cfg.C1_TAN = Arb(get_s("c1_tan").c_str());
    cfg.N0 = std::atoi(get_s("N0").c_str());
    cfg.Ng = std::atoi(get_s("Ng").c_str());
    cfg.n_threads = std::atoi(get_s("n_threads").c_str());
    // Sanity check rho[0] == 0 and rho[NB] == R_MAX (exact assignment from R_MAX after string check)
    if (!arb_is_zero(cfg.RHO[0].v) || !arb_overlaps(cfg.RHO[NB].v, cfg.R_MAX.v)) {
        std::fprintf(stderr, "Config rho endpoints must be 0 and r_max\n"); std::exit(2);
    }
    cfg.RHO[NB] = cfg.R_MAX;
    for (int i = 0; i < NB; ++i) {
        if (!arb_strict_lt(cfg.RHO[i].v, cfg.RHO[i+1].v)) {
            std::fprintf(stderr, "Config rho must be strictly increasing\n"); std::exit(2);
        }
    }
    return cfg;
}

static Arb interp_phi4_arb(const SliceConfig& cfg, int bin_i, const Arb& eta) {
    // Rigorous 160-bit Arb piecewise-linear convex upper interpolation on [0, 0.10] and [0.10, 0.20]
    Arb e1("0.10"), e2("0.20"), t, one(1), omt, out;
    if (!arb_is_nonnegative(eta.v) || arb_gt(eta.v, e2.v)) {
        std::fprintf(stderr, "Phi4 eta out of [0, 0.20]: %.6f\n", arb_ub_d(eta.v));
        std::exit(3);
    }
    if (arb_le(eta.v, e1.v)) {
        arb_div(t.v, eta.v, e1.v, PREC);
        arb_sub(omt.v, one.v, t.v, PREC);
        arb_mul(out.v, omt.v, cfg.PHI4_BIN[bin_i][0].v, PREC);
        arb_addmul(out.v, t.v, cfg.PHI4_BIN[bin_i][1].v, PREC);
    } else {
        arb_sub(t.v, eta.v, e1.v, PREC); arb_div(t.v, t.v, e1.v, PREC);
        arb_sub(omt.v, one.v, t.v, PREC);
        arb_mul(out.v, omt.v, cfg.PHI4_BIN[bin_i][1].v, PREC);
        arb_addmul(out.v, t.v, cfg.PHI4_BIN[bin_i][2].v, PREC);
    }
    arb_upper_exact(out.v, out.v);
    return out;
}

int main(int argc, char** argv) {
    if (argc < 2) {
        std::fprintf(stderr, "Usage: %s slice_config.txt\n", argv[0]);
        return 1;
    }
    G.init();
    SliceConfig cfg = load_config(argv[1]);
    SliceConstants sc = compute_slice_constants(cfg);

    if (argc >= 3 && std::strcmp(argv[2], "--probe") == 0) {
        std::fprintf(stderr, "PROBE b=[%s,%s] delta_r=%.6f delta_lam=%.6f delta_cov=%.6f delta_c2=%.6f dom_fac=%.6f Q4=%.6f\n",
            cfg.b_lo_s.c_str(), cfg.b_hi_s.c_str(), arb_ub_d(sc.delta_r.v), arb_ub_d(sc.delta_lam.v),
            arb_ub_d(sc.delta_cov.v), arb_ub_d(sc.delta_c2.v), arb_ub_d(sc.dom_fac.v), arb_ub_d(sc.Q4_ub.v));
        for (int j = 0; j < NB; ++j)
            std::fprintf(stderr, "  bin %d: r_full=[%.5f,%.5f] aD_lin=%.5f aD_cov=%.5f beta2=%.5f kap=%.5f inf_ZC=%.5f\n",
                j, arb_lb_d(sc.r_full_lo[j].v), arb_ub_d(sc.r_full_hi[j].v), arb_lb_d(sc.aD_lin[j].v),
                arb_lb_d(sc.aD_cov[j].v), arb_lb_d(sc.beta2[j].v), arb_ub_d(sc.kap_C[j].v), arb_lb_d(sc.inf_ZC[j].v));
        Arb pi_a; arb_const_pi(pi_a.v, PREC);
        double max_gc[NB][NB] = {};
        double max_p4[NB][3] = {};
        double max_mu2[NB] = {}, min_lsig[NB], min_lcov[NB];
        for (int i = 0; i < NB; ++i) { min_lsig[i] = 1.0; min_lcov[i] = 1.0; }
        double max_r1 = 0.0;
        Arb zero_a(0), one_a(1), eta1("0.10"), eta2("0.20");
        int NA = 8, NG = 4;
        for (int ia = 0; ia <= NA; ++ia)
            for (int ib = ia; ib <= NA; ++ib)
                for (int ig = 0; ig <= NG; ++ig) {
                    Arb a, be, ga, eps("1e-7"), b0, b1, a0, a1, be0, be1, g0, g1;
                    arb_mul_si(a.v, pi_a.v, ia, PREC); arb_div_si(a.v, a.v, NA, PREC);
                    arb_mul_si(be.v, pi_a.v, ib, PREC); arb_div_si(be.v, be.v, NA, PREC);
                    arb_mul_si(ga.v, pi_a.v, ig, PREC); arb_div_si(ga.v, ga.v, NG, PREC);
                    b0 = cfg.b_hi; b1 = cfg.b_hi;
                    a0 = a; a1 = a; be0 = be; be1 = be; g0 = ga; g1 = ga;
                    BoxMoms bm;
                    if (!box_moms_full(b0, b1, a0, a1, be0, be1, g0, g1, bm)) continue;
                    Arb m1[4], rsq(0), r1s, t1, t2;
                    for (int k = 0; k < 4; ++k) { m1[k] = bm.mid[G.x_idxs[k]]; arb_addmul(rsq.v, m1[k].v, m1[k].v, PREC); }
                    arb_sqrt_nonneg(r1s.v, rsq.v, PREC);
                    double r1 = arb_mid_d(r1s.v);
                    if (r1 > max_r1) max_r1 = r1;
                    int bi = NB - 1;
                    for (int k = 0; k < NB; ++k) if (r1 <= arb_mid_d(cfg.RHO[k+1].v) + 1e-9) { bi = k; break; }
                    // mu2, lsig, lcov
                    double Sig[16], Cov[16], M2[9], M2T2[9];
                    for (int r = 0; r < 4; ++r) for (int c = 0; c < 4; ++c) {
                        Sig[r*4+c] = arb_mid_d(bm.mid[G.ab_xidx[G.ab_to_id[r][c]]].v);
                        Cov[r*4+c] = Sig[r*4+c] - arb_mid_d(m1[r].v)*arb_mid_d(m1[c].v);
                    }
                    double ls = min_eig_sym_d(Sig, 4) - arb_ub_d(sc.delta_lam.v);
                    double lc = min_eig_sym_d(Cov, 4) - arb_ub_d(sc.delta_cov.v);
                    if (ls < min_lsig[bi]) min_lsig[bi] = ls;
                    if (lc < min_lcov[bi]) min_lcov[bi] = lc;
                    for (int k = 0; k < 9; ++k) { eval_poly(t1.v, G.R_idx[k], bm.mid, PREC); M2[k] = arb_mid_d(t1.v); }
                    for (int r = 0; r < 3; ++r) for (int c = 0; c < 3; ++c) {
                        double s = 0; for (int m = 0; m < 3; ++m) s += M2[m*3+r]*M2[m*3+c]; M2T2[r*3+c] = s;
                    }
                    double m2 = std::sqrt(std::max(0.0, max_abs_eig_sym_d(M2T2, 3))) + arb_ub_d(sc.delta_c2.v);
                    if (m2 > max_mu2[bi]) max_mu2[bi] = m2;

                    Arb Qc[4][4];
                    if (r1 > 1e-6) {
                        Arb uh[4], un2(0);
                        for (int k = 0; k < 4; ++k) arb_div(uh[k].v, m1[k].v, r1s.v, PREC);
                        arb_sub_si(uh[0].v, uh[0].v, 1, PREC);
                        for (int k = 0; k < 4; ++k) arb_addmul(un2.v, uh[k].v, uh[k].v, PREC);
                        if (arb_mid_d(un2.v) > 1e-12) {
                            for (int r = 0; r < 4; ++r) for (int c = 0; c < 4; ++c) {
                                arb_mul(t1.v, uh[r].v, uh[c].v, PREC); arb_mul_2exp_si(t1.v, t1.v, 1);
                                arb_div(t1.v, t1.v, un2.v, PREC); arb_neg(Qc[r][c].v, t1.v);
                                if (r == c) arb_add_si(Qc[r][c].v, Qc[r][c].v, 1, PREC);
                            }
                        } else for (int r = 0; r < 4; ++r) for (int c = 0; c < 4; ++c) Qc[r][c] = Arb(r == c ? 1 : 0);
                    } else for (int r = 0; r < 4; ++r) for (int c = 0; c < 4; ++c) Qc[r][c] = Arb(r == c ? 1 : 0);

                    Arb sc_m[13], wc[13], w2(0), p_alpha(0), s4u, s12c2;
                    arb_mul_si(t1.v, sc.u_hi.v, 4, PREC); arb_sqrt_nonneg(s4u.v, t1.v, PREC);
                    arb_mul_si(t1.v, sc.c2_hi.v, 12, PREC); arb_sqrt_nonneg(s12c2.v, t1.v, PREC);
                    for (int k = 0; k < 4; ++k) sc_m[k] = s4u;
                    for (int k = 4; k < 13; ++k) sc_m[k] = s12c2;
                    for (int k = 0; k < 13; ++k) {
                        eval_poly(t1.v, G.phi_idx[k], bm.mid, PREC); arb_mul(wc[k].v, sc_m[k].v, t1.v, PREC);
                        arb_addmul(w2.v, wc[k].v, wc[k].v, PREC);
                    }
                    if (arb_mid_d(w2.v) > 1e-12) {
                        arb_set_si(t1.v, 1); arb_sub(t1.v, t1.v, w2.v, PREC); arb_sqrt_nonneg(t1.v, t1.v, PREC);
                        arb_inv(t1.v, t1.v, PREC); arb_sub_si(t1.v, t1.v, 1, PREC); arb_div(p_alpha.v, t1.v, w2.v, PREC);
                    }
                    Blocks blk13(13), der13[4];
                    build_blocks_dim(bm.mid, sc_m, wc, zero_a, Qc, 13, false, nullptr, nullptr, blk13, PREC);
                    for (int p = 0; p < 4; ++p) { der13[p] = Blocks(13); arb_mat_zero(der13[p].G0.m); }
                    FastCache fc13; prep_fast_cache(13, blk13, der13, bm.hs, fc13);
                    BoostData bd; build_boost_data(Qc, wc, sc, bd);
                    std::vector<VLeaf> lvs;
                    double df = arb_ub_d(sc.dom_fac.v);
                    double rbi_f = arb_mid_d(cfg.R_BIN[bi].v);
                    for (int j = 0; j < NB; ++j) {
                        double rbj_f = arb_mid_d(cfg.R_BIN[j].v);
                        int freg = (bi == 0 || j == 0 || !sc.has_reg_boost) ? 5 : -1;
                        const Arb* dv_ptr = (freg < 0) ? &zero_a : nullptr;
                        double lo = 0.16, hi = 0.25;
                        for (int it = 0; it < 16; ++it) {
                            double mid = 0.5*(lo + hi); Arb lm(mid / df);
                            bool ok = (arb_is_positive(sc.beta2[j].v) && fast_phase1(13, fc13, sc.aD_cov[j], sc.kap_C[j], sc.beta2[j], lm, 5, lvs, &bd, rbi_f, rbj_f, 0.0, freg, dv_ptr))
                                   || fast_phase1(13, fc13, sc.aD_lin[j], sc.kap_C[j], zero_a, lm, 5, lvs, &bd, rbi_f, rbj_f, 0.0, freg, dv_ptr);
                            if (ok) hi = mid; else lo = mid;
                        }
                        if (hi > max_gc[bi][j]) max_gc[bi][j] = hi;
                    }
                    Arb sc4[4], wc4[4], w2_4(0), p4(0), s_cm;
                    arb_sqrt_nonneg(s_cm.v, sc.c_max_phi4.v, PREC);
                    for (int k = 0; k < 4; ++k) { sc4[k] = s_cm; arb_mul(wc4[k].v, s_cm.v, m1[k].v, PREC); arb_addmul(w2_4.v, wc4[k].v, wc4[k].v, PREC); }
                    if (arb_mid_d(w2_4.v) > 1e-12) {
                        arb_set_si(t1.v, 1); arb_sub(t1.v, t1.v, w2_4.v, PREC); arb_sqrt_nonneg(t1.v, t1.v, PREC);
                        arb_inv(t1.v, t1.v, PREC); arb_sub_si(t1.v, t1.v, 1, PREC); arb_div(p4.v, t1.v, w2_4.v, PREC);
                    }
                    Blocks blk4(4), der4[4];
                    build_blocks_dim(bm.mid, sc4, wc4, p4, Qc, 4, false, nullptr, nullptr, blk4, PREC);
                    for (int p = 0; p < 4; ++p) { der4[p] = Blocks(4); }
                    FastCache fc4; prep_fast_cache(4, blk4, der4, bm.hs, fc4);
                    double cmax_d = arb_ub_d(sc.c_max_phi4.v);
                    double v0 = arb_ub_d(fc4.G0_op.v) * df / cmax_d;
                    if (v0 > max_p4[bi][0]) max_p4[bi][0] = v0;
                    for (int ei = 1; ei <= 2; ++ei) {
                        double lo = 0.20, hi = 0.30;
                        const Arb& et = (ei == 1) ? eta1 : eta2;
                        for (int it = 0; it < 14; ++it) {
                            double mid = 0.5*(lo + hi); Arb lm(mid * cmax_d / df);
                            if (fast_phase1(4, fc4, one_a, et, zero_a, lm, 5, lvs)) hi = mid; else lo = mid;
                        }
                        if (hi > max_p4[bi][ei]) max_p4[bi][ei] = hi;
                    }
                }
        std::fprintf(stderr, "PROBE RESULTS (max_r1=%.5f, t_reg=[%.2f %.2f %.2f %.2f %.2f], t_zero=%.2f):\n",
            max_r1, arb_mid_d(cfg.T_REG[0].v), arb_mid_d(cfg.T_REG[1].v), arb_mid_d(cfg.T_REG[2].v),
            arb_mid_d(cfg.T_REG[3].v), arb_mid_d(cfg.T_REG[4].v), arb_mid_d(cfg.T_ZERO.v));
        std::fprintf(stderr, "  mu2_bin  :"); for (int i = 0; i < NB; ++i) std::fprintf(stderr, " %.5f", max_mu2[i]); std::fprintf(stderr, "\n");
        std::fprintf(stderr, "  lsig_bin :"); for (int i = 0; i < NB; ++i) std::fprintf(stderr, " %.5f", min_lsig[i]); std::fprintf(stderr, "\n");
        std::fprintf(stderr, "  lcov_bin :"); for (int i = 0; i < NB; ++i) std::fprintf(stderr, " %.5f", min_lcov[i]); std::fprintf(stderr, "\n");
        for (int i = 0; i < NB; ++i)
            std::fprintf(stderr, "  phi4_bin_%d: %.5f %.5f %.5f\n", i, max_p4[i][0], max_p4[i][1], max_p4[i][2]);
        for (int i = 0; i < NB; ++i) {
            std::fprintf(stderr, "  g_c_tgt_%d :", i);
            for (int j = 0; j < NB; ++j) std::fprintf(stderr, " %.5f", max_gc[i][j]);
            std::fprintf(stderr, "\n");
        }
        std::fprintf(stderr, "  sym_C_est (with c3 tail):\n");
        double c3_t = arb_ub_d(cfg.SUP_RHO_CAP.v) * arb_ub_d(sc.c3_hi.v);
        double mx_sym = 0.0;
        for (int i = 0; i < NB; ++i) {
            std::fprintf(stderr, "    row %d:", i);
            for (int j = 0; j < NB; ++j) {
                double cs = std::sqrt(max_gc[i][j] * max_gc[j][i]) + c3_t / std::sqrt(arb_lb_d(sc.inf_ZC[i].v) * arb_lb_d(sc.inf_ZC[j].v));
                if (cs > mx_sym) mx_sym = cs;
                std::fprintf(stderr, " %.5f", cs);
            }
            std::fprintf(stderr, "\n");
        }
        std::fprintf(stderr, "  >>> MAX SYM C_est = %.5f\n", mx_sym);
        return 0;
    }

    std::vector<std::array<int, 3>> tasks;
    for (int i = 0; i < cfg.N0; ++i)
        for (int j = i; j < cfg.N0; ++j)
            for (int k = 0; k < cfg.Ng; ++k) tasks.push_back({i, j, k});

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
            stack.push_back({cfg.b_lo, cfg.b_hi, div_pi(i, cfg.N0), div_pi(i+1, cfg.N0),
                             div_pi(j, cfg.N0), div_pi(j+1, cfg.N0), div_pi(k, cfg.Ng), div_pi(k+1, cfg.Ng), 0});
            int64_t passed = 0, splits = 0; int max_d = 0;
            while (!stack.empty() && !failed.load(std::memory_order_relaxed)) {
                Node cur = stack.back(); stack.pop_back();
                BoxResult br = verify_box_lin(cur.b0, cur.b1, cur.a0, cur.a1, cur.be0, cur.be1, cur.g0, cur.g1, cfg, sc);
                if (br.ok) { ++passed; if (cur.d > max_d) max_d = cur.d; }
                else {
                    ++splits;
                    loc_why[br.why] += 1;
                    if (splits % 2000 == 0) {
                        double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
                        std::lock_guard<std::mutex> lk(mtx);
                        std::fprintf(stderr, "  [%.1fs] task(%d,%d,%d) splits=%lld d=%d why=%s fj=%d r1=%.5f b=%.4f a=%.3f be=%.3f g=%.3f\n",
                            el, i, j, k, (long long)splits, cur.d, br.why, br.fail_j, br.r1_m,
                            arb_mid_d(cur.b1.v), arb_mid_d(cur.a0.v), arb_mid_d(cur.be0.v), arb_mid_d(cur.g0.v));
                        std::fflush(stderr);
                    }
                    if (cur.d >= 24 || splits > 40000) {
                        failed.store(true);
                        std::lock_guard<std::mutex> lk(mtx);
                        if (fail_msg.empty()) {
                            std::ostringstream oss;
                            oss << "FAIL box(" << i << "," << j << "," << k << ") d=" << cur.d << " splits=" << splits
                                << " why=" << br.why << " fj=" << br.fail_j << " r1=" << br.r1_m
                                << " b=" << arb_mid_d(cur.b1.v) << " a=" << arb_mid_d(cur.a0.v)
                                << " be=" << arb_mid_d(cur.be0.v) << " g=" << arb_mid_d(cur.g0.v);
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
            if (splits > 200 || (tid % 15 == 0)) {
                double el = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
                std::lock_guard<std::mutex> lk(mtx);
                std::fprintf(stderr, "[%.1fs] task %zu/%zu (%d,%d,%d) passed=%lld splits=%lld max_d=%d\n",
                    el, tid + 1, tasks.size(), i, j, k, (long long)passed, (long long)splits, max_d);
                std::fflush(stderr);
            }
        }
        std::lock_guard<std::mutex> lk(mtx);
        for (const auto& kv : loc_why) global_why[kv.first] += kv.second;
    };

    std::vector<std::thread> ths;
    for (int t = 0; t < cfg.n_threads; ++t) ths.emplace_back(worker);
    for (auto& th : ths) th.join();

    double elapsed = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();

    // Compute exact 160-bit pure-arf integer-millionths C_sym[i][j], T_sym[i][j][k], R_sym[i][j][k][l]!
    int64_t C_sym_m[NB][NB];
    int64_t T_sym_m[NB][NB][NB];
    int64_t R_sym_m[NB][NB][NB][NB];
    int64_t C_glob_m = 0, T_glob_m = 0, R_glob_m = 0;
    Arb t1, t2, t3;

    for (int i = 0; i < NB; ++i)
        for (int j = 0; j < NB; ++j) {
            // C_sym[i][j] = sqrt(G_C[i][j] * G_C[j][i]) + sup_rho * c3_hi / sqrt(inf_ZC[i] * inf_ZC[j])
            arb_mul(t1.v, cfg.G_C_TGT[i][j].v, cfg.G_C_TGT[j][i].v, PREC);
            arb_sqrt_nonneg(t1.v, t1.v, PREC);
            arb_mul(t2.v, sc.inf_ZC[i].v, sc.inf_ZC[j].v, PREC);
            arb_sqrt_nonneg(t2.v, t2.v, PREC);
            arb_mul(t3.v, cfg.SUP_RHO_CAP.v, sc.c3_hi.v, PREC);
            arb_div(t3.v, t3.v, t2.v, PREC);
            arb_add(t1.v, t1.v, t3.v, PREC);
            C_sym_m[i][j] = arb_ceil_millionths(t1.v);
            if (C_sym_m[i][j] > C_glob_m) C_glob_m = C_sym_m[i][j];
        }

    for (int i = 0; i < NB; ++i)
        for (int j = 0; j < NB; ++j)
            for (int k = 0; k < NB; ++k) {
                Arb c_eff, aDi, aDj, inf_i, inf_j, eta_i, eta_j, g_ij, g_ji, dT;
                arb_mul_si(c_eff.v, sc.u_hi.v, 4, PREC); arb_mul(c_eff.v, c_eff.v, sc.r_full_hi[k].v, PREC); arb_upper_exact(c_eff.v, c_eff.v);
                // aDi = 1 - 9*c2_hi*MU2[j]*MU2[k] - tail_AD_T
                arb_mul_si(t1.v, sc.c2_hi.v, 9, PREC); arb_mul(t1.v, t1.v, cfg.MU2_BIN[j].v, PREC); arb_mul(t1.v, t1.v, cfg.MU2_BIN[k].v, PREC);
                arb_add(t1.v, t1.v, sc.tail_AD_T.v, PREC); arb_set_si(aDi.v, 1); arb_sub(aDi.v, aDi.v, t1.v, PREC); arb_lower_exact(aDi.v, aDi.v);
                arb_mul_si(t1.v, sc.c2_hi.v, 9, PREC); arb_mul(t1.v, t1.v, cfg.MU2_BIN[i].v, PREC); arb_mul(t1.v, t1.v, cfg.MU2_BIN[k].v, PREC);
                arb_add(t1.v, t1.v, sc.tail_AD_T.v, PREC); arb_set_si(aDj.v, 1); arb_sub(aDj.v, aDj.v, t1.v, PREC); arb_lower_exact(aDj.v, aDj.v);

                arb_mul(t1.v, c_eff.v, sc.r_full_hi[j].v, PREC); arb_sub(inf_i.v, aDi.v, t1.v, PREC); arb_lower_exact(inf_i.v, inf_i.v);
                arb_div(eta_i.v, t1.v, aDi.v, PREC); arb_upper_exact(eta_i.v, eta_i.v);
                arb_mul(t2.v, c_eff.v, sc.r_full_hi[i].v, PREC); arb_sub(inf_j.v, aDj.v, t2.v, PREC); arb_lower_exact(inf_j.v, inf_j.v);
                arb_div(eta_j.v, t2.v, aDj.v, PREC); arb_upper_exact(eta_j.v, eta_j.v);
                if (!arb_is_positive(inf_i.v) || !arb_is_positive(inf_j.v)) { std::fprintf(stderr, "inf_T <= 0\n"); std::exit(3); }

                Arb ph_i = interp_phi4_arb(cfg, i, eta_i);
                Arb ph_j = interp_phi4_arb(cfg, j, eta_j);
                arb_div(g_ij.v, c_eff.v, aDi.v, PREC); arb_mul(g_ij.v, g_ij.v, ph_i.v, PREC);
                arb_div(g_ji.v, c_eff.v, aDj.v, PREC); arb_mul(g_ji.v, g_ji.v, ph_j.v, PREC);
                arb_mul(t1.v, g_ij.v, g_ji.v, PREC); arb_sqrt_nonneg(t1.v, t1.v, PREC);

                arb_mul_si(t2.v, sc.c2_hi.v, 3, PREC); arb_mul(t2.v, t2.v, cfg.MU2_BIN[k].v, PREC); arb_mul(t2.v, t2.v, cfg.R9_TGT.v, PREC);
                arb_addmul(t2.v, cfg.SUP_RHO_CAP.v, sc.mxT.v, PREC);
                arb_mul(t3.v, inf_i.v, inf_j.v, PREC); arb_sqrt_nonneg(t3.v, t3.v, PREC);
                arb_div(dT.v, t2.v, t3.v, PREC);
                arb_add(t1.v, t1.v, dT.v, PREC);
                T_sym_m[i][j][k] = arb_ceil_millionths(t1.v);
                if (T_sym_m[i][j][k] > T_glob_m) T_glob_m = T_sym_m[i][j][k];
            }

    for (int i = 0; i < NB; ++i)
        for (int j = 0; j < NB; ++j)
            for (int k = 0; k < NB; ++k)
                for (int l = 0; l < NB; ++l) {
                    Arb c_eff, aDi, aDj, inf_i, inf_j, eta_i, eta_j, g_ij, g_ji, dR;
                    arb_mul_si(c_eff.v, sc.u_hi.v, 4, PREC); arb_mul(c_eff.v, c_eff.v, sc.r_full_hi[k].v, PREC);
                    arb_mul(c_eff.v, c_eff.v, sc.r_full_hi[l].v, PREC); arb_upper_exact(c_eff.v, c_eff.v);
                    arb_mul_si(t1.v, sc.c2_hi.v, 9, PREC); arb_mul(t1.v, t1.v, cfg.MU2_BIN[j].v, PREC);
                    arb_mul(t1.v, t1.v, cfg.MU2_BIN[k].v, PREC); arb_mul(t1.v, t1.v, cfg.MU2_BIN[l].v, PREC);
                    arb_add(t1.v, t1.v, sc.tail_AD_R.v, PREC); arb_set_si(aDi.v, 1); arb_sub(aDi.v, aDi.v, t1.v, PREC); arb_lower_exact(aDi.v, aDi.v);

                    arb_mul_si(t1.v, sc.c2_hi.v, 9, PREC); arb_mul(t1.v, t1.v, cfg.MU2_BIN[i].v, PREC);
                    arb_mul(t1.v, t1.v, cfg.MU2_BIN[k].v, PREC); arb_mul(t1.v, t1.v, cfg.MU2_BIN[l].v, PREC);
                    arb_add(t1.v, t1.v, sc.tail_AD_R.v, PREC); arb_set_si(aDj.v, 1); arb_sub(aDj.v, aDj.v, t1.v, PREC); arb_lower_exact(aDj.v, aDj.v);

                    arb_mul(t1.v, c_eff.v, sc.r_full_hi[j].v, PREC); arb_sub(inf_i.v, aDi.v, t1.v, PREC); arb_lower_exact(inf_i.v, inf_i.v);
                    arb_div(eta_i.v, t1.v, aDi.v, PREC); arb_upper_exact(eta_i.v, eta_i.v);
                    arb_mul(t2.v, c_eff.v, sc.r_full_hi[i].v, PREC); arb_sub(inf_j.v, aDj.v, t2.v, PREC); arb_lower_exact(inf_j.v, inf_j.v);
                    arb_div(eta_j.v, t2.v, aDj.v, PREC); arb_upper_exact(eta_j.v, eta_j.v);
                    if (!arb_is_positive(inf_i.v) || !arb_is_positive(inf_j.v)) { std::fprintf(stderr, "inf_R <= 0\n"); std::exit(3); }

                    Arb ph_i = interp_phi4_arb(cfg, i, eta_i);
                    Arb ph_j = interp_phi4_arb(cfg, j, eta_j);
                    arb_div(g_ij.v, c_eff.v, aDi.v, PREC); arb_mul(g_ij.v, g_ij.v, ph_i.v, PREC);
                    arb_div(g_ji.v, c_eff.v, aDj.v, PREC); arb_mul(g_ji.v, g_ji.v, ph_j.v, PREC);
                    arb_mul(t1.v, g_ij.v, g_ji.v, PREC); arb_sqrt_nonneg(t1.v, t1.v, PREC);

                    arb_mul_si(t2.v, sc.c2_hi.v, 3, PREC); arb_mul(t2.v, t2.v, cfg.MU2_BIN[k].v, PREC);
                    arb_mul(t2.v, t2.v, cfg.MU2_BIN[l].v, PREC); arb_mul(t2.v, t2.v, cfg.R9_TGT.v, PREC);
                    arb_addmul(t2.v, cfg.SUP_RHO_CAP.v, sc.mxR.v, PREC);
                    arb_mul(t3.v, inf_i.v, inf_j.v, PREC); arb_sqrt_nonneg(t3.v, t3.v, PREC);
                    arb_div(dR.v, t2.v, t3.v, PREC);
                    arb_add(t1.v, t1.v, dR.v, PREC);
                    R_sym_m[i][j][k][l] = arb_ceil_millionths(t1.v);
                    if (R_sym_m[i][j][k][l] > R_glob_m) R_glob_m = R_sym_m[i][j][k][l];
                }

    int64_t c2_4_m = arb_ceil_millionths(cfg.C2_4_TGT.v);
    int64_t Q4_m = arb_ceil_millionths(sc.Q4_ub.v);

    std::ostringstream woss; woss << "{";
    bool first_w = true;
    for (const auto& kv : global_why) {
        if (!first_w) woss << ",";
        first_w = false; woss << "\"" << kv.first << "\":" << kv.second;
    }
    woss << "}";

    std::ostringstream out;
    out << "{\"ok\":" << (failed.load() ? "false" : "true")
        << ",\"b_lo\":\"" << cfg.b_lo_s << "\",\"b_hi\":\"" << cfg.b_hi_s << "\""
        << ",\"elapsed_s\":" << elapsed
        << ",\"leaves\":" << (long long)total_passed.load()
        << ",\"splits\":" << (long long)total_splits.load()
        << ",\"max_d\":" << global_max_d.load()
        << ",\"C_glob_m\":" << C_glob_m
        << ",\"T_glob_m\":" << T_glob_m
        << ",\"R_glob_m\":" << R_glob_m
        << ",\"c2_4_m\":" << c2_4_m
        << ",\"Q4_m\":" << Q4_m
        << ",\"dom_fac\":" << arb_ub_d(sc.dom_fac.v)
        << ",\"dom_lo\":" << arb_lb_d(sc.dom_lo.v)
        << ",\"C_sym_m\":[";
    for (int i = 0; i < NB; ++i) {
        if (i) out << ",";
        out << "[";
        for (int j = 0; j < NB; ++j) { if (j) out << ","; out << C_sym_m[i][j]; }
        out << "]";
    }
    out << "],\"T_sym_m\":[";
    for (int i = 0; i < NB; ++i) {
        if (i) out << ",";
        out << "[";
        for (int j = 0; j < NB; ++j) {
            if (j) out << ",";
            out << "[";
            for (int k = 0; k < NB; ++k) { if (k) out << ","; out << T_sym_m[i][j][k]; }
            out << "]";
        }
        out << "]";
    }
    out << "],\"R_sym_m\":[";
    for (int i = 0; i < NB; ++i) {
        if (i) out << ",";
        out << "[";
        for (int j = 0; j < NB; ++j) {
            if (j) out << ",";
            out << "[";
            for (int k = 0; k < NB; ++k) {
                if (k) out << ",";
                out << "[";
                for (int l = 0; l < NB; ++l) { if (l) out << ","; out << R_sym_m[i][j][k][l]; }
                out << "]";
            }
            out << "]";
        }
        out << "]";
    }
    out << "],\"why_counts\":" << woss.str() << ",\"fail\":\"" << fail_msg << "\"}\n";
    std::fputs(out.str().c_str(), stdout);
    return failed.load() ? 1 : 0;
}
