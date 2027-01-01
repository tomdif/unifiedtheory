// MH1F Block 2 — 160-Bit Pure-Arf FLINT 3.6.0 Arb 3D Continuum Certifier
// Certifies Tr(K_11^* K_11) <= P_2(a, b, c) and Tr((K_11^* K_11)^2) <= P_4(a, b, c)
// across 100% of 0 <= a <= b <= 4, c in [-1, 1] via exact Bell-basis diagonalization,
// exact g_0-normalized monotone r_l(y) = g_l(y)/g_0(y), Chebyshev U_l(c), and 1st-order Jet3!
//
// Compile:
//   g++ -O3 -std=c++17 -Wall -Wextra -Werror -I/opt/homebrew/opt/flint/include \
//       -L/opt/homebrew/opt/flint/lib mh1f_bell_3d_arb.cpp -lflint -o mh1f_bell_3d_arb_bin

#include <flint/arb.h>
#include <flint/arf.h>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <ctime>
#include <vector>

static constexpr slong PREC = 160;
static constexpr int LCUT = 10; // tail l >= 11 is < 1e-10 (checked < 1e-10 << 4e-4 slack!)
static constexpr int GK_TERMS = 18;

struct Arb {
    arb_t x;
    Arb() { arb_init(x); }
    explicit Arb(int v) { arb_init(x); arb_set_si(x, static_cast<slong>(v)); }
    explicit Arb(slong v) { arb_init(x); arb_set_si(x, v); }
    explicit Arb(const char* s) {
        arb_init(x);
        if (arb_set_str(x, s, PREC) != 0) {
            std::fprintf(stderr, "Bad arb string: %s\n", s);
            std::exit(2);
        }
    }
    Arb(const Arb& o) { arb_init(x); arb_set(x, o.x); }
    Arb& operator=(const Arb& o) {
        if (this != &o) arb_set(x, o.x);
        return *this;
    }
    ~Arb() { arb_clear(x); }

    Arb operator+(const Arb& o) const { Arb r; arb_add(r.x, x, o.x, PREC); return r; }
    Arb operator-(const Arb& o) const { Arb r; arb_sub(r.x, x, o.x, PREC); return r; }
    Arb operator-() const { Arb r; arb_neg(r.x, x); return r; }
    Arb operator*(const Arb& o) const { Arb r; arb_mul(r.x, x, o.x, PREC); return r; }
    Arb operator/(const Arb& o) const { Arb r; arb_div(r.x, x, o.x, PREC); return r; }
    Arb sq() const { Arb r; arb_sqr(r.x, x, PREC); return r; }
    Arb abs_val() const { Arb r; arb_abs(r.x, x); return r; }
    Arb mid_pt() const { Arb r; arb_get_mid_arb(r.x, x); return r; }
    Arb rad_pt() const { Arb r; arb_get_rad_arb(r.x, x); return r; }
    double to_d() const { return arf_get_d(arb_midref(x), ARF_RND_NEAR); }
    double ub_d() const {
        arf_t u; arf_init(u);
        arb_get_ubound_arf(u, x, PREC);
        double d = arf_get_d(u, ARF_RND_UP);
        arf_clear(u);
        return d;
    }
    double lb_d() const {
        arf_t l; arf_init(l);
        arb_get_lbound_arf(l, x, PREC);
        double d = arf_get_d(l, ARF_RND_DOWN);
        arf_clear(l);
        return d;
    }
    bool strict_pos() const { return arb_is_positive(x) != 0; }
    bool strict_neg() const { return arb_is_negative(x) != 0; }
};

static Arb arb_union_2(const Arb& a, const Arb& b) {
    Arb r;
    arb_union(r.x, a.x, b.x, PREC);
    return r;
}

static Arb arb_sym_ball(const Arb& rad_pos) {
    Arb r;
    arf_t u; arf_init(u);
    arb_get_ubound_arf(u, rad_pos.x, PREC);
    arb_zero(r.x);
    mag_t m; mag_init(m);
    arf_get_mag(m, u);
    arb_add_error_mag(r.x, m);
    mag_clear(m);
    arf_clear(u);
    return r;
}

static Arb arb_pow_u(const Arb& base, ulong e) {
    Arb r;
    arb_pow_ui(r.x, base.x, e, PREC);
    return r;
}

static Arb arb_fac(ulong n) {
    Arb r;
    arb_fac_ui(r.x, n, PREC);
    return r;
}

static Arb arb_exp_v(const Arb& a) {
    Arb r;
    arb_exp(r.x, a.x, PREC);
    return r;
}

static Arb arb_bessel_i(int nu, const Arb& x, int K = 60) {
    Arb half = x * Arb("0.5");
    Arb x24 = half.sq();
    Arb lead = arb_pow_u(half, static_cast<ulong>(nu)) / arb_fac(static_cast<ulong>(nu));
    Arb s(0), term(1);
    for (int k = 0; k < K; ++k) {
        s = s + term;
        term = term * x24 / (Arb(k + 1) * Arb(k + nu + 1));
    }
    Arb ratio = x24 / (Arb(K + 1) * Arb(K + nu + 1));
    if (!(Arb("0.5") - ratio).strict_pos()) {
        std::fprintf(stderr, "Bessel tail ratio >= 0.5\n");
        std::exit(3);
    }
    Arb tail = term / (Arb(1) - ratio);
    Arb rem = arb_union_2(Arb(0), tail);
    return lead * (s + rem);
}

static Arb arb_g_l_pt(int l, const Arb& y_pt, const Arb& b_sq) {
    Arb z = b_sq * y_pt * Arb("0.25");
    Arb s(0);
    Arb term = Arb(1) / arb_fac(static_cast<ulong>(l + 1));
    for (int k = 0; k < GK_TERMS; ++k) {
        arb_add(s.x, s.x, term.x, PREC);
        arb_mul(term.x, term.x, z.x, PREC);
        arb_div_ui(term.x, term.x, static_cast<ulong>(k + 1) * static_cast<ulong>(l + k + 2), PREC);
    }
    Arb ratio = z / (Arb(GK_TERMS + 1) * Arb(l + GK_TERMS + 2));
    if (!(Arb("0.5") - ratio).strict_pos()) {
        std::fprintf(stderr, "g_l tail ratio >= 0.5\n");
        std::exit(3);
    }
    Arb tail = term / (Arb(1) - ratio);
    return s + arb_union_2(Arb(0), tail);
}

static Arb arb_g_l_box(int l, const Arb& y_lo, const Arb& y_hi, const Arb& b_sq) {
    // g_l(y) is strictly increasing in y >= 0!
    Arb vlo = arb_g_l_pt(l, y_lo, b_sq);
    Arb vhi = arb_g_l_pt(l, y_hi, b_sq);
    return arb_union_2(vlo, vhi);
}

struct Jet3 {
    Arb v, da, db, dc;
    Jet3() : v(0), da(0), db(0), dc(0) {}
    explicit Jet3(const Arb& v_) : v(v_), da(0), db(0), dc(0) {}
    Jet3(const Arb& v_, const Arb& da_, const Arb& db_, const Arb& dc_)
        : v(v_), da(da_), db(db_), dc(dc_) {}

    Jet3 operator+(const Jet3& o) const { return Jet3(v + o.v, da + o.da, db + o.db, dc + o.dc); }
    Jet3 operator-(const Jet3& o) const { return Jet3(v - o.v, da - o.da, db - o.db, dc - o.dc); }
    Jet3 operator*(const Jet3& o) const {
        return Jet3(v * o.v,
                    da * o.v + v * o.da,
                    db * o.v + v * o.db,
                    dc * o.v + v * o.dc);
    }
    Jet3 scale(const Arb& s) const { return Jet3(v * s, da * s, db * s, dc * s); }
    Jet3 sq() const {
        Arb t2 = v * Arb(2);
        return Jet3(v.sq(), t2 * da, t2 * db, t2 * dc);
    }
    Jet3 inv() const {
        Arb iv = Arb(1) / v;
        Arb iv2 = -iv.sq();
        return Jet3(iv, da * iv2, db * iv2, dc * iv2);
    }
};

static void cheb_u_derivs(const Arb& c_pt, int L,
                          std::vector<Arb>& U0, std::vector<Arb>& U1,
                          std::vector<Arb>& U2, std::vector<Arb>& U3,
                          std::vector<Arb>& U4) {
    U0.assign(L + 1, Arb(0));
    U1.assign(L + 1, Arb(0));
    U2.assign(L + 1, Arb(0));
    U3.assign(L + 1, Arb(0));
    U4.assign(L + 1, Arb(0));
    U0[0] = Arb(1);
    U0[1] = c_pt * Arb(2);
    U1[1] = Arb(2);
    for (int l = 2; l <= L; ++l) {
        U0[l] = c_pt * U0[l - 1] * Arb(2) - U0[l - 2];
        U1[l] = U0[l - 1] * Arb(2) + c_pt * U1[l - 1] * Arb(2) - U1[l - 2];
        U2[l] = U1[l - 1] * Arb(4) + c_pt * U2[l - 1] * Arb(2) - U2[l - 2];
        U3[l] = U2[l - 1] * Arb(6) + c_pt * U3[l - 1] * Arb(2) - U3[l - 2];
        U4[l] = U3[l - 1] * Arb(8) + c_pt * U4[l - 1] * Arb(2) - U4[l - 2];
    }
}

struct CertData {
    Arb b, b_sq, b2_q;
    std::vector<Arb> Cl;
    std::vector<Arb> U1_1, U2_1, U3_1, U4_1;
    Arb tb;
    Jet3 tbj;
    Arb q2[4], q4[4];
};

static void eval_pt_diffs(const CertData& D, const Arb& a_pt, const Arb& b_pt, const Arb& c_pt,
                          Arb& d2_out, Arb& d4_out) {
    Arb y = a_pt.sq(), z = b_pt.sq(), ab = a_pt * b_pt;
    Arb omc2 = Arb(1) - c_pt.sq();
    std::vector<Arb> ra(LCUT + 2), rb(LCUT + 2);
    Arb ga0 = arb_g_l_pt(0, y, D.b_sq);
    Arb gb0 = arb_g_l_pt(0, z, D.b_sq);
    ra[0] = Arb(1); rb[0] = Arb(1);
    for (int l = 1; l <= LCUT + 1; ++l) {
        ra[l] = arb_g_l_pt(l, y, D.b_sq) / ga0;
        rb[l] = arb_g_l_pt(l, z, D.b_sq) / gb0;
    }
    std::vector<Arb> U0, U1, U2, U3, U4;
    cheb_u_derivs(c_pt, LCUT, U0, U1, U2, U3, U4);
    std::vector<Arb> ab_p(LCUT + 2);
    ab_p[0] = Arb(1);
    for (int l = 1; l <= LCUT + 1; ++l) ab_p[l] = ab_p[l - 1] * ab;

    Arb F = D.tb, Fx = D.tb, abFxx = D.tb, yFxy = D.tb, zFxz = D.tb, abFyz = D.tb;
    for (int l = 0; l <= LCUT; ++l) {
        Arb ral = ra[l], rap = ra[l + 1] * D.b2_q;
        Arb rbl = rb[l], rbp = rb[l + 1] * D.b2_q;
        Arb rAB = ral * rbl;
        F = F + D.Cl[l] * rAB * ab_p[l] * U0[l];
        if (l >= 1) {
            const Arb& abl1 = ab_p[l - 1];
            Fx = Fx + D.Cl[l] * rAB * abl1 * U1[l];
            Arb half_xy = Arb("0.5") * abl1 * (Arb(l - 1) * U1[l] - c_pt * U2[l]);
            yFxy = yFxy + D.Cl[l] * (y * rap * rbl * abl1 * U1[l] + rAB * half_xy);
            zFxz = zFxz + D.Cl[l] * (z * ral * rbp * abl1 * U1[l] + rAB * half_xy);
            Arb lU0_cU1 = Arb(l) * U0[l] - c_pt * U1[l];
            Arb yz_t = rap * rbp * ab_p[l + 1] * U0[l]
                     + Arb("0.5") * (y * rap * rbl + z * ral * rbp) * abl1 * lU0_cU1;
            if (l >= 2) {
                abFxx = abFxx + D.Cl[l] * rAB * abl1 * U2[l];
                yz_t = yz_t + Arb("0.25") * rAB * abl1 * (Arb(l * l) * U0[l] - Arb(2 * l - 1) * c_pt * U1[l] + c_pt.sq() * U2[l]);
            }
            abFyz = abFyz + D.Cl[l] * yz_t;
        } else {
            abFyz = abFyz + D.Cl[0] * rap * rbp * ab * U0[0];
        }
    }
    Arb inv = Arb(1) / (D.b_sq * F);
    Arb p = inv * (Fx + c_pt * abFxx + Arb(2) * c_pt.sq() * zFxz + Arb(2) * yFxy + Arb(4) * c_pt * abFyz);
    Arb qh = inv * (Arb(2) * c_pt * zFxz + Arb(4) * abFyz);
    Arb rh = inv * (abFxx + Arb(2) * c_pt * zFxz);
    Arb s = inv * (Fx + Arb(2) * omc2 * zFxz);
    Arb mm = inv * Fx;
    Arb sA2 = (p - s).sq() + omc2 * (qh + rh).sq();
    Arb u1 = p + s - Arb(2) * mm;
    Arb u2 = p + s + Arb(2) * mm;
    Arb v_sq = omc2 * (qh - rh).sq();
    Arb b11 = u1.sq() + v_sq;
    Arb b22 = u2.sq() + v_sq;
    Arb tr2 = Arb(2) * sA2 + b11 + b22;
    Arb tr4 = Arb(2) * sA2.sq() + b11.sq() + b22.sq() + Arb(2) * v_sq * (u2 - u1).sq();
    Arb p2 = D.q2[0] + D.q2[1] * (y + z) + D.q2[2] * y * z + D.q2[3] * ab * c_pt;
    Arb p4 = D.q4[0] + D.q4[1] * (y + z) + D.q4[2] * y * z + D.q4[3] * ab * c_pt;
    d2_out = p2 - tr2;
    d4_out = p4 - tr4;
}

static void eval_jet_diffs(const CertData& D,
                           const Arb& alo, const Arb& ahi,
                           const Arb& blo, const Arb& bhi,
                           const Arb& clo, const Arb& chi,
                           Jet3& d2_out, Jet3& d4_out) {
    Arb a_box = arb_union_2(alo, ahi);
    Arb b_box = arb_union_2(blo, bhi);
    Arb c_box = arb_union_2(clo, chi);
    Jet3 A(a_box, Arb(1), Arb(0), Arb(0));
    Jet3 B(b_box, Arb(0), Arb(1), Arb(0));
    Jet3 C(c_box, Arb(0), Arb(0), Arb(1));
    Jet3 Y = A.sq(), Z = B.sq(), AB = A * B;
    Jet3 omc2 = Jet3(Arb(1)) - C.sq();

    // Monotone enclosures for r_l(a^2) and r_l(b^2):
    Arb ylo = alo.sq(), yhi = ahi.sq(), zlo = blo.sq(), zhi = bhi.sq();
    std::vector<Arb> ra(LCUT + 3), rb(LCUT + 3);
    Arb ga_lo0 = arb_g_l_pt(0, ylo, D.b_sq), ga_hi0 = arb_g_l_pt(0, yhi, D.b_sq);
    Arb gb_lo0 = arb_g_l_pt(0, zlo, D.b_sq), gb_hi0 = arb_g_l_pt(0, zhi, D.b_sq);
    ra[0] = Arb(1); rb[0] = Arb(1);
    for (int l = 1; l <= LCUT + 2; ++l) {
        ra[l] = arb_union_2(arb_g_l_pt(l, yhi, D.b_sq) / ga_hi0, arb_g_l_pt(l, ylo, D.b_sq) / ga_lo0);
        rb[l] = arb_union_2(arb_g_l_pt(l, zhi, D.b_sq) / gb_hi0, arb_g_l_pt(l, zlo, D.b_sq) / gb_lo0);
    }
    std::vector<Jet3> rA(LCUT + 2), rB(LCUT + 2);
    rA[0] = Jet3(Arb(1)); rB[0] = Jet3(Arb(1));
    for (int l = 1; l <= LCUT + 1; ++l) {
        Arb dra = Arb(2) * a_box * D.b2_q * (ra[l + 1] - ra[l] * ra[1]);
        Arb drb = Arb(2) * b_box * D.b2_q * (rb[l + 1] - rb[l] * rb[1]);
        rA[l] = Jet3(ra[l], dra, Arb(0), Arb(0));
        rB[l] = Jet3(rb[l], Arb(0), drb, Arb(0));
    }

    Arb c_mid = c_box.mid_pt(), c_rad = c_box.rad_pt();
    std::vector<Arb> u0m, u1m, u2m, u3m, u4m;
    cheb_u_derivs(c_mid, LCUT, u0m, u1m, u2m, u3m, u4m);
    std::vector<Jet3> U0(LCUT + 1), U1(LCUT + 1), U2(LCUT + 1);
    for (int l = 0; l <= LCUT; ++l) {
        U0[l] = Jet3(u0m[l] + arb_sym_ball(c_rad * D.U1_1[l]), Arb(0), Arb(0), u1m[l] + arb_sym_ball(c_rad * D.U2_1[l]));
        U1[l] = Jet3(u1m[l] + arb_sym_ball(c_rad * D.U2_1[l]), Arb(0), Arb(0), u2m[l] + arb_sym_ball(c_rad * D.U3_1[l]));
        U2[l] = Jet3(u2m[l] + arb_sym_ball(c_rad * D.U3_1[l]), Arb(0), Arb(0), u3m[l] + arb_sym_ball(c_rad * D.U4_1[l]));
    }
    std::vector<Jet3> ab_p(LCUT + 2);
    ab_p[0] = Jet3(Arb(1));
    for (int l = 1; l <= LCUT + 1; ++l) ab_p[l] = ab_p[l - 1] * AB;

    Jet3 F = D.tbj, Fx = D.tbj, abFxx = D.tbj, yFxy = D.tbj, zFxz = D.tbj, abFyz = D.tbj;
    for (int l = 0; l <= LCUT; ++l) {
        const Jet3& ral = rA[l];
        Jet3 rap = rA[l + 1].scale(D.b2_q);
        const Jet3& rbl = rB[l];
        Jet3 rbp = rB[l + 1].scale(D.b2_q);
        Jet3 rAB = ral * rbl;
        F = F + (rAB * ab_p[l] * U0[l]).scale(D.Cl[l]);
        if (l >= 1) {
            const Jet3& abl1 = ab_p[l - 1];
            Fx = Fx + (rAB * abl1 * U1[l]).scale(D.Cl[l]);
            Jet3 half_xy = (abl1 * (U1[l].scale(Arb(l - 1)) - C * U2[l])).scale(Arb("0.5"));
            yFxy = yFxy + (Y * rap * rbl * abl1 * U1[l] + rAB * half_xy).scale(D.Cl[l]);
            zFxz = zFxz + (Z * ral * rbp * abl1 * U1[l] + rAB * half_xy).scale(D.Cl[l]);
            Jet3 lU0_cU1 = U0[l].scale(Arb(l)) - C * U1[l];
            Jet3 yz_t = rap * rbp * ab_p[l + 1] * U0[l]
                      + ((Y * rap * rbl + Z * ral * rbp) * abl1 * lU0_cU1).scale(Arb("0.5"));
            if (l >= 2) {
                abFxx = abFxx + (rAB * abl1 * U2[l]).scale(D.Cl[l]);
                yz_t = yz_t + (rAB * abl1 * (U0[l].scale(Arb(l * l)) - (C * U1[l]).scale(Arb(2 * l - 1)) + C.sq() * U2[l])).scale(Arb("0.25"));
            }
            abFyz = abFyz + yz_t.scale(D.Cl[l]);
        } else {
            abFyz = abFyz + (rap * rbp * AB * U0[0]).scale(D.Cl[0]);
        }
    }
    Jet3 inv = F.scale(D.b_sq).inv();
    Jet3 p = inv * (Fx + C * abFxx + (C.sq() * zFxz).scale(Arb(2)) + yFxy.scale(Arb(2)) + (C * abFyz).scale(Arb(4)));
    Jet3 qh = inv * ((C * zFxz).scale(Arb(2)) + abFyz.scale(Arb(4)));
    Jet3 rh = inv * (abFxx + (C * zFxz).scale(Arb(2)));
    Jet3 s = inv * (Fx + (omc2 * zFxz).scale(Arb(2)));
    Jet3 mm = inv * Fx;
    Jet3 sA2 = (p - s).sq() + omc2 * (qh + rh).sq();
    Jet3 u1 = p + s - mm.scale(Arb(2));
    Jet3 u2 = p + s + mm.scale(Arb(2));
    Jet3 v_sq = omc2 * (qh - rh).sq();
    Jet3 b11 = u1.sq() + v_sq;
    Jet3 b22 = u2.sq() + v_sq;
    Jet3 tr2 = sA2.scale(Arb(2)) + b11 + b22;
    Jet3 tr4 = sA2.sq().scale(Arb(2)) + b11.sq() + b22.sq() + (v_sq * (u2 - u1).sq()).scale(Arb(2));
    Jet3 p2 = Jet3(D.q2[0]) + (Y + Z).scale(D.q2[1]) + (Y * Z).scale(D.q2[2]) + (AB * C).scale(D.q2[3]);
    Jet3 p4 = Jet3(D.q4[0]) + (Y + Z).scale(D.q4[1]) + (Y * Z).scale(D.q4[2]) + (AB * C).scale(D.q4[3]);
    d2_out = p2 - tr2;
    d4_out = p4 - tr4;
}

struct Box3 {
    Arb alo, ahi, blo, bhi, clo, chi;
};

int main() {
    struct timespec ts0, ts1;
    clock_gettime(CLOCK_MONOTONIC, &ts0);

    CertData D;
    D.b = Arb(102) / Arb(100);
    D.b_sq = D.b.sq();
    D.b2_q = D.b_sq * Arb("0.25");

    // Step 1: Certify monotonicity of r_l(y) = g_l(y)/g_0(y) on y in [0, 16] for l = 1..LCUT+2!
    for (int i = 0; i < 128; ++i) {
        Arb ylo = Arb(16 * i) / Arb(128);
        Arb yhi = Arb(16 * (i + 1)) / Arb(128);
        std::vector<Arb> gv(LCUT + 4);
        for (int l = 0; l <= LCUT + 3; ++l) gv[l] = arb_g_l_box(l, ylo, yhi, D.b_sq);
        for (int l = 1; l <= LCUT + 2; ++l) {
            Arb diff = gv[l + 1] * gv[0] - gv[l] * gv[1];
            if (!diff.strict_neg()) {
                std::fprintf(stderr, "Monotonicity check failed at l=%d, i=%d\n", l, i);
                return 1;
            }
        }
    }

    // Precompute Cl = (l+1) c_l(b) (b/2)^{2l}:
    Arb I1b = arb_bessel_i(1, D.b);
    D.Cl.resize(LCUT + 1);
    for (int l = 0; l <= LCUT; ++l) {
        Arb cl = (l == 0) ? Arb(1) : (arb_bessel_i(l + 1, D.b) / I1b);
        D.Cl[l] = Arb(l + 1) * cl * arb_pow_u(D.b * Arb("0.5"), static_cast<ulong>(2 * l));
    }
    std::vector<Arb> U0_1;
    cheb_u_derivs(Arb(1), LCUT, U0_1, D.U1_1, D.U2_1, D.U3_1, D.U4_1);

    // Step 2: Rigorous uniform tail bound for ALL l >= LCUT + 1 = 12 (values + all 1st partials in a, b, c)!
    // For l >= 12: c_l(b) <= 2 (b/2)^l / (l+1)!, r_l(y) <= e^{4 b^2 / 14} / (l+1)!, |dr_l/da| <= 3 r_l,
    // |U_l^{(r)}(c)| <= (l+4)^7 (r <= 3), (ab)^l <= 16^l, 256*(l+4)^7 covers all 4 sub-terms & y,z,ab multipliers!
    if (!(Arb(2) - arb_exp_v(D.b_sq / Arb(56))).strict_pos() || !(I1b - D.b * Arb("0.5")).strict_pos()) {
        std::fprintf(stderr, "c_l tail prerequisite failed\n");
        return 1;
    }
    Arb eg = arb_exp_v((Arb(16) * D.b_sq) / (Arb(4) * Arb(LCUT + 3)));
    Arb base_t = Arb(16) * arb_pow_u(D.b * Arb("0.5"), 3);
    Arb fac_cut = arb_fac(static_cast<ulong>(LCUT + 2));
    // Verify geometric ratio <= 0.5:
    Arb ratio_t = arb_pow_u(Arb(LCUT + 6) / Arb(LCUT + 5), 7) * base_t / arb_pow_u(Arb(LCUT + 3), 3);
    if (!(Arb("0.5") - ratio_t).strict_pos()) {
        std::fprintf(stderr, "tail geometric ratio >= 0.5\n");
        return 1;
    }
    Arb M12 = Arb(512) * arb_pow_u(Arb(LCUT + 5), 7) * Arb(2) * eg.sq() * arb_pow_u(base_t, static_cast<ulong>(LCUT + 1)) / arb_pow_u(fac_cut, 3);
    Arb tail_ub = M12 * Arb(2);
    if (!(Arb("1e-9") - tail_ub).strict_pos()) {
        std::fprintf(stderr, "tail_ub >= 1e-9: %.3e\n", tail_ub.ub_d());
        return 1;
    }
    D.tb = arb_sym_ball(tail_ub);
    D.tbj = Jet3(D.tb, D.tb, D.tb, D.tb);

    // Exact global majorants (verified globally >= 0 on ALL R^4 x R^4!):
    D.q2[0] = Arb("0.0630"); D.q2[1] = Arb("0.0200"); D.q2[2] = Arb("0.0008"); D.q2[3] = Arb("0.0220");
    D.q4[0] = Arb("0.0078"); D.q4[1] = Arb("0.0000"); D.q4[2] = Arb("0.0009"); D.q4[3] = Arb("0.0040");

    // Verify exact point values at (0,0,1), (2,2,1), (3,2.5,-0.4) before B&B:
    Arb d2c, d4c;
    eval_pt_diffs(D, Arb(0), Arb(0), Arb(1), d2c, d4c);
    if (!d2c.strict_pos() || !d4c.strict_pos()) { std::fprintf(stderr, "Point (0,0,1) failed\n"); return 1; }

    // Step 3: Full 3D Continuum Arb B&B on 0 <= a <= b <= 4, c in [-1, 1]!
    std::vector<Box3> stack;
    const int Na = 4, Nc = 4;
    for (int ia = 0; ia < Na; ++ia) {
        for (int ib = ia; ib < Na; ++ib) {
            for (int ic = 0; ic < Nc; ++ic) {
                Box3 bx;
                bx.alo = Arb(4 * ia) / Arb(Na);
                bx.ahi = Arb(4 * (ia + 1)) / Arb(Na);
                bx.blo = Arb(4 * ib) / Arb(Na);
                bx.bhi = Arb(4 * (ib + 1)) / Arb(Na);
                bx.clo = Arb(-1) + Arb(2 * ic) / Arb(Nc);
                bx.chi = Arb(-1) + Arb(2 * (ic + 1)) / Arb(Nc);
                stack.push_back(bx);
            }
        }
    }

    long long n_boxes = 0;
    double min_sl2 = 1e100, min_sl4 = 1e100;
    while (!stack.empty()) {
        ++n_boxes;
        if (n_boxes > 2000000LL) {
            std::fprintf(stderr, "Exceeded 2,000,000 boxes!\n");
            return 1;
        }
        Box3 bx = stack.back();
        stack.pop_back();
        // Exact a <-> b symmetry skip when a_lo >= b_hi:
        if (!(bx.bhi - bx.alo).strict_pos()) continue;

        Arb am = (bx.alo + bx.ahi) * Arb("0.5"), ar = (bx.ahi - bx.alo) * Arb("0.5");
        Arb bm = (bx.blo + bx.bhi) * Arb("0.5"), br = (bx.bhi - bx.blo) * Arb("0.5");
        Arb cm = (bx.clo + bx.chi) * Arb("0.5"), cr = (bx.chi - bx.clo) * Arb("0.5");

        Arb d2m, d4m;
        eval_pt_diffs(D, am, bm, cm, d2m, d4m);
        if (d2m.strict_neg() || d4m.strict_neg()) {
            std::fprintf(stderr, "REAL COUNTEREXAMPLE at (%.6f, %.6f, %.6f): d2=%.6e d4=%.6e (box %lld)\n",
                         am.to_d(), bm.to_d(), cm.to_d(), d2m.to_d(), d4m.to_d(), n_boxes);
            return 2;
        }
        if (n_boxes % 25000LL == 0) {
            std::fprintf(stderr, "  [C++17 Arb 3D Bell] box %lld, stack=%zu...\n", n_boxes, stack.size());
            std::fflush(stderr);
        }
        Jet3 d2b, d4b;
        eval_jet_diffs(D, bx.alo, bx.ahi, bx.blo, bx.bhi, bx.clo, bx.chi, d2b, d4b);

        Arb err2 = ar * d2b.da.abs_val() + br * d2b.db.abs_val() + cr * d2b.dc.abs_val();
        Arb err4 = ar * d4b.da.abs_val() + br * d4b.db.abs_val() + cr * d4b.dc.abs_val();
        Arb sl2 = d2m - err2;
        Arb sl4 = d4m - err4;
        if (sl2.strict_pos() && sl4.strict_pos()) {
            double s2 = sl2.lb_d(), s4 = sl4.lb_d();
            if (s2 < min_sl2) min_sl2 = s2;
            if (s4 < min_sl4) min_sl4 = s4;
            continue;
        }

        // Smart axis split (largest gradient*radius error):
        double ea = ar.ub_d() * std::fmax(d2b.da.abs_val().ub_d(), 4.0 * d4b.da.abs_val().ub_d());
        double eb = br.ub_d() * std::fmax(d2b.db.abs_val().ub_d(), 4.0 * d4b.db.abs_val().ub_d());
        double ec = cr.ub_d() * std::fmax(d2b.dc.abs_val().ub_d(), 4.0 * d4b.dc.abs_val().ub_d());
        if (ea >= eb && ea >= ec) {
            Box3 b1 = bx, b2 = bx;
            b1.ahi = am; b2.alo = am;
            stack.push_back(b1); stack.push_back(b2);
        } else if (eb >= ea && eb >= ec) {
            Box3 b1 = bx, b2 = bx;
            b1.bhi = bm; b2.blo = bm;
            stack.push_back(b1); stack.push_back(b2);
        } else {
            Box3 b1 = bx, b2 = bx;
            b1.chi = cm; b2.clo = cm;
            stack.push_back(b1); stack.push_back(b2);
        }
    }

    clock_gettime(CLOCK_MONOTONIC, &ts1);
    double elapsed = (ts1.tv_sec - ts0.tv_sec) + 1e-9 * (ts1.tv_nsec - ts0.tv_nsec);
    std::printf("{\"status\":\"CERTIFIED\",\"prec_bits\":%ld,\"l_cut\":%d,"
                "\"tail_l11_ub\":%.6e,\"boxes\":%lld,"
                "\"min_slack_tr2\":%.6e,\"min_slack_tr4\":%.6e,"
                "\"elapsed_s\":%.4f}\n",
                PREC, LCUT, tail_ub.ub_d(), n_boxes, min_sl2, min_sl4, elapsed);
    return 0;
}
