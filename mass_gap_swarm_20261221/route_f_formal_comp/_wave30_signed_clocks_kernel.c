/*
 * _wave30_signed_clocks_kernel.c
 *
 * Wave 30 12-Core C Kernel for OpenAI's `WILSON_SIGNED_CLOCKS.md`
 * on square tubes r x r x (4r) x (4r) for 4D SU(2), 4D U(1), and TRUE 4D O(2).
 *
 * Strictly TRUE O(2) = Z_2 \ltimes U(1) (involution error 0.0, zero reflection trace).
 *
 * Measures 8 exact time-slice neutral operators (with exact symmetry verification in ST1!):
 *   ch 0: inv_0pp_sm3     (G^{inv}: p=0, R_u=+, R_v=+, R_y=+, u<->v=+, 3-step 3D-APE 0^{++} plaq)
 *   ch 1: inv_adj_sm3     (G^{inv}: p=0, +++, u<->v=+, 3-step 3D-APE adjoint/A_2 Polyakov)
 *   ch 2: Lp_line_sm3     (G_{L^+}: p_u=2pi/r + u<->v, R_u=+, R_v=+, R_y=+, u<->v=+, 3D-APE plaq)
 *   ch 3: Lp_adj_sm3      (G_{L^+}: p_u=2pi/r + u<->v, +++, u<->v=+, 3D-APE adjoint/A_2 Polyakov)
 *   ch 4: Z_0mp_3d_sm3    (G_Z 0^{-+} single-slice: p=0, R_u=-, R_v=-, R_y=-, u<->v=-, <B_u,Dv B_y>-<B_v,Du B_y>)
 *   ch 5: Z_0mp_FF_sm2    (G_Z 0^{-+} 4D-clover F*Ftilde: p=0, R_u=-, R_v=-, R_y=-, u<->v=-, E.B; note R_t=- -> -C(dt)>0 for dt>=2!)
 *   ch 6: Z_mmp_sm3       (G_{Z^-} local variant: p=0, R_u=-, R_v=-, R_y=+, u<->v=+, <B_u, B_v>, single-slice!)
 *   ch 7: Z_pmm_sm3       (G_{Z^-} local variant: p=0, R_u=+, R_v=-, R_y=-, <B_v, B_y>, single-slice!)
 *
 * Compile: clang -O3 -Wall -Wextra -Werror -shared -fPIC _wave30_signed_clocks_kernel.c -o _wave30_signed_clocks_kernel.so -lm
 */

#include <math.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

#define N_CH 8

/* ======================= SplitMix64 + Xoshiro256** RNG ======================= */
typedef struct { uint64_t s[4]; } rng_t;
static inline uint64_t splitmix64(uint64_t *x) {
    uint64_t z = (*x += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}
static inline void rng_init(rng_t *r, uint64_t seed) {
    for (int i = 0; i < 4; i++) r->s[i] = splitmix64(&seed);
}
static inline uint64_t rotl64(uint64_t x, int k) { return (x << k) | (x >> (64 - k)); }
static inline uint64_t rng_u64(rng_t *r) {
    const uint64_t res = rotl64(r->s[1] * 5, 7) * 9;
    const uint64_t t = r->s[1] << 17;
    r->s[2] ^= r->s[0]; r->s[3] ^= r->s[1]; r->s[1] ^= r->s[2]; r->s[0] ^= r->s[3];
    r->s[2] ^= t; r->s[3] = rotl64(r->s[3], 45);
    return res;
}
static inline double rng_u01(rng_t *r) { return (rng_u64(r) >> 11) * (1.0 / 9007199254740992.0); }
static inline double rng_u01_pos(rng_t *r) { double u = rng_u01(r); return (u < 1e-15) ? 1e-15 : u; }

/* ======================= Group Algebras: SU(2), TRUE O(2), U(1) ======================= */
typedef struct { double a0, a1, a2, a3; } su2_t;
typedef struct { double v1, v2, v3; } vec3_t;

static inline su2_t su2_mul(su2_t x, su2_t y) {
    return (su2_t){
        x.a0*y.a0 - x.a1*y.a1 - x.a2*y.a2 - x.a3*y.a3,
        x.a0*y.a1 + x.a1*y.a0 + x.a2*y.a3 - x.a3*y.a2,
        x.a0*y.a2 - x.a1*y.a3 + x.a2*y.a0 + x.a3*y.a1,
        x.a0*y.a3 + x.a1*y.a2 - x.a2*y.a1 + x.a3*y.a0
    };
}
static inline su2_t su2_dag(su2_t x) { return (su2_t){x.a0, -x.a1, -x.a2, -x.a3}; }
static inline su2_t su2_mul_dag(su2_t x, su2_t y) { return su2_mul(x, su2_dag(y)); }
static inline su2_t su2_add(su2_t x, su2_t y) { return (su2_t){x.a0+y.a0, x.a1+y.a1, x.a2+y.a2, x.a3+y.a3}; }
static inline su2_t su2_sub(su2_t x, su2_t y) { return (su2_t){x.a0-y.a0, x.a1-y.a1, x.a2-y.a2, x.a3-y.a3}; }
static inline su2_t su2_scale(su2_t x, double s) { return (su2_t){x.a0*s, x.a1*s, x.a2*s, x.a3*s}; }
static inline double su2_dot(su2_t x, su2_t y) { return x.a0*y.a0 + x.a1*y.a1 + x.a2*y.a2 + x.a3*y.a3; }
static inline double su2_norm(su2_t x) { return sqrt(su2_dot(x, x)); }
static inline su2_t su2_proj(su2_t x) {
    double n = su2_norm(x);
    return (n > 1e-14) ? su2_scale(x, 1.0 / n) : (su2_t){1.0, 0.0, 0.0, 0.0};
}
static inline vec3_t su2_adj_rot(su2_t U, vec3_t b) {
    /* U * (0, b) * U^dag -> pure imaginary quaternion */
    su2_t r = su2_mul_dag(su2_mul(U, (su2_t){0.0, b.v1, b.v2, b.v3}), U);
    return (vec3_t){r.a1, r.a2, r.a3};
}
static inline double vec3_dot(vec3_t a, vec3_t b) { return a.v1*b.v1 + a.v2*b.v2 + a.v3*b.v3; }

static inline su2_t su2_sample_hb(rng_t *rng, double k) {
    double a0;
    if (k < 1e-12) {
        double u1 = rng_u01(rng), u2 = rng_u01(rng), u3 = rng_u01(rng);
        double s1 = sqrt(1.0 - u1), s2 = sqrt(u1);
        double t1 = 2.0 * M_PI * u2, t2 = 2.0 * M_PI * u3;
        return (su2_t){s1 * sin(t1), s1 * cos(t1), s2 * sin(t2), s2 * cos(t2)};
    } else if (k > 1.2) {
        for (;;) {
            double r1 = rng_u01_pos(rng), r2 = rng_u01_pos(rng), r3 = rng_u01(rng), r4 = rng_u01(rng);
            double c = cos(2.0 * M_PI * r3);
            double lam2 = -(log(r1) + c * c * log(r2)) / (2.0 * k);
            if (lam2 >= 1.0) continue;
            if (r4 * r4 <= 1.0 - lam2) { a0 = 1.0 - 2.0 * lam2; break; }
        }
    } else {
        double em2k = exp(-2.0 * k);
        for (;;) {
            double u = rng_u01(rng), v = rng_u01(rng);
            a0 = 1.0 + log(em2k + u * (1.0 - em2k)) / k;
            double s2 = 1.0 - a0 * a0;
            if (s2 > 0.0 && v * v <= s2) break;
        }
    }
    double rad = sqrt(fmax(0.0, 1.0 - a0 * a0));
    double cz = 2.0 * rng_u01(rng) - 1.0;
    double sz = sqrt(fmax(0.0, 1.0 - cz * cz));
    double phi = 2.0 * M_PI * rng_u01(rng);
    return (su2_t){a0, rad * sz * cos(phi), rad * sz * sin(phi), rad * cz};
}

static inline double wrap_pi(double x) {
    x = fmod(x + M_PI, 2.0 * M_PI);
    if (x < 0.0) x += 2.0 * M_PI;
    return x - M_PI;
}

static inline double sample_vonmises(rng_t *rng, double kap) {
    if (kap < 1e-12) return (2.0 * rng_u01(rng) - 1.0) * M_PI;
    double tau = 1.0 + sqrt(1.0 + 4.0 * kap * kap);
    double rho = (tau - sqrt(2.0 * tau)) / (2.0 * kap);
    double r = (1.0 + rho * rho) / (2.0 * rho);
    for (;;) {
        double u1 = rng_u01(rng), u2 = rng_u01_pos(rng), u3 = rng_u01(rng);
        double z = cos(M_PI * u1);
        double f = (1.0 + r * z) / (r + z);
        double c = kap * (r - f);
        if (c * (2.0 - c) - u2 > 0.0 || log(c / u2) + 1.0 - c >= 0.0) {
            double th = acos(fmax(-1.0, fmin(1.0, f)));
            return (u3 < 0.5) ? th : -th;
        }
    }
}

static inline double log_i0_approx(double x) {
    double ax = fabs(x);
    if (ax < 3.75) {
        double t = ax / 3.75, t2 = t * t;
        double i0 = 1.0 + t2*(3.5156229 + t2*(3.0899424 + t2*(1.2067492
                    + t2*(0.2659732 + t2*(0.0360768 + t2*0.0045813)))));
        return log(i0);
    } else {
        double t = 3.75 / ax;
        double p = 0.39894228 + t*(0.01328592 + t*(0.00225319 + t*(-0.00157565
                   + t*(0.00916281 + t*(-0.02057706 + t*(0.02635537 + t*(-0.01647633 + t*0.00392377)))))));
        return ax - 0.5 * log(ax) + log(p);
    }
}

typedef struct { int s; double th; } o2_t;
typedef struct { double c0, s0, c1, s1; } o2mat_t;

static inline o2_t o2_mul(o2_t a, o2_t b) {
    if (b.s == 0) return (o2_t){a.s, wrap_pi(a.th + b.th)};
    else          return (o2_t){a.s ^ 1, wrap_pi(-a.th + b.th)};
}
static inline o2_t o2_inv(o2_t a) {
    if (a.s == 0) return (o2_t){0, wrap_pi(-a.th)};
    else          return (o2_t){1, wrap_pi(a.th)};
}
static inline void o2_add_field(double H[4], o2_t W, double w) {
    if (W.s == 0) { H[0] += w * cos(W.th); H[1] -= w * sin(W.th); }
    else          { H[2] += w * cos(W.th); H[3] += w * sin(W.th); }
}
static inline o2_t o2_sample_vec(rng_t *rng, const double H[4]) {
    double k0 = hypot(H[0], H[1]), k1 = hypot(H[2], H[3]);
    double l0 = log_i0_approx(k0), l1 = log_i0_approx(k1);
    double lm = fmax(l0, l1);
    double p0 = exp(l0 - lm) / (exp(l0 - lm) + exp(l1 - lm));
    if (rng_u01(rng) < p0) {
        double phi0 = (k0 > 1e-14) ? atan2(H[1], H[0]) : 0.0;
        return (o2_t){0, wrap_pi(phi0 + sample_vonmises(rng, k0))};
    } else {
        double phi1 = (k1 > 1e-14) ? atan2(H[3], H[2]) : 0.0;
        return (o2_t){1, wrap_pi(phi1 + sample_vonmises(rng, k1))};
    }
}
static inline void o2mat_add(o2mat_t *M, o2_t g, double w) {
    if (g.s == 0) { M->c0 += w * cos(g.th); M->s0 += w * sin(g.th); }
    else          { M->c1 += w * cos(g.th); M->s1 += w * sin(g.th); }
}
static inline o2_t o2mat_proj(o2mat_t M) {
    double n0 = hypot(M.c0, M.s0), n1 = hypot(M.c1, M.s1);
    if (n0 >= n1) return (o2_t){0, (n0 > 1e-14) ? atan2(M.s0, M.c0) : 0.0};
    else          return (o2_t){1, (n1 > 1e-14) ? atan2(M.s1, M.c1) : 0.0};
}

/* ======================= 4D Tube Lattice Geometry ======================= */
typedef struct {
    int L[4], V, V3;
    int *up, *dn;
    uint8_t *par;
} tlat_t;

static inline int tidx(int Lu, int Lv, int Ly, int Lt, int u, int v, int y, int t) {
    return (((t * Lu + u) * Lv + v) * Ly + y) + 0 * Lt;
}
static void tlat_init(tlat_t *lat, int Lu, int Lv, int Ly, int Lt) {
    lat->L[0] = Lu; lat->L[1] = Lv; lat->L[2] = Ly; lat->L[3] = Lt;
    lat->V3 = Lu * Lv * Ly; lat->V = lat->V3 * Lt;
    lat->up = (int *)malloc((size_t)(4 * lat->V) * sizeof(int));
    lat->dn = (int *)malloc((size_t)(4 * lat->V) * sizeof(int));
    lat->par = (uint8_t *)malloc((size_t)lat->V * sizeof(uint8_t));
    for (int t = 0; t < Lt; t++)
    for (int u = 0; u < Lu; u++)
    for (int v = 0; v < Lv; v++)
    for (int y = 0; y < Ly; y++) {
        int id = tidx(Lu, Lv, Ly, Lt, u, v, y, t);
        lat->par[id] = (uint8_t)((u + v + y + t) & 1);
        lat->up[4*id + 0] = tidx(Lu, Lv, Ly, Lt, (u+1)%Lu, v, y, t);
        lat->dn[4*id + 0] = tidx(Lu, Lv, Ly, Lt, (u+Lu-1)%Lu, v, y, t);
        lat->up[4*id + 1] = tidx(Lu, Lv, Ly, Lt, u, (v+1)%Lv, y, t);
        lat->dn[4*id + 1] = tidx(Lu, Lv, Ly, Lt, u, (v+Lv-1)%Lv, y, t);
        lat->up[4*id + 2] = tidx(Lu, Lv, Ly, Lt, u, v, (y+1)%Ly, t);
        lat->dn[4*id + 2] = tidx(Lu, Lv, Ly, Lt, u, v, (y+Ly-1)%Ly, t);
        lat->up[4*id + 3] = tidx(Lu, Lv, Ly, Lt, u, v, y, (t+1)%Lt);
        lat->dn[4*id + 3] = tidx(Lu, Lv, Ly, Lt, u, v, y, (t+Lt-1)%Lt);
    }
}
static void tlat_free(tlat_t *lat) { free(lat->up); free(lat->dn); free(lat->par); }

/* ======================= Sweeps & Smearing (3D Spatial + 4D Clover) ======================= */
static void sweep_su2(const tlat_t *lat, su2_t *U, double b, int do_or, rng_t *rng) {
    for (int p = 0; p < 2; p++)
    for (int mu = 0; mu < 4; mu++)
    for (int x = 0; x < lat->V; x++) {
        if (lat->par[x] != p) continue;
        int u = 4 * x + mu;
        su2_t H = {0.0, 0.0, 0.0, 0.0};
        if (b > 0.0) {
            int xpm = lat->up[4*x + mu];
            for (int nu = 0; nu < 4; nu++) {
                if (nu == mu) continue;
                int xpn = lat->up[4*x + nu];
                su2_t Wf = su2_mul_dag(su2_mul_dag(U[4*xpm + nu], U[4*xpn + mu]), U[4*x + nu]);
                int xmn = lat->dn[4*x + nu], xpmmn = lat->dn[4*xpm + nu];
                su2_t Wb = su2_mul(su2_mul_dag(su2_dag(U[4*xpmmn + nu]), U[4*xmn + mu]), U[4*xmn + nu]);
                H = su2_add(H, su2_add(su2_dag(Wf), su2_dag(Wb)));
            }
            H = su2_scale(H, b);
        }
        double nrm = su2_norm(H);
        if (do_or) {
            if (nrm > 1e-12) {
                su2_t Hhat = su2_scale(H, 1.0 / nrm);
                double d = su2_dot(U[u], Hhat);
                U[u] = su2_proj(su2_sub(su2_scale(Hhat, 2.0 * d), U[u]));
            }
        } else {
            su2_t X = su2_sample_hb(rng, nrm);
            U[u] = (nrm > 1e-12) ? su2_mul(X, su2_scale(H, 1.0 / nrm)) : X;
        }
    }
}

static void sweep_u1(const tlat_t *lat, double *U, double b, int do_or, rng_t *rng) {
    for (int p = 0; p < 2; p++)
    for (int mu = 0; mu < 4; mu++)
    for (int x = 0; x < lat->V; x++) {
        if (lat->par[x] != p) continue;
        int u = 4 * x + mu;
        double Hc = 0.0, Hs = 0.0;
        if (b > 0.0) {
            int xpm = lat->up[4*x + mu];
            for (int nu = 0; nu < 4; nu++) {
                if (nu == mu) continue;
                int xpn = lat->up[4*x + nu];
                double af = U[4*xpm + nu] - U[4*xpn + mu] - U[4*x + nu];
                Hc += cos(af); Hs -= sin(af);
                int xmn = lat->dn[4*x + nu], xpmmn = lat->dn[4*xpm + nu];
                double ab = -U[4*xpmmn + nu] - U[4*xmn + mu] + U[4*xmn + nu];
                Hc += cos(ab); Hs -= sin(ab);
            }
            Hc *= b; Hs *= b;
        }
        double kap = hypot(Hc, Hs);
        double phi0 = (kap > 1e-14) ? atan2(Hs, Hc) : 0.0;
        if (do_or) { if (kap > 1e-14) U[u] = wrap_pi(2.0 * phi0 - U[u]); }
        else       { U[u] = wrap_pi(phi0 + sample_vonmises(rng, kap)); }
    }
}

static void sweep_o2(const tlat_t *lat, o2_t *U, double b, rng_t *rng) {
    for (int p = 0; p < 2; p++)
    for (int mu = 0; mu < 4; mu++)
    for (int x = 0; x < lat->V; x++) {
        if (lat->par[x] != p) continue;
        int u = 4 * x + mu;
        double H[4] = {0.0, 0.0, 0.0, 0.0};
        if (b > 0.0) {
            int xpm = lat->up[4*x + mu];
            for (int nu = 0; nu < 4; nu++) {
                if (nu == mu) continue;
                int xpn = lat->up[4*x + nu];
                o2_t Wf = o2_mul(o2_mul(U[4*xpm + nu], o2_inv(U[4*xpn + mu])), o2_inv(U[4*x + nu]));
                int xmn = lat->dn[4*x + nu], xpmmn = lat->dn[4*xpm + nu];
                o2_t Wb = o2_mul(o2_mul(o2_inv(U[4*xpmmn + nu]), o2_inv(U[4*xmn + mu])), U[4*xmn + nu]);
                o2_add_field(H, Wf, b);
                o2_add_field(H, Wb, b);
            }
        }
        U[u] = o2_sample_vec(rng, H);
    }
}

/* ndim = 3 (spatial-only, preserves exact RP!) or ndim = 4 (4D isotropic for F*Ftilde!) */
static void smear_su2(const tlat_t *lat, const su2_t *in, su2_t *out, double c_ape, int ndim) {
    for (int x = 0; x < lat->V; x++) {
        if (ndim == 3) out[4*x + 3] = in[4*x + 3];
        for (int mu = 0; mu < ndim; mu++) {
            su2_t sum = in[4*x + mu];
            int xpm = lat->up[4*x + mu];
            for (int nu = 0; nu < ndim; nu++) {
                if (nu == mu) continue;
                int xpn = lat->up[4*x + nu];
                su2_t sf = su2_mul_dag(su2_mul(in[4*x + nu], in[4*xpn + mu]), in[4*xpm + nu]);
                int xmn = lat->dn[4*x + nu], xpmmn = lat->dn[4*xpm + nu];
                su2_t sb = su2_mul(su2_mul(su2_dag(in[4*xmn + nu]), in[4*xmn + mu]), in[4*xpmmn + nu]);
                sum = su2_add(sum, su2_scale(su2_add(sf, sb), c_ape));
            }
            out[4*x + mu] = su2_proj(sum);
        }
    }
}
static void smear_u1(const tlat_t *lat, const double *in, double *out, double c_ape, int ndim) {
    for (int x = 0; x < lat->V; x++) {
        if (ndim == 3) out[4*x + 3] = in[4*x + 3];
        for (int mu = 0; mu < ndim; mu++) {
            double sc = cos(in[4*x + mu]), ss = sin(in[4*x + mu]);
            int xpm = lat->up[4*x + mu];
            for (int nu = 0; nu < ndim; nu++) {
                if (nu == mu) continue;
                int xpn = lat->up[4*x + nu];
                double af = in[4*x + nu] + in[4*xpn + mu] - in[4*xpm + nu];
                int xmn = lat->dn[4*x + nu], xpmmn = lat->dn[4*xpm + nu];
                double ab = -in[4*xmn + nu] + in[4*xmn + mu] + in[4*xpmmn + nu];
                sc += c_ape * (cos(af) + cos(ab));
                ss += c_ape * (sin(af) + sin(ab));
            }
            out[4*x + mu] = (hypot(sc, ss) > 1e-14) ? atan2(ss, sc) : in[4*x + mu];
        }
    }
}
static void smear_o2(const tlat_t *lat, const o2_t *in, o2_t *out, double c_ape, int ndim) {
    for (int x = 0; x < lat->V; x++) {
        if (ndim == 3) out[4*x + 3] = in[4*x + 3];
        for (int mu = 0; mu < ndim; mu++) {
            o2mat_t M = {0.0, 0.0, 0.0, 0.0};
            o2mat_add(&M, in[4*x + mu], 1.0);
            int xpm = lat->up[4*x + mu];
            for (int nu = 0; nu < ndim; nu++) {
                if (nu == mu) continue;
                int xpn = lat->up[4*x + nu];
                o2_t sf = o2_mul(o2_mul(in[4*x + nu], in[4*xpn + mu]), o2_inv(in[4*xpm + nu]));
                int xmn = lat->dn[4*x + nu], xpmmn = lat->dn[4*xpm + nu];
                o2_t sb = o2_mul(o2_mul(o2_inv(in[4*xmn + nu]), in[4*xmn + mu]), in[4*xpmmn + nu]);
                o2mat_add(&M, sf, c_ape);
                o2mat_add(&M, sb, c_ape);
            }
            out[4*x + mu] = o2mat_proj(M);
        }
    }
}

/* ======================= Exact Clover Field Strength F_{mu,nu}(x) ======================= */
/* Four-corner clover average of (P_{mu,nu} - P_{mu,nu}^dag)/2 at site x (exact adjoint tensor!) */
static inline vec3_t clover_su2(const tlat_t *lat, const su2_t *U, int x, int mu, int nu) {
    int xpm = lat->up[4*x + mu], xpn = lat->up[4*x + nu];
    int xmm = lat->dn[4*x + mu], xmn = lat->dn[4*x + nu];
    int xmmpn = lat->up[4*xmm + nu], xmmmn = lat->dn[4*xmm + nu], xpmmn = lat->dn[4*xpm + nu];
    /* Q1 (+mu, +nu): U(x,mu) U(x+mu,nu) U(x+nu,mu)^dag U(x,nu)^dag */
    su2_t Q1 = su2_mul_dag(su2_mul_dag(su2_mul(U[4*x+mu], U[4*xpm+nu]), U[4*xpn+mu]), U[4*x+nu]);
    /* Q2 (+nu, -mu): U(x,nu) U(x-mu+nu,mu)^dag U(x-mu,nu)^dag U(x-mu,mu) */
    su2_t Q2 = su2_mul(su2_mul_dag(su2_mul_dag(U[4*x+nu], U[4*xmmpn+mu]), U[4*xmm+nu]), U[4*xmm+mu]);
    /* Q3 (-mu, -nu): U(x-mu,mu)^dag U(x-mu-nu,nu)^dag U(x-mu-nu,mu) U(x-nu,nu) */
    su2_t Q3 = su2_mul(su2_mul(su2_mul_dag(su2_dag(U[4*xmm+mu]), U[4*xmmmn+nu]), U[4*xmmmn+mu]), U[4*xmn+nu]);
    /* Q4 (-nu, +mu): U(x-nu,nu)^dag U(x-nu,mu) U(x+mu-nu,nu) U(x,mu)^dag */
    su2_t Q4 = su2_mul_dag(su2_mul(su2_mul(su2_dag(U[4*xmn+nu]), U[4*xmn+mu]), U[4*xpmmn+nu]), U[4*x+mu]);
    /* Sum of imaginary parts / 4 -> exact F_{mu,nu} = -F_{nu,mu} transforming as U F U^dag */
    return (vec3_t){
        0.25 * (Q1.a1 + Q2.a1 + Q3.a1 + Q4.a1),
        0.25 * (Q1.a2 + Q2.a2 + Q3.a2 + Q4.a2),
        0.25 * (Q1.a3 + Q2.a3 + Q3.a3 + Q4.a3)
    };
}

static inline double clover_u1(const tlat_t *lat, const double *U, int x, int mu, int nu) {
    int xpm = lat->up[4*x + mu], xpn = lat->up[4*x + nu];
    int xmm = lat->dn[4*x + mu], xmn = lat->dn[4*x + nu];
    int xmmpn = lat->up[4*xmm + nu], xmmmn = lat->dn[4*xmm + nu], xpmmn = lat->dn[4*xpm + nu];
    double a1 = U[4*x+mu] + U[4*xpm+nu] - U[4*xpn+mu] - U[4*x+nu];
    double a2 = U[4*x+nu] - U[4*xmmpn+mu] - U[4*xmm+nu] + U[4*xmm+mu];
    double a3 = -U[4*xmm+mu] - U[4*xmmmn+nu] + U[4*xmmmn+mu] + U[4*xmn+nu];
    double a4 = -U[4*xmn+nu] + U[4*xmn+mu] + U[4*xpmmn+nu] - U[4*x+mu];
    return 0.25 * (sin(a1) + sin(a2) + sin(a3) + sin(a4));
}

static inline double clover_o2(const tlat_t *lat, const o2_t *U, int x, int mu, int nu) {
    int xpm = lat->up[4*x + mu], xpn = lat->up[4*x + nu];
    int xmm = lat->dn[4*x + mu], xmn = lat->dn[4*x + nu];
    int xmmpn = lat->up[4*xmm + nu], xmmmn = lat->dn[4*xmm + nu], xpmmn = lat->dn[4*xpm + nu];
    o2_t Q1 = o2_mul(o2_mul(o2_mul(U[4*x+mu], U[4*xpm+nu]), o2_inv(U[4*xpn+mu])), o2_inv(U[4*x+nu]));
    o2_t Q2 = o2_mul(o2_mul(o2_mul(U[4*x+nu], o2_inv(U[4*xmmpn+mu])), o2_inv(U[4*xmm+nu])), U[4*xmm+mu]);
    o2_t Q3 = o2_mul(o2_mul(o2_mul(o2_inv(U[4*xmm+mu]), o2_inv(U[4*xmmmn+nu])), U[4*xmmmn+mu]), U[4*xmn+nu]);
    o2_t Q4 = o2_mul(o2_mul(o2_mul(o2_inv(U[4*xmn+nu]), U[4*xmn+mu]), U[4*xpmmn+nu]), o2_inv(U[4*x+mu]));
    /* Each Q_k transforms as g Q_k g^{-1}; for s=0, sin(th) transforms as (-1)^{g.s} sin(th)! */
    double s = 0.0;
    if (Q1.s == 0) s += sin(Q1.th);
    if (Q2.s == 0) s += sin(Q2.th);
    if (Q3.s == 0) s += sin(Q3.th);
    if (Q4.s == 0) s += sin(Q4.th);
    return 0.25 * s;
}

static inline double plaq_re_su2(const tlat_t *lat, const su2_t *U, int x, int mu, int nu) {
    int xpm = lat->up[4*x + mu], xpn = lat->up[4*x + nu];
    return su2_mul_dag(su2_mul_dag(su2_mul(U[4*x+mu], U[4*xpm+nu]), U[4*xpn+mu]), U[4*x+nu]).a0;
}
static inline double plaq_re_u1(const tlat_t *lat, const double *U, int x, int mu, int nu) {
    int xpm = lat->up[4*x + mu], xpn = lat->up[4*x + nu];
    return cos(U[4*x+mu] + U[4*xpm+nu] - U[4*xpn+mu] - U[4*x+nu]);
}
static inline double plaq_re_o2(const tlat_t *lat, const o2_t *U, int x, int mu, int nu) {
    int xpm = lat->up[4*x + mu], xpn = lat->up[4*x + nu];
    o2_t P = o2_mul(o2_mul(o2_mul(U[4*x+mu], U[4*xpm+nu]), o2_inv(U[4*xpn+mu])), o2_inv(U[4*x+nu]));
    return (P.s == 0) ? cos(P.th) : 0.0;
}

/* ======================= Evaluate All 8 Signed-Clocks Operators ======================= */
static void eval_signed_clock_ops(
    const tlat_t *lat, int group_id,
    const su2_t *U3_0, const o2_t *U3_1, const double *U3_2,   /* 3-step 3D-APE smeared */
    const su2_t *U4_0, const o2_t *U4_1, const double *U4_2,   /* 2-step 4D-APE smeared (for F*Ftilde) */
    double *ops /* shape [Lt * N_CH] */
) {
    int Lu = lat->L[0], Lv = lat->L[1], Ly = lat->L[2], Lt = lat->L[3];
    int V3 = lat->V3;
    double inv_V3 = 1.0 / (double)V3;
    double two_pi_r = 2.0 * M_PI / (double)Lu;

    /* Scratch buffers for 3D clover B_u, B_v, B_y on a single slice (V3 sites) */
    vec3_t *B3_su2 = (group_id == 0) ? (vec3_t *)malloc((size_t)(3 * V3) * sizeof(vec3_t)) : NULL;
    double *B3_sc  = (group_id != 0) ? (double *)malloc((size_t)(3 * V3) * sizeof(double)) : NULL;

    for (int t = 0; t < Lt; t++) {
        int base = t * V3;
        double inv_0pp = 0.0, inv_adj = 0.0, lp_line = 0.0, lp_adj = 0.0;
        double z_0mp_3d = 0.0, z_0mp_ff = 0.0, z_mmp = 0.0, z_pmm = 0.0;

        /* 1. Plaquette channels (0pp, L^+ line) & precompute 3D clover B_u=F_vy, B_v=F_yu, B_y=F_uv */
        for (int u = 0; u < Lu; u++) {
            double cu   = cos(two_pi_r * (double)u);
            double cu_h = cos(two_pi_r * ((double)u + 0.5));
            for (int v = 0; v < Lv; v++) {
                double cv   = cos(two_pi_r * (double)v);
                double cv_h = cos(two_pi_r * ((double)v + 0.5));
                for (int y = 0; y < Ly; y++) {
                    int x = tidx(Lu, Lv, Ly, Lt, u, v, y, t);
                    int xl = x - base;
                    double p_uv, p_uy, p_vy;
                    if (group_id == 0) {
                        p_uv = plaq_re_su2(lat, U3_0, x, 0, 1);
                        p_uy = plaq_re_su2(lat, U3_0, x, 0, 2);
                        p_vy = plaq_re_su2(lat, U3_0, x, 1, 2);
                        vec3_t Bu = clover_su2(lat, U3_0, x, 1, 2);
                        vec3_t Bv = clover_su2(lat, U3_0, x, 2, 0);
                        vec3_t By = clover_su2(lat, U3_0, x, 0, 1);
                        B3_su2[3*xl + 0] = Bu; B3_su2[3*xl + 1] = Bv; B3_su2[3*xl + 2] = By;
                        z_mmp += vec3_dot(Bu, Bv);
                        z_pmm += vec3_dot(Bv, By);
                        /* 4D clover F*Ftilde = E_u.B_u + E_v.B_v + E_y.B_y */
                        vec3_t Eu4 = clover_su2(lat, U4_0, x, 3, 0);
                        vec3_t Ev4 = clover_su2(lat, U4_0, x, 3, 1);
                        vec3_t Ey4 = clover_su2(lat, U4_0, x, 3, 2);
                        vec3_t Bu4 = clover_su2(lat, U4_0, x, 1, 2);
                        vec3_t Bv4 = clover_su2(lat, U4_0, x, 2, 0);
                        vec3_t By4 = clover_su2(lat, U4_0, x, 0, 1);
                        z_0mp_ff += vec3_dot(Eu4, Bu4) + vec3_dot(Ev4, Bv4) + vec3_dot(Ey4, By4);
                    } else if (group_id == 2) {
                        p_uv = plaq_re_u1(lat, U3_2, x, 0, 1);
                        p_uy = plaq_re_u1(lat, U3_2, x, 0, 2);
                        p_vy = plaq_re_u1(lat, U3_2, x, 1, 2);
                        double Bu = clover_u1(lat, U3_2, x, 1, 2);
                        double Bv = clover_u1(lat, U3_2, x, 2, 0);
                        double By = clover_u1(lat, U3_2, x, 0, 1);
                        B3_sc[3*xl + 0] = Bu; B3_sc[3*xl + 1] = Bv; B3_sc[3*xl + 2] = By;
                        z_mmp += Bu * Bv;
                        z_pmm += Bv * By;
                        double Eu4 = clover_u1(lat, U4_2, x, 3, 0);
                        double Ev4 = clover_u1(lat, U4_2, x, 3, 1);
                        double Ey4 = clover_u1(lat, U4_2, x, 3, 2);
                        double Bu4 = clover_u1(lat, U4_2, x, 1, 2);
                        double Bv4 = clover_u1(lat, U4_2, x, 2, 0);
                        double By4 = clover_u1(lat, U4_2, x, 0, 1);
                        z_0mp_ff += Eu4*Bu4 + Ev4*Bv4 + Ey4*By4;
                    } else {
                        p_uv = plaq_re_o2(lat, U3_1, x, 0, 1);
                        p_uy = plaq_re_o2(lat, U3_1, x, 0, 2);
                        p_vy = plaq_re_o2(lat, U3_1, x, 1, 2);
                        double Bu = clover_o2(lat, U3_1, x, 1, 2);
                        double Bv = clover_o2(lat, U3_1, x, 2, 0);
                        double By = clover_o2(lat, U3_1, x, 0, 1);
                        B3_sc[3*xl + 0] = Bu; B3_sc[3*xl + 1] = Bv; B3_sc[3*xl + 2] = By;
                        z_mmp += Bu * Bv;
                        z_pmm += Bv * By;
                        double Eu4 = clover_o2(lat, U4_1, x, 3, 0);
                        double Ev4 = clover_o2(lat, U4_1, x, 3, 1);
                        double Ey4 = clover_o2(lat, U4_1, x, 3, 2);
                        double Bu4 = clover_o2(lat, U4_1, x, 1, 2);
                        double Bv4 = clover_o2(lat, U4_1, x, 2, 0);
                        double By4 = clover_o2(lat, U4_1, x, 0, 1);
                        z_0mp_ff += Eu4*Bu4 + Ev4*Bv4 + Ey4*By4;
                    }
                    inv_0pp += p_uv + 0.5 * (p_uy + p_vy);
                    if (Lu == 2) lp_line += cu * p_vy + cv * p_uy;
                    else         lp_line += cu_h * (p_uy + p_uv) + cv_h * (p_vy + p_uv);
                }
            }
        }

        /* 2. Single-slice 0^{-+} (<B_u, D_v B_y> - <B_v, D_u B_y>): exact (R_u,R_v,R_y,u<->v) = (-,-,-,-) */
        for (int xl = 0; xl < V3; xl++) {
            int x = base + xl;
            int xpu = lat->up[4*x + 0] - base, xmu = lat->dn[4*x + 0] - base;
            int xpv = lat->up[4*x + 1] - base, xmv = lat->dn[4*x + 1] - base;
            int xmu_g = lat->dn[4*x + 0], xmv_g = lat->dn[4*x + 1];
            if (group_id == 0) {
                vec3_t Bu = B3_su2[3*xl + 0], Bv = B3_su2[3*xl + 1];
                vec3_t By_pv = su2_adj_rot(U3_0[4*x + 1], B3_su2[3*xpv + 2]);
                vec3_t By_mv = su2_adj_rot(su2_dag(U3_0[4*xmv_g + 1]), B3_su2[3*xmv + 2]);
                vec3_t dvBy  = {By_pv.v1 - By_mv.v1, By_pv.v2 - By_mv.v2, By_pv.v3 - By_mv.v3};
                vec3_t By_pu = su2_adj_rot(U3_0[4*x + 0], B3_su2[3*xpu + 2]);
                vec3_t By_mu = su2_adj_rot(su2_dag(U3_0[4*xmu_g + 0]), B3_su2[3*xmu + 2]);
                vec3_t duBy  = {By_pu.v1 - By_mu.v1, By_pu.v2 - By_mu.v2, By_pu.v3 - By_mu.v3};
                z_0mp_3d += vec3_dot(Bu, dvBy) - vec3_dot(Bv, duBy);
            } else if (group_id == 2) {
                double Bu = B3_sc[3*xl + 0], Bv = B3_sc[3*xl + 1];
                double dvBy = B3_sc[3*xpv + 2] - B3_sc[3*xmv + 2];
                double duBy = B3_sc[3*xpu + 2] - B3_sc[3*xmu + 2];
                z_0mp_3d += Bu * dvBy - Bv * duBy;
            } else {
                double Bu = B3_sc[3*xl + 0], Bv = B3_sc[3*xl + 1];
                double s_pv = (U3_1[4*x + 1].s == 0) ? 1.0 : -1.0;
                double s_mv = (U3_1[4*xmv_g + 1].s == 0) ? 1.0 : -1.0;
                double s_pu = (U3_1[4*x + 0].s == 0) ? 1.0 : -1.0;
                double s_mu = (U3_1[4*xmu_g + 0].s == 0) ? 1.0 : -1.0;
                double dvBy = s_pv * B3_sc[3*xpv + 2] - s_mv * B3_sc[3*xmv + 2];
                double duBy = s_pu * B3_sc[3*xpu + 2] - s_mu * B3_sc[3*xmu + 2];
                z_0mp_3d += Bu * dvBy - Bv * duBy;
            }
        }

        /* 3. Center-neutral adjoint / A_2 Polyakov loops (inv_adj & Lp_adj) */
        for (int v = 0; v < Lv; v++) {
            double cv = cos(two_pi_r * (double)v);
            for (int y = 0; y < Ly; y++) {
                double a_u = 0.0;
                if (group_id == 0) {
                    su2_t P = {1.0, 0.0, 0.0, 0.0};
                    for (int u = 0; u < Lu; u++) P = su2_mul(P, U3_0[4*tidx(Lu,Lv,Ly,Lt,u,v,y,t) + 0]);
                    a_u = 4.0 * P.a0 * P.a0 - 1.0;
                } else if (group_id == 2) {
                    double th = 0.0;
                    for (int u = 0; u < Lu; u++) th += U3_2[4*tidx(Lu,Lv,Ly,Lt,u,v,y,t) + 0];
                    a_u = cos(2.0 * th);
                } else {
                    o2_t P = {0, 0.0};
                    for (int u = 0; u < Lu; u++) P = o2_mul(P, U3_1[4*tidx(Lu,Lv,Ly,Lt,u,v,y,t) + 0]);
                    a_u = (P.s == 0) ? cos(2.0 * P.th) : 0.0;
                }
                inv_adj += a_u; lp_adj += cv * a_u;
            }
        }
        for (int u = 0; u < Lu; u++) {
            double cu = cos(two_pi_r * (double)u);
            for (int y = 0; y < Ly; y++) {
                double a_v = 0.0;
                if (group_id == 0) {
                    su2_t P = {1.0, 0.0, 0.0, 0.0};
                    for (int v = 0; v < Lv; v++) P = su2_mul(P, U3_0[4*tidx(Lu,Lv,Ly,Lt,u,v,y,t) + 1]);
                    a_v = 4.0 * P.a0 * P.a0 - 1.0;
                } else if (group_id == 2) {
                    double th = 0.0;
                    for (int v = 0; v < Lv; v++) th += U3_2[4*tidx(Lu,Lv,Ly,Lt,u,v,y,t) + 1];
                    a_v = cos(2.0 * th);
                } else {
                    o2_t P = {0, 0.0};
                    for (int v = 0; v < Lv; v++) P = o2_mul(P, U3_1[4*tidx(Lu,Lv,Ly,Lt,u,v,y,t) + 1]);
                    a_v = (P.s == 0) ? cos(2.0 * P.th) : 0.0;
                }
                inv_adj += a_v; lp_adj += cu * a_v;
            }
        }

        double *row = ops + t * N_CH;
        row[0] = inv_0pp * inv_V3;
        row[1] = inv_adj / (double)(2 * Lu * Ly);
        row[2] = lp_line * inv_V3;
        row[3] = lp_adj  / (double)(2 * Lu * Ly);
        row[4] = z_0mp_3d * inv_V3;
        row[5] = z_0mp_ff * inv_V3;
        row[6] = z_mmp * inv_V3;
        row[7] = z_pmm * inv_V3;
    }
    if (B3_su2) free(B3_su2);
    if (B3_sc)  free(B3_sc);
}

static void eval_o2_det_lines(const tlat_t *lat, const o2_t *U1, double det_out[4]) {
    int Lu = lat->L[0], Lv = lat->L[1], Ly = lat->L[2], Lt = lat->L[3];
    double s0 = 0.0, s1 = 0.0, s2 = 0.0, s3 = 0.0;
    for (int t = 0; t < Lt; t++) for (int v = 0; v < Lv; v++) for (int y = 0; y < Ly; y++) {
        int p = 0; for (int u = 0; u < Lu; u++) p ^= U1[4*tidx(Lu,Lv,Ly,Lt,u,v,y,t) + 0].s;
        s0 += (p == 0) ? 1.0 : -1.0;
    }
    for (int t = 0; t < Lt; t++) for (int u = 0; u < Lu; u++) for (int y = 0; y < Ly; y++) {
        int p = 0; for (int v = 0; v < Lv; v++) p ^= U1[4*tidx(Lu,Lv,Ly,Lt,u,v,y,t) + 1].s;
        s1 += (p == 0) ? 1.0 : -1.0;
    }
    for (int t = 0; t < Lt; t++) for (int u = 0; u < Lu; u++) for (int v = 0; v < Lv; v++) {
        int p = 0; for (int y = 0; y < Ly; y++) p ^= U1[4*tidx(Lu,Lv,Ly,Lt,u,v,y,t) + 2].s;
        s2 += (p == 0) ? 1.0 : -1.0;
    }
    for (int u = 0; u < Lu; u++) for (int v = 0; v < Lv; v++) for (int y = 0; y < Ly; y++) {
        int p = 0; for (int t = 0; t < Lt; t++) p ^= U1[4*tidx(Lu,Lv,Ly,Lt,u,v,y,t) + 3].s;
        s3 += (p == 0) ? 1.0 : -1.0;
    }
    det_out[0] = s0 / (double)(Lt * Lv * Ly);
    det_out[1] = s1 / (double)(Lt * Lu * Ly);
    det_out[2] = s2 / (double)(Lt * Lu * Lv);
    det_out[3] = s3 / (double)(Lu * Lv * Ly);
}

/* ======================= Exported Self-Test: Exact Gauge + ALL Reflection Parities ======================= */
void test_signed_clocks_parities(int group_id, int r, uint64_t seed, double *out_errs /* length 5 */) {
    /*
     * Verifies EXACT gauge invariance + exact transformation signs under R_u, R_v, R_y, and u<->v
     * for EVERY channel c = 0..7 on a random 4D configuration (unsmeared + smeared):
     *   ch 0 (inv_0pp) : R_u=+1, R_v=+1, R_y=+1, S_uv=+1
     *   ch 1 (inv_adj) : R_u=+1, R_v=+1, R_y=+1, S_uv=+1
     *   ch 2 (Lp_line) : R_u=+1, R_v=+1, R_y=+1, S_uv=+1
     *   ch 3 (Lp_adj)  : R_u=+1, R_v=+1, R_y=+1, S_uv=+1
     *   ch 4 (0mp_3d)  : R_u=-1, R_v=-1, R_y=-1, S_uv=-1
     *   ch 5 (0mp_FF)  : R_u=-1, R_v=-1, R_y=-1, S_uv=-1
     *   ch 6 (Z_mmp)   : R_u=-1, R_v=-1, R_y=+1, S_uv=+1
     *   ch 7 (Z_pmm)   : R_u=+1, R_v=-1, R_y=-1 (no S_uv symmetry -> skip S_uv check on ch 7)
     * out_errs = [max_gauge, max_Ru, max_Rv, max_Ry, max_Suv]
     */
    const double sRu[N_CH]  = {+1, +1, +1, +1, -1, -1, -1, +1};
    const double sRv[N_CH]  = {+1, +1, +1, +1, -1, -1, -1, -1};
    const double sRy[N_CH]  = {+1, +1, +1, +1, -1, -1, +1, -1};
    const double sSuv[N_CH] = {+1, +1, +1, +1, -1, -1, +1,  0};

    int Lu = r, Lv = r, Ly = 2 * r, Lt = 4;
    tlat_t lat; tlat_init(&lat, Lu, Lv, Ly, Lt);
    int Nl = 4 * lat.V;
    rng_t rng; rng_init(&rng, seed);

    /* Create 6 configs: 0=ref, 1=gauge, 2=R_u, 3=R_v, 4=R_y, 5=S_uv */
    double *ops[6];
    for (int m = 0; m < 6; m++) ops[m] = (double *)calloc((size_t)(Lt * N_CH), sizeof(double));

    if (group_id == 0) {
        su2_t *U[6];
        for (int m = 0; m < 6; m++) U[m] = (su2_t *)malloc((size_t)Nl * sizeof(su2_t));
        su2_t *g = (su2_t *)malloc((size_t)lat.V * sizeof(su2_t));
        for (int x = 0; x < lat.V; x++) g[x] = su2_sample_hb(&rng, 0.0);
        for (int i = 0; i < Nl; i++) U[0][i] = su2_sample_hb(&rng, 0.0);
        for (int x = 0; x < lat.V; x++) for (int mu = 0; mu < 4; mu++)
            U[1][4*x+mu] = su2_mul_dag(su2_mul(g[x], U[0][4*x+mu]), g[lat.up[4*x+mu]]);
        for (int t = 0; t < Lt; t++) for (int u = 0; u < Lu; u++) for (int v = 0; v < Lv; v++) for (int y = 0; y < Ly; y++) {
            int x = tidx(Lu,Lv,Ly,Lt,u,v,y,t);
            int um = (Lu-u)%Lu, um1 = (Lu-1-u)%Lu;
            int vm = (Lv-v)%Lv, vm1 = (Lv-1-v)%Lv;
            int ym = (Ly-y)%Ly, ym1 = (Ly-1-y)%Ly;
            U[2][4*x+0] = su2_dag(U[0][4*tidx(Lu,Lv,Ly,Lt,um1,v,y,t)+0]);
            U[2][4*x+1] = U[0][4*tidx(Lu,Lv,Ly,Lt,um,v,y,t)+1];
            U[2][4*x+2] = U[0][4*tidx(Lu,Lv,Ly,Lt,um,v,y,t)+2];
            U[2][4*x+3] = U[0][4*tidx(Lu,Lv,Ly,Lt,um,v,y,t)+3];
            U[3][4*x+0] = U[0][4*tidx(Lu,Lv,Ly,Lt,u,vm,y,t)+0];
            U[3][4*x+1] = su2_dag(U[0][4*tidx(Lu,Lv,Ly,Lt,u,vm1,y,t)+1]);
            U[3][4*x+2] = U[0][4*tidx(Lu,Lv,Ly,Lt,u,vm,y,t)+2];
            U[3][4*x+3] = U[0][4*tidx(Lu,Lv,Ly,Lt,u,vm,y,t)+3];
            U[4][4*x+0] = U[0][4*tidx(Lu,Lv,Ly,Lt,u,v,ym,t)+0];
            U[4][4*x+1] = U[0][4*tidx(Lu,Lv,Ly,Lt,u,v,ym,t)+1];
            U[4][4*x+2] = su2_dag(U[0][4*tidx(Lu,Lv,Ly,Lt,u,v,ym1,t)+2]);
            U[4][4*x+3] = U[0][4*tidx(Lu,Lv,Ly,Lt,u,v,ym,t)+3];
            int xs = tidx(Lu,Lv,Ly,Lt,v,u,y,t);
            U[5][4*x+0] = U[0][4*xs+1]; U[5][4*x+1] = U[0][4*xs+0];
            U[5][4*x+2] = U[0][4*xs+2]; U[5][4*x+3] = U[0][4*xs+3];
        }
        su2_t *Sa = (su2_t *)malloc((size_t)Nl * sizeof(su2_t));
        su2_t *Sb = (su2_t *)malloc((size_t)Nl * sizeof(su2_t));
        su2_t *S4 = (su2_t *)malloc((size_t)Nl * sizeof(su2_t));
        for (int m = 0; m < 6; m++) {
            smear_su2(&lat, U[m], Sa, 0.5, 3); smear_su2(&lat, Sa, Sb, 0.5, 3); smear_su2(&lat, Sb, Sa, 0.5, 3);
            smear_su2(&lat, U[m], Sb, 0.45, 4); smear_su2(&lat, Sb, S4, 0.45, 4);
            eval_signed_clock_ops(&lat, 0, Sa, NULL, NULL, S4, NULL, NULL, ops[m]);
        }
        free(g); free(Sa); free(Sb); free(S4);
        for (int m = 0; m < 6; m++) free(U[m]);
    } else if (group_id == 2) {
        double *U[6];
        for (int m = 0; m < 6; m++) U[m] = (double *)malloc((size_t)Nl * sizeof(double));
        double *g = (double *)malloc((size_t)lat.V * sizeof(double));
        for (int x = 0; x < lat.V; x++) g[x] = (2.0 * rng_u01(&rng) - 1.0) * M_PI;
        for (int i = 0; i < Nl; i++) U[0][i] = (2.0 * rng_u01(&rng) - 1.0) * M_PI;
        for (int x = 0; x < lat.V; x++) for (int mu = 0; mu < 4; mu++)
            U[1][4*x+mu] = wrap_pi(g[x] + U[0][4*x+mu] - g[lat.up[4*x+mu]]);
        for (int t = 0; t < Lt; t++) for (int u = 0; u < Lu; u++) for (int v = 0; v < Lv; v++) for (int y = 0; y < Ly; y++) {
            int x = tidx(Lu,Lv,Ly,Lt,u,v,y,t);
            int um = (Lu-u)%Lu, um1 = (Lu-1-u)%Lu;
            int vm = (Lv-v)%Lv, vm1 = (Lv-1-v)%Lv;
            int ym = (Ly-y)%Ly, ym1 = (Ly-1-y)%Ly;
            U[2][4*x+0] = -U[0][4*tidx(Lu,Lv,Ly,Lt,um1,v,y,t)+0];
            U[2][4*x+1] =  U[0][4*tidx(Lu,Lv,Ly,Lt,um,v,y,t)+1];
            U[2][4*x+2] =  U[0][4*tidx(Lu,Lv,Ly,Lt,um,v,y,t)+2];
            U[2][4*x+3] =  U[0][4*tidx(Lu,Lv,Ly,Lt,um,v,y,t)+3];
            U[3][4*x+0] =  U[0][4*tidx(Lu,Lv,Ly,Lt,u,vm,y,t)+0];
            U[3][4*x+1] = -U[0][4*tidx(Lu,Lv,Ly,Lt,u,vm1,y,t)+1];
            U[3][4*x+2] =  U[0][4*tidx(Lu,Lv,Ly,Lt,u,vm,y,t)+2];
            U[3][4*x+3] =  U[0][4*tidx(Lu,Lv,Ly,Lt,u,vm,y,t)+3];
            U[4][4*x+0] =  U[0][4*tidx(Lu,Lv,Ly,Lt,u,v,ym,t)+0];
            U[4][4*x+1] =  U[0][4*tidx(Lu,Lv,Ly,Lt,u,v,ym,t)+1];
            U[4][4*x+2] = -U[0][4*tidx(Lu,Lv,Ly,Lt,u,v,ym1,t)+2];
            U[4][4*x+3] =  U[0][4*tidx(Lu,Lv,Ly,Lt,u,v,ym,t)+3];
            int xs = tidx(Lu,Lv,Ly,Lt,v,u,y,t);
            U[5][4*x+0] = U[0][4*xs+1]; U[5][4*x+1] = U[0][4*xs+0];
            U[5][4*x+2] = U[0][4*xs+2]; U[5][4*x+3] = U[0][4*xs+3];
        }
        double *Sa = (double *)malloc((size_t)Nl * sizeof(double));
        double *Sb = (double *)malloc((size_t)Nl * sizeof(double));
        double *S4 = (double *)malloc((size_t)Nl * sizeof(double));
        for (int m = 0; m < 6; m++) {
            smear_u1(&lat, U[m], Sa, 0.5, 3); smear_u1(&lat, Sa, Sb, 0.5, 3); smear_u1(&lat, Sb, Sa, 0.5, 3);
            smear_u1(&lat, U[m], Sb, 0.45, 4); smear_u1(&lat, Sb, S4, 0.45, 4);
            eval_signed_clock_ops(&lat, 2, NULL, NULL, Sa, NULL, NULL, S4, ops[m]);
        }
        free(g); free(Sa); free(Sb); free(S4);
        for (int m = 0; m < 6; m++) free(U[m]);
    } else {
        o2_t *U[6];
        for (int m = 0; m < 6; m++) U[m] = (o2_t *)malloc((size_t)Nl * sizeof(o2_t));
        o2_t *g = (o2_t *)malloc((size_t)lat.V * sizeof(o2_t));
        for (int x = 0; x < lat.V; x++) g[x] = (o2_t){(rng_u01(&rng) < 0.5) ? 0 : 1, (2.0*rng_u01(&rng)-1.0)*M_PI};
        for (int i = 0; i < Nl; i++) U[0][i] = (o2_t){(rng_u01(&rng) < 0.5) ? 0 : 1, (2.0*rng_u01(&rng)-1.0)*M_PI};
        for (int x = 0; x < lat.V; x++) for (int mu = 0; mu < 4; mu++)
            U[1][4*x+mu] = o2_mul(o2_mul(g[x], U[0][4*x+mu]), o2_inv(g[lat.up[4*x+mu]]));
        for (int t = 0; t < Lt; t++) for (int u = 0; u < Lu; u++) for (int v = 0; v < Lv; v++) for (int y = 0; y < Ly; y++) {
            int x = tidx(Lu,Lv,Ly,Lt,u,v,y,t);
            int um = (Lu-u)%Lu, um1 = (Lu-1-u)%Lu;
            int vm = (Lv-v)%Lv, vm1 = (Lv-1-v)%Lv;
            int ym = (Ly-y)%Ly, ym1 = (Ly-1-y)%Ly;
            U[2][4*x+0] = o2_inv(U[0][4*tidx(Lu,Lv,Ly,Lt,um1,v,y,t)+0]);
            U[2][4*x+1] = U[0][4*tidx(Lu,Lv,Ly,Lt,um,v,y,t)+1];
            U[2][4*x+2] = U[0][4*tidx(Lu,Lv,Ly,Lt,um,v,y,t)+2];
            U[2][4*x+3] = U[0][4*tidx(Lu,Lv,Ly,Lt,um,v,y,t)+3];
            U[3][4*x+0] = U[0][4*tidx(Lu,Lv,Ly,Lt,u,vm,y,t)+0];
            U[3][4*x+1] = o2_inv(U[0][4*tidx(Lu,Lv,Ly,Lt,u,vm1,y,t)+1]);
            U[3][4*x+2] = U[0][4*tidx(Lu,Lv,Ly,Lt,u,vm,y,t)+2];
            U[3][4*x+3] = U[0][4*tidx(Lu,Lv,Ly,Lt,u,vm,y,t)+3];
            U[4][4*x+0] = U[0][4*tidx(Lu,Lv,Ly,Lt,u,v,ym,t)+0];
            U[4][4*x+1] = U[0][4*tidx(Lu,Lv,Ly,Lt,u,v,ym,t)+1];
            U[4][4*x+2] = o2_inv(U[0][4*tidx(Lu,Lv,Ly,Lt,u,v,ym1,t)+2]);
            U[4][4*x+3] = U[0][4*tidx(Lu,Lv,Ly,Lt,u,v,ym,t)+3];
            int xs = tidx(Lu,Lv,Ly,Lt,v,u,y,t);
            U[5][4*x+0] = U[0][4*xs+1]; U[5][4*x+1] = U[0][4*xs+0];
            U[5][4*x+2] = U[0][4*xs+2]; U[5][4*x+3] = U[0][4*xs+3];
        }
        o2_t *Sa = (o2_t *)malloc((size_t)Nl * sizeof(o2_t));
        o2_t *Sb = (o2_t *)malloc((size_t)Nl * sizeof(o2_t));
        o2_t *S4 = (o2_t *)malloc((size_t)Nl * sizeof(o2_t));
        for (int m = 0; m < 6; m++) {
            smear_o2(&lat, U[m], Sa, 0.5, 3); smear_o2(&lat, Sa, Sb, 0.5, 3); smear_o2(&lat, Sb, Sa, 0.5, 3);
            smear_o2(&lat, U[m], Sb, 0.45, 4); smear_o2(&lat, Sb, S4, 0.45, 4);
            eval_signed_clock_ops(&lat, 1, NULL, Sa, NULL, NULL, S4, NULL, ops[m]);
        }
        free(g); free(Sa); free(Sb); free(S4);
        for (int m = 0; m < 6; m++) free(U[m]);
    }

    double eg = 0.0, eru = 0.0, erv = 0.0, ery = 0.0, esuv = 0.0;
    for (int t = 0; t < Lt; t++)
    for (int c = 0; c < N_CH; c++) {
        int i = t * N_CH + c;
        eg  = fmax(eg,  fabs(ops[1][i] - ops[0][i]));
        eru = fmax(eru, fabs(ops[2][i] - sRu[c] * ops[0][i]));
        erv = fmax(erv, fabs(ops[3][i] - sRv[c] * ops[0][i]));
        ery = fmax(ery, fabs(ops[4][i] - sRy[c] * ops[0][i]));
        if (sSuv[c] != 0.0) esuv = fmax(esuv, fabs(ops[5][i] - sSuv[c] * ops[0][i]));
    }
    out_errs[0] = eg; out_errs[1] = eru; out_errs[2] = erv; out_errs[3] = ery; out_errs[4] = esuv;
    for (int m = 0; m < 6; m++) free(ops[m]);
    tlat_free(&lat);
}

/* ======================= Exported Production Chain: `WILSON_SIGNED_CLOCKS` ======================= */
void run_signed_clocks_chain(
    int group_id,      /* 0=SU(2), 1=TRUE O(2), 2=U(1) */
    int r,             /* r x r x (4r) x (4r) */
    int init_mode,     /* 0=ordered (mandatory for TRUE O(2)!), 1=random */
    double b,
    int n_therm,
    int n_meas,
    int n_skip,
    uint64_t seed,
    double *means_out, /* length N_CH */
    double *corr_out,  /* length N_CH * (2*r + 1) */
    double *diag_out   /* length 6: [avg_plaq_spatial, det0..det3, 0] */
) {
    int Lu = r, Lv = r, Ly = 4 * r, Lt = 4 * r;
    int max_dt = Lt / 2, ndt = max_dt + 1;
    memset(means_out, 0, (size_t)N_CH * sizeof(double));
    memset(corr_out, 0, (size_t)(N_CH * ndt) * sizeof(double));
    memset(diag_out, 0, 6 * sizeof(double));

    tlat_t lat; tlat_init(&lat, Lu, Lv, Ly, Lt);
    int Nl = 4 * lat.V;
    rng_t rng; rng_init(&rng, seed);

    su2_t *U0 = NULL, *S0a = NULL, *S0b = NULL, *S04 = NULL;
    o2_t  *U1 = NULL, *S1a = NULL, *S1b = NULL, *S14 = NULL;
    double *U2 = NULL, *S2a = NULL, *S2b = NULL, *S24 = NULL;

    if (group_id == 0) {
        U0 = (su2_t *)malloc((size_t)Nl * sizeof(su2_t));
        S0a = (su2_t *)malloc((size_t)Nl * sizeof(su2_t));
        S0b = (su2_t *)malloc((size_t)Nl * sizeof(su2_t));
        S04 = (su2_t *)malloc((size_t)Nl * sizeof(su2_t));
        for (int i = 0; i < Nl; i++)
            U0[i] = (init_mode == 0) ? (su2_t){1.0, 0.0, 0.0, 0.0} : su2_sample_hb(&rng, 0.0);
    } else if (group_id == 2) {
        U2 = (double *)malloc((size_t)Nl * sizeof(double));
        S2a = (double *)malloc((size_t)Nl * sizeof(double));
        S2b = (double *)malloc((size_t)Nl * sizeof(double));
        S24 = (double *)malloc((size_t)Nl * sizeof(double));
        for (int i = 0; i < Nl; i++)
            U2[i] = (init_mode == 0) ? 0.0 : (2.0 * rng_u01(&rng) - 1.0) * M_PI;
    } else {
        U1 = (o2_t *)malloc((size_t)Nl * sizeof(o2_t));
        S1a = (o2_t *)malloc((size_t)Nl * sizeof(o2_t));
        S1b = (o2_t *)malloc((size_t)Nl * sizeof(o2_t));
        S14 = (o2_t *)malloc((size_t)Nl * sizeof(o2_t));
        for (int i = 0; i < Nl; i++)
            U1[i] = (init_mode == 0) ? (o2_t){0, 0.0}
                                     : (o2_t){(rng_u01(&rng) < 0.5) ? 0 : 1, (2.0 * rng_u01(&rng) - 1.0) * M_PI};
    }

    for (int th = 0; th < n_therm; th++) {
        if (group_id == 0)      { sweep_su2(&lat, U0, b, 0, &rng); sweep_su2(&lat, U0, b, 1, &rng); }
        else if (group_id == 2) { sweep_u1(&lat, U2, b, 0, &rng);  sweep_u1(&lat, U2, b, 1, &rng);  }
        else                    { sweep_o2(&lat, U1, b, &rng);     sweep_o2(&lat, U1, b, &rng);     }
    }

    double *ops = (double *)malloc((size_t)(Lt * N_CH) * sizeof(double));
    double plaq_sum = 0.0;
    double det_acc[4] = {0.0, 0.0, 0.0, 0.0};

    for (int m = 0; m < n_meas; m++) {
        for (int sk = 0; sk < n_skip; sk++) {
            if (group_id == 0)      { sweep_su2(&lat, U0, b, 0, &rng); sweep_su2(&lat, U0, b, 1, &rng); }
            else if (group_id == 2) { sweep_u1(&lat, U2, b, 0, &rng);  sweep_u1(&lat, U2, b, 1, &rng);  }
            else                    { sweep_o2(&lat, U1, b, &rng);     sweep_o2(&lat, U1, b, &rng);     }
        }
        if (group_id == 0) {
            smear_su2(&lat, U0, S0a, 0.5, 3); smear_su2(&lat, S0a, S0b, 0.5, 3); smear_su2(&lat, S0b, S0a, 0.5, 3);
            smear_su2(&lat, U0, S0b, 0.45, 4); smear_su2(&lat, S0b, S04, 0.45, 4);
            eval_signed_clock_ops(&lat, 0, S0a, NULL, NULL, S04, NULL, NULL, ops);
            /* unsmeared spatial plaq diag */
            double ps = 0.0;
            for (int x = 0; x < lat.V; x++) ps += plaq_re_su2(&lat, U0, x, 0, 1);
            plaq_sum += ps / (double)lat.V;
        } else if (group_id == 2) {
            smear_u1(&lat, U2, S2a, 0.5, 3); smear_u1(&lat, S2a, S2b, 0.5, 3); smear_u1(&lat, S2b, S2a, 0.5, 3);
            smear_u1(&lat, U2, S2b, 0.45, 4); smear_u1(&lat, S2b, S24, 0.45, 4);
            eval_signed_clock_ops(&lat, 2, NULL, NULL, S2a, NULL, NULL, S24, ops);
            double ps = 0.0;
            for (int x = 0; x < lat.V; x++) ps += plaq_re_u1(&lat, U2, x, 0, 1);
            plaq_sum += ps / (double)lat.V;
        } else {
            smear_o2(&lat, U1, S1a, 0.5, 3); smear_o2(&lat, S1a, S1b, 0.5, 3); smear_o2(&lat, S1b, S1a, 0.5, 3);
            smear_o2(&lat, U1, S1b, 0.45, 4); smear_o2(&lat, S1b, S14, 0.45, 4);
            eval_signed_clock_ops(&lat, 1, NULL, S1a, NULL, NULL, S14, NULL, ops);
            double ps = 0.0;
            for (int x = 0; x < lat.V; x++) ps += plaq_re_o2(&lat, U1, x, 0, 1);
            plaq_sum += ps / (double)lat.V;
            double dl[4]; eval_o2_det_lines(&lat, U1, dl);
            for (int a = 0; a < 4; a++) det_acc[a] += dl[a];
        }

        for (int c = 0; c < N_CH; c++) {
            double cm = 0.0;
            for (int t = 0; t < Lt; t++) cm += ops[t * N_CH + c];
            means_out[c] += cm / (double)Lt;
            for (int dt = 0; dt <= max_dt; dt++) {
                double cc = 0.0;
                for (int t = 0; t < Lt; t++) {
                    int tp = (t + dt) % Lt;
                    cc += ops[t * N_CH + c] * ops[tp * N_CH + c];
                }
                corr_out[c * ndt + dt] += cc / (double)Lt;
            }
        }
    }

    double inv_m = 1.0 / (double)n_meas;
    for (int c = 0; c < N_CH; c++) {
        means_out[c] *= inv_m;
        for (int dt = 0; dt <= max_dt; dt++) corr_out[c * ndt + dt] *= inv_m;
    }
    diag_out[0] = plaq_sum * inv_m;
    for (int a = 0; a < 4; a++) diag_out[1 + a] = det_acc[a] * inv_m;

    free(ops);
    if (U0) { free(U0); free(S0a); free(S0b); free(S04); }
    if (U1) { free(U1); free(S1a); free(S1b); free(S14); }
    if (U2) { free(U2); free(S2a); free(S2b); free(S24); }
    tlat_free(&lat);
}
