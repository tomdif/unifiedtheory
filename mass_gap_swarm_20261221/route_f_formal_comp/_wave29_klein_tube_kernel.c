/*
 * _wave29_klein_tube_kernel.c
 *
 * Wave 29 12-Core C Kernel for OpenAI's `WILSON_KLEIN_TUBES.md` (Eq. 1 & §6)
 * on square tubes r x r x (4r) x (4r) for 4D SU(2), 4D U(1), and TRUE 4D O(2).
 *
 * Strictly TRUE O(2) = Z_2 \ltimes U(1):
 *   o2_t = { int s (0=rot, 1=refl); double th; }
 *   involution: (1, th)^2 = (0, 0), reflection trace = 0 identically.
 *
 * Measures 8 exact time-slice neutral operators (with 3D spatial APE smearing
 * localized strictly within each fixed-t 3D slice -> exact RP & symmetry preservation!):
 *   ch 0: inv_plq_sm0     (p=0, R_u,R_v,R_y,u<->v-even, unsmeared spatial plaquettes)
 *   ch 1: inv_plq_sm3     (p=0, R_u,R_v,R_y,u<->v-even, 3-step 3D-APE spatial plaquettes)
 *   ch 2: inv_adj_sm0     (p=0, R_u,R_v,R_y,u<->v-even, unsmeared adjoint / A_2 Polyakov)
 *   ch 3: inv_adj_sm3     (p=0, R_u,R_v,R_y,u<->v-even, 3-step 3D-APE adjoint / A_2 Polyakov)
 *   ch 4: line_trans_sm3  (§6 p_u=2pi/r + u<->v, R_u,R_v,R_y,u<->v-even, P_uy/P_uv/P_vy)
 *   ch 5: line_site_sm3   (§6 p_u=2pi/r + u<->v, R_u,R_v,R_y,u<->v-even, site-localized Q_u/Q_v)
 *   ch 6: line_adj_sm3    (§6 p_u=2pi/r + u<->v, R_u,R_v,R_y,u<->v-even, adjoint/A_2 Polyakov)
 *   ch 7: line_1ph_u1_sm3 (§6 p_u=2pi/r, R_u-even 1-photon sin(theta_uy) for U(1) exact check)
 *
 * Also tracks noncontractible determinant-line products det_lines[0..3] for TRUE O(2)
 * per `WILSON_PAIRED_ROWS.md` §2.
 *
 * Compile: clang -O3 -Wall -Wextra -Werror -shared -fPIC _wave29_klein_tube_kernel.c -o _wave29_klein_tube_kernel.so -lm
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

/* TRUE O(2) = Z_2 \ltimes U(1): s=0 rotation R(th), s=1 reflection C*R(th), C^2 = +I */
typedef struct { int s; double th; } o2_t;
typedef struct { double c0, s0, c1, s1; } o2mat_t; /* linear combo in R^{2x2} basis {R, C*R} */

static inline o2_t o2_mul(o2_t a, o2_t b) {
    if (b.s == 0) return (o2_t){a.s, wrap_pi(a.th + b.th)};
    else          return (o2_t){a.s ^ 1, wrap_pi(-a.th + b.th)};
}
static inline o2_t o2_inv(o2_t a) {
    if (a.s == 0) return (o2_t){0, wrap_pi(-a.th)};
    else          return (o2_t){1, wrap_pi(a.th)};
}
static inline void o2_add_field(double H[4], o2_t W, double w) {
    /* Contribution to Tr(U * W)/2 = (s_U == s_W) * cos(th_U + (s_U? -th_W : th_W))?
     * Wait: check exact matrix product M(s, th) = C^s R(th):
     *   M(0, th) = [[cos th, -sin th], [sin th, cos th]]
     *   M(1, th) = [[cos th,  sin th], [sin th, -cos th]]
     *   Tr(M(0,a)*M(0,b))/2 = cos(a+b)
     *   Tr(M(1,a)*M(1,b))/2 = cos(a-b)
     *   Tr(M(0,a)*M(1,b))/2 = 0
     * Hence Tr(U * W)/2 =
     *   s_U = 0, s_W = 0: cos(th_U)*cos(th_W) - sin(th_U)*sin(th_W)  -> H[0]+=w*cos(th_W), H[1]-=w*sin(th_W)
     *   s_U = 1, s_W = 1: cos(th_U)*cos(th_W) + sin(th_U)*sin(th_W)  -> H[2]+=w*cos(th_W), H[3]+=w*sin(th_W)
     */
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
    /* Exact Frobenius-nearest element of O(2) to 2x2 matrix M = c0*R(0)+s0*R(pi/2)+c1*C+s1*C*R(pi/2):
     *   Tr(M^T R(th))/2 = c0 cos th + s0 sin th  (max = hypot(c0, s0) at atan2(s0, c0))
     *   Tr(M^T C R(th))/2 = c1 cos th + s1 sin th (max = hypot(c1, s1) at atan2(s1, c1))
     */
    double n0 = hypot(M.c0, M.s0);
    double n1 = hypot(M.c1, M.s1);
    if (n0 >= n1) return (o2_t){0, (n0 > 1e-14) ? atan2(M.s0, M.c0) : 0.0};
    else          return (o2_t){1, (n1 > 1e-14) ? atan2(M.s1, M.c1) : 0.0};
}

/* ======================= 4D Tube Lattice Geometry (Lu x Lv x Ly x Lt) ======================= */
typedef struct {
    int L[4], V, V3;
    int *up, *dn;
    uint8_t *par;
} tlat_t;

static inline int tidx(int Lu, int Lv, int Ly, int Lt, int u, int v, int y, int t) {
    return (((t * Lu + u) * Lv + v) * Ly + y) + 0 * Lt; /* t outermost for cache-friendly 3D slices! */
}

static void tlat_init(tlat_t *lat, int Lu, int Lv, int Ly, int Lt) {
    lat->L[0] = Lu; lat->L[1] = Lv; lat->L[2] = Ly; lat->L[3] = Lt;
    lat->V3 = Lu * Lv * Ly;
    lat->V = lat->V3 * Lt;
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

/* ======================= Heat-Bath + Overrelaxation Sweeps ======================= */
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

/* ======================= 3D Spatial APE Smearing (Strictly Within Each Fixed-t Slice) ======================= */
static void smear_3d_su2(const tlat_t *lat, const su2_t *in, su2_t *out, double c_ape) {
    for (int x = 0; x < lat->V; x++) {
        out[4*x + 3] = in[4*x + 3];
        for (int mu = 0; mu < 3; mu++) {
            su2_t sum = in[4*x + mu];
            int xpm = lat->up[4*x + mu];
            for (int nu = 0; nu < 3; nu++) {
                if (nu == mu) continue;
                int xpn = lat->up[4*x + nu];
                /* Forward spatial staple parallel to U(x,mu): U(x,nu) U(x+nu,mu) U(x+mu,nu)^dag */
                su2_t sf = su2_mul_dag(su2_mul(in[4*x + nu], in[4*xpn + mu]), in[4*xpm + nu]);
                /* Backward spatial staple: U(x-nu,nu)^dag U(x-nu,mu) U(x+mu-nu,nu) */
                int xmn = lat->dn[4*x + nu], xpmmn = lat->dn[4*xpm + nu];
                su2_t sb = su2_mul(su2_mul(su2_dag(in[4*xmn + nu]), in[4*xmn + mu]), in[4*xpmmn + nu]);
                sum = su2_add(sum, su2_scale(su2_add(sf, sb), c_ape));
            }
            out[4*x + mu] = su2_proj(sum);
        }
    }
}

static void smear_3d_u1(const tlat_t *lat, const double *in, double *out, double c_ape) {
    for (int x = 0; x < lat->V; x++) {
        out[4*x + 3] = in[4*x + 3];
        for (int mu = 0; mu < 3; mu++) {
            double sc = cos(in[4*x + mu]), ss = sin(in[4*x + mu]);
            int xpm = lat->up[4*x + mu];
            for (int nu = 0; nu < 3; nu++) {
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

static void smear_3d_o2(const tlat_t *lat, const o2_t *in, o2_t *out, double c_ape) {
    for (int x = 0; x < lat->V; x++) {
        out[4*x + 3] = in[4*x + 3];
        for (int mu = 0; mu < 3; mu++) {
            o2mat_t M = {0.0, 0.0, 0.0, 0.0};
            o2mat_add(&M, in[4*x + mu], 1.0);
            int xpm = lat->up[4*x + mu];
            for (int nu = 0; nu < 3; nu++) {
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

/* ======================= Exact `WILSON_KLEIN_TUBES` Time-Slice Observables ======================= */
static inline double plaq_re_su2(const tlat_t *lat, const su2_t *U, int x, int mu, int nu) {
    int xpm = lat->up[4*x + mu], xpn = lat->up[4*x + nu];
    return su2_mul_dag(su2_mul_dag(su2_mul(U[4*x+mu], U[4*xpm+nu]), U[4*xpn+mu]), U[4*x+nu]).a0;
}
static inline double plaq_ang_u1(const tlat_t *lat, const double *U, int x, int mu, int nu) {
    int xpm = lat->up[4*x + mu], xpn = lat->up[4*x + nu];
    return U[4*x+mu] + U[4*xpm+nu] - U[4*xpn+mu] - U[4*x+nu];
}
static inline double plaq_re_o2(const tlat_t *lat, const o2_t *U, int x, int mu, int nu) {
    int xpm = lat->up[4*x + mu], xpn = lat->up[4*x + nu];
    o2_t P = o2_mul(o2_mul(o2_mul(U[4*x+mu], U[4*xpm+nu]), o2_inv(U[4*xpn+mu])), o2_inv(U[4*x+nu]));
    return (P.s == 0) ? cos(P.th) : 0.0;
}

static void eval_slice_ops(
    const tlat_t *lat, int group_id,
    const su2_t *U0, const o2_t *U1, const double *U2,
    int is_smeared,
    double *ops /* shape [Lt * N_CH] */
) {
    int Lu = lat->L[0], Lv = lat->L[1], Ly = lat->L[2], Lt = lat->L[3];
    double inv_V3 = 1.0 / (double)lat->V3;
    double two_pi_r = 2.0 * M_PI / (double)Lu; /* Lu == Lv == r */

    for (int t = 0; t < Lt; t++) {
        double inv_plq = 0.0, inv_adj = 0.0;
        double line_tr = 0.0, line_st = 0.0, line_adj = 0.0, line_1ph = 0.0;

        /* 1. Spatial plaquettes on slice t */
        for (int u = 0; u < Lu; u++) {
            double cu   = cos(two_pi_r * (double)u);
            double cu_h = cos(two_pi_r * ((double)u + 0.5));
            double su_h = sin(two_pi_r * ((double)u + 0.5));
            for (int v = 0; v < Lv; v++) {
                double cv   = cos(two_pi_r * (double)v);
                double cv_h = cos(two_pi_r * ((double)v + 0.5));
                double sv_h = sin(two_pi_r * ((double)v + 0.5));
                for (int y = 0; y < Ly; y++) {
                    int x = tidx(Lu, Lv, Ly, Lt, u, v, y, t);
                    double p_uv, p_uy, p_vy;
                    if (group_id == 0) {
                        p_uv = plaq_re_su2(lat, U0, x, 0, 1);
                        p_uy = plaq_re_su2(lat, U0, x, 0, 2);
                        p_vy = plaq_re_su2(lat, U0, x, 1, 2);
                    } else if (group_id == 2) {
                        double a_uv = plaq_ang_u1(lat, U2, x, 0, 1);
                        double a_uy = plaq_ang_u1(lat, U2, x, 0, 2);
                        double a_vy = plaq_ang_u1(lat, U2, x, 1, 2);
                        p_uv = cos(a_uv); p_uy = cos(a_uy); p_vy = cos(a_vy);
                        /* Exact R_u,R_v,R_y,u<->v-even 1-photon operator in U(1) (nonzero all r>=2!): */
                        if (is_smeared) line_1ph += su_h * sin(a_uy) + sv_h * sin(a_vy);
                    } else {
                        p_uv = plaq_re_o2(lat, U1, x, 0, 1);
                        p_uy = plaq_re_o2(lat, U1, x, 0, 2);
                        p_vy = plaq_re_o2(lat, U1, x, 1, 2);
                    }
                    inv_plq += p_uv + 0.5 * (p_uy + p_vy);
                    if (is_smeared) {
                        /* §6 R_u,R_v,R_y,u<->v-even transverse-mode & site-localized plaquette operators */
                        line_tr += cu_h * (p_uy + p_uv) + cv_h * (p_vy + p_uv);
                        line_st += cu * p_vy + cv * p_uy;
                    }
                }
            }
        }

        /* 2. Center-neutral transverse Polyakov loops P_u(v,y,t) and P_v(u,y,t) */
        for (int v = 0; v < Lv; v++) {
            double cv = cos(two_pi_r * (double)v);
            for (int y = 0; y < Ly; y++) {
                double a_u = 0.0;
                if (group_id == 0) {
                    su2_t P = {1.0, 0.0, 0.0, 0.0};
                    for (int u = 0; u < Lu; u++) P = su2_mul(P, U0[4*tidx(Lu,Lv,Ly,Lt,u,v,y,t) + 0]);
                    a_u = 4.0 * P.a0 * P.a0 - 1.0; /* spin-1 adjoint character chi_1(P_u) */
                } else if (group_id == 2) {
                    double th = 0.0;
                    for (int u = 0; u < Lu; u++) th += U2[4*tidx(Lu,Lv,Ly,Lt,u,v,y,t) + 0];
                    a_u = cos(2.0 * th);           /* neutral 2nd harmonic cos(2 arg P_u) */
                } else {
                    o2_t P = {0, 0.0};
                    for (int u = 0; u < Lu; u++) P = o2_mul(P, U1[4*tidx(Lu,Lv,Ly,Lt,u,v,y,t) + 0]);
                    a_u = (P.s == 0) ? cos(2.0 * P.th) : 0.0; /* WILSON_COMPACT_TUBE Eq. (5) A_2 */
                }
                inv_adj += a_u;
                if (is_smeared) line_adj += cv * a_u;
            }
        }
        for (int u = 0; u < Lu; u++) {
            double cu = cos(two_pi_r * (double)u);
            for (int y = 0; y < Ly; y++) {
                double a_v = 0.0;
                if (group_id == 0) {
                    su2_t P = {1.0, 0.0, 0.0, 0.0};
                    for (int v = 0; v < Lv; v++) P = su2_mul(P, U0[4*tidx(Lu,Lv,Ly,Lt,u,v,y,t) + 1]);
                    a_v = 4.0 * P.a0 * P.a0 - 1.0;
                } else if (group_id == 2) {
                    double th = 0.0;
                    for (int v = 0; v < Lv; v++) th += U2[4*tidx(Lu,Lv,Ly,Lt,u,v,y,t) + 1];
                    a_v = cos(2.0 * th);
                } else {
                    o2_t P = {0, 0.0};
                    for (int v = 0; v < Lv; v++) P = o2_mul(P, U1[4*tidx(Lu,Lv,Ly,Lt,u,v,y,t) + 1]);
                    a_v = (P.s == 0) ? cos(2.0 * P.th) : 0.0;
                }
                inv_adj += a_v;
                if (is_smeared) line_adj += cu * a_v;
            }
        }

        double *row = ops + t * N_CH;
        if (!is_smeared) {
            row[0] = inv_plq * inv_V3;
            row[2] = inv_adj / (double)(2 * Lu * Ly);
        } else {
            row[1] = inv_plq * inv_V3;
            row[3] = inv_adj / (double)(2 * Lu * Ly);
            row[4] = line_tr * inv_V3;
            row[5] = line_st * inv_V3;
            row[6] = line_adj / (double)(2 * Lu * Ly);
            row[7] = line_1ph * inv_V3;
        }
    }
}

/* Measure average noncontractible determinant-line product along each of the 4 axes for TRUE O(2) */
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

/* ======================= Exported Self-Test: Exact Gauge & Spatial Symmetry Check ======================= */
void test_klein_tube_symmetries(int group_id, int r, uint64_t seed, double *out_errs /* length 4 */) {
    /* out_errs = [max_gauge_err, max_Ru_err, max_S_uv_err, o2_involution_err] */
    int Lu = r, Lv = r, Ly = 2 * r, Lt = 4;
    tlat_t lat; tlat_init(&lat, Lu, Lv, Ly, Lt);
    int Nl = 4 * lat.V;
    rng_t rng; rng_init(&rng, seed);

    su2_t *U0 = NULL, *Ug0 = NULL, *Ur0 = NULL, *Us0 = NULL, *S0a = NULL, *S0b = NULL;
    o2_t  *U1 = NULL, *Ug1 = NULL, *Ur1 = NULL, *Us1 = NULL, *S1a = NULL, *S1b = NULL;
    double *U2 = NULL, *Ug2 = NULL, *Ur2 = NULL, *Us2 = NULL, *S2a = NULL, *S2b = NULL;

    double inv_err = 0.0;
    if (group_id == 0) {
        U0 = (su2_t *)malloc((size_t)Nl * sizeof(su2_t));
        Ug0 = (su2_t *)malloc((size_t)Nl * sizeof(su2_t));
        Ur0 = (su2_t *)malloc((size_t)Nl * sizeof(su2_t));
        Us0 = (su2_t *)malloc((size_t)Nl * sizeof(su2_t));
        S0a = (su2_t *)malloc((size_t)Nl * sizeof(su2_t));
        S0b = (su2_t *)malloc((size_t)Nl * sizeof(su2_t));
        su2_t *g = (su2_t *)malloc((size_t)lat.V * sizeof(su2_t));
        for (int x = 0; x < lat.V; x++) g[x] = su2_sample_hb(&rng, 0.0);
        for (int i = 0; i < Nl; i++) U0[i] = su2_sample_hb(&rng, 0.0);
        for (int x = 0; x < lat.V; x++) for (int mu = 0; mu < 4; mu++)
            Ug0[4*x+mu] = su2_mul_dag(su2_mul(g[x], U0[4*x+mu]), g[lat.up[4*x+mu]]);
        /* Site reflection R_u: u -> (-u)%Lu, link (u,0) maps to U((-u-1)%Lu, 0)^dag */
        for (int t = 0; t < Lt; t++) for (int u = 0; u < Lu; u++) for (int v = 0; v < Lv; v++) for (int y = 0; y < Ly; y++) {
            int x = tidx(Lu,Lv,Ly,Lt,u,v,y,t);
            int u_m = (Lu - u) % Lu, u_m1 = (Lu - 1 - u) % Lu;
            Ur0[4*x+0] = su2_dag(U0[4*tidx(Lu,Lv,Ly,Lt,u_m1,v,y,t)+0]);
            Ur0[4*x+1] = U0[4*tidx(Lu,Lv,Ly,Lt,u_m,v,y,t)+1];
            Ur0[4*x+2] = U0[4*tidx(Lu,Lv,Ly,Lt,u_m,v,y,t)+2];
            Ur0[4*x+3] = U0[4*tidx(Lu,Lv,Ly,Lt,u_m,v,y,t)+3];
            int xs = tidx(Lu,Lv,Ly,Lt,v,u,y,t);
            Us0[4*x+0] = U0[4*xs+1]; Us0[4*x+1] = U0[4*xs+0];
            Us0[4*x+2] = U0[4*xs+2]; Us0[4*x+3] = U0[4*xs+3];
        }
        free(g);
    } else if (group_id == 2) {
        U2 = (double *)malloc((size_t)Nl * sizeof(double));
        Ug2 = (double *)malloc((size_t)Nl * sizeof(double));
        Ur2 = (double *)malloc((size_t)Nl * sizeof(double));
        Us2 = (double *)malloc((size_t)Nl * sizeof(double));
        S2a = (double *)malloc((size_t)Nl * sizeof(double));
        S2b = (double *)malloc((size_t)Nl * sizeof(double));
        double *g = (double *)malloc((size_t)lat.V * sizeof(double));
        for (int x = 0; x < lat.V; x++) g[x] = (2.0 * rng_u01(&rng) - 1.0) * M_PI;
        for (int i = 0; i < Nl; i++) U2[i] = (2.0 * rng_u01(&rng) - 1.0) * M_PI;
        for (int x = 0; x < lat.V; x++) for (int mu = 0; mu < 4; mu++)
            Ug2[4*x+mu] = wrap_pi(g[x] + U2[4*x+mu] - g[lat.up[4*x+mu]]);
        for (int t = 0; t < Lt; t++) for (int u = 0; u < Lu; u++) for (int v = 0; v < Lv; v++) for (int y = 0; y < Ly; y++) {
            int x = tidx(Lu,Lv,Ly,Lt,u,v,y,t);
            int u_m = (Lu - u) % Lu, u_m1 = (Lu - 1 - u) % Lu;
            Ur2[4*x+0] = -U2[4*tidx(Lu,Lv,Ly,Lt,u_m1,v,y,t)+0];
            Ur2[4*x+1] =  U2[4*tidx(Lu,Lv,Ly,Lt,u_m,v,y,t)+1];
            Ur2[4*x+2] =  U2[4*tidx(Lu,Lv,Ly,Lt,u_m,v,y,t)+2];
            Ur2[4*x+3] =  U2[4*tidx(Lu,Lv,Ly,Lt,u_m,v,y,t)+3];
            int xs = tidx(Lu,Lv,Ly,Lt,v,u,y,t);
            Us2[4*x+0] = U2[4*xs+1]; Us2[4*x+1] = U2[4*xs+0];
            Us2[4*x+2] = U2[4*xs+2]; Us2[4*x+3] = U2[4*xs+3];
        }
        free(g);
    } else {
        U1 = (o2_t *)malloc((size_t)Nl * sizeof(o2_t));
        Ug1 = (o2_t *)malloc((size_t)Nl * sizeof(o2_t));
        Ur1 = (o2_t *)malloc((size_t)Nl * sizeof(o2_t));
        Us1 = (o2_t *)malloc((size_t)Nl * sizeof(o2_t));
        S1a = (o2_t *)malloc((size_t)Nl * sizeof(o2_t));
        S1b = (o2_t *)malloc((size_t)Nl * sizeof(o2_t));
        o2_t *g = (o2_t *)malloc((size_t)lat.V * sizeof(o2_t));
        for (int x = 0; x < lat.V; x++) g[x] = (o2_t){(rng_u01(&rng) < 0.5) ? 0 : 1, (2.0*rng_u01(&rng)-1.0)*M_PI};
        for (int i = 0; i < Nl; i++) U1[i] = (o2_t){(rng_u01(&rng) < 0.5) ? 0 : 1, (2.0*rng_u01(&rng)-1.0)*M_PI};
        for (int k = 0; k < 200; k++) {
            o2_t rf = {1, (2.0 * rng_u01(&rng) - 1.0) * M_PI};
            o2_t sq = o2_mul(rf, rf);
            double e = fabs((double)sq.s) + fabs(sq.th);
            if (e > inv_err) inv_err = e;
        }
        for (int x = 0; x < lat.V; x++) for (int mu = 0; mu < 4; mu++)
            Ug1[4*x+mu] = o2_mul(o2_mul(g[x], U1[4*x+mu]), o2_inv(g[lat.up[4*x+mu]]));
        for (int t = 0; t < Lt; t++) for (int u = 0; u < Lu; u++) for (int v = 0; v < Lv; v++) for (int y = 0; y < Ly; y++) {
            int x = tidx(Lu,Lv,Ly,Lt,u,v,y,t);
            int u_m = (Lu - u) % Lu, u_m1 = (Lu - 1 - u) % Lu;
            Ur1[4*x+0] = o2_inv(U1[4*tidx(Lu,Lv,Ly,Lt,u_m1,v,y,t)+0]);
            Ur1[4*x+1] = U1[4*tidx(Lu,Lv,Ly,Lt,u_m,v,y,t)+1];
            Ur1[4*x+2] = U1[4*tidx(Lu,Lv,Ly,Lt,u_m,v,y,t)+2];
            Ur1[4*x+3] = U1[4*tidx(Lu,Lv,Ly,Lt,u_m,v,y,t)+3];
            int xs = tidx(Lu,Lv,Ly,Lt,v,u,y,t);
            Us1[4*x+0] = U1[4*xs+1]; Us1[4*x+1] = U1[4*xs+0];
            Us1[4*x+2] = U1[4*xs+2]; Us1[4*x+3] = U1[4*xs+3];
        }
        free(g);
    }

    double *op_ref = (double *)calloc((size_t)(Lt * N_CH), sizeof(double));
    double *op_g   = (double *)calloc((size_t)(Lt * N_CH), sizeof(double));
    double *op_r   = (double *)calloc((size_t)(Lt * N_CH), sizeof(double));
    double *op_s   = (double *)calloc((size_t)(Lt * N_CH), sizeof(double));

    /* Evaluate both unsmeared + 3-step smeared operators on ref, gauge, R_u, S_uv */
    double *outs[4] = {op_ref, op_g, op_r, op_s};
    for (int m = 0; m < 4; m++) {
        if (group_id == 0) {
            su2_t *src = (m==0)?U0:(m==1)?Ug0:(m==2)?Ur0:Us0;
            eval_slice_ops(&lat, 0, src, NULL, NULL, 0, outs[m]);
            smear_3d_su2(&lat, src, S0a, 0.5);
            smear_3d_su2(&lat, S0a, S0b, 0.5);
            smear_3d_su2(&lat, S0b, S0a, 0.5);
            eval_slice_ops(&lat, 0, S0a, NULL, NULL, 1, outs[m]);
        } else if (group_id == 2) {
            double *src = (m==0)?U2:(m==1)?Ug2:(m==2)?Ur2:Us2;
            eval_slice_ops(&lat, 2, NULL, NULL, src, 0, outs[m]);
            smear_3d_u1(&lat, src, S2a, 0.5);
            smear_3d_u1(&lat, S2a, S2b, 0.5);
            smear_3d_u1(&lat, S2b, S2a, 0.5);
            eval_slice_ops(&lat, 2, NULL, NULL, S2a, 1, outs[m]);
        } else {
            o2_t *src = (m==0)?U1:(m==1)?Ug1:(m==2)?Ur1:Us1;
            eval_slice_ops(&lat, 1, NULL, src, NULL, 0, outs[m]);
            smear_3d_o2(&lat, src, S1a, 0.5);
            smear_3d_o2(&lat, S1a, S1b, 0.5);
            smear_3d_o2(&lat, S1b, S1a, 0.5);
            eval_slice_ops(&lat, 1, NULL, S1a, NULL, 1, outs[m]);
        }
    }

    double eg = 0.0, er = 0.0, es = 0.0;
    for (int i = 0; i < Lt * N_CH; i++) {
        eg = fmax(eg, fabs(op_ref[i] - op_g[i]));
        er = fmax(er, fabs(op_ref[i] - op_r[i]));
        es = fmax(es, fabs(op_ref[i] - op_s[i]));
    }
    out_errs[0] = eg; out_errs[1] = er; out_errs[2] = es; out_errs[3] = inv_err;

    free(op_ref); free(op_g); free(op_r); free(op_s);
    if (U0) { free(U0); free(Ug0); free(Ur0); free(Us0); free(S0a); free(S0b); }
    if (U1) { free(U1); free(Ug1); free(Ur1); free(Us1); free(S1a); free(S1b); }
    if (U2) { free(U2); free(Ug2); free(Ur2); free(Us2); free(S2a); free(S2b); }
    tlat_free(&lat);
}

/* ======================= Exported Production Chain: `WILSON_KLEIN_TUBES` ======================= */
void run_klein_tube_chain(
    int group_id,      /* 0=SU(2), 1=TRUE O(2), 2=U(1) */
    int r,             /* transverse width r; tube is r x r x (4r) x (4r) */
    int init_mode,     /* 0=ordered, 1=random */
    double b,
    int n_therm,
    int n_meas,
    int n_skip,
    uint64_t seed,
    double *means_out, /* length N_CH: <O_c> */
    double *corr_out,  /* length N_CH * (2*r + 1): <O_c(t) O_c(t+dt)> raw (unsubtracted!) */
    double *diag_out   /* length 6: [avg_plaq_4d, det0, det1, det2, det3, 0] */
) {
    int Lu = r, Lv = r, Ly = 4 * r, Lt = 4 * r;
    int max_dt = Lt / 2; /* 2*r */
    int ndt = max_dt + 1;
    memset(means_out, 0, (size_t)N_CH * sizeof(double));
    memset(corr_out, 0, (size_t)(N_CH * ndt) * sizeof(double));
    memset(diag_out, 0, 6 * sizeof(double));

    tlat_t lat; tlat_init(&lat, Lu, Lv, Ly, Lt);
    int Nl = 4 * lat.V;
    rng_t rng; rng_init(&rng, seed);

    su2_t *U0 = NULL, *S0a = NULL, *S0b = NULL;
    o2_t  *U1 = NULL, *S1a = NULL, *S1b = NULL;
    double *U2 = NULL, *S2a = NULL, *S2b = NULL;

    if (group_id == 0) {
        U0 = (su2_t *)malloc((size_t)Nl * sizeof(su2_t));
        S0a = (su2_t *)malloc((size_t)Nl * sizeof(su2_t));
        S0b = (su2_t *)malloc((size_t)Nl * sizeof(su2_t));
        for (int i = 0; i < Nl; i++)
            U0[i] = (init_mode == 0) ? (su2_t){1.0, 0.0, 0.0, 0.0} : su2_sample_hb(&rng, 0.0);
    } else if (group_id == 2) {
        U2 = (double *)malloc((size_t)Nl * sizeof(double));
        S2a = (double *)malloc((size_t)Nl * sizeof(double));
        S2b = (double *)malloc((size_t)Nl * sizeof(double));
        for (int i = 0; i < Nl; i++)
            U2[i] = (init_mode == 0) ? 0.0 : (2.0 * rng_u01(&rng) - 1.0) * M_PI;
    } else {
        U1 = (o2_t *)malloc((size_t)Nl * sizeof(o2_t));
        S1a = (o2_t *)malloc((size_t)Nl * sizeof(o2_t));
        S1b = (o2_t *)malloc((size_t)Nl * sizeof(o2_t));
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
            eval_slice_ops(&lat, 0, U0, NULL, NULL, 0, ops);
            smear_3d_su2(&lat, U0, S0a, 0.5);
            smear_3d_su2(&lat, S0a, S0b, 0.5);
            smear_3d_su2(&lat, S0b, S0a, 0.5);
            eval_slice_ops(&lat, 0, S0a, NULL, NULL, 1, ops);
        } else if (group_id == 2) {
            eval_slice_ops(&lat, 2, NULL, NULL, U2, 0, ops);
            smear_3d_u1(&lat, U2, S2a, 0.5);
            smear_3d_u1(&lat, S2a, S2b, 0.5);
            smear_3d_u1(&lat, S2b, S2a, 0.5);
            eval_slice_ops(&lat, 2, NULL, NULL, S2a, 1, ops);
        } else {
            eval_slice_ops(&lat, 1, NULL, U1, NULL, 0, ops);
            smear_3d_o2(&lat, U1, S1a, 0.5);
            smear_3d_o2(&lat, S1a, S1b, 0.5);
            smear_3d_o2(&lat, S1b, S1a, 0.5);
            eval_slice_ops(&lat, 1, NULL, S1a, NULL, 1, ops);
            double dl[4]; eval_o2_det_lines(&lat, U1, dl);
            for (int a = 0; a < 4; a++) det_acc[a] += dl[a];
        }

        /* Accumulate time-averaged means and unsubtracted raw correlators <O(t) O(t+dt)> */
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
        /* Average spatial plaquette proxy (ch 0 / 2.0) */
        double psum = 0.0;
        for (int t = 0; t < Lt; t++) psum += ops[t * N_CH + 0];
        plaq_sum += psum / (2.0 * (double)Lt);
    }

    double inv_m = 1.0 / (double)n_meas;
    for (int c = 0; c < N_CH; c++) {
        means_out[c] *= inv_m;
        for (int dt = 0; dt <= max_dt; dt++) corr_out[c * ndt + dt] *= inv_m;
    }
    diag_out[0] = plaq_sum * inv_m;
    for (int a = 0; a < 4; a++) diag_out[1 + a] = det_acc[a] * inv_m;

    free(ops);
    if (U0) { free(U0); free(S0a); free(S0b); }
    if (U1) { free(U1); free(S1a); free(S1b); }
    if (U2) { free(U2); free(S2a); free(S2b); }
    tlat_free(&lat);
}
