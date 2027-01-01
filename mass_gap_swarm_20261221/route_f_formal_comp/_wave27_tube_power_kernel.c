/*
 * _wave27_tube_power_kernel.c
 *
 * High-precision 4D lattice gauge kernel for Wave 27 Exp A:
 *   - Square tubes r x r x (s*r) x (s*r) for 4D SU(2), 4D O(2), and 4D U(1) Wilson action.
 *   - Exact zero-momentum longitudinal slice correlators along BOTH long axes (x2, x3):
 *       1) Center-odd / fundamental thin-Polyakov-line correlator C_P(delta = 0..8)
 *          (mean is identically 0 by center symmetry -> directly connected!)
 *       2) Center-even / 0++ spatial-plaquette correlator C_G_raw(delta = 0..8) + <S_G>
 *          (exact OS reflection-positive within each z-slice: W_{01}, W_{0w}, W_{1w};
 *           connected part C_G_conn = C_G_raw - <S_G>^2 computed via jackknife!)
 *   - Exact OpenAI WILSON_COMPACT_TUBE.md Eq. (5) surviving O(2) second harmonic:
 *       A(X) = 1_{det(X) = +1} * cos(2 * arg(X))
 *     and rotation fraction <1_{det(X) = +1}> on thin transverse holonomies X!
 *   - Also records <P>, <|M|>, <|M|^2>, <|M|^4>, C_hat(0), C_hat(1) for Binder U_4 & xi_par^{(2)}.
 *
 * Compile:
 *   clang -O3 -Wall -Wextra -Werror -shared -fPIC _wave27_tube_power_kernel.c -o _wave27_tube_power_kernel.so -lm
 */

#include <math.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

#define MAX_DEL 9  /* delta = 0..8 */

typedef struct { uint64_t s[4]; } rng_t;

static inline uint64_t rotl64(const uint64_t x, int k) { return (x << k) | (x >> (64 - k)); }

static inline uint64_t splitmix64(uint64_t *x) {
    uint64_t z = (*x += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

static void rng_init(rng_t *r, uint64_t seed) {
    uint64_t x = seed ^ 0x51a72b3c4d5e6f71ULL;
    for (int i = 0; i < 4; i++) r->s[i] = splitmix64(&x);
}

static inline uint64_t rng_u64(rng_t *r) {
    const uint64_t res = rotl64(r->s[1] * 5ULL, 7) * 9ULL;
    const uint64_t t = r->s[1] << 17;
    r->s[2] ^= r->s[0]; r->s[3] ^= r->s[1]; r->s[1] ^= r->s[2]; r->s[0] ^= r->s[3];
    r->s[2] ^= t; r->s[3] = rotl64(r->s[3], 45);
    return res;
}

static inline double rng_u01(rng_t *r) { return (rng_u64(r) >> 11) * (1.0 / 9007199254740992.0); }
static inline double rng_u01_pos(rng_t *r) { double u = rng_u01(r); return u < 1e-15 ? 1e-15 : u; }

static inline double rng_normal(rng_t *r) {
    double u1 = rng_u01_pos(r), u2 = rng_u01(r);
    return sqrt(-2.0 * log(u1)) * cos(2.0 * M_PI * u2);
}

static inline double wrap_pi(double x) {
    while (x >  M_PI) x -= 2.0 * M_PI;
    while (x < -M_PI) x += 2.0 * M_PI;
    return x;
}

/* ---- SU(2) ---- */
typedef struct { double a0, a1, a2, a3; } su2_t;

static inline su2_t su2_mul(su2_t a, su2_t b) {
    return (su2_t){
        a.a0*b.a0 - a.a1*b.a1 - a.a2*b.a2 - a.a3*b.a3,
        a.a0*b.a1 + a.a1*b.a0 + a.a2*b.a3 - a.a3*b.a2,
        a.a0*b.a2 - a.a1*b.a3 + a.a2*b.a0 + a.a3*b.a1,
        a.a0*b.a3 + a.a1*b.a2 - a.a2*b.a1 + a.a3*b.a0
    };
}
static inline su2_t su2_dag(su2_t a) { return (su2_t){a.a0, -a.a1, -a.a2, -a.a3}; }
static inline su2_t su2_mul_dag(su2_t a, su2_t b) { return su2_mul(a, su2_dag(b)); }
static inline su2_t su2_add(su2_t a, su2_t b) { return (su2_t){a.a0+b.a0, a.a1+b.a1, a.a2+b.a2, a.a3+b.a3}; }
static inline su2_t su2_sub(su2_t a, su2_t b) { return (su2_t){a.a0-b.a0, a.a1-b.a1, a.a2-b.a2, a.a3-b.a3}; }
static inline su2_t su2_scale(su2_t a, double c) { return (su2_t){c*a.a0, c*a.a1, c*a.a2, c*a.a3}; }
static inline double su2_dot(su2_t a, su2_t b) { return a.a0*b.a0 + a.a1*b.a1 + a.a2*b.a2 + a.a3*b.a3; }
static inline double su2_norm(su2_t a) { return sqrt(su2_dot(a, a)); }

static su2_t su2_sample_hb(rng_t *r, double kappa) {
    if (kappa < 1e-7) {
        su2_t q = {rng_normal(r), rng_normal(r), rng_normal(r), rng_normal(r)};
        return su2_scale(q, 1.0 / su2_norm(q));
    }
    double x0;
    if (kappa < 1.2) {
        double em = exp(-kappa), ep = exp(kappa), span = ep - em;
        for (;;) {
            x0 = log(em + rng_u01(r) * span) / kappa;
            if (x0 < -1.0) x0 = -1.0;
            if (x0 >  1.0) x0 =  1.0;
            double v = rng_u01(r);
            if (v * v <= 1.0 - x0 * x0) break;
        }
    } else {
        double lam2;
        for (;;) {
            double r1 = rng_u01_pos(r), r2 = rng_u01_pos(r);
            double c3 = cos(2.0 * M_PI * rng_u01(r));
            lam2 = -(log(r1) + c3 * c3 * log(r2)) / (2.0 * kappa);
            if (lam2 > 1.0) continue;
            double u = rng_u01(r);
            if (u * u <= 1.0 - lam2) break;
        }
        x0 = 1.0 - 2.0 * lam2;
    }
    double rad = sqrt(fmax(0.0, 1.0 - x0 * x0));
    double v1 = rng_normal(r), v2 = rng_normal(r), v3 = rng_normal(r);
    double vn = sqrt(v1*v1 + v2*v2 + v3*v3);
    if (vn < 1e-15) return (su2_t){x0, rad, 0.0, 0.0};
    double sc = rad / vn;
    return (su2_t){x0, sc*v1, sc*v2, sc*v3};
}

/* ---- O(2) = U(1) rtimes Z_2: s=0 => det=+1 (rotation), s=1 => det=-1 (reflection) ---- */
typedef struct { int s; double th; } o2_t;

static inline o2_t o2_mul(o2_t a, o2_t b) {
    /* (th_a, s_a) * (th_b, s_b) = (th_a + (-1)^s_a * th_b, s_a xor s_b) */
    double th = (a.s == 0) ? (a.th + b.th) : (a.th - b.th);
    return (o2_t){a.s ^ b.s, wrap_pi(th)};
}
static inline o2_t o2_inv(o2_t a) {
    return (a.s == 0) ? (o2_t){0, -a.th} : (o2_t){1, a.th};
}
static inline void o2_add_field(double H[4], o2_t W, double b) {
    if (W.s == 0) { H[0] += b * cos(W.th); H[1] -= b * sin(W.th); }
    else          { H[2] += b * cos(W.th); H[3] += b * sin(W.th); }
}

static double sample_vonmises(rng_t *r, double kappa) {
    if (kappa < 1e-2) {
        for (;;) {
            double th = (2.0 * rng_u01(r) - 1.0) * M_PI;
            if (rng_u01(r) <= exp(kappa * (cos(th) - 1.0))) return th;
        }
    }
    double tau = 1.0 + sqrt(1.0 + 4.0 * kappa * kappa);
    double rho = (tau - sqrt(2.0 * tau)) / (2.0 * kappa);
    double rv = (1.0 + rho * rho) / (2.0 * rho);
    for (;;) {
        double z = cos(M_PI * rng_u01(r));
        double f = (1.0 + rv * z) / (rv + z);
        double c = kappa * (rv - f);
        double u2 = rng_u01_pos(r);
        if (c * (2.0 - c) - u2 > 0.0 || log(c / u2) + 1.0 - c >= 0.0) {
            double fcl = f < -1.0 ? -1.0 : (f > 1.0 ? 1.0 : f);
            return (rng_u01(r) > 0.5 ? 1.0 : -1.0) * acos(fcl);
        }
    }
}

static double log_i0(double x) {
    double ax = fabs(x);
    if (ax < 3.75) {
        double y = (ax / 3.75); y *= y;
        return log(1.0 + y*(3.5156229 + y*(3.0899424 + y*(1.2067492 + y*(0.2659732 + y*(0.0360768 + y*0.0045813))))));
    } else {
        double y = 3.75 / ax;
        double p = 0.39894228 + y*(0.01328592 + y*(0.00225319 + y*(-0.00157565
                   + y*(0.00916281 + y*(-0.02057706 + y*(0.02635537 + y*(-0.01647633 + y*0.00392377)))))));
        return ax - 0.5 * log(ax) + log(p);
    }
}

static o2_t o2_sample_vec(rng_t *r, const double H[4]) {
    double kp = sqrt(H[0]*H[0] + H[1]*H[1]);
    double km = sqrt(H[2]*H[2] + H[3]*H[3]);
    double lp = log_i0(kp), lm = log_i0(km);
    double mx = (lp > lm) ? lp : lm;
    double wp = exp(lp - mx), wm = exp(lm - mx);
    if (rng_u01(r) < wp / (wp + wm)) {
        double phi0 = (kp > 1e-14) ? atan2(H[1], H[0]) : 0.0;
        return (o2_t){0, wrap_pi(phi0 + sample_vonmises(r, kp))};
    } else {
        double phi1 = (km > 1e-14) ? atan2(H[3], H[2]) : 0.0;
        return (o2_t){1, wrap_pi(phi1 + sample_vonmises(r, km))};
    }
}

typedef struct {
    int L[4], V;
    int *up;
    int *dn;
    int *par;
} aniso_lat_t;

static inline int a_idx(const int L[4], int x0, int x1, int x2, int x3) {
    return ((x0 * L[1] + x1) * L[2] + x2) * L[3] + x3;
}

static void aniso_init(aniso_lat_t *lat, int L0, int L1, int L2, int L3) {
    lat->L[0] = L0; lat->L[1] = L1; lat->L[2] = L2; lat->L[3] = L3;
    lat->V = L0 * L1 * L2 * L3;
    lat->up = (int *)malloc((size_t)lat->V * 4 * sizeof(int));
    lat->dn = (int *)malloc((size_t)lat->V * 4 * sizeof(int));
    lat->par = (int *)malloc((size_t)lat->V * sizeof(int));
    for (int x0 = 0; x0 < L0; x0++)
    for (int x1 = 0; x1 < L1; x1++)
    for (int x2 = 0; x2 < L2; x2++)
    for (int x3 = 0; x3 < L3; x3++) {
        int id = a_idx(lat->L, x0, x1, x2, x3);
        int c[4] = {x0, x1, x2, x3};
        lat->par[id] = (x0 + x1 + x2 + x3) & 1;
        for (int mu = 0; mu < 4; mu++) {
            int cp[4] = {c[0], c[1], c[2], c[3]}; cp[mu] = (cp[mu] + 1) % lat->L[mu];
            int cm[4] = {c[0], c[1], c[2], c[3]}; cm[mu] = (cm[mu] + lat->L[mu] - 1) % lat->L[mu];
            lat->up[4*id + mu] = a_idx(lat->L, cp[0], cp[1], cp[2], cp[3]);
            lat->dn[4*id + mu] = a_idx(lat->L, cm[0], cm[1], cm[2], cm[3]);
        }
    }
}

static void aniso_free(aniso_lat_t *lat) { free(lat->up); free(lat->dn); free(lat->par); }

static void sweep_tube_su2(const aniso_lat_t *lat, su2_t *U, double b0, int do_or, rng_t *rng) {
    for (int p = 0; p < 2; p++)
    for (int mu = 0; mu < 4; mu++)
    for (int x = 0; x < lat->V; x++) {
        if (lat->par[x] != p) continue;
        int u = 4 * x + mu;
        su2_t H = {0.0, 0.0, 0.0, 0.0};
        if (b0 > 0.0) {
            int xpm = lat->up[4*x + mu];
            for (int nu = 0; nu < 4; nu++) {
                if (nu == mu) continue;
                int xpn = lat->up[4*x + nu];
                su2_t Wf = su2_mul_dag(su2_mul_dag(U[4*xpm + nu], U[4*xpn + mu]), U[4*x + nu]);
                int xmn = lat->dn[4*x + nu], xpmmn = lat->dn[4*xpm + nu];
                su2_t Wb = su2_mul(su2_mul_dag(su2_dag(U[4*xpmmn + nu]), U[4*xmn + mu]), U[4*xmn + nu]);
                H = su2_add(H, su2_add(su2_dag(Wf), su2_dag(Wb)));
            }
            H = su2_scale(H, b0);
        }
        double nrm = su2_norm(H);
        if (do_or) {
            if (nrm > 1e-12) {
                su2_t Hhat = su2_scale(H, 1.0 / nrm);
                double d = su2_dot(U[u], Hhat);
                U[u] = su2_sub(su2_scale(Hhat, 2.0 * d), U[u]);
                double un = su2_norm(U[u]);
                if (un > 1e-12) U[u] = su2_scale(U[u], 1.0 / un);
            }
        } else {
            su2_t X = su2_sample_hb(rng, nrm);
            U[u] = (nrm > 1e-12) ? su2_mul(X, su2_scale(H, 1.0 / nrm)) : X;
        }
    }
}

static void sweep_tube_u1(const aniso_lat_t *lat, double *U, double b0, int do_or, rng_t *rng) {
    for (int p = 0; p < 2; p++)
    for (int mu = 0; mu < 4; mu++)
    for (int x = 0; x < lat->V; x++) {
        if (lat->par[x] != p) continue;
        int u = 4 * x + mu;
        double Hc = 0.0, Hs = 0.0;
        if (b0 > 0.0) {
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
            Hc *= b0; Hs *= b0;
        }
        double kap = sqrt(Hc*Hc + Hs*Hs);
        double phi0 = (kap > 1e-14) ? atan2(Hs, Hc) : 0.0;
        if (do_or) { if (kap > 1e-14) U[u] = wrap_pi(2.0 * phi0 - U[u]); }
        else       { U[u] = wrap_pi(phi0 + sample_vonmises(rng, kap)); }
    }
}

static void sweep_tube_o2(const aniso_lat_t *lat, o2_t *U, double b0, rng_t *rng) {
    for (int p = 0; p < 2; p++)
    for (int mu = 0; mu < 4; mu++)
    for (int x = 0; x < lat->V; x++) {
        if (lat->par[x] != p) continue;
        int u = 4 * x + mu;
        double H[4] = {0.0, 0.0, 0.0, 0.0};
        if (b0 > 0.0) {
            int xpm = lat->up[4*x + mu];
            for (int nu = 0; nu < 4; nu++) {
                if (nu == mu) continue;
                int xpn = lat->up[4*x + nu];
                o2_t Wf = o2_mul(o2_mul(U[4*xpm + nu], o2_inv(U[4*xpn + mu])), o2_inv(U[4*x + nu]));
                int xmn = lat->dn[4*x + nu], xpmmn = lat->dn[4*xpm + nu];
                o2_t Wb = o2_mul(o2_mul(o2_inv(U[4*xpmmn + nu]), o2_inv(U[4*xmn + mu])), U[4*xmn + nu]);
                o2_add_field(H, Wf, b0);
                o2_add_field(H, Wb, b0);
            }
        }
        U[u] = o2_sample_vec(rng, H);
    }
}

static inline double plaq_val_su2(const aniso_lat_t *lat, const su2_t *U, int x, int mu, int nu) {
    int xpm = lat->up[4*x + mu], xpn = lat->up[4*x + nu];
    return su2_mul_dag(su2_mul_dag(su2_mul(U[4*x+mu], U[4*xpm+nu]), U[4*xpn+mu]), U[4*x+nu]).a0;
}

static inline double plaq_val_u1(const aniso_lat_t *lat, const double *U, int x, int mu, int nu) {
    int xpm = lat->up[4*x + mu], xpn = lat->up[4*x + nu];
    return cos(U[4*x+mu] + U[4*xpm+nu] - U[4*xpn+mu] - U[4*x+nu]);
}

static inline double plaq_val_o2(const aniso_lat_t *lat, const o2_t *U, int x, int mu, int nu) {
    int xpm = lat->up[4*x + mu], xpn = lat->up[4*x + nu];
    o2_t P = o2_mul(o2_mul(o2_mul(U[4*x+mu], U[4*xpm+nu]), o2_inv(U[4*xpn+mu])), o2_inv(U[4*x+nu]));
    return (P.s == 0) ? cos(P.th) : 0.0;
}

/*
 * Output layout in out_buf (length 28):
 *   [0]     : avg plaquette <P>
 *   [1]     : <|M|>
 *   [2]     : <|M|^2>
 *   [3]     : <|M|^4>
 *   [4]     : C_hat(0)
 *   [5]     : C_hat(1)
 *   [6..14] : C_P(delta = 0..8)      (center-odd Polyakov slice correlator)
 *   [15]    : <S_G>                  (mean 3D-slice spatial-plaquette observable)
 *   [16..24]: C_G_raw(delta = 0..8)  (unsubtracted <S_G(z) S_G(z+delta)>; conn = raw - <S_G>^2)
 *   [25]    : <A(X)> = <1_{det X = +1} cos(2 arg X)> (WILSON_COMPACT_TUBE Eq. 5; O(2) harmonic)
 *   [26]    : <1_{det X = +1}>       (O(2) rotation fraction on thin holonomies)
 *   [27]    : <cos(2 arg X)> for U(1) / <4 a0^2 - 1> = <chi_1(X)> (spin-1 adjoint Polyakov!) for SU(2)
 */
void run_tube_power_chain(
    int group_id,   /* 0 = SU(2), 1 = O(2), 2 = U(1) */
    int r,          /* thin side */
    int L,          /* long side = s * r */
    double b0,
    int n_therm,
    int n_meas,
    int n_skip,
    uint64_t seed,
    double *out_buf /* length 28 */
) {
    memset(out_buf, 0, 28 * sizeof(double));
    aniso_lat_t lat;
    aniso_init(&lat, r, r, L, L);
    int Nl = 4 * lat.V;
    rng_t rng; rng_init(&rng, seed);

    su2_t *U_su2 = NULL; double *U_u1 = NULL; o2_t *U_o2 = NULL;
    if (group_id == 0) {
        U_su2 = (su2_t *)malloc((size_t)Nl * sizeof(su2_t));
        for (int i = 0; i < Nl; i++) U_su2[i] = su2_sample_hb(&rng, 0.0);
    } else if (group_id == 2) {
        U_u1 = (double *)malloc((size_t)Nl * sizeof(double));
        for (int i = 0; i < Nl; i++) U_u1[i] = (2.0 * rng_u01(&rng) - 1.0) * M_PI;
    } else {
        U_o2 = (o2_t *)malloc((size_t)Nl * sizeof(o2_t));
        for (int i = 0; i < Nl; i++)
            U_o2[i] = (o2_t){(rng_u01(&rng) < 0.5) ? 0 : 1, (2.0 * rng_u01(&rng) - 1.0) * M_PI};
    }

    for (int t = 0; t < n_therm; t++) {
        if (group_id == 0) {
            sweep_tube_su2(&lat, U_su2, b0, 0, &rng);
            sweep_tube_su2(&lat, U_su2, b0, 1, &rng);
            sweep_tube_su2(&lat, U_su2, b0, 1, &rng);
        } else if (group_id == 2) {
            sweep_tube_u1(&lat, U_u1, b0, 0, &rng);
            sweep_tube_u1(&lat, U_u1, b0, 1, &rng);
            sweep_tube_u1(&lat, U_u1, b0, 1, &rng);
        } else {
            sweep_tube_o2(&lat, U_o2, b0, &rng);
            sweep_tube_o2(&lat, U_o2, b0, &rng);
        }
    }

    double *cos_tab = (double *)malloc((size_t)L * sizeof(double));
    double *sin_tab = (double *)malloc((size_t)L * sizeof(double));
    for (int z = 0; z < L; z++) {
        double ang = 2.0 * M_PI * (double)z / (double)L;
        cos_tab[z] = cos(ang); sin_tab[z] = sin(ang);
    }

    double *P0r = (double *)malloc((size_t)(L * L) * sizeof(double));
    double *P0i = (double *)malloc((size_t)(L * L) * sizeof(double));
    double *P1r = (double *)malloc((size_t)(L * L) * sizeof(double));
    double *P1i = (double *)malloc((size_t)(L * L) * sizeof(double));
    double *sr  = (double *)malloc((size_t)L * sizeof(double));
    double *si  = (double *)malloc((size_t)L * sizeof(double));
    /* Spatial plaquette plane sums at (x2, x3) for 3D-slice OS-RP glueball correlator:
       G01[x2,x3] = avg_{x0,x1} W_{01}, G02[x2,x3] = avg_{x0,x1} (W_{02}+W_{12})/2, G03 = avg (W_{03}+W_{13})/2 */
    double *G01 = (double *)malloc((size_t)(L * L) * sizeof(double));
    double *G02 = (double *)malloc((size_t)(L * L) * sizeof(double));
    double *G03 = (double *)malloc((size_t)(L * L) * sizeof(double));
    double *sg  = (double *)malloc((size_t)L * sizeof(double));

    double sum_plaq = 0.0, sum_m1 = 0.0, sum_m2 = 0.0, sum_m4 = 0.0;
    double sum_c0 = 0.0, sum_c1 = 0.0;
    double sum_cp[MAX_DEL]; memset(sum_cp, 0, sizeof(sum_cp));
    double sum_sg_mean = 0.0;
    double sum_cg[MAX_DEL]; memset(sum_cg, 0, sizeof(sum_cg));
    double sum_A2 = 0.0, sum_detp = 0.0, sum_adj = 0.0;
    int plaq_cnt = 0;

    int del_max = (L / 2 < MAX_DEL - 1) ? (L / 2) : (MAX_DEL - 1);

    for (int m = 0; m < n_meas; m++) {
        for (int sk = 0; sk < n_skip; sk++) {
            if (group_id == 0) {
                sweep_tube_su2(&lat, U_su2, b0, 0, &rng);
                sweep_tube_su2(&lat, U_su2, b0, 1, &rng);
                sweep_tube_su2(&lat, U_su2, b0, 1, &rng);
            } else if (group_id == 2) {
                sweep_tube_u1(&lat, U_u1, b0, 0, &rng);
                sweep_tube_u1(&lat, U_u1, b0, 1, &rng);
                sweep_tube_u1(&lat, U_u1, b0, 1, &rng);
            } else {
                sweep_tube_o2(&lat, U_o2, b0, &rng);
                sweep_tube_o2(&lat, U_o2, b0, &rng);
            }
        }

        /* 1. Thin Polyakov loops + O(2) Eq. (5) second harmonic A(X) */
        double m_A2 = 0.0, m_detp = 0.0, m_adj = 0.0;
        for (int x2 = 0; x2 < L; x2++)
        for (int x3 = 0; x3 < L; x3++) {
            double s0r = 0.0, s0i = 0.0, s1r = 0.0, s1i = 0.0;
            for (int x1 = 0; x1 < r; x1++) {
                if (group_id == 0) {
                    su2_t W = {1.0, 0.0, 0.0, 0.0};
                    for (int x0 = 0; x0 < r; x0++) W = su2_mul(W, U_su2[4*a_idx(lat.L, x0, x1, x2, x3) + 0]);
                    s0r += W.a0;
                    m_adj += (4.0 * W.a0 * W.a0 - 1.0);
                } else if (group_id == 2) {
                    double a = 0.0;
                    for (int x0 = 0; x0 < r; x0++) a += U_u1[4*a_idx(lat.L, x0, x1, x2, x3) + 0];
                    s0r += cos(a); s0i += sin(a);
                    m_adj += cos(2.0 * a);
                } else {
                    o2_t W = {0, 0.0};
                    for (int x0 = 0; x0 < r; x0++) W = o2_mul(W, U_o2[4*a_idx(lat.L, x0, x1, x2, x3) + 0]);
                    if (W.s == 0) {
                        s0r += cos(W.th);
                        m_A2 += cos(2.0 * W.th);
                        m_detp += 1.0;
                    }
                }
            }
            for (int x0 = 0; x0 < r; x0++) {
                if (group_id == 0) {
                    su2_t W = {1.0, 0.0, 0.0, 0.0};
                    for (int x1 = 0; x1 < r; x1++) W = su2_mul(W, U_su2[4*a_idx(lat.L, x0, x1, x2, x3) + 1]);
                    s1r += W.a0;
                    m_adj += (4.0 * W.a0 * W.a0 - 1.0);
                } else if (group_id == 2) {
                    double a = 0.0;
                    for (int x1 = 0; x1 < r; x1++) a += U_u1[4*a_idx(lat.L, x0, x1, x2, x3) + 1];
                    s1r += cos(a); s1i += sin(a);
                    m_adj += cos(2.0 * a);
                } else {
                    o2_t W = {0, 0.0};
                    for (int x1 = 0; x1 < r; x1++) W = o2_mul(W, U_o2[4*a_idx(lat.L, x0, x1, x2, x3) + 1]);
                    if (W.s == 0) {
                        s1r += cos(W.th);
                        m_A2 += cos(2.0 * W.th);
                        m_detp += 1.0;
                    }
                }
            }
            P0r[x2*L + x3] = s0r / (double)r; P0i[x2*L + x3] = s0i / (double)r;
            P1r[x2*L + x3] = s1r / (double)r; P1i[x2*L + x3] = s1i / (double)r;

            /* 2. Spatial plaquettes at (x2, x3) for 3D-slice 0++ correlator */
            double p01 = 0.0, p02 = 0.0, p03 = 0.0;
            for (int x0 = 0; x0 < r; x0++)
            for (int x1 = 0; x1 < r; x1++) {
                int id = a_idx(lat.L, x0, x1, x2, x3);
                if (group_id == 0) {
                    p01 += plaq_val_su2(&lat, U_su2, id, 0, 1);
                    p02 += plaq_val_su2(&lat, U_su2, id, 0, 2) + plaq_val_su2(&lat, U_su2, id, 1, 2);
                    p03 += plaq_val_su2(&lat, U_su2, id, 0, 3) + plaq_val_su2(&lat, U_su2, id, 1, 3);
                } else if (group_id == 2) {
                    p01 += plaq_val_u1(&lat, U_u1, id, 0, 1);
                    p02 += plaq_val_u1(&lat, U_u1, id, 0, 2) + plaq_val_u1(&lat, U_u1, id, 1, 2);
                    p03 += plaq_val_u1(&lat, U_u1, id, 0, 3) + plaq_val_u1(&lat, U_u1, id, 1, 3);
                } else {
                    p01 += plaq_val_o2(&lat, U_o2, id, 0, 1);
                    p02 += plaq_val_o2(&lat, U_o2, id, 0, 2) + plaq_val_o2(&lat, U_o2, id, 1, 2);
                    p03 += plaq_val_o2(&lat, U_o2, id, 0, 3) + plaq_val_o2(&lat, U_o2, id, 1, 3);
                }
            }
            double inv_r2 = 1.0 / (double)(r * r);
            G01[x2*L + x3] = p01 * inv_r2;
            G02[x2*L + x3] = p02 * inv_r2;
            G03[x2*L + x3] = p03 * inv_r2;
        }
        double inv_h = 1.0 / (2.0 * (double)r * (double)(L * L));
        sum_A2   += m_A2 * inv_h;
        sum_detp += m_detp * inv_h;
        sum_adj  += m_adj * inv_h;

        /* 3. Center-odd Polyakov moments & slice correlators C_P(0..del_max) */
        for (int which = 0; which < 2; which++) {
            const double *Pr = (which == 0) ? P0r : P1r;
            const double *Pi = (which == 0) ? P0i : P1i;
            double mr = 0.0, mi = 0.0;
            for (int i = 0; i < L * L; i++) { mr += Pr[i]; mi += Pi[i]; }
            mr /= (double)(L * L); mi /= (double)(L * L);
            double m2 = mr*mr + mi*mi;
            sum_m1 += sqrt(m2); sum_m2 += m2; sum_m4 += m2 * m2;
            sum_c0 += (double)(L * L) * m2;

            for (int axis = 0; axis < 2; axis++) {
                for (int z = 0; z < L; z++) {
                    double ar = 0.0, ai = 0.0;
                    for (int w = 0; w < L; w++) {
                        int idx = (axis == 0) ? (z * L + w) : (w * L + z);
                        ar += Pr[idx]; ai += Pi[idx];
                    }
                    sr[z] = ar / (double)L; si[z] = ai / (double)L;
                }
                double f1r = 0.0, f1i = 0.0;
                for (int z = 0; z < L; z++) {
                    f1r += sr[z] * cos_tab[z] + si[z] * sin_tab[z];
                    f1i += si[z] * cos_tab[z] - sr[z] * sin_tab[z];
                }
                sum_c1 += (f1r*f1r + f1i*f1i);
                for (int del = 0; del <= del_max; del++) {
                    double acc = 0.0;
                    for (int z = 0; z < L; z++) {
                        int zp = (z + del) % L;
                        acc += sr[z]*sr[zp] + si[z]*si[zp];
                    }
                    sum_cp[del] += acc / (double)L;
                }
            }
        }

        /* 4. Center-even 0++ spatial-plaquette slice correlators C_G(0..del_max)
              axis=0 (time along x2): spatial plaquettes in z-slice are W_{01} + W_{03} + W_{13} (3 plaqs per site)
              axis=1 (time along x3): spatial plaquettes in z-slice are W_{01} + W_{02} + W_{12} (3 plaqs per site) */
        for (int axis = 0; axis < 2; axis++) {
            const double *Gw = (axis == 0) ? G03 : G02;
            double sbar = 0.0;
            for (int z = 0; z < L; z++) {
                double acc = 0.0;
                for (int w = 0; w < L; w++) {
                    int idx = (axis == 0) ? (z * L + w) : (w * L + z);
                    acc += (G01[idx] + Gw[idx]) / 3.0;
                }
                sg[z] = acc / (double)L;
                sbar += sg[z];
            }
            sum_sg_mean += sbar / (double)L;
            for (int del = 0; del <= del_max; del++) {
                double acc = 0.0;
                for (int z = 0; z < L; z++) acc += sg[z] * sg[(z + del) % L];
                sum_cg[del] += acc / (double)L;
            }
        }

        if ((m & 15) == 0) {
            double sp = 0.0;
            for (int x = 0; x < lat.V; x++)
            for (int mu = 0; mu < 4; mu++)
            for (int nu = mu + 1; nu < 4; nu++) {
                if (group_id == 0)      sp += plaq_val_su2(&lat, U_su2, x, mu, nu);
                else if (group_id == 2) sp += plaq_val_u1(&lat, U_u1, x, mu, nu);
                else                    sp += plaq_val_o2(&lat, U_o2, x, mu, nu);
            }
            sum_plaq += sp / (6.0 * (double)lat.V);
            plaq_cnt++;
        }
    }

    double invM  = 1.0 / (double)n_meas;
    double inv2M = 1.0 / (2.0 * (double)n_meas);
    double inv4M = 1.0 / (4.0 * (double)n_meas);
    out_buf[0] = (plaq_cnt > 0) ? (sum_plaq / (double)plaq_cnt) : 0.0;
    out_buf[1] = sum_m1 * inv2M;
    out_buf[2] = sum_m2 * inv2M;
    out_buf[3] = sum_m4 * inv2M;
    out_buf[4] = sum_c0 * inv2M;
    out_buf[5] = sum_c1 * inv4M;
    for (int del = 0; del < MAX_DEL; del++) out_buf[6 + del]  = sum_cp[del] * inv4M;
    out_buf[15] = sum_sg_mean * inv2M;
    for (int del = 0; del < MAX_DEL; del++) out_buf[16 + del] = sum_cg[del] * inv2M;
    out_buf[25] = sum_A2 * invM;
    out_buf[26] = sum_detp * invM;
    out_buf[27] = sum_adj * invM;

    free(cos_tab); free(sin_tab); free(P0r); free(P0i); free(P1r); free(P1i);
    free(sr); free(si); free(G01); free(G02); free(G03); free(sg);
    if (U_su2) free(U_su2);
    if (U_u1)  free(U_u1);
    if (U_o2)  free(U_o2);
    aniso_free(&lat);
}
