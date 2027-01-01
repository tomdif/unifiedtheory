/*
 * Wave 12 Chasm-Crossing 4D Monte Carlo Laboratory Kernel
 * Strictly inside route_f_formal_comp/ — 4D SU(2) vs. 4D U(1) vs. 4D O(2)
 *
 * Implements THREE decisive chasm-crossing diagnostics across b in [0.4, 6.0]:
 *
 *   (A) Non-Abelian Exterior Test on WILSON_BUFFER_GAP (arbitrary rectangular open box
 *       (3d, L1, L2, L3)):
 *         - bc_mode = 0: flat U = I exterior
 *         - bc_mode = 1: maximally frustrated U^* exterior (Wave 10 Thm W10-1D, H_e = 0)
 *         - bc_mode = 2: U(1)-embedded static Dirac monopole exterior (Q_m = +1, exact Wu-Yang)
 *         - bc_mode = 3: U(1)-embedded static Dirac monopole exterior (Q_m = +2, exact Wu-Yang)
 *       Computes 11 interior-gauge-invariant features on cuts X (x0 = d) and Y (x0 = 2d)
 *       using the FIXED SU(2) channel grouping (flux = 5,6; line = 7,8,9,10).
 *
 *   (B) Direct 1-Step Exact 79-Path 4D `sym27` Polar RG Blocking (8^4 -> 4^4):
 *         - Exact Route D `sym27` paths (w1(0)=1/2, w1(+-1)=1/4, 1/h! perm average)
 *         - Polar projection for SU(2), U(1), and O(2) = U(1) x| Z_2 (exact 2x2 polar proj)
 *         - Measures blocked <Re V_p>, <Re V_{2x1}>, <|B_{e'}|>, <Re(P^{-1} B)>,
 *           AND exact Schwinger-Dyson effective coupling b_eff^SD (with jackknife errors),
 *           plus bare 4^4 calibration curve for plaquette-matched b_eff^plaq!
 *
 *   (C) 't Hooft Z_2-Twist / Center-Vortex Free Energy Signal (4^4 & 6^4, SU(2) vs. O(2)):
 *         - Periodic S_per vs. twisted S_tw (eta_p = -1 on (0,1)-plaquettes at x0=0, x1=0)
 *         - Measures <S_per>, <S_tw>, Delta E_twist = <S_per> - <S_tw> with jackknife errors
 *           for thermodynamic integration Delta F_twist(b) = int_0^b Delta E_twist(b') db'!
 */
#include <math.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

/* ==========================================================================
 * 1. Deterministic xoshiro256** PRNG & Scalar Utilities
 * ========================================================================== */
typedef struct { uint64_t s[4]; } rng_t;

static inline uint64_t splitmix64(uint64_t *x) {
    uint64_t z = (*x += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

static void rng_seed(rng_t *r, uint64_t seed) {
    uint64_t x = seed;
    for (int i = 0; i < 4; ++i) r->s[i] = splitmix64(&x);
}

static inline uint64_t rotl64(const uint64_t x, int k) {
    return (x << k) | (x >> (64 - k));
}

static inline uint64_t rng_u64(rng_t *r) {
    const uint64_t result = rotl64(r->s[1] * 5, 7) * 9;
    const uint64_t t = r->s[1] << 17;
    r->s[2] ^= r->s[0];
    r->s[3] ^= r->s[1];
    r->s[1] ^= r->s[2];
    r->s[0] ^= r->s[3];
    r->s[2] ^= t;
    r->s[3] = rotl64(r->s[3], 45);
    return result;
}

static inline double rng_u01(rng_t *r) {
    return ((rng_u64(r) >> 11) + 0.5) * (1.0 / 9007199254740992.0);
}

static inline double wrap_pi(double x) {
    while (x > M_PI) x -= 2.0 * M_PI;
    while (x <= -M_PI) x += 2.0 * M_PI;
    return x;
}

/* Exact Theorem W10-1D Z_2 sign field U^*_nu(x) in {+1, -1} (zero staple everywhere) */
static inline int ustar_sign(int x0, int x1, int x2, int x3, int nu) {
    int c[4] = {x0, x1, x2, x3};
    long long phi = 0;
    for (int mu = 0; mu < nu; ++mu) {
        long long xm = c[mu];
        phi += (xm * (xm - 1)) / 2 + xm * (long long)c[nu];
    }
    return ((phi & 1LL) == 0LL) ? 1 : -1;
}

/* Exact Wu-Yang U(1) Dirac monopole link angle along edge x -> x + e_mu (charge Qm)
 * Monopole center sits at (c1, c2, c3) shifted by 0.5 off integer grid so no link/vertex
 * ever touches the singularity or the -x3 Dirac string; 8-point Gauss-Legendre line integral. */
static double monopole_link_angle(
    int x1, int x2, int x3, int mu,
    double c1, double c2, double c3, int Qm
) {
    if (mu == 0 || mu == 3) return 0.0; /* Static monopole in A_0 = A_3 = 0 gauge! */
    static const double gl_t[8] = {
        0.019855071751231884, 0.101666761293186630, 0.237233795041835507, 0.408282678752175098,
        0.591717321247824902, 0.762766204958164493, 0.898333238706813370, 0.980144928248768116
    };
    static const double gl_w[8] = {
        0.050614268145188130, 0.111190517226687235, 0.156853322938943644, 0.181341891689180991,
        0.181341891689180991, 0.156853322938943644, 0.111190517226687235, 0.050614268145188130
    };
    double acc = 0.0;
    for (int k = 0; k < 8; ++k) {
        double t = gl_t[k];
        double rx = (double)x1 - c1 + (mu == 1 ? t : 0.0);
        double ry = (double)x2 - c2 + (mu == 2 ? t : 0.0);
        double rz = (double)x3 - c3;
        double r = sqrt(rx * rx + ry * ry + rz * rz);
        double denom = 2.0 * r * (r + rz);
        double A_comp = (mu == 1) ? (-ry / denom) : (rx / denom);
        acc += gl_w[k] * (double)Qm * A_comp;
    }
    return wrap_pi(acc);
}

/* Exact log(I_0(x)) to ~1e-15 */
static inline double log_i0(double x) {
    if (x < 0.0) x = -x;
    if (x <= 30.0) {
        double y = 0.25 * x * x;
        double sum = 1.0, term = 1.0;
        for (int k = 1; k <= 60; ++k) {
            term *= y / ((double)k * (double)k);
            sum += term;
            if (term < 1e-16 * sum) break;
        }
        return log(sum);
    } else {
        double inv8x = 1.0 / (8.0 * x);
        double sum = 1.0, term = 1.0;
        for (int k = 1; k <= 10; ++k) {
            double num = (double)(2 * k - 1);
            term *= (num * num) * inv8x / (double)k;
            sum += term;
        }
        return x - 0.5 * log(2.0 * M_PI * x) + log(sum);
    }
}

/* Exact Best-Fisher von Mises sampler: p(d) propto exp(kappa * cos(d)) on (-pi, pi] */
static inline double sample_vonmises(rng_t *rng, double kappa) {
    if (kappa < 0.5) {
        for (;;) {
            double d = (2.0 * rng_u01(rng) - 1.0) * M_PI;
            double u = rng_u01(rng);
            if (u <= exp(kappa * (cos(d) - 1.0))) return d;
        }
    }
    double tau = 1.0 + sqrt(1.0 + 4.0 * kappa * kappa);
    double rho = (tau - sqrt(2.0 * tau)) / (2.0 * kappa);
    double r = (1.0 + rho * rho) / (2.0 * rho);
    for (;;) {
        double u1 = rng_u01(rng), u2 = rng_u01(rng), u3 = rng_u01(rng);
        double z = cos(M_PI * u1);
        double f = (1.0 + r * z) / (r + z);
        double c = kappa * (r - f);
        if (u2 < c * (2.0 - c) || log(c / u2) + 1.0 - c >= 0.0) {
            if (f > 1.0) f = 1.0;
            if (f < -1.0) f = -1.0;
            double d = acos(f);
            return (u3 > 0.5) ? d : -d;
        }
    }
}

/* ==========================================================================
 * 2. Group Algebra: SU(2), U(1), O(2)
 * ========================================================================== */
typedef struct { double a0, a1, a2, a3; } su2_t;
typedef struct { int s; double th; } o2_t;

static inline su2_t su2_mul(su2_t u, su2_t v) {
    return (su2_t){
        u.a0 * v.a0 - u.a1 * v.a1 - u.a2 * v.a2 - u.a3 * v.a3,
        u.a0 * v.a1 + u.a1 * v.a0 + u.a2 * v.a3 - u.a3 * v.a2,
        u.a0 * v.a2 - u.a1 * v.a3 + u.a2 * v.a0 + u.a3 * v.a1,
        u.a0 * v.a3 + u.a1 * v.a2 - u.a2 * v.a1 + u.a3 * v.a0
    };
}
static inline su2_t su2_dag(su2_t u) { return (su2_t){u.a0, -u.a1, -u.a2, -u.a3}; }
static inline su2_t su2_mul_dag(su2_t u, su2_t v) {
    return (su2_t){
         u.a0 * v.a0 + u.a1 * v.a1 + u.a2 * v.a2 + u.a3 * v.a3,
        -u.a0 * v.a1 + u.a1 * v.a0 - u.a2 * v.a3 + u.a3 * v.a2,
        -u.a0 * v.a2 + u.a1 * v.a3 + u.a2 * v.a0 - u.a3 * v.a1,
        -u.a0 * v.a3 - u.a1 * v.a2 + u.a2 * v.a1 + u.a3 * v.a0
    };
}
static inline su2_t su2_dag_mul(su2_t u, su2_t v) {
    return (su2_t){
        u.a0 * v.a0 + u.a1 * v.a1 + u.a2 * v.a2 + u.a3 * v.a3,
        u.a0 * v.a1 - u.a1 * v.a0 - u.a2 * v.a3 + u.a3 * v.a2,
        u.a0 * v.a2 + u.a1 * v.a3 - u.a2 * v.a0 - u.a3 * v.a1,
        u.a0 * v.a3 - u.a1 * v.a2 + u.a2 * v.a1 - u.a3 * v.a0
    };
}
static inline su2_t su2_add(su2_t u, su2_t v) {
    return (su2_t){u.a0 + v.a0, u.a1 + v.a1, u.a2 + v.a2, u.a3 + v.a3};
}
static inline su2_t su2_scale(su2_t u, double c) {
    return (su2_t){u.a0 * c, u.a1 * c, u.a2 * c, u.a3 * c};
}
static inline double su2_dot(su2_t u, su2_t v) {
    return u.a0 * v.a0 + u.a1 * v.a1 + u.a2 * v.a2 + u.a3 * v.a3;
}
static inline double su2_norm(su2_t u) {
    return sqrt(su2_dot(u, u));
}

static inline su2_t su2_sample_hb(rng_t *rng, double alpha) {
    double x0;
    if (alpha < 1e-12) {
        double u1, s;
        do {
            x0 = 2.0 * rng_u01(rng) - 1.0;
            u1 = rng_u01(rng);
            s = 1.0 - x0 * x0;
        } while (u1 * u1 > s);
    } else if (alpha < 1.5) {
        double em = exp(-alpha), ep = exp(alpha), diff = ep - em;
        for (;;) {
            double r1 = rng_u01(rng), r2 = rng_u01(rng);
            x0 = log(em + r1 * diff) / alpha;
            if (x0 > 1.0) x0 = 1.0;
            if (x0 < -1.0) x0 = -1.0;
            if (r2 * r2 <= 1.0 - x0 * x0) break;
        }
    } else {
        double inv2a = 0.5 / alpha;
        for (;;) {
            double r1 = rng_u01(rng), r2 = rng_u01(rng), r3 = rng_u01(rng), r4 = rng_u01(rng);
            double c = cos(2.0 * M_PI * r2);
            double lam2 = -inv2a * (log(r1) + c * c * log(r3));
            if (lam2 <= 1.0 && r4 * r4 <= 1.0 - lam2) { x0 = 1.0 - 2.0 * lam2; break; }
        }
    }
    double r_rad = sqrt(fmax(0.0, 1.0 - x0 * x0));
    double cos_th = 2.0 * rng_u01(rng) - 1.0;
    double sin_th = sqrt(fmax(0.0, 1.0 - cos_th * cos_th));
    double phi = 2.0 * M_PI * rng_u01(rng);
    return (su2_t){x0, r_rad * sin_th * cos(phi), r_rad * sin_th * sin(phi), r_rad * cos_th};
}

static inline o2_t o2_mul(o2_t a, o2_t b) {
    return (o2_t){a.s ^ b.s, wrap_pi((b.s ? -a.th : a.th) + b.th)};
}
static inline o2_t o2_inv(o2_t a) {
    return (o2_t){a.s, a.s ? a.th : -a.th};
}
static inline double o2_re(o2_t a) { return (a.s == 0) ? cos(a.th) : 0.0; }
static inline double o2_im(o2_t a) { return (a.s == 0) ? sin(a.th) : 0.0; }

/* ==========================================================================
 * 3. Periodic 4D Lattice Infrastructure (with optional 't Hooft Z_2 twist!)
 *    twist_flag = 1 flips eta_p = -1 on (0, 1)-plaquettes at (x0, x1) = (0, 0).
 * ========================================================================== */
typedef struct {
    int L[4];
    int V;
    int *up;
    int *dn;
    int *par;
    int *coords; /* 4 ints per site */
} plat_t;

static inline int p_idx(const plat_t *lat, int x0, int x1, int x2, int x3) {
    int c0 = ((x0 % lat->L[0]) + lat->L[0]) % lat->L[0];
    int c1 = ((x1 % lat->L[1]) + lat->L[1]) % lat->L[1];
    int c2 = ((x2 % lat->L[2]) + lat->L[2]) % lat->L[2];
    int c3 = ((x3 % lat->L[3]) + lat->L[3]) % lat->L[3];
    return ((c0 * lat->L[1] + c1) * lat->L[2] + c2) * lat->L[3] + c3;
}

static void plat_init(plat_t *lat, int L0, int L1, int L2, int L3) {
    lat->L[0] = L0; lat->L[1] = L1; lat->L[2] = L2; lat->L[3] = L3;
    lat->V = L0 * L1 * L2 * L3;
    lat->up = (int *)malloc((size_t)lat->V * 4 * sizeof(int));
    lat->dn = (int *)malloc((size_t)lat->V * 4 * sizeof(int));
    lat->par = (int *)malloc((size_t)lat->V * sizeof(int));
    lat->coords = (int *)malloc((size_t)lat->V * 4 * sizeof(int));
    for (int x0 = 0; x0 < L0; ++x0)
    for (int x1 = 0; x1 < L1; ++x1)
    for (int x2 = 0; x2 < L2; ++x2)
    for (int x3 = 0; x3 < L3; ++x3) {
        int idx = ((x0 * L1 + x1) * L2 + x2) * L3 + x3;
        lat->par[idx] = (x0 + x1 + x2 + x3) & 1;
        lat->coords[idx * 4 + 0] = x0;
        lat->coords[idx * 4 + 1] = x1;
        lat->coords[idx * 4 + 2] = x2;
        lat->coords[idx * 4 + 3] = x3;
        int c[4] = {x0, x1, x2, x3};
        for (int mu = 0; mu < 4; ++mu) {
            int p[4] = {c[0], c[1], c[2], c[3]};
            p[mu] = (c[mu] + 1) % lat->L[mu];
            lat->up[idx * 4 + mu] = ((p[0] * L1 + p[1]) * L2 + p[2]) * L3 + p[3];
            p[mu] = (c[mu] + lat->L[mu] - 1) % lat->L[mu];
            lat->dn[idx * 4 + mu] = ((p[0] * L1 + p[1]) * L2 + p[2]) * L3 + p[3];
        }
    }
}

static void plat_free(plat_t *lat) {
    free(lat->up); free(lat->dn); free(lat->par); free(lat->coords);
}

/* Plaquette sign eta_p(base_site, mu, nu) for 't Hooft Z_2 twist in (0,1) plane */
static inline double plaq_eta(const plat_t *lat, int base, int mu, int nu, int twist) {
    if (!twist) return 1.0;
    if ((mu == 0 && nu == 1) || (mu == 1 && nu == 0)) {
        if (lat->coords[base * 4 + 0] == 0 && lat->coords[base * 4 + 1] == 0) return -1.0;
    }
    return 1.0;
}

/* --- SU(2) Periodic (with optional twist) --- */
static inline su2_t p_su2_staple_tw(const plat_t *lat, const su2_t *U, int x, int mu, int twist) {
    su2_t V = {0.0, 0.0, 0.0, 0.0};
    int x_pmu = lat->up[x * 4 + mu];
    for (int nu = 0; nu < 4; ++nu) {
        if (nu == mu) continue;
        int x_pnu = lat->up[x * 4 + nu];
        int x_mnu = lat->dn[x * 4 + nu];
        int x_pmu_mnu = lat->dn[x_pmu * 4 + nu];
        double ef = plaq_eta(lat, x, mu, nu, twist);
        double eb = plaq_eta(lat, x_mnu, mu, nu, twist);
        su2_t fwd = su2_mul_dag(su2_mul_dag(U[x_pmu * 4 + nu], U[x_pnu * 4 + mu]), U[x * 4 + nu]);
        su2_t bwd = su2_dag_mul(su2_mul(U[x_mnu * 4 + mu], U[x_pmu_mnu * 4 + nu]), U[x_mnu * 4 + nu]);
        if (ef < 0.0) fwd = su2_scale(fwd, -1.0);
        if (eb < 0.0) bwd = su2_scale(bwd, -1.0);
        V = su2_add(V, su2_add(fwd, bwd));
    }
    return V;
}

static void p_su2_sweep_hb(const plat_t *lat, su2_t *U, double beta, int twist, rng_t *rng) {
    for (int p = 0; p < 2; ++p)
    for (int mu = 0; mu < 4; ++mu)
    for (int x = 0; x < lat->V; ++x) {
        if (lat->par[x] != p) continue;
        su2_t V = p_su2_staple_tw(lat, U, x, mu, twist);
        double norm = su2_norm(V);
        if (norm < 1e-15) {
            U[x * 4 + mu] = su2_sample_hb(rng, 0.0);
        } else {
            double invn = 1.0 / norm;
            su2_t Vbar = {V.a0 * invn, V.a1 * invn, V.a2 * invn, V.a3 * invn};
            su2_t X = su2_sample_hb(rng, beta * norm);
            su2_t Un = su2_mul_dag(X, Vbar);
            double un = 1.0 / su2_norm(Un);
            U[x * 4 + mu] = (su2_t){Un.a0 * un, Un.a1 * un, Un.a2 * un, Un.a3 * un};
        }
    }
}

static void p_su2_sweep_or(const plat_t *lat, su2_t *U, int twist) {
    for (int p = 0; p < 2; ++p)
    for (int mu = 0; mu < 4; ++mu)
    for (int x = 0; x < lat->V; ++x) {
        if (lat->par[x] != p) continue;
        su2_t V = p_su2_staple_tw(lat, U, x, mu, twist);
        double norm = su2_norm(V);
        if (norm < 1e-15) continue;
        double invn = 1.0 / norm;
        su2_t Vbar = {V.a0 * invn, V.a1 * invn, V.a2 * invn, V.a3 * invn};
        su2_t Un = su2_dag_mul(su2_mul(Vbar, U[x * 4 + mu]), su2_dag(Vbar));
        double un = 1.0 / su2_norm(Un);
        U[x * 4 + mu] = (su2_t){Un.a0 * un, Un.a1 * un, Un.a2 * un, Un.a3 * un};
    }
}

/* --- U(1) Periodic (with optional twist) --- */
static inline void p_u1_staple_tw(
    const plat_t *lat, const double *U, int x, int mu, int twist, double *Sx, double *Sy
) {
    double cx = 0.0, sy = 0.0;
    int x_pmu = lat->up[x * 4 + mu];
    for (int nu = 0; nu < 4; ++nu) {
        if (nu == mu) continue;
        int x_pnu = lat->up[x * 4 + nu];
        int x_mnu = lat->dn[x * 4 + nu];
        int x_pmu_mnu = lat->dn[x_pmu * 4 + nu];
        double ef = plaq_eta(lat, x, mu, nu, twist);
        double eb = plaq_eta(lat, x_mnu, mu, nu, twist);
        double af = U[x_pmu * 4 + nu] - U[x_pnu * 4 + mu] - U[x * 4 + nu];
        double ab = -U[x_pmu_mnu * 4 + nu] - U[x_mnu * 4 + mu] + U[x_mnu * 4 + nu];
        cx += ef * cos(af) + eb * cos(ab);
        sy += ef * sin(af) + eb * sin(ab);
    }
    *Sx = cx; *Sy = sy;
}

static void p_u1_sweep_hb(const plat_t *lat, double *U, double beta, int twist, rng_t *rng) {
    for (int p = 0; p < 2; ++p)
    for (int mu = 0; mu < 4; ++mu)
    for (int x = 0; x < lat->V; ++x) {
        if (lat->par[x] != p) continue;
        double Sx, Sy;
        p_u1_staple_tw(lat, U, x, mu, twist, &Sx, &Sy);
        double R = sqrt(Sx * Sx + Sy * Sy);
        double psi = atan2(Sy, Sx);
        double d = sample_vonmises(rng, beta * R);
        U[x * 4 + mu] = wrap_pi(d - psi);
    }
}

static void p_u1_sweep_or(const plat_t *lat, double *U, int twist) {
    for (int p = 0; p < 2; ++p)
    for (int mu = 0; mu < 4; ++mu)
    for (int x = 0; x < lat->V; ++x) {
        if (lat->par[x] != p) continue;
        double Sx, Sy;
        p_u1_staple_tw(lat, U, x, mu, twist, &Sx, &Sy);
        double R = sqrt(Sx * Sx + Sy * Sy);
        if (R < 1e-15) continue;
        double psi = atan2(Sy, Sx);
        U[x * 4 + mu] = wrap_pi(-2.0 * psi - U[x * 4 + mu]);
    }
}

/* --- O(2) Periodic (with optional twist) --- */
static inline void p_o2_staple_tw(
    const plat_t *lat, const o2_t *U, int x, int mu, int twist,
    double *S0x, double *S0y, double *S1x, double *S1y
) {
    double c0 = 0.0, s0 = 0.0, c1 = 0.0, s1 = 0.0;
    int x_pmu = lat->up[x * 4 + mu];
    for (int nu = 0; nu < 4; ++nu) {
        if (nu == mu) continue;
        int x_pnu = lat->up[x * 4 + nu];
        int x_mnu = lat->dn[x * 4 + nu];
        int x_pmu_mnu = lat->dn[x_pmu * 4 + nu];
        double ef = plaq_eta(lat, x, mu, nu, twist);
        double eb = plaq_eta(lat, x_mnu, mu, nu, twist);
        o2_t vf = o2_mul(o2_mul(U[x_pmu * 4 + nu], o2_inv(U[x_pnu * 4 + mu])), o2_inv(U[x * 4 + nu]));
        if (vf.s == 0) { c0 += ef * cos(vf.th); s0 += ef * sin(vf.th); }
        else           { c1 += ef * cos(vf.th); s1 += ef * sin(vf.th); }
        o2_t vb = o2_mul(o2_mul(o2_inv(U[x_pmu_mnu * 4 + nu]), o2_inv(U[x_mnu * 4 + mu])), U[x_mnu * 4 + nu]);
        if (vb.s == 0) { c0 += eb * cos(vb.th); s0 += eb * sin(vb.th); }
        else           { c1 += eb * cos(vb.th); s1 += eb * sin(vb.th); }
    }
    *S0x = c0; *S0y = s0; *S1x = c1; *S1y = s1;
}

static void p_o2_sweep_hb(const plat_t *lat, o2_t *U, double beta, int twist, rng_t *rng) {
    for (int p = 0; p < 2; ++p)
    for (int mu = 0; mu < 4; ++mu)
    for (int x = 0; x < lat->V; ++x) {
        if (lat->par[x] != p) continue;
        double S0x, S0y, S1x, S1y;
        p_o2_staple_tw(lat, U, x, mu, twist, &S0x, &S0y, &S1x, &S1y);
        double R0 = sqrt(S0x * S0x + S0y * S0y);
        double R1 = sqrt(S1x * S1x + S1y * S1y);
        double diff = log_i0(beta * R1) - log_i0(beta * R0);
        double p0 = (diff > 50.0) ? 0.0 : ((diff < -50.0) ? 1.0 : 1.0 / (1.0 + exp(diff)));
        if (rng_u01(rng) < p0) {
            double psi0 = atan2(S0y, S0x);
            double d = sample_vonmises(rng, beta * R0);
            U[x * 4 + mu] = (o2_t){0, wrap_pi(d - psi0)};
        } else {
            double psi1 = atan2(S1y, S1x);
            double d = sample_vonmises(rng, beta * R1);
            U[x * 4 + mu] = (o2_t){1, wrap_pi(d + psi1)};
        }
    }
}

static void p_o2_sweep_or(const plat_t *lat, o2_t *U, int twist) {
    for (int p = 0; p < 2; ++p)
    for (int mu = 0; mu < 4; ++mu)
    for (int x = 0; x < lat->V; ++x) {
        if (lat->par[x] != p) continue;
        double S0x, S0y, S1x, S1y;
        p_o2_staple_tw(lat, U, x, mu, twist, &S0x, &S0y, &S1x, &S1y);
        o2_t cur = U[x * 4 + mu];
        if (cur.s == 0) {
            double R0 = sqrt(S0x * S0x + S0y * S0y);
            if (R0 > 1e-15) {
                double psi0 = atan2(S0y, S0x);
                U[x * 4 + mu].th = wrap_pi(-2.0 * psi0 - cur.th);
            }
        } else {
            double R1 = sqrt(S1x * S1x + S1y * S1y);
            if (R1 > 1e-15) {
                double psi1 = atan2(S1y, S1x);
                U[x * 4 + mu].th = wrap_pi(2.0 * psi1 - cur.th);
            }
        }
    }
}

/* ==========================================================================
 * 4. EXPERIMENT 2A: Rectangular Open-Box Parallel-Cut Buffer Gap
 *    Box [0..3d] x [0..L1] x [0..L2] x [0..L3]
 *    bc_mode: 0 = flat, 1 = U^*, 2 = Dirac monopole Qm=+1, 3 = Dirac monopole Qm=+2
 * ========================================================================== */
#define N_CUT_FEATS 11

typedef struct {
    int N[4];
    int V;
    int *up;
    int *dn;
    int *par;
    uint8_t *is_free;
} openbox_t;

static inline int ob_idx(const openbox_t *ob, int x0, int x1, int x2, int x3) {
    return ((x0 * ob->N[1] + x1) * ob->N[2] + x2) * ob->N[3] + x3;
}

static inline int ob_is_int(const openbox_t *ob, int x0, int x1, int x2, int x3) {
    return (x0 > 0 && x0 < ob->N[0] - 1 &&
            x1 > 0 && x1 < ob->N[1] - 1 &&
            x2 > 0 && x2 < ob->N[2] - 1 &&
            x3 > 0 && x3 < ob->N[3] - 1);
}

static void ob_init_rect(openbox_t *ob, int d, int L1, int L2, int L3) {
    ob->N[0] = 3 * d + 1;
    ob->N[1] = L1 + 1;
    ob->N[2] = L2 + 1;
    ob->N[3] = L3 + 1;
    ob->V = ob->N[0] * ob->N[1] * ob->N[2] * ob->N[3];
    ob->up = (int *)malloc((size_t)ob->V * 4 * sizeof(int));
    ob->dn = (int *)malloc((size_t)ob->V * 4 * sizeof(int));
    ob->par = (int *)malloc((size_t)ob->V * sizeof(int));
    ob->is_free = (uint8_t *)calloc((size_t)ob->V * 4, sizeof(uint8_t));
    for (int x0 = 0; x0 < ob->N[0]; ++x0)
    for (int x1 = 0; x1 < ob->N[1]; ++x1)
    for (int x2 = 0; x2 < ob->N[2]; ++x2)
    for (int x3 = 0; x3 < ob->N[3]; ++x3) {
        int idx = ob_idx(ob, x0, x1, x2, x3);
        ob->par[idx] = (x0 + x1 + x2 + x3) & 1;
        int c[4] = {x0, x1, x2, x3};
        for (int mu = 0; mu < 4; ++mu) {
            int p[4] = {c[0], c[1], c[2], c[3]};
            if (c[mu] + 1 < ob->N[mu]) {
                p[mu] = c[mu] + 1;
                ob->up[idx * 4 + mu] = ob_idx(ob, p[0], p[1], p[2], p[3]);
                if (ob_is_int(ob, c[0], c[1], c[2], c[3]) || ob_is_int(ob, p[0], p[1], p[2], p[3]))
                    ob->is_free[idx * 4 + mu] = 1;
            } else {
                ob->up[idx * 4 + mu] = -1;
            }
            p[mu] = c[mu];
            if (c[mu] > 0) {
                p[mu] = c[mu] - 1;
                ob->dn[idx * 4 + mu] = ob_idx(ob, p[0], p[1], p[2], p[3]);
            } else {
                ob->dn[idx * 4 + mu] = -1;
            }
        }
    }
}

static void ob_free(openbox_t *ob) {
    free(ob->up); free(ob->dn); free(ob->par); free(ob->is_free);
}

static inline su2_t ob_su2_staple(const openbox_t *ob, const su2_t *U, int x, int mu) {
    su2_t V = {0.0, 0.0, 0.0, 0.0};
    int x_pmu = ob->up[x * 4 + mu];
    for (int nu = 0; nu < 4; ++nu) {
        if (nu == mu) continue;
        int x_pnu = ob->up[x * 4 + nu];
        int x_mnu = ob->dn[x * 4 + nu];
        int x_pmu_mnu = ob->dn[x_pmu * 4 + nu];
        su2_t fwd = su2_mul_dag(su2_mul_dag(U[x_pmu * 4 + nu], U[x_pnu * 4 + mu]), U[x * 4 + nu]);
        su2_t bwd = su2_dag_mul(su2_mul(U[x_mnu * 4 + mu], U[x_pmu_mnu * 4 + nu]), U[x_mnu * 4 + nu]);
        V = su2_add(V, su2_add(fwd, bwd));
    }
    return V;
}

static void ob_su2_sweep_hb(const openbox_t *ob, su2_t *U, double beta, rng_t *rng) {
    for (int p = 0; p < 2; ++p)
    for (int mu = 0; mu < 4; ++mu)
    for (int x = 0; x < ob->V; ++x) {
        if (ob->par[x] != p || !ob->is_free[x * 4 + mu]) continue;
        su2_t V = ob_su2_staple(ob, U, x, mu);
        double norm = su2_norm(V);
        if (norm < 1e-15) {
            U[x * 4 + mu] = su2_sample_hb(rng, 0.0);
        } else {
            double invn = 1.0 / norm;
            su2_t Vbar = {V.a0 * invn, V.a1 * invn, V.a2 * invn, V.a3 * invn};
            su2_t X = su2_sample_hb(rng, beta * norm);
            su2_t Un = su2_mul_dag(X, Vbar);
            double un = 1.0 / su2_norm(Un);
            U[x * 4 + mu] = (su2_t){Un.a0 * un, Un.a1 * un, Un.a2 * un, Un.a3 * un};
        }
    }
}

static void ob_su2_sweep_or(const openbox_t *ob, su2_t *U) {
    for (int p = 0; p < 2; ++p)
    for (int mu = 0; mu < 4; ++mu)
    for (int x = 0; x < ob->V; ++x) {
        if (ob->par[x] != p || !ob->is_free[x * 4 + mu]) continue;
        su2_t V = ob_su2_staple(ob, U, x, mu);
        double norm = su2_norm(V);
        if (norm < 1e-15) continue;
        double invn = 1.0 / norm;
        su2_t Vbar = {V.a0 * invn, V.a1 * invn, V.a2 * invn, V.a3 * invn};
        su2_t Un = su2_dag_mul(su2_mul(Vbar, U[x * 4 + mu]), su2_dag(Vbar));
        double un = 1.0 / su2_norm(Un);
        U[x * 4 + mu] = (su2_t){Un.a0 * un, Un.a1 * un, Un.a2 * un, Un.a3 * un};
    }
}

static inline void ob_u1_staple(const openbox_t *ob, const double *U, int x, int mu, double *Sx, double *Sy) {
    double cx = 0.0, sy = 0.0;
    int x_pmu = ob->up[x * 4 + mu];
    for (int nu = 0; nu < 4; ++nu) {
        if (nu == mu) continue;
        int x_pnu = ob->up[x * 4 + nu];
        int x_mnu = ob->dn[x * 4 + nu];
        int x_pmu_mnu = ob->dn[x_pmu * 4 + nu];
        double af = U[x_pmu * 4 + nu] - U[x_pnu * 4 + mu] - U[x * 4 + nu];
        double ab = -U[x_pmu_mnu * 4 + nu] - U[x_mnu * 4 + mu] + U[x_mnu * 4 + nu];
        cx += cos(af) + cos(ab);
        sy += sin(af) + sin(ab);
    }
    *Sx = cx; *Sy = sy;
}

static void ob_u1_sweep_hb(const openbox_t *ob, double *U, double beta, rng_t *rng) {
    for (int p = 0; p < 2; ++p)
    for (int mu = 0; mu < 4; ++mu)
    for (int x = 0; x < ob->V; ++x) {
        if (ob->par[x] != p || !ob->is_free[x * 4 + mu]) continue;
        double Sx, Sy;
        ob_u1_staple(ob, U, x, mu, &Sx, &Sy);
        double R = sqrt(Sx * Sx + Sy * Sy);
        double psi = atan2(Sy, Sx);
        double d = sample_vonmises(rng, beta * R);
        U[x * 4 + mu] = wrap_pi(d - psi);
    }
}

static void ob_u1_sweep_or(const openbox_t *ob, double *U) {
    for (int p = 0; p < 2; ++p)
    for (int mu = 0; mu < 4; ++mu)
    for (int x = 0; x < ob->V; ++x) {
        if (ob->par[x] != p || !ob->is_free[x * 4 + mu]) continue;
        double Sx, Sy;
        ob_u1_staple(ob, U, x, mu, &Sx, &Sy);
        double R = sqrt(Sx * Sx + Sy * Sy);
        if (R < 1e-15) continue;
        double psi = atan2(Sy, Sx);
        U[x * 4 + mu] = wrap_pi(-2.0 * psi - U[x * 4 + mu]);
    }
}

static inline void ob_o2_staple(
    const openbox_t *ob, const o2_t *U, int x, int mu,
    double *S0x, double *S0y, double *S1x, double *S1y
) {
    double c0 = 0.0, s0 = 0.0, c1 = 0.0, s1 = 0.0;
    int x_pmu = ob->up[x * 4 + mu];
    for (int nu = 0; nu < 4; ++nu) {
        if (nu == mu) continue;
        int x_pnu = ob->up[x * 4 + nu];
        int x_mnu = ob->dn[x * 4 + nu];
        int x_pmu_mnu = ob->dn[x_pmu * 4 + nu];
        o2_t vf = o2_mul(o2_mul(U[x_pmu * 4 + nu], o2_inv(U[x_pnu * 4 + mu])), o2_inv(U[x * 4 + nu]));
        if (vf.s == 0) { c0 += cos(vf.th); s0 += sin(vf.th); }
        else           { c1 += cos(vf.th); s1 += sin(vf.th); }
        o2_t vb = o2_mul(o2_mul(o2_inv(U[x_pmu_mnu * 4 + nu]), o2_inv(U[x_mnu * 4 + mu])), U[x_mnu * 4 + nu]);
        if (vb.s == 0) { c0 += cos(vb.th); s0 += sin(vb.th); }
        else           { c1 += cos(vb.th); s1 += sin(vb.th); }
    }
    *S0x = c0; *S0y = s0; *S1x = c1; *S1y = s1;
}

static void ob_o2_sweep_hb(const openbox_t *ob, o2_t *U, double beta, rng_t *rng) {
    for (int p = 0; p < 2; ++p)
    for (int mu = 0; mu < 4; ++mu)
    for (int x = 0; x < ob->V; ++x) {
        if (ob->par[x] != p || !ob->is_free[x * 4 + mu]) continue;
        double S0x, S0y, S1x, S1y;
        ob_o2_staple(ob, U, x, mu, &S0x, &S0y, &S1x, &S1y);
        double R0 = sqrt(S0x * S0x + S0y * S0y);
        double R1 = sqrt(S1x * S1x + S1y * S1y);
        double diff = log_i0(beta * R1) - log_i0(beta * R0);
        double p0 = (diff > 50.0) ? 0.0 : ((diff < -50.0) ? 1.0 : 1.0 / (1.0 + exp(diff)));
        if (rng_u01(rng) < p0) {
            double psi0 = atan2(S0y, S0x);
            double d = sample_vonmises(rng, beta * R0);
            U[x * 4 + mu] = (o2_t){0, wrap_pi(d - psi0)};
        } else {
            double psi1 = atan2(S1y, S1x);
            double d = sample_vonmises(rng, beta * R1);
            U[x * 4 + mu] = (o2_t){1, wrap_pi(d + psi1)};
        }
    }
}

static void ob_o2_sweep_or(const openbox_t *ob, o2_t *U) {
    for (int p = 0; p < 2; ++p)
    for (int mu = 0; mu < 4; ++mu)
    for (int x = 0; x < ob->V; ++x) {
        if (ob->par[x] != p || !ob->is_free[x * 4 + mu]) continue;
        double S0x, S0y, S1x, S1y;
        ob_o2_staple(ob, U, x, mu, &S0x, &S0y, &S1x, &S1y);
        o2_t cur = U[x * 4 + mu];
        if (cur.s == 0) {
            double R0 = sqrt(S0x * S0x + S0y * S0y);
            if (R0 > 1e-15) {
                double psi0 = atan2(S0y, S0x);
                U[x * 4 + mu].th = wrap_pi(-2.0 * psi0 - cur.th);
            }
        } else {
            double R1 = sqrt(S1x * S1x + S1y * S1y);
            if (R1 > 1e-15) {
                double psi1 = atan2(S1y, S1x);
                U[x * 4 + mu].th = wrap_pi(2.0 * psi1 - cur.th);
            }
        }
    }
}

/* Compute 11 rich interior-gauge-invariant observables on cut plane x0 = xcut for arbitrary (L1, L2, L3) */
static void compute_cut_features_rect(
    int group_id, const openbox_t *ob, const void *U_ptr, int xcut, double *f
) {
    for (int k = 0; k < N_CUT_FEATS; ++k) f[k] = 0.0;
    int Ls[4] = { ob->N[0] - 1, ob->N[1] - 1, ob->N[2] - 1, ob->N[3] - 1 };

    if (group_id == 0) {
        const su2_t *U = (const su2_t *)U_ptr;
        double p23 = 0.0, p31 = 0.0, p12 = 0.0;
        for (int x1 = 0; x1 <= Ls[1]; ++x1)
        for (int x2 = 0; x2 <= Ls[2]; ++x2)
        for (int x3 = 0; x3 <= Ls[3]; ++x3) {
            int sgn = ((x1 + x2 + x3) & 1) ? -1 : 1;
            int idx = ob_idx(ob, xcut, x1, x2, x3);
            if (x1 < Ls[1] && x2 < Ls[2] && x3 >= 1 && x3 <= Ls[3] - 1) {
                int xp1 = ob->up[idx * 4 + 1], xp2 = ob->up[idx * 4 + 2];
                su2_t a = su2_mul(U[idx * 4 + 1], U[xp1 * 4 + 2]);
                su2_t b = su2_mul(U[idx * 4 + 2], U[xp2 * 4 + 1]);
                double r = su2_dot(a, b);
                f[0] += r; f[1] += r * r; f[2] += (double)sgn * r; p12 += r;
            }
            if (x1 < Ls[1] && x3 < Ls[3] && x2 >= 1 && x2 <= Ls[2] - 1) {
                int xp1 = ob->up[idx * 4 + 1], xp3 = ob->up[idx * 4 + 3];
                su2_t a = su2_mul(U[idx * 4 + 1], U[xp1 * 4 + 3]);
                su2_t b = su2_mul(U[idx * 4 + 3], U[xp3 * 4 + 1]);
                double r = su2_dot(a, b);
                f[0] += r; f[1] += r * r; f[2] += (double)sgn * r; p31 += r;
            }
            if (x2 < Ls[2] && x3 < Ls[3] && x1 >= 1 && x1 <= Ls[1] - 1) {
                int xp2 = ob->up[idx * 4 + 2], xp3 = ob->up[idx * 4 + 3];
                su2_t a = su2_mul(U[idx * 4 + 2], U[xp2 * 4 + 3]);
                su2_t b = su2_mul(U[idx * 4 + 3], U[xp3 * 4 + 2]);
                double r = su2_dot(a, b);
                f[0] += r; f[1] += r * r; f[2] += (double)sgn * r; p23 += r;
            }
        }
        f[5] = p23 - p12;
        f[6] = p31 - p12;

        for (int j = 1; j <= 3; ++j)
        for (int k = 1; k <= 3; ++k) {
            if (j == k) continue;
            int oth = 6 - j - k;
            int c[4]; c[0] = xcut;
            for (c[oth] = 1; c[oth] <= Ls[oth] - 1; ++c[oth])
            for (c[j] = 0; c[j] + 2 <= Ls[j]; ++c[j])
            for (c[k] = 0; c[k] + 1 <= Ls[k]; ++c[k]) {
                int i0 = ob_idx(ob, c[0], c[1], c[2], c[3]);
                int i1 = ob->up[i0 * 4 + j], i2 = ob->up[i1 * 4 + j];
                int j0 = ob->up[i0 * 4 + k], j1 = ob->up[j0 * 4 + j];
                su2_t bot = su2_mul(su2_mul(U[i0 * 4 + j], U[i1 * 4 + j]), U[i2 * 4 + k]);
                su2_t top = su2_mul(U[i0 * 4 + k], su2_mul(U[j0 * 4 + j], U[j1 * 4 + j]));
                f[3] += su2_dot(bot, top);
            }
            if (j < k) {
                for (c[oth] = 1; c[oth] <= Ls[oth] - 1; ++c[oth])
                for (c[j] = 0; c[j] + 2 <= Ls[j]; ++c[j])
                for (c[k] = 0; c[k] + 2 <= Ls[k]; ++c[k]) {
                    int i0 = ob_idx(ob, c[0], c[1], c[2], c[3]);
                    int i1 = ob->up[i0 * 4 + j], i2 = ob->up[i1 * 4 + j], i2k = ob->up[i2 * 4 + k];
                    int k1 = ob->up[i0 * 4 + k], k2 = ob->up[k1 * 4 + k], k2j = ob->up[k2 * 4 + j];
                    su2_t p1 = su2_mul(su2_mul(U[i0 * 4 + j], U[i1 * 4 + j]),
                                       su2_mul(U[i2 * 4 + k], U[i2k * 4 + k]));
                    su2_t p2 = su2_mul(su2_mul(U[i0 * 4 + k], U[k1 * 4 + k]),
                                       su2_mul(U[k2 * 4 + j], U[k2j * 4 + j]));
                    f[4] += su2_dot(p1, p2);
                }
            }
        }
        /* Open boundary-to-boundary Wilson lines (indices 7, 8, 9, 10) */
        for (int mu = 1; mu <= 3; ++mu) {
            int a = (mu == 1) ? 2 : 1;
            int b = (mu == 3) ? 2 : 3;
            int c[4]; c[0] = xcut;
            for (c[a] = 1; c[a] <= Ls[a] - 1; ++c[a])
            for (c[b] = 1; c[b] <= Ls[b] - 1; ++c[b]) {
                su2_t W = {1.0, 0.0, 0.0, 0.0};
                for (c[mu] = 0; c[mu] < Ls[mu]; ++c[mu]) {
                    int idx = ob_idx(ob, c[0], c[1], c[2], c[3]);
                    W = su2_mul(W, U[idx * 4 + mu]);
                }
                f[7]  += W.a1;
                f[8]  += W.a0;
                f[9]  += W.a2;
                f[10] += W.a3;
            }
        }
    } else if (group_id == 1) {
        const double *U = (const double *)U_ptr;
        for (int x1 = 0; x1 <= Ls[1]; ++x1)
        for (int x2 = 0; x2 <= Ls[2]; ++x2)
        for (int x3 = 0; x3 <= Ls[3]; ++x3) {
            int sgn = ((x1 + x2 + x3) & 1) ? -1 : 1;
            int idx = ob_idx(ob, xcut, x1, x2, x3);
            if (x1 < Ls[1] && x2 < Ls[2] && x3 >= 1 && x3 <= Ls[3] - 1) {
                int xp1 = ob->up[idx * 4 + 1], xp2 = ob->up[idx * 4 + 2];
                double th = U[idx * 4 + 1] + U[xp1 * 4 + 2] - U[xp2 * 4 + 1] - U[idx * 4 + 2];
                double r = cos(th);
                f[0] += r; f[1] += r * r; f[2] += (double)sgn * r; f[7] += sin(th);
            }
            if (x1 < Ls[1] && x3 < Ls[3] && x2 >= 1 && x2 <= Ls[2] - 1) {
                int xp1 = ob->up[idx * 4 + 1], xp3 = ob->up[idx * 4 + 3];
                double th = U[idx * 4 + 1] + U[xp1 * 4 + 3] - U[xp3 * 4 + 1] - U[idx * 4 + 3];
                double r = cos(th);
                f[0] += r; f[1] += r * r; f[2] += (double)sgn * r; f[6] += sin(th);
            }
            if (x2 < Ls[2] && x3 < Ls[3] && x1 >= 1 && x1 <= Ls[1] - 1) {
                int xp2 = ob->up[idx * 4 + 2], xp3 = ob->up[idx * 4 + 3];
                double th = U[idx * 4 + 2] + U[xp2 * 4 + 3] - U[xp3 * 4 + 2] - U[idx * 4 + 3];
                double r = cos(th);
                f[0] += r; f[1] += r * r; f[2] += (double)sgn * r; f[5] += sin(th);
            }
        }
        for (int j = 1; j <= 3; ++j)
        for (int k = 1; k <= 3; ++k) {
            if (j == k) continue;
            int oth = 6 - j - k;
            int c[4]; c[0] = xcut;
            for (c[oth] = 1; c[oth] <= Ls[oth] - 1; ++c[oth])
            for (c[j] = 0; c[j] + 2 <= Ls[j]; ++c[j])
            for (c[k] = 0; c[k] + 1 <= Ls[k]; ++c[k]) {
                int i0 = ob_idx(ob, c[0], c[1], c[2], c[3]);
                int i1 = ob->up[i0 * 4 + j], i2 = ob->up[i1 * 4 + j];
                int j0 = ob->up[i0 * 4 + k], j1 = ob->up[j0 * 4 + j];
                double th = U[i0 * 4 + j] + U[i1 * 4 + j] + U[i2 * 4 + k]
                          - U[j1 * 4 + j] - U[j0 * 4 + j] - U[i0 * 4 + k];
                f[3] += cos(th);
            }
            if (j < k) {
                for (c[oth] = 1; c[oth] <= Ls[oth] - 1; ++c[oth])
                for (c[j] = 0; c[j] + 2 <= Ls[j]; ++c[j])
                for (c[k] = 0; c[k] + 2 <= Ls[k]; ++c[k]) {
                    int i0 = ob_idx(ob, c[0], c[1], c[2], c[3]);
                    int i1 = ob->up[i0 * 4 + j], i2 = ob->up[i1 * 4 + j], i2k = ob->up[i2 * 4 + k];
                    int k1 = ob->up[i0 * 4 + k], k2 = ob->up[k1 * 4 + k], k2j = ob->up[k2 * 4 + j];
                    double th = U[i0 * 4 + j] + U[i1 * 4 + j] + U[i2 * 4 + k] + U[i2k * 4 + k]
                              - U[k2j * 4 + j] - U[k2 * 4 + j] - U[k1 * 4 + k] - U[i0 * 4 + k];
                    f[4] += cos(th);
                }
            }
        }
        for (int mu = 1; mu <= 3; ++mu) {
            int a = (mu == 1) ? 2 : 1;
            int b = (mu == 3) ? 2 : 3;
            int c[4]; c[0] = xcut;
            for (c[a] = 1; c[a] <= Ls[a] - 1; ++c[a])
            for (c[b] = 1; c[b] <= Ls[b] - 1; ++c[b]) {
                double th = 0.0;
                for (c[mu] = 0; c[mu] < Ls[mu]; ++c[mu]) {
                    int idx = ob_idx(ob, c[0], c[1], c[2], c[3]);
                    th += U[idx * 4 + mu];
                }
                f[8]  += cos(th);
                f[9]  += sin(th);
                f[10] += cos(2.0 * th);
            }
        }
    } else {
        const o2_t *U = (const o2_t *)U_ptr;
        for (int x1 = 0; x1 <= Ls[1]; ++x1)
        for (int x2 = 0; x2 <= Ls[2]; ++x2)
        for (int x3 = 0; x3 <= Ls[3]; ++x3) {
            int sgn = ((x1 + x2 + x3) & 1) ? -1 : 1;
            int idx = ob_idx(ob, xcut, x1, x2, x3);
            if (x1 < Ls[1] && x2 < Ls[2] && x3 >= 1 && x3 <= Ls[3] - 1) {
                int xp1 = ob->up[idx * 4 + 1], xp2 = ob->up[idx * 4 + 2];
                o2_t p = o2_mul(o2_mul(U[idx * 4 + 1], U[xp1 * 4 + 2]),
                                o2_inv(o2_mul(U[idx * 4 + 2], U[xp2 * 4 + 1])));
                double r = o2_re(p);
                f[0] += r; f[1] += r * r; f[2] += (double)sgn * r; f[7] += o2_im(p);
                if (p.s == 1) f[10] += 1.0;
            }
            if (x1 < Ls[1] && x3 < Ls[3] && x2 >= 1 && x2 <= Ls[2] - 1) {
                int xp1 = ob->up[idx * 4 + 1], xp3 = ob->up[idx * 4 + 3];
                o2_t p = o2_mul(o2_mul(U[idx * 4 + 1], U[xp1 * 4 + 3]),
                                o2_inv(o2_mul(U[idx * 4 + 3], U[xp3 * 4 + 1])));
                double r = o2_re(p);
                f[0] += r; f[1] += r * r; f[2] += (double)sgn * r; f[6] += o2_im(p);
                if (p.s == 1) f[10] += 1.0;
            }
            if (x2 < Ls[2] && x3 < Ls[3] && x1 >= 1 && x1 <= Ls[1] - 1) {
                int xp2 = ob->up[idx * 4 + 2], xp3 = ob->up[idx * 4 + 3];
                o2_t p = o2_mul(o2_mul(U[idx * 4 + 2], U[xp2 * 4 + 3]),
                                o2_inv(o2_mul(U[idx * 4 + 3], U[xp3 * 4 + 2])));
                double r = o2_re(p);
                f[0] += r; f[1] += r * r; f[2] += (double)sgn * r; f[5] += o2_im(p);
                if (p.s == 1) f[10] += 1.0;
            }
        }
        for (int j = 1; j <= 3; ++j)
        for (int k = 1; k <= 3; ++k) {
            if (j == k) continue;
            int oth = 6 - j - k;
            int c[4]; c[0] = xcut;
            for (c[oth] = 1; c[oth] <= Ls[oth] - 1; ++c[oth])
            for (c[j] = 0; c[j] + 2 <= Ls[j]; ++c[j])
            for (c[k] = 0; c[k] + 1 <= Ls[k]; ++c[k]) {
                int i0 = ob_idx(ob, c[0], c[1], c[2], c[3]);
                int i1 = ob->up[i0 * 4 + j], i2 = ob->up[i1 * 4 + j];
                int j0 = ob->up[i0 * 4 + k], j1 = ob->up[j0 * 4 + j];
                o2_t bot = o2_mul(o2_mul(U[i0 * 4 + j], U[i1 * 4 + j]), U[i2 * 4 + k]);
                o2_t top = o2_mul(U[i0 * 4 + k], o2_mul(U[j0 * 4 + j], U[j1 * 4 + j]));
                f[3] += o2_re(o2_mul(bot, o2_inv(top)));
            }
            if (j < k) {
                for (c[oth] = 1; c[oth] <= Ls[oth] - 1; ++c[oth])
                for (c[j] = 0; c[j] + 2 <= Ls[j]; ++c[j])
                for (c[k] = 0; c[k] + 2 <= Ls[k]; ++c[k]) {
                    int i0 = ob_idx(ob, c[0], c[1], c[2], c[3]);
                    int i1 = ob->up[i0 * 4 + j], i2 = ob->up[i1 * 4 + j], i2k = ob->up[i2 * 4 + k];
                    int k1 = ob->up[i0 * 4 + k], k2 = ob->up[k1 * 4 + k], k2j = ob->up[k2 * 4 + j];
                    o2_t p1 = o2_mul(o2_mul(U[i0 * 4 + j], U[i1 * 4 + j]),
                                     o2_mul(U[i2 * 4 + k], U[i2k * 4 + k]));
                    o2_t p2 = o2_mul(o2_mul(U[i0 * 4 + k], U[k1 * 4 + k]),
                                     o2_mul(U[k2 * 4 + j], U[k2j * 4 + j]));
                    f[4] += o2_re(o2_mul(p1, o2_inv(p2)));
                }
            }
        }
        for (int mu = 1; mu <= 3; ++mu) {
            int a = (mu == 1) ? 2 : 1;
            int b = (mu == 3) ? 2 : 3;
            int c[4]; c[0] = xcut;
            for (c[a] = 1; c[a] <= Ls[a] - 1; ++c[a])
            for (c[b] = 1; c[b] <= Ls[b] - 1; ++c[b]) {
                o2_t W = {0, 0.0};
                for (c[mu] = 0; c[mu] < Ls[mu]; ++c[mu]) {
                    int idx = ob_idx(ob, c[0], c[1], c[2], c[3]);
                    W = o2_mul(W, U[idx * 4 + mu]);
                }
                f[8] += o2_re(W);
                f[9] += o2_im(W);
            }
        }
    }
}

/* Self-test helper: returns exact total boundary magnetic flux / (2*pi) on slice x0 = d */
double check_monopole_boundary_flux(int L1, int L2, int L3, int Qm) {
    double c1 = 0.5 * L1 + 0.23, c2 = 0.5 * L2 + 0.31, c3 = 0.5 * L3 + 0.19;
    double flux = 0.0;
    /* Sum outward-oriented wrapped plaquette angles on all 6 faces of [0..L1]x[0..L2]x[0..L3] */
    /* Face x3 = L3 (+e3) and x3 = 0 (-e3): plaquettes in (1,2) plane */
    for (int x1 = 0; x1 < L1; ++x1)
    for (int x2 = 0; x2 < L2; ++x2) {
        double p_top = monopole_link_angle(x1, x2, L3, 1, c1, c2, c3, Qm)
                     + monopole_link_angle(x1+1, x2, L3, 2, c1, c2, c3, Qm)
                     - monopole_link_angle(x1, x2+1, L3, 1, c1, c2, c3, Qm)
                     - monopole_link_angle(x1, x2, L3, 2, c1, c2, c3, Qm);
        double p_bot = monopole_link_angle(x1, x2, 0, 1, c1, c2, c3, Qm)
                     + monopole_link_angle(x1+1, x2, 0, 2, c1, c2, c3, Qm)
                     - monopole_link_angle(x1, x2+1, 0, 1, c1, c2, c3, Qm)
                     - monopole_link_angle(x1, x2, 0, 2, c1, c2, c3, Qm);
        flux += wrap_pi(p_top) - wrap_pi(p_bot);
    }
    /* Face x1 = L1 (+e1) and x1 = 0 (-e1): plaquettes in (2,3) plane */
    for (int x2 = 0; x2 < L2; ++x2)
    for (int x3 = 0; x3 < L3; ++x3) {
        double p_hi = monopole_link_angle(L1, x2, x3, 2, c1, c2, c3, Qm)
                    + monopole_link_angle(L1, x2+1, x3, 3, c1, c2, c3, Qm)
                    - monopole_link_angle(L1, x2, x3+1, 2, c1, c2, c3, Qm)
                    - monopole_link_angle(L1, x2, x3, 3, c1, c2, c3, Qm);
        double p_lo = monopole_link_angle(0, x2, x3, 2, c1, c2, c3, Qm)
                    + monopole_link_angle(0, x2+1, x3, 3, c1, c2, c3, Qm)
                    - monopole_link_angle(0, x2, x3+1, 2, c1, c2, c3, Qm)
                    - monopole_link_angle(0, x2, x3, 3, c1, c2, c3, Qm);
        flux += wrap_pi(p_hi) - wrap_pi(p_lo);
    }
    /* Face x2 = L2 (+e2) and x2 = 0 (-e2): plaquettes in (3,1) plane */
    for (int x3 = 0; x3 < L3; ++x3)
    for (int x1 = 0; x1 < L1; ++x1) {
        double p_hi = monopole_link_angle(x1, L2, x3, 3, c1, c2, c3, Qm)
                    + monopole_link_angle(x1, L2, x3+1, 1, c1, c2, c3, Qm)
                    - monopole_link_angle(x1+1, L2, x3, 3, c1, c2, c3, Qm)
                    - monopole_link_angle(x1, L2, x3, 1, c1, c2, c3, Qm);
        double p_lo = monopole_link_angle(x1, 0, x3, 3, c1, c2, c3, Qm)
                    + monopole_link_angle(x1, 0, x3+1, 1, c1, c2, c3, Qm)
                    - monopole_link_angle(x1+1, 0, x3, 3, c1, c2, c3, Qm)
                    - monopole_link_angle(x1, 0, x3, 1, c1, c2, c3, Qm);
        flux += wrap_pi(p_hi) - wrap_pi(p_lo);
    }
    return flux / (2.0 * M_PI);
}

void run_buffer_gap_rect(
    int group_id, int d, int L1, int L2, int L3, double beta, int bc_mode,
    int n_therm, int n_meas, int n_skip, int n_or,
    uint64_t seed, double *out_X, double *out_Y
) {
    openbox_t ob;
    ob_init_rect(&ob, d, L1, L2, L3);
    rng_t rng;
    rng_seed(&rng, seed);

    void *U = NULL;
    if (group_id == 0)      U = malloc((size_t)ob.V * 4 * sizeof(su2_t));
    else if (group_id == 1) U = malloc((size_t)ob.V * 4 * sizeof(double));
    else                    U = malloc((size_t)ob.V * 4 * sizeof(o2_t));

    double c1 = 0.5 * L1 + 0.23, c2 = 0.5 * L2 + 0.31, c3 = 0.5 * L3 + 0.19;
    int Qm = (bc_mode == 2) ? 1 : ((bc_mode == 3) ? 2 : 0);

    for (int x0 = 0; x0 < ob.N[0]; ++x0)
    for (int x1 = 0; x1 < ob.N[1]; ++x1)
    for (int x2 = 0; x2 < ob.N[2]; ++x2)
    for (int x3 = 0; x3 < ob.N[3]; ++x3) {
        int idx = ob_idx(&ob, x0, x1, x2, x3);
        for (int mu = 0; mu < 4; ++mu) {
            if (bc_mode == 0 || bc_mode == 1) {
                int sg = (bc_mode == 0) ? 1 : ustar_sign(x0, x1, x2, x3, mu);
                if (group_id == 0)      ((su2_t *)U)[idx * 4 + mu] = (su2_t){(double)sg, 0.0, 0.0, 0.0};
                else if (group_id == 1) ((double *)U)[idx * 4 + mu] = (sg == 1) ? 0.0 : M_PI;
                else                    ((o2_t *)U)[idx * 4 + mu] = (o2_t){0, (sg == 1) ? 0.0 : M_PI};
            } else {
                /* bc_mode = 2 (Qm=1) or 3 (Qm=2): exact Wu-Yang U(1) monopole embedded in G */
                double th = monopole_link_angle(x1, x2, x3, mu, c1, c2, c3, Qm);
                if (group_id == 0) {
                    /* Embed U(1) -> SU(2) as exp(i * th * sigma_3) = (cos th, 0, 0, sin th) */
                    ((su2_t *)U)[idx * 4 + mu] = (su2_t){cos(th), 0.0, 0.0, sin(th)};
                } else if (group_id == 1) {
                    ((double *)U)[idx * 4 + mu] = th;
                } else {
                    ((o2_t *)U)[idx * 4 + mu] = (o2_t){0, th};
                }
            }
        }
    }

    /* Randomize interior free links for hot start on monopole/SU(2) so W^+- unwinding isn't stuck */
    for (int x = 0; x < ob.V; ++x)
    for (int mu = 0; mu < 4; ++mu) {
        if (!ob.is_free[x * 4 + mu]) continue;
        if (bc_mode >= 2) {
            if (group_id == 0)      ((su2_t *)U)[x * 4 + mu] = su2_sample_hb(&rng, 0.0);
            else if (group_id == 1) ((double *)U)[x * 4 + mu] = (2.0 * rng_u01(&rng) - 1.0) * M_PI;
            else                    ((o2_t *)U)[x * 4 + mu] = (o2_t){(int)(rng_u64(&rng) & 1), (2.0 * rng_u01(&rng) - 1.0) * M_PI};
        }
    }

    for (int s = 0; s < n_therm; ++s) {
        if (group_id == 0) {
            ob_su2_sweep_hb(&ob, (su2_t *)U, beta, &rng);
            for (int k = 0; k < n_or; ++k) ob_su2_sweep_or(&ob, (su2_t *)U);
        } else if (group_id == 1) {
            ob_u1_sweep_hb(&ob, (double *)U, beta, &rng);
            for (int k = 0; k < n_or; ++k) ob_u1_sweep_or(&ob, (double *)U);
        } else {
            ob_o2_sweep_hb(&ob, (o2_t *)U, beta, &rng);
            for (int k = 0; k < n_or; ++k) ob_o2_sweep_or(&ob, (o2_t *)U);
        }
    }

    for (int m = 0; m < n_meas; ++m) {
        for (int sk = 0; sk < n_skip; ++sk) {
            if (group_id == 0) {
                ob_su2_sweep_hb(&ob, (su2_t *)U, beta, &rng);
                for (int k = 0; k < n_or; ++k) ob_su2_sweep_or(&ob, (su2_t *)U);
            } else if (group_id == 1) {
                ob_u1_sweep_hb(&ob, (double *)U, beta, &rng);
                for (int k = 0; k < n_or; ++k) ob_u1_sweep_or(&ob, (double *)U);
            } else {
                ob_o2_sweep_hb(&ob, (o2_t *)U, beta, &rng);
                for (int k = 0; k < n_or; ++k) ob_o2_sweep_or(&ob, (o2_t *)U);
            }
        }
        compute_cut_features_rect(group_id, &ob, U, d,     out_X + (size_t)m * N_CUT_FEATS);
        compute_cut_features_rect(group_id, &ob, U, 2 * d, out_Y + (size_t)m * N_CUT_FEATS);
    }

    free(U);
    ob_free(&ob);
}

/* ==========================================================================
 * 5. EXPERIMENT 2B: Exact 79-Path 4D `sym27` Polar RG Blocking (8^4 -> 4^4)
 *    + Exact Schwinger-Dyson Effective Coupling b_eff^SD & Plaquette Matching
 * ========================================================================== */
typedef struct {
    double w;
    int len;
    int ax[8];
    int sg[8];
} sym27_path_t;

static sym27_path_t g_sym27[4][79];
static int g_sym27_ready = 0;

static void init_sym27_table(void) {
    if (g_sym27_ready) return;
    static const int perms3[6][3] = {
        {0,1,2}, {0,2,1}, {1,0,2}, {1,2,0}, {2,0,1}, {2,1,0}
    };
    static const int perms2[2][2] = { {0,1}, {1,0} };
    for (int mu = 0; mu < 4; ++mu) {
        int tr[3], ti = 0;
        for (int nu = 0; nu < 4; ++nu) if (nu != mu) tr[ti++] = nu;
        int idx = 0;
        for (int o0 = -1; o0 <= 1; ++o0)
        for (int o1 = -1; o1 <= 1; ++o1)
        for (int o2 = -1; o2 <= 1; ++o2) {
            int o[3] = {o0, o1, o2};
            double w = 1.0;
            int st_ax[3], st_sg[3], h = 0;
            for (int k = 0; k < 3; ++k) {
                w *= (o[k] == 0) ? 0.5 : 0.25;
                if (o[k] != 0) { st_ax[h] = tr[k]; st_sg[h] = o[k]; ++h; }
            }
            if (h == 0) {
                sym27_path_t *p = &g_sym27[mu][idx++];
                p->w = w; p->len = 2;
                p->ax[0] = mu; p->sg[0] = 1;
                p->ax[1] = mu; p->sg[1] = 1;
            } else if (h == 1) {
                sym27_path_t *p = &g_sym27[mu][idx++];
                p->w = w; p->len = 4;
                p->ax[0] = st_ax[0]; p->sg[0] = st_sg[0];
                p->ax[1] = mu;       p->sg[1] = 1;
                p->ax[2] = mu;       p->sg[2] = 1;
                p->ax[3] = st_ax[0]; p->sg[3] = -st_sg[0];
            } else if (h == 2) {
                for (int pi = 0; pi < 2; ++pi) {
                    sym27_path_t *p = &g_sym27[mu][idx++];
                    p->w = w * 0.5; p->len = 6;
                    p->ax[0] = st_ax[perms2[pi][0]]; p->sg[0] = st_sg[perms2[pi][0]];
                    p->ax[1] = st_ax[perms2[pi][1]]; p->sg[1] = st_sg[perms2[pi][1]];
                    p->ax[2] = mu;                   p->sg[2] = 1;
                    p->ax[3] = mu;                   p->sg[3] = 1;
                    p->ax[4] = st_ax[perms2[pi][1]]; p->sg[4] = -st_sg[perms2[pi][1]];
                    p->ax[5] = st_ax[perms2[pi][0]]; p->sg[5] = -st_sg[perms2[pi][0]];
                }
            } else {
                for (int pi = 0; pi < 6; ++pi) {
                    sym27_path_t *p = &g_sym27[mu][idx++];
                    p->w = w / 6.0; p->len = 8;
                    p->ax[0] = st_ax[perms3[pi][0]]; p->sg[0] = st_sg[perms3[pi][0]];
                    p->ax[1] = st_ax[perms3[pi][1]]; p->sg[1] = st_sg[perms3[pi][1]];
                    p->ax[2] = st_ax[perms3[pi][2]]; p->sg[2] = st_sg[perms3[pi][2]];
                    p->ax[3] = mu;                   p->sg[3] = 1;
                    p->ax[4] = mu;                   p->sg[4] = 1;
                    p->ax[5] = st_ax[perms3[pi][2]]; p->sg[5] = -st_sg[perms3[pi][2]];
                    p->ax[6] = st_ax[perms3[pi][1]]; p->sg[6] = -st_sg[perms3[pi][1]];
                    p->ax[7] = st_ax[perms3[pi][0]]; p->sg[7] = -st_sg[perms3[pi][0]];
                }
            }
        }
    }
    g_sym27_ready = 1;
}

/* Measure <Re U_p>, <Re U_{2x1}>, and exact Schwinger-Dyson (num, den) on periodic lat */
static void measure_periodic_obs(
    int group_id, const plat_t *lat, const void *U_ptr,
    double *out_plaq, double *out_rect, double *out_sd_num, double *out_sd_den
) {
    double sum_p = 0.0, sum_r = 0.0, sd_num = 0.0, sd_den = 0.0;
    int n_plaq = 6 * lat->V;
    int n_rect = 12 * lat->V;
    int n_links = 4 * lat->V;

    if (group_id == 0) {
        const su2_t *U = (const su2_t *)U_ptr;
        for (int x = 0; x < lat->V; ++x) {
            for (int mu = 0; mu < 4; ++mu)
            for (int nu = mu + 1; nu < 4; ++nu) {
                int xpm = lat->up[x * 4 + mu], xpn = lat->up[x * 4 + nu];
                su2_t a = su2_mul(U[x * 4 + mu], U[xpm * 4 + nu]);
                su2_t b = su2_mul(U[x * 4 + nu], U[xpn * 4 + mu]);
                sum_p += su2_dot(a, b);
            }
            for (int mu = 0; mu < 4; ++mu)
            for (int nu = 0; nu < 4; ++nu) {
                if (mu == nu) continue;
                int x1 = lat->up[x * 4 + mu], x2 = lat->up[x1 * 4 + mu];
                int y0 = lat->up[x * 4 + nu], y1 = lat->up[y0 * 4 + mu];
                su2_t bot = su2_mul(su2_mul(U[x * 4 + mu], U[x1 * 4 + mu]), U[x2 * 4 + nu]);
                su2_t top = su2_mul(U[x * 4 + nu], su2_mul(U[y0 * 4 + mu], U[y1 * 4 + mu]));
                sum_r += su2_dot(bot, top);
            }
            for (int mu = 0; mu < 4; ++mu) {
                su2_t H = p_su2_staple_tw(lat, U, x, mu, 0);
                /* Action term for U_e is beta * Re(U_e * H) = beta * dot(U_e, H^dag) */
                su2_t Hdag = su2_dag(H);
                double dot = su2_dot(U[x * 4 + mu], Hdag);
                double h2 = su2_dot(Hdag, Hdag);
                sd_num += 3.0 * dot;
                sd_den += (h2 - dot * dot);
            }
        }
    } else if (group_id == 1) {
        const double *U = (const double *)U_ptr;
        for (int x = 0; x < lat->V; ++x) {
            for (int mu = 0; mu < 4; ++mu)
            for (int nu = mu + 1; nu < 4; ++nu) {
                int xpm = lat->up[x * 4 + mu], xpn = lat->up[x * 4 + nu];
                double th = U[x * 4 + mu] + U[xpm * 4 + nu] - U[xpn * 4 + mu] - U[x * 4 + nu];
                sum_p += cos(th);
            }
            for (int mu = 0; mu < 4; ++mu)
            for (int nu = 0; nu < 4; ++nu) {
                if (mu == nu) continue;
                int x1 = lat->up[x * 4 + mu], x2 = lat->up[x1 * 4 + mu];
                int y0 = lat->up[x * 4 + nu], y1 = lat->up[y0 * 4 + mu];
                double th = U[x * 4 + mu] + U[x1 * 4 + mu] + U[x2 * 4 + nu]
                          - U[y1 * 4 + mu] - U[y0 * 4 + mu] - U[x * 4 + nu];
                sum_r += cos(th);
            }
            for (int mu = 0; mu < 4; ++mu) {
                double Sx, Sy;
                p_u1_staple_tw(lat, U, x, mu, 0, &Sx, &Sy);
                double R = sqrt(Sx * Sx + Sy * Sy);
                double psi = atan2(Sy, Sx);
                double ang = U[x * 4 + mu] + psi;
                double s = R * sin(ang);
                sd_num += R * cos(ang);
                sd_den += s * s;
            }
        }
    } else {
        const o2_t *U = (const o2_t *)U_ptr;
        for (int x = 0; x < lat->V; ++x) {
            for (int mu = 0; mu < 4; ++mu)
            for (int nu = mu + 1; nu < 4; ++nu) {
                int xpm = lat->up[x * 4 + mu], xpn = lat->up[x * 4 + nu];
                o2_t p = o2_mul(o2_mul(U[x * 4 + mu], U[xpm * 4 + nu]),
                                o2_inv(o2_mul(U[x * 4 + nu], U[xpn * 4 + mu])));
                sum_p += o2_re(p);
            }
            for (int mu = 0; mu < 4; ++mu)
            for (int nu = 0; nu < 4; ++nu) {
                if (mu == nu) continue;
                int x1 = lat->up[x * 4 + mu], x2 = lat->up[x1 * 4 + mu];
                int y0 = lat->up[x * 4 + nu], y1 = lat->up[y0 * 4 + mu];
                o2_t bot = o2_mul(o2_mul(U[x * 4 + mu], U[x1 * 4 + mu]), U[x2 * 4 + nu]);
                o2_t top = o2_mul(U[x * 4 + nu], o2_mul(U[y0 * 4 + mu], U[y1 * 4 + mu]));
                sum_r += o2_re(o2_mul(bot, o2_inv(top)));
            }
            for (int mu = 0; mu < 4; ++mu) {
                double S0x, S0y, S1x, S1y;
                p_o2_staple_tw(lat, U, x, mu, 0, &S0x, &S0y, &S1x, &S1y);
                o2_t cur = U[x * 4 + mu];
                double R, ang;
                if (cur.s == 0) {
                    R = sqrt(S0x * S0x + S0y * S0y);
                    ang = cur.th + atan2(S0y, S0x);
                } else {
                    R = sqrt(S1x * S1x + S1y * S1y);
                    ang = cur.th - atan2(S1y, S1x);
                }
                double s = R * sin(ang);
                sd_num += R * cos(ang);
                sd_den += s * s;
            }
        }
    }
    *out_plaq = sum_p / (double)n_plaq;
    *out_rect = sum_r / (double)n_rect;
    *out_sd_num = sd_num / (double)n_links;
    *out_sd_den = sd_den / (double)n_links;
}

/* Perform exact 1-step 79-path 4D sym27 polar blocking: fine (2L)^4 -> coarse L^4 */
static void sym27_block_step(
    int group_id, const plat_t *fine, const void *U_ptr,
    const plat_t *coarse, void *V_ptr,
    double *out_mean_Bnorm, double *out_mean_RePB
) {
    init_sym27_table();
    double sum_bn = 0.0, sum_repb = 0.0;
    int n_clinks = 4 * coarse->V;

    for (int cx = 0; cx < coarse->V; ++cx) {
        int fx0 = 2 * coarse->coords[cx * 4 + 0];
        int fx1 = 2 * coarse->coords[cx * 4 + 1];
        int fx2 = 2 * coarse->coords[cx * 4 + 2];
        int fx3 = 2 * coarse->coords[cx * 4 + 3];
        int fbase = p_idx(fine, fx0, fx1, fx2, fx3);

        for (int mu = 0; mu < 4; ++mu) {
            if (group_id == 0) {
                const su2_t *U = (const su2_t *)U_ptr;
                su2_t B = {0.0, 0.0, 0.0, 0.0};
                su2_t P = su2_mul(U[fbase * 4 + mu], U[fine->up[fbase * 4 + mu] * 4 + mu]);
                for (int pi = 0; pi < 79; ++pi) {
                    const sym27_path_t *path = &g_sym27[mu][pi];
                    int cur = fbase;
                    su2_t prod = {1.0, 0.0, 0.0, 0.0};
                    for (int s = 0; s < path->len; ++s) {
                        int ax = path->ax[s];
                        if (path->sg[s] == 1) {
                            prod = su2_mul(prod, U[cur * 4 + ax]);
                            cur = fine->up[cur * 4 + ax];
                        } else {
                            cur = fine->dn[cur * 4 + ax];
                            prod = su2_mul_dag(prod, U[cur * 4 + ax]);
                        }
                    }
                    B = su2_add(B, su2_scale(prod, path->w));
                }
                double bn = su2_norm(B);
                sum_bn += bn;
                sum_repb += su2_dot(P, B);
                if (bn > 1e-15) ((su2_t *)V_ptr)[cx * 4 + mu] = su2_scale(B, 1.0 / bn);
                else            ((su2_t *)V_ptr)[cx * 4 + mu] = P;
            } else if (group_id == 1) {
                const double *U = (const double *)U_ptr;
                double bx = 0.0, by = 0.0;
                double Pth = U[fbase * 4 + mu] + U[fine->up[fbase * 4 + mu] * 4 + mu];
                for (int pi = 0; pi < 79; ++pi) {
                    const sym27_path_t *path = &g_sym27[mu][pi];
                    int cur = fbase;
                    double th = 0.0;
                    for (int s = 0; s < path->len; ++s) {
                        int ax = path->ax[s];
                        if (path->sg[s] == 1) {
                            th += U[cur * 4 + ax];
                            cur = fine->up[cur * 4 + ax];
                        } else {
                            cur = fine->dn[cur * 4 + ax];
                            th -= U[cur * 4 + ax];
                        }
                    }
                    bx += path->w * cos(th);
                    by += path->w * sin(th);
                }
                double bn = sqrt(bx * bx + by * by);
                sum_bn += bn;
                sum_repb += bx * cos(Pth) + by * sin(Pth);
                ((double *)V_ptr)[cx * 4 + mu] = (bn > 1e-15) ? atan2(by, bx) : wrap_pi(Pth);
            } else {
                const o2_t *U = (const o2_t *)U_ptr;
                /* Exact 2x2 real matrix sum B in R^{2x2}:
                 * R_th = [[c, -s], [s, c]], C*R_th = [[c, -s], [-s, -c]] */
                double b00 = 0.0, b01 = 0.0, b10 = 0.0, b11 = 0.0;
                o2_t P = o2_mul(U[fbase * 4 + mu], U[fine->up[fbase * 4 + mu] * 4 + mu]);
                for (int pi = 0; pi < 79; ++pi) {
                    const sym27_path_t *path = &g_sym27[mu][pi];
                    int cur = fbase;
                    o2_t prod = {0, 0.0};
                    for (int s = 0; s < path->len; ++s) {
                        int ax = path->ax[s];
                        if (path->sg[s] == 1) {
                            prod = o2_mul(prod, U[cur * 4 + ax]);
                            cur = fine->up[cur * 4 + ax];
                        } else {
                            cur = fine->dn[cur * 4 + ax];
                            prod = o2_mul(prod, o2_inv(U[cur * 4 + ax]));
                        }
                    }
                    double c = cos(prod.th), sn = sin(prod.th);
                    if (prod.s == 0) {
                        b00 += path->w * c;  b01 += path->w * (-sn);
                        b10 += path->w * sn; b11 += path->w * c;
                    } else {
                        b00 += path->w * c;     b01 += path->w * (-sn);
                        b10 += path->w * (-sn); b11 += path->w * (-c);
                    }
                }
                /* Best O(2) polar projection argmax_{O in O(2)} (1/2) Tr(O^T B) */
                double r0x = b00 + b11, r0y = b10 - b01;
                double r1x = b00 - b11, r1y = -(b01 + b10);
                double r0 = 0.5 * sqrt(r0x * r0x + r0y * r0y);
                double r1 = 0.5 * sqrt(r1x * r1x + r1y * r1y);
                o2_t Vout;
                double bn;
                if (r0 >= r1) {
                    bn = r0;
                    Vout = (r0 > 1e-15) ? (o2_t){0, atan2(r0y, r0x)} : P;
                } else {
                    bn = r1;
                    Vout = (r1 > 1e-15) ? (o2_t){1, atan2(r1y, r1x)} : P;
                }
                /* (1/2) Tr(P^T B) */
                double cp = cos(P.th), sp = sin(P.th);
                double repb;
                if (P.s == 0) repb = 0.5 * (cp * (b00 + b11) + sp * (b10 - b01));
                else          repb = 0.5 * (cp * (b00 - b11) - sp * (b01 + b10));
                sum_bn += bn;
                sum_repb += repb;
                ((o2_t *)V_ptr)[cx * 4 + mu] = Vout;
            }
        }
    }
    *out_mean_Bnorm = sum_bn / (double)n_clinks;
    *out_mean_RePB  = sum_repb / (double)n_clinks;
}

/*
 * EXPORTED PART B: Run 1-step sym27 RG blocking on L_fine^4 -> (L_fine/2)^4
 * (or bare L_fine^4 measurement if do_block == 0!).
 * Writes 16 summary doubles into out_stats:
 *   [0,1]: fine <Re U_p> +- err
 *   [2,3]: fine b_SD     +- err  (exact check: must equal beta on bare measure!)
 *   [4,5]: blocked <Re V_p>    +- err
 *   [6,7]: blocked <Re V_{2x1}> +- err
 *   [8,9]: blocked b_eff^SD    +- err
 *   [10,11]: <|B_{e'}|>        +- err
 *   [12,13]: <Re(P^{-1} B)>    +- err
 *   [14,15]: fine <Re U_{2x1}> +- err
 */
void run_sym27_rg_flow(
    int group_id, int L_fine, double beta, int do_block,
    int n_therm, int n_meas, int n_skip, int n_or, int n_blocks,
    uint64_t seed, double *out_stats
) {
    plat_t fine, coarse;
    plat_init(&fine, L_fine, L_fine, L_fine, L_fine);
    /* If do_block == 2, use cold start (U = I) + block; if do_block == 1, hot start + block */
    int cold = (do_block == 2) ? 1 : 0;
    int block_flag = (do_block > 0) ? 1 : 0;
    if (block_flag) plat_init(&coarse, L_fine / 2, L_fine / 2, L_fine / 2, L_fine / 2);
    rng_t rng;
    rng_seed(&rng, seed);

    void *U = NULL, *V = NULL;
    if (group_id == 0) {
        U = malloc((size_t)fine.V * 4 * sizeof(su2_t));
        for (int i = 0; i < fine.V * 4; ++i)
            ((su2_t *)U)[i] = cold ? (su2_t){1.0, 0.0, 0.0, 0.0} : su2_sample_hb(&rng, 0.0);
        if (block_flag) V = malloc((size_t)coarse.V * 4 * sizeof(su2_t));
    } else if (group_id == 1) {
        U = malloc((size_t)fine.V * 4 * sizeof(double));
        for (int i = 0; i < fine.V * 4; ++i)
            ((double *)U)[i] = cold ? 0.0 : (2.0 * rng_u01(&rng) - 1.0) * M_PI;
        if (block_flag) V = malloc((size_t)coarse.V * 4 * sizeof(double));
    } else {
        U = malloc((size_t)fine.V * 4 * sizeof(o2_t));
        for (int i = 0; i < fine.V * 4; ++i)
            ((o2_t *)U)[i] = cold ? (o2_t){0, 0.0}
                                  : (o2_t){(int)(rng_u64(&rng) & 1), (2.0 * rng_u01(&rng) - 1.0) * M_PI};
        if (block_flag) V = malloc((size_t)coarse.V * 4 * sizeof(o2_t));
    }

    for (int s = 0; s < n_therm; ++s) {
        if (group_id == 0) {
            p_su2_sweep_hb(&fine, (su2_t *)U, beta, 0, &rng);
            for (int k = 0; k < n_or; ++k) p_su2_sweep_or(&fine, (su2_t *)U, 0);
        } else if (group_id == 1) {
            p_u1_sweep_hb(&fine, (double *)U, beta, 0, &rng);
            for (int k = 0; k < n_or; ++k) p_u1_sweep_or(&fine, (double *)U, 0);
        } else {
            p_o2_sweep_hb(&fine, (o2_t *)U, beta, 0, &rng);
            for (int k = 0; k < n_or; ++k) p_o2_sweep_or(&fine, (o2_t *)U, 0);
        }
    }

    /* Block averages for jackknife (10 raw channels: fp, fr, fn, fd, bp, br, bn, bd, Bnorm, RePB) */
    double *blk = (double *)calloc((size_t)n_blocks * 10, sizeof(double));
    int bs = n_meas / n_blocks;
    if (bs < 1) bs = 1;
    int total_m = bs * n_blocks;

    for (int m = 0; m < total_m; ++m) {
        for (int sk = 0; sk < n_skip; ++sk) {
            if (group_id == 0) {
                p_su2_sweep_hb(&fine, (su2_t *)U, beta, 0, &rng);
                for (int k = 0; k < n_or; ++k) p_su2_sweep_or(&fine, (su2_t *)U, 0);
            } else if (group_id == 1) {
                p_u1_sweep_hb(&fine, (double *)U, beta, 0, &rng);
                for (int k = 0; k < n_or; ++k) p_u1_sweep_or(&fine, (double *)U, 0);
            } else {
                p_o2_sweep_hb(&fine, (o2_t *)U, beta, 0, &rng);
                for (int k = 0; k < n_or; ++k) p_o2_sweep_or(&fine, (o2_t *)U, 0);
            }
        }
        int b = m / bs;
        double fp, fr, fn, fd;
        measure_periodic_obs(group_id, &fine, U, &fp, &fr, &fn, &fd);
        blk[b * 10 + 0] += fp;
        blk[b * 10 + 1] += fr;
        blk[b * 10 + 2] += fn;
        blk[b * 10 + 3] += fd;
        if (do_block) {
            double bp, br, bn_sd, bd_sd, Bnorm, RePB;
            sym27_block_step(group_id, &fine, U, &coarse, V, &Bnorm, &RePB);
            measure_periodic_obs(group_id, &coarse, V, &bp, &br, &bn_sd, &bd_sd);
            blk[b * 10 + 4] += bp;
            blk[b * 10 + 5] += br;
            blk[b * 10 + 6] += bn_sd;
            blk[b * 10 + 7] += bd_sd;
            blk[b * 10 + 8] += Bnorm;
            blk[b * 10 + 9] += RePB;
        }
    }
    for (int b = 0; b < n_blocks; ++b)
        for (int c = 0; c < 10; ++c)
            blk[b * 10 + c] /= (double)bs;

    double mean[10] = {0};
    for (int b = 0; b < n_blocks; ++b)
        for (int c = 0; c < 10; ++c) mean[c] += blk[b * 10 + c];
    for (int c = 0; c < 10; ++c) mean[c] /= (double)n_blocks;

    double jk = (double)(n_blocks - 1) / (double)n_blocks;
    double inv_nb1 = 1.0 / (double)(n_blocks - 1);

    /* Direct channels & jackknife ratio channels */
    double est[8];
    est[0] = mean[0];
    est[1] = (mean[3] > 1e-15) ? (mean[2] / mean[3]) : 0.0;
    est[2] = mean[4];
    est[3] = mean[5];
    est[4] = (mean[7] > 1e-15) ? (mean[6] / mean[7]) : 0.0;
    est[5] = mean[8];
    est[6] = mean[9];
    est[7] = mean[1];

    double var[8] = {0};
    for (int b = 0; b < n_blocks; ++b) {
        double jm[10];
        for (int c = 0; c < 10; ++c) jm[c] = (mean[c] * n_blocks - blk[b * 10 + c]) * inv_nb1;
        double je[8];
        je[0] = jm[0];
        je[1] = (jm[3] > 1e-15) ? (jm[2] / jm[3]) : 0.0;
        je[2] = jm[4];
        je[3] = jm[5];
        je[4] = (jm[7] > 1e-15) ? (jm[6] / jm[7]) : 0.0;
        je[5] = jm[8];
        je[6] = jm[9];
        je[7] = jm[1];
        for (int k = 0; k < 8; ++k) var[k] += (je[k] - est[k]) * (je[k] - est[k]);
    }
    for (int k = 0; k < 8; ++k) {
        out_stats[2 * k + 0] = est[k];
        out_stats[2 * k + 1] = sqrt(var[k] * jk);
    }

    free(blk);
    free(U);
    if (do_block) { free(V); plat_free(&coarse); }
    plat_free(&fine);
}

/* ==========================================================================
 * 6. EXPERIMENT 2C: 't Hooft Z_2-Twist Energy Difference on L^4
 *    Measures <S_W> (total action = sum_p eta_p Re U_p) for twist=0 or twist=1.
 *    Writes 4 doubles: [0] <S_W>, [1] err(<S_W>), [2] <Re U_p>, [3] err(<Re U_p>)
 * ========================================================================== */
void run_thooft_twist_energy(
    int group_id, int L, double beta, int twist,
    int n_therm, int n_meas, int n_skip, int n_or, int n_blocks,
    uint64_t seed, double *out_stats
) {
    plat_t lat;
    plat_init(&lat, L, L, L, L);
    rng_t rng;
    rng_seed(&rng, seed);

    /* Note: twist == 2 -> cold start with twist=0; twist == 3 -> uniform pi-flux cold start with twist=1 */
    int cold = (twist >= 2) ? 1 : 0;
    int tw = twist & 1;

    void *U = NULL;
    if (group_id == 0) {
        U = malloc((size_t)lat.V * 4 * sizeof(su2_t));
        for (int i = 0; i < lat.V * 4; ++i) ((su2_t *)U)[i] = cold ? (su2_t){1.0, 0.0, 0.0, 0.0} : su2_sample_hb(&rng, 0.0);
    } else if (group_id == 1) {
        U = malloc((size_t)lat.V * 4 * sizeof(double));
        for (int i = 0; i < lat.V * 4; ++i) ((double *)U)[i] = cold ? 0.0 : (2.0 * rng_u01(&rng) - 1.0) * M_PI;
    } else {
        U = malloc((size_t)lat.V * 4 * sizeof(o2_t));
        for (int i = 0; i < lat.V * 4; ++i)
            ((o2_t *)U)[i] = cold ? (o2_t){0, 0.0}
                                  : (o2_t){(int)(rng_u64(&rng) & 1), (2.0 * rng_u01(&rng) - 1.0) * M_PI};
    }

    /* Exact uniform pi-flux classical minimum for twisted (0,1) plane at (x0,x1)=(0,0):
     * Shift coordinates y0 = (x0 + L - 1) % L, y1 = (x1 + L - 1) % L so twist sits at (y0,y1)=(L-1,L-1).
     * Set theta_1(x) = (pi / L^2) * y0, and theta_0(x) = -(pi / L) * y1 when y0 == L-1 (i.e. x0 == 0)!
     * Then EVERY (0,1)-plaquette has eta_p * cos(theta_p) = +cos(pi / L^2) identically! */
    if (cold && tw) {
        double invL = M_PI / (double)L;
        double invL2 = M_PI / ((double)L * (double)L);
        for (int x = 0; x < lat.V; ++x) {
            int x0 = lat.coords[x * 4 + 0];
            int x1 = lat.coords[x * 4 + 1];
            int y0 = (x0 + L - 1) % L;
            int y1 = (x1 + L - 1) % L;
            double th0 = (y0 == L - 1) ? (-invL * (double)y1) : 0.0;
            double th1 = invL2 * (double)y0;
            if (group_id == 0) {
                ((su2_t *)U)[x * 4 + 0] = (su2_t){cos(th0), 0.0, 0.0, sin(th0)};
                ((su2_t *)U)[x * 4 + 1] = (su2_t){cos(th1), 0.0, 0.0, sin(th1)};
            } else if (group_id == 1) {
                ((double *)U)[x * 4 + 0] = wrap_pi(th0);
                ((double *)U)[x * 4 + 1] = wrap_pi(th1);
            } else {
                ((o2_t *)U)[x * 4 + 0] = (o2_t){0, wrap_pi(th0)};
                ((o2_t *)U)[x * 4 + 1] = (o2_t){0, wrap_pi(th1)};
            }
        }
    }

    for (int s = 0; s < n_therm; ++s) {
        if (group_id == 0) {
            p_su2_sweep_hb(&lat, (su2_t *)U, beta, tw, &rng);
            for (int k = 0; k < n_or; ++k) p_su2_sweep_or(&lat, (su2_t *)U, tw);
        } else if (group_id == 1) {
            p_u1_sweep_hb(&lat, (double *)U, beta, tw, &rng);
            for (int k = 0; k < n_or; ++k) p_u1_sweep_or(&lat, (double *)U, tw);
        } else {
            p_o2_sweep_hb(&lat, (o2_t *)U, beta, tw, &rng);
            for (int k = 0; k < n_or; ++k) p_o2_sweep_or(&lat, (o2_t *)U, tw);
        }
    }

    double *bS = (double *)calloc((size_t)n_blocks, sizeof(double));
    int bs = n_meas / n_blocks;
    if (bs < 1) bs = 1;
    int total_m = bs * n_blocks;

    for (int m = 0; m < total_m; ++m) {
        for (int sk = 0; sk < n_skip; ++sk) {
            if (group_id == 0) {
                p_su2_sweep_hb(&lat, (su2_t *)U, beta, tw, &rng);
                for (int k = 0; k < n_or; ++k) p_su2_sweep_or(&lat, (su2_t *)U, tw);
            } else if (group_id == 1) {
                p_u1_sweep_hb(&lat, (double *)U, beta, tw, &rng);
                for (int k = 0; k < n_or; ++k) p_u1_sweep_or(&lat, (double *)U, tw);
            } else {
                p_o2_sweep_hb(&lat, (o2_t *)U, beta, tw, &rng);
                for (int k = 0; k < n_or; ++k) p_o2_sweep_or(&lat, (o2_t *)U, tw);
            }
        }
        double S = 0.0;
        if (group_id == 0) {
            const su2_t *Us = (const su2_t *)U;
            for (int x = 0; x < lat.V; ++x)
            for (int mu = 0; mu < 4; ++mu)
            for (int nu = mu + 1; nu < 4; ++nu) {
                int xpm = lat.up[x * 4 + mu], xpn = lat.up[x * 4 + nu];
                su2_t a = su2_mul(Us[x * 4 + mu], Us[xpm * 4 + nu]);
                su2_t b = su2_mul(Us[x * 4 + nu], Us[xpn * 4 + mu]);
                S += plaq_eta(&lat, x, mu, nu, tw) * su2_dot(a, b);
            }
        } else if (group_id == 1) {
            const double *Uu = (const double *)U;
            for (int x = 0; x < lat.V; ++x)
            for (int mu = 0; mu < 4; ++mu)
            for (int nu = mu + 1; nu < 4; ++nu) {
                int xpm = lat.up[x * 4 + mu], xpn = lat.up[x * 4 + nu];
                double th = Uu[x * 4 + mu] + Uu[xpm * 4 + nu] - Uu[xpn * 4 + mu] - Uu[x * 4 + nu];
                S += plaq_eta(&lat, x, mu, nu, tw) * cos(th);
            }
        } else {
            const o2_t *Uo = (const o2_t *)U;
            for (int x = 0; x < lat.V; ++x)
            for (int mu = 0; mu < 4; ++mu)
            for (int nu = mu + 1; nu < 4; ++nu) {
                int xpm = lat.up[x * 4 + mu], xpn = lat.up[x * 4 + nu];
                o2_t p = o2_mul(o2_mul(Uo[x * 4 + mu], Uo[xpm * 4 + nu]),
                                o2_inv(o2_mul(Uo[x * 4 + nu], Uo[xpn * 4 + mu])));
                S += plaq_eta(&lat, x, mu, nu, tw) * o2_re(p);
            }
        }
        bS[m / bs] += S;
    }

    double mean = 0.0;
    for (int b = 0; b < n_blocks; ++b) {
        bS[b] /= (double)bs;
        mean += bS[b];
    }
    mean /= (double)n_blocks;
    double var = 0.0;
    for (int b = 0; b < n_blocks; ++b) {
        double d = bS[b] - mean;
        var += d * d;
    }
    double err = sqrt(var / ((double)n_blocks * (double)(n_blocks - 1)));
    double inv_np = 1.0 / (6.0 * (double)lat.V);
    out_stats[0] = mean;
    out_stats[1] = err;
    out_stats[2] = mean * inv_np;
    out_stats[3] = err * inv_np;

    free(bS);
    free(U);
    plat_free(&lat);
}
