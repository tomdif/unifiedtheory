/*
 * Wave 11 Joint OpenAI x Swarm 4D Monte Carlo Laboratory Kernel
 * Strictly inside route_f_formal_comp/ — 4D SU(2) vs. 4D U(1) vs. 4D O(2)
 *
 * Implements exact heat-bath + over-relaxation + exact 8-color random heat-bath
 * for TWO flagship OpenAI continuum mass-gap observables:
 *
 *   (A) WILSON_RESPONSE_WINDOW.md & WILSON_HEAT_RESPONSE.md on periodic (m, 2m, 2m, 2m):
 *         - M_i = T_i + 0.5 * (S_i + S_{(i+1) mod m}), Re(U_p) = (1/2) Tr(U_p)
 *         - C_m(tau) = Cov(M_0, M_tau), W_m(beta) = m * sqrt(C_m(m/2))
 *         - Exact 8-color random-color heat-bath autocorrelation A_m(t) = Cov(M_0(X_0), M_0(X_t))
 *           and opposite-cut locality check Cov(M_0(X_0), M_{m/2}(X_t)) = C_m for t <= m/2 - 2!
 *
 *   (B) WILSON_BUFFER_GAP.md & WILSON_SLAB_TRUNCATION.md on open box (3d, L, L, L):
 *         - Free links: all links with at least one endpoint strictly interior
 *         - Pinned exterior: flat (I), maximally frustrated U^* (Wave 10 Thm W10-1D),
 *           or typical equilibrium exterior cut out of a larger periodic torus (3d+4, L+4, L+4, L+4)
 *         - Records 11 rich interior-gauge-invariant features on cut X (x0 = d) and cut Y (x0 = 2d)
 *           for zero-overfit split-sample canonical correlation analysis (CCA) in Python.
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

/* Exact Theorem W10-1D Z_2 sign field U^*_nu(x) in {+1, -1} (zero staple field everywhere!) */
static inline int ustar_sign(int x0, int x1, int x2, int x3, int nu) {
    int c[4] = {x0, x1, x2, x3};
    long long phi = 0;
    for (int mu = 0; mu < nu; ++mu) {
        long long xm = c[mu];
        phi += (xm * (xm - 1)) / 2 + xm * (long long)c[nu];
    }
    return ((phi & 1LL) == 0LL) ? 1 : -1;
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
static inline double su2_norm(su2_t u) {
    return sqrt(u.a0 * u.a0 + u.a1 * u.a1 + u.a2 * u.a2 + u.a3 * u.a3);
}

/* Exact Kennedy-Pendleton / Creutz SU(2) heat-bath: p(X) propto exp(alpha * Re(X)) dHaar(X) */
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
 * 3. Periodic 4D Lattice Infrastructure (for Part A & Equilibrium Exteriors)
 * ========================================================================== */
typedef struct {
    int L[4];
    int V;
    int *up;
    int *dn;
    int *par;
    int *t_of;
} plat_t;

static void plat_init(plat_t *lat, int L0, int L1, int L2, int L3) {
    lat->L[0] = L0; lat->L[1] = L1; lat->L[2] = L2; lat->L[3] = L3;
    lat->V = L0 * L1 * L2 * L3;
    lat->up = (int *)malloc((size_t)lat->V * 4 * sizeof(int));
    lat->dn = (int *)malloc((size_t)lat->V * 4 * sizeof(int));
    lat->par = (int *)malloc((size_t)lat->V * sizeof(int));
    lat->t_of = (int *)malloc((size_t)lat->V * sizeof(int));
    for (int x0 = 0; x0 < L0; ++x0)
    for (int x1 = 0; x1 < L1; ++x1)
    for (int x2 = 0; x2 < L2; ++x2)
    for (int x3 = 0; x3 < L3; ++x3) {
        int idx = ((x0 * L1 + x1) * L2 + x2) * L3 + x3;
        lat->par[idx] = (x0 + x1 + x2 + x3) & 1;
        lat->t_of[idx] = x0;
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
    free(lat->up); free(lat->dn); free(lat->par); free(lat->t_of);
}

/* --- SU(2) Periodic Single-Color HB, Full HB, Full OR --- */
static inline su2_t p_su2_staple(const plat_t *lat, const su2_t *U, int x, int mu) {
    su2_t V = {0.0, 0.0, 0.0, 0.0};
    int x_pmu = lat->up[x * 4 + mu];
    for (int nu = 0; nu < 4; ++nu) {
        if (nu == mu) continue;
        int x_pnu = lat->up[x * 4 + nu];
        int x_mnu = lat->dn[x * 4 + nu];
        int x_pmu_mnu = lat->dn[x_pmu * 4 + nu];
        su2_t fwd = su2_mul_dag(su2_mul_dag(U[x_pmu * 4 + nu], U[x_pnu * 4 + mu]), U[x * 4 + nu]);
        su2_t bwd = su2_dag_mul(su2_mul(U[x_mnu * 4 + mu], U[x_pmu_mnu * 4 + nu]), U[x_mnu * 4 + nu]);
        V = su2_add(V, su2_add(fwd, bwd));
    }
    return V;
}

static void p_su2_update_color_hb(const plat_t *lat, su2_t *U, double beta, int mu, int par, rng_t *rng) {
    for (int x = 0; x < lat->V; ++x) {
        if (lat->par[x] != par) continue;
        su2_t V = p_su2_staple(lat, U, x, mu);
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

static void p_su2_sweep_hb(const plat_t *lat, su2_t *U, double beta, rng_t *rng) {
    for (int p = 0; p < 2; ++p)
        for (int mu = 0; mu < 4; ++mu)
            p_su2_update_color_hb(lat, U, beta, mu, p, rng);
}

static void p_su2_sweep_or(const plat_t *lat, su2_t *U) {
    for (int p = 0; p < 2; ++p)
    for (int mu = 0; mu < 4; ++mu)
    for (int x = 0; x < lat->V; ++x) {
        if (lat->par[x] != p) continue;
        su2_t V = p_su2_staple(lat, U, x, mu);
        double norm = su2_norm(V);
        if (norm < 1e-15) continue;
        double invn = 1.0 / norm;
        su2_t Vbar = {V.a0 * invn, V.a1 * invn, V.a2 * invn, V.a3 * invn};
        su2_t Un = su2_dag_mul(su2_mul(Vbar, U[x * 4 + mu]), su2_dag(Vbar));
        double un = 1.0 / su2_norm(Un);
        U[x * 4 + mu] = (su2_t){Un.a0 * un, Un.a1 * un, Un.a2 * un, Un.a3 * un};
    }
}

/* --- U(1) Periodic Single-Color HB, Full HB, Full OR --- */
static inline void p_u1_staple(const plat_t *lat, const double *U, int x, int mu, double *Sx, double *Sy) {
    double cx = 0.0, sy = 0.0;
    int x_pmu = lat->up[x * 4 + mu];
    for (int nu = 0; nu < 4; ++nu) {
        if (nu == mu) continue;
        int x_pnu = lat->up[x * 4 + nu];
        int x_mnu = lat->dn[x * 4 + nu];
        int x_pmu_mnu = lat->dn[x_pmu * 4 + nu];
        double af = U[x_pmu * 4 + nu] - U[x_pnu * 4 + mu] - U[x * 4 + nu];
        double ab = -U[x_pmu_mnu * 4 + nu] - U[x_mnu * 4 + mu] + U[x_mnu * 4 + nu];
        cx += cos(af) + cos(ab);
        sy += sin(af) + sin(ab);
    }
    *Sx = cx; *Sy = sy;
}

static void p_u1_update_color_hb(const plat_t *lat, double *U, double beta, int mu, int par, rng_t *rng) {
    for (int x = 0; x < lat->V; ++x) {
        if (lat->par[x] != par) continue;
        double Sx, Sy;
        p_u1_staple(lat, U, x, mu, &Sx, &Sy);
        double R = sqrt(Sx * Sx + Sy * Sy);
        double psi = atan2(Sy, Sx);
        double d = sample_vonmises(rng, beta * R);
        U[x * 4 + mu] = wrap_pi(d - psi);
    }
}

static void p_u1_sweep_hb(const plat_t *lat, double *U, double beta, rng_t *rng) {
    for (int p = 0; p < 2; ++p)
        for (int mu = 0; mu < 4; ++mu)
            p_u1_update_color_hb(lat, U, beta, mu, p, rng);
}

static void p_u1_sweep_or(const plat_t *lat, double *U) {
    for (int p = 0; p < 2; ++p)
    for (int mu = 0; mu < 4; ++mu)
    for (int x = 0; x < lat->V; ++x) {
        if (lat->par[x] != p) continue;
        double Sx, Sy;
        p_u1_staple(lat, U, x, mu, &Sx, &Sy);
        double R = sqrt(Sx * Sx + Sy * Sy);
        if (R < 1e-15) continue;
        double psi = atan2(Sy, Sx);
        U[x * 4 + mu] = wrap_pi(-2.0 * psi - U[x * 4 + mu]);
    }
}

/* --- O(2) Periodic Single-Color HB, Full HB, Full OR --- */
static inline void p_o2_staple(
    const plat_t *lat, const o2_t *U, int x, int mu,
    double *S0x, double *S0y, double *S1x, double *S1y
) {
    double c0 = 0.0, s0 = 0.0, c1 = 0.0, s1 = 0.0;
    int x_pmu = lat->up[x * 4 + mu];
    for (int nu = 0; nu < 4; ++nu) {
        if (nu == mu) continue;
        int x_pnu = lat->up[x * 4 + nu];
        int x_mnu = lat->dn[x * 4 + nu];
        int x_pmu_mnu = lat->dn[x_pmu * 4 + nu];
        o2_t vf = o2_mul(o2_mul(U[x_pmu * 4 + nu], o2_inv(U[x_pnu * 4 + mu])), o2_inv(U[x * 4 + nu]));
        if (vf.s == 0) { c0 += cos(vf.th); s0 += sin(vf.th); }
        else           { c1 += cos(vf.th); s1 += sin(vf.th); }
        o2_t vb = o2_mul(o2_mul(o2_inv(U[x_pmu_mnu * 4 + nu]), o2_inv(U[x_mnu * 4 + mu])), U[x_mnu * 4 + nu]);
        if (vb.s == 0) { c0 += cos(vb.th); s0 += sin(vb.th); }
        else           { c1 += cos(vb.th); s1 += sin(vb.th); }
    }
    *S0x = c0; *S0y = s0; *S1x = c1; *S1y = s1;
}

static void p_o2_update_color_hb(const plat_t *lat, o2_t *U, double beta, int mu, int par, rng_t *rng) {
    for (int x = 0; x < lat->V; ++x) {
        if (lat->par[x] != par) continue;
        double S0x, S0y, S1x, S1y;
        p_o2_staple(lat, U, x, mu, &S0x, &S0y, &S1x, &S1y);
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

static void p_o2_sweep_hb(const plat_t *lat, o2_t *U, double beta, rng_t *rng) {
    for (int p = 0; p < 2; ++p)
        for (int mu = 0; mu < 4; ++mu)
            p_o2_update_color_hb(lat, U, beta, mu, p, rng);
}

static void p_o2_sweep_or(const plat_t *lat, o2_t *U) {
    for (int p = 0; p < 2; ++p)
    for (int mu = 0; mu < 4; ++mu)
    for (int x = 0; x < lat->V; ++x) {
        if (lat->par[x] != p) continue;
        double S0x, S0y, S1x, S1y;
        p_o2_staple(lat, U, x, mu, &S0x, &S0y, &S1x, &S1y);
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

/* Compute exact OpenAI step scores M_i = T_i + 0.5*(S_i + S_{(i+1) mod m}) */
static void compute_M_slices(
    int group_id, const plat_t *lat, const void *U_ptr, double *M, double *T_buf, double *S_buf
) {
    int m = lat->L[0];
    for (int i = 0; i < m; ++i) { T_buf[i] = 0.0; S_buf[i] = 0.0; }
    if (group_id == 0) {
        const su2_t *U = (const su2_t *)U_ptr;
        for (int x = 0; x < lat->V; ++x) {
            int t = lat->t_of[x];
            int xp0 = lat->up[x * 4 + 0];
            double tsum = 0.0, ssum = 0.0;
            for (int k = 1; k < 4; ++k) {
                int xpk = lat->up[x * 4 + k];
                su2_t a = su2_mul(U[x * 4 + 0], U[xp0 * 4 + k]);
                su2_t b = su2_mul(U[x * 4 + k], U[xpk * 4 + 0]);
                tsum += a.a0 * b.a0 + a.a1 * b.a1 + a.a2 * b.a2 + a.a3 * b.a3;
            }
            for (int j = 1; j < 4; ++j) {
                int xpj = lat->up[x * 4 + j];
                for (int k = j + 1; k < 4; ++k) {
                    int xpk = lat->up[x * 4 + k];
                    su2_t a = su2_mul(U[x * 4 + j], U[xpj * 4 + k]);
                    su2_t b = su2_mul(U[x * 4 + k], U[xpk * 4 + j]);
                    ssum += a.a0 * b.a0 + a.a1 * b.a1 + a.a2 * b.a2 + a.a3 * b.a3;
                }
            }
            T_buf[t] += tsum;
            S_buf[t] += ssum;
        }
    } else if (group_id == 1) {
        const double *U = (const double *)U_ptr;
        for (int x = 0; x < lat->V; ++x) {
            int t = lat->t_of[x];
            int xp0 = lat->up[x * 4 + 0];
            double tsum = 0.0, ssum = 0.0;
            for (int k = 1; k < 4; ++k) {
                int xpk = lat->up[x * 4 + k];
                double th = U[x * 4 + 0] + U[xp0 * 4 + k] - U[xpk * 4 + 0] - U[x * 4 + k];
                tsum += cos(th);
            }
            for (int j = 1; j < 4; ++j) {
                int xpj = lat->up[x * 4 + j];
                for (int k = j + 1; k < 4; ++k) {
                    int xpk = lat->up[x * 4 + k];
                    double th = U[x * 4 + j] + U[xpj * 4 + k] - U[xpk * 4 + j] - U[x * 4 + k];
                    ssum += cos(th);
                }
            }
            T_buf[t] += tsum;
            S_buf[t] += ssum;
        }
    } else {
        const o2_t *U = (const o2_t *)U_ptr;
        for (int x = 0; x < lat->V; ++x) {
            int t = lat->t_of[x];
            int xp0 = lat->up[x * 4 + 0];
            double tsum = 0.0, ssum = 0.0;
            for (int k = 1; k < 4; ++k) {
                int xpk = lat->up[x * 4 + k];
                o2_t a = o2_mul(U[x * 4 + 0], U[xp0 * 4 + k]);
                o2_t b = o2_mul(U[x * 4 + k], U[xpk * 4 + 0]);
                o2_t p = o2_mul(a, o2_inv(b));
                tsum += o2_re(p);
            }
            for (int j = 1; j < 4; ++j) {
                int xpj = lat->up[x * 4 + j];
                for (int k = j + 1; k < 4; ++k) {
                    int xpk = lat->up[x * 4 + k];
                    o2_t a = o2_mul(U[x * 4 + j], U[xpj * 4 + k]);
                    o2_t b = o2_mul(U[x * 4 + k], U[xpk * 4 + j]);
                    o2_t p = o2_mul(a, o2_inv(b));
                    ssum += o2_re(p);
                }
            }
            T_buf[t] += tsum;
            S_buf[t] += ssum;
        }
    }
    for (int i = 0; i < m; ++i) {
        M[i] = T_buf[i] + 0.5 * (S_buf[i] + S_buf[(i + 1) % m]);
    }
}

/* ==========================================================================
 * 4. EXPORTED PART A: Response Window W_m(beta) & 8-Color Autocorrelation A_m(t)
 *
 * out_summary (length 20):
 *   [0,1]   <W_p> +- err
 *   [2,3]   chi_P +- err
 *   [4,5]   C_m(0) = A_m(0) +- err
 *   [6,7]   C_m(m/2) +- err
 *   [8,9]   W_m = m*sqrt(max(0, C_m(m/2))) +- jk_err
 *   [10]    W_m_lo = m*sqrt(max(0, C_m - err))
 *   [11]    W_m_hi = m*sqrt(max(0, C_m + err))
 *   [12,13] C_m(1) +- err
 *   [14,15] C_m(2) +- err (or C_m(m/2) if m==4)
 *   [16,17] mean(M_0) +- err
 *   [18,19] Var(mean_i M_i) +- err
 *
 * out_lags (length 4 * (max_lag + 1), if do_8color != 0):
 *   For t = 0..max_lag:
 *     out_lags[4*t + 0] = A_m(t)
 *     out_lags[4*t + 1] = err(A_m(t))
 *     out_lags[4*t + 2] = opp_lag(t) = Cov(M_0(X_0), M_{m/2}(X_t))
 *     out_lags[4*t + 3] = err(opp_lag(t))
 * ========================================================================== */
void run_response_window(
    int group_id, int m, double beta,
    int n_therm, int n_meas, int n_blocks, int n_or,
    int do_8color, int n_8c_starts, int max_lag,
    uint64_t seed, double *out_summary, double *out_lags
) {
    plat_t lat;
    plat_init(&lat, m, 2 * m, 2 * m, 2 * m);
    rng_t rng;
    rng_seed(&rng, seed);

    void *U = NULL;
    if (group_id == 0) {
        su2_t *u = (su2_t *)malloc((size_t)lat.V * 4 * sizeof(su2_t));
        for (int i = 0; i < lat.V * 4; ++i) u[i] = su2_sample_hb(&rng, 0.0);
        U = u;
    } else if (group_id == 1) {
        double *u = (double *)malloc((size_t)lat.V * 4 * sizeof(double));
        for (int i = 0; i < lat.V * 4; ++i) u[i] = (2.0 * rng_u01(&rng) - 1.0) * M_PI;
        U = u;
    } else {
        o2_t *u = (o2_t *)malloc((size_t)lat.V * 4 * sizeof(o2_t));
        for (int i = 0; i < lat.V * 4; ++i) u[i] = (o2_t){(int)(rng_u64(&rng) & 1), (2.0 * rng_u01(&rng) - 1.0) * M_PI};
        U = u;
    }

    for (int s = 0; s < n_therm; ++s) {
        if (group_id == 0) {
            p_su2_sweep_hb(&lat, (su2_t *)U, beta, &rng);
            for (int k = 0; k < n_or; ++k) p_su2_sweep_or(&lat, (su2_t *)U);
        } else if (group_id == 1) {
            p_u1_sweep_hb(&lat, (double *)U, beta, &rng);
            for (int k = 0; k < n_or; ++k) p_u1_sweep_or(&lat, (double *)U);
        } else {
            p_o2_sweep_hb(&lat, (o2_t *)U, beta, &rng);
            for (int k = 0; k < n_or; ++k) p_o2_sweep_or(&lat, (o2_t *)U);
        }
    }

    int half = m / 2;
    int n_tau = half + 1;
    int bs = n_meas / n_blocks;
    if (bs < 1) bs = 1;

    double *M = (double *)malloc((size_t)m * sizeof(double));
    double *T_buf = (double *)malloc((size_t)m * sizeof(double));
    double *S_buf = (double *)malloc((size_t)m * sizeof(double));

    double *ba = (double *)calloc((size_t)n_blocks, sizeof(double));
    double *ba2 = (double *)calloc((size_t)n_blocks, sizeof(double));
    double *bp = (double *)calloc((size_t)n_blocks * (size_t)n_tau, sizeof(double));

    for (int b = 0; b < n_blocks; ++b) {
        for (int s = 0; s < bs; ++s) {
            if (group_id == 0) {
                p_su2_sweep_hb(&lat, (su2_t *)U, beta, &rng);
                for (int k = 0; k < n_or; ++k) p_su2_sweep_or(&lat, (su2_t *)U);
            } else if (group_id == 1) {
                p_u1_sweep_hb(&lat, (double *)U, beta, &rng);
                for (int k = 0; k < n_or; ++k) p_u1_sweep_or(&lat, (double *)U);
            } else {
                p_o2_sweep_hb(&lat, (o2_t *)U, beta, &rng);
                for (int k = 0; k < n_or; ++k) p_o2_sweep_or(&lat, (o2_t *)U);
            }
            compute_M_slices(group_id, &lat, U, M, T_buf, S_buf);
            double a = 0.0;
            for (int i = 0; i < m; ++i) a += M[i];
            a /= (double)m;
            ba[b] += a;
            ba2[b] += a * a;
            for (int tau = 0; tau <= half; ++tau) {
                double pr = 0.0;
                for (int i = 0; i < m; ++i) pr += M[i] * M[(i + tau) % m];
                bp[b * n_tau + tau] += pr / (double)m;
            }
        }
        ba[b] /= (double)bs;
        ba2[b] /= (double)bs;
        for (int tau = 0; tau <= half; ++tau) bp[b * n_tau + tau] /= (double)bs;
    }

    double ma = 0.0, ma2 = 0.0;
    double *mp = (double *)calloc((size_t)n_tau, sizeof(double));
    for (int b = 0; b < n_blocks; ++b) {
        ma += ba[b]; ma2 += ba2[b];
        for (int tau = 0; tau <= half; ++tau) mp[tau] += bp[b * n_tau + tau];
    }
    ma /= (double)n_blocks; ma2 /= (double)n_blocks;
    for (int tau = 0; tau <= half; ++tau) mp[tau] /= (double)n_blocks;

    double plaq_per_step = 6.0 * (double)(2 * m) * (double)(2 * m) * (double)(2 * m);
    double wp_mean = ma / plaq_per_step;
    double var_a = ma2 - ma * ma;
    double chi_p = ((double)m * var_a) / plaq_per_step;
    double c0 = mp[0] - ma * ma;
    double c1 = mp[1] - ma * ma;
    double c2 = mp[(half >= 2) ? 2 : half] - ma * ma;
    double ch = mp[half] - ma * ma;
    double wm = (double)m * sqrt(fmax(0.0, ch));

    double v_ma = 0.0, v_vara = 0.0, v_c0 = 0.0, v_c1 = 0.0, v_c2 = 0.0, v_ch = 0.0, v_wm = 0.0;
    double inv_nb1 = 1.0 / (double)(n_blocks - 1);
    for (int b = 0; b < n_blocks; ++b) {
        double ja = (ma * n_blocks - ba[b]) * inv_nb1;
        double ja2 = (ma2 * n_blocks - ba2[b]) * inv_nb1;
        double jvara = ja2 - ja * ja;
        double jc0 = (mp[0] * n_blocks - bp[b * n_tau + 0]) * inv_nb1 - ja * ja;
        double jc1 = (mp[1] * n_blocks - bp[b * n_tau + 1]) * inv_nb1 - ja * ja;
        int idx2 = (half >= 2) ? 2 : half;
        double jc2 = (mp[idx2] * n_blocks - bp[b * n_tau + idx2]) * inv_nb1 - ja * ja;
        double jch = (mp[half] * n_blocks - bp[b * n_tau + half]) * inv_nb1 - ja * ja;
        double jwm = (double)m * sqrt(fmax(0.0, jch));
        v_ma   += (ja - ma) * (ja - ma);
        v_vara += (jvara - var_a) * (jvara - var_a);
        v_c0   += (jc0 - c0) * (jc0 - c0);
        v_c1   += (jc1 - c1) * (jc1 - c1);
        v_c2   += (jc2 - c2) * (jc2 - c2);
        v_ch   += (jch - ch) * (jch - ch);
        v_wm   += (jwm - wm) * (jwm - wm);
    }
    double jk = (double)(n_blocks - 1) / (double)n_blocks;
    double err_ma = sqrt(v_ma * jk);
    double err_vara = sqrt(v_vara * jk);
    double err_ch = sqrt(v_ch * jk);

    out_summary[0]  = wp_mean;
    out_summary[1]  = err_ma / plaq_per_step;
    out_summary[2]  = chi_p;
    out_summary[3]  = ((double)m * err_vara) / plaq_per_step;
    out_summary[4]  = c0;
    out_summary[5]  = sqrt(v_c0 * jk);
    out_summary[6]  = ch;
    out_summary[7]  = err_ch;
    out_summary[8]  = wm;
    out_summary[9]  = sqrt(v_wm * jk);
    out_summary[10] = (double)m * sqrt(fmax(0.0, ch - err_ch));
    out_summary[11] = (double)m * sqrt(fmax(0.0, ch + err_ch));
    out_summary[12] = c1;
    out_summary[13] = sqrt(v_c1 * jk);
    out_summary[14] = c2;
    out_summary[15] = sqrt(v_c2 * jk);
    out_summary[16] = ma;
    out_summary[17] = err_ma;
    out_summary[18] = var_a;
    out_summary[19] = err_vara;

    /* Exact 8-Color Random Heat-Bath Autocorrelation A_m(t) (WILSON_HEAT_RESPONSE.md) */
    if (do_8color && out_lags != NULL && max_lag >= 0) {
        int L1 = max_lag + 1;
        int bs8 = n_8c_starts / n_blocks;
        if (bs8 < 1) bs8 = 1;
        double *M0 = (double *)malloc((size_t)m * sizeof(double));
        double *b_m0 = (double *)calloc((size_t)n_blocks, sizeof(double));
        double *b_mt = (double *)calloc((size_t)n_blocks * (size_t)L1, sizeof(double));
        double *b_same = (double *)calloc((size_t)n_blocks * (size_t)L1, sizeof(double));
        double *b_opp  = (double *)calloc((size_t)n_blocks * (size_t)L1, sizeof(double));

        for (int b = 0; b < n_blocks; ++b) {
            for (int st = 0; st < bs8; ++st) {
                /* Decorrelate between equilibrium starting points */
                for (int d = 0; d < 2; ++d) {
                    if (group_id == 0) {
                        p_su2_sweep_hb(&lat, (su2_t *)U, beta, &rng);
                        for (int k = 0; k < n_or; ++k) p_su2_sweep_or(&lat, (su2_t *)U);
                    } else if (group_id == 1) {
                        p_u1_sweep_hb(&lat, (double *)U, beta, &rng);
                        for (int k = 0; k < n_or; ++k) p_u1_sweep_or(&lat, (double *)U);
                    } else {
                        p_o2_sweep_hb(&lat, (o2_t *)U, beta, &rng);
                        for (int k = 0; k < n_or; ++k) p_o2_sweep_or(&lat, (o2_t *)U);
                    }
                }
                compute_M_slices(group_id, &lat, U, M0, T_buf, S_buf);
                double a0 = 0.0, s0 = 0.0, o0 = 0.0;
                for (int i = 0; i < m; ++i) {
                    a0 += M0[i];
                    s0 += M0[i] * M0[i];
                    o0 += M0[i] * M0[(i + half) % m];
                }
                b_m0[b] += a0 / (double)m;
                b_mt[b * L1 + 0] += a0 / (double)m;
                b_same[b * L1 + 0] += s0 / (double)m;
                b_opp[b * L1 + 0] += o0 / (double)m;

                for (int t = 1; t <= max_lag; ++t) {
                    int col = (int)(rng_u64(&rng) & 7ULL);
                    int mu = col >> 1;
                    int par = col & 1;
                    if (group_id == 0)      p_su2_update_color_hb(&lat, (su2_t *)U, beta, mu, par, &rng);
                    else if (group_id == 1) p_u1_update_color_hb(&lat, (double *)U, beta, mu, par, &rng);
                    else                    p_o2_update_color_hb(&lat, (o2_t *)U, beta, mu, par, &rng);

                    compute_M_slices(group_id, &lat, U, M, T_buf, S_buf);
                    double at = 0.0, st_v = 0.0, ot_v = 0.0;
                    for (int i = 0; i < m; ++i) {
                        at += M[i];
                        st_v += M0[i] * M[i];
                        ot_v += M0[i] * M[(i + half) % m];
                    }
                    b_mt[b * L1 + t] += at / (double)m;
                    b_same[b * L1 + t] += st_v / (double)m;
                    b_opp[b * L1 + t] += ot_v / (double)m;
                }
            }
            b_m0[b] /= (double)bs8;
            for (int t = 0; t <= max_lag; ++t) {
                b_mt[b * L1 + t] /= (double)bs8;
                b_same[b * L1 + t] /= (double)bs8;
                b_opp[b * L1 + t] /= (double)bs8;
            }
        }

        double m_m0 = 0.0;
        for (int b = 0; b < n_blocks; ++b) m_m0 += b_m0[b];
        m_m0 /= (double)n_blocks;

        for (int t = 0; t <= max_lag; ++t) {
            double m_mt = 0.0, m_s = 0.0, m_o = 0.0;
            for (int b = 0; b < n_blocks; ++b) {
                m_mt += b_mt[b * L1 + t];
                m_s  += b_same[b * L1 + t];
                m_o  += b_opp[b * L1 + t];
            }
            m_mt /= (double)n_blocks; m_s /= (double)n_blocks; m_o /= (double)n_blocks;
            double cov_s = m_s - m_m0 * m_mt;
            double cov_o = m_o - m_m0 * m_mt;
            double vs = 0.0, vo = 0.0;
            for (int b = 0; b < n_blocks; ++b) {
                double jm0 = (m_m0 * n_blocks - b_m0[b]) * inv_nb1;
                double jmt = (m_mt * n_blocks - b_mt[b * L1 + t]) * inv_nb1;
                double js  = (m_s  * n_blocks - b_same[b * L1 + t]) * inv_nb1 - jm0 * jmt;
                double jo  = (m_o  * n_blocks - b_opp[b * L1 + t]) * inv_nb1 - jm0 * jmt;
                vs += (js - cov_s) * (js - cov_s);
                vo += (jo - cov_o) * (jo - cov_o);
            }
            out_lags[4 * t + 0] = cov_s;
            out_lags[4 * t + 1] = sqrt(vs * jk);
            out_lags[4 * t + 2] = cov_o;
            out_lags[4 * t + 3] = sqrt(vo * jk);
        }
        free(M0); free(b_m0); free(b_mt); free(b_same); free(b_opp);
    }

    free(M); free(T_buf); free(S_buf); free(ba); free(ba2); free(bp); free(mp);
    free(U); plat_free(&lat);
}

/* ==========================================================================
 * 5. EXPORTED PART B: Open-Box Parallel-Cut Buffer Gap Sampler
 *    Open vertex box [0..N0-1] x [0..N1-1] x [0..N2-1] x [0..N3-1],
 *    where N0 = 3*d + 1, N1 = N2 = N3 = L + 1.
 *    Free links: any link (x, mu) with x[mu] < N[mu]-1 having at least one
 *    endpoint strictly interior (0 < c[a] < N[a]-1 for all a=0..3).
 *    ALL 6 plaquettes incident on any free link lie wholly in the closed box!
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

static void ob_init(openbox_t *ob, int d, int L) {
    ob->N[0] = 3 * d + 1;
    ob->N[1] = L + 1;
    ob->N[2] = L + 1;
    ob->N[3] = L + 1;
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
                if (ob_is_int(ob, c[0], c[1], c[2], c[3]) || ob_is_int(ob, p[0], p[1], p[2], p[3])) {
                    ob->is_free[idx * 4 + mu] = 1;
                }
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

/* Open-box sweeps (ONLY touch links with is_free[x*4+mu] == 1!) */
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

/* Compute 11 rich interior-gauge-invariant observables on cut plane x0 = xcut! */
static void compute_cut_features(
    int group_id, const openbox_t *ob, const void *U_ptr, int xcut, double *f
) {
    for (int k = 0; k < N_CUT_FEATS; ++k) f[k] = 0.0;
    int L = ob->N[1] - 1;

    /* Helper macro to walk a loop inside plane x0 = xcut */
    if (group_id == 0) {
        const su2_t *U = (const su2_t *)U_ptr;
        double p23 = 0.0, p31 = 0.0, p12 = 0.0;
        /* 1. Spatial plaquettes on the cut (all 3 spatial orientations) */
        for (int x1 = 0; x1 < L; ++x1)
        for (int x2 = 0; x2 < L; ++x2)
        for (int x3 = 0; x3 < L; ++x3) {
            int sgn = ((x1 + x2 + x3) & 1) ? -1 : 1;
            int idx = ob_idx(ob, xcut, x1, x2, x3);
            /* Only include plaquettes that contain at least one free link on the cut */
            /* Plane (1,2): requires 1 <= x3 <= L-1 */
            if (x3 >= 1 && x3 <= L - 1) {
                int xp1 = ob->up[idx * 4 + 1], xp2 = ob->up[idx * 4 + 2];
                su2_t a = su2_mul(U[idx * 4 + 1], U[xp1 * 4 + 2]);
                su2_t b = su2_mul(U[idx * 4 + 2], U[xp2 * 4 + 1]);
                double r = a.a0 * b.a0 + a.a1 * b.a1 + a.a2 * b.a2 + a.a3 * b.a3;
                f[0] += r; f[1] += r * r; f[2] += (double)sgn * r; p12 += r;
            }
            /* Plane (1,3): requires 1 <= x2 <= L-1 */
            if (x2 >= 1 && x2 <= L - 1) {
                int xp1 = ob->up[idx * 4 + 1], xp3 = ob->up[idx * 4 + 3];
                su2_t a = su2_mul(U[idx * 4 + 1], U[xp1 * 4 + 3]);
                su2_t b = su2_mul(U[idx * 4 + 3], U[xp3 * 4 + 1]);
                double r = a.a0 * b.a0 + a.a1 * b.a1 + a.a2 * b.a2 + a.a3 * b.a3;
                f[0] += r; f[1] += r * r; f[2] += (double)sgn * r; p31 += r;
            }
            /* Plane (2,3): requires 1 <= x1 <= L-1 */
            if (x1 >= 1 && x1 <= L - 1) {
                int xp2 = ob->up[idx * 4 + 2], xp3 = ob->up[idx * 4 + 3];
                su2_t a = su2_mul(U[idx * 4 + 2], U[xp2 * 4 + 3]);
                su2_t b = su2_mul(U[idx * 4 + 3], U[xp3 * 4 + 2]);
                double r = a.a0 * b.a0 + a.a1 * b.a1 + a.a2 * b.a2 + a.a3 * b.a3;
                f[0] += r; f[1] += r * r; f[2] += (double)sgn * r; p23 += r;
            }
        }
        f[5] = p23 - p12;
        f[6] = p31 - p12;

        /* 2. Spatial 2x1 and 2x2 Wilson loops on the cut */
        for (int j = 1; j <= 3; ++j)
        for (int k = 1; k <= 3; ++k) {
            if (j == k) continue;
            int oth = 6 - j - k;
            int c[4]; c[0] = xcut;
            for (c[oth] = 1; c[oth] <= L - 1; ++c[oth])
            for (c[j] = 0; c[j] + 2 <= L; ++c[j])
            for (c[k] = 0; c[k] + 1 <= L; ++c[k]) {
                int i0 = ob_idx(ob, c[0], c[1], c[2], c[3]);
                int i1 = ob->up[i0 * 4 + j];
                int i2 = ob->up[i1 * 4 + j];
                int j0 = ob->up[i0 * 4 + k];
                int j1 = ob->up[j0 * 4 + j];
                su2_t bot = su2_mul(su2_mul(U[i0 * 4 + j], U[i1 * 4 + j]), U[i2 * 4 + k]);
                su2_t top = su2_mul(U[i0 * 4 + k], su2_mul(U[j0 * 4 + j], U[j1 * 4 + j]));
                f[3] += bot.a0 * top.a0 + bot.a1 * top.a1 + bot.a2 * top.a2 + bot.a3 * top.a3;
            }
            if (j < k) {
                for (c[oth] = 1; c[oth] <= L - 1; ++c[oth])
                for (c[j] = 0; c[j] + 2 <= L; ++c[j])
                for (c[k] = 0; c[k] + 2 <= L; ++c[k]) {
                    int i0 = ob_idx(ob, c[0], c[1], c[2], c[3]);
                    int i1 = ob->up[i0 * 4 + j];
                    int i2 = ob->up[i1 * 4 + j];
                    int i2k = ob->up[i2 * 4 + k];
                    int k1 = ob->up[i0 * 4 + k];
                    int k2 = ob->up[k1 * 4 + k];
                    int k2j = ob->up[k2 * 4 + j];
                    su2_t p1 = su2_mul(su2_mul(U[i0 * 4 + j], U[i1 * 4 + j]),
                                       su2_mul(U[i2 * 4 + k], U[i2k * 4 + k]));
                    su2_t p2 = su2_mul(su2_mul(U[i0 * 4 + k], U[k1 * 4 + k]),
                                       su2_mul(U[k2 * 4 + j], U[k2j * 4 + j]));
                    f[4] += p1.a0 * p2.a0 + p1.a1 * p2.a1 + p1.a2 * p2.a2 + p1.a3 * p2.a3;
                }
            }
        }

        /* 3. Boundary-to-boundary open Wilson lines (EXACT interior-gauge-invariant!) */
        for (int mu = 1; mu <= 3; ++mu) {
            int a = (mu == 1) ? 2 : 1;
            int b = (mu == 3) ? 2 : 3;
            int c[4]; c[0] = xcut;
            for (c[a] = 1; c[a] <= L - 1; ++c[a])
            for (c[b] = 1; c[b] <= L - 1; ++c[b]) {
                su2_t W = {1.0, 0.0, 0.0, 0.0};
                for (c[mu] = 0; c[mu] < L; ++c[mu]) {
                    int idx = ob_idx(ob, c[0], c[1], c[2], c[3]);
                    W = su2_mul(W, U[idx * 4 + mu]);
                }
                f[8]  += W.a0;
                f[7]  += W.a1;
                f[9]  += W.a2;
                f[10] += W.a3;
            }
        }
    } else if (group_id == 1) {
        const double *U = (const double *)U_ptr;
        for (int x1 = 0; x1 < L; ++x1)
        for (int x2 = 0; x2 < L; ++x2)
        for (int x3 = 0; x3 < L; ++x3) {
            int sgn = ((x1 + x2 + x3) & 1) ? -1 : 1;
            int idx = ob_idx(ob, xcut, x1, x2, x3);
            if (x3 >= 1 && x3 <= L - 1) {
                int xp1 = ob->up[idx * 4 + 1], xp2 = ob->up[idx * 4 + 2];
                double th = U[idx * 4 + 1] + U[xp1 * 4 + 2] - U[xp2 * 4 + 1] - U[idx * 4 + 2];
                double r = cos(th);
                f[0] += r; f[1] += r * r; f[2] += (double)sgn * r; f[7] += sin(th);
            }
            if (x2 >= 1 && x2 <= L - 1) {
                int xp1 = ob->up[idx * 4 + 1], xp3 = ob->up[idx * 4 + 3];
                double th = U[idx * 4 + 1] + U[xp1 * 4 + 3] - U[xp3 * 4 + 1] - U[idx * 4 + 3];
                double r = cos(th);
                f[0] += r; f[1] += r * r; f[2] += (double)sgn * r; f[6] += sin(th);
            }
            if (x1 >= 1 && x1 <= L - 1) {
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
            for (c[oth] = 1; c[oth] <= L - 1; ++c[oth])
            for (c[j] = 0; c[j] + 2 <= L; ++c[j])
            for (c[k] = 0; c[k] + 1 <= L; ++c[k]) {
                int i0 = ob_idx(ob, c[0], c[1], c[2], c[3]);
                int i1 = ob->up[i0 * 4 + j], i2 = ob->up[i1 * 4 + j];
                int j0 = ob->up[i0 * 4 + k], j1 = ob->up[j0 * 4 + j];
                double th = U[i0 * 4 + j] + U[i1 * 4 + j] + U[i2 * 4 + k]
                          - U[j1 * 4 + j] - U[j0 * 4 + j] - U[i0 * 4 + k];
                f[3] += cos(th);
            }
            if (j < k) {
                for (c[oth] = 1; c[oth] <= L - 1; ++c[oth])
                for (c[j] = 0; c[j] + 2 <= L; ++c[j])
                for (c[k] = 0; c[k] + 2 <= L; ++c[k]) {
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
            for (c[a] = 1; c[a] <= L - 1; ++c[a])
            for (c[b] = 1; c[b] <= L - 1; ++c[b]) {
                double th = 0.0;
                for (c[mu] = 0; c[mu] < L; ++c[mu]) {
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
        for (int x1 = 0; x1 < L; ++x1)
        for (int x2 = 0; x2 < L; ++x2)
        for (int x3 = 0; x3 < L; ++x3) {
            int sgn = ((x1 + x2 + x3) & 1) ? -1 : 1;
            int idx = ob_idx(ob, xcut, x1, x2, x3);
            if (x3 >= 1 && x3 <= L - 1) {
                int xp1 = ob->up[idx * 4 + 1], xp2 = ob->up[idx * 4 + 2];
                o2_t p = o2_mul(o2_mul(U[idx * 4 + 1], U[xp1 * 4 + 2]),
                                o2_inv(o2_mul(U[idx * 4 + 2], U[xp2 * 4 + 1])));
                double r = o2_re(p);
                f[0] += r; f[1] += r * r; f[2] += (double)sgn * r; f[7] += o2_im(p);
                if (p.s == 1) f[10] += 1.0;
            }
            if (x2 >= 1 && x2 <= L - 1) {
                int xp1 = ob->up[idx * 4 + 1], xp3 = ob->up[idx * 4 + 3];
                o2_t p = o2_mul(o2_mul(U[idx * 4 + 1], U[xp1 * 4 + 3]),
                                o2_inv(o2_mul(U[idx * 4 + 3], U[xp3 * 4 + 1])));
                double r = o2_re(p);
                f[0] += r; f[1] += r * r; f[2] += (double)sgn * r; f[6] += o2_im(p);
                if (p.s == 1) f[10] += 1.0;
            }
            if (x1 >= 1 && x1 <= L - 1) {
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
            for (c[oth] = 1; c[oth] <= L - 1; ++c[oth])
            for (c[j] = 0; c[j] + 2 <= L; ++c[j])
            for (c[k] = 0; c[k] + 1 <= L; ++c[k]) {
                int i0 = ob_idx(ob, c[0], c[1], c[2], c[3]);
                int i1 = ob->up[i0 * 4 + j], i2 = ob->up[i1 * 4 + j];
                int j0 = ob->up[i0 * 4 + k], j1 = ob->up[j0 * 4 + j];
                o2_t bot = o2_mul(o2_mul(U[i0 * 4 + j], U[i1 * 4 + j]), U[i2 * 4 + k]);
                o2_t top = o2_mul(U[i0 * 4 + k], o2_mul(U[j0 * 4 + j], U[j1 * 4 + j]));
                f[3] += o2_re(o2_mul(bot, o2_inv(top)));
            }
            if (j < k) {
                for (c[oth] = 1; c[oth] <= L - 1; ++c[oth])
                for (c[j] = 0; c[j] + 2 <= L; ++c[j])
                for (c[k] = 0; c[k] + 2 <= L; ++c[k]) {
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
            for (c[a] = 1; c[a] <= L - 1; ++c[a])
            for (c[b] = 1; c[b] <= L - 1; ++c[b]) {
                o2_t W = {0, 0.0};
                for (c[mu] = 0; c[mu] < L; ++c[mu]) {
                    int idx = ob_idx(ob, c[0], c[1], c[2], c[3]);
                    W = o2_mul(W, U[idx * 4 + mu]);
                }
                f[8] += o2_re(W);
                f[9] += o2_im(W);
            }
        }
    }
}

/*
 * EXPORTED PART B: Run open-box buffer gap MC at fixed exterior boundary condition
 *   bc_mode = 0: flat (U_ext = I)
 *   bc_mode = 1: maximally frustrated U^* (Wave 10 Theorem W10-1D)
 *   bc_mode = 2: equilibrium typical exterior (carved from thermalized periodic host torus)
 * Writes n_meas * N_CUT_FEATS doubles into out_X and out_Y!
 */
void run_buffer_gap_samples(
    int group_id, int d, int L, double beta, int bc_mode,
    int n_therm, int n_meas, int n_skip, int n_or,
    uint64_t seed, double *out_X, double *out_Y
) {
    openbox_t ob;
    ob_init(&ob, d, L);
    rng_t rng;
    rng_seed(&rng, seed);

    void *U = NULL;
    if (group_id == 0)      U = malloc((size_t)ob.V * 4 * sizeof(su2_t));
    else if (group_id == 1) U = malloc((size_t)ob.V * 4 * sizeof(double));
    else                    U = malloc((size_t)ob.V * 4 * sizeof(o2_t));

    if (bc_mode == 0 || bc_mode == 1) {
        /* Set ALL links (pinned + initial free) to flat I or U^* */
        for (int x0 = 0; x0 < ob.N[0]; ++x0)
        for (int x1 = 0; x1 < ob.N[1]; ++x1)
        for (int x2 = 0; x2 < ob.N[2]; ++x2)
        for (int x3 = 0; x3 < ob.N[3]; ++x3) {
            int idx = ob_idx(&ob, x0, x1, x2, x3);
            for (int mu = 0; mu < 4; ++mu) {
                int sg = (bc_mode == 0) ? 1 : ustar_sign(x0, x1, x2, x3, mu);
                if (group_id == 0) {
                    ((su2_t *)U)[idx * 4 + mu] = (su2_t){(double)sg, 0.0, 0.0, 0.0};
                } else if (group_id == 1) {
                    ((double *)U)[idx * 4 + mu] = (sg == 1) ? 0.0 : M_PI;
                } else {
                    ((o2_t *)U)[idx * 4 + mu] = (o2_t){0, (sg == 1) ? 0.0 : M_PI};
                }
            }
        }
    } else {
        /* bc_mode == 2: thermalize a larger periodic torus and carve out a fixed equilibrium exterior */
        int H0 = ob.N[0] + 3; if (H0 & 1) H0++;
        int H1 = ob.N[1] + 3; if (H1 & 1) H1++;
        plat_t host;
        plat_init(&host, H0, H1, H1, H1);
        int host_therm = 250;
        if (group_id == 0) {
            su2_t *Uh = (su2_t *)malloc((size_t)host.V * 4 * sizeof(su2_t));
            for (int i = 0; i < host.V * 4; ++i) Uh[i] = su2_sample_hb(&rng, 0.0);
            for (int s = 0; s < host_therm; ++s) {
                p_su2_sweep_hb(&host, Uh, beta, &rng);
                for (int k = 0; k < 2; ++k) p_su2_sweep_or(&host, Uh);
            }
            for (int x0 = 0; x0 < ob.N[0]; ++x0)
            for (int x1 = 0; x1 < ob.N[1]; ++x1)
            for (int x2 = 0; x2 < ob.N[2]; ++x2)
            for (int x3 = 0; x3 < ob.N[3]; ++x3) {
                int id_ob = ob_idx(&ob, x0, x1, x2, x3);
                int id_h = ((x0 * H1 + x1) * H1 + x2) * H1 + x3;
                for (int mu = 0; mu < 4; ++mu) ((su2_t *)U)[id_ob * 4 + mu] = Uh[id_h * 4 + mu];
            }
            free(Uh);
        } else if (group_id == 1) {
            double *Uh = (double *)malloc((size_t)host.V * 4 * sizeof(double));
            for (int i = 0; i < host.V * 4; ++i) Uh[i] = (2.0 * rng_u01(&rng) - 1.0) * M_PI;
            for (int s = 0; s < host_therm; ++s) {
                p_u1_sweep_hb(&host, Uh, beta, &rng);
                for (int k = 0; k < 2; ++k) p_u1_sweep_or(&host, Uh);
            }
            for (int x0 = 0; x0 < ob.N[0]; ++x0)
            for (int x1 = 0; x1 < ob.N[1]; ++x1)
            for (int x2 = 0; x2 < ob.N[2]; ++x2)
            for (int x3 = 0; x3 < ob.N[3]; ++x3) {
                int id_ob = ob_idx(&ob, x0, x1, x2, x3);
                int id_h = ((x0 * H1 + x1) * H1 + x2) * H1 + x3;
                for (int mu = 0; mu < 4; ++mu) ((double *)U)[id_ob * 4 + mu] = Uh[id_h * 4 + mu];
            }
            free(Uh);
        } else {
            o2_t *Uh = (o2_t *)malloc((size_t)host.V * 4 * sizeof(o2_t));
            for (int i = 0; i < host.V * 4; ++i) Uh[i] = (o2_t){(int)(rng_u64(&rng) & 1), (2.0 * rng_u01(&rng) - 1.0) * M_PI};
            for (int s = 0; s < host_therm; ++s) {
                p_o2_sweep_hb(&host, Uh, beta, &rng);
                for (int k = 0; k < 2; ++k) p_o2_sweep_or(&host, Uh);
            }
            for (int x0 = 0; x0 < ob.N[0]; ++x0)
            for (int x1 = 0; x1 < ob.N[1]; ++x1)
            for (int x2 = 0; x2 < ob.N[2]; ++x2)
            for (int x3 = 0; x3 < ob.N[3]; ++x3) {
                int id_ob = ob_idx(&ob, x0, x1, x2, x3);
                int id_h = ((x0 * H1 + x1) * H1 + x2) * H1 + x3;
                for (int mu = 0; mu < 4; ++mu) ((o2_t *)U)[id_ob * 4 + mu] = Uh[id_h * 4 + mu];
            }
            free(Uh);
        }
        plat_free(&host);
    }

    /* Randomize interior free links slightly & thermalize conditional interior measure */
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
        compute_cut_features(group_id, &ob, U, d,     out_X + (size_t)m * N_CUT_FEATS);
        compute_cut_features(group_id, &ob, U, 2 * d, out_Y + (size_t)m * N_CUT_FEATS);
    }

    free(U);
    ob_free(&ob);
}
