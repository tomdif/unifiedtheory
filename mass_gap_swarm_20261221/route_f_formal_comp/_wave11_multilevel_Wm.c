/*
 * Wave 11 2-Level Luscher-Weisz Multi-Level Estimator for OpenAI's W_m(beta)
 * Strictly inside route_f_formal_comp/
 *
 * On periodic (m, 2m, 2m, 2m) with even m >= 6:
 *   Freezes spatial-link walls at t_w1 = m/2 - 1 and t_w2 = m - 1.
 *   Sub-slab A (containing M_0) and Sub-slab B (containing M_{m/2}) share ZERO plaquettes,
 *   so E[bar(M_0) * bar(M_{m/2})] - E[bar(M_0)] E[bar(M_{m/2})] = Cov(M_0, M_{m/2}) EXACTLY
 *   with ~N_sub^2 variance reduction in the confining regime!
 */
#include <math.h>
#include <stdint.h>
#include <stdlib.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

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
static inline uint64_t rotl64(const uint64_t x, int k) { return (x << k) | (x >> (64 - k)); }
static inline uint64_t rng_u64(rng_t *r) {
    const uint64_t result = rotl64(r->s[1] * 5, 7) * 9;
    const uint64_t t = r->s[1] << 17;
    r->s[2] ^= r->s[0]; r->s[3] ^= r->s[1]; r->s[1] ^= r->s[2]; r->s[0] ^= r->s[3];
    r->s[2] ^= t; r->s[3] = rotl64(r->s[3], 45);
    return result;
}
static inline double rng_u01(rng_t *r) { return ((rng_u64(r) >> 11) + 0.5) * (1.0 / 9007199254740992.0); }
static inline double wrap_pi(double x) {
    while (x > M_PI) x -= 2.0 * M_PI;
    while (x <= -M_PI) x += 2.0 * M_PI;
    return x;
}
static inline double log_i0(double x) {
    if (x < 0.0) x = -x;
    if (x <= 30.0) {
        double y = 0.25 * x * x, sum = 1.0, term = 1.0;
        for (int k = 1; k <= 60; ++k) {
            term *= y / ((double)k * (double)k);
            sum += term;
            if (term < 1e-16 * sum) break;
        }
        return log(sum);
    } else {
        double inv8x = 1.0 / (8.0 * x), sum = 1.0, term = 1.0;
        for (int k = 1; k <= 10; ++k) {
            double num = (double)(2 * k - 1);
            term *= (num * num) * inv8x / (double)k;
            sum += term;
        }
        return x - 0.5 * log(2.0 * M_PI * x) + log(sum);
    }
}
static inline double sample_vonmises(rng_t *rng, double kappa) {
    if (kappa < 0.5) {
        for (;;) {
            double d = (2.0 * rng_u01(rng) - 1.0) * M_PI;
            if (rng_u01(rng) <= exp(kappa * (cos(d) - 1.0))) return d;
        }
    }
    double tau = 1.0 + sqrt(1.0 + 4.0 * kappa * kappa);
    double rho = (tau - sqrt(2.0 * tau)) / (2.0 * kappa);
    double r = (1.0 + rho * rho) / (2.0 * rho);
    for (;;) {
        double u1 = rng_u01(rng), u2 = rng_u01(rng), u3 = rng_u01(rng);
        double z = cos(M_PI * u1), f = (1.0 + r * z) / (r + z), c = kappa * (r - f);
        if (u2 < c * (2.0 - c) || log(c / u2) + 1.0 - c >= 0.0) {
            if (f > 1.0) f = 1.0;
            if (f < -1.0) f = -1.0;
            double d = acos(f);
            return (u3 > 0.5) ? d : -d;
        }
    }
}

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
static inline su2_t su2_add(su2_t u, su2_t v) { return (su2_t){u.a0+v.a0, u.a1+v.a1, u.a2+v.a2, u.a3+v.a3}; }
static inline double su2_norm(su2_t u) { return sqrt(u.a0*u.a0 + u.a1*u.a1 + u.a2*u.a2 + u.a3*u.a3); }

static inline su2_t su2_sample_hb(rng_t *rng, double alpha) {
    double x0;
    if (alpha < 1e-12) {
        double u1, s;
        do { x0 = 2.0 * rng_u01(rng) - 1.0; u1 = rng_u01(rng); s = 1.0 - x0 * x0; } while (u1 * u1 > s);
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

static inline o2_t o2_mul(o2_t a, o2_t b) { return (o2_t){a.s ^ b.s, wrap_pi((b.s ? -a.th : a.th) + b.th)}; }
static inline o2_t o2_inv(o2_t a) { return (o2_t){a.s, a.s ? a.th : -a.th}; }
static inline double o2_re(o2_t a) { return (a.s == 0) ? cos(a.th) : 0.0; }

typedef struct {
    int m, L, V, V3;
    int *up, *dn, *par, *t_of;
} mlat_t;

static void mlat_init(mlat_t *lat, int m) {
    lat->m = m; lat->L = 2 * m;
    lat->V3 = lat->L * lat->L * lat->L;
    lat->V = m * lat->V3;
    lat->up = (int *)malloc((size_t)lat->V * 4 * sizeof(int));
    lat->dn = (int *)malloc((size_t)lat->V * 4 * sizeof(int));
    lat->par = (int *)malloc((size_t)lat->V * sizeof(int));
    lat->t_of = (int *)malloc((size_t)lat->V * sizeof(int));
    int Ls[4] = {m, lat->L, lat->L, lat->L};
    for (int x0 = 0; x0 < m; ++x0)
    for (int x1 = 0; x1 < lat->L; ++x1)
    for (int x2 = 0; x2 < lat->L; ++x2)
    for (int x3 = 0; x3 < lat->L; ++x3) {
        int idx = ((x0 * lat->L + x1) * lat->L + x2) * lat->L + x3;
        lat->par[idx] = (x0 + x1 + x2 + x3) & 1;
        lat->t_of[idx] = x0;
        int c[4] = {x0, x1, x2, x3};
        for (int mu = 0; mu < 4; ++mu) {
            int p[4] = {c[0], c[1], c[2], c[3]};
            p[mu] = (c[mu] + 1) % Ls[mu];
            lat->up[idx * 4 + mu] = ((p[0] * lat->L + p[1]) * lat->L + p[2]) * lat->L + p[3];
            p[mu] = (c[mu] + Ls[mu] - 1) % Ls[mu];
            lat->dn[idx * 4 + mu] = ((p[0] * lat->L + p[1]) * lat->L + p[2]) * lat->L + p[3];
        }
    }
}
static void mlat_free(mlat_t *lat) { free(lat->up); free(lat->dn); free(lat->par); free(lat->t_of); }

/* Sweep with optional frozen spatial-link walls at t_w1, t_w2 (freeze_walls=0 for full update) */
static inline su2_t m_su2_staple(const mlat_t *lat, const su2_t *U, int x, int mu) {
    su2_t V = {0.0, 0.0, 0.0, 0.0};
    int x_pmu = lat->up[x * 4 + mu];
    for (int nu = 0; nu < 4; ++nu) {
        if (nu == mu) continue;
        int x_pnu = lat->up[x * 4 + nu], x_mnu = lat->dn[x * 4 + nu], x_pmu_mnu = lat->dn[x_pmu * 4 + nu];
        su2_t fwd = su2_mul_dag(su2_mul_dag(U[x_pmu * 4 + nu], U[x_pnu * 4 + mu]), U[x * 4 + nu]);
        su2_t bwd = su2_dag_mul(su2_mul(U[x_mnu * 4 + mu], U[x_pmu_mnu * 4 + nu]), U[x_mnu * 4 + nu]);
        V = su2_add(V, su2_add(fwd, bwd));
    }
    return V;
}

static void sweep_hb_walls(
    int gid, const mlat_t *lat, void *U_ptr, double beta, int freeze_walls, int tw1, int tw2, rng_t *rng
) {
    for (int p = 0; p < 2; ++p)
    for (int mu = 0; mu < 4; ++mu)
    for (int x = 0; x < lat->V; ++x) {
        if (lat->par[x] != p) continue;
        if (freeze_walls && mu > 0 && (lat->t_of[x] == tw1 || lat->t_of[x] == tw2)) continue;
        if (gid == 0) {
            su2_t *U = (su2_t *)U_ptr;
            su2_t V = m_su2_staple(lat, U, x, mu);
            double norm = su2_norm(V);
            if (norm < 1e-15) { U[x * 4 + mu] = su2_sample_hb(rng, 0.0); }
            else {
                double invn = 1.0 / norm;
                su2_t Vbar = {V.a0*invn, V.a1*invn, V.a2*invn, V.a3*invn};
                su2_t X = su2_sample_hb(rng, beta * norm);
                su2_t Un = su2_mul_dag(X, Vbar);
                double un = 1.0 / su2_norm(Un);
                U[x * 4 + mu] = (su2_t){Un.a0*un, Un.a1*un, Un.a2*un, Un.a3*un};
            }
        } else if (gid == 1) {
            double *U = (double *)U_ptr;
            double cx = 0.0, sy = 0.0;
            int x_pmu = lat->up[x * 4 + mu];
            for (int nu = 0; nu < 4; ++nu) {
                if (nu == mu) continue;
                int x_pnu = lat->up[x*4+nu], x_mnu = lat->dn[x*4+nu], x_pmu_mnu = lat->dn[x_pmu*4+nu];
                double af = U[x_pmu*4+nu] - U[x_pnu*4+mu] - U[x*4+nu];
                double ab = -U[x_pmu_mnu*4+nu] - U[x_mnu*4+mu] + U[x_mnu*4+nu];
                cx += cos(af) + cos(ab); sy += sin(af) + sin(ab);
            }
            double R = sqrt(cx*cx + sy*sy), psi = atan2(sy, cx);
            U[x * 4 + mu] = wrap_pi(sample_vonmises(rng, beta * R) - psi);
        } else {
            o2_t *U = (o2_t *)U_ptr;
            double c0 = 0.0, s0 = 0.0, c1 = 0.0, s1 = 0.0;
            int x_pmu = lat->up[x * 4 + mu];
            for (int nu = 0; nu < 4; ++nu) {
                if (nu == mu) continue;
                int x_pnu = lat->up[x*4+nu], x_mnu = lat->dn[x*4+nu], x_pmu_mnu = lat->dn[x_pmu*4+nu];
                o2_t vf = o2_mul(o2_mul(U[x_pmu*4+nu], o2_inv(U[x_pnu*4+mu])), o2_inv(U[x*4+nu]));
                if (vf.s == 0) { c0 += cos(vf.th); s0 += sin(vf.th); } else { c1 += cos(vf.th); s1 += sin(vf.th); }
                o2_t vb = o2_mul(o2_mul(o2_inv(U[x_pmu_mnu*4+nu]), o2_inv(U[x_mnu*4+mu])), U[x_mnu*4+nu]);
                if (vb.s == 0) { c0 += cos(vb.th); s0 += sin(vb.th); } else { c1 += cos(vb.th); s1 += sin(vb.th); }
            }
            double R0 = sqrt(c0*c0 + s0*s0), R1 = sqrt(c1*c1 + s1*s1);
            double diff = log_i0(beta * R1) - log_i0(beta * R0);
            double p0 = (diff > 50.0) ? 0.0 : ((diff < -50.0) ? 1.0 : 1.0 / (1.0 + exp(diff)));
            if (rng_u01(rng) < p0) {
                U[x * 4 + mu] = (o2_t){0, wrap_pi(sample_vonmises(rng, beta * R0) - atan2(s0, c0))};
            } else {
                U[x * 4 + mu] = (o2_t){1, wrap_pi(sample_vonmises(rng, beta * R1) + atan2(s1, c1))};
            }
        }
    }
}

static void sweep_or_walls(
    int gid, const mlat_t *lat, void *U_ptr, int freeze_walls, int tw1, int tw2
) {
    for (int p = 0; p < 2; ++p)
    for (int mu = 0; mu < 4; ++mu)
    for (int x = 0; x < lat->V; ++x) {
        if (lat->par[x] != p) continue;
        if (freeze_walls && mu > 0 && (lat->t_of[x] == tw1 || lat->t_of[x] == tw2)) continue;
        if (gid == 0) {
            su2_t *U = (su2_t *)U_ptr;
            su2_t V = m_su2_staple(lat, U, x, mu);
            double norm = su2_norm(V);
            if (norm < 1e-15) continue;
            double invn = 1.0 / norm;
            su2_t Vbar = {V.a0*invn, V.a1*invn, V.a2*invn, V.a3*invn};
            su2_t Un = su2_dag_mul(su2_mul(Vbar, U[x*4+mu]), su2_dag(Vbar));
            double un = 1.0 / su2_norm(Un);
            U[x * 4 + mu] = (su2_t){Un.a0*un, Un.a1*un, Un.a2*un, Un.a3*un};
        } else if (gid == 1) {
            double *U = (double *)U_ptr;
            double cx = 0.0, sy = 0.0;
            int x_pmu = lat->up[x * 4 + mu];
            for (int nu = 0; nu < 4; ++nu) {
                if (nu == mu) continue;
                int x_pnu = lat->up[x*4+nu], x_mnu = lat->dn[x*4+nu], x_pmu_mnu = lat->dn[x_pmu*4+nu];
                double af = U[x_pmu*4+nu] - U[x_pnu*4+mu] - U[x*4+nu];
                double ab = -U[x_pmu_mnu*4+nu] - U[x_mnu*4+mu] + U[x_mnu*4+nu];
                cx += cos(af) + cos(ab); sy += sin(af) + sin(ab);
            }
            if (cx*cx + sy*sy < 1e-30) continue;
            U[x * 4 + mu] = wrap_pi(-2.0 * atan2(sy, cx) - U[x * 4 + mu]);
        } else {
            o2_t *U = (o2_t *)U_ptr;
            double c0 = 0.0, s0 = 0.0, c1 = 0.0, s1 = 0.0;
            int x_pmu = lat->up[x * 4 + mu];
            for (int nu = 0; nu < 4; ++nu) {
                if (nu == mu) continue;
                int x_pnu = lat->up[x*4+nu], x_mnu = lat->dn[x*4+nu], x_pmu_mnu = lat->dn[x_pmu*4+nu];
                o2_t vf = o2_mul(o2_mul(U[x_pmu*4+nu], o2_inv(U[x_pnu*4+mu])), o2_inv(U[x*4+nu]));
                if (vf.s == 0) { c0 += cos(vf.th); s0 += sin(vf.th); } else { c1 += cos(vf.th); s1 += sin(vf.th); }
                o2_t vb = o2_mul(o2_mul(o2_inv(U[x_pmu_mnu*4+nu]), o2_inv(U[x_mnu*4+mu])), U[x_mnu*4+nu]);
                if (vb.s == 0) { c0 += cos(vb.th); s0 += sin(vb.th); } else { c1 += cos(vb.th); s1 += sin(vb.th); }
            }
            o2_t cur = U[x * 4 + mu];
            if (cur.s == 0 && c0*c0 + s0*s0 > 1e-30) U[x*4+mu].th = wrap_pi(-2.0*atan2(s0,c0) - cur.th);
            else if (cur.s == 1 && c1*c1 + s1*s1 > 1e-30) U[x*4+mu].th = wrap_pi(2.0*atan2(s1,c1) - cur.th);
        }
    }
}

/* Compute ONLY M_t0 (temporal at t0 + 0.5*(spatial at t0 and t0+1)) in O(V3)! */
static double compute_single_M(int gid, const mlat_t *lat, const void *U_ptr, int t0) {
    int t1 = (t0 + 1) % lat->m;
    int base0 = t0 * lat->V3;
    int base1 = t1 * lat->V3;
    double T = 0.0, S0 = 0.0, S1 = 0.0;
    if (gid == 0) {
        const su2_t *U = (const su2_t *)U_ptr;
        for (int s = 0; s < lat->V3; ++s) {
            int x0 = base0 + s, x1 = base1 + s;
            int xp0 = lat->up[x0 * 4 + 0];
            for (int k = 1; k < 4; ++k) {
                int xpk = lat->up[x0 * 4 + k];
                su2_t a = su2_mul(U[x0*4+0], U[xp0*4+k]);
                su2_t b = su2_mul(U[x0*4+k], U[xpk*4+0]);
                T += a.a0*b.a0 + a.a1*b.a1 + a.a2*b.a2 + a.a3*b.a3;
            }
            for (int j = 1; j < 4; ++j) {
                int x0j = lat->up[x0*4+j], x1j = lat->up[x1*4+j];
                for (int k = j + 1; k < 4; ++k) {
                    int x0k = lat->up[x0*4+k], x1k = lat->up[x1*4+k];
                    su2_t a0 = su2_mul(U[x0*4+j], U[x0j*4+k]), b0 = su2_mul(U[x0*4+k], U[x0k*4+j]);
                    su2_t a1 = su2_mul(U[x1*4+j], U[x1j*4+k]), b1 = su2_mul(U[x1*4+k], U[x1k*4+j]);
                    S0 += a0.a0*b0.a0 + a0.a1*b0.a1 + a0.a2*b0.a2 + a0.a3*b0.a3;
                    S1 += a1.a0*b1.a0 + a1.a1*b1.a1 + a1.a2*b1.a2 + a1.a3*b1.a3;
                }
            }
        }
    } else if (gid == 1) {
        const double *U = (const double *)U_ptr;
        for (int s = 0; s < lat->V3; ++s) {
            int x0 = base0 + s, x1 = base1 + s;
            int xp0 = lat->up[x0 * 4 + 0];
            for (int k = 1; k < 4; ++k) {
                int xpk = lat->up[x0 * 4 + k];
                T += cos(U[x0*4+0] + U[xp0*4+k] - U[xpk*4+0] - U[x0*4+k]);
            }
            for (int j = 1; j < 4; ++j) {
                int x0j = lat->up[x0*4+j], x1j = lat->up[x1*4+j];
                for (int k = j + 1; k < 4; ++k) {
                    int x0k = lat->up[x0*4+k], x1k = lat->up[x1*4+k];
                    S0 += cos(U[x0*4+j] + U[x0j*4+k] - U[x0k*4+j] - U[x0*4+k]);
                    S1 += cos(U[x1*4+j] + U[x1j*4+k] - U[x1k*4+j] - U[x1*4+k]);
                }
            }
        }
    } else {
        const o2_t *U = (const o2_t *)U_ptr;
        for (int s = 0; s < lat->V3; ++s) {
            int x0 = base0 + s, x1 = base1 + s;
            int xp0 = lat->up[x0 * 4 + 0];
            for (int k = 1; k < 4; ++k) {
                int xpk = lat->up[x0 * 4 + k];
                o2_t p = o2_mul(o2_mul(U[x0*4+0], U[xp0*4+k]), o2_inv(o2_mul(U[x0*4+k], U[xpk*4+0])));
                T += o2_re(p);
            }
            for (int j = 1; j < 4; ++j) {
                int x0j = lat->up[x0*4+j], x1j = lat->up[x1*4+j];
                for (int k = j + 1; k < 4; ++k) {
                    int x0k = lat->up[x0*4+k], x1k = lat->up[x1*4+k];
                    o2_t p0 = o2_mul(o2_mul(U[x0*4+j], U[x0j*4+k]), o2_inv(o2_mul(U[x0*4+k], U[x0k*4+j])));
                    o2_t p1 = o2_mul(o2_mul(U[x1*4+j], U[x1j*4+k]), o2_inv(o2_mul(U[x1*4+k], U[x1k*4+j])));
                    S0 += o2_re(p0); S1 += o2_re(p1);
                }
            }
        }
    }
    return T + 0.5 * (S0 + S1);
}

/*
 * EXPORTED: 2-level Luscher-Weisz estimator for C_m(m/2) and W_m(beta)!
 * out[0..7]:
 *   [0,1] C_m(m/2) +- err
 *   [2,3] W_m +- jk_err
 *   [4]   W_m_lo = m*sqrt(max(0, C - err))
 *   [5]   W_m_hi = m*sqrt(max(0, C + err))
 *   [6]   Var(bar_M0)  (diagnostic: shows variance reduction factor vs C_m(0)!)
 *   [7]   mean(W_p)
 */
void run_multilevel_Wm(
    int gid, int m, double beta,
    int n_therm, int n_outer, int n_blocks, int n_outer_skip, int n_sub,
    uint64_t seed, double *out
) {
    mlat_t lat;
    mlat_init(&lat, m);
    rng_t rng;
    rng_seed(&rng, seed);

    void *U = NULL;
    if (gid == 0) {
        su2_t *u = (su2_t *)malloc((size_t)lat.V * 4 * sizeof(su2_t));
        for (int i = 0; i < lat.V * 4; ++i) u[i] = su2_sample_hb(&rng, 0.0);
        U = u;
    } else if (gid == 1) {
        double *u = (double *)malloc((size_t)lat.V * 4 * sizeof(double));
        for (int i = 0; i < lat.V * 4; ++i) u[i] = (2.0 * rng_u01(&rng) - 1.0) * M_PI;
        U = u;
    } else {
        o2_t *u = (o2_t *)malloc((size_t)lat.V * 4 * sizeof(o2_t));
        for (int i = 0; i < lat.V * 4; ++i) u[i] = (o2_t){(int)(rng_u64(&rng)&1), (2.0*rng_u01(&rng)-1.0)*M_PI};
        U = u;
    }

    int half = m / 2;
    int tw1 = half - 1;
    int tw2 = m - 1;

    for (int s = 0; s < n_therm; ++s) {
        sweep_hb_walls(gid, &lat, U, beta, 0, tw1, tw2, &rng);
        sweep_or_walls(gid, &lat, U, 0, tw1, tw2);
    }

    int bs = n_outer / n_blocks;
    if (bs < 1) bs = 1;
    double *b_m0 = (double *)calloc((size_t)n_blocks, sizeof(double));
    double *b_mh = (double *)calloc((size_t)n_blocks, sizeof(double));
    double *b_p  = (double *)calloc((size_t)n_blocks, sizeof(double));
    double *b_v0 = (double *)calloc((size_t)n_blocks, sizeof(double));

    for (int b = 0; b < n_blocks; ++b) {
        for (int k = 0; k < bs; ++k) {
            /* Move outer wall configuration */
            for (int sk = 0; sk < n_outer_skip; ++sk) {
                sweep_hb_walls(gid, &lat, U, beta, 0, tw1, tw2, &rng);
                sweep_or_walls(gid, &lat, U, 0, tw1, tw2);
            }
            /* Sub-slab conditional average at frozen walls tw1, tw2 */
            double s0 = 0.0, sh = 0.0;
            for (int r = 0; r < n_sub; ++r) {
                sweep_hb_walls(gid, &lat, U, beta, 1, tw1, tw2, &rng);
                sweep_or_walls(gid, &lat, U, 1, tw1, tw2);
                s0 += compute_single_M(gid, &lat, U, 0);
                sh += compute_single_M(gid, &lat, U, half);
            }
            double bar0 = s0 / (double)n_sub;
            double barh = sh / (double)n_sub;
            b_m0[b] += bar0;
            b_mh[b] += barh;
            b_p[b]  += bar0 * barh;
            b_v0[b] += bar0 * bar0;
        }
        b_m0[b] /= (double)bs;
        b_mh[b] /= (double)bs;
        b_p[b]  /= (double)bs;
        b_v0[b] /= (double)bs;
    }

    double m0 = 0.0, mh = 0.0, mp = 0.0, mv0 = 0.0;
    for (int b = 0; b < n_blocks; ++b) { m0 += b_m0[b]; mh += b_mh[b]; mp += b_p[b]; mv0 += b_v0[b]; }
    m0 /= n_blocks; mh /= n_blocks; mp /= n_blocks; mv0 /= n_blocks;

    double cov = mp - m0 * mh;
    double wm = (double)m * sqrt(fmax(0.0, cov));
    double vc = 0.0, vw = 0.0;
    double inv_nb1 = 1.0 / (double)(n_blocks - 1);
    for (int b = 0; b < n_blocks; ++b) {
        double j0 = (m0 * n_blocks - b_m0[b]) * inv_nb1;
        double jh = (mh * n_blocks - b_mh[b]) * inv_nb1;
        double jp = (mp * n_blocks - b_p[b])  * inv_nb1;
        double jc = jp - j0 * jh;
        double jw = (double)m * sqrt(fmax(0.0, jc));
        vc += (jc - cov) * (jc - cov);
        vw += (jw - wm) * (jw - wm);
    }
    double jk = (double)(n_blocks - 1) / (double)n_blocks;
    double err_c = sqrt(vc * jk);
    out[0] = cov;
    out[1] = err_c;
    out[2] = wm;
    out[3] = sqrt(vw * jk);
    out[4] = (double)m * sqrt(fmax(0.0, cov - err_c));
    out[5] = (double)m * sqrt(fmax(0.0, cov + err_c));
    out[6] = mv0 - m0 * m0;
    out[7] = 0.5 * (m0 + mh) / (6.0 * (double)lat.V3);

    free(b_m0); free(b_mh); free(b_p); free(b_v0);
    free(U); mlat_free(&lat);
}
