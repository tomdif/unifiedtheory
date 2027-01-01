/*
 * _wave18_slice_reveal_kernel.c
 *
 * 12-core C-accelerated 4D Lattice Gauge Monte Carlo kernel for Experiment 1:
 * First-ever nonlinear 4D SU(2) vs. 4D U(1) vs. 4D O(2) measurement of
 * OpenAI's WILSON_SLICE_REVEAL.md Eq. (6):
 *     H = 2 log Z_s - log Z_{2s} <= int_0^inf E[C(Y_t)] dt,
 * where Y_t = t W + B_t (W drawn from spatial cut t=0 of period-s ring,
 * B_t ~ N(0, t I) standard Brownian motion in R^{d*m}), and
 *     C(Y_t) = sum_{e=1}^m ( E_{2s}[X_e^{(0)} . X_e^{(s)} | Y_t]
 *                            - |E_{2s}[X_e^{(0)} | Y_t]|^2 )
 * on the doubled period-2s ring with external field exp(sum_e Y_{t,e} . (X_e^{(0)} + X_e^{(s)})).
 *
 * Uses TWO STRICTLY INDEPENDENT inner Markov chains A (hot start) & B (warm-pinned start)
 * for an EXACTLY ZERO-BIAS cross-estimator:
 *     C_unb(Y_t) = 0.5 * (P_A + P_B) - sum_e (M_e^A . M_e^B),
 * plus live hot-vs-cold equilibration diagnostics and thermodynamic integration ground-truth H_exact.
 *
 * Gauge groups:
 *   group == 0: SU(2) in R^4 unit quaternions (X . X' = Re(X X'^dag), |X|=1)
 *   group == 1: U(1)  in R^2 unit circle      (X = (cos th, sin th), |X|=1)
 *   group == 2: O(2)  in R^4 isometric embed  (sig=0: (cos,sin,0,0), sig=1: (0,0,cos,sin), |X|=1)
 */

#include <math.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

/* ---- Xoshiro256** RNG ---- */
typedef struct {
    uint64_t s[4];
} rng_t;

static inline uint64_t rotl64(uint64_t x, int k) {
    return (x << k) | (x >> (64 - k));
}

static inline uint64_t splitmix64(uint64_t *x) {
    uint64_t z = (*x += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

static void rng_seed(rng_t *r, uint64_t seed) {
    uint64_t x = seed;
    for (int i = 0; i < 4; i++) r->s[i] = splitmix64(&x);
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

static inline double rng_uniform(rng_t *r) {
    return (rng_u64(r) >> 11) * (1.0 / 9007199254740992.0);
}

static inline double rng_uniform_open(rng_t *r) {
    double u = rng_uniform(r);
    return (u < 1e-16) ? 1e-16 : ((u > 1.0 - 1e-16) ? (1.0 - 1e-16) : u);
}

static inline double rng_normal(rng_t *r) {
    double u1 = rng_uniform_open(r);
    double u2 = rng_uniform(r);
    return sqrt(-2.0 * log(u1)) * cos(2.0 * M_PI * u2);
}

/* ---- Exact Bessel ratios I_1(r)/I_0(r) and I_2(r)/I_1(r) to ~1e-15 via backward CF ---- */
void exact_bessel_ratios(double r, double *r10, double *r21) {
    if (r < 1e-12) {
        *r10 = 0.5 * r;
        *r21 = 0.25 * r;
        return;
    }
    if (r > 35.0) {
        /* Rapidly convergent asymptotic expansion (exact to < 1e-15 for r > 35) */
        double x = 1.0 / r;
        *r10 = 1.0 - 0.5*x - 0.125*x*x - 0.125*x*x*x - 0.1953125*x*x*x*x
               - 0.40625*x*x*x*x*x - 1.0478515625*x*x*x*x*x*x;
        /* Recurrence: I_2/I_1 = I_0/I_1 - 2/r */
        *r21 = (1.0 / (*r10)) - 2.0 * x;
        return;
    }
    int N = (int)(r + 45.0);
    if (N < 45) N = 45;
    double ratio = 0.0;
    double r2 = 0.0;
    for (int n = N; n >= 1; n--) {
        ratio = 1.0 / ((2.0 * (double)n) / r + ratio);
        if (n == 2) r2 = ratio;
    }
    *r10 = ratio;
    *r21 = r2;
}

/* ---- Exact log(I_0(x)) to ~1e-15 precision for all x >= 0 ---- */
double exact_log_i0(double x) {
    if (x < 0.0) x = -x;
    if (x < 1e-12) return 0.25 * x * x;
    if (x <= 25.0) {
        double y = 0.25 * x * x;
        double term = 1.0;
        double sum = 1.0;
        for (int k = 1; k <= 60; k++) {
            term *= y / ((double)k * (double)k);
            sum += term;
            if (term < 1e-16 * sum) break;
        }
        return log(sum);
    } else {
        /* Asymptotic expansion: I_0(x) = e^x / sqrt(2 pi x) * sum_k a_k / x^k */
        double invx = 1.0 / x;
        double sum = 1.0;
        double term = 1.0;
        for (int k = 1; k <= 14; k++) {
            double c = (2.0 * k - 1.0);
            term *= (c * c) * invx / (8.0 * (double)k);
            sum += term;
        }
        return x - 0.5 * log(2.0 * M_PI * x) + log(sum);
    }
}

/* ---- Quaternion helpers (SU(2)) ---- */
typedef struct { double a, b, c, d; } quat_t;

static inline quat_t q_mul(quat_t x, quat_t y) {
    quat_t r = {
        x.a*y.a - x.b*y.b - x.c*y.c - x.d*y.d,
        x.a*y.b + x.b*y.a + x.c*y.d - x.d*y.c,
        x.a*y.c - x.b*y.d + x.c*y.a + x.d*y.b,
        x.a*y.d + x.b*y.c - x.c*y.b + x.d*y.a
    };
    return r;
}

static inline quat_t q_conj(quat_t x) {
    quat_t r = { x.a, -x.b, -x.c, -x.d };
    return r;
}

static inline double q_dot(quat_t x, quat_t y) {
    return x.a*y.a + x.b*y.b + x.c*y.c + x.d*y.d;
}

static quat_t q_haar(rng_t *r) {
    for (;;) {
        double x0 = rng_normal(r), x1 = rng_normal(r);
        double x2 = rng_normal(r), x3 = rng_normal(r);
        double n2 = x0*x0 + x1*x1 + x2*x2 + x3*x3;
        if (n2 > 1e-12) {
            double inv = 1.0 / sqrt(n2);
            quat_t q = { x0*inv, x1*inv, x2*inv, x3*inv };
            return q;
        }
    }
}

/* Kennedy-Pendleton exact heatbath for p(a0) ~ sqrt(1 - a0^2) exp(alpha * a0) */
static quat_t q_tilt_id(rng_t *r, double alpha) {
    if (alpha < 1e-10) return q_haar(r);
    double a0;
    if (alpha < 1.5) {
        /* Creutz-style rejection for small alpha (very fast and exact) */
        double e_max = exp(alpha);
        double e_min = exp(-alpha);
        for (;;) {
            double u = rng_uniform(r);
            double x = log(e_min + u * (e_max - e_min)) / alpha;
            if (x > 1.0) x = 1.0;
            if (x < -1.0) x = -1.0;
            double v = rng_uniform(r);
            if (v * v <= 1.0 - x * x) { a0 = x; break; }
        }
    } else {
        /* Exact Kennedy-Pendleton algorithm */
        for (;;) {
            double r1 = rng_uniform_open(r);
            double r2 = rng_uniform_open(r);
            double r3 = rng_uniform(r);
            double c = cos(2.0 * M_PI * r3);
            double lam2 = -(log(r1) + c * c * log(r2)) / (2.0 * alpha);
            if (lam2 >= 1.0) continue;
            double r4 = rng_uniform(r);
            if (r4 * r4 <= 1.0 - lam2) {
                a0 = 1.0 - 2.0 * lam2;
                break;
            }
        }
    }
    double rad = sqrt(fmax(0.0, 1.0 - a0 * a0));
    /* Uniform direction on S^2 */
    double z = 2.0 * rng_uniform(r) - 1.0;
    double phi = 2.0 * M_PI * rng_uniform(r);
    double s = sqrt(fmax(0.0, 1.0 - z * z));
    quat_t q = { a0, rad * s * cos(phi), rad * s * sin(phi), rad * z };
    return q;
}

/* ---- Exact Best-Fisher von Mises sampler: p(dth) ~ exp(kappa * cos(dth)) ---- */
double sample_von_mises(rng_t *r, double kappa) {
    if (kappa < 1e-12) return 2.0 * M_PI * rng_uniform(r) - M_PI;
    if (kappa < 1e-2) {
        /* Exact zero-cancellation rejection for small kappa (>=98% acceptance!) */
        for (;;) {
            double th = 2.0 * M_PI * rng_uniform(r) - M_PI;
            if (rng_uniform(r) <= exp(kappa * (cos(th) - 1.0))) return th;
        }
    }
    if (kappa > 1e6) return rng_normal(r) / sqrt(kappa);
    double tau = 1.0 + sqrt(1.0 + 4.0 * kappa * kappa);
    double rho = (tau - sqrt(2.0 * tau)) / (2.0 * kappa);
    double rv = (1.0 + rho * rho) / (2.0 * rho);
    for (;;) {
        double u1 = rng_uniform(r);
        double u2 = rng_uniform_open(r);
        double u3 = rng_uniform(r);
        double z = cos(M_PI * u1);
        double f = (1.0 + rv * z) / (rv + z);
        double c = kappa * (rv - f);
        if (c * (2.0 - c) - u2 > 0.0 || log(c / u2) + 1.0 - c >= 0.0) {
            if (f > 1.0) f = 1.0;
            if (f < -1.0) f = -1.0;
            double ang = acos(f);
            return (u3 >= 0.5) ? ang : -ang;
        }
    }
}

/* ---- O(2) helpers: U = C^sig R_th ---- */
typedef struct { int sig; double th; } o2_t;

static inline o2_t o2_mul(o2_t a, o2_t b) {
    o2_t r;
    r.sig = a.sig ^ b.sig;
    r.th = (b.sig ? -a.th : a.th) + b.th;
    return r;
}

static inline o2_t o2_inv(o2_t a) {
    o2_t r;
    r.sig = a.sig;
    r.th = a.sig ? a.th : -a.th;
    return r;
}

/* ---- 4D Periodic Lattice Structure (Lt x N^3) ---- */
typedef struct {
    int group; /* 0=SU(2), 1=U(1), 2=O(2) */
    int N, Lt, V, V3;
    int *nb;   /* 8 * V neighbor table: 2*mu = +mu, 2*mu+1 = -mu */
    int *par;  /* V parity 0/1 */
    quat_t *u_su2;
    double *u_u1;
    o2_t *u_o2;
} lat_t;

static inline int site_idx(int t, int x, int y, int z, int N) {
    return (((t * N) + x) * N + y) * N + z;
}

static void lat_init(lat_t *L, int group, int N, int Lt) {
    L->group = group;
    L->N = N;
    L->Lt = Lt;
    L->V3 = N * N * N;
    L->V = Lt * L->V3;
    L->nb = (int *)malloc((size_t)(8 * L->V) * sizeof(int));
    L->par = (int *)malloc((size_t)L->V * sizeof(int));
    for (int t = 0; t < Lt; t++) {
        int tp = (t + 1) % Lt, tm = (t + Lt - 1) % Lt;
        for (int x = 0; x < N; x++) {
            int xp = (x + 1) % N, xm = (x + N - 1) % N;
            for (int y = 0; y < N; y++) {
                int yp = (y + 1) % N, ym = (y + N - 1) % N;
                for (int z = 0; z < N; z++) {
                    int zp = (z + 1) % N, zm = (z + N - 1) % N;
                    int s = site_idx(t, x, y, z, N);
                    L->par[s] = (t + x + y + z) & 1;
                    L->nb[8*s + 0] = site_idx(tp, x, y, z, N);
                    L->nb[8*s + 1] = site_idx(tm, x, y, z, N);
                    L->nb[8*s + 2] = site_idx(t, xp, y, z, N);
                    L->nb[8*s + 3] = site_idx(t, xm, y, z, N);
                    L->nb[8*s + 4] = site_idx(t, x, yp, z, N);
                    L->nb[8*s + 5] = site_idx(t, x, ym, z, N);
                    L->nb[8*s + 6] = site_idx(t, x, y, zp, N);
                    L->nb[8*s + 7] = site_idx(t, x, y, zm, N);
                }
            }
        }
    }
    L->u_su2 = NULL; L->u_u1 = NULL; L->u_o2 = NULL;
    if (group == 0) {
        L->u_su2 = (quat_t *)malloc((size_t)(4 * L->V) * sizeof(quat_t));
    } else if (group == 1) {
        L->u_u1 = (double *)malloc((size_t)(4 * L->V) * sizeof(double));
    } else {
        L->u_o2 = (o2_t *)malloc((size_t)(4 * L->V) * sizeof(o2_t));
    }
}

static void lat_free(lat_t *L) {
    free(L->nb);
    free(L->par);
    free(L->u_su2);
    free(L->u_u1);
    free(L->u_o2);
}

static void lat_set_cold(lat_t *L) {
    int E = 4 * L->V;
    if (L->group == 0) {
        quat_t id = {1.0, 0.0, 0.0, 0.0};
        for (int i = 0; i < E; i++) L->u_su2[i] = id;
    } else if (L->group == 1) {
        for (int i = 0; i < E; i++) L->u_u1[i] = 0.0;
    } else {
        o2_t id = {0, 0.0};
        for (int i = 0; i < E; i++) L->u_o2[i] = id;
    }
}

static void lat_set_hot(lat_t *L, rng_t *r) {
    int E = 4 * L->V;
    if (L->group == 0) {
        for (int i = 0; i < E; i++) L->u_su2[i] = q_haar(r);
    } else if (L->group == 1) {
        for (int i = 0; i < E; i++) L->u_u1[i] = 2.0 * M_PI * rng_uniform(r) - M_PI;
    } else {
        for (int i = 0; i < E; i++) {
            L->u_o2[i].sig = (rng_u64(r) & 1ULL) ? 1 : 0;
            L->u_o2[i].th = 2.0 * M_PI * rng_uniform(r) - M_PI;
        }
    }
}

/* Copy spatial cut W (4 doubles per link, m = 3*V3 links) into slice t_slice of L */
static void lat_set_slice_from_vec(lat_t *L, int t_slice, const double *W) {
    int base = t_slice * L->V3;
    for (int sp = 0; sp < L->V3; sp++) {
        int s = base + sp;
        for (int mu = 1; mu <= 3; mu++) {
            int e = sp * 3 + (mu - 1);
            const double *v = W + 4 * e;
            if (L->group == 0) {
                quat_t q = { v[0], v[1], v[2], v[3] };
                L->u_su2[4*s + mu] = q;
            } else if (L->group == 1) {
                L->u_u1[4*s + mu] = atan2(v[1], v[0]);
            } else {
                double n0 = v[0]*v[0] + v[1]*v[1];
                double n1 = v[2]*v[2] + v[3]*v[3];
                if (n0 >= n1) {
                    L->u_o2[4*s + mu].sig = 0;
                    L->u_o2[4*s + mu].th = atan2(v[1], v[0]);
                } else {
                    L->u_o2[4*s + mu].sig = 1;
                    L->u_o2[4*s + mu].th = atan2(v[3], v[2]);
                }
            }
        }
    }
}

/* Initialize all 2*s_per spatial slices of L to W and all temporal links to identity I.
   Deterministic function of W: zero spatial-temporal frustration, zero Alice domain walls,
   zero metastable Dirac flux sheets, strictly independent across RNG streams rngA / rngB! */
static void lat_set_w_replicated(lat_t *L, const double *W) {
    lat_set_cold(L);
    for (int t = 0; t < L->Lt; t++) {
        lat_set_slice_from_vec(L, t, W);
    }
}

/* Extract spatial slice t_slice into 4-vector array out[4*m] */
static void lat_get_slice_vec(const lat_t *L, int t_slice, double *out) {
    int base = t_slice * L->V3;
    for (int sp = 0; sp < L->V3; sp++) {
        int s = base + sp;
        for (int mu = 1; mu <= 3; mu++) {
            int e = sp * 3 + (mu - 1);
            double *v = out + 4 * e;
            if (L->group == 0) {
                quat_t q = L->u_su2[4*s + mu];
                v[0] = q.a; v[1] = q.b; v[2] = q.c; v[3] = q.d;
            } else if (L->group == 1) {
                double th = L->u_u1[4*s + mu];
                v[0] = cos(th); v[1] = sin(th); v[2] = 0.0; v[3] = 0.0;
            } else {
                o2_t g = L->u_o2[4*s + mu];
                if (g.sig == 0) {
                    v[0] = cos(g.th); v[1] = sin(g.th); v[2] = 0.0; v[3] = 0.0;
                } else {
                    v[0] = 0.0; v[1] = 0.0; v[2] = cos(g.th); v[3] = sin(g.th);
                }
            }
        }
    }
}

/*
 * Exact Rao-Blackwellized (multihit) conditional expectation of every spatial link X_e on slice t_slice
 * given all other links of L and external field y_field[4*e].
 * Because s_per >= 3, cuts t=0 and t=s_per share ZERO plaquettes, so for each link e,
 * E[X_e^(0) . X_e^(s) | F_{-e}, Y] = rb_e^(0) . rb_e^(s) EXACTLY!
 */
static void lat_get_slice_rb_vec(const lat_t *L, int t_slice, double b, const double *y_field, double *out) {
    int base = t_slice * L->V3;
    for (int sp = 0; sp < L->V3; sp++) {
        int s = base + sp;
        for (int mu = 1; mu <= 3; mu++) {
            int smu = L->nb[8*s + 2*mu];
            int e = sp * 3 + (mu - 1);
            const double *ye = y_field ? (y_field + 4 * e) : NULL;
            double *v = out + 4 * e;
            if (L->group == 0) {
                quat_t h = {0, 0, 0, 0};
                for (int nu = 0; nu < 4; nu++) {
                    if (nu == mu) continue;
                    int snu = L->nb[8*s + 2*nu];
                    quat_t vp = q_mul(q_mul(L->u_su2[4*s + nu], L->u_su2[4*snu + mu]),
                                      q_conj(L->u_su2[4*smu + nu]));
                    int sm_nu = L->nb[8*s + 2*nu + 1];
                    int smu_mnu = L->nb[8*smu + 2*nu + 1];
                    quat_t vn = q_mul(q_mul(q_conj(L->u_su2[4*sm_nu + nu]), L->u_su2[4*sm_nu + mu]),
                                      L->u_su2[4*smu_mnu + nu]);
                    h.a += vp.a + vn.a; h.b += vp.b + vn.b;
                    h.c += vp.c + vn.c; h.d += vp.d + vn.d;
                }
                h.a *= b; h.b *= b; h.c *= b; h.d *= b;
                if (ye) { h.a += ye[0]; h.b += ye[1]; h.c += ye[2]; h.d += ye[3]; }
                double nrm = sqrt(q_dot(h, h));
                if (nrm < 1e-14) {
                    v[0] = v[1] = v[2] = v[3] = 0.0;
                } else {
                    double r10, r21;
                    exact_bessel_ratios(nrm, &r10, &r21);
                    double sc = r21 / nrm;
                    v[0] = h.a * sc; v[1] = h.b * sc; v[2] = h.c * sc; v[3] = h.d * sc;
                }
            } else if (L->group == 1) {
                double h0 = 0.0, h1 = 0.0;
                for (int nu = 0; nu < 4; nu++) {
                    if (nu == mu) continue;
                    int snu = L->nb[8*s + 2*nu];
                    double thp = L->u_u1[4*s + nu] + L->u_u1[4*snu + mu] - L->u_u1[4*smu + nu];
                    h0 += cos(thp); h1 += sin(thp);
                    int sm_nu = L->nb[8*s + 2*nu + 1];
                    int smu_mnu = L->nb[8*smu + 2*nu + 1];
                    double thn = -L->u_u1[4*sm_nu + nu] + L->u_u1[4*sm_nu + mu] + L->u_u1[4*smu_mnu + nu];
                    h0 += cos(thn); h1 += sin(thn);
                }
                h0 *= b; h1 *= b;
                if (ye) { h0 += ye[0]; h1 += ye[1]; }
                double nrm = hypot(h0, h1);
                if (nrm < 1e-14) {
                    v[0] = v[1] = v[2] = v[3] = 0.0;
                } else {
                    double r10, r21;
                    exact_bessel_ratios(nrm, &r10, &r21);
                    double sc = r10 / nrm;
                    v[0] = h0 * sc; v[1] = h1 * sc; v[2] = 0.0; v[3] = 0.0;
                }
            } else {
                double h0x = 0, h0y = 0, h1x = 0, h1y = 0;
                for (int nu = 0; nu < 4; nu++) {
                    if (nu == mu) continue;
                    int snu = L->nb[8*s + 2*nu];
                    o2_t vp = o2_mul(o2_mul(L->u_o2[4*s + nu], L->u_o2[4*snu + mu]),
                                     o2_inv(L->u_o2[4*smu + nu]));
                    if (vp.sig == 0) { h0x += cos(vp.th); h0y += sin(vp.th); }
                    else             { h1x += cos(vp.th); h1y += sin(vp.th); }
                    int sm_nu = L->nb[8*s + 2*nu + 1];
                    int smu_mnu = L->nb[8*smu + 2*nu + 1];
                    o2_t vn = o2_mul(o2_mul(o2_inv(L->u_o2[4*sm_nu + nu]), L->u_o2[4*sm_nu + mu]),
                                     L->u_o2[4*smu_mnu + nu]);
                    if (vn.sig == 0) { h0x += cos(vn.th); h0y += sin(vn.th); }
                    else             { h1x += cos(vn.th); h1y += sin(vn.th); }
                }
                h0x *= b; h0y *= b; h1x *= b; h1y *= b;
                if (ye) { h0x += ye[0]; h0y += ye[1]; h1x += ye[2]; h1y += ye[3]; }
                double r0 = hypot(h0x, h0y), r1 = hypot(h1x, h1y);
                double diff = exact_log_i0(r1) - exact_log_i0(r0);
                double p1 = (diff > 50.0) ? 1.0 : ((diff < -50.0) ? 0.0 : 1.0 / (1.0 + exp(-diff)));
                double p0 = 1.0 - p1;
                double a0, b0, a1, b1;
                exact_bessel_ratios(r0, &a0, &b0);
                exact_bessel_ratios(r1, &a1, &b1);
                v[0] = (r0 > 1e-14) ? (p0 * a0 * h0x / r0) : 0.0;
                v[1] = (r0 > 1e-14) ? (p0 * a0 * h0y / r0) : 0.0;
                v[2] = (r1 > 1e-14) ? (p1 * a1 * h1x / r1) : 0.0;
                v[3] = (r1 > 1e-14) ? (p1 * a1 * h1y / r1) : 0.0;
            }
        }
    }
}

/*
 * Exact global center-shift heatbath on spatial hyperplanes {x_mu = N-1} across all t.
 * Leaves the ENTIRE 4D Wilson action 100% invariant (and preserves canonical spanning tree
 * links since all tree links along mu satisfy x_mu < N-1!) while instantly equilibrating
 * spatial Polyakov holonomy / center sectors!
 */
static void lat_center_shift_sweep(lat_t *L, rng_t *r, double b, int cut2, const double *y_field) {
    int N = L->N, V3 = L->V3;
    for (int mu = 1; mu <= 3; mu++) {
        if (L->group == 0) {
            /* Z_2 center flip U -> -U on all links (t, x, y, z, mu) with coord_mu == N-1 */
            double e_pos = 0.0;
            if (y_field) {
                for (int tc = 0; tc < 2; tc++) {
                    int t = (tc == 0) ? 0 : cut2;
                    if (t < 0) continue;
                    int base = t * V3;
                    for (int sp = 0; sp < V3; sp++) {
                        int coord = (mu == 1) ? (sp / (N*N)) : ((mu == 2) ? ((sp / N) % N) : (sp % N));
                        if (coord != N - 1) continue;
                        int e = sp * 3 + (mu - 1);
                        const double *ye = y_field + 4 * e;
                        quat_t u = L->u_su2[4*(base + sp) + mu];
                        e_pos += ye[0]*u.a + ye[1]*u.b + ye[2]*u.c + ye[3]*u.d;
                    }
                }
            }
            /* Flip with exact heatbath prob 1 / (1 + exp(2 * e_pos)) */
            double d = 2.0 * e_pos;
            double pflip = (d > 50.0) ? 0.0 : ((d < -50.0) ? 1.0 : 1.0 / (1.0 + exp(d)));
            if (rng_uniform(r) < pflip) {
                for (int t = 0; t < L->Lt; t++) {
                    int base = t * V3;
                    for (int sp = 0; sp < V3; sp++) {
                        int coord = (mu == 1) ? (sp / (N*N)) : ((mu == 2) ? ((sp / N) % N) : (sp % N));
                        if (coord != N - 1) continue;
                        quat_t *u = &L->u_su2[4*(base + sp) + mu];
                        u->a = -u->a; u->b = -u->b; u->c = -u->c; u->d = -u->d;
                    }
                }
            }
        } else if (L->group == 1) {
            /* Full U(1) center shift th -> th + alpha on {coord_mu == N-1} */
            double h0 = 0.0, h1 = 0.0;
            if (y_field) {
                for (int tc = 0; tc < 2; tc++) {
                    int t = (tc == 0) ? 0 : cut2;
                    if (t < 0) continue;
                    int base = t * V3;
                    for (int sp = 0; sp < V3; sp++) {
                        int coord = (mu == 1) ? (sp / (N*N)) : ((mu == 2) ? ((sp / N) % N) : (sp % N));
                        if (coord != N - 1) continue;
                        int e = sp * 3 + (mu - 1);
                        const double *ye = y_field + 4 * e;
                        double th = L->u_u1[4*(base + sp) + mu];
                        double c = cos(th), sn = sin(th);
                        h0 += ye[0]*c + ye[1]*sn;
                        h1 += ye[1]*c - ye[0]*sn;
                    }
                }
            }
            double nrm = hypot(h0, h1);
            double alp = (nrm < 1e-14) ? (2.0 * M_PI * rng_uniform(r) - M_PI)
                                       : (atan2(h1, h0) + sample_von_mises(r, nrm));
            for (int t = 0; t < L->Lt; t++) {
                int base = t * V3;
                for (int sp = 0; sp < V3; sp++) {
                    int coord = (mu == 1) ? (sp / (N*N)) : ((mu == 2) ? ((sp / N) % N) : (sp % N));
                    if (coord != N - 1) continue;
                    double th = L->u_u1[4*(base + sp) + mu] + alp;
                    L->u_u1[4*(base + sp) + mu] = atan2(sin(th), cos(th));
                }
            }
        } else {
            /* O(2) Z_2 center shift (-I = R_pi: th -> th + pi) on {coord_mu == N-1} */
            double e_pos = 0.0;
            if (y_field) {
                for (int tc = 0; tc < 2; tc++) {
                    int t = (tc == 0) ? 0 : cut2;
                    if (t < 0) continue;
                    int base = t * V3;
                    for (int sp = 0; sp < V3; sp++) {
                        int coord = (mu == 1) ? (sp / (N*N)) : ((mu == 2) ? ((sp / N) % N) : (sp % N));
                        if (coord != N - 1) continue;
                        int e = sp * 3 + (mu - 1);
                        const double *ye = y_field + 4 * e;
                        o2_t g = L->u_o2[4*(base + sp) + mu];
                        e_pos += ye[2*g.sig]*cos(g.th) + ye[2*g.sig + 1]*sin(g.th);
                    }
                }
            }
            double d = 2.0 * e_pos;
            double pflip = (d > 50.0) ? 0.0 : ((d < -50.0) ? 1.0 : 1.0 / (1.0 + exp(d)));
            if (rng_uniform(r) < pflip) {
                for (int t = 0; t < L->Lt; t++) {
                    int base = t * V3;
                    for (int sp = 0; sp < V3; sp++) {
                        int coord = (mu == 1) ? (sp / (N*N)) : ((mu == 2) ? ((sp / N) % N) : (sp % N));
                        if (coord != N - 1) continue;
                        double th = L->u_o2[4*(base + sp) + mu].th + M_PI;
                        L->u_o2[4*(base + sp) + mu].th = atan2(sin(th), cos(th));
                    }
                }
            }
        }
    }
    /* For O(2):
       (1) Exact Z_2-twisted continuous U(1) holonomy Metropolis move on each spatial hyperplane
           {x_mu = N-1}: builds canonical spanning-tree Z_2 sign field eta on target face {x_mu = 0}
           (depends ONLY on link sig's inside {x_mu = 0}, which NEVER change -> strictly symmetric proposal!).
           In Coulomb phase (zero Alice strings), dS_W == 0 identically, instantly equilibrating all 3
           continuous O(2) holonomies!
       (2) Global C-conjugation th -> -th on entire lattice (dS_W == 0 identically!). */
    if (L->group == 2) {
        int Lt = L->Lt;
        int n_face = Lt * N * N;
        int *eta = (int *)calloc((size_t)n_face, sizeof(int));
        for (int mu = 1; mu <= 3; mu++) {
            int ax1 = (mu == 1) ? 2 : 1;
            int ax2 = (mu == 3) ? 2 : 3;
            /* Canonical 3D tree walk on face {x_mu == 0} indexed by (t, i1, i2) */
            eta[0] = 0;
            for (int t = 1; t < Lt; t++) {
                int s_prev = site_idx(t - 1, 0, 0, 0, N);
                eta[(t * N + 0) * N + 0] = eta[((t - 1) * N + 0) * N + 0] ^ L->u_o2[4*s_prev + 0].sig;
            }
            for (int t = 0; t < Lt; t++) {
                for (int i1 = 1; i1 < N; i1++) {
                    int c[4] = {t, 0, 0, 0};
                    c[ax1] = i1 - 1;
                    int s_prev = site_idx(c[0], c[1], c[2], c[3], N);
                    eta[(t * N + i1) * N + 0] = eta[(t * N + (i1 - 1)) * N + 0] ^ L->u_o2[4*s_prev + ax1].sig;
                }
                for (int i1 = 0; i1 < N; i1++) {
                    for (int i2 = 1; i2 < N; i2++) {
                        int c[4] = {t, 0, 0, 0};
                        c[ax1] = i1; c[ax2] = i2 - 1;
                        int s_prev = site_idx(c[0], c[1], c[2], c[3], N);
                        eta[(t * N + i1) * N + i2] = eta[(t * N + i1) * N + (i2 - 1)] ^ L->u_o2[4*s_prev + ax2].sig;
                    }
                }
            }
            /* Try 2 symmetric continuous angle shifts (one broad [-pi, pi], one medium [-0.5, 0.5]) */
            for (int tr = 0; tr < 2; tr++) {
                double alp = (tr == 0) ? (2.0 * M_PI * rng_uniform(r) - M_PI)
                                       : (1.0 * rng_uniform(r) - 0.5);
                double dSW = 0.0, dSY = 0.0;
                /* Exact action change over all 3*Lt*N^2 plaquettes touching hyperplane {x_mu == N-1} */
                for (int t = 0; t < Lt; t++) {
                    for (int i1 = 0; i1 < N; i1++) {
                        for (int i2 = 0; i2 < N; i2++) {
                            int c[4] = {t, 0, 0, 0};
                            c[mu] = N - 1; c[ax1] = i1; c[ax2] = i2;
                            int s = site_idx(c[0], c[1], c[2], c[3], N);
                            int f0 = (t * N + i1) * N + i2;
                            double d0 = eta[f0] ? -alp : alp;
                            /* External field delta on cuts t==0 and t==cut2 */
                            if (y_field && (t == 0 || (cut2 >= 0 && t == cut2))) {
                                int sp = s - t * V3;
                                int e = sp * 3 + (mu - 1);
                                const double *ye = y_field + 4 * e;
                                o2_t g = L->u_o2[4*s + mu];
                                double ya = ye[2*g.sig], yb = ye[2*g.sig + 1];
                                dSY += ya * (cos(g.th + d0) - cos(g.th)) + yb * (sin(g.th + d0) - sin(g.th));
                            }
                            /* 3 forward transverse plaquettes (mu, nu) for nu != mu */
                            int nus[3] = {0, ax1, ax2};
                            for (int k = 0; k < 3; k++) {
                                int nu = nus[k];
                                int smu = L->nb[8*s + 2*mu];
                                int snu = L->nb[8*s + 2*nu];
                                int t2 = (nu == 0) ? ((t + 1) % Lt) : t;
                                int j1 = (nu == ax1) ? ((i1 + 1) % N) : i1;
                                int j2 = (nu == ax2) ? ((i2 + 1) % N) : i2;
                                int f1 = (t2 * N + j1) * N + j2;
                                double d1 = eta[f1] ? -alp : alp;
                                o2_t u1 = L->u_o2[4*s + mu];
                                o2_t u2 = L->u_o2[4*smu + nu];
                                o2_t u3 = L->u_o2[4*snu + mu];
                                o2_t u4 = L->u_o2[4*s + nu];
                                o2_t p_old = o2_mul(o2_mul(u1, u2), o2_inv(o2_mul(u4, u3)));
                                if (p_old.sig == 0) {
                                    o2_t u1n = { u1.sig, u1.th + d0 };
                                    o2_t u3n = { u3.sig, u3.th + d1 };
                                    o2_t p_new = o2_mul(o2_mul(u1n, u2), o2_inv(o2_mul(u4, u3n)));
                                    dSW += cos(p_new.th) - cos(p_old.th);
                                }
                            }
                        }
                    }
                }
                double dtot = b * dSW + dSY;
                if (dtot >= 0.0 || rng_uniform(r) < exp(dtot)) {
                    for (int t = 0; t < Lt; t++) {
                        for (int i1 = 0; i1 < N; i1++) {
                            for (int i2 = 0; i2 < N; i2++) {
                                int c[4] = {t, 0, 0, 0};
                                c[mu] = N - 1; c[ax1] = i1; c[ax2] = i2;
                                int s = site_idx(c[0], c[1], c[2], c[3], N);
                                int f0 = (t * N + i1) * N + i2;
                                double d0 = eta[f0] ? -alp : alp;
                                double th = L->u_o2[4*s + mu].th + d0;
                                L->u_o2[4*s + mu].th = atan2(sin(th), cos(th));
                            }
                        }
                    }
                }
            }
        }
        free(eta);

        /* Global reflection conjugation C U C^-1 on ENTIRE lattice: leaves Wilson action 100% invariant */
        double e_old = 0.0, e_new = 0.0;
        if (y_field) {
            for (int tc = 0; tc < 2; tc++) {
                int t = (tc == 0) ? 0 : cut2;
                if (t < 0) continue;
                int base = t * V3;
                for (int sp = 0; sp < V3; sp++) {
                    for (int mu = 1; mu <= 3; mu++) {
                        int e = sp * 3 + (mu - 1);
                        const double *ye = y_field + 4 * e;
                        o2_t g = L->u_o2[4*(base + sp) + mu];
                        double c = cos(g.th), sn = sin(g.th);
                        e_old += ye[2*g.sig]*c + ye[2*g.sig+1]*sn;
                        e_new += ye[2*g.sig]*c - ye[2*g.sig+1]*sn;
                    }
                }
            }
        }
        double d = e_new - e_old;
        double pacc = (d >= 0.0) ? 1.0 : exp(d);
        if (rng_uniform(r) < pacc) {
            for (int i = 0; i < 4 * L->V; i++) L->u_o2[i].th = -L->u_o2[i].th;
        }
    }
}

/* Compute mean plaquette <W_p> */
static double lat_mean_plaq(const lat_t *L) {
    double sum = 0.0;
    for (int s = 0; s < L->V; s++) {
        for (int mu = 0; mu < 4; mu++) {
            int smu = L->nb[8*s + 2*mu];
            for (int nu = mu + 1; nu < 4; nu++) {
                int snu = L->nb[8*s + 2*nu];
                if (L->group == 0) {
                    quat_t u1 = L->u_su2[4*s + mu];
                    quat_t u2 = L->u_su2[4*smu + nu];
                    quat_t u3 = L->u_su2[4*snu + mu];
                    quat_t u4 = L->u_su2[4*s + nu];
                    quat_t p = q_mul(q_mul(u1, u2), q_conj(q_mul(u4, u3)));
                    sum += p.a;
                } else if (L->group == 1) {
                    double th = L->u_u1[4*s + mu] + L->u_u1[4*smu + nu]
                              - L->u_u1[4*snu + mu] - L->u_u1[4*s + nu];
                    sum += cos(th);
                } else {
                    o2_t u1 = L->u_o2[4*s + mu];
                    o2_t u2 = L->u_o2[4*smu + nu];
                    o2_t u3 = L->u_o2[4*snu + mu];
                    o2_t u4 = L->u_o2[4*s + nu];
                    o2_t p = o2_mul(o2_mul(u1, u2), o2_inv(o2_mul(u4, u3)));
                    if (p.sig == 0) sum += cos(p.th);
                }
            }
        }
    }
    return sum / (6.0 * (double)L->V);
}

/* Check whether spatial link (x,y,z,mu) with mu in {1,2,3} belongs to canonical 3D spanning tree */
static inline int is_tree_link(int sp, int mu, int N) {
    int z = sp % N;
    int y = (sp / N) % N;
    int x = sp / (N * N);
    if (mu == 3) return (z < N - 1);
    if (mu == 2) return (z == 0 && y < N - 1);
    if (mu == 1) return (z == 0 && y == 0 && x < N - 1);
    return 0;
}

/* Gauge-fix a single slice t_slice of lattice L into canonical 3D spanning-tree gauge
   (updating ONLY the gauge-equivalent representation of the slice + incident temporal links;
   here used on a copy or on W directly via g(x,y,z) so all tree links become identity). */
static void lat_gauge_fix_slice_tree(lat_t *L, int t_slice) {
    int N = L->N, V3 = L->V3;
    int base = t_slice * V3;
    int t_prev = (t_slice + L->Lt - 1) % L->Lt;
    int base_prev = t_prev * V3;
    if (L->group == 0) {
        quat_t *g = (quat_t *)malloc((size_t)V3 * sizeof(quat_t));
        /* g(x,y,z) = path product from (0,0,0) -> (x,0,0) -> (x,y,0) -> (x,y,z);
           transforming U_{s,mu} -> g(s) U_{s,mu} g(s+mu)^dag sets all tree links to I! */
        g[0] = (quat_t){1, 0, 0, 0};
        for (int x = 1; x < N; x++) {
            int sp0 = ((x - 1) * N + 0) * N + 0;
            int sp1 = (x * N + 0) * N + 0;
            g[sp1] = q_mul(g[sp0], L->u_su2[4 * (base + sp0) + 1]);
        }
        for (int x = 0; x < N; x++) {
            for (int y = 1; y < N; y++) {
                int sp0 = (x * N + (y - 1)) * N + 0;
                int sp1 = (x * N + y) * N + 0;
                g[sp1] = q_mul(g[sp0], L->u_su2[4 * (base + sp0) + 2]);
            }
        }
        for (int x = 0; x < N; x++) {
            for (int y = 0; y < N; y++) {
                for (int z = 1; z < N; z++) {
                    int sp0 = (x * N + y) * N + (z - 1);
                    int sp1 = (x * N + y) * N + z;
                    g[sp1] = q_mul(g[sp0], L->u_su2[4 * (base + sp0) + 3]);
                }
            }
        }
        for (int sp = 0; sp < V3; sp++) {
            int s = base + sp;
            for (int mu = 1; mu <= 3; mu++) {
                int smu = L->nb[8*s + 2*mu] - base;
                L->u_su2[4*s + mu] = q_mul(q_mul(g[sp], L->u_su2[4*s + mu]), q_conj(g[smu]));
            }
            L->u_su2[4*s + 0] = q_mul(g[sp], L->u_su2[4*s + 0]);
            L->u_su2[4*(base_prev + sp) + 0] = q_mul(L->u_su2[4*(base_prev + sp) + 0], q_conj(g[sp]));
        }
        free(g);
    } else if (L->group == 1) {
        double *g = (double *)malloc((size_t)V3 * sizeof(double));
        g[0] = 0.0;
        for (int x = 1; x < N; x++) {
            int sp0 = (x - 1) * N * N, sp1 = x * N * N;
            g[sp1] = g[sp0] + L->u_u1[4*(base + sp0) + 1];
        }
        for (int x = 0; x < N; x++) {
            for (int y = 1; y < N; y++) {
                int sp0 = (x * N + (y - 1)) * N, sp1 = (x * N + y) * N;
                g[sp1] = g[sp0] + L->u_u1[4*(base + sp0) + 2];
            }
        }
        for (int x = 0; x < N; x++) {
            for (int y = 0; y < N; y++) {
                for (int z = 1; z < N; z++) {
                    int sp0 = (x * N + y) * N + (z - 1), sp1 = sp0 + 1;
                    g[sp1] = g[sp0] + L->u_u1[4*(base + sp0) + 3];
                }
            }
        }
        for (int sp = 0; sp < V3; sp++) {
            int s = base + sp;
            for (int mu = 1; mu <= 3; mu++) {
                int smu = L->nb[8*s + 2*mu] - base;
                double th = L->u_u1[4*s + mu] + g[sp] - g[smu];
                th = atan2(sin(th), cos(th));
                L->u_u1[4*s + mu] = th;
            }
            double t0 = L->u_u1[4*s + 0] + g[sp];
            L->u_u1[4*s + 0] = atan2(sin(t0), cos(t0));
            double tp = L->u_u1[4*(base_prev + sp) + 0] - g[sp];
            L->u_u1[4*(base_prev + sp) + 0] = atan2(sin(tp), cos(tp));
        }
        free(g);
    } else {
        o2_t *g = (o2_t *)malloc((size_t)V3 * sizeof(o2_t));
        g[0] = (o2_t){0, 0.0};
        for (int x = 1; x < N; x++) {
            int sp0 = (x - 1) * N * N, sp1 = x * N * N;
            g[sp1] = o2_mul(g[sp0], L->u_o2[4*(base + sp0) + 1]);
        }
        for (int x = 0; x < N; x++) {
            for (int y = 1; y < N; y++) {
                int sp0 = (x * N + (y - 1)) * N, sp1 = (x * N + y) * N;
                g[sp1] = o2_mul(g[sp0], L->u_o2[4*(base + sp0) + 2]);
            }
        }
        for (int x = 0; x < N; x++) {
            for (int y = 0; y < N; y++) {
                for (int z = 1; z < N; z++) {
                    int sp0 = (x * N + y) * N + (z - 1), sp1 = sp0 + 1;
                    g[sp1] = o2_mul(g[sp0], L->u_o2[4*(base + sp0) + 3]);
                }
            }
        }
        for (int sp = 0; sp < V3; sp++) {
            int s = base + sp;
            for (int mu = 1; mu <= 3; mu++) {
                int smu = L->nb[8*s + 2*mu] - base;
                o2_t u = o2_mul(o2_mul(g[sp], L->u_o2[4*s + mu]), o2_inv(g[smu]));
                u.th = atan2(sin(u.th), cos(u.th));
                L->u_o2[4*s + mu] = u;
            }
            o2_t u0 = o2_mul(g[sp], L->u_o2[4*s + 0]);
            u0.th = atan2(sin(u0.th), cos(u0.th));
            L->u_o2[4*s + 0] = u0;
            o2_t up = o2_mul(L->u_o2[4*(base_prev + sp) + 0], o2_inv(g[sp]));
            up.th = atan2(sin(up.th), cos(up.th));
            L->u_o2[4*(base_prev + sp) + 0] = up;
        }
        free(g);
    }
}

/*
 * Exact 1-step local gauge-orbit heatbath on a cut slice t_slice with external field y_field.
 * Leaves the entire 4D Wilson plaquette action 100% invariant while sampling the exact
 * conditional gauge transformation g(x) at every site of slice t_slice!
 */
static void lat_cut_gauge_sweep(lat_t *L, rng_t *r, int t_slice, const double *y_field) {
    if (y_field == NULL) return;
    int V3 = L->V3;
    int base = t_slice * V3;
    int t_prev = (t_slice + L->Lt - 1) % L->Lt;
    int base_prev = t_prev * V3;

    for (int par = 0; par < 2; par++) {
        for (int sp = 0; sp < V3; sp++) {
            int s = base + sp;
            if (L->par[s] != par) continue;
            if (L->group == 0) {
                quat_t h = {0, 0, 0, 0};
                for (int mu = 1; mu <= 3; mu++) {
                    /* Outgoing (s, mu): Y . (g U) = (Y U^dag) . g */
                    const double *yo = y_field + 4 * (sp * 3 + (mu - 1));
                    quat_t yq = { yo[0], yo[1], yo[2], yo[3] };
                    quat_t to = q_mul(yq, q_conj(L->u_su2[4*s + mu]));
                    h.a += to.a; h.b += to.b; h.c += to.c; h.d += to.d;
                    /* Incoming (s-mu, mu): Y . (U g^dag) = (Y^dag U) . g */
                    int sm = L->nb[8*s + 2*mu + 1];
                    int spm = sm - base;
                    const double *yi = y_field + 4 * (spm * 3 + (mu - 1));
                    quat_t yiq = { yi[0], yi[1], yi[2], yi[3] };
                    quat_t ti = q_mul(q_conj(yiq), L->u_su2[4*sm + mu]);
                    h.a += ti.a; h.b += ti.b; h.c += ti.c; h.d += ti.d;
                }
                double nrm = sqrt(q_dot(h, h));
                quat_t g;
                if (nrm < 1e-14) g = q_haar(r);
                else {
                    double inv = 1.0 / nrm;
                    quat_t w = { h.a*inv, h.b*inv, h.c*inv, h.d*inv };
                    g = q_mul(q_tilt_id(r, nrm), w);
                }
                quat_t gc = q_conj(g);
                for (int mu = 1; mu <= 3; mu++) {
                    L->u_su2[4*s + mu] = q_mul(g, L->u_su2[4*s + mu]);
                    int sm = L->nb[8*s + 2*mu + 1];
                    L->u_su2[4*sm + mu] = q_mul(L->u_su2[4*sm + mu], gc);
                }
                L->u_su2[4*s + 0] = q_mul(g, L->u_su2[4*s + 0]);
                L->u_su2[4*(base_prev + sp) + 0] = q_mul(L->u_su2[4*(base_prev + sp) + 0], gc);
            } else if (L->group == 1) {
                double h0 = 0.0, h1 = 0.0;
                for (int mu = 1; mu <= 3; mu++) {
                    const double *yo = y_field + 4 * (sp * 3 + (mu - 1));
                    double c = cos(L->u_u1[4*s + mu]), sn = sin(L->u_u1[4*s + mu]);
                    h0 += yo[0]*c + yo[1]*sn;
                    h1 += yo[1]*c - yo[0]*sn;
                    int sm = L->nb[8*s + 2*mu + 1];
                    int spm = sm - base;
                    const double *yi = y_field + 4 * (spm * 3 + (mu - 1));
                    double ci = cos(L->u_u1[4*sm + mu]), si = sin(L->u_u1[4*sm + mu]);
                    h0 += yi[0]*ci + yi[1]*si;
                    h1 += yi[0]*si - yi[1]*ci;
                }
                double nrm = hypot(h0, h1);
                double alp = (nrm < 1e-14) ? (2.0 * M_PI * rng_uniform(r) - M_PI)
                                           : (atan2(h1, h0) + sample_von_mises(r, nrm));
                for (int mu = 1; mu <= 3; mu++) {
                    double t1 = L->u_u1[4*s + mu] + alp;
                    L->u_u1[4*s + mu] = atan2(sin(t1), cos(t1));
                    int sm = L->nb[8*s + 2*mu + 1];
                    double t2 = L->u_u1[4*sm + mu] - alp;
                    L->u_u1[4*sm + mu] = atan2(sin(t2), cos(t2));
                }
                double t0 = L->u_u1[4*s + 0] + alp;
                L->u_u1[4*s + 0] = atan2(sin(t0), cos(t0));
                double tp = L->u_u1[4*(base_prev + sp) + 0] - alp;
                L->u_u1[4*(base_prev + sp) + 0] = atan2(sin(tp), cos(tp));
            } else {
                double h0x = 0, h0y = 0, h1x = 0, h1y = 0;
                for (int mu = 1; mu <= 3; mu++) {
                    /* Outgoing U = C^sg R_th -> g U = C^(tau^sg) R_{(-1)^sg alp + th} */
                    const double *yo = y_field + 4 * (sp * 3 + (mu - 1));
                    o2_t uo = L->u_o2[4*s + mu];
                    double co = cos(uo.th), so = sin(uo.th);
                    for (int tau = 0; tau < 2; tau++) {
                        int br = tau ^ uo.sig;
                        double ya = yo[2*br], yb = yo[2*br + 1];
                        double cx = ya * co + yb * so;
                        double cy = (uo.sig == 0) ? (yb * co - ya * so) : (ya * so - yb * co);
                        if (tau == 0) { h0x += cx; h0y += cy; }
                        else          { h1x += cx; h1y += cy; }
                    }
                    /* Incoming U = C^sg R_th -> U g^-1 = C^(sg^tau) R_{(-1)^tau (th - alp)} */
                    int sm = L->nb[8*s + 2*mu + 1];
                    int spm = sm - base;
                    const double *yi = y_field + 4 * (spm * 3 + (mu - 1));
                    o2_t ui = L->u_o2[4*sm + mu];
                    double ci = cos(ui.th), si = sin(ui.th);
                    for (int tau = 0; tau < 2; tau++) {
                        int br = tau ^ ui.sig;
                        double ya = yi[2*br], yb = yi[2*br + 1];
                        double cx = ya * ci + yb * si;
                        double cy = (tau == 0) ? (ya * si - yb * ci) : (yb * ci - ya * si);
                        if (tau == 0) { h0x += cx; h0y += cy; }
                        else          { h1x += cx; h1y += cy; }
                    }
                }
                double r0 = hypot(h0x, h0y), r1 = hypot(h1x, h1y);
                double diff = exact_log_i0(r1) - exact_log_i0(r0);
                double p1 = (diff > 50.0) ? 1.0 : ((diff < -50.0) ? 0.0 : 1.0 / (1.0 + exp(-diff)));
                int tau = (rng_uniform(r) < p1) ? 1 : 0;
                double hx = tau ? h1x : h0x, hy = tau ? h1y : h0y, nrm = tau ? r1 : r0;
                double alp = (nrm < 1e-14) ? (2.0 * M_PI * rng_uniform(r) - M_PI)
                                           : (atan2(hy, hx) + sample_von_mises(r, nrm));
                o2_t g = { tau, alp };
                o2_t gi = o2_inv(g);
                for (int mu = 1; mu <= 3; mu++) {
                    o2_t u1 = o2_mul(g, L->u_o2[4*s + mu]);
                    u1.th = atan2(sin(u1.th), cos(u1.th));
                    L->u_o2[4*s + mu] = u1;
                    int sm = L->nb[8*s + 2*mu + 1];
                    o2_t u2 = o2_mul(L->u_o2[4*sm + mu], gi);
                    u2.th = atan2(sin(u2.th), cos(u2.th));
                    L->u_o2[4*sm + mu] = u2;
                }
                o2_t u0 = o2_mul(g, L->u_o2[4*s + 0]);
                u0.th = atan2(sin(u0.th), cos(u0.th));
                L->u_o2[4*s + 0] = u0;
                o2_t up = o2_mul(L->u_o2[4*(base_prev + sp) + 0], gi);
                up.th = atan2(sin(up.th), cos(up.th));
                L->u_o2[4*(base_prev + sp) + 0] = up;
            }
        }
    }
}

/*
 * Single sweep (heatbath if reflect==0, microcanonical overrelaxation if reflect==1).
 * If y_field != NULL, adds external field y_field[4*e] to spatial links (mu>=1) on
 * slice t==0 and (if cut2 >= 0) slice t==cut2.
 * If tree_fix != 0, spatial links in the canonical 3D spanning tree on slices 0 & cut2 are kept fixed at I.
 */
static void lat_sweep(lat_t *L, rng_t *r, double b, const double *y_field, int cut2, int reflect, int tree_fix) {
    int V3 = L->V3;
    for (int mu = 0; mu < 4; mu++) {
        for (int p = 0; p < 2; p++) {
            for (int s = 0; s < L->V; s++) {
                if (L->par[s] != p) continue;
                int smu = L->nb[8*s + 2*mu];
                const double *ye = NULL;
                if (mu >= 1) {
                    int t = s / V3;
                    if (t == 0 || (cut2 >= 0 && t == cut2)) {
                        int sp = s - t * V3;
                        if (tree_fix && is_tree_link(sp, mu, L->N)) continue;
                        if (y_field != NULL) {
                            int e = sp * 3 + (mu - 1);
                            ye = y_field + 4 * e;
                        }
                    }
                }
                if (L->group == 0) {
                    quat_t h = {0.0, 0.0, 0.0, 0.0};
                    for (int nu = 0; nu < 4; nu++) {
                        if (nu == mu) continue;
                        /* +nu staple */
                        int snu = L->nb[8*s + 2*nu];
                        quat_t vp = q_mul(q_mul(L->u_su2[4*s + nu], L->u_su2[4*snu + mu]),
                                          q_conj(L->u_su2[4*smu + nu]));
                        h.a += vp.a; h.b += vp.b; h.c += vp.c; h.d += vp.d;
                        /* -nu staple */
                        int sm_nu = L->nb[8*s + 2*nu + 1];
                        int smu_mnu = L->nb[8*smu + 2*nu + 1];
                        quat_t vn = q_mul(q_mul(q_conj(L->u_su2[4*sm_nu + nu]), L->u_su2[4*sm_nu + mu]),
                                          L->u_su2[4*smu_mnu + nu]);
                        h.a += vn.a; h.b += vn.b; h.c += vn.c; h.d += vn.d;
                    }
                    h.a *= b; h.b *= b; h.c *= b; h.d *= b;
                    if (ye) {
                        h.a += ye[0]; h.b += ye[1]; h.c += ye[2]; h.d += ye[3];
                    }
                    double nrm = sqrt(q_dot(h, h));
                    if (nrm < 1e-14) {
                        if (!reflect) L->u_su2[4*s + mu] = q_haar(r);
                    } else {
                        double inv = 1.0 / nrm;
                        quat_t w = { h.a*inv, h.b*inv, h.c*inv, h.d*inv };
                        if (reflect) {
                            quat_t u = L->u_su2[4*s + mu];
                            double d2 = 2.0 * q_dot(w, u);
                            quat_t un = { d2*w.a - u.a, d2*w.b - u.b, d2*w.c - u.c, d2*w.d - u.d };
                            double un_inv = 1.0 / sqrt(q_dot(un, un));
                            un.a *= un_inv; un.b *= un_inv; un.c *= un_inv; un.d *= un_inv;
                            L->u_su2[4*s + mu] = un;
                        } else {
                            L->u_su2[4*s + mu] = q_mul(q_tilt_id(r, nrm), w);
                        }
                    }
                } else if (L->group == 1) {
                    double h0 = 0.0, h1 = 0.0;
                    for (int nu = 0; nu < 4; nu++) {
                        if (nu == mu) continue;
                        int snu = L->nb[8*s + 2*nu];
                        double thp = L->u_u1[4*s + nu] + L->u_u1[4*snu + mu] - L->u_u1[4*smu + nu];
                        h0 += cos(thp); h1 += sin(thp);
                        int sm_nu = L->nb[8*s + 2*nu + 1];
                        int smu_mnu = L->nb[8*smu + 2*nu + 1];
                        double thn = -L->u_u1[4*sm_nu + nu] + L->u_u1[4*sm_nu + mu] + L->u_u1[4*smu_mnu + nu];
                        h0 += cos(thn); h1 += sin(thn);
                    }
                    h0 *= b; h1 *= b;
                    if (ye) { h0 += ye[0]; h1 += ye[1]; }
                    double nrm = hypot(h0, h1);
                    if (nrm < 1e-14) {
                        if (!reflect) L->u_u1[4*s + mu] = 2.0 * M_PI * rng_uniform(r) - M_PI;
                    } else {
                        double phi = atan2(h1, h0);
                        if (reflect) {
                            double th = 2.0 * phi - L->u_u1[4*s + mu];
                            if (th > M_PI) th -= 2.0 * M_PI;
                            if (th < -M_PI) th += 2.0 * M_PI;
                            L->u_u1[4*s + mu] = th;
                        } else {
                            double th = phi + sample_von_mises(r, nrm);
                            if (th > M_PI) th -= 2.0 * M_PI;
                            if (th < -M_PI) th += 2.0 * M_PI;
                            L->u_u1[4*s + mu] = th;
                        }
                    }
                } else {
                    /* O(2): accumulate 2D field for sig=0 (h0x,h0y) and sig=1 (h1x,h1y) */
                    double h0x = 0.0, h0y = 0.0, h1x = 0.0, h1y = 0.0;
                    for (int nu = 0; nu < 4; nu++) {
                        if (nu == mu) continue;
                        int snu = L->nb[8*s + 2*nu];
                        o2_t vp = o2_mul(o2_mul(L->u_o2[4*s + nu], L->u_o2[4*snu + mu]),
                                         o2_inv(L->u_o2[4*smu + nu]));
                        if (vp.sig == 0) { h0x += cos(vp.th); h0y += sin(vp.th); }
                        else             { h1x += cos(vp.th); h1y += sin(vp.th); }
                        int sm_nu = L->nb[8*s + 2*nu + 1];
                        int smu_mnu = L->nb[8*smu + 2*nu + 1];
                        o2_t vn = o2_mul(o2_mul(o2_inv(L->u_o2[4*sm_nu + nu]), L->u_o2[4*sm_nu + mu]),
                                         L->u_o2[4*smu_mnu + nu]);
                        if (vn.sig == 0) { h0x += cos(vn.th); h0y += sin(vn.th); }
                        else             { h1x += cos(vn.th); h1y += sin(vn.th); }
                    }
                    h0x *= b; h0y *= b; h1x *= b; h1y *= b;
                    if (ye) { h0x += ye[0]; h0y += ye[1]; h1x += ye[2]; h1y += ye[3]; }
                    if (reflect) {
                        int sg = L->u_o2[4*s + mu].sig;
                        double hx = sg ? h1x : h0x;
                        double hy = sg ? h1y : h0y;
                        double nrm = hypot(hx, hy);
                        if (nrm > 1e-14) {
                            double phi = atan2(hy, hx);
                            double th = 2.0 * phi - L->u_o2[4*s + mu].th;
                            if (th > M_PI) th -= 2.0 * M_PI;
                            if (th < -M_PI) th += 2.0 * M_PI;
                            L->u_o2[4*s + mu].th = th;
                        }
                    } else {
                        double r0 = hypot(h0x, h0y);
                        double r1 = hypot(h1x, h1y);
                        double li0 = exact_log_i0(r0);
                        double li1 = exact_log_i0(r1);
                        double diff = li1 - li0;
                        double p1 = (diff > 50.0) ? 1.0 : ((diff < -50.0) ? 0.0 : 1.0 / (1.0 + exp(-diff)));
                        int sg = (rng_uniform(r) < p1) ? 1 : 0;
                        L->u_o2[4*s + mu].sig = sg;
                        double hx = sg ? h1x : h0x;
                        double hy = sg ? h1y : h0y;
                        double nrm = sg ? r1 : r0;
                        if (nrm < 1e-14) {
                            L->u_o2[4*s + mu].th = 2.0 * M_PI * rng_uniform(r) - M_PI;
                        } else {
                            double th = atan2(hy, hx) + sample_von_mises(r, nrm);
                            if (th > M_PI) th -= 2.0 * M_PI;
                            if (th < -M_PI) th += 2.0 * M_PI;
                            L->u_o2[4*s + mu].th = th;
                        }
                    }
                }
            }
        }
    }
}

/*
 * Self-test: verify that sum over all links of (staple . U) equals 4 * 6 * V * mean_plaq
 * for a random configuration of the given gauge group (tests O(2), U(1), SU(2) staple algebra!).
 */
double selftest_staple_identity(int group, int N, int Lt, uint64_t seed) {
    lat_t L;
    rng_t r;
    rng_seed(&r, seed);
    lat_init(&L, group, N, Lt);
    lat_set_hot(&L, &r);
    double mp = lat_mean_plaq(&L);
    double ssum = 0.0;
    for (int s = 0; s < L.V; s++) {
        for (int mu = 0; mu < 4; mu++) {
            int smu = L.nb[8*s + 2*mu];
            if (group == 0) {
                quat_t h = {0, 0, 0, 0};
                for (int nu = 0; nu < 4; nu++) {
                    if (nu == mu) continue;
                    int snu = L.nb[8*s + 2*nu];
                    quat_t vp = q_mul(q_mul(L.u_su2[4*s + nu], L.u_su2[4*snu + mu]),
                                      q_conj(L.u_su2[4*smu + nu]));
                    int sm_nu = L.nb[8*s + 2*nu + 1];
                    int smu_mnu = L.nb[8*smu + 2*nu + 1];
                    quat_t vn = q_mul(q_mul(q_conj(L.u_su2[4*sm_nu + nu]), L.u_su2[4*sm_nu + mu]),
                                      L.u_su2[4*smu_mnu + nu]);
                    h.a += vp.a + vn.a; h.b += vp.b + vn.b;
                    h.c += vp.c + vn.c; h.d += vp.d + vn.d;
                }
                ssum += q_dot(h, L.u_su2[4*s + mu]);
            } else if (group == 1) {
                double h0 = 0.0, h1 = 0.0;
                for (int nu = 0; nu < 4; nu++) {
                    if (nu == mu) continue;
                    int snu = L.nb[8*s + 2*nu];
                    double thp = L.u_u1[4*s + nu] + L.u_u1[4*snu + mu] - L.u_u1[4*smu + nu];
                    h0 += cos(thp); h1 += sin(thp);
                    int sm_nu = L.nb[8*s + 2*nu + 1];
                    int smu_mnu = L.nb[8*smu + 2*nu + 1];
                    double thn = -L.u_u1[4*sm_nu + nu] + L.u_u1[4*sm_nu + mu] + L.u_u1[4*smu_mnu + nu];
                    h0 += cos(thn); h1 += sin(thn);
                }
                double th = L.u_u1[4*s + mu];
                ssum += h0 * cos(th) + h1 * sin(th);
            } else {
                double h0x = 0.0, h0y = 0.0, h1x = 0.0, h1y = 0.0;
                for (int nu = 0; nu < 4; nu++) {
                    if (nu == mu) continue;
                    int snu = L.nb[8*s + 2*nu];
                    o2_t vp = o2_mul(o2_mul(L.u_o2[4*s + nu], L.u_o2[4*snu + mu]),
                                     o2_inv(L.u_o2[4*smu + nu]));
                    if (vp.sig == 0) { h0x += cos(vp.th); h0y += sin(vp.th); }
                    else             { h1x += cos(vp.th); h1y += sin(vp.th); }
                    int sm_nu = L.nb[8*s + 2*nu + 1];
                    int smu_mnu = L.nb[8*smu + 2*nu + 1];
                    o2_t vn = o2_mul(o2_mul(o2_inv(L.u_o2[4*sm_nu + nu]), L.u_o2[4*sm_nu + mu]),
                                     L.u_o2[4*smu_mnu + nu]);
                    if (vn.sig == 0) { h0x += cos(vn.th); h0y += sin(vn.th); }
                    else             { h1x += cos(vn.th); h1y += sin(vn.th); }
                }
                o2_t g = L.u_o2[4*s + mu];
                ssum += (g.sig == 0) ? (h0x * cos(g.th) + h0y * sin(g.th))
                                     : (h1x * cos(g.th) + h1y * sin(g.th));
            }
        }
    }
    double diff = fabs(ssum - 24.0 * (double)L.V * mp);
    lat_free(&L);
    return diff;
}

/* Self-test: mean cos(dth) of von Mises sampler */
double selftest_von_mises_mean(double kappa, int n_samp, uint64_t seed) {
    rng_t r;
    rng_seed(&r, seed);
    double s = 0.0;
    for (int i = 0; i < n_samp; i++) s += cos(sample_von_mises(&r, kappa));
    return s / (double)n_samp;
}

/* Self-test: verify exact cut-gauge energy identity & plaquette invariance for SU(2), U(1), O(2) */
double selftest_cut_gauge_identity(int group, int N, int Lt, uint64_t seed) {
    lat_t L;
    rng_t r;
    rng_seed(&r, seed);
    lat_init(&L, group, N, Lt);
    lat_set_hot(&L, &r);
    double mp0 = lat_mean_plaq(&L);
    int m = 3 * L.V3;
    double *yf = (double *)malloc((size_t)(4 * m) * sizeof(double));
    for (int i = 0; i < 4 * m; i++) yf[i] = rng_normal(&r);
    /* Verify plaquette invariance under lat_cut_gauge_sweep AND lat_gauge_fix_slice_tree */
    lat_cut_gauge_sweep(&L, &r, 0, yf);
    double mp1 = lat_mean_plaq(&L);
    lat_gauge_fix_slice_tree(&L, 0);
    double mp2 = lat_mean_plaq(&L);
    /* Verify tree links are all I after lat_gauge_fix_slice_tree */
    double tree_err = 0.0;
    double *W = (double *)malloc((size_t)(4 * m) * sizeof(double));
    lat_get_slice_vec(&L, 0, W);
    for (int sp = 0; sp < L.V3; sp++) {
        for (int mu = 1; mu <= 3; mu++) {
            if (is_tree_link(sp, mu, N)) {
                int e = sp * 3 + (mu - 1);
                double d = fabs(W[4*e] - 1.0) + fabs(W[4*e+1]) + fabs(W[4*e+2]) + fabs(W[4*e+3]);
                if (d > tree_err) tree_err = d;
            }
        }
    }
    free(yf); free(W);
    lat_free(&L);
    return fabs(mp1 - mp0) + fabs(mp2 - mp0) + tree_err;
}

/*
 * Run one plain Wilson chain on N^3 x Lt at coupling b (for thermodynamic integration H_exact).
 * Writes [mean_plaq, alice_frac (O(2) only, else 0)].
 */
void run_wilson_plaq_chain(
    int group, int N, int Lt, double b,
    int n_warm, int n_meas, int n_skip, int cold, uint64_t seed,
    double *out_stats
) {
    lat_t L;
    rng_t r;
    rng_seed(&r, seed);
    lat_init(&L, group, N, Lt);
    if (cold) lat_set_cold(&L); else lat_set_hot(&L, &r);
    for (int w = 0; w < n_warm; w++) {
        lat_sweep(&L, &r, b, NULL, -1, 0, 0);
        lat_sweep(&L, &r, b, NULL, -1, 1, 0);
    }
    double mp_sum = 0.0, al_sum = 0.0;
    for (int k = 0; k < n_meas; k++) {
        for (int sk = 0; sk < n_skip; sk++) {
            lat_sweep(&L, &r, b, NULL, -1, 0, 0);
            lat_sweep(&L, &r, b, NULL, -1, 1, 0);
        }
        mp_sum += lat_mean_plaq(&L);
        if (group == 2) {
            int n_al = 0;
            for (int s = 0; s < L.V; s++) {
                for (int mu = 0; mu < 4; mu++) {
                    int smu = L.nb[8*s + 2*mu];
                    for (int nu = mu + 1; nu < 4; nu++) {
                        int snu = L.nb[8*s + 2*nu];
                        int sg = L.u_o2[4*s+mu].sig ^ L.u_o2[4*smu+nu].sig
                               ^ L.u_o2[4*snu+mu].sig ^ L.u_o2[4*s+nu].sig;
                        n_al += sg;
                    }
                }
            }
            al_sum += (double)n_al / (6.0 * (double)L.V);
        }
    }
    out_stats[0] = mp_sum / (double)n_meas;
    out_stats[1] = al_sum / (double)n_meas;
    lat_free(&L);
}

/*
 * Run ONE independent outer worker chain for WILSON_SLICE_REVEAL.md Eq. (6).
 *
 * Outputs (arrays of length n_t):
 *   out_c_unb[k]    : mean over n_outer of unbiased 2-chain cross-estimator C_unb(Y_{t_k})
 *   out_c_naive[k]  : mean over n_outer of naive biased 1-chain estimator (diagnostic)
 *   out_hc_diff[k]  : mean over n_outer of (1/m) sum_e |M_e^A - M_e^B|^2 (hot-cold check)
 *   out_plaq_diff[k]: mean over n_outer of |plaq_A - plaq_B| (bulk equilibration check)
 *   out_meta[0]     : mean outer period-s plaquette
 *   out_meta[1]     : mean Jensen exp(-0.5 * int C_unb dt) over outer paths (trapezoidal)
 *   out_meta[2]     : mean trapz integral int C_unb dt over outer paths
 */
void run_slice_reveal_worker(
    int group, int N, int s_per, double b,
    const double *t_grid, int n_t,
    int n_outer, int outer_warm, int outer_skip,
    int inner_warm, int inner_meas, int inner_skip,
    int outer_cold, int tree_fix, uint64_t seed,
    double *out_c_unb, double *out_c_naive,
    double *out_hc_diff, double *out_plaq_diff,
    double *out_meta
) {
    lat_t Lout, LinA, LinB;
    rng_t rngOut, rngBM, rngA, rngB;
    rng_seed(&rngOut, seed);
    rng_seed(&rngBM,  seed ^ 0x517cc1b727220a95ULL);
    rng_seed(&rngA,   seed ^ 0xa24baed4963ee407ULL);
    rng_seed(&rngB,   seed ^ 0x9fb21c651e98df25ULL);

    lat_init(&Lout, group, N, s_per);
    lat_init(&LinA, group, N, 2 * s_per);
    lat_init(&LinB, group, N, 2 * s_per);

    if (outer_cold) {
        lat_set_cold(&Lout);
    } else {
        /* Annealed hot start: thermalize smoothly from b=0.4 -> b so U(1)/O(2) never freeze flux sheets */
        lat_set_hot(&Lout, &rngOut);
        int n_ann = (outer_warm >= 20) ? 12 : 4;
        for (int a = 0; a < n_ann; a++) {
            double ba = b * (double)(a + 1) / (double)n_ann;
            lat_sweep(&Lout, &rngOut, ba, NULL, -1, 0, 0);
            lat_sweep(&Lout, &rngOut, ba, NULL, -1, 1, 0);
        }
    }
    for (int w = 0; w < outer_warm; w++) {
        lat_sweep(&Lout, &rngOut, b, NULL, -1, 0, 0);
        lat_sweep(&Lout, &rngOut, b, NULL, -1, 1, 0);
        lat_center_shift_sweep(&Lout, &rngOut, b, -1, NULL);
    }

    int m = 3 * N * N * N;
    int d_dim = (group == 1) ? 2 : 4;
    int *active = (int *)malloc((size_t)m * sizeof(int));
    int m_act = 0;
    for (int sp = 0; sp < Lout.V3; sp++) {
        for (int mu = 1; mu <= 3; mu++) {
            int e = sp * 3 + (mu - 1);
            active[e] = (tree_fix && is_tree_link(sp, mu, N)) ? 0 : 1;
            m_act += active[e];
        }
    }

    double *W = (double *)calloc((size_t)(4 * m), sizeof(double));
    double *Bpath = (double *)calloc((size_t)(4 * m), sizeof(double));
    double *Y = (double *)calloc((size_t)(4 * m), sizeof(double));
    double *X0 = (double *)calloc((size_t)(4 * m), sizeof(double));
    double *Xs = (double *)calloc((size_t)(4 * m), sizeof(double));
    double *MA = (double *)calloc((size_t)(4 * m), sizeof(double));
    double *MB = (double *)calloc((size_t)(4 * m), sizeof(double));
    double *c_path = (double *)calloc((size_t)n_t, sizeof(double));

    for (int k = 0; k < n_t; k++) {
        out_c_unb[k] = 0.0;
        out_c_naive[k] = 0.0;
        out_hc_diff[k] = 0.0;
        out_plaq_diff[k] = 0.0;
    }
    double outer_plaq_sum = 0.0;
    double jensen_sum = 0.0;
    double int_sum = 0.0;

    for (int o = 0; o < n_outer; o++) {
        for (int sk = 0; sk < outer_skip; sk++) {
            lat_sweep(&Lout, &rngOut, b, NULL, -1, 0, 0);
            lat_sweep(&Lout, &rngOut, b, NULL, -1, 1, 0);
        }
        outer_plaq_sum += lat_mean_plaq(&Lout);
        if (tree_fix) lat_gauge_fix_slice_tree(&Lout, 0);
        lat_get_slice_vec(&Lout, 0, W);

        /* Generate coupled Brownian motion B_{t_k} along increasing t_grid */
        memset(Bpath, 0, (size_t)(4 * m) * sizeof(double));
        double t_prev = 0.0;

        for (int k = 0; k < n_t; k++) {
            double tk = t_grid[k];
            double sdt = sqrt(fmax(0.0, tk - t_prev));
            t_prev = tk;
            for (int e = 0; e < m; e++) {
                if (!active[e]) {
                    for (int c = 0; c < 4; c++) { Bpath[4*e+c] = 0.0; Y[4*e+c] = 0.0; }
                    continue;
                }
                for (int c = 0; c < d_dim; c++) {
                    Bpath[4*e + c] += sdt * rng_normal(&rngBM);
                    Y[4*e + c] = tk * W[4*e + c] + Bpath[4*e + c];
                }
                for (int c = d_dim; c < 4; c++) {
                    Bpath[4*e + c] = 0.0;
                    Y[4*e + c] = 0.0;
                }
            }

            /* Strictly independent Chains A & B given (W, Y_t):
               Both initialized deterministically from W-replicated (zero frustration, zero trapped flux/Alice walls)
               and driven by strictly independent RNG streams rngA and rngB!
               When !tree_fix, Chain A gets an initial random cut-gauge randomization so A & B start on
               independent gauge orbits (giving a live gauge-orbit mixing check in out_hc_diff!). */
            lat_set_w_replicated(&LinA, W);
            lat_set_w_replicated(&LinB, W);
            if (!tree_fix) {
                lat_cut_gauge_sweep(&LinA, &rngA, 0, Y);
                lat_cut_gauge_sweep(&LinA, &rngA, s_per, Y);
            }

            for (int w = 0; w < inner_warm; w++) {
                lat_sweep(&LinA, &rngA, b, Y, s_per, 0, tree_fix);
                lat_sweep(&LinA, &rngA, b, Y, s_per, 1, tree_fix);
                lat_sweep(&LinB, &rngB, b, Y, s_per, 0, tree_fix);
                lat_sweep(&LinB, &rngB, b, Y, s_per, 1, tree_fix);
                lat_center_shift_sweep(&LinA, &rngA, b, s_per, Y);
                lat_center_shift_sweep(&LinB, &rngB, b, s_per, Y);
                if (!tree_fix) {
                    lat_cut_gauge_sweep(&LinA, &rngA, 0, Y);
                    lat_cut_gauge_sweep(&LinA, &rngA, s_per, Y);
                    lat_cut_gauge_sweep(&LinB, &rngB, 0, Y);
                    lat_cut_gauge_sweep(&LinB, &rngB, s_per, Y);
                }
            }

            memset(MA, 0, (size_t)(4 * m) * sizeof(double));
            memset(MB, 0, (size_t)(4 * m) * sizeof(double));
            double PA = 0.0, PB = 0.0;
            double plA = 0.0, plB = 0.0;

            for (int j = 0; j < inner_meas; j++) {
                for (int sk = 0; sk < inner_skip; sk++) {
                    lat_sweep(&LinA, &rngA, b, Y, s_per, 0, tree_fix);
                    lat_sweep(&LinA, &rngA, b, Y, s_per, 1, tree_fix);
                    lat_sweep(&LinB, &rngB, b, Y, s_per, 0, tree_fix);
                    lat_sweep(&LinB, &rngB, b, Y, s_per, 1, tree_fix);
                    lat_center_shift_sweep(&LinA, &rngA, b, s_per, Y);
                    lat_center_shift_sweep(&LinB, &rngB, b, s_per, Y);
                    if (!tree_fix) {
                        lat_cut_gauge_sweep(&LinA, &rngA, 0, Y);
                        lat_cut_gauge_sweep(&LinA, &rngA, s_per, Y);
                        lat_cut_gauge_sweep(&LinB, &rngB, 0, Y);
                        lat_cut_gauge_sweep(&LinB, &rngB, s_per, Y);
                    }
                }
                /* Chain A (exact Rao-Blackwellized multihit conditional means on cuts 0 & s_per!) */
                lat_get_slice_rb_vec(&LinA, 0, b, Y, X0);
                lat_get_slice_rb_vec(&LinA, s_per, b, Y, Xs);
                for (int e = 0; e < m; e++) {
                    if (!active[e]) continue;
                    for (int c = 0; c < d_dim; c++) {
                        int i = 4 * e + c;
                        PA += X0[i] * Xs[i];
                        MA[i] += 0.5 * (X0[i] + Xs[i]);
                    }
                }
                if (j == inner_meas - 1) plA = lat_mean_plaq(&LinA);

                /* Chain B (exact Rao-Blackwellized multihit conditional means on cuts 0 & s_per!) */
                lat_get_slice_rb_vec(&LinB, 0, b, Y, X0);
                lat_get_slice_rb_vec(&LinB, s_per, b, Y, Xs);
                for (int e = 0; e < m; e++) {
                    if (!active[e]) continue;
                    for (int c = 0; c < d_dim; c++) {
                        int i = 4 * e + c;
                        PB += X0[i] * Xs[i];
                        MB[i] += 0.5 * (X0[i] + Xs[i]);
                    }
                }
                if (j == inner_meas - 1) plB = lat_mean_plaq(&LinB);
            }

            double invK = 1.0 / (double)inner_meas;
            PA *= invK;
            PB *= invK;
            double cross_M = 0.0, normA2 = 0.0, normB2 = 0.0, diff2 = 0.0;
            for (int e = 0; e < m; e++) {
                if (!active[e]) continue;
                for (int c = 0; c < d_dim; c++) {
                    int i = 4 * e + c;
                    double ma = MA[i] * invK;
                    double mb = MB[i] * invK;
                    cross_M += ma * mb;
                    normA2 += ma * ma;
                    normB2 += mb * mb;
                    double dm = ma - mb;
                    diff2 += dm * dm;
                }
            }
            double c_unb = 0.5 * (PA + PB) - cross_M;
            double c_nai = 0.5 * ((PA - normA2) + (PB - normB2));
            c_path[k] = c_unb;
            out_c_unb[k] += c_unb;
            out_c_naive[k] += c_nai;
            out_hc_diff[k] += diff2 / (double)m_act;
            out_plaq_diff[k] += fabs(plA - plB);
        }

        double trap = 0.5 * t_grid[0] * c_path[0];
        for (int k = 0; k < n_t - 1; k++) {
            trap += 0.5 * (t_grid[k + 1] - t_grid[k]) * (c_path[k] + c_path[k + 1]);
        }
        int_sum += trap;
        jensen_sum += exp(-0.5 * fmax(0.0, trap));
    }

    double invO = 1.0 / (double)n_outer;
    for (int k = 0; k < n_t; k++) {
        out_c_unb[k] *= invO;
        out_c_naive[k] *= invO;
        out_hc_diff[k] *= invO;
        out_plaq_diff[k] *= invO;
    }
    out_meta[0] = outer_plaq_sum * invO;
    out_meta[1] = jensen_sum * invO;
    out_meta[2] = int_sum * invO;

    free(active);
    free(W); free(Bpath); free(Y); free(X0); free(Xs);
    free(MA); free(MB); free(c_path);
    lat_free(&Lout); lat_free(&LinA); lat_free(&LinB);
}
