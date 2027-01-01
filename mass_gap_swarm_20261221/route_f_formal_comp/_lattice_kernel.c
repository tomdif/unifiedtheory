/*
 * High-performance 4D SU(2) and 4D U(1) Wilson lattice gauge theory kernel.
 * Compiled dynamically into a shared library by su2_vs_u1_probe.py.
 *
 * Implements:
 *   - Deterministic xoshiro256** PRNG (per-thread / per-run seedable)
 *   - Exact 4D SU(2) Kennedy-Pendleton + Creutz heat-bath & Adler over-relaxation
 *   - Exact 4D U(1) Best-Fisher von Mises heat-bath & over-relaxation
 *   - Average plaquette <W_p>, Polyakov loops P_mu, Polyakov loop correlator
 *     C_P(t) for direct torelon mass / string tension extraction, and
 *     blocked-variance error estimation.
 */
#include <math.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

/* -------- Deterministic xoshiro256** PRNG -------- */
typedef struct {
    uint64_t s[4];
} rng_t;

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

/* Uniform in (0, 1) strictly open */
static inline double rng_u01(rng_t *r) {
    return ((rng_u64(r) >> 11) + 0.5) * (1.0 / 9007199254740992.0);
}

/* -------- 4D Periodic Lattice Indexing -------- */
typedef struct {
    int L[4];
    int V;
    int *up;   /* V * 4 */
    int *dn;   /* V * 4 */
    int *par;  /* V, parity 0 or 1 (checkerboard) */
} lattice_t;

static void lat_init(lattice_t *lat, int L0, int L1, int L2, int L3) {
    lat->L[0] = L0; lat->L[1] = L1; lat->L[2] = L2; lat->L[3] = L3;
    lat->V = L0 * L1 * L2 * L3;
    lat->up = (int *)malloc((size_t)lat->V * 4 * sizeof(int));
    lat->dn = (int *)malloc((size_t)lat->V * 4 * sizeof(int));
    lat->par = (int *)malloc((size_t)lat->V * sizeof(int));
    int c[4];
    for (int x0 = 0; x0 < L0; ++x0)
    for (int x1 = 0; x1 < L1; ++x1)
    for (int x2 = 0; x2 < L2; ++x2)
    for (int x3 = 0; x3 < L3; ++x3) {
        int idx = ((x0 * L1 + x1) * L2 + x2) * L3 + x3;
        lat->par[idx] = (x0 + x1 + x2 + x3) & 1;
        c[0] = x0; c[1] = x1; c[2] = x2; c[3] = x3;
        for (int mu = 0; mu < 4; ++mu) {
            int p[4] = {c[0], c[1], c[2], c[3]};
            p[mu] = (c[mu] + 1) % lat->L[mu];
            lat->up[idx * 4 + mu] = ((p[0] * L1 + p[1]) * L2 + p[2]) * L3 + p[3];
            p[mu] = (c[mu] + lat->L[mu] - 1) % lat->L[mu];
            lat->dn[idx * 4 + mu] = ((p[0] * L1 + p[1]) * L2 + p[2]) * L3 + p[3];
        }
    }
}

static void lat_free(lattice_t *lat) {
    free(lat->up);
    free(lat->dn);
    free(lat->par);
}

/* ================================================================
 * 4D SU(2) QUATERNION KERNEL
 * ================================================================ */
typedef struct {
    double a0, a1, a2, a3;
} su2_t;

static inline su2_t su2_mul(su2_t u, su2_t v) {
    su2_t r;
    r.a0 = u.a0 * v.a0 - u.a1 * v.a1 - u.a2 * v.a2 - u.a3 * v.a3;
    r.a1 = u.a0 * v.a1 + u.a1 * v.a0 + u.a2 * v.a3 - u.a3 * v.a2;
    r.a2 = u.a0 * v.a2 - u.a1 * v.a3 + u.a2 * v.a0 + u.a3 * v.a1;
    r.a3 = u.a0 * v.a3 + u.a1 * v.a2 - u.a2 * v.a1 + u.a3 * v.a0;
    return r;
}

static inline su2_t su2_dag(su2_t u) {
    su2_t r = {u.a0, -u.a1, -u.a2, -u.a3};
    return r;
}

/* U * V^dag */
static inline su2_t su2_mul_dag(su2_t u, su2_t v) {
    su2_t r;
    r.a0 =  u.a0 * v.a0 + u.a1 * v.a1 + u.a2 * v.a2 + u.a3 * v.a3;
    r.a1 = -u.a0 * v.a1 + u.a1 * v.a0 - u.a2 * v.a3 + u.a3 * v.a2;
    r.a2 = -u.a0 * v.a2 + u.a1 * v.a3 + u.a2 * v.a0 - u.a3 * v.a1;
    r.a3 = -u.a0 * v.a3 - u.a1 * v.a2 + u.a2 * v.a1 + u.a3 * v.a0;
    return r;
}

/* U^dag * V */
static inline su2_t su2_dag_mul(su2_t u, su2_t v) {
    su2_t r;
    r.a0 =  u.a0 * v.a0 + u.a1 * v.a1 + u.a2 * v.a2 + u.a3 * v.a3;
    r.a1 =  u.a0 * v.a1 - u.a1 * v.a0 - u.a2 * v.a3 + u.a3 * v.a2;
    r.a2 =  u.a0 * v.a2 + u.a1 * v.a3 - u.a2 * v.a0 - u.a3 * v.a1;
    r.a3 =  u.a0 * v.a3 - u.a1 * v.a2 + u.a2 * v.a1 - u.a3 * v.a0;
    return r;
}

static inline su2_t su2_add(su2_t u, su2_t v) {
    su2_t r = {u.a0 + v.a0, u.a1 + v.a1, u.a2 + v.a2, u.a3 + v.a3};
    return r;
}

/* Staple sum V so that sum_p (1/2 Tr U_p) touching U(x, mu) equals 1/2 Tr(U(x, mu) * V) */
static inline su2_t su2_staple(const lattice_t *lat, const su2_t *U, int x, int mu) {
    su2_t V = {0.0, 0.0, 0.0, 0.0};
    int x_pmu = lat->up[x * 4 + mu];
    for (int nu = 0; nu < 4; ++nu) {
        if (nu == mu) continue;
        int x_pnu = lat->up[x * 4 + nu];
        int x_mnu = lat->dn[x * 4 + nu];
        int x_pmu_mnu = lat->dn[x_pmu * 4 + nu];
        /* Forward staple: U(x+mu, nu) * U(x+nu, mu)^dag * U(x, nu)^dag */
        su2_t f1 = su2_mul_dag(U[x_pmu * 4 + nu], U[x_pnu * 4 + mu]);
        su2_t fwd = su2_mul_dag(f1, U[x * 4 + nu]);
        /* Backward staple: U(x+mu-nu, nu)^dag * U(x-nu, mu)^dag * U(x-nu, nu) */
        su2_t b1 = su2_mul(U[x_mnu * 4 + mu], U[x_pmu_mnu * 4 + nu]); /* (b1)^dag = U(x+mu-nu,nu)^dag U(x-nu,mu)^dag */
        su2_t bwd = su2_dag_mul(b1, U[x_mnu * 4 + nu]);
        V = su2_add(V, su2_add(fwd, bwd));
    }
    return V;
}

/* Sample X in SU(2) from p(X) propto exp(alpha * X.a0) dX */
static inline su2_t su2_sample_hb(rng_t *rng, double alpha) {
    double x0;
    if (alpha < 1e-12) {
        /* Uniform Haar on S^3 */
        double u1, u2, s;
        do {
            x0 = 2.0 * rng_u01(rng) - 1.0;
            u1 = rng_u01(rng);
            s = 1.0 - x0 * x0;
        } while (u1 * u1 > s);
    } else if (alpha < 1.5) {
        /* Creutz algorithm (exact for small/moderate alpha) */
        double em = exp(-alpha);
        double ep = exp(alpha);
        double diff = ep - em;
        for (;;) {
            double r1 = rng_u01(rng);
            double r2 = rng_u01(rng);
            x0 = log(em + r1 * diff) / alpha;
            if (x0 > 1.0) x0 = 1.0;
            if (x0 < -1.0) x0 = -1.0;
            if (r2 * r2 <= 1.0 - x0 * x0) break;
        }
    } else {
        /* Kennedy-Pendleton algorithm (exact & high acceptance for large alpha) */
        double inv2a = 0.5 / alpha;
        for (;;) {
            double r1 = rng_u01(rng);
            double r2 = rng_u01(rng);
            double r3 = rng_u01(rng);
            double r4 = rng_u01(rng);
            double c = cos(2.0 * M_PI * r2);
            double lam2 = -inv2a * (log(r1) + c * c * log(r3));
            if (lam2 <= 1.0 && r4 * r4 <= 1.0 - lam2) {
                x0 = 1.0 - 2.0 * lam2;
                break;
            }
        }
    }
    double r_rad = sqrt(fmax(0.0, 1.0 - x0 * x0));
    double cos_th = 2.0 * rng_u01(rng) - 1.0;
    double sin_th = sqrt(fmax(0.0, 1.0 - cos_th * cos_th));
    double phi = 2.0 * M_PI * rng_u01(rng);
    su2_t X;
    X.a0 = x0;
    X.a1 = r_rad * sin_th * cos(phi);
    X.a2 = r_rad * sin_th * sin(phi);
    X.a3 = r_rad * cos_th;
    return X;
}

static void su2_sweep_hb(const lattice_t *lat, su2_t *U, double beta, rng_t *rng) {
    for (int p = 0; p < 2; ++p) {
        for (int mu = 0; mu < 4; ++mu) {
            for (int x = 0; x < lat->V; ++x) {
                if (lat->par[x] != p) continue;
                su2_t V = su2_staple(lat, U, x, mu);
                double norm = sqrt(V.a0 * V.a0 + V.a1 * V.a1 + V.a2 * V.a2 + V.a3 * V.a3);
                if (norm < 1e-15) {
                    U[x * 4 + mu] = su2_sample_hb(rng, 0.0);
                } else {
                    double invn = 1.0 / norm;
                    su2_t Vbar = {V.a0 * invn, V.a1 * invn, V.a2 * invn, V.a3 * invn};
                    su2_t X = su2_sample_hb(rng, beta * norm);
                    su2_t Un = su2_mul_dag(X, Vbar);
                    /* Renormalize to prevent drift */
                    double un = 1.0 / sqrt(Un.a0 * Un.a0 + Un.a1 * Un.a1 + Un.a2 * Un.a2 + Un.a3 * Un.a3);
                    Un.a0 *= un; Un.a1 *= un; Un.a2 *= un; Un.a3 *= un;
                    U[x * 4 + mu] = Un;
                }
            }
        }
    }
}

static void su2_sweep_or(const lattice_t *lat, su2_t *U) {
    for (int p = 0; p < 2; ++p) {
        for (int mu = 0; mu < 4; ++mu) {
            for (int x = 0; x < lat->V; ++x) {
                if (lat->par[x] != p) continue;
                su2_t V = su2_staple(lat, U, x, mu);
                double norm = sqrt(V.a0 * V.a0 + V.a1 * V.a1 + V.a2 * V.a2 + V.a3 * V.a3);
                if (norm < 1e-15) continue;
                double invn = 1.0 / norm;
                su2_t Vbar = {V.a0 * invn, V.a1 * invn, V.a2 * invn, V.a3 * invn};
                /* U' = Vbar^dag * U^dag * Vbar^dag */
                su2_t tmp = su2_mul(Vbar, U[x * 4 + mu]);
                su2_t Un = su2_dag_mul(tmp, su2_dag(Vbar));
                double un = 1.0 / sqrt(Un.a0 * Un.a0 + Un.a1 * Un.a1 + Un.a2 * Un.a2 + Un.a3 * Un.a3);
                Un.a0 *= un; Un.a1 *= un; Un.a2 *= un; Un.a3 *= un;
                U[x * 4 + mu] = Un;
            }
        }
    }
}

static double su2_avg_plaquette(const lattice_t *lat, const su2_t *U) {
    double sum = 0.0;
    for (int x = 0; x < lat->V; ++x) {
        for (int mu = 0; mu < 4; ++mu) {
            int x_pmu = lat->up[x * 4 + mu];
            for (int nu = mu + 1; nu < 4; ++nu) {
                int x_pnu = lat->up[x * 4 + nu];
                su2_t a = su2_mul(U[x * 4 + mu], U[x_pmu * 4 + nu]);
                su2_t b = su2_mul(U[x * 4 + nu], U[x_pnu * 4 + mu]);
                /* 1/2 Tr(a * b^dag) = a0*b0 + a1*b1 + a2*b2 + a3*b3 */
                sum += a.a0 * b.a0 + a.a1 * b.a1 + a.a2 * b.a2 + a.a3 * b.a3;
            }
        }
    }
    return sum / (6.0 * (double)lat->V);
}

/* Measure zero-momentum Polyakov loop correlator along direction 0 (winding along dir 1,2,3)
 * for direct torelon mass extraction on L0 x L1 x L2 x L3 (assuming L1=L2=L3=L).
 * Output corr[dt] for dt = 0 .. L0/2. */
static void su2_polyakov_correlator(const lattice_t *lat, const su2_t *U, double *corr) {
    int L0 = lat->L[0], L1 = lat->L[1], L2 = lat->L[2], L3 = lat->L[3];
    int n_dt = L0 / 2 + 1;
    /* Average over the 3 spatial winding directions (dir=1,2,3) with time propagation along dir=0 */
    double *p_slice = (double *)calloc((size_t)L0, sizeof(double));
    for (int wdir = 1; wdir <= 3; ++wdir) {
        for (int t = 0; t < L0; ++t) {
            double s = 0.0;
            int cnt = 0;
            if (wdir == 1) {
                for (int x2 = 0; x2 < L2; ++x2)
                for (int x3 = 0; x3 < L3; ++x3) {
                    su2_t P = {1.0, 0.0, 0.0, 0.0};
                    for (int x1 = 0; x1 < L1; ++x1) {
                        int idx = ((t * L1 + x1) * L2 + x2) * L3 + x3;
                        P = su2_mul(P, U[idx * 4 + 1]);
                    }
                    s += P.a0;
                    cnt++;
                }
            } else if (wdir == 2) {
                for (int x1 = 0; x1 < L1; ++x1)
                for (int x3 = 0; x3 < L3; ++x3) {
                    su2_t P = {1.0, 0.0, 0.0, 0.0};
                    for (int x2 = 0; x2 < L2; ++x2) {
                        int idx = ((t * L1 + x1) * L2 + x2) * L3 + x3;
                        P = su2_mul(P, U[idx * 4 + 2]);
                    }
                    s += P.a0;
                    cnt++;
                }
            } else {
                for (int x1 = 0; x1 < L1; ++x1)
                for (int x2 = 0; x2 < L2; ++x2) {
                    su2_t P = {1.0, 0.0, 0.0, 0.0};
                    for (int x3 = 0; x3 < L3; ++x3) {
                        int idx = ((t * L1 + x1) * L2 + x2) * L3 + x3;
                        P = su2_mul(P, U[idx * 4 + 3]);
                    }
                    s += P.a0;
                    cnt++;
                }
            }
            p_slice[t] = s / (double)cnt;
        }
        for (int dt = 0; dt < n_dt; ++dt) {
            double c = 0.0;
            for (int t = 0; t < L0; ++t) {
                c += p_slice[t] * p_slice[(t + dt) % L0];
            }
            corr[dt] += c / (3.0 * (double)L0);
        }
    }
    free(p_slice);
}

/* Run SU(2) MC simulation and return mean plaquette, blocked SE, and optional Polyakov correlator.
 * cold_start = 1 -> identity links, 0 -> random Haar links. */
void run_su2_mc(
    int L0, int L1, int L2, int L3,
    double beta,
    int n_therm, int n_meas, int n_or, int n_blocks,
    int cold_start, uint64_t seed,
    int do_poly,
    double *out_plaq_mean, double *out_plaq_se,
    double *out_poly_corr, double *out_poly_se
) {
    lattice_t lat;
    lat_init(&lat, L0, L1, L2, L3);
    rng_t rng;
    rng_seed(&rng, seed);

    su2_t *U = (su2_t *)malloc((size_t)lat.V * 4 * sizeof(su2_t));
    for (int i = 0; i < lat.V * 4; ++i) {
        if (cold_start) {
            U[i] = (su2_t){1.0, 0.0, 0.0, 0.0};
        } else {
            U[i] = su2_sample_hb(&rng, 0.0);
        }
    }

    for (int s = 0; s < n_therm; ++s) {
        su2_sweep_hb(&lat, U, beta, &rng);
        for (int k = 0; k < n_or; ++k) su2_sweep_or(&lat, U);
    }

    int block_size = n_meas / n_blocks;
    if (block_size < 1) block_size = 1;
    double *b_plaq = (double *)calloc((size_t)n_blocks, sizeof(double));
    int n_dt = L0 / 2 + 1;
    double *b_poly = do_poly ? (double *)calloc((size_t)n_blocks * (size_t)n_dt, sizeof(double)) : NULL;
    double *tmp_poly = do_poly ? (double *)calloc((size_t)n_dt, sizeof(double)) : NULL;

    for (int b = 0; b < n_blocks; ++b) {
        double psum = 0.0;
        for (int m = 0; m < block_size; ++m) {
            su2_sweep_hb(&lat, U, beta, &rng);
            for (int k = 0; k < n_or; ++k) su2_sweep_or(&lat, U);
            psum += su2_avg_plaquette(&lat, U);
            if (do_poly) {
                memset(tmp_poly, 0, (size_t)n_dt * sizeof(double));
                su2_polyakov_correlator(&lat, U, tmp_poly);
                for (int dt = 0; dt < n_dt; ++dt) b_poly[b * n_dt + dt] += tmp_poly[dt];
            }
        }
        b_plaq[b] = psum / (double)block_size;
        if (do_poly) {
            for (int dt = 0; dt < n_dt; ++dt) b_poly[b * n_dt + dt] /= (double)block_size;
        }
    }

    double mean = 0.0;
    for (int b = 0; b < n_blocks; ++b) mean += b_plaq[b];
    mean /= (double)n_blocks;
    double var = 0.0;
    for (int b = 0; b < n_blocks; ++b) {
        double d = b_plaq[b] - mean;
        var += d * d;
    }
    var /= (double)(n_blocks * (n_blocks - 1));
    *out_plaq_mean = mean;
    *out_plaq_se = sqrt(var);

    if (do_poly) {
        for (int dt = 0; dt < n_dt; ++dt) {
            double pm = 0.0;
            for (int b = 0; b < n_blocks; ++b) pm += b_poly[b * n_dt + dt];
            pm /= (double)n_blocks;
            double pv = 0.0;
            for (int b = 0; b < n_blocks; ++b) {
                double d = b_poly[b * n_dt + dt] - pm;
                pv += d * d;
            }
            pv /= (double)(n_blocks * (n_blocks - 1));
            out_poly_corr[dt] = pm;
            out_poly_se[dt] = sqrt(pv);
        }
    }

    free(b_plaq);
    free(b_poly);
    free(tmp_poly);
    free(U);
    lat_free(&lat);
}

/* ================================================================
 * 4D COMPACT U(1) KERNEL (Best-Fisher von Mises heat-bath + OR)
 * ================================================================ */
static inline double wrap_pi(double x) {
    while (x > M_PI) x -= 2.0 * M_PI;
    while (x <= -M_PI) x += 2.0 * M_PI;
    return x;
}

/* Exact von Mises sample: p(delta) propto exp(kappa * cos(delta)) on (-pi, pi] */
static inline double u1_sample_vonmises(rng_t *rng, double kappa) {
    if (kappa < 0.5) {
        /* Exact simple rejection: acceptance >= exp(-1) ~ 37% (>99% for small kappa), zero cancellation */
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
        double u1 = rng_u01(rng);
        double u2 = rng_u01(rng);
        double u3 = rng_u01(rng);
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

/* Staple sum S = sum exp(i * phi_k) = Sx + i Sy so that sum cos(theta + phi_k) = R cos(theta + psi) */
static inline void u1_staple(const lattice_t *lat, const double *th, int x, int mu, double *Sx, double *Sy) {
    double cx = 0.0, cy = 0.0;
    int x_pmu = lat->up[x * 4 + mu];
    for (int nu = 0; nu < 4; ++nu) {
        if (nu == mu) continue;
        int x_pnu = lat->up[x * 4 + nu];
        int x_mnu = lat->dn[x * 4 + nu];
        int x_pmu_mnu = lat->dn[x_pmu * 4 + nu];
        double pf = th[x_pmu * 4 + nu] - th[x_pnu * 4 + mu] - th[x * 4 + nu];
        double pb = -th[x_pmu_mnu * 4 + nu] - th[x_mnu * 4 + mu] + th[x_mnu * 4 + nu];
        cx += cos(pf) + cos(pb);
        cy += sin(pf) + sin(pb);
    }
    *Sx = cx;
    *Sy = cy;
}

static void u1_sweep_hb(const lattice_t *lat, double *th, double beta, rng_t *rng) {
    for (int p = 0; p < 2; ++p) {
        for (int mu = 0; mu < 4; ++mu) {
            for (int x = 0; x < lat->V; ++x) {
                if (lat->par[x] != p) continue;
                double Sx, Sy;
                u1_staple(lat, th, x, mu, &Sx, &Sy);
                double R = sqrt(Sx * Sx + Sy * Sy);
                double psi = atan2(Sy, Sx);
                double delta = u1_sample_vonmises(rng, beta * R);
                th[x * 4 + mu] = wrap_pi(delta - psi);
            }
        }
    }
}

static void u1_sweep_or(const lattice_t *lat, double *th) {
    for (int p = 0; p < 2; ++p) {
        for (int mu = 0; mu < 4; ++mu) {
            for (int x = 0; x < lat->V; ++x) {
                if (lat->par[x] != p) continue;
                double Sx, Sy;
                u1_staple(lat, th, x, mu, &Sx, &Sy);
                double R = sqrt(Sx * Sx + Sy * Sy);
                if (R < 1e-15) continue;
                double psi = atan2(Sy, Sx);
                th[x * 4 + mu] = wrap_pi(-2.0 * psi - th[x * 4 + mu]);
            }
        }
    }
}

static double u1_avg_plaquette(const lattice_t *lat, const double *th) {
    double sum = 0.0;
    for (int x = 0; x < lat->V; ++x) {
        for (int mu = 0; mu < 4; ++mu) {
            int x_pmu = lat->up[x * 4 + mu];
            for (int nu = mu + 1; nu < 4; ++nu) {
                int x_pnu = lat->up[x * 4 + nu];
                double tp = th[x * 4 + mu] + th[x_pmu * 4 + nu] - th[x_pnu * 4 + mu] - th[x * 4 + nu];
                sum += cos(tp);
            }
        }
    }
    return sum / (6.0 * (double)lat->V);
}

void run_u1_mc(
    int L0, int L1, int L2, int L3,
    double beta,
    int n_therm, int n_meas, int n_or, int n_blocks,
    int cold_start, uint64_t seed,
    double *out_plaq_mean, double *out_plaq_se
) {
    lattice_t lat;
    lat_init(&lat, L0, L1, L2, L3);
    rng_t rng;
    rng_seed(&rng, seed);

    double *th = (double *)malloc((size_t)lat.V * 4 * sizeof(double));
    for (int i = 0; i < lat.V * 4; ++i) {
        th[i] = cold_start ? 0.0 : (2.0 * rng_u01(&rng) - 1.0) * M_PI;
    }

    for (int s = 0; s < n_therm; ++s) {
        u1_sweep_hb(&lat, th, beta, &rng);
        for (int k = 0; k < n_or; ++k) u1_sweep_or(&lat, th);
    }

    int block_size = n_meas / n_blocks;
    if (block_size < 1) block_size = 1;
    double *b_plaq = (double *)calloc((size_t)n_blocks, sizeof(double));

    for (int b = 0; b < n_blocks; ++b) {
        double psum = 0.0;
        for (int m = 0; m < block_size; ++m) {
            u1_sweep_hb(&lat, th, beta, &rng);
            for (int k = 0; k < n_or; ++k) u1_sweep_or(&lat, th);
            psum += u1_avg_plaquette(&lat, th);
        }
        b_plaq[b] = psum / (double)block_size;
    }

    double mean = 0.0;
    for (int b = 0; b < n_blocks; ++b) mean += b_plaq[b];
    mean /= (double)n_blocks;
    double var = 0.0;
    for (int b = 0; b < n_blocks; ++b) {
        double d = b_plaq[b] - mean;
        var += d * d;
    }
    var /= (double)(n_blocks * (n_blocks - 1));
    *out_plaq_mean = mean;
    *out_plaq_se = sqrt(var);

    free(b_plaq);
    free(th);
    lat_free(&lat);
}
