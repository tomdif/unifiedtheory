/*
 * Wave 3.5 Empirical Lattice Laboratory Kernel: 4D O(2) vs. 4D SU(2) vs. 4D U(1)
 *
 * Implements:
 *   1. Exact 4D O(2) = U(1) \rtimes Z_2 full-group heat-bath + over-relaxation:
 *        - Average plaquette <W_p>, specific heat / susceptibility C_V,
 *          Alice-string density <1_{d sigma_p = 1}>, and Polyakov loop / spatial plaq slab moments.
 *   2. Exact 4D SU(2) Kennedy-Pendleton + Creutz heat-bath + over-relaxation:
 *        - Center-flip winding-sign agreement probabilities s_single and s_avg
 *          (WILSON_SWAP_COUPLING.md §5), Polyakov correlator C_P(dt),
 *        - Exact spatial 4-staple |S_sp|, temporal 2-staple |S_tm|, full 6-staple |H_e|,
 *          alignment S_sp . S_tm, frustrated-link fractions (testing W2-1D!).
 *        - Slab observables (m_s, C_s = Var_s) for spatial plaquette & Polyakov loop
 *          (WILSON_SLAB_PERIODS.md Eq. 1).
 *   3. Exact 4D U(1) Best-Fisher von Mises heat-bath + over-relaxation:
 *        - Plaquette + slab observables (m_s, C_s) for direct SU(2) vs O(2) vs U(1) comparison.
 */
#include <math.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

/* -------- Deterministic xoshiro256** PRNG -------- */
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

/* Exact log(I_0(x)) to ~1e-15 for all x >= 0 */
static inline double log_i0(double x) {
    if (x < 0.0) x = -x;
    if (x <= 30.0) {
        double y = 0.25 * x * x;
        double sum = 1.0;
        double term = 1.0;
        for (int k = 1; k <= 60; ++k) {
            term *= y / ((double)k * (double)k);
            sum += term;
            if (term < 1e-16 * sum) break;
        }
        return log(sum);
    } else {
        /* Asymptotic expansion: I_0(x) ~ exp(x)/sqrt(2 pi x) * sum_k ((2k-1)!!)^2 / (k! (8x)^k) */
        double inv8x = 1.0 / (8.0 * x);
        double sum = 1.0;
        double term = 1.0;
        for (int k = 1; k <= 10; ++k) {
            double num = (double)(2 * k - 1);
            term *= (num * num) * inv8x / (double)k;
            sum += term;
        }
        return x - 0.5 * log(2.0 * M_PI * x) + log(sum);
    }
}

/* Exact von Mises sample: p(delta) propto exp(kappa * cos(delta)) on (-pi, pi] */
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

/* -------- 4D Periodic Lattice Indexing -------- */
typedef struct {
    int L[4];
    int V;
    int *up;
    int *dn;
    int *par;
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
 * PART 1: EXACT 4D O(2) = U(1) \rtimes Z_2 KERNEL
 *   Element U(s, th) = C^s R(th), s in {0, 1}, th in (-pi, pi]
 *   Multiplication: U(s1, th1) * U(s2, th2) = U(s1^s2, (s2 ? -th1 : th1) + th2)
 *   Inverse:        U(s, th)^{-1}           = U(s, s ? th : -th)
 *   1/2 Tr U(s, th) = (s == 0) ? cos(th) : 0.0
 * ================================================================ */
typedef struct {
    int s;
    double th;
} o2_t;

static inline o2_t o2_mul(o2_t a, o2_t b) {
    o2_t r;
    r.s = a.s ^ b.s;
    r.th = wrap_pi((b.s ? -a.th : a.th) + b.th);
    return r;
}

static inline o2_t o2_inv(o2_t a) {
    o2_t r;
    r.s = a.s;
    r.th = a.s ? a.th : -a.th;
    return r;
}

static inline double o2_half_tr(o2_t a) {
    return (a.s == 0) ? cos(a.th) : 0.0;
}

static inline void o2_staple_sums(
    const lattice_t *lat, const o2_t *U, int x, int mu,
    double *S0x, double *S0y, double *S1x, double *S1y
) {
    double c0 = 0.0, s0 = 0.0, c1 = 0.0, s1 = 0.0;
    int x_pmu = lat->up[x * 4 + mu];
    for (int nu = 0; nu < 4; ++nu) {
        if (nu == mu) continue;
        int x_pnu = lat->up[x * 4 + nu];
        int x_mnu = lat->dn[x * 4 + nu];
        int x_pmu_mnu = lat->dn[x_pmu * 4 + nu];
        /* Forward staple: U(x+mu, nu) * U(x+nu, mu)^{-1} * U(x, nu)^{-1} */
        o2_t vf = o2_mul(o2_mul(U[x_pmu * 4 + nu], o2_inv(U[x_pnu * 4 + mu])),
                         o2_inv(U[x * 4 + nu]));
        if (vf.s == 0) { c0 += cos(vf.th); s0 += sin(vf.th); }
        else           { c1 += cos(vf.th); s1 += sin(vf.th); }
        /* Backward staple: U(x+mu-nu, nu)^{-1} * U(x-nu, mu)^{-1} * U(x-nu, nu) */
        o2_t vb = o2_mul(o2_mul(o2_inv(U[x_pmu_mnu * 4 + nu]), o2_inv(U[x_mnu * 4 + mu])),
                         U[x_mnu * 4 + nu]);
        if (vb.s == 0) { c0 += cos(vb.th); s0 += sin(vb.th); }
        else           { c1 += cos(vb.th); s1 += sin(vb.th); }
    }
    *S0x = c0; *S0y = s0; *S1x = c1; *S1y = s1;
}

static void o2_sweep_hb(const lattice_t *lat, o2_t *U, double beta, rng_t *rng) {
    for (int p = 0; p < 2; ++p) {
        for (int mu = 0; mu < 4; ++mu) {
            for (int x = 0; x < lat->V; ++x) {
                if (lat->par[x] != p) continue;
                double S0x, S0y, S1x, S1y;
                o2_staple_sums(lat, U, x, mu, &S0x, &S0y, &S1x, &S1y);
                double R0 = sqrt(S0x * S0x + S0y * S0y);
                double R1 = sqrt(S1x * S1x + S1y * S1y);
                double diff = log_i0(beta * R1) - log_i0(beta * R0);
                double p0;
                if (diff > 50.0) p0 = 0.0;
                else if (diff < -50.0) p0 = 1.0;
                else p0 = 1.0 / (1.0 + exp(diff));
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
    }
}

static void o2_sweep_or(const lattice_t *lat, o2_t *U) {
    for (int p = 0; p < 2; ++p) {
        for (int mu = 0; mu < 4; ++mu) {
            for (int x = 0; x < lat->V; ++x) {
                if (lat->par[x] != p) continue;
                double S0x, S0y, S1x, S1y;
                o2_staple_sums(lat, U, x, mu, &S0x, &S0y, &S1x, &S1y);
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
    }
}

static void o2_plaq_and_alice(const lattice_t *lat, const o2_t *U, double *out_plaq, double *out_alice) {
    double psum = 0.0;
    int alice = 0;
    for (int x = 0; x < lat->V; ++x) {
        for (int mu = 0; mu < 4; ++mu) {
            int x_pmu = lat->up[x * 4 + mu];
            for (int nu = mu + 1; nu < 4; ++nu) {
                int x_pnu = lat->up[x * 4 + nu];
                o2_t a = o2_mul(U[x * 4 + mu], U[x_pmu * 4 + nu]);
                o2_t b = o2_mul(U[x * 4 + nu], U[x_pnu * 4 + mu]);
                o2_t up = o2_mul(a, o2_inv(b));
                if (up.s == 0) psum += cos(up.th);
                else alice++;
            }
        }
    }
    double np = 6.0 * (double)lat->V;
    *out_plaq = psum / np;
    *out_alice = (double)alice / np;
}

/* Measure width-0 spatial slice observables on O(2):
 *   F_plaq(t) = average of 1/2 Tr U_p over all 3*L1*L2*L3 spatial plaquettes on time slice t
 *   F_poly(t) = average of 1/2 Tr P_1(t, x2, x3) over L2*L3 Polyakov loops in dir 1 on slice t
 */
static void o2_slab_observables(
    const lattice_t *lat, const o2_t *U,
    double *sum_fp, double *sum_fp2,
    double *sum_fl, double *sum_fl2
) {
    int L0 = lat->L[0], L1 = lat->L[1], L2 = lat->L[2], L3 = lat->L[3];
    double s_fp = 0.0, s_fp2 = 0.0, s_fl = 0.0, s_fl2 = 0.0;
    double nsp = 3.0 * (double)(L1 * L2 * L3);
    double nloop = (double)(L2 * L3);
    for (int t = 0; t < L0; ++t) {
        double fp = 0.0;
        for (int x1 = 0; x1 < L1; ++x1)
        for (int x2 = 0; x2 < L2; ++x2)
        for (int x3 = 0; x3 < L3; ++x3) {
            int x = ((t * L1 + x1) * L2 + x2) * L3 + x3;
            for (int mu = 1; mu < 4; ++mu) {
                int x_pmu = lat->up[x * 4 + mu];
                for (int nu = mu + 1; nu < 4; ++nu) {
                    int x_pnu = lat->up[x * 4 + nu];
                    o2_t a = o2_mul(U[x * 4 + mu], U[x_pmu * 4 + nu]);
                    o2_t b = o2_mul(U[x * 4 + nu], U[x_pnu * 4 + mu]);
                    fp += o2_half_tr(o2_mul(a, o2_inv(b)));
                }
            }
        }
        fp /= nsp;
        s_fp += fp;
        s_fp2 += fp * fp;

        double fl = 0.0;
        for (int x2 = 0; x2 < L2; ++x2)
        for (int x3 = 0; x3 < L3; ++x3) {
            o2_t P = {0, 0.0};
            for (int x1 = 0; x1 < L1; ++x1) {
                int x = ((t * L1 + x1) * L2 + x2) * L3 + x3;
                P = o2_mul(P, U[x * 4 + 1]);
            }
            fl += o2_half_tr(P);
        }
        fl /= nloop;
        s_fl += fl;
        s_fl2 += fl * fl;
    }
    *sum_fp = s_fp / (double)L0;
    *sum_fp2 = s_fp2 / (double)L0;
    *sum_fl = s_fl / (double)L0;
    *sum_fl2 = s_fl2 / (double)L0;
}

/* Exact 2D O(2) unit-test runner on L0 x L1 (L2=L3=1 not valid; dedicated 2D torus!) */
void run_o2_2d_test(int L, double beta, int n_therm, int n_meas, uint64_t seed,
                    double *out_plaq, double *out_alice) {
    int V = L * L;
    int *up = (int *)malloc((size_t)V * 2 * sizeof(int));
    int *dn = (int *)malloc((size_t)V * 2 * sizeof(int));
    int *par = (int *)malloc((size_t)V * sizeof(int));
    for (int x0 = 0; x0 < L; ++x0)
    for (int x1 = 0; x1 < L; ++x1) {
        int i = x0 * L + x1;
        par[i] = (x0 + x1) & 1;
        up[i * 2 + 0] = ((x0 + 1) % L) * L + x1;
        dn[i * 2 + 0] = ((x0 + L - 1) % L) * L + x1;
        up[i * 2 + 1] = x0 * L + ((x1 + 1) % L);
        dn[i * 2 + 1] = x0 * L + ((x1 + L - 1) % L);
    }
    rng_t rng; rng_seed(&rng, seed);
    o2_t *U = (o2_t *)malloc((size_t)V * 2 * sizeof(o2_t));
    for (int i = 0; i < V * 2; ++i) U[i] = (o2_t){(int)(rng_u64(&rng) & 1ULL), (2.0 * rng_u01(&rng) - 1.0) * M_PI};
    double psum = 0.0, asum = 0.0;
    for (int s = 0; s < n_therm + n_meas; ++s) {
        for (int p = 0; p < 2; ++p)
        for (int mu = 0; mu < 2; ++mu) {
            int nu = 1 - mu;
            for (int x = 0; x < V; ++x) {
                if (par[x] != p) continue;
                int x_pmu = up[x * 2 + mu];
                int x_pnu = up[x * 2 + nu];
                int x_mnu = dn[x * 2 + nu];
                int x_pmu_mnu = dn[x_pmu * 2 + nu];
                o2_t vf = o2_mul(o2_mul(U[x_pmu * 2 + nu], o2_inv(U[x_pnu * 2 + mu])), o2_inv(U[x * 2 + nu]));
                o2_t vb = o2_mul(o2_mul(o2_inv(U[x_pmu_mnu * 2 + nu]), o2_inv(U[x_mnu * 2 + mu])), U[x_mnu * 2 + nu]);
                double c0 = 0.0, s0 = 0.0, c1 = 0.0, s1 = 0.0;
                if (vf.s == 0) { c0 += cos(vf.th); s0 += sin(vf.th); } else { c1 += cos(vf.th); s1 += sin(vf.th); }
                if (vb.s == 0) { c0 += cos(vb.th); s0 += sin(vb.th); } else { c1 += cos(vb.th); s1 += sin(vb.th); }
                double R0 = sqrt(c0 * c0 + s0 * s0), R1 = sqrt(c1 * c1 + s1 * s1);
                double diff = log_i0(beta * R1) - log_i0(beta * R0);
                double p0 = (diff > 50.0) ? 0.0 : ((diff < -50.0) ? 1.0 : 1.0 / (1.0 + exp(diff)));
                if (rng_u01(&rng) < p0) {
                    U[x * 2 + mu] = (o2_t){0, wrap_pi(sample_vonmises(&rng, beta * R0) - atan2(s0, c0))};
                } else {
                    U[x * 2 + mu] = (o2_t){1, wrap_pi(sample_vonmises(&rng, beta * R1) + atan2(s1, c1))};
                }
            }
        }
        if (s >= n_therm) {
            double ps = 0.0; int al = 0;
            for (int x = 0; x < V; ++x) {
                o2_t a = o2_mul(U[x * 2 + 0], U[up[x * 2 + 0] * 2 + 1]);
                o2_t b = o2_mul(U[x * 2 + 1], U[up[x * 2 + 1] * 2 + 0]);
                o2_t up_p = o2_mul(a, o2_inv(b));
                if (up_p.s == 0) ps += cos(up_p.th); else al++;
            }
            psum += ps / (double)V;
            asum += (double)al / (double)V;
        }
    }
    *out_plaq = psum / (double)n_meas;
    *out_alice = asum / (double)n_meas;
    free(U); free(up); free(dn); free(par);
}

/* Main 4D O(2) runner:
 * out[0] = <W_p>, out[1] = se(<W_p>)
 * out[2] = C_V = 6*V*Var(W_p), out[3] = se(C_V)
 * out[4] = <alice>, out[5] = se(<alice>)
 * out[6] = m_fp, out[7] = se(m_fp), out[8] = C_fp = Var(fp), out[9] = se(C_fp)
 * out[10] = m_fl, out[11] = se(m_fl), out[12] = C_fl = Var(fl), out[13] = se(C_fl)
 */
void run_o2_4d_mc(
    int L0, int L1, int L2, int L3, double beta,
    int n_therm, int n_meas, int n_or, int n_blocks,
    int cold_start, int do_slab, uint64_t seed,
    double *out
) {
    lattice_t lat;
    lat_init(&lat, L0, L1, L2, L3);
    rng_t rng; rng_seed(&rng, seed);

    o2_t *U = (o2_t *)malloc((size_t)lat.V * 4 * sizeof(o2_t));
    for (int i = 0; i < lat.V * 4; ++i) {
        if (cold_start) U[i] = (o2_t){0, 0.0};
        else U[i] = (o2_t){(int)(rng_u64(&rng) & 1ULL), (2.0 * rng_u01(&rng) - 1.0) * M_PI};
    }

    for (int s = 0; s < n_therm; ++s) {
        o2_sweep_hb(&lat, U, beta, &rng);
        for (int k = 0; k < n_or; ++k) o2_sweep_or(&lat, U);
    }

    int bs = n_meas / n_blocks;
    if (bs < 1) bs = 1;
    double *bp = (double *)calloc((size_t)n_blocks, sizeof(double));
    double *bp2 = (double *)calloc((size_t)n_blocks, sizeof(double));
    double *ba = (double *)calloc((size_t)n_blocks, sizeof(double));
    double *bfp = (double *)calloc((size_t)n_blocks, sizeof(double));
    double *bfp2 = (double *)calloc((size_t)n_blocks, sizeof(double));
    double *bfl = (double *)calloc((size_t)n_blocks, sizeof(double));
    double *bfl2 = (double *)calloc((size_t)n_blocks, sizeof(double));

    for (int b = 0; b < n_blocks; ++b) {
        for (int m = 0; m < bs; ++m) {
            o2_sweep_hb(&lat, U, beta, &rng);
            for (int k = 0; k < n_or; ++k) o2_sweep_or(&lat, U);
            double wp, al;
            o2_plaq_and_alice(&lat, U, &wp, &al);
            bp[b] += wp; bp2[b] += wp * wp; ba[b] += al;
            if (do_slab) {
                double fp, fp2, fl, fl2;
                o2_slab_observables(&lat, U, &fp, &fp2, &fl, &fl2);
                bfp[b] += fp; bfp2[b] += fp2; bfl[b] += fl; bfl2[b] += fl2;
            }
        }
        bp[b] /= (double)bs; bp2[b] /= (double)bs; ba[b] /= (double)bs;
        if (do_slab) {
            bfp[b] /= (double)bs; bfp2[b] /= (double)bs;
            bfl[b] /= (double)bs; bfl2[b] /= (double)bs;
        }
    }

    /* Jackknife / block statistics */
    double mp = 0.0, mp2 = 0.0, ma = 0.0, mfp = 0.0, mfp2 = 0.0, mfl = 0.0, mfl2 = 0.0;
    for (int b = 0; b < n_blocks; ++b) {
        mp += bp[b]; mp2 += bp2[b]; ma += ba[b];
        mfp += bfp[b]; mfp2 += bfp2[b]; mfl += bfl[b]; mfl2 += bfl2[b];
    }
    mp /= n_blocks; mp2 /= n_blocks; ma /= n_blocks;
    mfp /= n_blocks; mfp2 /= n_blocks; mfl /= n_blocks; mfl2 /= n_blocks;

    double np = 6.0 * (double)lat.V;
    double cv = np * (mp2 - mp * mp);
    double cfp = mfp2 - mfp * mfp;
    double cfl = mfl2 - mfl * mfl;

    double vp = 0.0, va = 0.0, vcv = 0.0, vfp = 0.0, vcfp = 0.0, vfl = 0.0, vcfl = 0.0;
    for (int b = 0; b < n_blocks; ++b) {
        double dp = bp[b] - mp; vp += dp * dp;
        double da = ba[b] - ma; va += da * da;
        double dfp = bfp[b] - mfp; vfp += dfp * dfp;
        double dfl = bfl[b] - mfl; vfl += dfl * dfl;
        /* Leave-one-out jackknife for nonlinear variances */
        double jp = (mp * n_blocks - bp[b]) / (n_blocks - 1);
        double jp2 = (mp2 * n_blocks - bp2[b]) / (n_blocks - 1);
        double jcv = np * (jp2 - jp * jp);
        vcv += (jcv - cv) * (jcv - cv);
        if (do_slab) {
            double jfp = (mfp * n_blocks - bfp[b]) / (n_blocks - 1);
            double jfp2 = (mfp2 * n_blocks - bfp2[b]) / (n_blocks - 1);
            double jcfp = jfp2 - jfp * jfp;
            vcfp += (jcfp - cfp) * (jcfp - cfp);
            double jfl = (mfl * n_blocks - bfl[b]) / (n_blocks - 1);
            double jfl2 = (mfl2 * n_blocks - bfl2[b]) / (n_blocks - 1);
            double jcfl = jfl2 - jfl * jfl;
            vcfl += (jcfl - cfl) * (jcfl - cfl);
        }
    }
    double nb_fac = 1.0 / (double)(n_blocks * (n_blocks - 1));
    double jk_fac = (double)(n_blocks - 1) / (double)n_blocks;
    out[0] = mp;  out[1] = sqrt(vp * nb_fac);
    out[2] = cv;  out[3] = sqrt(vcv * jk_fac);
    out[4] = ma;  out[5] = sqrt(va * nb_fac);
    out[6] = mfp; out[7] = sqrt(vfp * nb_fac);
    out[8] = cfp; out[9] = sqrt(vcfp * jk_fac);
    out[10] = mfl; out[11] = sqrt(vfl * nb_fac);
    out[12] = cfl; out[13] = sqrt(vcfl * jk_fac);

    free(bp); free(bp2); free(ba); free(bfp); free(bfp2); free(bfl); free(bfl2);
    free(U); lat_free(&lat);
}

/* ================================================================
 * PART 2: 4D SU(2) KERNEL (Winding-Sign Agreement + Staple Diagnostic + Slab)
 * ================================================================ */
typedef struct { double a0, a1, a2, a3; } su2_t;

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
static inline double su2_dot(su2_t u, su2_t v) {
    return u.a0 * v.a0 + u.a1 * v.a1 + u.a2 * v.a2 + u.a3 * v.a3;
}
static inline double su2_norm(su2_t u) { return sqrt(su2_dot(u, u)); }

static inline su2_t su2_staple_plane(const lattice_t *lat, const su2_t *U, int x, int mu, int nu) {
    int x_pmu = lat->up[x * 4 + mu];
    int x_pnu = lat->up[x * 4 + nu];
    int x_mnu = lat->dn[x * 4 + nu];
    int x_pmu_mnu = lat->dn[x_pmu * 4 + nu];
    su2_t fwd = su2_mul_dag(su2_mul_dag(U[x_pmu * 4 + nu], U[x_pnu * 4 + mu]), U[x * 4 + nu]);
    su2_t bwd = su2_dag_mul(su2_mul(U[x_mnu * 4 + mu], U[x_pmu_mnu * 4 + nu]), U[x_mnu * 4 + nu]);
    return su2_add(fwd, bwd);
}

static inline su2_t su2_staple(const lattice_t *lat, const su2_t *U, int x, int mu) {
    su2_t V = {0.0, 0.0, 0.0, 0.0};
    for (int nu = 0; nu < 4; ++nu) {
        if (nu == mu) continue;
        V = su2_add(V, su2_staple_plane(lat, U, x, mu, nu));
    }
    return V;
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

static void su2_sweep_hb(const lattice_t *lat, su2_t *U, double beta, rng_t *rng) {
    for (int p = 0; p < 2; ++p)
    for (int mu = 0; mu < 4; ++mu)
    for (int x = 0; x < lat->V; ++x) {
        if (lat->par[x] != p) continue;
        su2_t V = su2_staple(lat, U, x, mu);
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

static void su2_sweep_or(const lattice_t *lat, su2_t *U) {
    for (int p = 0; p < 2; ++p)
    for (int mu = 0; mu < 4; ++mu)
    for (int x = 0; x < lat->V; ++x) {
        if (lat->par[x] != p) continue;
        su2_t V = su2_staple(lat, U, x, mu);
        double norm = su2_norm(V);
        if (norm < 1e-15) continue;
        double invn = 1.0 / norm;
        su2_t Vbar = {V.a0 * invn, V.a1 * invn, V.a2 * invn, V.a3 * invn};
        su2_t Un = su2_dag_mul(su2_mul(Vbar, U[x * 4 + mu]), su2_dag(Vbar));
        double un = 1.0 / su2_norm(Un);
        U[x * 4 + mu] = (su2_t){Un.a0 * un, Un.a1 * un, Un.a2 * un, Un.a3 * un};
    }
}

static double su2_avg_plaquette(const lattice_t *lat, const su2_t *U) {
    double sum = 0.0;
    for (int x = 0; x < lat->V; ++x)
    for (int mu = 0; mu < 4; ++mu) {
        int x_pmu = lat->up[x * 4 + mu];
        for (int nu = mu + 1; nu < 4; ++nu) {
            int x_pnu = lat->up[x * 4 + nu];
            su2_t a = su2_mul(U[x * 4 + mu], U[x_pmu * 4 + nu]);
            su2_t b = su2_mul(U[x * 4 + nu], U[x_pnu * 4 + mu]);
            sum += su2_dot(a, b);
        }
    }
    return sum / (6.0 * (double)lat->V);
}

/* Measure SU(2) winding-sign agreement probabilities (WILSON_SWAP_COUPLING.md §5)
 * and Polyakov loop correlator on L0 x L1 x L2 x L3 (L0 even):
 *   out[0] = s_single = Pr(sgn W_w(t, x_perp) == sgn W_w(t + L0/2, x_perp))
 *   out[1] = s_avg    = Pr(sgn Wbar_w(t) == sgn Wbar_w(t + L0/2))
 *   out[2] = <|Wbar_w(t)|> (order parameter)
 *   out[3] = <Wbar(0)*Wbar(0)>
 *   out[4] = <Wbar(0)*Wbar(1)>
 *   out[5] = <Wbar(0)*Wbar(L0/2)>
 */
static void su2_winding_sign_measure(const lattice_t *lat, const su2_t *U, double *m) {
    int L0 = lat->L[0], L1 = lat->L[1], L2 = lat->L[2], L3 = lat->L[3];
    int half = L0 / 2;
    int max_perp = L1 * L2;
    if (L1 * L3 > max_perp) max_perp = L1 * L3;
    if (L2 * L3 > max_perp) max_perp = L2 * L3;
    double *loops = (double *)malloc((size_t)L0 * (size_t)max_perp * sizeof(double));
    double *pbar = (double *)malloc((size_t)L0 * sizeof(double));

    double s_single_acc = 0.0, s_avg_acc = 0.0, abs_p_acc = 0.0;
    double c0_acc = 0.0, c1_acc = 0.0, ch_acc = 0.0;

    for (int wdir = 1; wdir <= 3; ++wdir) {
        int nperp = (wdir == 1) ? (L2 * L3) : ((wdir == 2) ? (L1 * L3) : (L1 * L2));
        for (int t = 0; t < L0; ++t) {
            double s = 0.0;
            int k = 0;
            if (wdir == 1) {
                for (int x2 = 0; x2 < L2; ++x2)
                for (int x3 = 0; x3 < L3; ++x3) {
                    su2_t P = {1.0, 0.0, 0.0, 0.0};
                    for (int x1 = 0; x1 < L1; ++x1) P = su2_mul(P, U[(((t * L1 + x1) * L2 + x2) * L3 + x3) * 4 + 1]);
                    loops[t * nperp + k++] = P.a0;
                    s += P.a0;
                }
            } else if (wdir == 2) {
                for (int x1 = 0; x1 < L1; ++x1)
                for (int x3 = 0; x3 < L3; ++x3) {
                    su2_t P = {1.0, 0.0, 0.0, 0.0};
                    for (int x2 = 0; x2 < L2; ++x2) P = su2_mul(P, U[(((t * L1 + x1) * L2 + x2) * L3 + x3) * 4 + 2]);
                    loops[t * nperp + k++] = P.a0;
                    s += P.a0;
                }
            } else {
                for (int x1 = 0; x1 < L1; ++x1)
                for (int x2 = 0; x2 < L2; ++x2) {
                    su2_t P = {1.0, 0.0, 0.0, 0.0};
                    for (int x3 = 0; x3 < L3; ++x3) P = su2_mul(P, U[(((t * L1 + x1) * L2 + x2) * L3 + x3) * 4 + 3]);
                    loops[t * nperp + k++] = P.a0;
                    s += P.a0;
                }
            }
            pbar[t] = s / (double)nperp;
            abs_p_acc += fabs(pbar[t]);
        }
        int single_agree = 0, single_tot = 0, avg_agree = 0;
        for (int t = 0; t < half; ++t) {
            int t2 = t + half;
            if (pbar[t] * pbar[t2] > 0.0) avg_agree++;
            for (int k = 0; k < nperp; ++k) {
                if (loops[t * nperp + k] * loops[t2 * nperp + k] > 0.0) single_agree++;
                single_tot++;
            }
        }
        s_single_acc += (double)single_agree / (double)single_tot;
        s_avg_acc += (double)avg_agree / (double)half;
        double c0 = 0.0, c1 = 0.0, ch = 0.0;
        for (int t = 0; t < L0; ++t) {
            c0 += pbar[t] * pbar[t];
            c1 += pbar[t] * pbar[(t + 1) % L0];
            ch += pbar[t] * pbar[(t + half) % L0];
        }
        c0_acc += c0 / (double)L0;
        c1_acc += c1 / (double)L0;
        ch_acc += ch / (double)L0;
    }
    m[0] = s_single_acc / 3.0;
    m[1] = s_avg_acc / 3.0;
    m[2] = abs_p_acc / (3.0 * (double)L0);
    m[3] = c0_acc / 3.0;
    m[4] = c1_acc / 3.0;
    m[5] = ch_acc / 3.0;
    free(loops);
    free(pbar);
}

/* Measure SU(2) spatial staple unimodality & frustration diagnostics across all 3*V spatial links:
 *   st[0]  = <|S_sp|>
 *   st[1]  = <|S_tm|>
 *   st[2]  = <|H_e|>
 *   st[3]  = frac(|S_sp| < 1.0)
 *   st[4]  = frac(|S_sp| < 2.0)
 *   st[5]  = frac(|S_sp| < 3.0)
 *   st[6]  = frac(|H_e| < 2.0)
 *   st[7]  = frac(|H_e| < 3.0)
 *   st[8]  = frac(|H_e| < 4.0)
 *   st[9]  = frac(S_sp . S_tm < 0)
 *   st[10] = frac(S_sp . S_tm < 0 && |S_sp| >= 2.0)
 *   st[11] = <cos_align(S_sp, S_tm)>
 *   st[12] = <S_sp . S_tm>
 */
static void su2_staple_diagnostic(const lattice_t *lat, const su2_t *U, double *st) {
    double sum_sp = 0.0, sum_tm = 0.0, sum_H = 0.0, sum_cos = 0.0, sum_dot = 0.0;
    int c_sp1 = 0, c_sp2 = 0, c_sp3 = 0, c_H2 = 0, c_H3 = 0, c_H4 = 0;
    int c_anti = 0, c_anti_ord = 0;
    int tot = 3 * lat->V;
    for (int x = 0; x < lat->V; ++x) {
        for (int mu = 1; mu <= 3; ++mu) {
            su2_t Stm = su2_staple_plane(lat, U, x, mu, 0);
            su2_t Ssp = {0.0, 0.0, 0.0, 0.0};
            for (int nu = 1; nu <= 3; ++nu) {
                if (nu == mu) continue;
                Ssp = su2_add(Ssp, su2_staple_plane(lat, U, x, mu, nu));
            }
            su2_t He = su2_add(Ssp, Stm);
            double nsp = su2_norm(Ssp);
            double ntm = su2_norm(Stm);
            double nH  = su2_norm(He);
            double dot = su2_dot(Ssp, Stm);
            sum_sp += nsp; sum_tm += ntm; sum_H += nH; sum_dot += dot;
            if (nsp > 1e-15 && ntm > 1e-15) sum_cos += dot / (nsp * ntm);
            if (nsp < 1.0) c_sp1++;
            if (nsp < 2.0) c_sp2++;
            if (nsp < 3.0) c_sp3++;
            if (nH < 2.0) c_H2++;
            if (nH < 3.0) c_H3++;
            if (nH < 4.0) c_H4++;
            if (dot < 0.0) {
                c_anti++;
                if (nsp >= 2.0) c_anti_ord++;
            }
        }
    }
    double inv = 1.0 / (double)tot;
    st[0] = sum_sp * inv;
    st[1] = sum_tm * inv;
    st[2] = sum_H * inv;
    st[3] = (double)c_sp1 * inv;
    st[4] = (double)c_sp2 * inv;
    st[5] = (double)c_sp3 * inv;
    st[6] = (double)c_H2 * inv;
    st[7] = (double)c_H3 * inv;
    st[8] = (double)c_H4 * inv;
    st[9] = (double)c_anti * inv;
    st[10] = (double)c_anti_ord * inv;
    st[11] = sum_cos * inv;
    st[12] = sum_dot * inv;
}

static void su2_slab_observables(
    const lattice_t *lat, const su2_t *U,
    double *sum_fp, double *sum_fp2,
    double *sum_fl, double *sum_fl2
) {
    int L0 = lat->L[0], L1 = lat->L[1], L2 = lat->L[2], L3 = lat->L[3];
    double s_fp = 0.0, s_fp2 = 0.0, s_fl = 0.0, s_fl2 = 0.0;
    double nsp = 3.0 * (double)(L1 * L2 * L3);
    double nloop = (double)(L2 * L3);
    for (int t = 0; t < L0; ++t) {
        double fp = 0.0;
        for (int x1 = 0; x1 < L1; ++x1)
        for (int x2 = 0; x2 < L2; ++x2)
        for (int x3 = 0; x3 < L3; ++x3) {
            int x = ((t * L1 + x1) * L2 + x2) * L3 + x3;
            for (int mu = 1; mu < 4; ++mu) {
                int x_pmu = lat->up[x * 4 + mu];
                for (int nu = mu + 1; nu < 4; ++nu) {
                    int x_pnu = lat->up[x * 4 + nu];
                    su2_t a = su2_mul(U[x * 4 + mu], U[x_pmu * 4 + nu]);
                    su2_t b = su2_mul(U[x * 4 + nu], U[x_pnu * 4 + mu]);
                    fp += su2_dot(a, b);
                }
            }
        }
        fp /= nsp;
        s_fp += fp; s_fp2 += fp * fp;

        double fl = 0.0;
        for (int x2 = 0; x2 < L2; ++x2)
        for (int x3 = 0; x3 < L3; ++x3) {
            su2_t P = {1.0, 0.0, 0.0, 0.0};
            for (int x1 = 0; x1 < L1; ++x1) {
                int x = ((t * L1 + x1) * L2 + x2) * L3 + x3;
                P = su2_mul(P, U[x * 4 + 1]);
            }
            fl += P.a0;
        }
        fl /= nloop;
        s_fl += fl; s_fl2 += fl * fl;
    }
    *sum_fp = s_fp / (double)L0;
    *sum_fp2 = s_fp2 / (double)L0;
    *sum_fl = s_fl / (double)L0;
    *sum_fl2 = s_fl2 / (double)L0;
}

/* Unified SU(2) lab runner:
 *   do_sign:   populates out_sign_mean[6], out_sign_se[6]
 *   do_staple: populates out_st_mean[13], out_st_se[13]
 *   do_slab:   populates out_slab[8] = (m_fp, se, C_fp, se, m_fl, se, C_fl, se)
 *   always:    out_plaq[2] = (<W_p>, se)
 */
void run_su2_lab(
    int L0, int L1, int L2, int L3, double beta,
    int n_therm, int n_meas, int n_or, int n_blocks,
    int cold_start, int do_sign, int do_staple, int do_slab, uint64_t seed,
    double *out_plaq,
    double *out_sign_mean, double *out_sign_se,
    double *out_st_mean, double *out_st_se,
    double *out_slab
) {
    lattice_t lat; lat_init(&lat, L0, L1, L2, L3);
    rng_t rng; rng_seed(&rng, seed);
    su2_t *U = (su2_t *)malloc((size_t)lat.V * 4 * sizeof(su2_t));
    for (int i = 0; i < lat.V * 4; ++i) {
        U[i] = cold_start ? (su2_t){1.0, 0.0, 0.0, 0.0} : su2_sample_hb(&rng, 0.0);
    }
    for (int s = 0; s < n_therm; ++s) {
        su2_sweep_hb(&lat, U, beta, &rng);
        for (int k = 0; k < n_or; ++k) su2_sweep_or(&lat, U);
    }
    int bs = n_meas / n_blocks;
    if (bs < 1) bs = 1;
    double *bp = (double *)calloc((size_t)n_blocks, sizeof(double));
    double *bsig = do_sign ? (double *)calloc((size_t)n_blocks * 6, sizeof(double)) : NULL;
    double *bst = do_staple ? (double *)calloc((size_t)n_blocks * 13, sizeof(double)) : NULL;
    double *bfp = do_slab ? (double *)calloc((size_t)n_blocks, sizeof(double)) : NULL;
    double *bfp2 = do_slab ? (double *)calloc((size_t)n_blocks, sizeof(double)) : NULL;
    double *bfl = do_slab ? (double *)calloc((size_t)n_blocks, sizeof(double)) : NULL;
    double *bfl2 = do_slab ? (double *)calloc((size_t)n_blocks, sizeof(double)) : NULL;

    for (int b = 0; b < n_blocks; ++b) {
        for (int m = 0; m < bs; ++m) {
            su2_sweep_hb(&lat, U, beta, &rng);
            for (int k = 0; k < n_or; ++k) su2_sweep_or(&lat, U);
            bp[b] += su2_avg_plaquette(&lat, U);
            if (do_sign) {
                double tmp[6];
                su2_winding_sign_measure(&lat, U, tmp);
                for (int i = 0; i < 6; ++i) bsig[b * 6 + i] += tmp[i];
            }
            if (do_staple) {
                double tmp[13];
                su2_staple_diagnostic(&lat, U, tmp);
                for (int i = 0; i < 13; ++i) bst[b * 13 + i] += tmp[i];
            }
            if (do_slab) {
                double fp, fp2, fl, fl2;
                su2_slab_observables(&lat, U, &fp, &fp2, &fl, &fl2);
                bfp[b] += fp; bfp2[b] += fp2; bfl[b] += fl; bfl2[b] += fl2;
            }
        }
        bp[b] /= (double)bs;
        if (do_sign) for (int i = 0; i < 6; ++i) bsig[b * 6 + i] /= (double)bs;
        if (do_staple) for (int i = 0; i < 13; ++i) bst[b * 13 + i] /= (double)bs;
        if (do_slab) {
            bfp[b] /= (double)bs; bfp2[b] /= (double)bs;
            bfl[b] /= (double)bs; bfl2[b] /= (double)bs;
        }
    }

    double nb_fac = 1.0 / (double)(n_blocks * (n_blocks - 1));
    double jk_fac = (double)(n_blocks - 1) / (double)n_blocks;

    double mp = 0.0, vp = 0.0;
    for (int b = 0; b < n_blocks; ++b) mp += bp[b];
    mp /= n_blocks;
    for (int b = 0; b < n_blocks; ++b) { double d = bp[b] - mp; vp += d * d; }
    out_plaq[0] = mp; out_plaq[1] = sqrt(vp * nb_fac);

    if (do_sign) {
        for (int i = 0; i < 6; ++i) {
            double mu = 0.0, va = 0.0;
            for (int b = 0; b < n_blocks; ++b) mu += bsig[b * 6 + i];
            mu /= n_blocks;
            for (int b = 0; b < n_blocks; ++b) { double d = bsig[b * 6 + i] - mu; va += d * d; }
            out_sign_mean[i] = mu; out_sign_se[i] = sqrt(va * nb_fac);
        }
    }
    if (do_staple) {
        for (int i = 0; i < 13; ++i) {
            double mu = 0.0, va = 0.0;
            for (int b = 0; b < n_blocks; ++b) mu += bst[b * 13 + i];
            mu /= n_blocks;
            for (int b = 0; b < n_blocks; ++b) { double d = bst[b * 13 + i] - mu; va += d * d; }
            out_st_mean[i] = mu; out_st_se[i] = sqrt(va * nb_fac);
        }
    }
    if (do_slab) {
        double mfp = 0.0, mfp2 = 0.0, mfl = 0.0, mfl2 = 0.0;
        for (int b = 0; b < n_blocks; ++b) {
            mfp += bfp[b]; mfp2 += bfp2[b]; mfl += bfl[b]; mfl2 += bfl2[b];
        }
        mfp /= n_blocks; mfp2 /= n_blocks; mfl /= n_blocks; mfl2 /= n_blocks;
        double cfp = mfp2 - mfp * mfp, cfl = mfl2 - mfl * mfl;
        double vfp = 0.0, vcfp = 0.0, vfl = 0.0, vcfl = 0.0;
        for (int b = 0; b < n_blocks; ++b) {
            vfp += (bfp[b] - mfp) * (bfp[b] - mfp);
            vfl += (bfl[b] - mfl) * (bfl[b] - mfl);
            double jfp = (mfp * n_blocks - bfp[b]) / (n_blocks - 1);
            double jfp2 = (mfp2 * n_blocks - bfp2[b]) / (n_blocks - 1);
            vcfp += (jfp2 - jfp * jfp - cfp) * (jfp2 - jfp * jfp - cfp);
            double jfl = (mfl * n_blocks - bfl[b]) / (n_blocks - 1);
            double jfl2 = (mfl2 * n_blocks - bfl2[b]) / (n_blocks - 1);
            vcfl += (jfl2 - jfl * jfl - cfl) * (jfl2 - jfl * jfl - cfl);
        }
        out_slab[0] = mfp; out_slab[1] = sqrt(vfp * nb_fac);
        out_slab[2] = cfp; out_slab[3] = sqrt(vcfp * jk_fac);
        out_slab[4] = mfl; out_slab[5] = sqrt(vfl * nb_fac);
        out_slab[6] = cfl; out_slab[7] = sqrt(vcfl * jk_fac);
    }

    free(bp); free(bsig); free(bst); free(bfp); free(bfp2); free(bfl); free(bfl2);
    free(U); lat_free(&lat);
}

/* ================================================================
 * PART 3: 4D U(1) KERNEL (Plaquette + Slab Observables for D_1 Comparison)
 * ================================================================ */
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
    *Sx = cx; *Sy = cy;
}

static void u1_sweep_hb(const lattice_t *lat, double *th, double beta, rng_t *rng) {
    for (int p = 0; p < 2; ++p)
    for (int mu = 0; mu < 4; ++mu)
    for (int x = 0; x < lat->V; ++x) {
        if (lat->par[x] != p) continue;
        double Sx, Sy;
        u1_staple(lat, th, x, mu, &Sx, &Sy);
        double R = sqrt(Sx * Sx + Sy * Sy);
        double psi = atan2(Sy, Sx);
        th[x * 4 + mu] = wrap_pi(sample_vonmises(rng, beta * R) - psi);
    }
}

static void u1_sweep_or(const lattice_t *lat, double *th) {
    for (int p = 0; p < 2; ++p)
    for (int mu = 0; mu < 4; ++mu)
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

static double u1_avg_plaquette(const lattice_t *lat, const double *th) {
    double sum = 0.0;
    for (int x = 0; x < lat->V; ++x)
    for (int mu = 0; mu < 4; ++mu) {
        int x_pmu = lat->up[x * 4 + mu];
        for (int nu = mu + 1; nu < 4; ++nu) {
            int x_pnu = lat->up[x * 4 + nu];
            sum += cos(th[x * 4 + mu] + th[x_pmu * 4 + nu] - th[x_pnu * 4 + mu] - th[x * 4 + nu]);
        }
    }
    return sum / (6.0 * (double)lat->V);
}

static void u1_slab_observables(
    const lattice_t *lat, const double *th,
    double *sum_fp, double *sum_fp2,
    double *sum_fl, double *sum_fl2
) {
    int L0 = lat->L[0], L1 = lat->L[1], L2 = lat->L[2], L3 = lat->L[3];
    double s_fp = 0.0, s_fp2 = 0.0, s_fl = 0.0, s_fl2 = 0.0;
    double nsp = 3.0 * (double)(L1 * L2 * L3);
    double nloop = (double)(L2 * L3);
    for (int t = 0; t < L0; ++t) {
        double fp = 0.0;
        for (int x1 = 0; x1 < L1; ++x1)
        for (int x2 = 0; x2 < L2; ++x2)
        for (int x3 = 0; x3 < L3; ++x3) {
            int x = ((t * L1 + x1) * L2 + x2) * L3 + x3;
            for (int mu = 1; mu < 4; ++mu) {
                int x_pmu = lat->up[x * 4 + mu];
                for (int nu = mu + 1; nu < 4; ++nu) {
                    int x_pnu = lat->up[x * 4 + nu];
                    fp += cos(th[x * 4 + mu] + th[x_pmu * 4 + nu] - th[x_pnu * 4 + mu] - th[x * 4 + nu]);
                }
            }
        }
        fp /= nsp;
        s_fp += fp; s_fp2 += fp * fp;

        double fl = 0.0;
        for (int x2 = 0; x2 < L2; ++x2)
        for (int x3 = 0; x3 < L3; ++x3) {
            double ang = 0.0;
            for (int x1 = 0; x1 < L1; ++x1) {
                int x = ((t * L1 + x1) * L2 + x2) * L3 + x3;
                ang += th[x * 4 + 1];
            }
            fl += cos(ang);
        }
        fl /= nloop;
        s_fl += fl; s_fl2 += fl * fl;
    }
    *sum_fp = s_fp / (double)L0;
    *sum_fp2 = s_fp2 / (double)L0;
    *sum_fl = s_fl / (double)L0;
    *sum_fl2 = s_fl2 / (double)L0;
}

/* out[0..1] = (<W_p>, se), out[2..9] = (m_fp, se, C_fp, se, m_fl, se, C_fl, se) */
void run_u1_lab(
    int L0, int L1, int L2, int L3, double beta,
    int n_therm, int n_meas, int n_or, int n_blocks,
    int cold_start, int do_slab, uint64_t seed,
    double *out
) {
    lattice_t lat; lat_init(&lat, L0, L1, L2, L3);
    rng_t rng; rng_seed(&rng, seed);
    double *th = (double *)malloc((size_t)lat.V * 4 * sizeof(double));
    for (int i = 0; i < lat.V * 4; ++i) th[i] = cold_start ? 0.0 : (2.0 * rng_u01(&rng) - 1.0) * M_PI;
    for (int s = 0; s < n_therm; ++s) {
        u1_sweep_hb(&lat, th, beta, &rng);
        for (int k = 0; k < n_or; ++k) u1_sweep_or(&lat, th);
    }
    int bs = n_meas / n_blocks;
    if (bs < 1) bs = 1;
    double *bp = (double *)calloc((size_t)n_blocks, sizeof(double));
    double *bfp = do_slab ? (double *)calloc((size_t)n_blocks, sizeof(double)) : NULL;
    double *bfp2 = do_slab ? (double *)calloc((size_t)n_blocks, sizeof(double)) : NULL;
    double *bfl = do_slab ? (double *)calloc((size_t)n_blocks, sizeof(double)) : NULL;
    double *bfl2 = do_slab ? (double *)calloc((size_t)n_blocks, sizeof(double)) : NULL;

    for (int b = 0; b < n_blocks; ++b) {
        for (int m = 0; m < bs; ++m) {
            u1_sweep_hb(&lat, th, beta, &rng);
            for (int k = 0; k < n_or; ++k) u1_sweep_or(&lat, th);
            bp[b] += u1_avg_plaquette(&lat, th);
            if (do_slab) {
                double fp, fp2, fl, fl2;
                u1_slab_observables(&lat, th, &fp, &fp2, &fl, &fl2);
                bfp[b] += fp; bfp2[b] += fp2; bfl[b] += fl; bfl2[b] += fl2;
            }
        }
        bp[b] /= (double)bs;
        if (do_slab) {
            bfp[b] /= (double)bs; bfp2[b] /= (double)bs;
            bfl[b] /= (double)bs; bfl2[b] /= (double)bs;
        }
    }
    double nb_fac = 1.0 / (double)(n_blocks * (n_blocks - 1));
    double jk_fac = (double)(n_blocks - 1) / (double)n_blocks;
    double mp = 0.0, vp = 0.0;
    for (int b = 0; b < n_blocks; ++b) mp += bp[b];
    mp /= n_blocks;
    for (int b = 0; b < n_blocks; ++b) { double d = bp[b] - mp; vp += d * d; }
    out[0] = mp; out[1] = sqrt(vp * nb_fac);

    if (do_slab) {
        double mfp = 0.0, mfp2 = 0.0, mfl = 0.0, mfl2 = 0.0;
        for (int b = 0; b < n_blocks; ++b) {
            mfp += bfp[b]; mfp2 += bfp2[b]; mfl += bfl[b]; mfl2 += bfl2[b];
        }
        mfp /= n_blocks; mfp2 /= n_blocks; mfl /= n_blocks; mfl2 /= n_blocks;
        double cfp = mfp2 - mfp * mfp, cfl = mfl2 - mfl * mfl;
        double vfp = 0.0, vcfp = 0.0, vfl = 0.0, vcfl = 0.0;
        for (int b = 0; b < n_blocks; ++b) {
            vfp += (bfp[b] - mfp) * (bfp[b] - mfp);
            vfl += (bfl[b] - mfl) * (bfl[b] - mfl);
            double jfp = (mfp * n_blocks - bfp[b]) / (n_blocks - 1);
            double jfp2 = (mfp2 * n_blocks - bfp2[b]) / (n_blocks - 1);
            vcfp += (jfp2 - jfp * jfp - cfp) * (jfp2 - jfp * jfp - cfp);
            double jfl = (mfl * n_blocks - bfl[b]) / (n_blocks - 1);
            double jfl2 = (mfl2 * n_blocks - bfl2[b]) / (n_blocks - 1);
            vcfl += (jfl2 - jfl * jfl - cfl) * (jfl2 - jfl * jfl - cfl);
        }
        out[2] = mfp; out[3] = sqrt(vfp * nb_fac);
        out[4] = cfp; out[5] = sqrt(vcfp * jk_fac);
        out[6] = mfl; out[7] = sqrt(vfl * nb_fac);
        out[8] = cfl; out[9] = sqrt(vcfl * jk_fac);
    }
    free(bp); free(bfp); free(bfp2); free(bfl); free(bfl2);
    free(th); lat_free(&lat);
}
