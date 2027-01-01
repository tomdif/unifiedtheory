/*
 * _wave16_5_clamped_ramp_kernel.c
 *
 * Wave 16.5 Targeted C-MC Kernel for TWO OpenAI Frontier Tests:
 *   1. WILSON_CLAMPED_GRID.md & WILSON_GRID_COERCIVITY.md:
 *      Direct nonlinear 4D SU(2) vs. 4D U(1) vs. 4D O(2) comparison of the
 *      sparse-grid clamped ensemble G_q (all links on 1D grid of spacing m
 *      fixed to I) against the unrestricted torus Z_q on L^4 (L = 8, 12; m = 4, 6):
 *        - Bulk & off-grid plaquette shift Delta <W_p>
 *        - Zero-momentum 0++ plaquette & 2x2 Wilson-loop time-slice correlators
 *        - Off-grid Polyakov-loop spatial-slice correlator C_Poly(dx)
 *        - Single-photon p=0 flux C_Phi(dt) and p_min=2pi/L C_phot(dt) correlators
 *          (measuring wireframe photon mass m_grid in U(1)/O(2) directly!)
 *   2. WILSON_OVERLAP_RAMP.md Eq. (2):
 *      Exact FLAT-boundary B_{L^4} (L = 2, 4, 6) sampling of all 6*L^3 vertical
 *      paths Y_{x,k} across 4D SU(2), 4D O(2), and 4D U(1), computing both the
 *      exact Eq. (2) mean bound sqrt(2 - 1/L) |mean(m_{x,k})| and RMS bound
 *      sqrt(2 - 1/L) sqrt(mean(m_{x,k}^2)) with 16-block jackknife SEs, PLUS
 *      exported exact G_even x G_{odd,int} gauge-invariance verifier!
 *
 * Strictly confined to route_f_formal_comp/.
 */

#include <math.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

/* ============================================================================
 * PRNG & Group Primitives (SU(2), O(2), U(1))
 * ============================================================================ */

typedef struct {
    uint64_t s[4];
    int has_gauss;
    double gauss_spare;
} rng_t;

static inline uint64_t splitmix64(uint64_t *x) {
    uint64_t z = (*x += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

static void rng_init(rng_t *r, uint64_t seed) {
    uint64_t x = seed ^ 0x94d049bb133111ebULL;
    for (int i = 0; i < 4; i++) r->s[i] = splitmix64(&x);
    r->has_gauss = 0; r->gauss_spare = 0.0;
}

static inline uint64_t rotl64(const uint64_t x, int k) { return (x << k) | (x >> (64 - k)); }

static inline uint64_t rng_u64(rng_t *r) {
    const uint64_t res = rotl64(r->s[1] * 5, 7) * 9;
    const uint64_t t = r->s[1] << 17;
    r->s[2] ^= r->s[0]; r->s[3] ^= r->s[1]; r->s[1] ^= r->s[2]; r->s[0] ^= r->s[3];
    r->s[2] ^= t; r->s[3] = rotl64(r->s[3], 45);
    return res;
}

static inline double rng_u01(rng_t *r) { return (rng_u64(r) >> 11) * (1.0 / 9007199254740992.0); }
static inline double rng_u01_pos(rng_t *r) { double u = rng_u01(r); return (u < 1e-16) ? 1e-16 : u; }

static inline double rng_normal(rng_t *r) {
    if (r->has_gauss) { r->has_gauss = 0; return r->gauss_spare; }
    double rad = sqrt(-2.0 * log(rng_u01_pos(r)));
    double ang = 2.0 * M_PI * rng_u01(r);
    r->gauss_spare = rad * sin(ang);
    r->has_gauss = 1;
    return rad * cos(ang);
}

typedef struct { double a0, a1, a2, a3; } su2_t;
typedef struct { int s; double th; } o2_t;

static inline double wrap_pi(double x) {
    while (x >  M_PI) x -= 2.0 * M_PI;
    while (x < -M_PI) x += 2.0 * M_PI;
    return x;
}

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
static inline su2_t su2_dag_mul(su2_t a, su2_t b) { return su2_mul(su2_dag(a), b); }
static inline su2_t su2_add(su2_t a, su2_t b) { return (su2_t){a.a0+b.a0, a.a1+b.a1, a.a2+b.a2, a.a3+b.a3}; }
static inline su2_t su2_scale(su2_t a, double c) { return (su2_t){c*a.a0, c*a.a1, c*a.a2, c*a.a3}; }
static inline double su2_dot(su2_t a, su2_t b) { return a.a0*b.a0 + a.a1*b.a1 + a.a2*b.a2 + a.a3*b.a3; }
static inline double su2_norm(su2_t a) { return sqrt(su2_dot(a, a)); }

static inline o2_t o2_mul(o2_t a, o2_t b) {
    return (o2_t){ a.s ^ b.s, wrap_pi((b.s ? -a.th : a.th) + b.th) };
}
static inline o2_t o2_inv(o2_t a) { return (o2_t){ a.s, a.s ? a.th : -a.th }; }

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
    double sc = rad / sqrt(v1*v1 + v2*v2 + v3*v3);
    return (su2_t){x0, sc*v1, sc*v2, sc*v3};
}

static double sample_vonmises(rng_t *r, double kappa) {
    if (kappa < 1e-6) return (2.0 * rng_u01(r) - 1.0) * M_PI;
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

/* ============================================================================
 * PART 1: WILSON_CLAMPED_GRID.md — Sparse Clamped 1D Wireframe Grid on L^4
 * ============================================================================ */

typedef struct {
    int L, V;
    int *up;
    int *dn;
    int *par;
    int *coords;
    unsigned char *clamped; /* 4*V: 1 if link (x, mu) is fixed to I */
} clat_t;

static inline int c_idx(int L, int x0, int x1, int x2, int x3) {
    return ((x0 * L + x1) * L + x2) * L + x3;
}

static void clat_init(clat_t *lat, int L, int m_grid) {
    lat->L = L;
    lat->V = L * L * L * L;
    lat->up = (int *)malloc((size_t)lat->V * 4 * sizeof(int));
    lat->dn = (int *)malloc((size_t)lat->V * 4 * sizeof(int));
    lat->par = (int *)malloc((size_t)lat->V * sizeof(int));
    lat->coords = (int *)malloc((size_t)lat->V * 4 * sizeof(int));
    lat->clamped = (unsigned char *)calloc((size_t)lat->V * 4, 1);

    for (int x0 = 0; x0 < L; x0++)
    for (int x1 = 0; x1 < L; x1++)
    for (int x2 = 0; x2 < L; x2++)
    for (int x3 = 0; x3 < L; x3++) {
        int x = c_idx(L, x0, x1, x2, x3);
        int cs[4] = {x0, x1, x2, x3};
        lat->par[x] = (x0 + x1 + x2 + x3) & 1;
        for (int mu = 0; mu < 4; mu++) lat->coords[4*x + mu] = cs[mu];
        lat->up[4*x + 0] = c_idx(L, (x0+1)%L, x1, x2, x3);
        lat->dn[4*x + 0] = c_idx(L, (x0+L-1)%L, x1, x2, x3);
        lat->up[4*x + 1] = c_idx(L, x0, (x1+1)%L, x2, x3);
        lat->dn[4*x + 1] = c_idx(L, x0, (x1+L-1)%L, x2, x3);
        lat->up[4*x + 2] = c_idx(L, x0, x1, (x2+1)%L, x3);
        lat->dn[4*x + 2] = c_idx(L, x0, x1, (x2+L-1)%L, x3);
        lat->up[4*x + 3] = c_idx(L, x0, x1, x2, (x3+1)%L);
        lat->dn[4*x + 3] = c_idx(L, x0, x1, x2, (x3+L-1)%L);
        if (m_grid > 0) {
            for (int mu = 0; mu < 4; mu++) {
                int on_grid = 1;
                for (int nu = 0; nu < 4; nu++) {
                    if (nu != mu && (cs[nu] % m_grid) != 0) { on_grid = 0; break; }
                }
                if (on_grid) lat->clamped[4*x + mu] = 1;
            }
        }
    }
}

static void clat_free(clat_t *lat) {
    free(lat->up); free(lat->dn); free(lat->par); free(lat->coords); free(lat->clamped);
}

static inline su2_t c_su2_staple(const clat_t *lat, const su2_t *U, int x, int mu) {
    su2_t H = {0, 0, 0, 0};
    int xpm = lat->up[4*x + mu];
    for (int nu = 0; nu < 4; nu++) {
        if (nu == mu) continue;
        int xpn = lat->up[4*x + nu];
        su2_t f1 = su2_mul(U[4*x + nu], U[4*xpn + mu]);
        H = su2_add(H, su2_mul_dag(f1, U[4*xpm + nu]));
        int xmn = lat->dn[4*x + nu];
        int xpm_mn = lat->dn[4*xpm + nu];
        su2_t b1 = su2_dag_mul(U[4*xmn + nu], U[4*xmn + mu]);
        H = su2_add(H, su2_mul(b1, U[4*xpm_mn + nu]));
    }
    return H;
}

static void c_su2_sweep(const clat_t *lat, su2_t *U, double beta, int mode, rng_t *rng) {
    for (int p = 0; p < 2; p++) {
        for (int mu = 0; mu < 4; mu++) {
            for (int x = 0; x < lat->V; x++) {
                if (lat->par[x] != p || lat->clamped[4*x + mu]) continue;
                su2_t H = c_su2_staple(lat, U, x, mu);
                double nrm = su2_norm(H);
                if (mode == 0) {
                    su2_t X = su2_sample_hb(rng, beta * nrm);
                    U[4*x + mu] = (nrm > 1e-12) ? su2_mul(X, su2_scale(H, 1.0 / nrm)) : X;
                } else if (nrm > 1e-12) {
                    su2_t Hb = su2_scale(H, 1.0 / nrm);
                    U[4*x + mu] = su2_mul(su2_mul_dag(Hb, U[4*x + mu]), Hb);
                }
            }
        }
    }
}

static inline void c_u1_staple(const clat_t *lat, const double *U, int x, int mu, double *hx, double *hy) {
    double sx = 0.0, sy = 0.0;
    int xpm = lat->up[4*x + mu];
    for (int nu = 0; nu < 4; nu++) {
        if (nu == mu) continue;
        int xpn = lat->up[4*x + nu];
        double a1 = U[4*x + nu] + U[4*xpn + mu] - U[4*xpm + nu];
        sx += cos(a1); sy += sin(a1);
        int xmn = lat->dn[4*x + nu];
        int xpm_mn = lat->dn[4*xpm + nu];
        double a2 = -U[4*xmn + nu] + U[4*xmn + mu] + U[4*xpm_mn + nu];
        sx += cos(a2); sy += sin(a2);
    }
    *hx = sx; *hy = sy;
}

static void c_u1_sweep(const clat_t *lat, double *U, double beta, int mode, rng_t *rng) {
    for (int p = 0; p < 2; p++) {
        for (int mu = 0; mu < 4; mu++) {
            for (int x = 0; x < lat->V; x++) {
                if (lat->par[x] != p || lat->clamped[4*x + mu]) continue;
                double hx, hy;
                c_u1_staple(lat, U, x, mu, &hx, &hy);
                double kap = beta * sqrt(hx*hx + hy*hy);
                double psi = atan2(hy, hx);
                if (mode == 0) {
                    U[4*x + mu] = wrap_pi(psi + sample_vonmises(rng, kap));
                } else if (kap > 1e-12) {
                    U[4*x + mu] = wrap_pi(2.0 * psi - U[4*x + mu]);
                }
            }
        }
    }
}

static inline void c_o2_staple(const clat_t *lat, const o2_t *U, int x, int mu, double sx[2], double sy[2]) {
    sx[0] = sx[1] = sy[0] = sy[1] = 0.0;
    int xpm = lat->up[4*x + mu];
    for (int nu = 0; nu < 4; nu++) {
        if (nu == mu) continue;
        int xpn = lat->up[4*x + nu];
        o2_t h1 = o2_mul(o2_mul(U[4*x + nu], U[4*xpn + mu]), o2_inv(U[4*xpm + nu]));
        sx[h1.s] += cos(h1.th); sy[h1.s] += sin(h1.th);
        int xmn = lat->dn[4*x + nu];
        int xpm_mn = lat->dn[4*xpm + nu];
        o2_t h2 = o2_mul(o2_mul(o2_inv(U[4*xmn + nu]), U[4*xmn + mu]), U[4*xpm_mn + nu]);
        sx[h2.s] += cos(h2.th); sy[h2.s] += sin(h2.th);
    }
}

static void c_o2_sweep(const clat_t *lat, o2_t *U, double beta, int mode, rng_t *rng) {
    for (int p = 0; p < 2; p++) {
        for (int mu = 0; mu < 4; mu++) {
            for (int x = 0; x < lat->V; x++) {
                if (lat->par[x] != p || lat->clamped[4*x + mu]) continue;
                double sx[2], sy[2];
                c_o2_staple(lat, U, x, mu, sx, sy);
                if (mode == 0) {
                    double k0 = beta * sqrt(sx[0]*sx[0] + sy[0]*sy[0]);
                    double k1 = beta * sqrt(sx[1]*sx[1] + sy[1]*sy[1]);
                    double l0 = log_i0(k0), l1 = log_i0(k1);
                    double p1 = 1.0 / (1.0 + exp(l0 - l1));
                    int sn = (rng_u01(rng) < p1) ? 1 : 0;
                    double kap = sn ? k1 : k0;
                    double psi = atan2(sy[sn], sx[sn]);
                    U[4*x + mu] = (o2_t){sn, wrap_pi(psi + sample_vonmises(rng, kap))};
                } else {
                    int s = U[4*x + mu].s;
                    double R = sqrt(sx[s]*sx[s] + sy[s]*sy[s]);
                    if (R > 1e-12) {
                        double psi = atan2(sy[s], sx[s]);
                        U[4*x + mu].th = wrap_pi(2.0 * psi - U[4*x + mu].th);
                    }
                }
            }
        }
    }
}

/*
 * EXPORTED: Clamped-grid vs free-torus simulation on L^4 (L <= 16).
 * Output buffers (each filled with block means across n_blocks):
 *   blk_scalars[n_blocks * 6]:
 *     0: bulk_plaq, 1: offgrid_plaq, 2: poly_off_mean, 3: poly_abs_mean,
 *     4: sp_plaq_slice_mean, 5: sp_2x2_slice_mean
 *   blk_c0pp[n_blocks * (L/2 + 1)]:   raw <P_sp(t) P_sp(t+dt)>
 *   blk_c2x2[n_blocks * (L/2 + 1)]:   raw <W2x2(t) W2x2(t+dt)>
 *   blk_cpoly[n_blocks * (L/2 + 1)]:  raw <Pi_sl(x1) Pi_sl(x1+dx)> (off-grid Polyakov slice)
 *   blk_cflux[n_blocks * (L/2 + 1)]:  raw p=0 magnetic flux <Phi(t) Phi(t+dt)> (U1/O2; 0 for SU2)
 *   blk_cphot[n_blocks * (L/2 + 1)]:  raw p_min=2pi/L single-photon <B(t) B*(t+dt)> (U1/O2; 0 for SU2)
 */
int run_clamped_grid_sim(
    int group_id, int L, int m_grid, double beta, int cold_start,
    int n_therm, int n_meas, int n_skip, int n_or, int n_blocks,
    uint64_t seed,
    double *blk_scalars,
    double *blk_c0pp,
    double *blk_c2x2,
    double *blk_cpoly,
    double *blk_cflux,
    double *blk_cphot
) {
    if (L < 4 || L > 16 || (L & 1) != 0 || n_blocks < 2) return -1;
    if (m_grid > 0 && (L % m_grid) != 0) return -1;
    const int H = L / 2 + 1;
    const int per_blk = n_meas / n_blocks;
    if (per_blk < 1) return -1;

    clat_t lat;
    clat_init(&lat, L, m_grid);
    size_t elem_sz = (group_id == 0) ? sizeof(su2_t) : ((group_id == 1) ? sizeof(o2_t) : sizeof(double));
    void *U_ptr = malloc((size_t)lat.V * 4 * elem_sz);

    rng_t rng;
    rng_init(&rng, seed);
    if (group_id == 0) {
        su2_t *U = (su2_t *)U_ptr;
        for (int i = 0; i < lat.V * 4; i++)
            U[i] = (cold_start || lat.clamped[i]) ? (su2_t){1,0,0,0} : su2_sample_hb(&rng, 0.0);
    } else if (group_id == 1) {
        o2_t *U = (o2_t *)U_ptr;
        for (int i = 0; i < lat.V * 4; i++)
            U[i] = (cold_start || lat.clamped[i]) ? (o2_t){0,0.0} : (o2_t){(int)(rng_u64(&rng)&1), (2.0*rng_u01(&rng)-1.0)*M_PI};
    } else {
        double *U = (double *)U_ptr;
        for (int i = 0; i < lat.V * 4; i++)
            U[i] = (cold_start || lat.clamped[i]) ? 0.0 : (2.0*rng_u01(&rng)-1.0)*M_PI;
    }

    for (int s = 0; s < n_therm; s++) {
        if (group_id == 0) {
            c_su2_sweep(&lat, (su2_t *)U_ptr, beta, 0, &rng);
            for (int k = 0; k < n_or; k++) c_su2_sweep(&lat, (su2_t *)U_ptr, beta, 1, &rng);
        } else if (group_id == 1) {
            c_o2_sweep(&lat, (o2_t *)U_ptr, beta, 0, &rng);
            for (int k = 0; k < n_or; k++) c_o2_sweep(&lat, (o2_t *)U_ptr, beta, 1, &rng);
        } else {
            c_u1_sweep(&lat, (double *)U_ptr, beta, 0, &rng);
            for (int k = 0; k < n_or; k++) c_u1_sweep(&lat, (double *)U_ptr, beta, 1, &rng);
        }
    }

    memset(blk_scalars, 0, (size_t)n_blocks * 6 * sizeof(double));
    memset(blk_c0pp,  0, (size_t)n_blocks * (size_t)H * sizeof(double));
    memset(blk_c2x2,  0, (size_t)n_blocks * (size_t)H * sizeof(double));
    memset(blk_cpoly, 0, (size_t)n_blocks * (size_t)H * sizeof(double));
    memset(blk_cflux, 0, (size_t)n_blocks * (size_t)H * sizeof(double));
    memset(blk_cphot, 0, (size_t)n_blocks * (size_t)H * sizeof(double));

    double cos_k[16], sin_k[16];
    for (int j = 0; j < L; j++) {
        double ang = 2.0 * M_PI * (double)j / (double)L;
        cos_k[j] = cos(ang); sin_k[j] = sin(ang);
    }

    const int n_plaq_tot = 6 * lat.V;
    const double inv_pb = 1.0 / (double)per_blk;
    const double inv_L = 1.0 / (double)L;
    const double inv_L3 = 1.0 / (double)(L * L * L);

    for (int blk = 0; blk < n_blocks; blk++) {
        double *bs = blk_scalars + blk * 6;
        double *c0 = blk_c0pp + blk * H;
        double *c2 = blk_c2x2 + blk * H;
        double *cp = blk_cpoly + blk * H;
        double *cf = blk_cflux + blk * H;
        double *ch = blk_cphot + blk * H;

        for (int m = 0; m < per_blk; m++) {
            for (int sk = 0; sk < n_skip; sk++) {
                if (group_id == 0) {
                    c_su2_sweep(&lat, (su2_t *)U_ptr, beta, 0, &rng);
                    for (int k = 0; k < n_or; k++) c_su2_sweep(&lat, (su2_t *)U_ptr, beta, 1, &rng);
                } else if (group_id == 1) {
                    c_o2_sweep(&lat, (o2_t *)U_ptr, beta, 0, &rng);
                    for (int k = 0; k < n_or; k++) c_o2_sweep(&lat, (o2_t *)U_ptr, beta, 1, &rng);
                } else {
                    c_u1_sweep(&lat, (double *)U_ptr, beta, 0, &rng);
                    for (int k = 0; k < n_or; k++) c_u1_sweep(&lat, (double *)U_ptr, beta, 1, &rng);
                }
            }

            double P_sp[16] = {0}, W2_sp[16] = {0}, Pi_sl[16] = {0};
            double Phi[3][16], Bre[3][16], Bim[3][16];
            memset(Phi, 0, sizeof(Phi)); memset(Bre, 0, sizeof(Bre)); memset(Bim, 0, sizeof(Bim));
            double sum_plaq = 0.0, sum_off_plaq = 0.0;
            int cnt_off_plaq = 0;

            /* 1. Plaquette, spatial 0++ slice, 2x2 spatial loop slice, magnetic flux & p_min photon */
            for (int t = 0; t < L; t++)
            for (int x1 = 0; x1 < L; x1++)
            for (int x2 = 0; x2 < L; x2++)
            for (int x3 = 0; x3 < L; x3++) {
                int x = c_idx(L, t, x1, x2, x3);
                int c_orth[3] = {x3, x1, x2}; /* transverse axis for planes (1,2),(2,3),(3,1) */
                for (int mu = 0; mu < 4; mu++)
                for (int nu = mu + 1; nu < 4; nu++) {
                    int xpm = lat.up[4*x + mu], xpn = lat.up[4*x + nu];
                    int any_cl = lat.clamped[4*x+mu] | lat.clamped[4*xpm+nu] | lat.clamped[4*xpn+mu] | lat.clamped[4*x+nu];
                    double wp = 0.0, sp_sin = 0.0;
                    if (group_id == 0) {
                        const su2_t *U = (const su2_t *)U_ptr;
                        su2_t p1 = su2_mul(U[4*x+mu], U[4*xpm+nu]);
                        su2_t p2 = su2_mul(U[4*x+nu], U[4*xpn+mu]);
                        wp = su2_dot(p1, p2);
                    } else if (group_id == 1) {
                        const o2_t *U = (const o2_t *)U_ptr;
                        o2_t pl = o2_mul(o2_mul(U[4*x+mu], U[4*xpm+nu]), o2_inv(o2_mul(U[4*x+nu], U[4*xpn+mu])));
                        if (pl.s == 0) { wp = cos(pl.th); sp_sin = sin(pl.th); }
                    } else {
                        const double *U = (const double *)U_ptr;
                        double th = U[4*x+mu] + U[4*xpm+nu] - U[4*xpn+mu] - U[4*x+nu];
                        wp = cos(th); sp_sin = sin(th);
                    }
                    sum_plaq += wp;
                    if (!any_cl) { sum_off_plaq += wp; cnt_off_plaq++; }
                    if (mu >= 1) {
                        P_sp[t] += wp;
                        int pl_id = (mu == 1 && nu == 2) ? 0 : ((mu == 2 && nu == 3) ? 1 : 2);
                        Phi[pl_id][t] += sp_sin;
                        int xo = c_orth[pl_id];
                        Bre[pl_id][t] += sp_sin * cos_k[xo];
                        Bim[pl_id][t] += sp_sin * sin_k[xo];
                    }
                }
                /* Spatial 2x2 Wilson loops in (1,2), (2,3), (3,1) for strong 0++ glueball overlap! */
                const int sp_mu[3] = {1, 2, 1};
                const int sp_nu[3] = {2, 3, 3};
                for (int pi = 0; pi < 3; pi++) {
                    int mu = sp_mu[pi], nu = sp_nu[pi];
                    int a1 = lat.up[4*x + mu], a2 = lat.up[4*a1 + mu];
                    int a3 = lat.up[4*a2 + nu];
                    int b1 = lat.up[4*x + nu], b2 = lat.up[4*b1 + nu];
                    int b3 = lat.up[4*b2 + mu];
                    double w2 = 0.0;
                    if (group_id == 0) {
                        const su2_t *U = (const su2_t *)U_ptr;
                        su2_t top = su2_mul(su2_mul(U[4*x+mu], U[4*a1+mu]), su2_mul(U[4*a2+nu], U[4*a3+nu]));
                        su2_t bot = su2_mul(su2_mul(U[4*x+nu], U[4*b1+nu]), su2_mul(U[4*b2+mu], U[4*b3+mu]));
                        w2 = su2_dot(top, bot);
                    } else if (group_id == 1) {
                        const o2_t *U = (const o2_t *)U_ptr;
                        o2_t top = o2_mul(o2_mul(U[4*x+mu], U[4*a1+mu]), o2_mul(U[4*a2+nu], U[4*a3+nu]));
                        o2_t bot = o2_mul(o2_mul(U[4*x+nu], U[4*b1+nu]), o2_mul(U[4*b2+mu], U[4*b3+mu]));
                        o2_t lp = o2_mul(top, o2_inv(bot));
                        if (lp.s == 0) w2 = cos(lp.th);
                    } else {
                        const double *U = (const double *)U_ptr;
                        double th = (U[4*x+mu] + U[4*a1+mu] + U[4*a2+nu] + U[4*a3+nu])
                                  - (U[4*x+nu] + U[4*b1+nu] + U[4*b2+mu] + U[4*b3+mu]);
                        w2 = cos(th);
                    }
                    W2_sp[t] += w2;
                }
            }

            /* 2. Off-grid Polyakov loops grouped by x1 slice (excluding clamped time columns!) */
            double sum_poly = 0.0;
            int cnt_poly_off = 0;
            for (int x1 = 0; x1 < L; x1++) {
                int cnt_sl = 0;
                double sl_sum = 0.0;
                for (int x2 = 0; x2 < L; x2++)
                for (int x3 = 0; x3 < L; x3++) {
                    if (m_grid > 0 && (x1 % m_grid == 0) && (x2 % m_grid == 0) && (x3 % m_grid == 0)) continue;
                    double pv = 0.0;
                    if (group_id == 0) {
                        const su2_t *U = (const su2_t *)U_ptr;
                        su2_t P = {1, 0, 0, 0};
                        for (int t = 0; t < L; t++) P = su2_mul(P, U[4*c_idx(L, t, x1, x2, x3) + 0]);
                        pv = P.a0;
                    } else if (group_id == 1) {
                        const o2_t *U = (const o2_t *)U_ptr;
                        o2_t P = {0, 0.0};
                        for (int t = 0; t < L; t++) P = o2_mul(P, U[4*c_idx(L, t, x1, x2, x3) + 0]);
                        pv = (P.s == 0) ? cos(P.th) : 0.0;
                    } else {
                        const double *U = (const double *)U_ptr;
                        double th = 0.0;
                        for (int t = 0; t < L; t++) th += U[4*c_idx(L, t, x1, x2, x3) + 0];
                        pv = cos(th);
                    }
                    sl_sum += pv; cnt_sl++;
                    sum_poly += pv; cnt_poly_off++;
                }
                Pi_sl[x1] = (cnt_sl > 0) ? (sl_sum / (double)cnt_sl) : 0.0;
            }

            /* Normalize slice observables per 3D spatial volume */
            double mPsp = 0.0, mW2 = 0.0;
            for (int t = 0; t < L; t++) {
                P_sp[t] *= (inv_L3 / 3.0);
                W2_sp[t] *= (inv_L3 / 3.0);
                mPsp += P_sp[t]; mW2 += W2_sp[t];
                for (int pi = 0; pi < 3; pi++) {
                    Phi[pi][t] *= inv_L3;
                    Bre[pi][t] *= inv_L3;
                    Bim[pi][t] *= inv_L3;
                }
            }
            mPsp *= inv_L; mW2 *= inv_L;
            double poly_mean = (cnt_poly_off > 0) ? (sum_poly / (double)cnt_poly_off) : 0.0;

            bs[0] += sum_plaq / (double)n_plaq_tot;
            bs[1] += (cnt_off_plaq > 0) ? (sum_off_plaq / (double)cnt_off_plaq) : 0.0;
            bs[2] += poly_mean;
            bs[3] += fabs(poly_mean);
            bs[4] += mPsp;
            bs[5] += mW2;

            for (int dt = 0; dt < H; dt++) {
                double s0 = 0.0, s2 = 0.0, sp = 0.0, sf = 0.0, sh = 0.0;
                for (int t = 0; t < L; t++) {
                    int t2 = (t + dt) % L;
                    s0 += P_sp[t] * P_sp[t2];
                    s2 += W2_sp[t] * W2_sp[t2];
                    sp += Pi_sl[t] * Pi_sl[t2];
                    for (int pi = 0; pi < 3; pi++) {
                        sf += Phi[pi][t] * Phi[pi][t2];
                        sh += Bre[pi][t] * Bre[pi][t2] + Bim[pi][t] * Bim[pi][t2];
                    }
                }
                c0[dt] += s0 * inv_L;
                c2[dt] += s2 * inv_L;
                cp[dt] += sp * inv_L;
                cf[dt] += (sf * inv_L) / 3.0;
                ch[dt] += (sh * inv_L) / 3.0;
            }
        }
        for (int i = 0; i < 6; i++) bs[i] *= inv_pb;
        for (int dt = 0; dt < H; dt++) {
            c0[dt] *= inv_pb; c2[dt] *= inv_pb; cp[dt] *= inv_pb;
            cf[dt] *= inv_pb; ch[dt] *= inv_pb;
        }
    }

    free(U_ptr);
    clat_free(&lat);
    return 0;
}

/* ============================================================================
 * PART 2: WILSON_OVERLAP_RAMP.md Eq. (2) — Exact Flat-Boundary Vertical Paths
 *         on B_{L^4} (L = 2, 4, 6) for SU(2), O(2), and U(1)
 * ============================================================================ */

static inline int ramp_star_idx(int L, int x0, int x1, int x2, int x3) {
    /* Canonical index among L^4/2 even vertices in [0, L-1]^4 */
    return (((x0 * L + x1) * L + x2) * L + x3) >> 1;
}

/* Build B_{L^4} flat-boundary spoke adjacency tables */
typedef struct {
    int L, n_stars, n_spokes, n_bdy, n_int_plaqs;
    int *bdy_deg;
    int (*bdy_nbr)[6];
    int *int_deg;
    int (*int_partner)[6];
    int (*int_o1)[6];
    int (*int_o2)[6];
} bl4_flat_t;

static void bl4_flat_init(bl4_flat_t *g, int L) {
    const int d4[8][4] = {
        {1,0,0,0},{-1,0,0,0},{0,1,0,0},{0,-1,0,0},
        {0,0,1,0},{0,0,-1,0},{0,0,0,1},{0,0,0,-1}
    };
    g->L = L;
    g->n_stars = (L * L * L * L) / 2;
    g->n_spokes = 8 * g->n_stars;
    g->n_bdy = 0;
    g->n_int_plaqs = 0;
    g->bdy_deg = (int *)calloc((size_t)g->n_spokes, sizeof(int));
    g->bdy_nbr = (int (*)[6])calloc((size_t)g->n_spokes, sizeof(*g->bdy_nbr));
    g->int_deg = (int *)calloc((size_t)g->n_spokes, sizeof(int));
    g->int_partner = (int (*)[6])calloc((size_t)g->n_spokes, sizeof(*g->int_partner));
    g->int_o1 = (int (*)[6])calloc((size_t)g->n_spokes, sizeof(*g->int_o1));
    g->int_o2 = (int (*)[6])calloc((size_t)g->n_spokes, sizeof(*g->int_o2));

    for (int x0 = 0; x0 < L; x0++)
    for (int x1 = 0; x1 < L; x1++)
    for (int x2 = 0; x2 < L; x2++)
    for (int x3 = 0; x3 < L; x3++) {
        if (((x0 + x1 + x2 + x3) & 1) != 0) continue;
        int s = ramp_star_idx(L, x0, x1, x2, x3);
        int v[4] = {x0, x1, x2, x3};
        for (int la = 0; la < 8; la++) {
            for (int lb = la + 1; lb < 8; lb++) {
                if ((la >> 1) == (lb >> 1)) continue;
                int opp[4];
                int inside = 1;
                for (int c = 0; c < 4; c++) {
                    opp[c] = v[c] + d4[la][c] + d4[lb][c];
                    if (opp[c] < 0 || opp[c] >= L) inside = 0;
                }
                int ga = 8 * s + la, gb = 8 * s + lb;
                if (!inside) {
                    g->bdy_nbr[ga][g->bdy_deg[ga]++] = gb;
                    g->bdy_nbr[gb][g->bdy_deg[gb]++] = ga;
                    g->n_bdy++;
                } else {
                    int s2 = ramp_star_idx(L, opp[0], opp[1], opp[2], opp[3]);
                    int o1 = 8 * s2 + (lb ^ 1);
                    int o2 = 8 * s2 + (la ^ 1);
                    /* Register each interior plaquette once (when s < s2) */
                    if (s < s2) {
                        g->int_partner[ga][g->int_deg[ga]] = gb; g->int_o1[ga][g->int_deg[ga]] = o1; g->int_o2[ga][g->int_deg[ga]] = o2; g->int_deg[ga]++;
                        g->int_partner[gb][g->int_deg[gb]] = ga; g->int_o1[gb][g->int_deg[gb]] = o2; g->int_o2[gb][g->int_deg[gb]] = o1; g->int_deg[gb]++;
                        g->int_partner[o1][g->int_deg[o1]] = o2; g->int_o1[o1][g->int_deg[o1]] = ga; g->int_o2[o1][g->int_deg[o1]] = gb; g->int_deg[o1]++;
                        g->int_partner[o2][g->int_deg[o2]] = o1; g->int_o1[o2][g->int_deg[o2]] = gb; g->int_o2[o2][g->int_deg[o2]] = ga; g->int_deg[o2]++;
                        g->n_int_plaqs++;
                    }
                }
            }
        }
    }
}

static void bl4_flat_free(bl4_flat_t *g) {
    free(g->bdy_deg); free(g->bdy_nbr);
    free(g->int_deg); free(g->int_partner); free(g->int_o1); free(g->int_o2);
}

/* Compute all 6*L^3 WILSON_OVERLAP_RAMP Eq. (2) vertical path traces tau(Y_{x,k}) */
static void eval_ramp_paths_su2(int L, const su2_t *U, double *y_out) {
    int idx = 0;
    for (int x1 = 0; x1 < L; x1++)
    for (int x2 = 0; x2 < L; x2++)
    for (int x3 = 0; x3 < L; x3++) {
        int even0 = (((x1 + x2 + x3) & 1) == 0);
        for (int k = 2; k < 8; k++) {
            su2_t Y = {1, 0, 0, 0};
            if (even0) {
                int s0 = ramp_star_idx(L, 0, x1, x2, x3);
                Y = su2_mul_dag(U[8*s0 + k], U[8*s0 + 0]);
                for (int t = 2; t <= L - 2; t += 2) {
                    int st = ramp_star_idx(L, t, x1, x2, x3);
                    Y = su2_mul(Y, su2_mul_dag(U[8*st + 1], U[8*st + 0]));
                }
            } else {
                for (int t = 1; t <= L - 3; t += 2) {
                    int st = ramp_star_idx(L, t, x1, x2, x3);
                    Y = su2_mul(Y, su2_mul_dag(U[8*st + 1], U[8*st + 0]));
                }
                int sL = ramp_star_idx(L, L - 1, x1, x2, x3);
                Y = su2_mul(Y, su2_mul_dag(U[8*sL + 1], U[8*sL + k]));
            }
            y_out[idx++] = Y.a0;
        }
    }
}

static void eval_ramp_paths_o2(int L, const o2_t *U, double *y_out) {
    int idx = 0;
    for (int x1 = 0; x1 < L; x1++)
    for (int x2 = 0; x2 < L; x2++)
    for (int x3 = 0; x3 < L; x3++) {
        int even0 = (((x1 + x2 + x3) & 1) == 0);
        for (int k = 2; k < 8; k++) {
            o2_t Y = {0, 0.0};
            if (even0) {
                int s0 = ramp_star_idx(L, 0, x1, x2, x3);
                Y = o2_mul(U[8*s0 + k], o2_inv(U[8*s0 + 0]));
                for (int t = 2; t <= L - 2; t += 2) {
                    int st = ramp_star_idx(L, t, x1, x2, x3);
                    Y = o2_mul(Y, o2_mul(U[8*st + 1], o2_inv(U[8*st + 0])));
                }
            } else {
                for (int t = 1; t <= L - 3; t += 2) {
                    int st = ramp_star_idx(L, t, x1, x2, x3);
                    Y = o2_mul(Y, o2_mul(U[8*st + 1], o2_inv(U[8*st + 0])));
                }
                int sL = ramp_star_idx(L, L - 1, x1, x2, x3);
                Y = o2_mul(Y, o2_mul(U[8*sL + 1], o2_inv(U[8*sL + k])));
            }
            y_out[idx++] = (Y.s == 0) ? cos(Y.th) : 0.0;
        }
    }
}

static void eval_ramp_paths_u1(int L, const double *U, double *y_out) {
    int idx = 0;
    for (int x1 = 0; x1 < L; x1++)
    for (int x2 = 0; x2 < L; x2++)
    for (int x3 = 0; x3 < L; x3++) {
        int even0 = (((x1 + x2 + x3) & 1) == 0);
        for (int k = 2; k < 8; k++) {
            double ang = 0.0;
            if (even0) {
                int s0 = ramp_star_idx(L, 0, x1, x2, x3);
                ang = U[8*s0 + k] - U[8*s0 + 0];
                for (int t = 2; t <= L - 2; t += 2) {
                    int st = ramp_star_idx(L, t, x1, x2, x3);
                    ang += U[8*st + 1] - U[8*st + 0];
                }
            } else {
                for (int t = 1; t <= L - 3; t += 2) {
                    int st = ramp_star_idx(L, t, x1, x2, x3);
                    ang += U[8*st + 1] - U[8*st + 0];
                }
                int sL = ramp_star_idx(L, L - 1, x1, x2, x3);
                ang += U[8*sL + 1] - U[8*sL + k];
            }
            y_out[idx++] = cos(ang);
        }
    }
}

/* EXPORTED exact gauge-invariance verifier for all 6*L^3 vertical paths Y_{x,k} (returns max err) */
double test_ramp_gauge_inv_su2(int L, uint64_t seed) {
    const int d4[8][4] = {
        {1,0,0,0},{-1,0,0,0},{0,1,0,0},{0,-1,0,0},
        {0,0,1,0},{0,0,-1,0},{0,0,0,1},{0,0,0,-1}
    };
    int n_stars = (L * L * L * L) / 2;
    int n_spokes = 8 * n_stars;
    int n_paths = 6 * L * L * L;
    su2_t *U = (su2_t *)malloc((size_t)n_spokes * sizeof(su2_t));
    su2_t *Ug = (su2_t *)malloc((size_t)n_spokes * sizeof(su2_t));
    double *y0 = (double *)malloc((size_t)n_paths * sizeof(double));
    double *yg = (double *)malloc((size_t)n_paths * sizeof(double));
    rng_t rng; rng_init(&rng, seed);
    for (int i = 0; i < n_spokes; i++) { U[i] = su2_sample_hb(&rng, 0.0); Ug[i] = U[i]; }
    eval_ramp_paths_su2(L, U, y0);
    /* Apply random G_even (right) on ALL stars */
    for (int s = 0; s < n_stars; s++) {
        su2_t gs = su2_sample_hb(&rng, 0.0);
        for (int j = 0; j < 8; j++) Ug[8*s + j] = su2_mul(Ug[8*s + j], gs);
    }
    /* Apply random G_{odd,int} (left) on ALL strictly interior odd vertices in [1, L-2]^4 */
    for (int o0 = 1; o0 <= L - 2; o0++)
    for (int o1 = 1; o1 <= L - 2; o1++)
    for (int o2 = 1; o2 <= L - 2; o2++)
    for (int o3 = 1; o3 <= L - 2; o3++) {
        if (((o0 + o1 + o2 + o3) & 1) == 0) continue;
        su2_t ho = su2_sample_hb(&rng, 0.0);
        int oc[4] = {o0, o1, o2, o3};
        for (int d = 0; d < 8; d++) {
            int ev[4];
            for (int c = 0; c < 4; c++) ev[c] = oc[c] - d4[d][c];
            int sv = ramp_star_idx(L, ev[0], ev[1], ev[2], ev[3]);
            Ug[8*sv + d] = su2_mul(ho, Ug[8*sv + d]);
        }
    }
    eval_ramp_paths_su2(L, Ug, yg);
    double max_err = 0.0;
    for (int i = 0; i < n_paths; i++) {
        double e = fabs(y0[i] - yg[i]);
        if (e > max_err) max_err = e;
    }
    free(U); free(Ug); free(y0); free(yg);
    return max_err;
}

/*
 * EXPORTED: Sample FLAT-boundary B_{L^4} and return per-block per-path means
 *   blk_m[n_blocks * (6*L^3)] and blk_S[n_blocks] (mean total action S_tot).
 */
int run_overlap_ramp_flat(
    int group_id, int L, double beta, int cold_start,
    int n_therm, int n_meas, int n_skip, int n_or, int n_blocks,
    uint64_t seed,
    double *blk_m,
    double *blk_S
) {
    if (L != 2 && L != 4 && L != 6) return -1;
    const int per_blk = n_meas / n_blocks;
    if (n_blocks < 2 || per_blk < 1) return -1;
    const int n_paths = 6 * L * L * L;

    bl4_flat_t g;
    bl4_flat_init(&g, L);
    size_t elem_sz = (group_id == 0) ? sizeof(su2_t) : ((group_id == 1) ? sizeof(o2_t) : sizeof(double));
    void *U_ptr = malloc((size_t)g.n_spokes * elem_sz);
    int *perm = (int *)malloc((size_t)g.n_spokes * sizeof(int));
    for (int i = 0; i < g.n_spokes; i++) perm[i] = i;

    rng_t rng; rng_init(&rng, seed);
    if (group_id == 0) {
        su2_t *U = (su2_t *)U_ptr;
        for (int i = 0; i < g.n_spokes; i++) U[i] = cold_start ? (su2_t){1,0,0,0} : su2_sample_hb(&rng, 0.0);
    } else if (group_id == 1) {
        o2_t *U = (o2_t *)U_ptr;
        for (int i = 0; i < g.n_spokes; i++)
            U[i] = cold_start ? (o2_t){0,0.0} : (o2_t){(int)(rng_u64(&rng)&1), (2.0*rng_u01(&rng)-1.0)*M_PI};
    } else {
        double *U = (double *)U_ptr;
        for (int i = 0; i < g.n_spokes; i++) U[i] = cold_start ? 0.0 : (2.0*rng_u01(&rng)-1.0)*M_PI;
    }

    #define DO_RAMP_SWEEP(MODE) do { \
        for (int ii = g.n_spokes - 1; ii > 0; ii--) { \
            int jj = (int)(rng_u64(&rng) % (uint64_t)(ii + 1)); \
            int tmp = perm[ii]; perm[ii] = perm[jj]; perm[jj] = tmp; \
        } \
        for (int idx_s = 0; idx_s < g.n_spokes; idx_s++) { \
            int a = perm[idx_s]; \
            if (group_id == 0) { \
                su2_t *U = (su2_t *)U_ptr; \
                su2_t S = {0, 0, 0, 0}; \
                for (int m = 0; m < g.bdy_deg[a]; m++) S = su2_add(S, U[g.bdy_nbr[a][m]]); \
                for (int m = 0; m < g.int_deg[a]; m++) { \
                    su2_t xo = su2_mul_dag(U[g.int_o1[a][m]], U[g.int_o2[a][m]]); \
                    S = su2_add(S, su2_mul(xo, U[g.int_partner[a][m]])); \
                } \
                double nrm = su2_norm(S); \
                if ((MODE) == 0) { \
                    su2_t X = su2_sample_hb(&rng, beta * nrm); \
                    U[a] = (nrm > 1e-12) ? su2_mul(X, su2_scale(S, 1.0 / nrm)) : X; \
                } else if (nrm > 1e-12) { \
                    su2_t Sb = su2_scale(S, 1.0 / nrm); \
                    U[a] = su2_mul(su2_mul_dag(Sb, U[a]), Sb); \
                } \
            } else if (group_id == 1) { \
                o2_t *U = (o2_t *)U_ptr; \
                double sx[2] = {0, 0}, sy[2] = {0, 0}; \
                for (int m = 0; m < g.bdy_deg[a]; m++) { \
                    o2_t nb = U[g.bdy_nbr[a][m]]; \
                    sx[nb.s] += cos(nb.th); sy[nb.s] += sin(nb.th); \
                } \
                for (int m = 0; m < g.int_deg[a]; m++) { \
                    o2_t xo = o2_mul(U[g.int_o1[a][m]], o2_inv(U[g.int_o2[a][m]])); \
                    o2_t sb = o2_mul(xo, U[g.int_partner[a][m]]); \
                    sx[sb.s] += cos(sb.th); sy[sb.s] += sin(sb.th); \
                } \
                if ((MODE) == 0) { \
                    double k0 = beta * sqrt(sx[0]*sx[0] + sy[0]*sy[0]); \
                    double k1 = beta * sqrt(sx[1]*sx[1] + sy[1]*sy[1]); \
                    double p1 = 1.0 / (1.0 + exp(log_i0(k0) - log_i0(k1))); \
                    int sn = (rng_u01(&rng) < p1) ? 1 : 0; \
                    U[a] = (o2_t){sn, wrap_pi(atan2(sy[sn], sx[sn]) + sample_vonmises(&rng, sn ? k1 : k0))}; \
                } else { \
                    int sn = U[a].s; double R = sqrt(sx[sn]*sx[sn] + sy[sn]*sy[sn]); \
                    if (R > 1e-12) U[a].th = wrap_pi(2.0 * atan2(sy[sn], sx[sn]) - U[a].th); \
                } \
            } else { \
                double *U = (double *)U_ptr; \
                double sx = 0.0, sy = 0.0; \
                for (int m = 0; m < g.bdy_deg[a]; m++) { double ang = U[g.bdy_nbr[a][m]]; sx += cos(ang); sy += sin(ang); } \
                for (int m = 0; m < g.int_deg[a]; m++) { \
                    double ang = U[g.int_partner[a][m]] + U[g.int_o1[a][m]] - U[g.int_o2[a][m]]; \
                    sx += cos(ang); sy += sin(ang); \
                } \
                double kap = beta * sqrt(sx*sx + sy*sy), psi = atan2(sy, sx); \
                if ((MODE) == 0) U[a] = wrap_pi(psi + sample_vonmises(&rng, kap)); \
                else if (kap > 1e-12) U[a] = wrap_pi(2.0 * psi - U[a]); \
            } \
        } \
    } while (0)

    for (int t = 0; t < n_therm; t++) {
        DO_RAMP_SWEEP(0);
        for (int o = 0; o < n_or; o++) DO_RAMP_SWEEP(1);
    }

    double *y_tmp = (double *)malloc((size_t)n_paths * sizeof(double));
    memset(blk_m, 0, (size_t)n_blocks * (size_t)n_paths * sizeof(double));
    memset(blk_S, 0, (size_t)n_blocks * sizeof(double));
    const double inv_pb = 1.0 / (double)per_blk;

    for (int blk = 0; blk < n_blocks; blk++) {
        double *bm = blk_m + (size_t)blk * (size_t)n_paths;
        double s_acc = 0.0;
        for (int m = 0; m < per_blk; m++) {
            for (int sk = 0; sk < n_skip; sk++) {
                DO_RAMP_SWEEP(0);
                for (int o = 0; o < n_or; o++) DO_RAMP_SWEEP(1);
            }
            if (group_id == 0) eval_ramp_paths_su2(L, (const su2_t *)U_ptr, y_tmp);
            else if (group_id == 1) eval_ramp_paths_o2(L, (const o2_t *)U_ptr, y_tmp);
            else eval_ramp_paths_u1(L, (const double *)U_ptr, y_tmp);
            for (int i = 0; i < n_paths; i++) bm[i] += y_tmp[i];

            /* Total action S = sum_p (1 - tau(U_p)) via spoke-sum / 2 (bdy) + / 4 (int) */
            double act_b = 0.0, act_i = 0.0;
            for (int a = 0; a < g.n_spokes; a++) {
                if (group_id == 0) {
                    const su2_t *U = (const su2_t *)U_ptr;
                    for (int k = 0; k < g.bdy_deg[a]; k++) act_b += 1.0 - su2_dot(U[a], U[g.bdy_nbr[a][k]]);
                    for (int k = 0; k < g.int_deg[a]; k++) {
                        su2_t xa = su2_mul_dag(U[a], U[g.int_partner[a][k]]);
                        su2_t xb = su2_mul_dag(U[g.int_o1[a][k]], U[g.int_o2[a][k]]);
                        act_i += 1.0 - su2_dot(xa, xb);
                    }
                } else if (group_id == 1) {
                    const o2_t *U = (const o2_t *)U_ptr;
                    for (int k = 0; k < g.bdy_deg[a]; k++) {
                        o2_t d = o2_mul(U[a], o2_inv(U[g.bdy_nbr[a][k]]));
                        act_b += 1.0 - ((d.s == 0) ? cos(d.th) : 0.0);
                    }
                    for (int k = 0; k < g.int_deg[a]; k++) {
                        o2_t xa = o2_mul(U[a], o2_inv(U[g.int_partner[a][k]]));
                        o2_t xb = o2_mul(U[g.int_o1[a][k]], o2_inv(U[g.int_o2[a][k]]));
                        o2_t d = o2_mul(xa, o2_inv(xb));
                        act_i += 1.0 - ((d.s == 0) ? cos(d.th) : 0.0);
                    }
                } else {
                    const double *U = (const double *)U_ptr;
                    for (int k = 0; k < g.bdy_deg[a]; k++) act_b += 1.0 - cos(U[a] - U[g.bdy_nbr[a][k]]);
                    for (int k = 0; k < g.int_deg[a]; k++)
                        act_i += 1.0 - cos((U[a] - U[g.int_partner[a][k]]) - (U[g.int_o1[a][k]] - U[g.int_o2[a][k]]));
                }
            }
            s_acc += 0.5 * act_b + 0.25 * act_i;
        }
        for (int i = 0; i < n_paths; i++) bm[i] *= inv_pb;
        blk_S[blk] = s_acc * inv_pb;
    }

    #undef DO_RAMP_SWEEP
    free(y_tmp); free(U_ptr); free(perm);
    bl4_flat_free(&g);
    return 0;
}

/* ============================================================================
 * PART 3: Reflection-Positivity-Preserving Blocking Diagnostic
 *         4D sym27 (breaks site-RP -> <R_1x2> < <P>^2)
 *         vs. Temporal-RP-Preserving 3D sym9 (in t=2T) + straight-2 temporal
 *         (preserves site-RP across t=const -> <R_{2t x 1s}> >= <P_temp>^2!)
 * ============================================================================ */

typedef struct { int len; int ax[8]; int sg[8]; double w; } rp_path_t;
static rp_path_t g_rp_sym27[4][79];
static rp_path_t g_rp_sym9[3][13]; /* spatial axes mu=1,2,3 -> idx mu-1 */
static int g_rp_stencils_ready = 0;

static void init_rp_stencils(void) {
    if (g_rp_stencils_ready) return;
    static const int perms[6][3] = {
        {0,1,2},{0,2,1},{1,0,2},{1,2,0},{2,0,1},{2,1,0}
    };
    static const int p_idx_h2[2] = {0, 2};
    /* 1. Exact 4D canonical binomial 79-path sym27 */
    for (int mu = 0; mu < 4; mu++) {
        int tr[3], ti = 0;
        for (int a = 0; a < 4; a++) if (a != mu) tr[ti++] = a;
        int cnt = 0;
        for (int d0 = -1; d0 <= 1; d0++)
        for (int d1 = -1; d1 <= 1; d1++)
        for (int d2 = -1; d2 <= 1; d2++) {
            int ds[3] = {d0, d1, d2};
            double w_off = 1.0;
            int nz_ax[3], nz_sg[3], h = 0;
            for (int k = 0; k < 3; k++) {
                w_off *= (ds[k] == 0) ? 0.5 : 0.25;
                if (ds[k] != 0) { nz_ax[h] = tr[k]; nz_sg[h] = ds[k]; h++; }
            }
            int nperm = (h == 0) ? 1 : ((h == 1) ? 1 : ((h == 2) ? 2 : 6));
            double w = w_off / (double)nperm;
            for (int pi = 0; pi < nperm; pi++) {
                int pp = (h == 2) ? p_idx_h2[pi] : pi;
                rp_path_t *p = &g_rp_sym27[mu][cnt++];
                p->w = w;
                int L = 0;
                for (int k = 0; k < h; k++) { p->ax[L] = nz_ax[perms[pp][k]]; p->sg[L] = nz_sg[perms[pp][k]]; L++; }
                p->ax[L] = mu; p->sg[L] = 1; L++;
                p->ax[L] = mu; p->sg[L] = 1; L++;
                for (int k = h - 1; k >= 0; k--) { p->ax[L] = nz_ax[perms[pp][k]]; p->sg[L] = -nz_sg[perms[pp][k]]; L++; }
                p->len = L;
            }
        }
    }
    /* 2. Exact 3D spatial-only binomial 13-path sym9 (strictly inside t = const!) */
    for (int mu = 1; mu <= 3; mu++) {
        int tr[2], ti = 0;
        for (int a = 1; a <= 3; a++) if (a != mu) tr[ti++] = a;
        int cnt = 0;
        for (int d0 = -1; d0 <= 1; d0++)
        for (int d1 = -1; d1 <= 1; d1++) {
            int ds[2] = {d0, d1};
            double w_off = 1.0;
            int nz_ax[2], nz_sg[2], h = 0;
            for (int k = 0; k < 2; k++) {
                w_off *= (ds[k] == 0) ? 0.5 : 0.25;
                if (ds[k] != 0) { nz_ax[h] = tr[k]; nz_sg[h] = ds[k]; h++; }
            }
            int nperm = (h == 2) ? 2 : 1;
            double w = w_off / (double)nperm;
            for (int pi = 0; pi < nperm; pi++) {
                int pp = (h == 2) ? p_idx_h2[pi] : 0;
                rp_path_t *p = &g_rp_sym9[mu - 1][cnt++];
                p->w = w;
                int L = 0;
                for (int k = 0; k < h; k++) { p->ax[L] = nz_ax[perms[pp][k]]; p->sg[L] = nz_sg[perms[pp][k]]; L++; }
                p->ax[L] = mu; p->sg[L] = 1; L++;
                p->ax[L] = mu; p->sg[L] = 1; L++;
                for (int k = h - 1; k >= 0; k--) { p->ax[L] = nz_ax[perms[pp][k]]; p->sg[L] = -nz_sg[perms[pp][k]]; L++; }
                p->len = L;
            }
        }
    }
    g_rp_stencils_ready = 1;
}

static void rp_block_su2(
    const clat_t *fine, const su2_t *U,
    const clat_t *coarse, su2_t *V,
    int is_rp_spatial, double alpha_kappa, rng_t *rng
) {
    init_rp_stencils();
    for (int cx = 0; cx < coarse->V; cx++) {
        int fx0 = 2 * coarse->coords[4*cx+0], fx1 = 2 * coarse->coords[4*cx+1];
        int fx2 = 2 * coarse->coords[4*cx+2], fx3 = 2 * coarse->coords[4*cx+3];
        int fbase = c_idx(fine->L, fx0, fx1, fx2, fx3);
        for (int mu = 0; mu < 4; mu++) {
            su2_t P = su2_mul(U[4*fbase + mu], U[4*fine->up[4*fbase + mu] + mu]);
            su2_t B = {0, 0, 0, 0};
            if (is_rp_spatial && mu == 0) {
                B = P; /* strictly straight length-2 temporal link inside [2T, 2T+2]! */
            } else {
                const rp_path_t *plist = is_rp_spatial ? g_rp_sym9[mu - 1] : g_rp_sym27[mu];
                int npaths = is_rp_spatial ? 13 : 79;
                for (int pi = 0; pi < npaths; pi++) {
                    const rp_path_t *path = &plist[pi];
                    int cur = fbase;
                    su2_t prod = {1, 0, 0, 0};
                    for (int s = 0; s < path->len; s++) {
                        int ax = path->ax[s];
                        if (path->sg[s] == 1) { prod = su2_mul(prod, U[4*cur + ax]); cur = fine->up[4*cur + ax]; }
                        else { cur = fine->dn[4*cur + ax]; prod = su2_mul_dag(prod, U[4*cur + ax]); }
                    }
                    B = su2_add(B, su2_scale(prod, path->w));
                }
            }
            double bn = su2_norm(B);
            su2_t Vpol = (bn > 1e-15) ? su2_scale(B, 1.0 / bn) : P;
            if (alpha_kappa > 0.0) {
                su2_t Z = su2_sample_hb(rng, alpha_kappa);
                V[4*cx + mu] = su2_mul(Z, Vpol);
            } else {
                V[4*cx + mu] = Vpol;
            }
        }
    }
}

/* Measure 6 oriented RP observables on SU(2) lattice lat:
 *   0: P_sp, 1: P_temp, 2: R_sp, 3: R_{2t x 1s}, 4: R_{1t x 2s}, 5: <P_temp(T) P_temp(T+1)> */
static void rp_measure_su2(const clat_t *lat, const su2_t *U, double out[6]) {
    double s_psp = 0.0, s_pt = 0.0, s_rsp = 0.0, s_r2t1s = 0.0, s_r1t2s = 0.0, s_ptpair = 0.0;
    for (int x = 0; x < lat->V; x++) {
        /* Spatial plaquettes (1,2), (1,3), (2,3) & temporal plaquettes (0,1), (0,2), (0,3) */
        for (int mu = 0; mu < 4; mu++)
        for (int nu = mu + 1; nu < 4; nu++) {
            int xpm = lat->up[4*x + mu], xpn = lat->up[4*x + nu];
            double wp = su2_dot(su2_mul(U[4*x+mu], U[4*xpm+nu]), su2_mul(U[4*x+nu], U[4*xpn+mu]));
            if (mu == 0) {
                s_pt += wp;
                /* Site-reflected neighbor plaquette at t+1 sharing spatial rung (x+e0, nu) */
                int y = xpm;
                int ypm = lat->up[4*y + 0], ypn = lat->up[4*y + nu];
                double wp2 = su2_dot(su2_mul(U[4*y+0], U[4*ypm+nu]), su2_mul(U[4*y+nu], U[4*ypn+0]));
                s_ptpair += wp * wp2;
            } else {
                s_psp += wp;
            }
        }
        /* Oriented 1x2 rectangles: 2 steps in mu, 1 step in nu */
        for (int mu = 0; mu < 4; mu++)
        for (int nu = 0; nu < 4; nu++) {
            if (mu == nu) continue;
            int x1 = lat->up[4*x + mu], x2 = lat->up[4*x1 + mu];
            int y0 = lat->up[4*x + nu], y1 = lat->up[4*y0 + mu];
            su2_t bot = su2_mul(su2_mul(U[4*x+mu], U[4*x1+mu]), U[4*x2+nu]);
            su2_t top = su2_mul(U[4*x+nu], su2_mul(U[4*y0+mu], U[4*y1+mu]));
            double wr = su2_dot(bot, top);
            if (mu == 0) s_r2t1s += wr;
            else if (nu == 0) s_r1t2s += wr;
            else s_rsp += wr;
        }
    }
    double inv3V = 1.0 / (3.0 * (double)lat->V);
    double inv6V = 1.0 / (6.0 * (double)lat->V);
    out[0] = s_psp * inv3V;
    out[1] = s_pt * inv3V;
    out[2] = s_rsp * inv6V;
    out[3] = s_r2t1s * inv3V;
    out[4] = s_r1t2s * inv3V;
    out[5] = s_ptpair * inv3V;
}

/*
 * EXPORTED: Compare 4 blocking rules (sym27_hard, sym27_soft18, rp_sym9_hard, rp_sym9_soft18)
 * on the SAME equilibrated 16^4 -> 8^4 -> 4^4 SU(2) configurations at beta0.
 * Output layout: blk_out[n_blocks * 9 * 6] where the 9 slots are:
 *   0: bare L=16
 *   1,2: sym27_hard   L=8, L=4
 *   3,4: sym27_soft18 L=8, L=4
 *   5,6: rp_sym9_hard L=8, L=4
 *   7,8: rp_sym9_soft18 L=8, L=4
 */
int run_rp_blocking_test(
    double beta0, int n_therm, int n_meas, int n_skip, int n_or, int n_blocks,
    uint64_t seed, double *blk_out
) {
    const int per_blk = n_meas / n_blocks;
    if (n_blocks < 2 || per_blk < 1) return -1;
    clat_t l16, l8, l4;
    clat_init(&l16, 16, 0);
    clat_init(&l8, 8, 0);
    clat_init(&l4, 4, 0);
    su2_t *U16 = (su2_t *)malloc((size_t)l16.V * 4 * sizeof(su2_t));
    su2_t *U8  = (su2_t *)malloc((size_t)l8.V  * 4 * sizeof(su2_t));
    su2_t *U4  = (su2_t *)malloc((size_t)l4.V  * 4 * sizeof(su2_t));

    rng_t rng; rng_init(&rng, seed);
    for (int i = 0; i < l16.V * 4; i++) U16[i] = su2_sample_hb(&rng, 0.0);
    for (int t = 0; t < n_therm; t++) {
        c_su2_sweep(&l16, U16, beta0, 0, &rng);
        for (int k = 0; k < n_or; k++) c_su2_sweep(&l16, U16, beta0, 1, &rng);
    }

    memset(blk_out, 0, (size_t)n_blocks * 9 * 6 * sizeof(double));
    const double inv_pb = 1.0 / (double)per_blk;
    const int rule_rp[4] = {0, 0, 1, 1};
    const double rule_kap[4] = {0.0, 18.0 * beta0, 0.0, 18.0 * beta0};

    for (int blk = 0; blk < n_blocks; blk++) {
        double *bo = blk_out + (size_t)blk * 9 * 6;
        for (int m = 0; m < per_blk; m++) {
            for (int sk = 0; sk < n_skip; sk++) {
                c_su2_sweep(&l16, U16, beta0, 0, &rng);
                for (int k = 0; k < n_or; k++) c_su2_sweep(&l16, U16, beta0, 1, &rng);
            }
            double obs[6];
            rp_measure_su2(&l16, U16, obs);
            for (int j = 0; j < 6; j++) bo[0*6 + j] += obs[j];

            for (int r = 0; r < 4; r++) {
                rp_block_su2(&l16, U16, &l8, U8, rule_rp[r], rule_kap[r], &rng);
                rp_measure_su2(&l8, U8, obs);
                for (int j = 0; j < 6; j++) bo[(1 + 2*r)*6 + j] += obs[j];
                rp_block_su2(&l8, U8, &l4, U4, rule_rp[r], rule_kap[r], &rng);
                rp_measure_su2(&l4, U4, obs);
                for (int j = 0; j < 6; j++) bo[(2 + 2*r)*6 + j] += obs[j];
            }
        }
        for (int i = 0; i < 9 * 6; i++) bo[i] *= inv_pb;
    }

    free(U16); free(U8); free(U4);
    clat_free(&l16); clat_free(&l8); clat_free(&l4);
    return 0;
}
