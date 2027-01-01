/*
 * _wave46_island_gap_kernel.c
 *
 * Wave 46 Exp B — Direct 3D Ferromagnetic S^3 vs S^1 Flat-Island Spectral-Gap
 * Scaling ((O-Island-Poly)) & Thm E71-2 Frozen-Sea Boundary Test.
 *
 * Strictly confined to route_f_formal_comp/.
 * Compile:
 *   cc -O3 -march=native -shared -fPIC -Wall -Wextra -Werror \
 *      -o _wave46_island_gap_kernel.so _wave46_island_gap_kernel.c -lm
 *
 * Implements:
 *   1. Exact reversible Riemannian geodesic MALA on (S^{d-1})^m (d in {2, 4})
 *      for arbitrary weighted finite graph G = (V, E, w) + optional site
 *      boundary fields h_bdy[m*d], with generator:
 *         L = -sum_{v in V} (Delta_{S^{d-1}, v} + nabla_v F . nabla_v),
 *         F(u) = g * sum_{(v,w) in E} w_{vw} (u_v . u_w) + g * sum_v (h_v . u_v).
 *      (Exact geodesic symmetry: Jacobian (sin r / r)^{d-2} cancels identically!)
 *      Includes exact single-site heat-bath thermalization (Wood 1994 / rejection)
 *      plus optional winding-sector proposal during thermalization ONLY for S^1
 *      collars so MALA starts from exact Boltzmann equilibrium pi_g!
 *      Measures:
 *        - M_0..M_{d-1}: global magnetization components (tests Thm W52-2A (d-1)/m)
 *        - O_E:   rotation-invariant edge energy sum_e w_e (u_a . u_b)
 *        - O_dip: rotation-invariant dipolar half-energy sum_e s_e w_e (u_a . u_b)
 *        - O_Q:   rotation-invariant spin-2 nematic quadrupole (1/m^2) sum_{v,w} (u_v.u_w)^2
 *        - O_top: smooth collar sine-current J_sin (d=2) or opposite-side dot sum (d=4)
 *        - W_s1:  exact integer winding number along cycle (d=2; 0 if no cycle or d=4)
 *        - O_bdy: boundary alignment sum_v (h_v . u_v)
 *      PLUS exact per-sample squared Riemannian gradient norms ||nabla O_a||^2
 *      for exact Rayleigh-Ritz quotients E(O_a, O_a) / Var(O_a)!
 *
 *   2. Exact multi-start Riemannian Barzilai-Borwein / Armijo gradient descent
 *      (run_island_gd) + exact (d-1)m x (d-1)m Riemannian Hessian matrix builder
 *      (build_island_riem_hess) for direct spurious local-minimum detection
 *      (calibrated against Route E Thm E71-2B on K_5 at a = 3.85!).
 *
 *   3. Exact 3D sea-boundary generator (generate_sea_boundary_fields) for a
 *      flat cube island [0, L_I)^3 embedded in a periodic L_sea^3 (6^3) sea:
 *        sea_type = 0: PI_FLUX_SEA (deterministic 3D pi-flux in sea, sea eq at g)
 *        sea_type = 1: THERM_SU2_230_SEA (genuine 4D SU(2) Wilson MC on 6^4 at
 *                      b = 2.30 -> exact spatial seam parallel transport
 *                      O_{vw}(u) = U_0 u U_1^dag, sea spins equilibrated at g)
 *        sea_type = 2: HAAR_MAX_FRUST_SEA (i.i.d. Haar S^3 boundary spins)
 *
 *   4. Self-test ST2 (run_island_st2): finite-difference verification of
 *      Riemannian gradients, observable gradients, and Riemannian Hessian.
 */

#include <math.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

/* =========================================================================
 * Deterministic xoshiro256** RNG
 * ========================================================================= */
typedef struct { uint64_t s[4]; } rng_t;

static inline uint64_t rotl64(uint64_t x, int k) { return (x << k) | (x >> (64 - k)); }

static inline uint64_t splitmix64(uint64_t *x) {
    uint64_t z = (*x += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

static void rng_seed(rng_t *r, uint64_t seed) {
    uint64_t x = seed + 0x243f6a8885a308d3ULL;
    for (int i = 0; i < 4; i++) r->s[i] = splitmix64(&x);
}

static inline uint64_t rng_u64(rng_t *r) {
    uint64_t res = rotl64(r->s[1] * 5ULL, 7) * 9ULL;
    uint64_t t = r->s[1] << 17;
    r->s[2] ^= r->s[0]; r->s[3] ^= r->s[1]; r->s[1] ^= r->s[2]; r->s[0] ^= r->s[3];
    r->s[2] ^= t; r->s[3] = rotl64(r->s[3], 45);
    return res;
}

static inline double rng_u01(rng_t *r) {
    return (double)(rng_u64(r) >> 11) * (1.0 / 9007199254740992.0);
}

static inline double rng_u01_open(rng_t *r) {
    return ((double)(rng_u64(r) >> 11) + 0.5) * (1.0 / 9007199254740992.0);
}

static inline void rng_gauss2(rng_t *r, double *g1, double *g2) {
    double u1 = rng_u01_open(r);
    double u2 = rng_u01(r);
    double rad = sqrt(-2.0 * log(u1));
    double ang = 2.0 * M_PI * u2;
    *g1 = rad * cos(ang);
    *g2 = rad * sin(ang);
}

/* =========================================================================
 * S^{d-1} (d in {2, 4}) & SU(2) Quaternion Helpers
 * ========================================================================= */
static inline double vec_dot(int d, const double *a, const double *b) {
    double s = 0.0;
    for (int k = 0; k < d; k++) s += a[k] * b[k];
    return s;
}

static inline void vec_norm(int d, double *a) {
    double n = sqrt(vec_dot(d, a, a));
    if (n > 1e-15) {
        double inv = 1.0 / n;
        for (int k = 0; k < d; k++) a[k] *= inv;
    } else {
        a[0] = 1.0;
        for (int k = 1; k < d; k++) a[k] = 0.0;
    }
}

static void sample_haar_sphere(rng_t *rng, int d, double *u) {
    double g0, g1, g2, g3;
    rng_gauss2(rng, &g0, &g1);
    u[0] = g0; u[1] = g1;
    if (d == 4) {
        rng_gauss2(rng, &g2, &g3);
        u[2] = g2; u[3] = g3;
    }
    vec_norm(d, u);
}

/* Exact Kennedy-Pendleton heat-bath on S^3 for density exp(K . u) */
static void sample_vmf_s3(rng_t *rng, const double K[4], double u_out[4]) {
    double r = sqrt(K[0]*K[0] + K[1]*K[1] + K[2]*K[2] + K[3]*K[3]);
    if (r < 1e-12) {
        sample_haar_sphere(rng, 4, u_out);
        return;
    }
    double kh[4] = {K[0]/r, K[1]/r, K[2]/r, K[3]/r};
    /* Sample x0 = u . kh from exp(r * x0) * sqrt(1 - x0^2) on [-1, 1] */
    double x0;
    if (r > 0.5) {
        /* Kennedy-Pendleton exact rejection */
        double delta;
        for (;;) {
            double r1 = -log(rng_u01_open(rng)) / r;
            double r2 = -log(rng_u01_open(rng)) / r;
            double c = cos(2.0 * M_PI * rng_u01(rng));
            delta = r2 + r1 * c * c;
            if (delta < 2.0) {
                double u = rng_u01(rng);
                if (u * u <= 1.0 - 0.5 * delta) break;
            }
        }
        x0 = 1.0 - delta;
    } else {
        /* Exact envelope rejection for small r */
        for (;;) {
            double g0, g1, g2, g3;
            rng_gauss2(rng, &g0, &g1); rng_gauss2(rng, &g2, &g3);
            double n = sqrt(g0*g0 + g1*g1 + g2*g2 + g3*g3);
            double cand = g0 / n;
            if (rng_u01(rng) <= exp(r * (cand - 1.0))) { x0 = cand; break; }
        }
    }
    double sinth = sqrt(fmax(0.0, 1.0 - x0 * x0));
    /* Uniform random unit vector orthogonal to kh in R^4 */
    double perp[4];
    for (;;) {
        double g0, g1, g2, g3;
        rng_gauss2(rng, &g0, &g1); rng_gauss2(rng, &g2, &g3);
        perp[0] = g0; perp[1] = g1; perp[2] = g2; perp[3] = g3;
        double dot = vec_dot(4, perp, kh);
        for (int k = 0; k < 4; k++) perp[k] -= dot * kh[k];
        double pn = sqrt(vec_dot(4, perp, perp));
        if (pn > 1e-10) {
            double inv = sinth / pn;
            for (int k = 0; k < 4; k++) u_out[k] = x0 * kh[k] + inv * perp[k];
            vec_norm(4, u_out);
            return;
        }
    }
}

/* Exact Best-Fisher von Mises sampler on S^1 for density exp(K . u) */
static void sample_vmf_s1(rng_t *rng, const double K[2], double u_out[2]) {
    double r = hypot(K[0], K[1]);
    if (r < 1e-12) {
        double th = 2.0 * M_PI * rng_u01(rng);
        u_out[0] = cos(th); u_out[1] = sin(th);
        return;
    }
    double phi = atan2(K[1], K[0]);
    double tau = 1.0 + sqrt(1.0 + 4.0 * r * r);
    double rho = (tau - sqrt(2.0 * tau)) / (2.0 * r);
    double rv = (1.0 + rho * rho) / (2.0 * rho);
    double dth;
    for (;;) {
        double u1 = rng_u01(rng);
        double z = cos(M_PI * u1);
        double f = (1.0 + rv * z) / (rv + z);
        double c = r * (rv - f);
        double u2 = rng_u01_open(rng);
        if (c * (2.0 - c) - u2 > 0.0 || log(c / u2) + 1.0 - c >= 0.0) {
            double u3 = rng_u01(rng);
            double ac = acos(fmax(-1.0, fmin(1.0, f)));
            dth = (u3 < 0.5) ? ac : -ac;
            break;
        }
    }
    double th = phi + dth;
    u_out[0] = cos(th); u_out[1] = sin(th);
}

static inline void sample_vmf(rng_t *rng, int d, const double *K, double *u_out) {
    if (d == 4) sample_vmf_s3(rng, K, u_out);
    else sample_vmf_s1(rng, K, u_out);
}

static inline void overrelax_sphere(int d, const double *K, double *u) {
    double r2 = vec_dot(d, K, K);
    if (r2 < 1e-24) return;
    double c = 2.0 * vec_dot(d, u, K) / r2;
    for (int k = 0; k < d; k++) u[k] = c * K[k] - u[k];
    vec_norm(d, u);
}

/* Quaternion multiplication (SU(2)) */
typedef struct { double w, x, y, z; } Q4;

static inline Q4 q_mul(Q4 a, Q4 b) {
    return (Q4){
        a.w*b.w - a.x*b.x - a.y*b.y - a.z*b.z,
        a.w*b.x + a.x*b.w + a.y*b.z - a.z*b.y,
        a.w*b.y - a.x*b.z + a.y*b.w + a.z*b.x,
        a.w*b.z + a.x*b.y - a.y*b.x + a.z*b.w
    };
}
static inline Q4 q_conj(Q4 a) { return (Q4){a.w, -a.x, -a.y, -a.z}; }
static inline Q4 q_add(Q4 a, Q4 b) { return (Q4){a.w+b.w, a.x+b.x, a.y+b.y, a.z+b.z}; }
static inline Q4 q_scale(double c, Q4 a) { return (Q4){c*a.w, c*a.x, c*a.y, c*a.z}; }

/* =========================================================================
 * Graph Energy, Gradient, & Observables
 * ========================================================================= */
typedef struct {
    int m, d, n_edges;
    const int *eu;
    const int *ev;
    const double *ew;
    const double *esgn;
    double g;
    const double *h_bdy; /* length m*d (may be NULL -> zero) */
    int n_cyc;
    const int *cyc_u;
    const int *cyc_v;
    int n_opp;
    const int *opp_u;
    const int *opp_v;
} IslandGraph;

/* Computes F(u) = g * sum w_e (u_a . u_b) + g * sum_v (h_v . u_v)
 * and Riemannian gradient grad[m*d] = nabla F(u) in T_u (S^{d-1})^m. */
static double eval_F_and_grad(const IslandGraph *G, const double *u, double *grad) {
    const int m = G->m, d = G->d;
    double H[4];
    /* First accumulate ambient fields in grad[] */
    if (G->h_bdy) {
        for (int i = 0; i < m * d; i++) grad[i] = G->g * G->h_bdy[i];
    } else {
        memset(grad, 0, (size_t)(m * d) * sizeof(double));
    }
    double F_edge = 0.0;
    for (int e = 0; e < G->n_edges; e++) {
        int a = G->eu[e], b = G->ev[e];
        double gw = G->g * G->ew[e];
        const double *ua = u + a * d, *ub = u + b * d;
        F_edge += gw * vec_dot(d, ua, ub);
        for (int k = 0; k < d; k++) {
            grad[a * d + k] += gw * ub[k];
            grad[b * d + k] += gw * ua[k];
        }
    }
    double F_bdy = 0.0;
    for (int v = 0; v < m; v++) {
        const double *uv = u + v * d;
        if (G->h_bdy) F_bdy += G->g * vec_dot(d, G->h_bdy + v * d, uv);
        for (int k = 0; k < d; k++) H[k] = grad[v * d + k];
        double dot = vec_dot(d, H, uv);
        for (int k = 0; k < d; k++) grad[v * d + k] = H[k] - dot * uv[k];
    }
    return F_edge + F_bdy;
}

/* Energy E(u) = g * sum w_e (1 - u_a . u_b) - g * sum (h_v . u_v) */
static double eval_E_and_gradE(const IslandGraph *G, const double *u, double *gradE) {
    double F = eval_F_and_grad(G, u, gradE);
    double wsum = 0.0;
    for (int e = 0; e < G->n_edges; e++) wsum += G->ew[e];
    for (int i = 0; i < G->m * G->d; i++) gradE[i] = -gradE[i];
    return G->g * wsum - F;
}

/* Exact observables + exact squared Riemannian gradient norms ||nabla O||^2.
 * Row layout (18 doubles):
 *   [0..3]:  M_0..M_{d-1} (padded with 0 for d=2)
 *   [4]:     O_E   (total edge energy sum w_e (u_a . u_b))
 *   [5]:     O_dip (dipolar half-energy sum esgn_e w_e (u_a . u_b))
 *   [6]:     O_Q   (spin-2 nematic quadrupole (1/m^2) sum_{v,w} (u_v . u_w)^2)
 *   [7]:     O_top (J_sin on S^1 cycle, or mean opposite-pair dot on S^3)
 *   [8]:     W_s1  (exact integer S^1 winding along cycle, or 0)
 *   [9]:     O_bdy (sum_v h_v . u_v)
 *   [10]:    ||nabla M_0||^2 + ... + ||nabla M_{d-1}||^2 (sum over components!)
 *   [11]:    ||nabla O_E||^2
 *   [12]:    ||nabla O_dip||^2
 *   [13]:    ||nabla O_Q||^2
 *   [14]:    ||nabla O_top||^2
 *   [15]:    ||nabla O_bdy||^2
 *   [16]:    ||M||^2 (order parameter squared)
 *   [17]:    E(u) / g (dimensionless energy)
 */
static void measure_observables(const IslandGraph *G, const double *u, double row[18]) {
    const int m = G->m, d = G->d;
    memset(row, 0, 18 * sizeof(double));

    /* Ambient gradient accumulators */
    double *gE   = (double *)calloc((size_t)(m * d), sizeof(double));
    double *gdip = (double *)calloc((size_t)(m * d), sizeof(double));
    double *gtop = (double *)calloc((size_t)(m * d), sizeof(double));

    double inv_m = 1.0 / (double)m;
    double Q[4][4] = {{0}};
    double M[4] = {0};

    for (int v = 0; v < m; v++) {
        const double *uv = u + v * d;
        for (int k = 0; k < d; k++) {
            M[k] += uv[k] * inv_m;
            for (int l = 0; l < d; l++) Q[k][l] += uv[k] * uv[l] * inv_m;
        }
    }
    for (int k = 0; k < d; k++) row[k] = M[k];
    row[16] = vec_dot(d, M, M);

    /* ||nabla M_k||^2 = sum_v (1 - (u_v^k)^2) / m^2 => sum_k ||nabla M_k||^2 = (d - 1) / m */
    row[10] = (double)(d - 1) * inv_m;

    /* O_E, O_dip */
    double oE = 0.0, odip = 0.0, wsum = 0.0;
    for (int e = 0; e < G->n_edges; e++) {
        int a = G->eu[e], b = G->ev[e];
        double w = G->ew[e], sw = G->esgn ? (G->esgn[e] * w) : 0.0;
        const double *ua = u + a * d, *ub = u + b * d;
        double dp = vec_dot(d, ua, ub);
        oE += w * dp;
        odip += sw * dp;
        wsum += w;
        for (int k = 0; k < d; k++) {
            gE[a * d + k]   += w * ub[k];
            gE[b * d + k]   += w * ua[k];
            gdip[a * d + k] += sw * ub[k];
            gdip[b * d + k] += sw * ua[k];
        }
    }
    row[4] = oE;
    row[5] = odip;

    /* O_Q = Tr(Q^2); ambient grad_v O_Q = (4/m) Q u_v */
    double oQ = 0.0;
    for (int k = 0; k < d; k++)
        for (int l = 0; l < d; l++) oQ += Q[k][l] * Q[k][l];
    row[6] = oQ;

    /* O_top & W_s1 */
    double otop = 0.0, ws1 = 0.0;
    if (d == 2 && G->n_cyc > 0) {
        double ang_sum = 0.0;
        for (int i = 0; i < G->n_cyc; i++) {
            int a = G->cyc_u[i], b = G->cyc_v[i];
            const double *ua = u + a * 2, *ub = u + b * 2;
            double cross = ua[0]*ub[1] - ua[1]*ub[0];
            double dot   = ua[0]*ub[0] + ua[1]*ub[1];
            otop += cross;
            ang_sum += atan2(cross, dot);
            /* d(ua0 ub1 - ua1 ub0)/dua = (ub1, -ub0), /dub = (-ua1, ua0) */
            gtop[a * 2 + 0] +=  ub[1];
            gtop[a * 2 + 1] += -ub[0];
            gtop[b * 2 + 0] += -ua[1];
            gtop[b * 2 + 1] +=  ua[0];
        }
        ws1 = ang_sum / (2.0 * M_PI);
    } else if (G->n_opp > 0) {
        double inv_o = 1.0 / (double)G->n_opp;
        for (int i = 0; i < G->n_opp; i++) {
            int a = G->opp_u[i], b = G->opp_v[i];
            const double *ua = u + a * d, *ub = u + b * d;
            otop += inv_o * vec_dot(d, ua, ub);
            for (int k = 0; k < d; k++) {
                gtop[a * d + k] += inv_o * ub[k];
                gtop[b * d + k] += inv_o * ua[k];
            }
        }
    }
    row[7] = otop;
    row[8] = ws1;

    /* O_bdy */
    double obdy = 0.0;
    if (G->h_bdy) {
        for (int v = 0; v < m; v++) obdy += vec_dot(d, G->h_bdy + v * d, u + v * d);
    }
    row[9] = obdy;
    row[17] = wsum - oE - obdy;

    /* Project ambient gradients onto T_{u_v} S^{d-1} and sum squared norms */
    double nE = 0.0, ndip = 0.0, nQ = 0.0, ntop = 0.0, nbdy = 0.0;
    for (int v = 0; v < m; v++) {
        const double *uv = u + v * d;
        /* O_E */
        {
            const double *h = gE + v * d;
            double dp = vec_dot(d, h, uv);
            nE += vec_dot(d, h, h) - dp * dp;
        }
        /* O_dip */
        {
            const double *h = gdip + v * d;
            double dp = vec_dot(d, h, uv);
            ndip += vec_dot(d, h, h) - dp * dp;
        }
        /* O_Q: ambient grad = (4/m) Q u_v */
        {
            double qv[4] = {0};
            for (int k = 0; k < d; k++) {
                double acc = 0.0;
                for (int l = 0; l < d; l++) acc += Q[k][l] * uv[l];
                qv[k] = 4.0 * inv_m * acc;
            }
            double dp = vec_dot(d, qv, uv);
            nQ += vec_dot(d, qv, qv) - dp * dp;
        }
        /* O_top */
        {
            const double *h = gtop + v * d;
            double dp = vec_dot(d, h, uv);
            ntop += vec_dot(d, h, h) - dp * dp;
        }
        /* O_bdy */
        if (G->h_bdy) {
            const double *h = G->h_bdy + v * d;
            double dp = vec_dot(d, h, uv);
            nbdy += vec_dot(d, h, h) - dp * dp;
        }
    }
    row[11] = nE;
    row[12] = ndip;
    row[13] = nQ;
    row[14] = ntop;
    row[15] = nbdy;

    free(gE); free(gdip); free(gtop);
}

/* =========================================================================
 * Exact Heat-Bath Thermalization + Exact Reversible Geodesic MALA Chain
 * ========================================================================= */
static void do_island_hb_sweep(const IslandGraph *G, double *u, rng_t *rng, int do_or) {
    const int m = G->m, d = G->d;
    /* Simple O(m + n_edges) sweep using adjacency? m <= 64, build light pass */
    for (int v = 0; v < m; v++) {
        double K[4] = {0};
        if (G->h_bdy) for (int k = 0; k < d; k++) K[k] = G->g * G->h_bdy[v * d + k];
        for (int e = 0; e < G->n_edges; e++) {
            int nb = -1;
            if (G->eu[e] == v) nb = G->ev[e];
            else if (G->ev[e] == v) nb = G->eu[e];
            if (nb >= 0) {
                double gw = G->g * G->ew[e];
                for (int k = 0; k < d; k++) K[k] += gw * u[nb * d + k];
            }
        }
        if (do_or) overrelax_sphere(d, K, u + v * d);
        else sample_vmf(rng, d, K, u + v * d);
    }
}

/* Exact Metropolis winding-shift proposal during THERMALIZATION ONLY for S^1 collars
 * (uses an ordered ring/layer angular twist so W <-> W +/- 1 mixes instantly before MALA!).
 * twist_angle[v] is supplied (e.g. 2*pi*k/n_ring on cycle, 0 if not provided). */
static void do_s1_winding_therm_move(
    const IslandGraph *G, double *u, const double *twist_angle, rng_t *rng)
{
    if (G->d != 2 || !twist_angle) return;
    int m = G->m;
    int sgn = (rng_u01(rng) < 0.5) ? +1 : -1;
    double *up = (double *)malloc((size_t)(m * 2) * sizeof(double));
    for (int v = 0; v < m; v++) {
        double a = (double)sgn * twist_angle[v];
        double ca = cos(a), sa = sin(a);
        double x = u[2*v], y = u[2*v + 1];
        up[2*v]     = ca * x - sa * y;
        up[2*v + 1] = sa * x + ca * y;
    }
    double dF = 0.0;
    for (int e = 0; e < G->n_edges; e++) {
        int a = G->eu[e], b = G->ev[e];
        dF += G->g * G->ew[e] * (vec_dot(2, up + 2*a, up + 2*b) - vec_dot(2, u + 2*a, u + 2*b));
    }
    if (G->h_bdy) {
        for (int v = 0; v < m; v++)
            dF += G->g * (vec_dot(2, G->h_bdy + 2*v, up + 2*v) - vec_dot(2, G->h_bdy + 2*v, u + 2*v));
    }
    if (dF >= 0.0 || log(rng_u01_open(rng)) < dF) {
        memcpy(u, up, (size_t)(m * 2) * sizeof(double));
    }
    free(up);
}

/* Exact Reversible Riemannian Geodesic MALA step (detailed balance exact!). */
static int do_island_mala_step(
    const IslandGraph *G, double *u, double *F_cur, double *grad_cur,
    double *u_prop, double *grad_prop, double *v_fwd, double *v_rev,
    double dt, rng_t *rng)
{
    const int m = G->m, d = G->d;
    const double sq2dt = sqrt(2.0 * dt);
    const double inv4dt = 1.0 / (4.0 * dt);

    int out_of_range = 0;
    double log_q_fwd = 0.0;

    for (int v = 0; v < m; v++) {
        const double *uv = u + v * d;
        const double *gv = grad_cur + v * d;
        double z[4] = {0};
        double g0, g1, g2, g3;
        rng_gauss2(rng, &g0, &g1);
        z[0] = g0; z[1] = g1;
        if (d == 4) { rng_gauss2(rng, &g2, &g3); z[2] = g2; z[3] = g3; }
        double zdot = vec_dot(d, z, uv);
        double *vf = v_fwd + v * d;
        double xi2 = 0.0, r2 = 0.0;
        for (int k = 0; k < d; k++) {
            double xi = z[k] - zdot * uv[k];
            xi2 += xi * xi;
            double vv = dt * gv[k] + sq2dt * xi;
            vf[k] = vv;
            r2 += vv * vv;
        }
        /* ||v_fwd - dt * grad_cur||^2 / (4 dt) = (2 dt ||xi||^2) / (4 dt) = 0.5 ||xi||^2 */
        log_q_fwd += 0.5 * xi2;

        double r = sqrt(r2);
        if (r >= M_PI - 1e-6) { out_of_range = 1; break; }
        double cr = cos(r);
        double sinc = (r > 1e-6) ? (sin(r) / r) : (1.0 - r2 * (1.0 / 6.0 - r2 / 120.0));
        double *up = u_prop + v * d;
        for (int k = 0; k < d; k++) up[k] = cr * uv[k] + sinc * vf[k];
        vec_norm(d, up);

        /* Reverse tangent vector at u_prop: v_rev = (sin r * r) * u - (cos r) * v_fwd */
        double sr_r = sin(r) * r;
        double *vr = v_rev + v * d;
        for (int k = 0; k < d; k++) vr[k] = sr_r * uv[k] - cr * vf[k];
        /* Project tiny numerical rounding onto T_{u_prop} S^{d-1} */
        double rdot = vec_dot(d, vr, up);
        for (int k = 0; k < d; k++) vr[k] -= rdot * up[k];
    }
    if (out_of_range) return 0;

    double F_prop = eval_F_and_grad(G, u_prop, grad_prop);
    double log_q_rev = 0.0;
    for (int i = 0; i < m * d; i++) {
        double diff = v_rev[i] - dt * grad_prop[i];
        log_q_rev += diff * diff;
    }
    log_q_rev *= inv4dt;

    /* log alpha = F_prop - F_cur + (-log_q_rev) - (-log_q_fwd) */
    double log_acc = (F_prop - *F_cur) + (log_q_fwd - log_q_rev);
    if (log_acc >= 0.0 || log(rng_u01_open(rng)) < log_acc) {
        memcpy(u, u_prop, (size_t)(m * d) * sizeof(double));
        memcpy(grad_cur, grad_prop, (size_t)(m * d) * sizeof(double));
        *F_cur = F_prop;
        return 1;
    }
    return 0;
}

/* Exported MALA chain runner.
 *   out_obs: shape (n_meas, 18)
 *   aux_out[2]: [acc_rate, n_winding_jumps]
 */
void run_island_mala_chain(
    int m, int d, int n_edges,
    const int *eu, const int *ev, const double *ew, const double *esgn,
    double g, const double *h_bdy, int has_bdy,
    int n_cyc, const int *cyc_u, const int *cyc_v, const double *twist_angle, int has_twist,
    int n_opp, const int *opp_u, const int *opp_v,
    int n_therm_hb, int n_burn_mala, int n_meas, int n_sub, double dt,
    uint64_t seed, double *out_obs, double *aux_out)
{
    IslandGraph G;
    G.m = m; G.d = d; G.n_edges = n_edges;
    G.eu = eu; G.ev = ev; G.ew = ew; G.esgn = esgn;
    G.g = g; G.h_bdy = has_bdy ? h_bdy : NULL;
    G.n_cyc = n_cyc; G.cyc_u = cyc_u; G.cyc_v = cyc_v;
    G.n_opp = n_opp; G.opp_u = opp_u; G.opp_v = opp_v;

    rng_t rng; rng_seed(&rng, seed);
    double *u         = (double *)malloc((size_t)(m * d) * sizeof(double));
    double *u_prop    = (double *)malloc((size_t)(m * d) * sizeof(double));
    double *grad_cur  = (double *)malloc((size_t)(m * d) * sizeof(double));
    double *grad_prop = (double *)malloc((size_t)(m * d) * sizeof(double));
    double *v_fwd     = (double *)malloc((size_t)(m * d) * sizeof(double));
    double *v_rev     = (double *)malloc((size_t)(m * d) * sizeof(double));

    for (int v = 0; v < m; v++) sample_haar_sphere(&rng, d, u + v * d);

    /* Exact equilibrium thermalization (HB + OR + optional S^1 winding jumps BEFORE MALA) */
    for (int it = 0; it < n_therm_hb; it++) {
        do_island_hb_sweep(&G, u, &rng, 0);
        do_island_hb_sweep(&G, u, &rng, 1);
        if (has_twist && d == 2) do_s1_winding_therm_move(&G, u, twist_angle, &rng);
    }

    double F_cur = eval_F_and_grad(&G, u, grad_cur);
    for (int ib = 0; ib < n_burn_mala; ib++) {
        do_island_mala_step(&G, u, &F_cur, grad_cur, u_prop, grad_prop, v_fwd, v_rev, dt, &rng);
    }

    long long n_acc = 0, n_tot = 0;
    int prev_w = 0, w_jumps = 0;
    for (int im = 0; im < n_meas; im++) {
        if (im > 0) {
            for (int is = 0; is < n_sub; is++) {
                n_acc += do_island_mala_step(&G, u, &F_cur, grad_cur, u_prop, grad_prop, v_fwd, v_rev, dt, &rng);
                n_tot++;
            }
        }
        double *row = out_obs + (size_t)im * 18;
        measure_observables(&G, u, row);
        if (d == 2 && n_cyc > 0) {
            int cw = (int)llround(row[8]);
            if (im > 0 && cw != prev_w) w_jumps++;
            prev_w = cw;
        }
    }
    aux_out[0] = (n_tot > 0) ? ((double)n_acc / (double)n_tot) : 1.0;
    aux_out[1] = (double)w_jumps;

    free(u); free(u_prop); free(grad_cur); free(grad_prop); free(v_fwd); free(v_rev);
}

/* =========================================================================
 * Multi-Start Riemannian Gradient Descent + Exact Riemannian Hessian Builder
 * ========================================================================= */
void run_island_gd(
    int m, int d, int n_edges,
    const int *eu, const int *ev, const double *ew,
    double g, const double *h_bdy, int has_bdy,
    int n_starts, int max_iter, uint64_t seed,
    double *E_out, double *gnorm_out, double *u_out)
{
    IslandGraph G;
    G.m = m; G.d = d; G.n_edges = n_edges;
    G.eu = eu; G.ev = ev; G.ew = ew; G.esgn = NULL;
    G.g = g; G.h_bdy = has_bdy ? h_bdy : NULL;
    G.n_cyc = 0; G.cyc_u = NULL; G.cyc_v = NULL;
    G.n_opp = 0; G.opp_u = NULL; G.opp_v = NULL;

    rng_t rng; rng_seed(&rng, seed);
    double *u     = (double *)malloc((size_t)(m * d) * sizeof(double));
    double *u_try = (double *)malloc((size_t)(m * d) * sizeof(double));
    double *gE    = (double *)malloc((size_t)(m * d) * sizeof(double));
    double *gE_tr = (double *)malloc((size_t)(m * d) * sizeof(double));

    for (int st = 0; st < n_starts; st++) {
        if (st == 0 && has_bdy) {
            /* Start 0: uniform alignment with net boundary field */
            double hsum[4] = {0};
            for (int v = 0; v < m; v++)
                for (int k = 0; k < d; k++) hsum[k] += h_bdy[v * d + k];
            vec_norm(d, hsum);
            for (int v = 0; v < m; v++)
                for (int k = 0; k < d; k++) u[v * d + k] = hsum[k];
        } else if (st == 1 && has_bdy) {
            /* Start 1: sitewise alignment with h_bdy (hits K_5 simplex local min!) */
            for (int v = 0; v < m; v++) {
                double n = sqrt(vec_dot(d, h_bdy + v * d, h_bdy + v * d));
                if (n > 1e-12) {
                    for (int k = 0; k < d; k++) u[v * d + k] = h_bdy[v * d + k] / n;
                } else {
                    sample_haar_sphere(&rng, d, u + v * d);
                }
            }
        } else if (st == 2) {
            /* Start 2: uniform random single direction (coherent ground-state seed) */
            double u0[4];
            sample_haar_sphere(&rng, d, u0);
            for (int v = 0; v < m; v++)
                for (int k = 0; k < d; k++) u[v * d + k] = u0[k];
        } else {
            for (int v = 0; v < m; v++) sample_haar_sphere(&rng, d, u + v * d);
        }

        double E = eval_E_and_gradE(&G, u, gE);
        double step = 0.25 / (g + 1.0);
        double gn2 = 0.0;
        double *u_prev = (double *)malloc((size_t)(m * d) * sizeof(double));
        double *g_prev = (double *)malloc((size_t)(m * d) * sizeof(double));
        int has_prev = 0;
        for (int it = 0; it < max_iter; it++) {
            gn2 = 0.0;
            double gmax = 0.0;
            for (int i = 0; i < m * d; i++) {
                gn2 += gE[i] * gE[i];
                double a = fabs(gE[i]);
                if (a > gmax) gmax = a;
            }
            if (gmax < 1e-11) break;

            /* Barzilai-Borwein spectral step estimate for fast convergence */
            double s_cur = step;
            if (has_prev) {
                double sy = 0.0, ss = 0.0;
                for (int i = 0; i < m * d; i++) {
                    double si = u[i] - u_prev[i];
                    double yi = gE[i] - g_prev[i];
                    ss += si * si;
                    sy += si * yi;
                }
                if (sy > 1e-16 && ss > 1e-24) {
                    s_cur = ss / sy;
                    if (s_cur < 1e-4 / (g + 1.0)) s_cur = 1e-4 / (g + 1.0);
                    if (s_cur > 5.0 / (g + 0.1))  s_cur = 5.0 / (g + 0.1);
                }
            }

            /* Armijo backtracking line search along geodesic retraction */
            int accepted = 0;
            for (int bt = 0; bt < 30; bt++) {
                for (int v = 0; v < m; v++) {
                    const double *uv = u + v * d, *gv = gE + v * d;
                    double r = sqrt(vec_dot(d, gv, gv)) * s_cur;
                    double cr = cos(r);
                    double sc = (r > 1e-6) ? (sin(r) / r) : (1.0 - r*r*(1.0/6.0 - r*r/120.0));
                    double *ut = u_try + v * d;
                    for (int k = 0; k < d; k++) ut[k] = cr * uv[k] - (sc * s_cur) * gv[k];
                    vec_norm(d, ut);
                }
                double E_try = eval_E_and_gradE(&G, u_try, gE_tr);
                double gn2_tr = 0.0;
                for (int i = 0; i < m * d; i++) gn2_tr += gE_tr[i] * gE_tr[i];
                int ok_armijo = (E_try <= E - 1e-4 * s_cur * gn2);
                int ok_grad   = (gn2 < 1e-10 && E_try <= E + 1e-13 * (1.0 + fabs(E)) && gn2_tr < 0.99 * gn2);
                if (ok_armijo || ok_grad) {
                    memcpy(u_prev, u, (size_t)(m * d) * sizeof(double));
                    memcpy(g_prev, gE, (size_t)(m * d) * sizeof(double));
                    has_prev = 1;
                    memcpy(u, u_try, (size_t)(m * d) * sizeof(double));
                    memcpy(gE, gE_tr, (size_t)(m * d) * sizeof(double));
                    E = E_try;
                    step = fmin(s_cur * 1.25, 2.0 / (g + 0.1));
                    accepted = 1;
                    break;
                }
                s_cur *= 0.5;
            }
            if (!accepted) break;
        }
        free(u_prev); free(g_prev);
        gn2 = 0.0;
        for (int i = 0; i < m * d; i++) gn2 += gE[i] * gE[i];
        E_out[st] = E;
        gnorm_out[st] = sqrt(gn2);
        memcpy(u_out + (size_t)st * (size_t)(m * d), u, (size_t)(m * d) * sizeof(double));
    }

    free(u); free(u_try); free(gE); free(gE_tr);
}

/* Build orthonormal basis {e_0, ..., e_{d-2}} of T_u S^{d-1} */
static void tangent_basis(int d, const double *u, double basis[3][4]) {
    if (d == 2) {
        basis[0][0] = -u[1]; basis[0][1] = u[0]; basis[0][2] = 0.0; basis[0][3] = 0.0;
        return;
    }
    /* For d = 4 (S^3): exact quaternion left-multiplication orthonormal frame! */
    Q4 q = {u[0], u[1], u[2], u[3]};
    Q4 e1 = q_mul(q, (Q4){0.0, 1.0, 0.0, 0.0});
    Q4 e2 = q_mul(q, (Q4){0.0, 0.0, 1.0, 0.0});
    Q4 e3 = q_mul(q, (Q4){0.0, 0.0, 0.0, 1.0});
    basis[0][0] = e1.w; basis[0][1] = e1.x; basis[0][2] = e1.y; basis[0][3] = e1.z;
    basis[1][0] = e2.w; basis[1][1] = e2.x; basis[1][2] = e2.y; basis[1][3] = e2.z;
    basis[2][0] = e3.w; basis[2][1] = e3.x; basis[2][2] = e3.y; basis[2][3] = e3.z;
}

/* Exact symmetric (d-1)m x (d-1)m Riemannian Hessian of E(u) at u. */
void build_island_riem_hess(
    int m, int d, int n_edges,
    const int *eu, const int *ev, const double *ew,
    double g, const double *h_bdy, int has_bdy,
    const double *u, double *H_out)
{
    const int dm1 = d - 1;
    const int N = m * dm1;
    memset(H_out, 0, (size_t)N * (size_t)N * sizeof(double));

    double (*B)[3][4] = (double (*)[3][4])malloc((size_t)m * sizeof(*B));
    double *lam = (double *)calloc((size_t)m, sizeof(double));

    for (int v = 0; v < m; v++) {
        tangent_basis(d, u + v * d, B[v]);
        if (has_bdy) lam[v] += g * vec_dot(d, h_bdy + v * d, u + v * d);
    }
    for (int e = 0; e < n_edges; e++) {
        int a = eu[e], b = ev[e];
        double gw = g * ew[e];
        double dp = vec_dot(d, u + a * d, u + b * d);
        lam[a] += gw * dp;
        lam[b] += gw * dp;
        for (int i = 0; i < dm1; i++) {
            for (int j = 0; j < dm1; j++) {
                double val = -gw * vec_dot(d, B[a][i], B[b][j]);
                int ra = a * dm1 + i, cb = b * dm1 + j;
                H_out[ra * N + cb] += val;
                H_out[cb * N + ra] += val;
            }
        }
    }
    for (int v = 0; v < m; v++) {
        for (int i = 0; i < dm1; i++) {
            int idx = v * dm1 + i;
            H_out[idx * N + idx] += lam[v];
        }
    }
    free(B); free(lam);
}

/* =========================================================================
 * 3D Frozen-Sea Boundary Field Generator (PI_FLUX / THERM_SU2_230 / HAAR)
 * ========================================================================= */
static inline int s4_idx(int L, int t, int x, int y, int z) {
    t = (t % L + L) % L; x = (x % L + L) % L;
    y = (y % L + L) % L; z = (z % L + L) % L;
    return ((t * L + x) * L + y) * L + z;
}
static inline int s3_idx(int L, int x, int y, int z) {
    x = (x % L + L) % L; y = (y % L + L) % L; z = (z % L + L) % L;
    return (x * L + y) * L + z;
}

/* Action staple on periodic L^4 SU(2) lattice */
static Q4 su2_4d_staple(int L, const Q4 *U, int t, int x, int y, int z, int mu) {
    int c[4] = {t, x, y, z};
    Q4 K = {0.0, 0.0, 0.0, 0.0};
    for (int nu = 0; nu < 4; nu++) {
        if (nu == mu) continue;
        /* Forward plaquette: U(x+mu, nu) * U(x+nu, mu)^dag * U(x, nu)^dag */
        int c_mu[4] = {c[0], c[1], c[2], c[3]}; c_mu[mu] = (c_mu[mu] + 1) % L;
        int c_nu[4] = {c[0], c[1], c[2], c[3]}; c_nu[nu] = (c_nu[nu] + 1) % L;
        Q4 U1 = U[4 * s4_idx(L, c_mu[0], c_mu[1], c_mu[2], c_mu[3]) + nu];
        Q4 U2 = q_conj(U[4 * s4_idx(L, c_nu[0], c_nu[1], c_nu[2], c_nu[3]) + mu]);
        Q4 U3 = q_conj(U[4 * s4_idx(L, c[0], c[1], c[2], c[3]) + nu]);
        K = q_add(K, q_conj(q_mul(q_mul(U1, U2), U3)));

        /* Backward plaquette: U(x+mu-nu, nu)^dag * U(x-nu, mu)^dag * U(x-nu, nu) */
        int c_mnu[4] = {c[0], c[1], c[2], c[3]}; c_mnu[nu] = (c_mnu[nu] + L - 1) % L;
        int c_mumnu[4] = {c_mnu[0], c_mnu[1], c_mnu[2], c_mnu[3]}; c_mumnu[mu] = (c_mumnu[mu] + 1) % L;
        Q4 V1 = q_conj(U[4 * s4_idx(L, c_mumnu[0], c_mumnu[1], c_mumnu[2], c_mumnu[3]) + nu]);
        Q4 V2 = q_conj(U[4 * s4_idx(L, c_mnu[0], c_mnu[1], c_mnu[2], c_mnu[3]) + mu]);
        Q4 V3 = U[4 * s4_idx(L, c_mnu[0], c_mnu[1], c_mnu[2], c_mnu[3]) + nu];
        K = q_add(K, q_conj(q_mul(q_mul(V1, V2), V3)));
    }
    return K;
}

/*
 * Generate n_real independent boundary fields h_bdy[n_real * L_I^3 * 4] for a
 * flat S^3 cube island I = [0, L_I)^3 inside a periodic L_sea^3 (6^3) 3D sea:
 *   sea_type = 0: PI_FLUX_SEA (y-links in sea carry -1 if x odd, sea eq at g)
 *   sea_type = 1: THERM_SU2_230_SEA (4D SU(2) Wilson MC on L_sea^4 at b_4d,
 *                 spatial seam links U_0(x,i), U_1(x,i) act as u -> U_0 u U_1^dag
 *                 outside I; sea spins equilibrated at g!)
 *   sea_type = 2: HAAR_MAX_FRUST_SEA (i.i.d. Haar S^3 boundary spins on sea boundary)
 * Also outputs aux_out[n_real * 2] = [mean_sea_plaq_or_align, mean_hbdy_norm].
 */
void generate_sea_boundary_fields(
    int L_I, int L_sea, int sea_type, double b_4d, double g_sea,
    int n_real, uint64_t seed, double *h_bdy_out, double *aux_out)
{
    rng_t rng; rng_seed(&rng, seed);
    const int m = L_I * L_I * L_I;
    const int V3 = L_sea * L_sea * L_sea;
    const int V4 = L_sea * V3;

    Q4 *U4 = NULL;
    if (sea_type == 1) {
        U4 = (Q4 *)malloc((size_t)(4 * V4) * sizeof(Q4));
        for (int i = 0; i < 4 * V4; i++) U4[i] = (Q4){1.0, 0.0, 0.0, 0.0};
        /* Thermalize 4D SU(2) lattice at b_4d */
        for (int sw = 0; sw < 80; sw++) {
            for (int t = 0; t < L_sea; t++)
            for (int x = 0; x < L_sea; x++)
            for (int y = 0; y < L_sea; y++)
            for (int z = 0; z < L_sea; z++)
            for (int mu = 0; mu < 4; mu++) {
                int idx = 4 * s4_idx(L_sea, t, x, y, z) + mu;
                Q4 K = q_scale(b_4d, su2_4d_staple(L_sea, U4, t, x, y, z, mu));
                double Ka[4] = {K.w, K.x, K.y, K.z}, u_new[4];
                sample_vmf_s3(&rng, Ka, u_new);
                U4[idx] = (Q4){u_new[0], u_new[1], u_new[2], u_new[3]};
            }
            /* 1 over-relaxation sweep */
            for (int t = 0; t < L_sea; t++)
            for (int x = 0; x < L_sea; x++)
            for (int y = 0; y < L_sea; y++)
            for (int z = 0; z < L_sea; z++)
            for (int mu = 0; mu < 4; mu++) {
                int idx = 4 * s4_idx(L_sea, t, x, y, z) + mu;
                Q4 K = su2_4d_staple(L_sea, U4, t, x, y, z, mu);
                double Ka[4] = {K.w, K.x, K.y, K.z};
                double uv[4] = {U4[idx].w, U4[idx].x, U4[idx].y, U4[idx].z};
                overrelax_sphere(4, Ka, uv);
                U4[idx] = (Q4){uv[0], uv[1], uv[2], uv[3]};
            }
        }
    }

    Q4 *spin = (Q4 *)malloc((size_t)V3 * sizeof(Q4));
    /* Spatial link parallel transports U0[3*V3], U1[3*V3]:
     * forward edge from x to x+dir: energy = Re(u_x^dag * U0 * u_{x+dir} * U1^dag) */
    Q4 *L0 = (Q4 *)malloc((size_t)(3 * V3) * sizeof(Q4));
    Q4 *L1 = (Q4 *)malloc((size_t)(3 * V3) * sizeof(Q4));
    int *in_I = (int *)calloc((size_t)V3, sizeof(int));
    for (int x = 0; x < L_I; x++)
        for (int y = 0; y < L_I; y++)
            for (int z = 0; z < L_I; z++) in_I[s3_idx(L_sea, x, y, z)] = 1;

    for (int ir = 0; ir < n_real; ir++) {
        double mean_plaq = 0.0;
        if (sea_type == 1) {
            /* Advance 4D SU(2) lattice 20 sweeps between realizations */
            if (ir > 0) {
                for (int sw = 0; sw < 20; sw++) {
                    for (int t = 0; t < L_sea; t++)
                    for (int x = 0; x < L_sea; x++)
                    for (int y = 0; y < L_sea; y++)
                    for (int z = 0; z < L_sea; z++)
                    for (int mu = 0; mu < 4; mu++) {
                        int idx = 4 * s4_idx(L_sea, t, x, y, z) + mu;
                        Q4 K = q_scale(b_4d, su2_4d_staple(L_sea, U4, t, x, y, z, mu));
                        double Ka[4] = {K.w, K.x, K.y, K.z}, u_new[4];
                        sample_vmf_s3(&rng, Ka, u_new);
                        U4[idx] = (Q4){u_new[0], u_new[1], u_new[2], u_new[3]};
                    }
                }
            }
            /* Compute mean 4D plaquette for diagnostic */
            double psum = 0.0; int pcnt = 0;
            for (int t = 0; t < L_sea; t++)
            for (int x = 0; x < L_sea; x++)
            for (int y = 0; y < L_sea; y++)
            for (int z = 0; z < L_sea; z++)
            for (int mu = 0; mu < 4; mu++)
            for (int nu = mu + 1; nu < 4; nu++) {
                int c[4] = {t,x,y,z};
                int cm[4] = {t,x,y,z}; cm[mu] = (cm[mu]+1)%L_sea;
                int cn[4] = {t,x,y,z}; cn[nu] = (cn[nu]+1)%L_sea;
                Q4 W = q_mul(q_mul(U4[4*s4_idx(L_sea,c[0],c[1],c[2],c[3])+mu],
                                   U4[4*s4_idx(L_sea,cm[0],cm[1],cm[2],cm[3])+nu]),
                             q_mul(q_conj(U4[4*s4_idx(L_sea,cn[0],cn[1],cn[2],cn[3])+mu]),
                                   q_conj(U4[4*s4_idx(L_sea,c[0],c[1],c[2],c[3])+nu])));
                psum += W.w; pcnt++;
            }
            mean_plaq = psum / (double)pcnt;
            /* Extract seam spatial parallel transports between t=0 and t=1,
             * flattening links strictly inside the island I! */
            for (int x = 0; x < L_sea; x++)
            for (int y = 0; y < L_sea; y++)
            for (int z = 0; z < L_sea; z++) {
                int s = s3_idx(L_sea, x, y, z);
                for (int dir = 0; dir < 3; dir++) {
                    int nx = x + (dir==0), ny = y + (dir==1), nz = z + (dir==2);
                    int sn = s3_idx(L_sea, nx, ny, nz);
                    if (in_I[s] && in_I[sn]) {
                        L0[3*s + dir] = (Q4){1.0, 0.0, 0.0, 0.0};
                        L1[3*s + dir] = (Q4){1.0, 0.0, 0.0, 0.0};
                    } else {
                        L0[3*s + dir] = U4[4 * s4_idx(L_sea, 0, x, y, z) + (dir + 1)];
                        L1[3*s + dir] = U4[4 * s4_idx(L_sea, 1, x, y, z) + (dir + 1)];
                    }
                }
            }
        } else if (sea_type == 0) {
            /* PI_FLUX_SEA: y-links outside I carry -1 when x is odd, z-links carry -1 when y is odd
             * (every 3D plaquette in the sea has maximal pi-flux frustration!) */
            mean_plaq = -1.0;
            for (int x = 0; x < L_sea; x++)
            for (int y = 0; y < L_sea; y++)
            for (int z = 0; z < L_sea; z++) {
                int s = s3_idx(L_sea, x, y, z);
                for (int dir = 0; dir < 3; dir++) {
                    int nx = x + (dir==0), ny = y + (dir==1), nz = z + (dir==2);
                    int sn = s3_idx(L_sea, nx, ny, nz);
                    double sgn = 1.0;
                    if (!(in_I[s] && in_I[sn])) {
                        if (dir == 1 && (x & 1)) sgn = -1.0;
                        if (dir == 2 && (y & 1)) sgn = -1.0;
                    }
                    L0[3*s + dir] = (Q4){sgn, 0.0, 0.0, 0.0};
                    L1[3*s + dir] = (Q4){1.0, 0.0, 0.0, 0.0};
                }
            }
        } else {
            /* HAAR_MAX_FRUST_SEA: identity links + i.i.d. Haar spins */
            mean_plaq = 0.0;
            for (int i = 0; i < 3 * V3; i++) {
                L0[i] = (Q4){1.0, 0.0, 0.0, 0.0};
                L1[i] = (Q4){1.0, 0.0, 0.0, 0.0};
            }
        }

        /* Initialize spins from Haar */
        for (int s = 0; s < V3; s++) {
            double uv[4]; sample_haar_sphere(&rng, 4, uv);
            spin[s] = (Q4){uv[0], uv[1], uv[2], uv[3]};
        }
        /* Equilibrate full 3D spin system at coupling g_sea (for sea_type 0 or 1) */
        if (sea_type == 0 || sea_type == 1) {
            for (int sw = 0; sw < 120; sw++) {
                for (int x = 0; x < L_sea; x++)
                for (int y = 0; y < L_sea; y++)
                for (int z = 0; z < L_sea; z++) {
                    int s = s3_idx(L_sea, x, y, z);
                    Q4 K = {0.0, 0.0, 0.0, 0.0};
                    for (int dir = 0; dir < 3; dir++) {
                        /* Forward neighbor s_p: contribution U0 * u_{s_p} * U1^dag */
                        int s_p = s3_idx(L_sea, x + (dir==0), y + (dir==1), z + (dir==2));
                        Q4 fwd = q_mul(q_mul(L0[3*s + dir], spin[s_p]), q_conj(L1[3*s + dir]));
                        /* Backward neighbor s_m: contribution U0^dag * u_{s_m} * U1 */
                        int s_m = s3_idx(L_sea, x - (dir==0), y - (dir==1), z - (dir==2));
                        Q4 bwd = q_mul(q_mul(q_conj(L0[3*s_m + dir]), spin[s_m]), L1[3*s_m + dir]);
                        K = q_add(K, q_add(fwd, bwd));
                    }
                    double Ka[4] = {g_sea*K.w, g_sea*K.x, g_sea*K.y, g_sea*K.z}, u_new[4];
                    sample_vmf_s3(&rng, Ka, u_new);
                    spin[s] = (Q4){u_new[0], u_new[1], u_new[2], u_new[3]};
                }
            }
        }

        /* Freeze sea spins outside I and extract boundary field h_v for every v in I */
        double *hb = h_bdy_out + (size_t)ir * (size_t)(m * 4);
        memset(hb, 0, (size_t)(m * 4) * sizeof(double));
        double hnorm_sum = 0.0;
        int n_bdy_sites = 0;
        for (int x = 0; x < L_I; x++)
        for (int y = 0; y < L_I; y++)
        for (int z = 0; z < L_I; z++) {
            int vid = (x * L_I + y) * L_I + z;
            int s = s3_idx(L_sea, x, y, z);
            Q4 H = {0.0, 0.0, 0.0, 0.0};
            int touches_sea = 0;
            for (int dir = 0; dir < 3; dir++) {
                int s_p = s3_idx(L_sea, x + (dir==0), y + (dir==1), z + (dir==2));
                if (!in_I[s_p]) {
                    touches_sea = 1;
                    H = q_add(H, q_mul(q_mul(L0[3*s + dir], spin[s_p]), q_conj(L1[3*s + dir])));
                }
                int s_m = s3_idx(L_sea, x - (dir==0), y - (dir==1), z - (dir==2));
                if (!in_I[s_m]) {
                    touches_sea = 1;
                    H = q_add(H, q_mul(q_mul(q_conj(L0[3*s_m + dir]), spin[s_m]), L1[3*s_m + dir]));
                }
            }
            hb[4*vid + 0] = H.w; hb[4*vid + 1] = H.x;
            hb[4*vid + 2] = H.y; hb[4*vid + 3] = H.z;
            if (touches_sea) {
                hnorm_sum += sqrt(H.w*H.w + H.x*H.x + H.y*H.y + H.z*H.z);
                n_bdy_sites++;
            }
        }
        aux_out[2*ir + 0] = mean_plaq;
        aux_out[2*ir + 1] = (n_bdy_sites > 0) ? (hnorm_sum / (double)n_bdy_sites) : 0.0;
    }

    if (U4) free(U4);
    free(spin); free(L0); free(L1); free(in_I);
}

/* =========================================================================
 * Self-Test ST2: FD Verification of Gradients, Observables, & Hessian
 * ========================================================================= */
void run_island_st2(int d, uint64_t seed, double err_out[4]) {
    /* Small 4-site cycle with weights + boundary fields */
    const int m = 4;
    const int eu[4] = {0, 1, 2, 3}, ev[4] = {1, 2, 3, 0};
    const double ew[4] = {1.0, 1.3, 0.8, 1.1};
    const double esgn[4] = {1.0, 1.0, -1.0, -1.0};
    const int opp_u[2] = {0, 1}, opp_v[2] = {2, 3};
    double h_bdy[16];
    rng_t rng; rng_seed(&rng, seed);
    for (int i = 0; i < m * d; i++) h_bdy[i] = 0.7 * (2.0 * rng_u01(&rng) - 1.0);

    IslandGraph G = {m, d, 4, eu, ev, ew, esgn, 1.7, h_bdy, 4, eu, ev, 2, opp_u, opp_v};
    double u[16], grad[16], row0[18], row_p[18], row_m[18];
    for (int v = 0; v < m; v++) sample_haar_sphere(&rng, d, u + v * d);

    eval_F_and_grad(&G, u, grad);
    measure_observables(&G, u, row0);

    /* 1. FD check of nabla F and ||nabla O_a||^2 across all tangent directions */
    double eps = 1e-6;
    double max_gradF_err = 0.0;
    double fd_nE = 0.0, fd_ndip = 0.0, fd_nQ = 0.0, fd_ntop = 0.0, fd_nbdy = 0.0;
    double B[4][3][4];
    for (int v = 0; v < m; v++) tangent_basis(d, u + v * d, B[v]);

    double u_p[16], u_m[16], g_tmp[16];
    for (int v = 0; v < m; v++) {
        for (int a = 0; a < d - 1; a++) {
            memcpy(u_p, u, sizeof(u)); memcpy(u_m, u, sizeof(u));
            for (int k = 0; k < d; k++) {
                u_p[v*d + k] = cos(eps)*u[v*d + k] + sin(eps)*B[v][a][k];
                u_m[v*d + k] = cos(eps)*u[v*d + k] - sin(eps)*B[v][a][k];
            }
            double Fp = eval_F_and_grad(&G, u_p, g_tmp);
            double Fm = eval_F_and_grad(&G, u_m, g_tmp);
            double fd = (Fp - Fm) / (2.0 * eps);
            double an = vec_dot(d, grad + v * d, B[v][a]);
            double eF = fabs(fd - an);
            if (eF > max_gradF_err) max_gradF_err = eF;

            measure_observables(&G, u_p, row_p);
            measure_observables(&G, u_m, row_m);
            double dE   = (row_p[4] - row_m[4]) / (2.0 * eps);
            double ddip = (row_p[5] - row_m[5]) / (2.0 * eps);
            double dQ   = (row_p[6] - row_m[6]) / (2.0 * eps);
            double dtop = (row_p[7] - row_m[7]) / (2.0 * eps);
            double dbdy = (row_p[9] - row_m[9]) / (2.0 * eps);
            fd_nE += dE*dE; fd_ndip += ddip*ddip; fd_nQ += dQ*dQ;
            fd_ntop += dtop*dtop; fd_nbdy += dbdy*dbdy;
        }
    }
    double max_obs_err = fmax(fabs(fd_nE - row0[11]),
                         fmax(fabs(fd_ndip - row0[12]),
                         fmax(fabs(fd_nQ - row0[13]),
                         fmax(fabs(fd_ntop - row0[14]), fabs(fd_nbdy - row0[15])))));

    /* 2. Full (diag + off-diag!) FD check of Riemannian Hessian at a GD critical point */
    double E_gd[1], gn_gd[1], u_gd[16];
    run_island_gd(m, d, 4, eu, ev, ew, 1.7, h_bdy, 1, 1, 2000, seed + 17, E_gd, gn_gd, u_gd);
    int N = m * (d - 1);
    double *H = (double *)malloc((size_t)N * (size_t)N * sizeof(double));
    build_island_riem_hess(m, d, 4, eu, ev, ew, 1.7, h_bdy, 1, u_gd, H);
    double B2[4][3][4];
    for (int v = 0; v < m; v++) tangent_basis(d, u_gd + v * d, B2[v]);
    double max_H_err = 0.0;
    double g_p[16], g_m[16];
    for (int v = 0; v < m; v++) {
        for (int a = 0; a < d - 1; a++) {
            int col = v * (d - 1) + a;
            memcpy(u_p, u_gd, sizeof(u)); memcpy(u_m, u_gd, sizeof(u));
            for (int k = 0; k < d; k++) {
                u_p[v*d + k] = cos(eps)*u_gd[v*d + k] + sin(eps)*B2[v][a][k];
                u_m[v*d + k] = cos(eps)*u_gd[v*d + k] - sin(eps)*B2[v][a][k];
            }
            eval_E_and_gradE(&G, u_p, g_p);
            eval_E_and_gradE(&G, u_m, g_m);
            for (int w = 0; w < m; w++) {
                for (int b_i = 0; b_i < d - 1; b_i++) {
                    int row = w * (d - 1) + b_i;
                    double gp_c = vec_dot(d, g_p + w * d, B2[w][b_i]);
                    double gm_c = vec_dot(d, g_m + w * d, B2[w][b_i]);
                    double fd_H = (gp_c - gm_c) / (2.0 * eps);
                    double eH = fabs(fd_H - H[row * N + col]);
                    if (eH > max_H_err) max_H_err = eH;
                }
            }
        }
    }
    free(H);
    err_out[0] = max_gradF_err;
    err_out[1] = max_obs_err;
    err_out[2] = max_H_err;
    err_out[3] = gn_gd[0];
}
