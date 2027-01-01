/*
 * Wave 37 Part 2 — Exact Reversible Riemannian MALA Kernel for OpenAI #71 WILSON_SCALAR_FLOW
 *
 * Implements exact continuous-time-calibrated reversible Metropolis-Adjusted Langevin Dynamics
 * (MALA) for the scalar generator L_0 = d^* d = -sum_e Delta_e + sum_e <nabla_e S_s, nabla_e .>
 * on 4D periodic tori (Nt x Ls^3) with 2-seam action:
 *   F_s(U) = -S_s(U) = b * sum_p c_p(s) * chi(U_p)
 * where c_p(s) = s on temporal plaquettes (mu=0, nu in {1,2,3}) in slabs t=0 and t=Nt/2,
 * and c_p(s) = 1 on all other plaquettes.
 *
 * Three gauge groups with EXACT unit-manifold metrics:
 *   grp = 0: SU(2) ~= S^3 (radius 1, Ric = +2 I, Delta chi = -3 chi, |nabla chi|^2 = 1 - q0^2)
 *   grp = 1: U(1)  ~= S^1 (radius 1, Ric = 0, Delta cos = -cos, |nabla cos|^2 = sin^2)
 *   grp = 2: TRUE O(2) = U(1) rtimes Z_2 (s_e in {0,1}, sigma^2 = +1, Tr(C R_theta) = 0)
 *            with exact continuous theta MALA + full (s_e, theta_e) Metropolis warmup
 *            and exact trivial-determinant-line & Alice-plaquette diagnostics.
 *
 * Strict workspace isolation: strictly inside route_f_formal_comp/.
 * Compiles cleanly with: clang -O3 -Wall -Wextra -Werror -shared -fPIC
 */

#include <math.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846264338327950288
#endif

/* ---------- Deterministic SplitMix64 + xoshiro256** PRNG ---------- */
typedef struct {
    uint64_t s[4];
    int has_spare;
    double spare;
} rng_t;

static inline uint64_t splitmix64(uint64_t *x) {
    uint64_t z = (*x += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

static inline void rng_seed(rng_t *r, uint64_t seed) {
    uint64_t x = seed + 0x9e3779b97f4a7c15ULL;
    for (int i = 0; i < 4; i++) r->s[i] = splitmix64(&x);
    r->has_spare = 0;
    r->spare = 0.0;
}

static inline uint64_t rotl64(uint64_t x, int k) {
    return (x << k) | (x >> (64 - k));
}

static inline uint64_t rng_u64(rng_t *r) {
    const uint64_t res = rotl64(r->s[1] * 5ULL, 7) * 9ULL;
    const uint64_t t = r->s[1] << 17;
    r->s[2] ^= r->s[0];
    r->s[3] ^= r->s[1];
    r->s[1] ^= r->s[2];
    r->s[0] ^= r->s[3];
    r->s[2] ^= t;
    r->s[3] = rotl64(r->s[3], 45);
    return res;
}

static inline double rng_uniform(rng_t *r) {
    return (rng_u64(r) >> 11) * (1.0 / 9007199254740992.0);
}

static inline double rng_normal(rng_t *r) {
    if (r->has_spare) {
        r->has_spare = 0;
        return r->spare;
    }
    double u1, u2;
    do {
        u1 = rng_uniform(r);
    } while (u1 <= 1e-300);
    u2 = rng_uniform(r);
    double mag = sqrt(-2.0 * log(u1));
    double ang = 2.0 * M_PI * u2;
    r->spare = mag * sin(ang);
    r->has_spare = 1;
    return mag * cos(ang);
}

/* ---------- Group Primitives ---------- */
typedef struct { double w, x, y, z; } quat_t;

static inline quat_t q_mul(quat_t a, quat_t b) {
    quat_t r;
    r.w = a.w * b.w - a.x * b.x - a.y * b.y - a.z * b.z;
    r.x = a.w * b.x + a.x * b.w + a.y * b.z - a.z * b.y;
    r.y = a.w * b.y - a.x * b.z + a.y * b.w + a.z * b.x;
    r.z = a.w * b.z + a.x * b.y - a.y * b.x + a.z * b.w;
    return r;
}

static inline quat_t q_conj(quat_t a) {
    quat_t r = { a.w, -a.x, -a.y, -a.z };
    return r;
}

static inline quat_t q_norm(quat_t a) {
    double n = sqrt(a.w * a.w + a.x * a.x + a.y * a.y + a.z * a.z);
    if (n > 0.0) {
        double inv = 1.0 / n;
        a.w *= inv; a.x *= inv; a.y *= inv; a.z *= inv;
    } else {
        a.w = 1.0; a.x = a.y = a.z = 0.0;
    }
    return a;
}

/* Exact unit-radius S^3 exponential map: exp(v) = (cos|v|, (sin|v|/|v|) v) */
static inline quat_t q_exp_s3(double vx, double vy, double vz) {
    double r2 = vx * vx + vy * vy + vz * vz;
    double r = sqrt(r2);
    double c = cos(r);
    double sinc = (r > 1e-8) ? (sin(r) / r) : (1.0 - r2 / 6.0 + (r2 * r2) / 120.0);
    quat_t q = { c, sinc * vx, sinc * vy, sinc * vz };
    return q;
}

static inline double wrap_pi(double a) {
    a = fmod(a + M_PI, 2.0 * M_PI);
    if (a < 0.0) a += 2.0 * M_PI;
    return a - M_PI;
}

/* TRUE O(2): U = C^s R(th), s in {0,1}, C^2 = +I, C R(th) C = R(-th) */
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
    r.th = wrap_pi(a.s ? a.th : -a.th);
    return r;
}

/* ---------- 4D Torus Indexing (Nt x Ls^3) ---------- */
typedef struct {
    int Nt, Ls, Nsites, Nlinks;
    int t1; /* second seam slab index = Nt / 2 */
    int *nbr_p[4]; /* forward neighbor site index */
    int *nbr_m[4]; /* backward neighbor site index */
} lat_t;

static inline int site_idx(int Nt, int Ls, int t, int x, int y, int z) {
    (void)Nt;
    return ((t * Ls + x) * Ls + y) * Ls + z;
}

static void lat_init(lat_t *L, int Nt, int Ls) {
    L->Nt = Nt;
    L->Ls = Ls;
    L->Nsites = Nt * Ls * Ls * Ls;
    L->Nlinks = 4 * L->Nsites;
    L->t1 = Nt / 2;
    for (int mu = 0; mu < 4; mu++) {
        L->nbr_p[mu] = (int *)malloc((size_t)L->Nsites * sizeof(int));
        L->nbr_m[mu] = (int *)malloc((size_t)L->Nsites * sizeof(int));
    }
    for (int t = 0; t < Nt; t++) {
        for (int x = 0; x < Ls; x++) {
            for (int y = 0; y < Ls; y++) {
                for (int z = 0; z < Ls; z++) {
                    int s = site_idx(Nt, Ls, t, x, y, z);
                    L->nbr_p[0][s] = site_idx(Nt, Ls, (t + 1) % Nt, x, y, z);
                    L->nbr_m[0][s] = site_idx(Nt, Ls, (t + Nt - 1) % Nt, x, y, z);
                    L->nbr_p[1][s] = site_idx(Nt, Ls, t, (x + 1) % Ls, y, z);
                    L->nbr_m[1][s] = site_idx(Nt, Ls, t, (x + Ls - 1) % Ls, y, z);
                    L->nbr_p[2][s] = site_idx(Nt, Ls, t, x, (y + 1) % Ls, z);
                    L->nbr_m[2][s] = site_idx(Nt, Ls, t, x, (y + Ls - 1) % Ls, z);
                    L->nbr_p[3][s] = site_idx(Nt, Ls, t, x, y, (z + 1) % Ls);
                    L->nbr_m[3][s] = site_idx(Nt, Ls, t, x, y, (z + Ls - 1) % Ls);
                }
            }
        }
    }
}

static void lat_free(lat_t *L) {
    for (int mu = 0; mu < 4; mu++) {
        free(L->nbr_p[mu]);
        free(L->nbr_m[mu]);
    }
}

static inline int site_t(const lat_t *L, int s) {
    int V = L->Ls * L->Ls * L->Ls;
    return s / V;
}

static inline int is_seam_slab(const lat_t *L, int t) {
    return (t == 0 || t == L->t1) ? 1 : 0;
}

/* Plaquette weight c_p(s) for plaquette (site, mu < nu) */
static inline double plaq_weight(const lat_t *L, int site, int mu, double seam_s) {
    if (mu == 0) {
        int t = site_t(L, site);
        if (is_seam_slab(L, t)) return seam_s;
    }
    return 1.0;
}

/* ---------- Action & Gradient Evaluation (EXACT) ---------- */

/* SU(2): Computes total log-weight F(U) = b * sum_p c_p * chi(U_p),
 * and left-invariant gradient g[3*e + a] = E_{e,a} F(U) = -b * (W_e * U_e)_a.
 * Also optionally computes H0, H1, spatial plaquette sum, and exact |nabla O|^2. */
static double su2_action_and_grad(
    const lat_t *L, const quat_t *U, double b, double seam_s, double *g_out
) {
    int N = L->Nsites;
    int E = L->Nlinks;
    memset(g_out, 0, (size_t)(3 * E) * sizeof(double));
    double F = 0.0;

    for (int s = 0; s < N; s++) {
        for (int mu = 0; mu < 4; mu++) {
            int e1 = 4 * s + mu;
            int sp_mu = L->nbr_p[mu][s];
            for (int nu = mu + 1; nu < 4; nu++) {
                double w = b * plaq_weight(L, s, mu, seam_s);
                int e2 = 4 * sp_mu + nu;
                int sp_nu = L->nbr_p[nu][s];
                int e3 = 4 * sp_nu + mu;
                int e4 = 4 * s + nu;

                quat_t u1 = U[e1];
                quat_t u2 = U[e2];
                quat_t u3 = U[e3];
                quat_t u4 = U[e4];
                quat_t u3i = q_conj(u3);
                quat_t u4i = q_conj(u4);

                /* Up = u1 * u2 * u3i * u4i */
                quat_t u12 = q_mul(u1, u2);
                quat_t u34i = q_mul(u3i, u4i);
                quat_t up = q_mul(u12, u34i);
                F += w * up.w;

                /* Cyclic products V_k * U_ek (each has real part = up.w):
                 * e1: (u2 * u3i * u4i) * u1 -> imag part of q_mul(q_mul(u2, u34i), u1)
                 * e2: (u3i * u4i * u1) * u2 -> imag part of q_mul(q_mul(u34i, u1), u2)
                 * e3: (u2i * u1i * u4) * u3 -> imag part of q_conj(u12) * u4 * u3
                 * e4: (u3 * u2i * u1i) * u4 -> imag part of u3 * q_conj(u12) * u4
                 */
                quat_t p1 = q_mul(q_mul(u2, u34i), u1);
                quat_t p2 = q_mul(q_mul(u34i, u1), u2);
                quat_t u12i = q_conj(u12);
                quat_t p3 = q_mul(q_mul(u12i, u4), u3);
                quat_t p4 = q_mul(q_mul(u3, u12i), u4);

                g_out[3 * e1 + 0] -= w * p1.x;
                g_out[3 * e1 + 1] -= w * p1.y;
                g_out[3 * e1 + 2] -= w * p1.z;

                g_out[3 * e2 + 0] -= w * p2.x;
                g_out[3 * e2 + 1] -= w * p2.y;
                g_out[3 * e2 + 2] -= w * p2.z;

                g_out[3 * e3 + 0] -= w * p3.x;
                g_out[3 * e3 + 1] -= w * p3.y;
                g_out[3 * e3 + 2] -= w * p3.z;

                g_out[3 * e4 + 0] -= w * p4.x;
                g_out[3 * e4 + 1] -= w * p4.y;
                g_out[3 * e4 + 2] -= w * p4.z;
            }
        }
    }
    return F;
}

static double u1_action_and_grad(
    const lat_t *L, const double *U, double b, double seam_s, double *g_out
) {
    int N = L->Nsites;
    int E = L->Nlinks;
    memset(g_out, 0, (size_t)E * sizeof(double));
    double F = 0.0;

    for (int s = 0; s < N; s++) {
        for (int mu = 0; mu < 4; mu++) {
            int e1 = 4 * s + mu;
            int sp_mu = L->nbr_p[mu][s];
            for (int nu = mu + 1; nu < 4; nu++) {
                double w = b * plaq_weight(L, s, mu, seam_s);
                int e2 = 4 * sp_mu + nu;
                int sp_nu = L->nbr_p[nu][s];
                int e3 = 4 * sp_nu + mu;
                int e4 = 4 * s + nu;

                double tp = U[e1] + U[e2] - U[e3] - U[e4];
                F += w * cos(tp);
                double ds = w * sin(tp);
                g_out[e1] -= ds;
                g_out[e2] -= ds;
                g_out[e3] += ds;
                g_out[e4] += ds;
            }
        }
    }
    return F;
}

static double o2_action_and_grad(
    const lat_t *L, const o2_t *U, double b, double seam_s, double *g_out
) {
    int N = L->Nsites;
    int E = L->Nlinks;
    memset(g_out, 0, (size_t)E * sizeof(double));
    double F = 0.0;

    for (int s = 0; s < N; s++) {
        for (int mu = 0; mu < 4; mu++) {
            int e1 = 4 * s + mu;
            int sp_mu = L->nbr_p[mu][s];
            for (int nu = mu + 1; nu < 4; nu++) {
                double w = b * plaq_weight(L, s, mu, seam_s);
                int e2 = 4 * sp_mu + nu;
                int sp_nu = L->nbr_p[nu][s];
                int e3 = 4 * sp_nu + mu;
                int e4 = 4 * s + nu;

                o2_t u1 = U[e1], u2 = U[e2], u3 = U[e3], u4 = U[e4];
                if ((u1.s ^ u2.s ^ u3.s ^ u4.s) != 0) continue; /* Tr(C R_th) == 0 */

                o2_t u3i = o2_inv(u3);
                o2_t u4i = o2_inv(u4);
                o2_t u12 = o2_mul(u1, u2);
                o2_t u34i = o2_mul(u3i, u4i);
                o2_t up = o2_mul(u12, u34i);
                F += w * cos(up.th);

                /* Exact cyclic right-products V_k * U_ek (each has .s == 0):
                 * E_{ek} cos(up) = -sin((V_k * U_ek).th) */
                o2_t p1 = o2_mul(o2_mul(u2, u34i), u1);
                o2_t p2 = o2_mul(o2_mul(u34i, u1), u2);
                o2_t u12i = o2_inv(u12);
                o2_t p3 = o2_mul(o2_mul(u12i, u4), u3);
                o2_t p4 = o2_mul(o2_mul(u3, u12i), u4);

                g_out[e1] -= w * sin(p1.th);
                g_out[e2] -= w * sin(p2.th);
                g_out[e3] -= w * sin(p3.th);
                g_out[e4] -= w * sin(p4.th);
            }
        }
    }
    return F;
}

/* ---------- Exact Observables + Exact |nabla O|^2 ----------
 * Observables computed (all 100% gauge-invariant!):
 *   obs[0] = H_0 = b * sum_{p in Sigma_0} chi(U_p)
 *   obs[1] = H_1 = b * sum_{p in Sigma_1} chi(U_p)
 *   obs[2] = O_seam = H_0 + H_1
 *   obs[3] = O_plaq = (1 / (3 Nt V)) * sum_{p spatial} chi(U_p)
 *   obs[4] = O_poly_abs = sqrt((P1^2 + P2^2 + P3^2) / 3)
 *   obs[5] = P1 (spatial Polyakov loop along axis 1, center-odd!)
 *   obs[6] = P2
 *   obs[7] = P3
 * Squared Riemannian gradients |nabla O|^2:
 *   gn2[0] = |nabla O_seam|^2
 *   gn2[1] = |nabla O_plaq|^2
 *   gn2[2] = |nabla O_poly_abs|^2
 *   gn2[3] = (|nabla P1|^2 + |nabla P2|^2 + |nabla P3|^2) / 3
 *   gn2[4] = |nabla H_0|^2 (for sanity bound <= 42 b^2 V)
 */
static void su2_measure_obs(
    const lat_t *L, const quat_t *U, double b,
    double *gbuf, double *obs, double *gn2
) {
    int N = L->Nsites;
    int E = L->Nlinks;
    int Nt = L->Nt, Ls = L->Ls;
    int V = Ls * Ls * Ls;
    double inv_n_sp = 1.0 / (3.0 * (double)Nt * (double)V);

    /* 1. H_0, H_1, O_seam = H_0 + H_1 and their exact gradients */
    memset(gbuf, 0, (size_t)(3 * E) * sizeof(double));
    double H0 = 0.0, H1 = 0.0;
    double gH0_sq_tmp = 0.0;

    /* First accumulate H0 gradient separately to verify |nabla H0|^2 <= 42 b^2 V */
    for (int s = 0; s < N; s++) {
        int t = site_t(L, s);
        if (t != 0) continue;
        int e1 = 4 * s + 0;
        int sp0 = L->nbr_p[0][s];
        for (int nu = 1; nu < 4; nu++) {
            int e2 = 4 * sp0 + nu;
            int spn = L->nbr_p[nu][s];
            int e3 = 4 * spn + 0;
            int e4 = 4 * s + nu;
            quat_t u1 = U[e1], u2 = U[e2], u3 = U[e3], u4 = U[e4];
            quat_t u12 = q_mul(u1, u2);
            quat_t u34i = q_mul(q_conj(u3), q_conj(u4));
            quat_t up = q_mul(u12, u34i);
            H0 += b * up.w;
            quat_t p1 = q_mul(q_mul(u2, u34i), u1);
            quat_t p2 = q_mul(q_mul(u34i, u1), u2);
            quat_t u12i = q_conj(u12);
            quat_t p3 = q_mul(q_mul(u12i, u4), u3);
            quat_t p4 = q_mul(q_mul(u3, u12i), u4);
            gbuf[3 * e1 + 0] -= b * p1.x; gbuf[3 * e1 + 1] -= b * p1.y; gbuf[3 * e1 + 2] -= b * p1.z;
            gbuf[3 * e2 + 0] -= b * p2.x; gbuf[3 * e2 + 1] -= b * p2.y; gbuf[3 * e2 + 2] -= b * p2.z;
            gbuf[3 * e3 + 0] -= b * p3.x; gbuf[3 * e3 + 1] -= b * p3.y; gbuf[3 * e3 + 2] -= b * p3.z;
            gbuf[3 * e4 + 0] -= b * p4.x; gbuf[3 * e4 + 1] -= b * p4.y; gbuf[3 * e4 + 2] -= b * p4.z;
        }
    }
    for (int i = 0; i < 3 * E; i++) gH0_sq_tmp += gbuf[i] * gbuf[i];

    /* Add H1 gradient into gbuf so gbuf = nabla(H0 + H1) */
    for (int s = 0; s < N; s++) {
        int t = site_t(L, s);
        if (t != L->t1) continue;
        int e1 = 4 * s + 0;
        int sp0 = L->nbr_p[0][s];
        for (int nu = 1; nu < 4; nu++) {
            int e2 = 4 * sp0 + nu;
            int spn = L->nbr_p[nu][s];
            int e3 = 4 * spn + 0;
            int e4 = 4 * s + nu;
            quat_t u1 = U[e1], u2 = U[e2], u3 = U[e3], u4 = U[e4];
            quat_t u12 = q_mul(u1, u2);
            quat_t u34i = q_mul(q_conj(u3), q_conj(u4));
            quat_t up = q_mul(u12, u34i);
            H1 += b * up.w;
            quat_t p1 = q_mul(q_mul(u2, u34i), u1);
            quat_t p2 = q_mul(q_mul(u34i, u1), u2);
            quat_t u12i = q_conj(u12);
            quat_t p3 = q_mul(q_mul(u12i, u4), u3);
            quat_t p4 = q_mul(q_mul(u3, u12i), u4);
            gbuf[3 * e1 + 0] -= b * p1.x; gbuf[3 * e1 + 1] -= b * p1.y; gbuf[3 * e1 + 2] -= b * p1.z;
            gbuf[3 * e2 + 0] -= b * p2.x; gbuf[3 * e2 + 1] -= b * p2.y; gbuf[3 * e2 + 2] -= b * p2.z;
            gbuf[3 * e3 + 0] -= b * p3.x; gbuf[3 * e3 + 1] -= b * p3.y; gbuf[3 * e3 + 2] -= b * p3.z;
            gbuf[3 * e4 + 0] -= b * p4.x; gbuf[3 * e4 + 1] -= b * p4.y; gbuf[3 * e4 + 2] -= b * p4.z;
        }
    }
    double gseam_sq = 0.0;
    for (int i = 0; i < 3 * E; i++) gseam_sq += gbuf[i] * gbuf[i];

    /* 2. Spatial plaquette sum O_plaq and exact |nabla O_plaq|^2 */
    memset(gbuf, 0, (size_t)(3 * E) * sizeof(double));
    double sp_sum = 0.0;
    for (int s = 0; s < N; s++) {
        for (int mu = 1; mu < 4; mu++) {
            int e1 = 4 * s + mu;
            int sp_mu = L->nbr_p[mu][s];
            for (int nu = mu + 1; nu < 4; nu++) {
                int e2 = 4 * sp_mu + nu;
                int sp_nu = L->nbr_p[nu][s];
                int e3 = 4 * sp_nu + mu;
                int e4 = 4 * s + nu;
                quat_t u1 = U[e1], u2 = U[e2], u3 = U[e3], u4 = U[e4];
                quat_t u12 = q_mul(u1, u2);
                quat_t u34i = q_mul(q_conj(u3), q_conj(u4));
                quat_t up = q_mul(u12, u34i);
                sp_sum += up.w;
                quat_t p1 = q_mul(q_mul(u2, u34i), u1);
                quat_t p2 = q_mul(q_mul(u34i, u1), u2);
                quat_t u12i = q_conj(u12);
                quat_t p3 = q_mul(q_mul(u12i, u4), u3);
                quat_t p4 = q_mul(q_mul(u3, u12i), u4);
                gbuf[3 * e1 + 0] -= inv_n_sp * p1.x; gbuf[3 * e1 + 1] -= inv_n_sp * p1.y; gbuf[3 * e1 + 2] -= inv_n_sp * p1.z;
                gbuf[3 * e2 + 0] -= inv_n_sp * p2.x; gbuf[3 * e2 + 1] -= inv_n_sp * p2.y; gbuf[3 * e2 + 2] -= inv_n_sp * p2.z;
                gbuf[3 * e3 + 0] -= inv_n_sp * p3.x; gbuf[3 * e3 + 1] -= inv_n_sp * p3.y; gbuf[3 * e3 + 2] -= inv_n_sp * p3.z;
                gbuf[3 * e4 + 0] -= inv_n_sp * p4.x; gbuf[3 * e4 + 1] -= inv_n_sp * p4.y; gbuf[3 * e4 + 2] -= inv_n_sp * p4.z;
            }
        }
    }
    double gplaq_sq = 0.0;
    for (int i = 0; i < 3 * E; i++) gplaq_sq += gbuf[i] * gbuf[i];

    /* 3. Spatial Polyakov loops P1, P2, P3 and exact |nabla P_mu|^2
     * Note: along a single Polyakov loop L_loop = u_0 u_1 ... u_{Ls-1}, each link u_k appears ONCE!
     * For every k, the cyclic product W_k * u_k has the SAME trace chi(L_loop), hence
     * |nabla_{u_k} chi(L_loop)|^2 = 1 - chi(L_loop)^2 identically for all k = 0..Ls-1!!
     * Wait: check that! |nabla_{u_k} chi(W_k u_k)|^2 = (W_k u_k)_x^2 + (W_k u_k)_y^2 + (W_k u_k)_z^2
     * = 1 - (W_k u_k)_w^2 = 1 - chi(L_loop)^2! And distinct loops share ZERO links!
     * So |nabla P_mu|^2 = (1 / (Nt Ls^2)^2) * sum_{loops} Ls * (1 - chi(loop)^2)!!
     * That is 100% EXACT and O(V)! */
    double P[3] = {0.0, 0.0, 0.0};
    double gP2[3] = {0.0, 0.0, 0.0};
    double n_loops = (double)(Nt * Ls * Ls);
    double inv_n_loops = 1.0 / n_loops;
    double inv_n_loops2 = inv_n_loops * inv_n_loops;

    for (int axis = 1; axis <= 3; axis++) {
        double psum = 0.0, gsum = 0.0;
        for (int t = 0; t < Nt; t++) {
            for (int a = 0; a < Ls; a++) {
                for (int c = 0; c < Ls; c++) {
                    int s0;
                    if (axis == 1) s0 = site_idx(Nt, Ls, t, 0, a, c);
                    else if (axis == 2) s0 = site_idx(Nt, Ls, t, a, 0, c);
                    else s0 = site_idx(Nt, Ls, t, a, c, 0);
                    quat_t prod = {1.0, 0.0, 0.0, 0.0};
                    int cur = s0;
                    for (int k = 0; k < Ls; k++) {
                        prod = q_mul(prod, U[4 * cur + axis]);
                        cur = L->nbr_p[axis][cur];
                    }
                    double w = prod.w;
                    if (w > 1.0) w = 1.0;
                    if (w < -1.0) w = -1.0;
                    psum += w;
                    gsum += (double)Ls * (1.0 - w * w);
                }
            }
        }
        P[axis - 1] = psum * inv_n_loops;
        gP2[axis - 1] = gsum * inv_n_loops2;
    }

    double Psq_mean = (P[0] * P[0] + P[1] * P[1] + P[2] * P[2]) / 3.0;
    double Pabs = sqrt(Psq_mean);
    double gPabs_sq = (Psq_mean > 1e-30)
        ? ((P[0] * P[0] * gP2[0] + P[1] * P[1] * gP2[1] + P[2] * P[2] * gP2[2]) / (9.0 * Psq_mean))
        : 0.0;

    obs[0] = H0;
    obs[1] = H1;
    obs[2] = H0 + H1;
    obs[3] = sp_sum * inv_n_sp;
    obs[4] = Pabs;
    obs[5] = P[0];
    obs[6] = P[1];
    obs[7] = P[2];

    gn2[0] = gseam_sq;
    gn2[1] = gplaq_sq;
    gn2[2] = gPabs_sq;
    gn2[3] = (gP2[0] + gP2[1] + gP2[2]) / 3.0;
    gn2[4] = gH0_sq_tmp;
}

static void u1_measure_obs(
    const lat_t *L, const double *U, double b,
    double *gbuf, double *obs, double *gn2
) {
    int N = L->Nsites;
    int E = L->Nlinks;
    int Nt = L->Nt, Ls = L->Ls;
    int V = Ls * Ls * Ls;
    double inv_n_sp = 1.0 / (3.0 * (double)Nt * (double)V);

    memset(gbuf, 0, (size_t)E * sizeof(double));
    double H0 = 0.0, H1 = 0.0;
    for (int s = 0; s < N; s++) {
        if (site_t(L, s) != 0) continue;
        int e1 = 4 * s + 0;
        int sp0 = L->nbr_p[0][s];
        for (int nu = 1; nu < 4; nu++) {
            int e2 = 4 * sp0 + nu;
            int spn = L->nbr_p[nu][s];
            int e3 = 4 * spn + 0;
            int e4 = 4 * s + nu;
            double tp = U[e1] + U[e2] - U[e3] - U[e4];
            H0 += b * cos(tp);
            double ds = b * sin(tp);
            gbuf[e1] -= ds; gbuf[e2] -= ds; gbuf[e3] += ds; gbuf[e4] += ds;
        }
    }
    double gH0_sq_tmp = 0.0;
    for (int i = 0; i < E; i++) gH0_sq_tmp += gbuf[i] * gbuf[i];

    for (int s = 0; s < N; s++) {
        if (site_t(L, s) != L->t1) continue;
        int e1 = 4 * s + 0;
        int sp0 = L->nbr_p[0][s];
        for (int nu = 1; nu < 4; nu++) {
            int e2 = 4 * sp0 + nu;
            int spn = L->nbr_p[nu][s];
            int e3 = 4 * spn + 0;
            int e4 = 4 * s + nu;
            double tp = U[e1] + U[e2] - U[e3] - U[e4];
            H1 += b * cos(tp);
            double ds = b * sin(tp);
            gbuf[e1] -= ds; gbuf[e2] -= ds; gbuf[e3] += ds; gbuf[e4] += ds;
        }
    }
    double gseam_sq = 0.0;
    for (int i = 0; i < E; i++) gseam_sq += gbuf[i] * gbuf[i];

    memset(gbuf, 0, (size_t)E * sizeof(double));
    double sp_sum = 0.0;
    for (int s = 0; s < N; s++) {
        for (int mu = 1; mu < 4; mu++) {
            int e1 = 4 * s + mu;
            int sp_mu = L->nbr_p[mu][s];
            for (int nu = mu + 1; nu < 4; nu++) {
                int e2 = 4 * sp_mu + nu;
                int sp_nu = L->nbr_p[nu][s];
                int e3 = 4 * sp_nu + mu;
                int e4 = 4 * s + nu;
                double tp = U[e1] + U[e2] - U[e3] - U[e4];
                sp_sum += cos(tp);
                double ds = inv_n_sp * sin(tp);
                gbuf[e1] -= ds; gbuf[e2] -= ds; gbuf[e3] += ds; gbuf[e4] += ds;
            }
        }
    }
    double gplaq_sq = 0.0;
    for (int i = 0; i < E; i++) gplaq_sq += gbuf[i] * gbuf[i];

    double P[3] = {0.0, 0.0, 0.0};
    double gP2[3] = {0.0, 0.0, 0.0};
    double n_loops = (double)(Nt * Ls * Ls);
    double inv_n_loops = 1.0 / n_loops;
    double inv_n_loops2 = inv_n_loops * inv_n_loops;

    for (int axis = 1; axis <= 3; axis++) {
        double psum = 0.0, gsum = 0.0;
        for (int t = 0; t < Nt; t++) {
            for (int a = 0; a < Ls; a++) {
                for (int c = 0; c < Ls; c++) {
                    int s0;
                    if (axis == 1) s0 = site_idx(Nt, Ls, t, 0, a, c);
                    else if (axis == 2) s0 = site_idx(Nt, Ls, t, a, 0, c);
                    else s0 = site_idx(Nt, Ls, t, a, c, 0);
                    double ang = 0.0;
                    int cur = s0;
                    for (int k = 0; k < Ls; k++) {
                        ang += U[4 * cur + axis];
                        cur = L->nbr_p[axis][cur];
                    }
                    double cw = cos(ang), sw = sin(ang);
                    psum += cw;
                    gsum += (double)Ls * (sw * sw);
                }
            }
        }
        P[axis - 1] = psum * inv_n_loops;
        gP2[axis - 1] = gsum * inv_n_loops2;
    }

    double Psq_mean = (P[0] * P[0] + P[1] * P[1] + P[2] * P[2]) / 3.0;
    double Pabs = sqrt(Psq_mean);
    double gPabs_sq = (Psq_mean > 1e-30)
        ? ((P[0] * P[0] * gP2[0] + P[1] * P[1] * gP2[1] + P[2] * P[2] * gP2[2]) / (9.0 * Psq_mean))
        : 0.0;

    obs[0] = H0;
    obs[1] = H1;
    obs[2] = H0 + H1;
    obs[3] = sp_sum * inv_n_sp;
    obs[4] = Pabs;
    obs[5] = P[0];
    obs[6] = P[1];
    obs[7] = P[2];

    gn2[0] = gseam_sq;
    gn2[1] = gplaq_sq;
    gn2[2] = gPabs_sq;
    gn2[3] = (gP2[0] + gP2[1] + gP2[2]) / 3.0;
    gn2[4] = gH0_sq_tmp;
}

static void o2_measure_obs(
    const lat_t *L, const o2_t *U, double b,
    double *gbuf, double *obs, double *gn2,
    double *alice_frac_out, double *triv_det_out
) {
    int N = L->Nsites;
    int E = L->Nlinks;
    int Nt = L->Nt, Ls = L->Ls;
    int V = Ls * Ls * Ls;
    double inv_n_sp = 1.0 / (3.0 * (double)Nt * (double)V);

    memset(gbuf, 0, (size_t)E * sizeof(double));
    double H0 = 0.0, H1 = 0.0;
    for (int s = 0; s < N; s++) {
        if (site_t(L, s) != 0) continue;
        int e1 = 4 * s + 0;
        int sp0 = L->nbr_p[0][s];
        for (int nu = 1; nu < 4; nu++) {
            int e2 = 4 * sp0 + nu;
            int spn = L->nbr_p[nu][s];
            int e3 = 4 * spn + 0;
            int e4 = 4 * s + nu;
            o2_t u1 = U[e1], u2 = U[e2], u3 = U[e3], u4 = U[e4];
            if ((u1.s ^ u2.s ^ u3.s ^ u4.s) != 0) continue;
            o2_t u12 = o2_mul(u1, u2);
            o2_t u34i = o2_mul(o2_inv(u3), o2_inv(u4));
            o2_t up = o2_mul(u12, u34i);
            H0 += b * cos(up.th);
            o2_t p1 = o2_mul(o2_mul(u2, u34i), u1);
            o2_t p2 = o2_mul(o2_mul(u34i, u1), u2);
            o2_t u12i = o2_inv(u12);
            o2_t p3 = o2_mul(o2_mul(u12i, u4), u3);
            o2_t p4 = o2_mul(o2_mul(u3, u12i), u4);
            gbuf[e1] -= b * sin(p1.th);
            gbuf[e2] -= b * sin(p2.th);
            gbuf[e3] -= b * sin(p3.th);
            gbuf[e4] -= b * sin(p4.th);
        }
    }
    double gH0_sq_tmp = 0.0;
    for (int i = 0; i < E; i++) gH0_sq_tmp += gbuf[i] * gbuf[i];

    for (int s = 0; s < N; s++) {
        if (site_t(L, s) != L->t1) continue;
        int e1 = 4 * s + 0;
        int sp0 = L->nbr_p[0][s];
        for (int nu = 1; nu < 4; nu++) {
            int e2 = 4 * sp0 + nu;
            int spn = L->nbr_p[nu][s];
            int e3 = 4 * spn + 0;
            int e4 = 4 * s + nu;
            o2_t u1 = U[e1], u2 = U[e2], u3 = U[e3], u4 = U[e4];
            if ((u1.s ^ u2.s ^ u3.s ^ u4.s) != 0) continue;
            o2_t u12 = o2_mul(u1, u2);
            o2_t u34i = o2_mul(o2_inv(u3), o2_inv(u4));
            o2_t up = o2_mul(u12, u34i);
            H1 += b * cos(up.th);
            o2_t p1 = o2_mul(o2_mul(u2, u34i), u1);
            o2_t p2 = o2_mul(o2_mul(u34i, u1), u2);
            o2_t u12i = o2_inv(u12);
            o2_t p3 = o2_mul(o2_mul(u12i, u4), u3);
            o2_t p4 = o2_mul(o2_mul(u3, u12i), u4);
            gbuf[e1] -= b * sin(p1.th);
            gbuf[e2] -= b * sin(p2.th);
            gbuf[e3] -= b * sin(p3.th);
            gbuf[e4] -= b * sin(p4.th);
        }
    }
    double gseam_sq = 0.0;
    for (int i = 0; i < E; i++) gseam_sq += gbuf[i] * gbuf[i];

    memset(gbuf, 0, (size_t)E * sizeof(double));
    double sp_sum = 0.0;
    long alice_cnt = 0, total_plaq = 0;
    for (int s = 0; s < N; s++) {
        for (int mu = 0; mu < 4; mu++) {
            int e1 = 4 * s + mu;
            int sp_mu = L->nbr_p[mu][s];
            for (int nu = mu + 1; nu < 4; nu++) {
                int e2 = 4 * sp_mu + nu;
                int sp_nu = L->nbr_p[nu][s];
                int e3 = 4 * sp_nu + mu;
                int e4 = 4 * s + nu;
                o2_t u1 = U[e1], u2 = U[e2], u3 = U[e3], u4 = U[e4];
                total_plaq++;
                if ((u1.s ^ u2.s ^ u3.s ^ u4.s) != 0) {
                    alice_cnt++;
                    continue;
                }
                if (mu >= 1) {
                    o2_t u12 = o2_mul(u1, u2);
                    o2_t u34i = o2_mul(o2_inv(u3), o2_inv(u4));
                    o2_t up = o2_mul(u12, u34i);
                    sp_sum += cos(up.th);
                    o2_t p1 = o2_mul(o2_mul(u2, u34i), u1);
                    o2_t p2 = o2_mul(o2_mul(u34i, u1), u2);
                    o2_t u12i = o2_inv(u12);
                    o2_t p3 = o2_mul(o2_mul(u12i, u4), u3);
                    o2_t p4 = o2_mul(o2_mul(u3, u12i), u4);
                    gbuf[e1] -= inv_n_sp * sin(p1.th);
                    gbuf[e2] -= inv_n_sp * sin(p2.th);
                    gbuf[e3] -= inv_n_sp * sin(p3.th);
                    gbuf[e4] -= inv_n_sp * sin(p4.th);
                }
            }
        }
    }
    double gplaq_sq = 0.0;
    for (int i = 0; i < E; i++) gplaq_sq += gbuf[i] * gbuf[i];

    double P[3] = {0.0, 0.0, 0.0};
    double gP2[3] = {0.0, 0.0, 0.0};
    double n_loops = (double)(Nt * Ls * Ls);
    double inv_n_loops = 1.0 / n_loops;
    double inv_n_loops2 = inv_n_loops * inv_n_loops;
    long det_triv_cnt = 0, det_tot_cnt = 0;

    for (int axis = 1; axis <= 3; axis++) {
        double psum = 0.0, gsum = 0.0;
        for (int t = 0; t < Nt; t++) {
            for (int a = 0; a < Ls; a++) {
                for (int c = 0; c < Ls; c++) {
                    int s0;
                    if (axis == 1) s0 = site_idx(Nt, Ls, t, 0, a, c);
                    else if (axis == 2) s0 = site_idx(Nt, Ls, t, a, 0, c);
                    else s0 = site_idx(Nt, Ls, t, a, c, 0);
                    o2_t prod = {0, 0.0};
                    int cur = s0;
                    for (int k = 0; k < Ls; k++) {
                        prod = o2_mul(prod, U[4 * cur + axis]);
                        cur = L->nbr_p[axis][cur];
                    }
                    det_tot_cnt++;
                    if (prod.s == 0) {
                        det_triv_cnt++;
                        double cw = cos(prod.th), sw = sin(prod.th);
                        psum += cw;
                        gsum += (double)Ls * (sw * sw);
                    }
                }
            }
        }
        P[axis - 1] = psum * inv_n_loops;
        gP2[axis - 1] = gsum * inv_n_loops2;
    }
    /* Also check temporal determinant lines */
    for (int x = 0; x < Ls; x++) {
        for (int y = 0; y < Ls; y++) {
            for (int z = 0; z < Ls; z++) {
                int s0 = site_idx(Nt, Ls, 0, x, y, z);
                int s_xor = 0;
                int cur = s0;
                for (int k = 0; k < Nt; k++) {
                    s_xor ^= U[4 * cur + 0].s;
                    cur = L->nbr_p[0][cur];
                }
                det_tot_cnt++;
                if (s_xor == 0) det_triv_cnt++;
            }
        }
    }

    double Psq_mean = (P[0] * P[0] + P[1] * P[1] + P[2] * P[2]) / 3.0;
    double Pabs = sqrt(Psq_mean);
    double gPabs_sq = (Psq_mean > 1e-30)
        ? ((P[0] * P[0] * gP2[0] + P[1] * P[1] * gP2[1] + P[2] * P[2] * gP2[2]) / (9.0 * Psq_mean))
        : 0.0;

    obs[0] = H0;
    obs[1] = H1;
    obs[2] = H0 + H1;
    obs[3] = sp_sum * inv_n_sp;
    obs[4] = Pabs;
    obs[5] = P[0];
    obs[6] = P[1];
    obs[7] = P[2];

    gn2[0] = gseam_sq;
    gn2[1] = gplaq_sq;
    gn2[2] = gPabs_sq;
    gn2[3] = (gP2[0] + gP2[1] + gP2[2]) / 3.0;
    gn2[4] = gH0_sq_tmp;

    *alice_frac_out = (double)alice_cnt / (double)total_plaq;
    *triv_det_out = (double)det_triv_cnt / (double)det_tot_cnt;
}

/* ---------- Exact Local Metropolis Warmup (Identical Seam Action S_s!) ---------- */
static double su2_local_link_F(const lat_t *L, const quat_t *U, int s, int mu, double b, double seam_s, quat_t u_cand) {
    double acc = 0.0;
    int sp_mu = L->nbr_p[mu][s];
    for (int nu = 0; nu < 4; nu++) {
        if (nu == mu) continue;
        /* Forward plaquette in (mu, nu) plane at site s */
        int lo = (mu < nu) ? mu : nu;
        double wf = b * plaq_weight(L, s, lo, seam_s);
        int sp_nu = L->nbr_p[nu][s];
        quat_t st_f = q_mul(q_mul(U[4 * sp_mu + nu], q_conj(U[4 * sp_nu + mu])), q_conj(U[4 * s + nu]));
        acc += wf * q_mul(u_cand, st_f).w;

        /* Backward plaquette in (mu, nu) plane at site s - nu */
        int sm_nu = L->nbr_m[nu][s];
        double wb = b * plaq_weight(L, sm_nu, lo, seam_s);
        int sm_nu_p_mu = L->nbr_p[mu][sm_nu];
        /* Plaquette at sm_nu has U_mu(s) on top edge inversely: U_mu(s) * U_nu(sm_nu+mu)^-1 * U_mu(sm_nu)^-1 * U_nu(sm_nu) */
        quat_t st_b = q_mul(q_mul(q_conj(U[4 * sm_nu_p_mu + nu]), q_conj(U[4 * sm_nu + mu])), U[4 * sm_nu + nu]);
        acc += wb * q_mul(u_cand, st_b).w;
    }
    return acc;
}

static void su2_metro_warmup(const lat_t *L, quat_t *U, double b, double seam_s, int n_sweeps, rng_t *rng) {
    double eps = 1.2 / sqrt(1.0 + b);
    for (int sw = 0; sw < n_sweeps; sw++) {
        for (int s = 0; s < L->Nsites; s++) {
            for (int mu = 0; mu < 4; mu++) {
                int e = 4 * s + mu;
                quat_t u_old = U[e];
                double F_old = su2_local_link_F(L, U, s, mu, b, seam_s, u_old);
                for (int hit = 0; hit < 3; hit++) {
                    double vx = eps * rng_normal(rng);
                    double vy = eps * rng_normal(rng);
                    double vz = eps * rng_normal(rng);
                    quat_t u_new = q_norm(q_mul(u_old, q_exp_s3(vx, vy, vz)));
                    double F_new = su2_local_link_F(L, U, s, mu, b, seam_s, u_new);
                    double dF = F_new - F_old;
                    if (dF >= 0.0 || log(rng_uniform(rng) + 1e-300) < dF) {
                        u_old = u_new;
                        F_old = F_new;
                    }
                }
                U[e] = u_old;
            }
        }
    }
}

static double u1_local_link_F(const lat_t *L, const double *U, int s, int mu, double b, double seam_s, double u_cand) {
    double acc = 0.0;
    int sp_mu = L->nbr_p[mu][s];
    for (int nu = 0; nu < 4; nu++) {
        if (nu == mu) continue;
        int lo = (mu < nu) ? mu : nu;
        double wf = b * plaq_weight(L, s, lo, seam_s);
        int sp_nu = L->nbr_p[nu][s];
        double tp_f = u_cand + U[4 * sp_mu + nu] - U[4 * sp_nu + mu] - U[4 * s + nu];
        acc += wf * cos(tp_f);

        int sm_nu = L->nbr_m[nu][s];
        double wb = b * plaq_weight(L, sm_nu, lo, seam_s);
        int sm_nu_p_mu = L->nbr_p[mu][sm_nu];
        double tp_b = U[4 * sm_nu + mu] + U[4 * sm_nu_p_mu + nu] - u_cand - U[4 * sm_nu + nu];
        acc += wb * cos(tp_b);
    }
    return acc;
}

static void u1_metro_warmup(const lat_t *L, double *U, double b, double seam_s, int n_sweeps, rng_t *rng) {
    double eps = 1.5 / sqrt(1.0 + b);
    for (int sw = 0; sw < n_sweeps; sw++) {
        for (int s = 0; s < L->Nsites; s++) {
            for (int mu = 0; mu < 4; mu++) {
                int e = 4 * s + mu;
                double u_old = U[e];
                double F_old = u1_local_link_F(L, U, s, mu, b, seam_s, u_old);
                for (int hit = 0; hit < 3; hit++) {
                    double u_new = wrap_pi(u_old + eps * rng_normal(rng));
                    double F_new = u1_local_link_F(L, U, s, mu, b, seam_s, u_new);
                    double dF = F_new - F_old;
                    if (dF >= 0.0 || log(rng_uniform(rng) + 1e-300) < dF) {
                        u_old = u_new;
                        F_old = F_new;
                    }
                }
                U[e] = u_old;
            }
        }
    }
}

static double o2_local_link_F(const lat_t *L, const o2_t *U, int s, int mu, double b, double seam_s, o2_t u_cand) {
    double acc = 0.0;
    int sp_mu = L->nbr_p[mu][s];
    for (int nu = 0; nu < 4; nu++) {
        if (nu == mu) continue;
        int lo = (mu < nu) ? mu : nu;
        double wf = b * plaq_weight(L, s, lo, seam_s);
        int sp_nu = L->nbr_p[nu][s];
        o2_t u2 = U[4 * sp_mu + nu], u3 = U[4 * sp_nu + mu], u4 = U[4 * s + nu];
        if ((u_cand.s ^ u2.s ^ u3.s ^ u4.s) == 0) {
            o2_t up = o2_mul(o2_mul(u_cand, u2), o2_mul(o2_inv(u3), o2_inv(u4)));
            acc += wf * cos(up.th);
        }

        int sm_nu = L->nbr_m[nu][s];
        double wb = b * plaq_weight(L, sm_nu, lo, seam_s);
        int sm_nu_p_mu = L->nbr_p[mu][sm_nu];
        o2_t b1 = U[4 * sm_nu + mu], b2 = U[4 * sm_nu_p_mu + nu], b4 = U[4 * sm_nu + nu];
        if ((b1.s ^ b2.s ^ u_cand.s ^ b4.s) == 0) {
            o2_t up = o2_mul(o2_mul(b1, b2), o2_mul(o2_inv(u_cand), o2_inv(b4)));
            acc += wb * cos(up.th);
        }
    }
    return acc;
}

static void o2_metro_warmup(
    const lat_t *L, o2_t *U, double b, double seam_s, int n_sweeps, rng_t *rng,
    long *sflip_prop_out, long *sflip_acc_out
) {
    double eps = 1.5 / sqrt(1.0 + b);
    long sp = 0, sa = 0;
    for (int sw = 0; sw < n_sweeps; sw++) {
        for (int s = 0; s < L->Nsites; s++) {
            for (int mu = 0; mu < 4; mu++) {
                int e = 4 * s + mu;
                o2_t u_old = U[e];
                double F_old = o2_local_link_F(L, U, s, mu, b, seam_s, u_old);
                /* 2 continuous theta hits + 1 discrete Z2 reflection flip proposal */
                for (int hit = 0; hit < 2; hit++) {
                    o2_t u_new = { u_old.s, wrap_pi(u_old.th + eps * rng_normal(rng)) };
                    double F_new = o2_local_link_F(L, U, s, mu, b, seam_s, u_new);
                    double dF = F_new - F_old;
                    if (dF >= 0.0 || log(rng_uniform(rng) + 1e-300) < dF) {
                        u_old = u_new;
                        F_old = F_new;
                    }
                }
                {
                    sp++;
                    o2_t u_new = { u_old.s ^ 1, wrap_pi(2.0 * M_PI * rng_uniform(rng) - M_PI) };
                    double F_new = o2_local_link_F(L, U, s, mu, b, seam_s, u_new);
                    double dF = F_new - F_old;
                    if (dF >= 0.0 || log(rng_uniform(rng) + 1e-300) < dF) {
                        u_old = u_new;
                        F_old = F_new;
                        sa++;
                    }
                }
                U[e] = u_old;
            }
        }
    }
    *sflip_prop_out = sp;
    *sflip_acc_out = sa;
}

/* ---------- Exact Single MALA Step ---------- */
static int su2_mala_step(
    const lat_t *L, quat_t *U, quat_t *U_prop,
    double *F_cur, double *g_cur, double *g_prop, double *v_buf,
    double b, double seam_s, double h, rng_t *rng
) {
    int E = L->Nlinks;
    double sq2h = sqrt(2.0 * h);
    int out_of_ball = 0;

    for (int e = 0; e < E; e++) {
        double vx = h * g_cur[3 * e + 0] + sq2h * rng_normal(rng);
        double vy = h * g_cur[3 * e + 1] + sq2h * rng_normal(rng);
        double vz = h * g_cur[3 * e + 2] + sq2h * rng_normal(rng);
        double r2 = vx * vx + vy * vy + vz * vz;
        if (r2 >= M_PI * M_PI) out_of_ball = 1;
        v_buf[3 * e + 0] = vx;
        v_buf[3 * e + 1] = vy;
        v_buf[3 * e + 2] = vz;
        U_prop[e] = q_norm(q_mul(U[e], q_exp_s3(vx, vy, vz)));
    }
    if (out_of_ball) return 0;

    double F_new = su2_action_and_grad(L, U_prop, b, seam_s, g_prop);
    double dot_vg = 0.0;
    double dg2 = 0.0;
    for (int i = 0; i < 3 * E; i++) {
        double g0 = g_cur[i];
        double g1 = g_prop[i];
        dot_vg += v_buf[i] * (g0 + g1);
        dg2 += g1 * g1 - g0 * g0;
    }
    double log_acc = (F_new - *F_cur) - 0.5 * dot_vg - 0.25 * h * dg2;
    if (log_acc >= 0.0 || log(rng_uniform(rng) + 1e-300) < log_acc) {
        memcpy(U, U_prop, (size_t)E * sizeof(quat_t));
        memcpy(g_cur, g_prop, (size_t)(3 * E) * sizeof(double));
        *F_cur = F_new;
        return 1;
    }
    return 0;
}

static int u1_mala_step(
    const lat_t *L, double *U, double *U_prop,
    double *F_cur, double *g_cur, double *g_prop, double *v_buf,
    double b, double seam_s, double h, rng_t *rng
) {
    int E = L->Nlinks;
    double sq2h = sqrt(2.0 * h);
    int out_of_ball = 0;

    for (int e = 0; e < E; e++) {
        double v = h * g_cur[e] + sq2h * rng_normal(rng);
        if (fabs(v) >= M_PI) out_of_ball = 1;
        v_buf[e] = v;
        U_prop[e] = wrap_pi(U[e] + v);
    }
    if (out_of_ball) return 0;

    double F_new = u1_action_and_grad(L, U_prop, b, seam_s, g_prop);
    double dot_vg = 0.0, dg2 = 0.0;
    for (int e = 0; e < E; e++) {
        double g0 = g_cur[e], g1 = g_prop[e];
        dot_vg += v_buf[e] * (g0 + g1);
        dg2 += g1 * g1 - g0 * g0;
    }
    double log_acc = (F_new - *F_cur) - 0.5 * dot_vg - 0.25 * h * dg2;
    if (log_acc >= 0.0 || log(rng_uniform(rng) + 1e-300) < log_acc) {
        memcpy(U, U_prop, (size_t)E * sizeof(double));
        memcpy(g_cur, g_prop, (size_t)E * sizeof(double));
        *F_cur = F_new;
        return 1;
    }
    return 0;
}

static int o2_mala_step(
    const lat_t *L, o2_t *U, o2_t *U_prop,
    double *F_cur, double *g_cur, double *g_prop, double *v_buf,
    double b, double seam_s, double h, rng_t *rng
) {
    int E = L->Nlinks;
    double sq2h = sqrt(2.0 * h);
    int out_of_ball = 0;

    for (int e = 0; e < E; e++) {
        double v = h * g_cur[e] + sq2h * rng_normal(rng);
        if (fabs(v) >= M_PI) out_of_ball = 1;
        v_buf[e] = v;
        U_prop[e].s = U[e].s;
        U_prop[e].th = wrap_pi(U[e].th + v);
    }
    if (out_of_ball) return 0;

    double F_new = o2_action_and_grad(L, U_prop, b, seam_s, g_prop);
    double dot_vg = 0.0, dg2 = 0.0;
    for (int e = 0; e < E; e++) {
        double g0 = g_cur[e], g1 = g_prop[e];
        dot_vg += v_buf[e] * (g0 + g1);
        dg2 += g1 * g1 - g0 * g0;
    }
    double log_acc = (F_new - *F_cur) - 0.5 * dot_vg - 0.25 * h * dg2;
    if (log_acc >= 0.0 || log(rng_uniform(rng) + 1e-300) < log_acc) {
        memcpy(U, U_prop, (size_t)E * sizeof(o2_t));
        memcpy(g_cur, g_prop, (size_t)E * sizeof(double));
        *F_cur = F_new;
        return 1;
    }
    return 0;
}

/* ---------- Exported Self-Test 1A: Exact Gradient FD Check on All 3 Groups ---------- */
void self_test_gradients(int Nt, int Ls, double b, double seam_s, uint64_t seed, double *max_errs_out) {
    lat_t L;
    lat_init(&L, Nt, Ls);
    int E = L.Nlinks;
    rng_t rng;
    rng_seed(&rng, seed);
    double eps = 1e-6;

    /* 1. SU(2) F gradient + O_seam, O_plaq, O_poly_abs gradients */
    {
        quat_t *U = (quat_t *)malloc((size_t)E * sizeof(quat_t));
        double *g = (double *)malloc((size_t)(3 * E) * sizeof(double));
        double *gbuf = (double *)malloc((size_t)(3 * E) * sizeof(double));
        for (int e = 0; e < E; e++) {
            quat_t q = { rng_normal(&rng), rng_normal(&rng), rng_normal(&rng), rng_normal(&rng) };
            U[e] = q_norm(q);
        }
        (void)su2_action_and_grad(&L, U, b, seam_s, g);
        double max_f_err = 0.0;
        for (int e = 0; e < E; e++) {
            quat_t u0 = U[e];
            for (int a = 0; a < 3; a++) {
                double vx = (a == 0) ? eps : 0.0;
                double vy = (a == 1) ? eps : 0.0;
                double vz = (a == 2) ? eps : 0.0;
                U[e] = q_norm(q_mul(u0, q_exp_s3(vx, vy, vz)));
                double fp = su2_action_and_grad(&L, U, b, seam_s, gbuf);
                U[e] = q_norm(q_mul(u0, q_exp_s3(-vx, -vy, -vz)));
                double fm = su2_action_and_grad(&L, U, b, seam_s, gbuf);
                U[e] = u0;
                double fd = (fp - fm) / (2.0 * eps);
                double err = fabs(fd - g[3 * e + a]);
                if (err > max_f_err) max_f_err = err;
            }
        }
        /* Check |nabla O|^2 for O_seam, O_plaq, O_poly_abs, P1..3 against central FD */
        double obs0[8], gn2[5];
        su2_measure_obs(&L, U, b, gbuf, obs0, gn2);
        double fd_gn2[4] = {0.0, 0.0, 0.0, 0.0};
        for (int e = 0; e < E; e++) {
            quat_t u0 = U[e];
            for (int a = 0; a < 3; a++) {
                double vx = (a == 0) ? eps : 0.0;
                double vy = (a == 1) ? eps : 0.0;
                double vz = (a == 2) ? eps : 0.0;
                double op[8], om[8], tmp[5];
                U[e] = q_norm(q_mul(u0, q_exp_s3(vx, vy, vz)));
                su2_measure_obs(&L, U, b, gbuf, op, tmp);
                U[e] = q_norm(q_mul(u0, q_exp_s3(-vx, -vy, -vz)));
                su2_measure_obs(&L, U, b, gbuf, om, tmp);
                U[e] = u0;
                double d_seam = (op[2] - om[2]) / (2.0 * eps);
                double d_plaq = (op[3] - om[3]) / (2.0 * eps);
                double d_pabs = (op[4] - om[4]) / (2.0 * eps);
                double d_p1 = (op[5] - om[5]) / (2.0 * eps);
                double d_p2 = (op[6] - om[6]) / (2.0 * eps);
                double d_p3 = (op[7] - om[7]) / (2.0 * eps);
                fd_gn2[0] += d_seam * d_seam;
                fd_gn2[1] += d_plaq * d_plaq;
                fd_gn2[2] += d_pabs * d_pabs;
                fd_gn2[3] += (d_p1 * d_p1 + d_p2 * d_p2 + d_p3 * d_p3) / 3.0;
            }
        }
        max_errs_out[0] = max_f_err;
        for (int k = 0; k < 4; k++) {
            max_errs_out[1 + k] = fabs(gn2[k] - fd_gn2[k]) / (fabs(fd_gn2[k]) + 1e-12);
        }
        free(U); free(g); free(gbuf);
    }

    /* 2. U(1) F gradient & observable |nabla O|^2 */
    {
        double *U = (double *)malloc((size_t)E * sizeof(double));
        double *g = (double *)malloc((size_t)E * sizeof(double));
        double *gbuf = (double *)malloc((size_t)E * sizeof(double));
        for (int e = 0; e < E; e++) U[e] = wrap_pi(2.0 * M_PI * rng_uniform(&rng) - M_PI);
        (void)u1_action_and_grad(&L, U, b, seam_s, g);
        double max_f_err = 0.0;
        for (int e = 0; e < E; e++) {
            double u0 = U[e];
            U[e] = u0 + eps;
            double fp = u1_action_and_grad(&L, U, b, seam_s, gbuf);
            U[e] = u0 - eps;
            double fm = u1_action_and_grad(&L, U, b, seam_s, gbuf);
            U[e] = u0;
            double err = fabs((fp - fm) / (2.0 * eps) - g[e]);
            if (err > max_f_err) max_f_err = err;
        }
        double obs0[8], gn2[5];
        u1_measure_obs(&L, U, b, gbuf, obs0, gn2);
        double fd_gn2[4] = {0.0, 0.0, 0.0, 0.0};
        for (int e = 0; e < E; e++) {
            double u0 = U[e], op[8], om[8], tmp[5];
            U[e] = u0 + eps; u1_measure_obs(&L, U, b, gbuf, op, tmp);
            U[e] = u0 - eps; u1_measure_obs(&L, U, b, gbuf, om, tmp);
            U[e] = u0;
            double d_seam = (op[2] - om[2]) / (2.0 * eps);
            double d_plaq = (op[3] - om[3]) / (2.0 * eps);
            double d_pabs = (op[4] - om[4]) / (2.0 * eps);
            double d_p1 = (op[5] - om[5]) / (2.0 * eps);
            double d_p2 = (op[6] - om[6]) / (2.0 * eps);
            double d_p3 = (op[7] - om[7]) / (2.0 * eps);
            fd_gn2[0] += d_seam * d_seam;
            fd_gn2[1] += d_plaq * d_plaq;
            fd_gn2[2] += d_pabs * d_pabs;
            fd_gn2[3] += (d_p1 * d_p1 + d_p2 * d_p2 + d_p3 * d_p3) / 3.0;
        }
        max_errs_out[5] = max_f_err;
        double max_o_rel = 0.0;
        for (int k = 0; k < 4; k++) {
            double re = fabs(gn2[k] - fd_gn2[k]) / (fabs(fd_gn2[k]) + 1e-12);
            if (re > max_o_rel) max_o_rel = re;
        }
        max_errs_out[6] = max_o_rel;
        free(U); free(g); free(gbuf);
    }

    /* 3. TRUE O(2) with mixed random s_e in {0,1} AND continuous theta_e! */
    {
        o2_t *U = (o2_t *)malloc((size_t)E * sizeof(o2_t));
        double *g = (double *)malloc((size_t)E * sizeof(double));
        double *gbuf = (double *)malloc((size_t)E * sizeof(double));
        for (int e = 0; e < E; e++) {
            U[e].s = (rng_uniform(&rng) < 0.35) ? 1 : 0;
            U[e].th = wrap_pi(2.0 * M_PI * rng_uniform(&rng) - M_PI);
        }
        (void)o2_action_and_grad(&L, U, b, seam_s, g);
        double max_f_err = 0.0;
        for (int e = 0; e < E; e++) {
            double u0 = U[e].th;
            U[e].th = wrap_pi(u0 + eps);
            double fp = o2_action_and_grad(&L, U, b, seam_s, gbuf);
            U[e].th = wrap_pi(u0 - eps);
            double fm = o2_action_and_grad(&L, U, b, seam_s, gbuf);
            U[e].th = u0;
            double err = fabs((fp - fm) / (2.0 * eps) - g[e]);
            if (err > max_f_err) max_f_err = err;
        }
        double obs0[8], gn2[5], af = 0.0, td = 0.0;
        o2_measure_obs(&L, U, b, gbuf, obs0, gn2, &af, &td);
        double fd_gn2[4] = {0.0, 0.0, 0.0, 0.0};
        for (int e = 0; e < E; e++) {
            double u0 = U[e].th, op[8], om[8], tmp[5], af2, td2;
            U[e].th = wrap_pi(u0 + eps); o2_measure_obs(&L, U, b, gbuf, op, tmp, &af2, &td2);
            U[e].th = wrap_pi(u0 - eps); o2_measure_obs(&L, U, b, gbuf, om, tmp, &af2, &td2);
            U[e].th = u0;
            double d_seam = (op[2] - om[2]) / (2.0 * eps);
            double d_plaq = (op[3] - om[3]) / (2.0 * eps);
            double d_pabs = (op[4] - om[4]) / (2.0 * eps);
            double d_p1 = (op[5] - om[5]) / (2.0 * eps);
            double d_p2 = (op[6] - om[6]) / (2.0 * eps);
            double d_p3 = (op[7] - om[7]) / (2.0 * eps);
            fd_gn2[0] += d_seam * d_seam;
            fd_gn2[1] += d_plaq * d_plaq;
            fd_gn2[2] += d_pabs * d_pabs;
            fd_gn2[3] += (d_p1 * d_p1 + d_p2 * d_p2 + d_p3 * d_p3) / 3.0;
        }
        max_errs_out[7] = max_f_err;
        double max_o_rel = 0.0;
        for (int k = 0; k < 4; k++) {
            double re = fabs(gn2[k] - fd_gn2[k]) / (fabs(fd_gn2[k]) + 1e-12);
            if (re > max_o_rel) max_o_rel = re;
        }
        max_errs_out[8] = max_o_rel;
        free(U); free(g); free(gbuf);
    }

    lat_free(&L);
}

/* ---------- Exported Self-Test 1B: Exact 1-Plaquette MALA Equilibrium & Rayleigh Calibration ----------
 * Single link U in SU(2) (grp=0) or U(1) (grp=1) with weight exp(b * chi(U)):
 *   SU(2): E[chi] = I_2(b) / I_1(b), |nabla chi|^2 = 1 - chi^2
 *   U(1):  E[cos] = I_1(b) / I_0(b), |nabla cos|^2 = sin^2
 * Runs exact MALA with step h and returns:
 *   out[0] = mean(chi)
 *   out[1] = var(chi)
 *   out[2] = mean(|nabla chi|^2)
 *   out[3] = R0_analytic = E[|nabla chi|^2] / Var(chi)
 *   out[4] = R0_dyn_1step = -log(C(h) / C(0)) / h
 *   out[5] = R0_dyn_2step = -log(C(2h) / C(0)) / (2h)
 *   out[6] = acc_rate
 */
void self_test_one_link_mala(int grp, double b, double h, int n_burn, int n_meas, uint64_t seed, double *out) {
    rng_t rng;
    rng_seed(&rng, seed);
    double sq2h = sqrt(2.0 * h);
    double *series = (double *)malloc((size_t)n_meas * sizeof(double));
    double sum_x = 0.0, sum_x2 = 0.0, sum_g2 = 0.0;
    long n_acc = 0;

    if (grp == 0) {
        quat_t U = {1.0, 0.0, 0.0, 0.0};
        double F = b * U.w;
        double g[3] = { -b * U.x, -b * U.y, -b * U.z };
        for (int it = -n_burn; it < n_meas; it++) {
            double v[3];
            for (int a = 0; a < 3; a++) v[a] = h * g[a] + sq2h * rng_normal(&rng);
            double r2 = v[0]*v[0] + v[1]*v[1] + v[2]*v[2];
            if (r2 < M_PI * M_PI) {
                quat_t Up = q_norm(q_mul(U, q_exp_s3(v[0], v[1], v[2])));
                double Fp = b * Up.w;
                double gp[3] = { -b * Up.x, -b * Up.y, -b * Up.z };
                double dot_vg = 0.0, dg2 = 0.0;
                for (int a = 0; a < 3; a++) {
                    dot_vg += v[a] * (g[a] + gp[a]);
                    dg2 += gp[a] * gp[a] - g[a] * g[a];
                }
                double la = (Fp - F) - 0.5 * dot_vg - 0.25 * h * dg2;
                if (la >= 0.0 || log(rng_uniform(&rng) + 1e-300) < la) {
                    U = Up; F = Fp;
                    g[0] = gp[0]; g[1] = gp[1]; g[2] = gp[2];
                    if (it >= 0) n_acc++;
                }
            }
            if (it >= 0) {
                double x = U.w;
                series[it] = x;
                sum_x += x;
                sum_x2 += x * x;
                sum_g2 += (1.0 - x * x);
            }
        }
    } else {
        double th = 0.0;
        double F = b * cos(th);
        double g = -b * sin(th);
        for (int it = -n_burn; it < n_meas; it++) {
            double v = h * g + sq2h * rng_normal(&rng);
            if (fabs(v) < M_PI) {
                double thp = wrap_pi(th + v);
                double Fp = b * cos(thp);
                double gp = -b * sin(thp);
                double la = (Fp - F) - 0.5 * v * (g + gp) - 0.25 * h * (gp * gp - g * g);
                if (la >= 0.0 || log(rng_uniform(&rng) + 1e-300) < la) {
                    th = thp; F = Fp; g = gp;
                    if (it >= 0) n_acc++;
                }
            }
            if (it >= 0) {
                double x = cos(th);
                series[it] = x;
                sum_x += x;
                sum_x2 += x * x;
                sum_g2 += sin(th) * sin(th);
            }
        }
    }

    double mx = sum_x / (double)n_meas;
    double vx = sum_x2 / (double)n_meas - mx * mx;
    double mg2 = sum_g2 / (double)n_meas;
    double c1 = 0.0, c2 = 0.0;
    for (int i = 0; i < n_meas - 1; i++) c1 += (series[i] - mx) * (series[i + 1] - mx);
    for (int i = 0; i < n_meas - 2; i++) c2 += (series[i] - mx) * (series[i + 2] - mx);
    c1 /= (double)(n_meas - 1);
    c2 /= (double)(n_meas - 2);

    out[0] = mx;
    out[1] = vx;
    out[2] = mg2;
    out[3] = mg2 / vx;
    out[4] = -log(c1 / vx) / h;
    out[5] = -log(c2 / vx) / (2.0 * h);
    out[6] = (double)n_acc / (double)n_meas;
    free(series);
}

/* ---------- Exported Production Chain Runner (Thread-Safe, Releases Python GIL!) ----------
 * Runs 1 independent MALA trajectory on (Nt x Ls^3) for grp in {0:SU(2), 1:U(1), 2:TRUE O(2)}:
 *   1. Ordered start + n_metro local Metropolis warmup sweeps (exact seam action S_s;
 *      for TRUE O(2), includes discrete s_e flips!).
 *   2. Auto-check h on 300 MALA warmup steps: if acc < 0.985, scale h down gently (up to 3 halvings)
 *      so EVERY trajectory has acc >= 0.985! Wait: to ensure ALL 12 chains for the SAME (grp,L,b,s)
 *      share the EXACT SAME step size h and sample spacing dt = stride * h, we take fixed h_in from
 *      Python (after a single shared pre-calibration call `calibrate_mala_h`!) — ZERO chain-to-chain
 *      step-size drift!
 *   3. n_burn_mala MALA burn-in steps at fixed h_in.
 *   4. n_samples recorded samples separated by `stride` MALA steps:
 *      Writes obs_series[n_samples * 8] (H0, H1, O_seam, O_plaq, |P|, P1, P2, P3)
 *      and accumulates exact mean |nabla O|^2 in stats_out[12]:
 *        [0] acc_rate
 *        [1..5] mean(gn2[0..4]) = E[|nabla O_seam|^2], E[|nabla O_plaq|^2], E[|nabla |P||^2],
 *                                 E[|nabla P_odd|^2], max(|nabla H0|^2)
 *        [6] mean_alice_frac (O(2) only, 0 else)
 *        [7] mean_triv_det   (O(2) only, 1 else)
 *        [8] warmup_sflip_acc_rate (O(2) only, 0 else)
 *        [9] mean_F_per_plaq
 */
double calibrate_mala_h(
    int grp, int Nt, int Ls, double b, double seam_s,
    double h_init, int n_metro, uint64_t seed, double *acc_out
) {
    lat_t L;
    lat_init(&L, Nt, Ls);
    int E = L.Nlinks;
    rng_t rng;
    rng_seed(&rng, seed);
    double h = h_init;
    double acc = 0.0;

    if (grp == 0) {
        quat_t *U = (quat_t *)malloc((size_t)E * sizeof(quat_t));
        quat_t *Up = (quat_t *)malloc((size_t)E * sizeof(quat_t));
        double *g = (double *)malloc((size_t)(3 * E) * sizeof(double));
        double *gp = (double *)malloc((size_t)(3 * E) * sizeof(double));
        double *v = (double *)malloc((size_t)(3 * E) * sizeof(double));
        for (int e = 0; e < E; e++) { U[e].w = 1.0; U[e].x = U[e].y = U[e].z = 0.0; }
        su2_metro_warmup(&L, U, b, seam_s, n_metro, &rng);
        double F = su2_action_and_grad(&L, U, b, seam_s, g);
        for (int tries = 0; tries < 8; tries++) {
            int nacc = 0, ntest = 400;
            for (int k = 0; k < ntest; k++) {
                nacc += su2_mala_step(&L, U, Up, &F, g, gp, v, b, seam_s, h, &rng);
            }
            acc = (double)nacc / (double)ntest;
            if (acc >= 0.985) break;
            h *= 0.65;
        }
        free(U); free(Up); free(g); free(gp); free(v);
    } else if (grp == 1) {
        double *U = (double *)calloc((size_t)E, sizeof(double));
        double *Up = (double *)malloc((size_t)E * sizeof(double));
        double *g = (double *)malloc((size_t)E * sizeof(double));
        double *gp = (double *)malloc((size_t)E * sizeof(double));
        double *v = (double *)malloc((size_t)E * sizeof(double));
        u1_metro_warmup(&L, U, b, seam_s, n_metro, &rng);
        double F = u1_action_and_grad(&L, U, b, seam_s, g);
        for (int tries = 0; tries < 8; tries++) {
            int nacc = 0, ntest = 400;
            for (int k = 0; k < ntest; k++) {
                nacc += u1_mala_step(&L, U, Up, &F, g, gp, v, b, seam_s, h, &rng);
            }
            acc = (double)nacc / (double)ntest;
            if (acc >= 0.985) break;
            h *= 0.65;
        }
        free(U); free(Up); free(g); free(gp); free(v);
    } else {
        o2_t *U = (o2_t *)calloc((size_t)E, sizeof(o2_t));
        o2_t *Up = (o2_t *)malloc((size_t)E * sizeof(o2_t));
        double *g = (double *)malloc((size_t)E * sizeof(double));
        double *gp = (double *)malloc((size_t)E * sizeof(double));
        double *v = (double *)malloc((size_t)E * sizeof(double));
        long sp = 0, sa = 0;
        o2_metro_warmup(&L, U, b, seam_s, n_metro, &rng, &sp, &sa);
        double F = o2_action_and_grad(&L, U, b, seam_s, g);
        for (int tries = 0; tries < 8; tries++) {
            int nacc = 0, ntest = 400;
            for (int k = 0; k < ntest; k++) {
                nacc += o2_mala_step(&L, U, Up, &F, g, gp, v, b, seam_s, h, &rng);
            }
            acc = (double)nacc / (double)ntest;
            if (acc >= 0.985) break;
            h *= 0.65;
        }
        free(U); free(Up); free(g); free(gp); free(v);
    }
    lat_free(&L);
    *acc_out = acc;
    return h;
}

void run_mala_chain(
    int grp, int Nt, int Ls, double b, double seam_s, double h,
    int n_metro, int n_burn_mala, int n_samples, int stride,
    uint64_t seed, double *obs_series_out, double *stats_out
) {
    lat_t L;
    lat_init(&L, Nt, Ls);
    int E = L.Nlinks;
    rng_t rng;
    rng_seed(&rng, seed);

    double sum_gn2[4] = {0.0, 0.0, 0.0, 0.0};
    double max_gH0_sq = 0.0;
    double sum_alice = 0.0, sum_td = 0.0, sum_F = 0.0;
    long n_acc = 0, n_steps = (long)n_samples * (long)stride;
    long sp_warm = 0, sa_warm = 0;

    if (grp == 0) {
        quat_t *U = (quat_t *)malloc((size_t)E * sizeof(quat_t));
        quat_t *Up = (quat_t *)malloc((size_t)E * sizeof(quat_t));
        double *g = (double *)malloc((size_t)(3 * E) * sizeof(double));
        double *gp = (double *)malloc((size_t)(3 * E) * sizeof(double));
        double *v = (double *)malloc((size_t)(3 * E) * sizeof(double));
        double *gbuf = (double *)malloc((size_t)(3 * E) * sizeof(double));
        for (int e = 0; e < E; e++) { U[e].w = 1.0; U[e].x = U[e].y = U[e].z = 0.0; }
        su2_metro_warmup(&L, U, b, seam_s, n_metro, &rng);
        double F = su2_action_and_grad(&L, U, b, seam_s, g);
        for (int k = 0; k < n_burn_mala; k++) {
            (void)su2_mala_step(&L, U, Up, &F, g, gp, v, b, seam_s, h, &rng);
        }
        for (int s_idx = 0; s_idx < n_samples; s_idx++) {
            for (int k = 0; k < stride; k++) {
                n_acc += su2_mala_step(&L, U, Up, &F, g, gp, v, b, seam_s, h, &rng);
            }
            double obs[8], gn2[5];
            su2_measure_obs(&L, U, b, gbuf, obs, gn2);
            memcpy(obs_series_out + 8 * s_idx, obs, 8 * sizeof(double));
            for (int j = 0; j < 4; j++) sum_gn2[j] += gn2[j];
            if (gn2[4] > max_gH0_sq) max_gH0_sq = gn2[4];
            sum_F += F;
            sum_td += 1.0;
        }
        free(U); free(Up); free(g); free(gp); free(v); free(gbuf);
    } else if (grp == 1) {
        double *U = (double *)calloc((size_t)E, sizeof(double));
        double *Up = (double *)malloc((size_t)E * sizeof(double));
        double *g = (double *)malloc((size_t)E * sizeof(double));
        double *gp = (double *)malloc((size_t)E * sizeof(double));
        double *v = (double *)malloc((size_t)E * sizeof(double));
        double *gbuf = (double *)malloc((size_t)E * sizeof(double));
        u1_metro_warmup(&L, U, b, seam_s, n_metro, &rng);
        double F = u1_action_and_grad(&L, U, b, seam_s, g);
        for (int k = 0; k < n_burn_mala; k++) {
            (void)u1_mala_step(&L, U, Up, &F, g, gp, v, b, seam_s, h, &rng);
        }
        for (int s_idx = 0; s_idx < n_samples; s_idx++) {
            for (int k = 0; k < stride; k++) {
                n_acc += u1_mala_step(&L, U, Up, &F, g, gp, v, b, seam_s, h, &rng);
            }
            double obs[8], gn2[5];
            u1_measure_obs(&L, U, b, gbuf, obs, gn2);
            memcpy(obs_series_out + 8 * s_idx, obs, 8 * sizeof(double));
            for (int j = 0; j < 4; j++) sum_gn2[j] += gn2[j];
            if (gn2[4] > max_gH0_sq) max_gH0_sq = gn2[4];
            sum_F += F;
            sum_td += 1.0;
        }
        free(U); free(Up); free(g); free(gp); free(v); free(gbuf);
    } else {
        o2_t *U = (o2_t *)calloc((size_t)E, sizeof(o2_t));
        o2_t *Up = (o2_t *)malloc((size_t)E * sizeof(o2_t));
        double *g = (double *)malloc((size_t)E * sizeof(double));
        double *gp = (double *)malloc((size_t)E * sizeof(double));
        double *v = (double *)malloc((size_t)E * sizeof(double));
        double *gbuf = (double *)malloc((size_t)E * sizeof(double));
        o2_metro_warmup(&L, U, b, seam_s, n_metro, &rng, &sp_warm, &sa_warm);
        double F = o2_action_and_grad(&L, U, b, seam_s, g);
        for (int k = 0; k < n_burn_mala; k++) {
            (void)o2_mala_step(&L, U, Up, &F, g, gp, v, b, seam_s, h, &rng);
        }
        for (int s_idx = 0; s_idx < n_samples; s_idx++) {
            for (int k = 0; k < stride; k++) {
                n_acc += o2_mala_step(&L, U, Up, &F, g, gp, v, b, seam_s, h, &rng);
            }
            double obs[8], gn2[5], af = 0.0, td = 1.0;
            o2_measure_obs(&L, U, b, gbuf, obs, gn2, &af, &td);
            memcpy(obs_series_out + 8 * s_idx, obs, 8 * sizeof(double));
            for (int j = 0; j < 4; j++) sum_gn2[j] += gn2[j];
            if (gn2[4] > max_gH0_sq) max_gH0_sq = gn2[4];
            sum_alice += af;
            sum_td += td;
            sum_F += F;
        }
        free(U); free(Up); free(g); free(gp); free(v); free(gbuf);
    }

    double inv_ns = 1.0 / (double)n_samples;
    stats_out[0] = (double)n_acc / (double)n_steps;
    for (int j = 0; j < 4; j++) stats_out[1 + j] = sum_gn2[j] * inv_ns;
    stats_out[5] = max_gH0_sq;
    stats_out[6] = sum_alice * inv_ns;
    stats_out[7] = sum_td * inv_ns;
    stats_out[8] = (sp_warm > 0) ? ((double)sa_warm / (double)sp_warm) : 0.0;
    stats_out[9] = sum_F * inv_ns / (6.0 * (double)L.Nsites);
    lat_free(&L);
}
