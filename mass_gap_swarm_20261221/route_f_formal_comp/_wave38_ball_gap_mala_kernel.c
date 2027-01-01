/*
 * Wave 38 Part 2 — Exact Reversible Riemannian MALA Kernel for OpenAI #72 WILSON_BALL_GAP
 *
 * Implements exact unimodular Lie-group MALA restricted to ANY active link subset A subset E
 * of an L_host^4 (default 8^4) 4D periodic torus, holding all links outside A strictly frozen:
 *   - Active set A = B_R (Euclidean ball |x_e - z| < R around z = (4,4,4,4)) for conditional
 *     interior ball diffusion gap lambda_*(B_R; U_ext).
 *   - Active set A = J_z (thin boundary shell |x_e - z| in [R, R+1]) for #72 Section 5
 *     randomized exterior healing P_{z,T} (holding BOTH interior B_R AND far exterior > R+1 frozen!).
 *
 * Three gauge groups with EXACT unit-manifold metrics:
 *   grp = 0: SU(2) ~= S^3 (unit radius, Ric = +2 I, exact unimodular MALA)
 *   grp = 1: U(1)  ~= S^1 (unit radius, Ric = 0)
 *   grp = 2: TRUE O(2) = U(1) rtimes Z_2 (s_e in {0,1}, sigma^2 = +1, Tr(C R_th) = 0)
 *
 * Interior gauge-invariant observables (100% invariant under interior gauge transformations at V_int(B_R)):
 *   obs[0] = O_plq_int   : mean chi(U_p) over all plaquettes incident to B_R
 *   obs[1] = O_rad_int   : radial-weighted (1 - r_p^2 / R^2)_+ mean chi(U_p) over full-interior plaquettes
 *   obs[2] = W_2x2_int   : mean chi(W_{2x2}) over the 6 central 2x2 Wilson loops around z=(4,4,4,4)
 *   obs[3..14] = O_diam_vec: 12 components (4 axes x 3 imag quat parts for SU(2); 4 axes x sin(Phi) in slots 3..6 for U(1)/O(2))
 *                            of the 4 straight boundary-to-boundary diameter Wilson lines across B_R!
 *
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
    do { u1 = rng_uniform(r); } while (u1 <= 1e-300);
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

typedef struct { int s; double th; } o2_t;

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

/* ---------- 4D Host Torus + Compact Ball/Shell Patch Structure ---------- */
typedef struct {
    int L, Nsites, Nlinks;
    int *nbr_p[4];
    int *nbr_m[4];
} host_t;

static inline int site_idx(int L, int t, int x, int y, int z) {
    return ((t * L + x) * L + y) * L + z;
}

static void host_init(host_t *H, int L) {
    H->L = L;
    H->Nsites = L * L * L * L;
    H->Nlinks = 4 * H->Nsites;
    for (int mu = 0; mu < 4; mu++) {
        H->nbr_p[mu] = (int *)malloc((size_t)H->Nsites * sizeof(int));
        H->nbr_m[mu] = (int *)malloc((size_t)H->Nsites * sizeof(int));
    }
    for (int t = 0; t < L; t++) {
        for (int x = 0; x < L; x++) {
            for (int y = 0; y < L; y++) {
                for (int z = 0; z < L; z++) {
                    int s = site_idx(L, t, x, y, z);
                    H->nbr_p[0][s] = site_idx(L, (t + 1) % L, x, y, z);
                    H->nbr_m[0][s] = site_idx(L, (t + L - 1) % L, x, y, z);
                    H->nbr_p[1][s] = site_idx(L, t, (x + 1) % L, y, z);
                    H->nbr_m[1][s] = site_idx(L, t, (x + L - 1) % L, y, z);
                    H->nbr_p[2][s] = site_idx(L, t, x, (y + 1) % L, z);
                    H->nbr_m[2][s] = site_idx(L, t, x, (y + L - 1) % L, z);
                    H->nbr_p[3][s] = site_idx(L, t, x, y, (z + 1) % L);
                    H->nbr_m[3][s] = site_idx(L, t, x, y, (z + L - 1) % L);
                }
            }
        }
    }
}

static void host_free(host_t *H) {
    for (int mu = 0; mu < 4; mu++) {
        free(H->nbr_p[mu]);
        free(H->nbr_m[mu]);
    }
}

static inline double wrap_disp(double a, double c, int L) {
    double d = a - c;
    double half = 0.5 * (double)L;
    if (d > half) d -= (double)L;
    if (d < -half) d += (double)L;
    return d;
}

typedef struct {
    int e1, e2, e3, e4; /* global link indices in host */
    int a1, a2, a3, a4; /* local active index 0..n_act-1, or -1 if frozen */
    int mu, nu;
    int full_int;       /* 1 if all 4 links active */
    double rad_w;       /* radial weight (1 - r_p^2 / R^2)_+ */
} plaq_rec_t;

typedef struct {
    int n_act;
    int *act_links;     /* length n_act: global link indices */
    int *link_to_act;   /* length Nlinks: -1 if frozen, else 0..n_act-1 */
    int n_plaq;
    plaq_rec_t *plaqs;
    double rad_w_sum;
    /* 6 central 2x2 loops around z=(c,c,c,c): each has 8 links + sign (+1 fwd, -1 inv) */
    int loop2_links[6][8];
    int loop2_signs[6][8];
    /* 4 diameter chords along mu=0..3 through z=(c,c,c,c) strictly inside B_R */
    int diam_len;
    int diam_links[4][16];
} patch_t;

static void patch_init_subset(
    const host_t *H, double R, int is_shell, patch_t *P
) {
    int L = H->L;
    int c = L / 2; /* center vertex z = (4,4,4,4) for L=8 */
    double cz = (double)c;
    P->link_to_act = (int *)malloc((size_t)H->Nlinks * sizeof(int));
    for (int e = 0; e < H->Nlinks; e++) P->link_to_act[e] = -1;

    int cap_act = 0;
    for (int t = 0; t < L; t++) {
        for (int x = 0; x < L; x++) {
            for (int y = 0; y < L; y++) {
                for (int z = 0; z < L; z++) {
                    int s = site_idx(L, t, x, y, z);
                    double coords[4] = {(double)t, (double)x, (double)y, (double)z};
                    for (int mu = 0; mu < 4; mu++) {
                        double mid[4] = {coords[0], coords[1], coords[2], coords[3]};
                        mid[mu] += 0.5;
                        double r2 = 0.0;
                        for (int k = 0; k < 4; k++) {
                            double d = wrap_disp(mid[k], cz, L);
                            r2 += d * d;
                        }
                        double r = sqrt(r2);
                        int take = is_shell ? (r >= R && r <= R + 1.0) : (r < R);
                        if (take) {
                            P->link_to_act[4 * s + mu] = cap_act++;
                        }
                    }
                }
            }
        }
    }
    P->n_act = cap_act;
    P->act_links = (int *)malloc((size_t)(cap_act > 0 ? cap_act : 1) * sizeof(int));
    for (int e = 0; e < H->Nlinks; e++) {
        int a = P->link_to_act[e];
        if (a >= 0) P->act_links[a] = e;
    }

    /* Collect all incident plaquettes touching at least one active link */
    int max_p = 6 * H->Nsites;
    plaq_rec_t *tmp = (plaq_rec_t *)malloc((size_t)max_p * sizeof(plaq_rec_t));
    int np = 0;
    double rw_sum = 0.0;
    for (int t = 0; t < L; t++) {
        for (int x = 0; x < L; x++) {
            for (int y = 0; y < L; y++) {
                for (int z = 0; z < L; z++) {
                    int s = site_idx(L, t, x, y, z);
                    double coords[4] = {(double)t, (double)x, (double)y, (double)z};
                    for (int mu = 0; mu < 4; mu++) {
                        int e1 = 4 * s + mu;
                        int sp_mu = H->nbr_p[mu][s];
                        for (int nu = mu + 1; nu < 4; nu++) {
                            int e2 = 4 * sp_mu + nu;
                            int sp_nu = H->nbr_p[nu][s];
                            int e3 = 4 * sp_nu + mu;
                            int e4 = 4 * s + nu;
                            int a1 = P->link_to_act[e1];
                            int a2 = P->link_to_act[e2];
                            int a3 = P->link_to_act[e3];
                            int a4 = P->link_to_act[e4];
                            if (a1 < 0 && a2 < 0 && a3 < 0 && a4 < 0) continue;
                            plaq_rec_t rec;
                            rec.e1 = e1; rec.e2 = e2; rec.e3 = e3; rec.e4 = e4;
                            rec.a1 = a1; rec.a2 = a2; rec.a3 = a3; rec.a4 = a4;
                            rec.mu = mu; rec.nu = nu;
                            rec.full_int = (a1 >= 0 && a2 >= 0 && a3 >= 0 && a4 >= 0) ? 1 : 0;
                            /* Plaquette center midpoint */
                            double pc[4] = {coords[0], coords[1], coords[2], coords[3]};
                            pc[mu] += 0.5; pc[nu] += 0.5;
                            double r2 = 0.0;
                            for (int k = 0; k < 4; k++) {
                                double d = wrap_disp(pc[k], cz, L);
                                r2 += d * d;
                            }
                            double w = 1.0 - r2 / (R * R);
                            if (w < 0.0) w = 0.0;
                            rec.rad_w = rec.full_int ? w : 0.0;
                            rw_sum += rec.rad_w;
                            tmp[np++] = rec;
                        }
                    }
                }
            }
        }
    }
    P->n_plaq = np;
    P->plaqs = (plaq_rec_t *)malloc((size_t)(np > 0 ? np : 1) * sizeof(plaq_rec_t));
    memcpy(P->plaqs, tmp, (size_t)np * sizeof(plaq_rec_t));
    free(tmp);
    P->rad_w_sum = rw_sum;

    /* 6 central 2x2 Wilson loops around (c,c,c,c): starts at c - e_mu - e_nu */
    int lidx = 0;
    for (int mu = 0; mu < 4; mu++) {
        for (int nu = mu + 1; nu < 4; nu++) {
            int p[4] = {c, c, c, c};
            p[mu] = (p[mu] + L - 1) % L;
            p[nu] = (p[nu] + L - 1) % L;
            int cur = site_idx(L, p[0], p[1], p[2], p[3]);
            /* +mu, +mu, +nu, +nu, -mu, -mu, -nu, -nu */
            P->loop2_links[lidx][0] = 4 * cur + mu; P->loop2_signs[lidx][0] = +1; cur = H->nbr_p[mu][cur];
            P->loop2_links[lidx][1] = 4 * cur + mu; P->loop2_signs[lidx][1] = +1; cur = H->nbr_p[mu][cur];
            P->loop2_links[lidx][2] = 4 * cur + nu; P->loop2_signs[lidx][2] = +1; cur = H->nbr_p[nu][cur];
            P->loop2_links[lidx][3] = 4 * cur + nu; P->loop2_signs[lidx][3] = +1; cur = H->nbr_p[nu][cur];
            cur = H->nbr_m[mu][cur]; P->loop2_links[lidx][4] = 4 * cur + mu; P->loop2_signs[lidx][4] = -1;
            cur = H->nbr_m[mu][cur]; P->loop2_links[lidx][5] = 4 * cur + mu; P->loop2_signs[lidx][5] = -1;
            cur = H->nbr_m[nu][cur]; P->loop2_links[lidx][6] = 4 * cur + nu; P->loop2_signs[lidx][6] = -1;
            cur = H->nbr_m[nu][cur]; P->loop2_links[lidx][7] = 4 * cur + nu; P->loop2_signs[lidx][7] = -1;
            lidx++;
        }
    }

    /* 4 straight boundary-to-boundary diameter chords strictly inside B_R along mu=0..3 */
    int half_steps = (int)floor(R + 0.5); /* e.g. R=1.6 -> 2, R=2.1 -> 2, R=2.6 -> 3, R=3.1 -> 3 */
    while (half_steps > 0 && ((double)half_steps - 0.5) >= R) half_steps--;
    if (half_steps < 1) half_steps = 1;
    P->diam_len = 2 * half_steps;
    for (int mu = 0; mu < 4; mu++) {
        int p[4] = {c, c, c, c};
        p[mu] = (c + L - half_steps) % L;
        int cur = site_idx(L, p[0], p[1], p[2], p[3]);
        for (int k = 0; k < P->diam_len; k++) {
            P->diam_links[mu][k] = 4 * cur + mu;
            cur = H->nbr_p[mu][cur];
        }
    }
}

static void patch_free(patch_t *P) {
    free(P->act_links);
    free(P->link_to_act);
    free(P->plaqs);
}

/* ---------- Exact Patch Action & Gradient (Active Links Only!) ---------- */
static double su2_patch_F_and_grad(
    const patch_t *P, const quat_t *U, double b, double *g_act
) {
    memset(g_act, 0, (size_t)(3 * P->n_act) * sizeof(double));
    double F = 0.0;
    for (int ip = 0; ip < P->n_plaq; ip++) {
        const plaq_rec_t *pl = &P->plaqs[ip];
        quat_t u1 = U[pl->e1], u2 = U[pl->e2], u3 = U[pl->e3], u4 = U[pl->e4];
        quat_t u12 = q_mul(u1, u2);
        quat_t u34i = q_mul(q_conj(u3), q_conj(u4));
        quat_t up = q_mul(u12, u34i);
        F += b * up.w;

        if (pl->a1 >= 0) {
            quat_t p1 = q_mul(q_mul(u2, u34i), u1);
            int k = 3 * pl->a1;
            g_act[k + 0] -= b * p1.x; g_act[k + 1] -= b * p1.y; g_act[k + 2] -= b * p1.z;
        }
        if (pl->a2 >= 0) {
            quat_t p2 = q_mul(q_mul(u34i, u1), u2);
            int k = 3 * pl->a2;
            g_act[k + 0] -= b * p2.x; g_act[k + 1] -= b * p2.y; g_act[k + 2] -= b * p2.z;
        }
        if (pl->a3 >= 0 || pl->a4 >= 0) {
            quat_t u12i = q_conj(u12);
            if (pl->a3 >= 0) {
                quat_t p3 = q_mul(q_mul(u12i, u4), u3);
                int k = 3 * pl->a3;
                g_act[k + 0] -= b * p3.x; g_act[k + 1] -= b * p3.y; g_act[k + 2] -= b * p3.z;
            }
            if (pl->a4 >= 0) {
                quat_t p4 = q_mul(q_mul(u3, u12i), u4);
                int k = 3 * pl->a4;
                g_act[k + 0] -= b * p4.x; g_act[k + 1] -= b * p4.y; g_act[k + 2] -= b * p4.z;
            }
        }
    }
    return F;
}

static double u1_patch_F_and_grad(
    const patch_t *P, const double *U, double b, double *g_act
) {
    memset(g_act, 0, (size_t)P->n_act * sizeof(double));
    double F = 0.0;
    for (int ip = 0; ip < P->n_plaq; ip++) {
        const plaq_rec_t *pl = &P->plaqs[ip];
        double tp = U[pl->e1] + U[pl->e2] - U[pl->e3] - U[pl->e4];
        F += b * cos(tp);
        double ds = b * sin(tp);
        if (pl->a1 >= 0) g_act[pl->a1] -= ds;
        if (pl->a2 >= 0) g_act[pl->a2] -= ds;
        if (pl->a3 >= 0) g_act[pl->a3] += ds;
        if (pl->a4 >= 0) g_act[pl->a4] += ds;
    }
    return F;
}

static double o2_patch_F_and_grad(
    const patch_t *P, const o2_t *U, double b, double *g_act
) {
    memset(g_act, 0, (size_t)P->n_act * sizeof(double));
    double F = 0.0;
    for (int ip = 0; ip < P->n_plaq; ip++) {
        const plaq_rec_t *pl = &P->plaqs[ip];
        o2_t u1 = U[pl->e1], u2 = U[pl->e2], u3 = U[pl->e3], u4 = U[pl->e4];
        if ((u1.s ^ u2.s ^ u3.s ^ u4.s) != 0) continue;
        o2_t u12 = o2_mul(u1, u2);
        o2_t u34i = o2_mul(o2_inv(u3), o2_inv(u4));
        o2_t up = o2_mul(u12, u34i);
        F += b * cos(up.th);
        if (pl->a1 >= 0) g_act[pl->a1] -= b * sin(o2_mul(o2_mul(u2, u34i), u1).th);
        if (pl->a2 >= 0) g_act[pl->a2] -= b * sin(o2_mul(o2_mul(u34i, u1), u2).th);
        if (pl->a3 >= 0 || pl->a4 >= 0) {
            o2_t u12i = o2_inv(u12);
            if (pl->a3 >= 0) g_act[pl->a3] -= b * sin(o2_mul(o2_mul(u12i, u4), u3).th);
            if (pl->a4 >= 0) g_act[pl->a4] -= b * sin(o2_mul(o2_mul(u3, u12i), u4).th);
        }
    }
    return F;
}

/* ---------- Exact Ball Interior Observables & |nabla_int O|^2 ----------
 * obs[0] = O_plq_int
 * obs[1] = O_rad_int
 * obs[2] = W_2x2_int
 * obs[3..14] = O_diam_vec (12 values for SU(2); 4 values in [3..6] for U(1)/O(2))
 * gn2[0] = |nabla_int O_plq_int|^2
 * gn2[1] = |nabla_int O_rad_int|^2
 * gn2[2] = |nabla_int W_2x2_int|^2
 * gn2[3] = mean_comp |nabla_int O_diam_vec_c|^2  (averaged over 12 comps for SU(2), 4 for U(1)/O(2))
 */
static void su2_ball_measure(
    const patch_t *P, const quat_t *U,
    double *g1, double *g2, double *obs, double *gn2
) {
    int na = P->n_act;
    memset(g1, 0, (size_t)(3 * na) * sizeof(double));
    memset(g2, 0, (size_t)(3 * na) * sizeof(double));
    double inv_np = 1.0 / (double)P->n_plaq;
    double inv_rw = (P->rad_w_sum > 1e-12) ? (1.0 / P->rad_w_sum) : 0.0;
    double sum_plq = 0.0, sum_rad = 0.0;

    for (int ip = 0; ip < P->n_plaq; ip++) {
        const plaq_rec_t *pl = &P->plaqs[ip];
        quat_t u1 = U[pl->e1], u2 = U[pl->e2], u3 = U[pl->e3], u4 = U[pl->e4];
        quat_t u12 = q_mul(u1, u2);
        quat_t u34i = q_mul(q_conj(u3), q_conj(u4));
        quat_t up = q_mul(u12, u34i);
        sum_plq += up.w;
        double rw = pl->rad_w * inv_rw;
        if (rw > 0.0) sum_rad += rw * up.w;

        if (pl->a1 >= 0) {
            quat_t p1 = q_mul(q_mul(u2, u34i), u1);
            int k = 3 * pl->a1;
            g1[k+0] -= inv_np * p1.x; g1[k+1] -= inv_np * p1.y; g1[k+2] -= inv_np * p1.z;
            if (rw > 0.0) { g2[k+0] -= rw * p1.x; g2[k+1] -= rw * p1.y; g2[k+2] -= rw * p1.z; }
        }
        if (pl->a2 >= 0) {
            quat_t p2 = q_mul(q_mul(u34i, u1), u2);
            int k = 3 * pl->a2;
            g1[k+0] -= inv_np * p2.x; g1[k+1] -= inv_np * p2.y; g1[k+2] -= inv_np * p2.z;
            if (rw > 0.0) { g2[k+0] -= rw * p2.x; g2[k+1] -= rw * p2.y; g2[k+2] -= rw * p2.z; }
        }
        if (pl->a3 >= 0 || pl->a4 >= 0) {
            quat_t u12i = q_conj(u12);
            if (pl->a3 >= 0) {
                quat_t p3 = q_mul(q_mul(u12i, u4), u3);
                int k = 3 * pl->a3;
                g1[k+0] -= inv_np * p3.x; g1[k+1] -= inv_np * p3.y; g1[k+2] -= inv_np * p3.z;
                if (rw > 0.0) { g2[k+0] -= rw * p3.x; g2[k+1] -= rw * p3.y; g2[k+2] -= rw * p3.z; }
            }
            if (pl->a4 >= 0) {
                quat_t p4 = q_mul(q_mul(u3, u12i), u4);
                int k = 3 * pl->a4;
                g1[k+0] -= inv_np * p4.x; g1[k+1] -= inv_np * p4.y; g1[k+2] -= inv_np * p4.z;
                if (rw > 0.0) { g2[k+0] -= rw * p4.x; g2[k+1] -= rw * p4.y; g2[k+2] -= rw * p4.z; }
            }
        }
    }
    double gplq2 = 0.0, grad2 = 0.0;
    for (int i = 0; i < 3 * na; i++) {
        gplq2 += g1[i] * g1[i];
        grad2 += g2[i] * g2[i];
    }

    /* 6 central 2x2 Wilson loops: exact gradient on active links */
    memset(g1, 0, (size_t)(3 * na) * sizeof(double));
    double w2_sum = 0.0;
    double inv6 = 1.0 / 6.0;
    for (int l = 0; l < 6; l++) {
        quat_t pref[9];
        pref[0].w = 1.0; pref[0].x = pref[0].y = pref[0].z = 0.0;
        for (int k = 0; k < 8; k++) {
            quat_t uk = U[P->loop2_links[l][k]];
            if (P->loop2_signs[l][k] < 0) uk = q_conj(uk);
            pref[k + 1] = q_mul(pref[k], uk);
        }
        quat_t loop_val = pref[8];
        w2_sum += loop_val.w;
        /* Suffixes: suff[k] = u_{k+1} ... u_7 */
        quat_t suff[9];
        suff[8].w = 1.0; suff[8].x = suff[8].y = suff[8].z = 0.0;
        for (int k = 7; k >= 0; k--) {
            quat_t uk = U[P->loop2_links[l][k]];
            if (P->loop2_signs[l][k] < 0) uk = q_conj(uk);
            suff[k] = q_mul(uk, suff[k + 1]);
        }
        for (int k = 0; k < 8; k++) {
            int e = P->loop2_links[l][k];
            int a = P->link_to_act[e];
            if (a < 0) continue;
            /* If sign == +1: chi(pref[k] * U_e * suff[k+1]) = chi((suff[k+1]*pref[k]) * U_e)
             * If sign == -1: chi(pref[k] * U_e^-1 * suff[k+1]) = chi((pref[k]^-1 * suff[k+1]^-1) * U_e) */
            quat_t W_e;
            if (P->loop2_signs[l][k] > 0) {
                W_e = q_mul(suff[k + 1], pref[k]);
            } else {
                W_e = q_mul(q_conj(pref[k]), q_conj(suff[k + 1]));
            }
            quat_t prod = q_mul(W_e, U[e]);
            g1[3 * a + 0] -= inv6 * prod.x;
            g1[3 * a + 1] -= inv6 * prod.y;
            g1[3 * a + 2] -= inv6 * prod.z;
        }
    }
    double gw2 = 0.0;
    for (int i = 0; i < 3 * na; i++) gw2 += g1[i] * g1[i];

    /* 4 diameter Wilson lines strictly inside B_R: M_mu = u_0 ... u_{K-1}
     * Exact identity: sum_{a=1}^3 (E_{u_k, a} M_{mu, b})^2 = 1 - M_{mu, b}^2 for each link u_k in chord! */
    double diam_g2_sum = 0.0;
    for (int mu = 0; mu < 4; mu++) {
        quat_t M = {1.0, 0.0, 0.0, 0.0};
        int n_in = 0;
        for (int k = 0; k < P->diam_len; k++) {
            int e = P->diam_links[mu][k];
            M = q_mul(M, U[e]);
            if (P->link_to_act[e] >= 0) n_in++;
        }
        obs[3 + 3 * mu + 0] = M.x;
        obs[3 + 3 * mu + 1] = M.y;
        obs[3 + 3 * mu + 2] = M.z;
        /* Sum of |nabla M_{mu, b}|^2 over b in {x,y,z} = n_in * ((1-Mx^2) + (1-My^2) + (1-Mz^2)) = n_in * (2 + Mw^2) */
        diam_g2_sum += (double)n_in * (2.0 + M.w * M.w);
    }

    obs[0] = sum_plq * inv_np;
    obs[1] = sum_rad;
    obs[2] = w2_sum * inv6;
    gn2[0] = gplq2;
    gn2[1] = grad2;
    gn2[2] = gw2;
    gn2[3] = diam_g2_sum / 12.0;
}

static void u1_ball_measure(
    const patch_t *P, const double *U,
    double *g1, double *g2, double *obs, double *gn2
) {
    int na = P->n_act;
    memset(g1, 0, (size_t)na * sizeof(double));
    memset(g2, 0, (size_t)na * sizeof(double));
    double inv_np = 1.0 / (double)P->n_plaq;
    double inv_rw = (P->rad_w_sum > 1e-12) ? (1.0 / P->rad_w_sum) : 0.0;
    double sum_plq = 0.0, sum_rad = 0.0;

    for (int ip = 0; ip < P->n_plaq; ip++) {
        const plaq_rec_t *pl = &P->plaqs[ip];
        double tp = U[pl->e1] + U[pl->e2] - U[pl->e3] - U[pl->e4];
        double ct = cos(tp), st = sin(tp);
        sum_plq += ct;
        double rw = pl->rad_w * inv_rw;
        if (rw > 0.0) sum_rad += rw * ct;
        double d1 = inv_np * st, d2 = rw * st;
        if (pl->a1 >= 0) { g1[pl->a1] -= d1; g2[pl->a1] -= d2; }
        if (pl->a2 >= 0) { g1[pl->a2] -= d1; g2[pl->a2] -= d2; }
        if (pl->a3 >= 0) { g1[pl->a3] += d1; g2[pl->a3] += d2; }
        if (pl->a4 >= 0) { g1[pl->a4] += d1; g2[pl->a4] += d2; }
    }
    double gplq2 = 0.0, grad2 = 0.0;
    for (int i = 0; i < na; i++) { gplq2 += g1[i]*g1[i]; grad2 += g2[i]*g2[i]; }

    memset(g1, 0, (size_t)na * sizeof(double));
    double w2_sum = 0.0, inv6 = 1.0 / 6.0;
    for (int l = 0; l < 6; l++) {
        double ang = 0.0;
        for (int k = 0; k < 8; k++) ang += (double)P->loop2_signs[l][k] * U[P->loop2_links[l][k]];
        w2_sum += cos(ang);
        double ds = inv6 * sin(ang);
        for (int k = 0; k < 8; k++) {
            int a = P->link_to_act[P->loop2_links[l][k]];
            if (a >= 0) g1[a] -= (double)P->loop2_signs[l][k] * ds;
        }
    }
    double gw2 = 0.0;
    for (int i = 0; i < na; i++) gw2 += g1[i]*g1[i];

    double diam_g2_sum = 0.0;
    for (int i = 3; i < 15; i++) obs[i] = 0.0;
    for (int mu = 0; mu < 4; mu++) {
        double ang = 0.0;
        int n_in = 0;
        for (int k = 0; k < P->diam_len; k++) {
            int e = P->diam_links[mu][k];
            ang += U[e];
            if (P->link_to_act[e] >= 0) n_in++;
        }
        obs[3 + mu] = sin(ang);
        double c = cos(ang);
        diam_g2_sum += (double)n_in * (c * c);
    }

    obs[0] = sum_plq * inv_np;
    obs[1] = sum_rad;
    obs[2] = w2_sum * inv6;
    gn2[0] = gplq2;
    gn2[1] = grad2;
    gn2[2] = gw2;
    gn2[3] = diam_g2_sum / 4.0;
}

static void o2_ball_measure(
    const patch_t *P, const o2_t *U,
    double *g1, double *g2, double *obs, double *gn2,
    double *alice_frac_out
) {
    int na = P->n_act;
    memset(g1, 0, (size_t)na * sizeof(double));
    memset(g2, 0, (size_t)na * sizeof(double));
    double inv_np = 1.0 / (double)P->n_plaq;
    double inv_rw = (P->rad_w_sum > 1e-12) ? (1.0 / P->rad_w_sum) : 0.0;
    double sum_plq = 0.0, sum_rad = 0.0;
    int alice_cnt = 0;

    for (int ip = 0; ip < P->n_plaq; ip++) {
        const plaq_rec_t *pl = &P->plaqs[ip];
        o2_t u1 = U[pl->e1], u2 = U[pl->e2], u3 = U[pl->e3], u4 = U[pl->e4];
        if ((u1.s ^ u2.s ^ u3.s ^ u4.s) != 0) { alice_cnt++; continue; }
        o2_t u12 = o2_mul(u1, u2);
        o2_t u34i = o2_mul(o2_inv(u3), o2_inv(u4));
        o2_t up = o2_mul(u12, u34i);
        double ct = cos(up.th);
        sum_plq += ct;
        double rw = pl->rad_w * inv_rw;
        if (rw > 0.0) sum_rad += rw * ct;
        if (pl->a1 >= 0) {
            double s1 = sin(o2_mul(o2_mul(u2, u34i), u1).th);
            g1[pl->a1] -= inv_np * s1;
            if (rw > 0.0) g2[pl->a1] -= rw * s1;
        }
        if (pl->a2 >= 0) {
            double s2 = sin(o2_mul(o2_mul(u34i, u1), u2).th);
            g1[pl->a2] -= inv_np * s2;
            if (rw > 0.0) g2[pl->a2] -= rw * s2;
        }
        if (pl->a3 >= 0 || pl->a4 >= 0) {
            o2_t u12i = o2_inv(u12);
            if (pl->a3 >= 0) {
                double s3 = sin(o2_mul(o2_mul(u12i, u4), u3).th);
                g1[pl->a3] -= inv_np * s3;
                if (rw > 0.0) g2[pl->a3] -= rw * s3;
            }
            if (pl->a4 >= 0) {
                double s4 = sin(o2_mul(o2_mul(u3, u12i), u4).th);
                g1[pl->a4] -= inv_np * s4;
                if (rw > 0.0) g2[pl->a4] -= rw * s4;
            }
        }
    }
    double gplq2 = 0.0, grad2 = 0.0;
    for (int i = 0; i < na; i++) { gplq2 += g1[i]*g1[i]; grad2 += g2[i]*g2[i]; }

    memset(g1, 0, (size_t)na * sizeof(double));
    double w2_sum = 0.0, inv6 = 1.0 / 6.0;
    for (int l = 0; l < 6; l++) {
        o2_t pref[9], suff[9];
        pref[0].s = 0; pref[0].th = 0.0;
        for (int k = 0; k < 8; k++) {
            o2_t uk = U[P->loop2_links[l][k]];
            if (P->loop2_signs[l][k] < 0) uk = o2_inv(uk);
            pref[k + 1] = o2_mul(pref[k], uk);
        }
        if (pref[8].s != 0) continue;
        w2_sum += cos(pref[8].th);
        suff[8].s = 0; suff[8].th = 0.0;
        for (int k = 7; k >= 0; k--) {
            o2_t uk = U[P->loop2_links[l][k]];
            if (P->loop2_signs[l][k] < 0) uk = o2_inv(uk);
            suff[k] = o2_mul(uk, suff[k + 1]);
        }
        for (int k = 0; k < 8; k++) {
            int e = P->loop2_links[l][k];
            int a = P->link_to_act[e];
            if (a < 0) continue;
            o2_t W_e = (P->loop2_signs[l][k] > 0)
                ? o2_mul(suff[k + 1], pref[k])
                : o2_mul(o2_inv(pref[k]), o2_inv(suff[k + 1]));
            g1[a] -= inv6 * sin(o2_mul(W_e, U[e]).th);
        }
    }
    double gw2 = 0.0;
    for (int i = 0; i < na; i++) gw2 += g1[i]*g1[i];

    double diam_g2_sum = 0.0;
    for (int i = 3; i < 15; i++) obs[i] = 0.0;
    for (int mu = 0; mu < 4; mu++) {
        o2_t prod = {0, 0.0};
        int n_in = 0;
        for (int k = 0; k < P->diam_len; k++) {
            int e = P->diam_links[mu][k];
            prod = o2_mul(prod, U[e]);
            if (P->link_to_act[e] >= 0) n_in++;
        }
        if (prod.s == 0) {
            obs[3 + mu] = sin(prod.th);
            double c = cos(prod.th);
            /* Every active link along chord shifts prod.th by +-1 -> (d/dth sin)^2 = cos^2 */
            diam_g2_sum += (double)n_in * (c * c);
        }
    }

    obs[0] = sum_plq * inv_np;
    obs[1] = sum_rad;
    obs[2] = w2_sum * inv6;
    gn2[0] = gplq2;
    gn2[1] = grad2;
    gn2[2] = gw2;
    gn2[3] = diam_g2_sum / 4.0;
    *alice_frac_out = (double)alice_cnt / (double)P->n_plaq;
}

/* ---------- Exact Patch MALA Steps ---------- */
static int su2_patch_mala_step(
    const patch_t *P, quat_t *U, quat_t *U_save,
    double *F_cur, double *g_cur, double *g_prop, double *v_buf,
    double b, double h, rng_t *rng
) {
    int na = P->n_act;
    double sq2h = sqrt(2.0 * h);
    int out_ball = 0;
    for (int a = 0; a < na; a++) {
        int e = P->act_links[a];
        U_save[a] = U[e];
        double vx = h * g_cur[3*a+0] + sq2h * rng_normal(rng);
        double vy = h * g_cur[3*a+1] + sq2h * rng_normal(rng);
        double vz = h * g_cur[3*a+2] + sq2h * rng_normal(rng);
        if (vx*vx + vy*vy + vz*vz >= M_PI * M_PI) out_ball = 1;
        v_buf[3*a+0] = vx; v_buf[3*a+1] = vy; v_buf[3*a+2] = vz;
        U[e] = q_norm(q_mul(U_save[a], q_exp_s3(vx, vy, vz)));
    }
    if (out_ball) {
        for (int a = 0; a < na; a++) U[P->act_links[a]] = U_save[a];
        return 0;
    }
    double F_new = su2_patch_F_and_grad(P, U, b, g_prop);
    double dot_vg = 0.0, dg2 = 0.0;
    for (int i = 0; i < 3 * na; i++) {
        double g0 = g_cur[i], g1 = g_prop[i];
        dot_vg += v_buf[i] * (g0 + g1);
        dg2 += g1 * g1 - g0 * g0;
    }
    double la = (F_new - *F_cur) - 0.5 * dot_vg - 0.25 * h * dg2;
    if (la >= 0.0 || log(rng_uniform(rng) + 1e-300) < la) {
        memcpy(g_cur, g_prop, (size_t)(3 * na) * sizeof(double));
        *F_cur = F_new;
        return 1;
    }
    for (int a = 0; a < na; a++) U[P->act_links[a]] = U_save[a];
    return 0;
}

static int u1_patch_mala_step(
    const patch_t *P, double *U, double *U_save,
    double *F_cur, double *g_cur, double *g_prop, double *v_buf,
    double b, double h, rng_t *rng
) {
    int na = P->n_act;
    double sq2h = sqrt(2.0 * h);
    int out_ball = 0;
    for (int a = 0; a < na; a++) {
        int e = P->act_links[a];
        U_save[a] = U[e];
        double v = h * g_cur[a] + sq2h * rng_normal(rng);
        if (fabs(v) >= M_PI) out_ball = 1;
        v_buf[a] = v;
        U[e] = wrap_pi(U_save[a] + v);
    }
    if (out_ball) {
        for (int a = 0; a < na; a++) U[P->act_links[a]] = U_save[a];
        return 0;
    }
    double F_new = u1_patch_F_and_grad(P, U, b, g_prop);
    double dot_vg = 0.0, dg2 = 0.0;
    for (int a = 0; a < na; a++) {
        double g0 = g_cur[a], g1 = g_prop[a];
        dot_vg += v_buf[a] * (g0 + g1);
        dg2 += g1 * g1 - g0 * g0;
    }
    double la = (F_new - *F_cur) - 0.5 * dot_vg - 0.25 * h * dg2;
    if (la >= 0.0 || log(rng_uniform(rng) + 1e-300) < la) {
        memcpy(g_cur, g_prop, (size_t)na * sizeof(double));
        *F_cur = F_new;
        return 1;
    }
    for (int a = 0; a < na; a++) U[P->act_links[a]] = U_save[a];
    return 0;
}

static int o2_patch_mala_step(
    const patch_t *P, o2_t *U, o2_t *U_save,
    double *F_cur, double *g_cur, double *g_prop, double *v_buf,
    double b, double h, rng_t *rng
) {
    int na = P->n_act;
    double sq2h = sqrt(2.0 * h);
    int out_ball = 0;
    for (int a = 0; a < na; a++) {
        int e = P->act_links[a];
        U_save[a] = U[e];
        double v = h * g_cur[a] + sq2h * rng_normal(rng);
        if (fabs(v) >= M_PI) out_ball = 1;
        v_buf[a] = v;
        U[e].s = U_save[a].s;
        U[e].th = wrap_pi(U_save[a].th + v);
    }
    if (out_ball) {
        for (int a = 0; a < na; a++) U[P->act_links[a]] = U_save[a];
        return 0;
    }
    double F_new = o2_patch_F_and_grad(P, U, b, g_prop);
    double dot_vg = 0.0, dg2 = 0.0;
    for (int a = 0; a < na; a++) {
        double g0 = g_cur[a], g1 = g_prop[a];
        dot_vg += v_buf[a] * (g0 + g1);
        dg2 += g1 * g1 - g0 * g0;
    }
    double la = (F_new - *F_cur) - 0.5 * dot_vg - 0.25 * h * dg2;
    if (la >= 0.0 || log(rng_uniform(rng) + 1e-300) < la) {
        memcpy(g_cur, g_prop, (size_t)na * sizeof(double));
        *F_cur = F_new;
        return 1;
    }
    for (int a = 0; a < na; a++) U[P->act_links[a]] = U_save[a];
    return 0;
}

/* ---------- Host Torus Local Metropolis Thermalizer (To Generate Typical Exteriors!) ---------- */
static double su2_host_link_F(const host_t *H, const quat_t *U, int s, int mu, double b, quat_t cand) {
    double acc = 0.0;
    int sp_mu = H->nbr_p[mu][s];
    for (int nu = 0; nu < 4; nu++) {
        if (nu == mu) continue;
        int sp_nu = H->nbr_p[nu][s];
        quat_t stf = q_mul(q_mul(U[4*sp_mu+nu], q_conj(U[4*sp_nu+mu])), q_conj(U[4*s+nu]));
        acc += b * q_mul(cand, stf).w;
        int sm_nu = H->nbr_m[nu][s];
        int sm_nu_pmu = H->nbr_p[mu][sm_nu];
        quat_t stb = q_mul(q_mul(q_conj(U[4*sm_nu_pmu+nu]), q_conj(U[4*sm_nu+mu])), U[4*sm_nu+nu]);
        acc += b * q_mul(cand, stb).w;
    }
    return acc;
}

static double u1_host_link_F(const host_t *H, const double *U, int s, int mu, double b, double cand) {
    double acc = 0.0;
    int sp_mu = H->nbr_p[mu][s];
    for (int nu = 0; nu < 4; nu++) {
        if (nu == mu) continue;
        int sp_nu = H->nbr_p[nu][s];
        acc += b * cos(cand + U[4*sp_mu+nu] - U[4*sp_nu+mu] - U[4*s+nu]);
        int sm_nu = H->nbr_m[nu][s];
        int sm_nu_pmu = H->nbr_p[mu][sm_nu];
        acc += b * cos(U[4*sm_nu+mu] + U[4*sm_nu_pmu+nu] - cand - U[4*sm_nu+nu]);
    }
    return acc;
}

static double o2_host_link_F(const host_t *H, const o2_t *U, int s, int mu, double b, o2_t cand) {
    double acc = 0.0;
    int sp_mu = H->nbr_p[mu][s];
    for (int nu = 0; nu < 4; nu++) {
        if (nu == mu) continue;
        int sp_nu = H->nbr_p[nu][s];
        o2_t u2 = U[4*sp_mu+nu], u3 = U[4*sp_nu+mu], u4 = U[4*s+nu];
        if ((cand.s ^ u2.s ^ u3.s ^ u4.s) == 0)
            acc += b * cos(o2_mul(o2_mul(cand, u2), o2_mul(o2_inv(u3), o2_inv(u4))).th);
        int sm_nu = H->nbr_m[nu][s];
        int sm_nu_pmu = H->nbr_p[mu][sm_nu];
        o2_t b1 = U[4*sm_nu+mu], b2 = U[4*sm_nu_pmu+nu], b4 = U[4*sm_nu+nu];
        if ((b1.s ^ b2.s ^ cand.s ^ b4.s) == 0)
            acc += b * cos(o2_mul(o2_mul(b1, b2), o2_mul(o2_inv(cand), o2_inv(b4))).th);
    }
    return acc;
}

/* Warm up ONLY active links inside patch P (holding exterior frozen!) */
static void patch_metro_warmup(
    int grp, const host_t *H, const patch_t *P, void *U_void, double b, int n_sweeps, rng_t *rng
) {
    double eps = ((grp == 0) ? 1.2 : 1.5) / sqrt(1.0 + b);
    for (int sw = 0; sw < n_sweeps; sw++) {
        for (int a = 0; a < P->n_act; a++) {
            int e = P->act_links[a];
            int s = e / 4, mu = e % 4;
            if (grp == 0) {
                quat_t *U = (quat_t *)U_void;
                quat_t u0 = U[e];
                double f0 = su2_host_link_F(H, U, s, mu, b, u0);
                for (int hit = 0; hit < 3; hit++) {
                    quat_t u1 = q_norm(q_mul(u0, q_exp_s3(eps*rng_normal(rng), eps*rng_normal(rng), eps*rng_normal(rng))));
                    double f1 = su2_host_link_F(H, U, s, mu, b, u1);
                    if (f1 >= f0 || log(rng_uniform(rng) + 1e-300) < f1 - f0) { u0 = u1; f0 = f1; }
                }
                U[e] = u0;
            } else if (grp == 1) {
                double *U = (double *)U_void;
                double u0 = U[e];
                double f0 = u1_host_link_F(H, U, s, mu, b, u0);
                for (int hit = 0; hit < 3; hit++) {
                    double u1 = wrap_pi(u0 + eps * rng_normal(rng));
                    double f1 = u1_host_link_F(H, U, s, mu, b, u1);
                    if (f1 >= f0 || log(rng_uniform(rng) + 1e-300) < f1 - f0) { u0 = u1; f0 = f1; }
                }
                U[e] = u0;
            } else {
                o2_t *U = (o2_t *)U_void;
                o2_t u0 = U[e];
                double f0 = o2_host_link_F(H, U, s, mu, b, u0);
                for (int hit = 0; hit < 2; hit++) {
                    o2_t u1 = { u0.s, wrap_pi(u0.th + eps * rng_normal(rng)) };
                    double f1 = o2_host_link_F(H, U, s, mu, b, u1);
                    if (f1 >= f0 || log(rng_uniform(rng) + 1e-300) < f1 - f0) { u0 = u1; f0 = f1; }
                }
                /* Also propose discrete Z2 flip on interior links during warmup */
                o2_t uf = { u0.s ^ 1, wrap_pi(2.0 * M_PI * rng_uniform(rng) - M_PI) };
                double ff = o2_host_link_F(H, U, s, mu, b, uf);
                if (ff >= f0 || log(rng_uniform(rng) + 1e-300) < ff - f0) { u0 = uf; f0 = ff; }
                U[e] = u0;
            }
        }
    }
}

/* Initialize full host configuration according to ext_mode:
 *   ext_mode = 0: Flat I everywhere
 *   ext_mode = 1: Thermalized host torus (n_host_sweeps local Metropolis from ordered start)
 *   ext_mode = 2: Route E Wave 52 central frustrated background U_{(x, x+e1)} = (-1)^{x2} I
 *   ext_mode = 3: TRUE O(2) Alice-domain frustrated shell: s_e = x2 % 2 on e1-links (for O(2) KT-2 trap)
 */
static void init_host_config(
    int grp, const host_t *H, int ext_mode, double b, int n_host_sweeps, rng_t *rng, void *U_void
) {
    int L = H->L, E = H->Nlinks;
    if (grp == 0) {
        quat_t *U = (quat_t *)U_void;
        for (int e = 0; e < E; e++) { U[e].w = 1.0; U[e].x = U[e].y = U[e].z = 0.0; }
        if (ext_mode == 2) {
            for (int t = 0; t < L; t++)
                for (int x = 0; x < L; x++)
                    for (int y = 0; y < L; y++)
                        for (int z = 0; z < L; z++)
                            if (y & 1) U[4 * site_idx(L, t, x, y, z) + 1].w = -1.0;
        } else if (ext_mode == 1) {
            double eps = 1.2 / sqrt(1.0 + b);
            for (int sw = 0; sw < n_host_sweeps; sw++) {
                for (int s = 0; s < H->Nsites; s++) {
                    for (int mu = 0; mu < 4; mu++) {
                        int e = 4 * s + mu;
                        quat_t u0 = U[e];
                        double f0 = su2_host_link_F(H, U, s, mu, b, u0);
                        for (int hit = 0; hit < 2; hit++) {
                            quat_t u1 = q_norm(q_mul(u0, q_exp_s3(eps*rng_normal(rng), eps*rng_normal(rng), eps*rng_normal(rng))));
                            double f1 = su2_host_link_F(H, U, s, mu, b, u1);
                            if (f1 >= f0 || log(rng_uniform(rng) + 1e-300) < f1 - f0) { u0 = u1; f0 = f1; }
                        }
                        U[e] = u0;
                    }
                }
            }
        }
    } else if (grp == 1) {
        double *U = (double *)U_void;
        memset(U, 0, (size_t)E * sizeof(double));
        if (ext_mode == 2) {
            for (int t = 0; t < L; t++)
                for (int x = 0; x < L; x++)
                    for (int y = 0; y < L; y++)
                        for (int z = 0; z < L; z++)
                            if (y & 1) U[4 * site_idx(L, t, x, y, z) + 1] = M_PI;
        } else if (ext_mode == 1) {
            double eps = 1.5 / sqrt(1.0 + b);
            for (int sw = 0; sw < n_host_sweeps; sw++) {
                for (int s = 0; s < H->Nsites; s++) {
                    for (int mu = 0; mu < 4; mu++) {
                        int e = 4 * s + mu;
                        double u0 = U[e];
                        double f0 = u1_host_link_F(H, U, s, mu, b, u0);
                        for (int hit = 0; hit < 2; hit++) {
                            double u1 = wrap_pi(u0 + eps * rng_normal(rng));
                            double f1 = u1_host_link_F(H, U, s, mu, b, u1);
                            if (f1 >= f0 || log(rng_uniform(rng) + 1e-300) < f1 - f0) { u0 = u1; f0 = f1; }
                        }
                        U[e] = u0;
                    }
                }
            }
        }
    } else {
        o2_t *U = (o2_t *)U_void;
        for (int e = 0; e < E; e++) { U[e].s = 0; U[e].th = 0.0; }
        if (ext_mode == 2) {
            for (int t = 0; t < L; t++)
                for (int x = 0; x < L; x++)
                    for (int y = 0; y < L; y++)
                        for (int z = 0; z < L; z++)
                            if (y & 1) U[4 * site_idx(L, t, x, y, z) + 1].th = M_PI;
        } else if (ext_mode == 3) {
            for (int t = 0; t < L; t++)
                for (int x = 0; x < L; x++)
                    for (int y = 0; y < L; y++)
                        for (int z = 0; z < L; z++)
                            if (y & 1) U[4 * site_idx(L, t, x, y, z) + 1].s = 1;
        } else if (ext_mode == 1) {
            double eps = 1.5 / sqrt(1.0 + b);
            for (int sw = 0; sw < n_host_sweeps; sw++) {
                for (int s = 0; s < H->Nsites; s++) {
                    for (int mu = 0; mu < 4; mu++) {
                        int e = 4 * s + mu;
                        o2_t u0 = U[e];
                        double f0 = o2_host_link_F(H, U, s, mu, b, u0);
                        for (int hit = 0; hit < 2; hit++) {
                            o2_t u1 = { u0.s, wrap_pi(u0.th + eps * rng_normal(rng)) };
                            double f1 = o2_host_link_F(H, U, s, mu, b, u1);
                            if (f1 >= f0 || log(rng_uniform(rng) + 1e-300) < f1 - f0) { u0 = u1; f0 = f1; }
                        }
                        o2_t uf = { u0.s ^ 1, wrap_pi(2.0 * M_PI * rng_uniform(rng) - M_PI) };
                        double ff = o2_host_link_F(H, U, s, mu, b, uf);
                        if (ff >= f0 || log(rng_uniform(rng) + 1e-300) < ff - f0) { u0 = uf; f0 = ff; }
                        U[e] = u0;
                    }
                }
            }
        }
    }
}

/* Measure shell plaquette diagnostics on shell patch Sh:
 *   out[0] = mean chi over all shell-incident plaquettes
 *   out[1] = mean chi over (1,2)-plane shell-incident plaquettes (which start at -1.000 on U_frust!)
 *   out[2] = alice_frac on shell-incident plaquettes (O(2) only) */
static void measure_shell_plaqs(int grp, const patch_t *Sh, const void *U_void, double *out) {
    double sum_all = 0.0, sum_12 = 0.0;
    int n_all = Sh->n_plaq, n_12 = 0, alice = 0;
    for (int ip = 0; ip < n_all; ip++) {
        const plaq_rec_t *pl = &Sh->plaqs[ip];
        double w = 0.0;
        if (grp == 0) {
            const quat_t *U = (const quat_t *)U_void;
            w = q_mul(q_mul(U[pl->e1], U[pl->e2]), q_mul(q_conj(U[pl->e3]), q_conj(U[pl->e4]))).w;
        } else if (grp == 1) {
            const double *U = (const double *)U_void;
            w = cos(U[pl->e1] + U[pl->e2] - U[pl->e3] - U[pl->e4]);
        } else {
            const o2_t *U = (const o2_t *)U_void;
            o2_t u1 = U[pl->e1], u2 = U[pl->e2], u3 = U[pl->e3], u4 = U[pl->e4];
            if ((u1.s ^ u2.s ^ u3.s ^ u4.s) != 0) { alice++; w = 0.0; }
            else w = cos(o2_mul(o2_mul(u1, u2), o2_mul(o2_inv(u3), o2_inv(u4))).th);
        }
        sum_all += w;
        if (pl->mu == 1 && pl->nu == 2) { sum_12 += w; n_12++; }
    }
    out[0] = (n_all > 0) ? (sum_all / (double)n_all) : 0.0;
    out[1] = (n_12 > 0) ? (sum_12 / (double)n_12) : 0.0;
    out[2] = (n_all > 0) ? ((double)alice / (double)n_all) : 0.0;
}

/* ---------- Exported Self-Test ST1A: Exact Ball Gradient FD Check ---------- */
void self_test_ball_gradients(int L_host, double R, double b, uint64_t seed, double *errs_out) {
    host_t H; host_init(&H, L_host);
    patch_t P; patch_init_subset(&H, R, 0, &P);
    int E = H.Nlinks, na = P.n_act;
    rng_t rng; rng_seed(&rng, seed);
    double eps = 1e-6;

    /* 1. SU(2) */
    {
        quat_t *U = (quat_t *)malloc((size_t)E * sizeof(quat_t));
        double *g = (double *)malloc((size_t)(3 * na) * sizeof(double));
        double *g1 = (double *)malloc((size_t)(3 * na) * sizeof(double));
        double *g2 = (double *)malloc((size_t)(3 * na) * sizeof(double));
        for (int e = 0; e < E; e++) {
            quat_t q = { rng_normal(&rng), rng_normal(&rng), rng_normal(&rng), rng_normal(&rng) };
            U[e] = q_norm(q);
        }
        (void)su2_patch_F_and_grad(&P, U, b, g);
        double obs0[15], gn2[4];
        su2_ball_measure(&P, U, g1, g2, obs0, gn2);
        double max_f = 0.0, fd_gn2[4] = {0.0, 0.0, 0.0, 0.0};
        for (int a = 0; a < na; a++) {
            int e = P.act_links[a];
            quat_t u0 = U[e];
            for (int c = 0; c < 3; c++) {
                double vx = (c == 0) ? eps : 0.0, vy = (c == 1) ? eps : 0.0, vz = (c == 2) ? eps : 0.0;
                double op[15], om[15], tmp[4];
                U[e] = q_norm(q_mul(u0, q_exp_s3(vx, vy, vz)));
                double fp = su2_patch_F_and_grad(&P, U, b, g1);
                su2_ball_measure(&P, U, g1, g2, op, tmp);
                U[e] = q_norm(q_mul(u0, q_exp_s3(-vx, -vy, -vz)));
                double fm = su2_patch_F_and_grad(&P, U, b, g1);
                su2_ball_measure(&P, U, g1, g2, om, tmp);
                U[e] = u0;
                double err = fabs((fp - fm) / (2.0 * eps) - g[3 * a + c]);
                if (err > max_f) max_f = err;
                for (int k = 0; k < 3; k++) {
                    double d = (op[k] - om[k]) / (2.0 * eps);
                    fd_gn2[k] += d * d;
                }
                for (int j = 0; j < 12; j++) {
                    double d = (op[3 + j] - om[3 + j]) / (2.0 * eps);
                    fd_gn2[3] += (d * d) / 12.0;
                }
            }
        }
        errs_out[0] = max_f;
        for (int k = 0; k < 4; k++)
            errs_out[1 + k] = fabs(gn2[k] - fd_gn2[k]) / (fabs(fd_gn2[k]) + 1e-12);
        free(U); free(g); free(g1); free(g2);
    }

    /* 2. U(1) */
    {
        double *U = (double *)malloc((size_t)E * sizeof(double));
        double *g = (double *)malloc((size_t)na * sizeof(double));
        double *g1 = (double *)malloc((size_t)na * sizeof(double));
        double *g2 = (double *)malloc((size_t)na * sizeof(double));
        for (int e = 0; e < E; e++) U[e] = wrap_pi(2.0 * M_PI * rng_uniform(&rng) - M_PI);
        (void)u1_patch_F_and_grad(&P, U, b, g);
        double obs0[15], gn2[4];
        u1_ball_measure(&P, U, g1, g2, obs0, gn2);
        double max_f = 0.0, fd_gn2[4] = {0.0, 0.0, 0.0, 0.0};
        for (int a = 0; a < na; a++) {
            int e = P.act_links[a];
            double u0 = U[e], op[15], om[15], tmp[4];
            U[e] = u0 + eps; double fp = u1_patch_F_and_grad(&P, U, b, g1); u1_ball_measure(&P, U, g1, g2, op, tmp);
            U[e] = u0 - eps; double fm = u1_patch_F_and_grad(&P, U, b, g1); u1_ball_measure(&P, U, g1, g2, om, tmp);
            U[e] = u0;
            double err = fabs((fp - fm) / (2.0 * eps) - g[a]);
            if (err > max_f) max_f = err;
            for (int k = 0; k < 3; k++) { double d = (op[k] - om[k]) / (2.0 * eps); fd_gn2[k] += d * d; }
            for (int j = 0; j < 4; j++) { double d = (op[3 + j] - om[3 + j]) / (2.0 * eps); fd_gn2[3] += (d * d) / 4.0; }
        }
        errs_out[5] = max_f;
        double mo = 0.0;
        for (int k = 0; k < 4; k++) {
            double re = fabs(gn2[k] - fd_gn2[k]) / (fabs(fd_gn2[k]) + 1e-12);
            if (re > mo) mo = re;
        }
        errs_out[6] = mo;
        free(U); free(g); free(g1); free(g2);
    }

    /* 3. TRUE O(2) mixed random s_e */
    {
        o2_t *U = (o2_t *)malloc((size_t)E * sizeof(o2_t));
        double *g = (double *)malloc((size_t)na * sizeof(double));
        double *g1 = (double *)malloc((size_t)na * sizeof(double));
        double *g2 = (double *)malloc((size_t)na * sizeof(double));
        for (int e = 0; e < E; e++) {
            U[e].s = (rng_uniform(&rng) < 0.30) ? 1 : 0;
            U[e].th = wrap_pi(2.0 * M_PI * rng_uniform(&rng) - M_PI);
        }
        (void)o2_patch_F_and_grad(&P, U, b, g);
        double obs0[15], gn2[4], af = 0.0;
        o2_ball_measure(&P, U, g1, g2, obs0, gn2, &af);
        double max_f = 0.0, fd_gn2[4] = {0.0, 0.0, 0.0, 0.0};
        for (int a = 0; a < na; a++) {
            int e = P.act_links[a];
            double u0 = U[e].th, op[15], om[15], tmp[4], af2;
            U[e].th = wrap_pi(u0 + eps); double fp = o2_patch_F_and_grad(&P, U, b, g1); o2_ball_measure(&P, U, g1, g2, op, tmp, &af2);
            U[e].th = wrap_pi(u0 - eps); double fm = o2_patch_F_and_grad(&P, U, b, g1); o2_ball_measure(&P, U, g1, g2, om, tmp, &af2);
            U[e].th = u0;
            double err = fabs((fp - fm) / (2.0 * eps) - g[a]);
            if (err > max_f) max_f = err;
            for (int k = 0; k < 3; k++) { double d = (op[k] - om[k]) / (2.0 * eps); fd_gn2[k] += d * d; }
            for (int j = 0; j < 4; j++) { double d = (op[3 + j] - om[3 + j]) / (2.0 * eps); fd_gn2[3] += (d * d) / 4.0; }
        }
        errs_out[7] = max_f;
        double mo = 0.0;
        for (int k = 0; k < 4; k++) {
            double re = fabs(gn2[k] - fd_gn2[k]) / (fabs(fd_gn2[k]) + 1e-12);
            if (re > mo) mo = re;
        }
        errs_out[8] = mo;
        free(U); free(g); free(g1); free(g2);
    }

    patch_free(&P);
    host_free(&H);
}

/* ---------- Exported Calibrator for Patch Step Size h (acc >= 0.988) ---------- */
double calibrate_ball_h(
    int grp, int L_host, double R, int is_shell, int ext_mode, double b,
    double h_init, uint64_t seed, double *acc_out
) {
    host_t H; host_init(&H, L_host);
    patch_t P; patch_init_subset(&H, R, is_shell, &P);
    int E = H.Nlinks, na = P.n_act;
    rng_t rng; rng_seed(&rng, seed);
    double h = h_init, acc = 0.0;
    size_t elem_sz = (grp == 0) ? sizeof(quat_t) : ((grp == 1) ? sizeof(double) : sizeof(o2_t));
    int dim = (grp == 0) ? 3 : 1;

    void *U = malloc((size_t)E * elem_sz);
    void *Us = malloc((size_t)na * elem_sz);
    double *g = (double *)malloc((size_t)(dim * na) * sizeof(double));
    double *gp = (double *)malloc((size_t)(dim * na) * sizeof(double));
    double *v = (double *)malloc((size_t)(dim * na) * sizeof(double));

    init_host_config(grp, &H, ext_mode, b, (ext_mode == 1) ? 120 : 0, &rng, U);
    if (!is_shell) patch_metro_warmup(grp, &H, &P, U, b, 120, &rng);

    double F = (grp == 0) ? su2_patch_F_and_grad(&P, (quat_t *)U, b, g)
             : (grp == 1) ? u1_patch_F_and_grad(&P, (double *)U, b, g)
                          : o2_patch_F_and_grad(&P, (o2_t *)U, b, g);

    for (int tries = 0; tries < 8; tries++) {
        int nacc = 0, ntest = 400;
        for (int k = 0; k < ntest; k++) {
            if (grp == 0) nacc += su2_patch_mala_step(&P, (quat_t *)U, (quat_t *)Us, &F, g, gp, v, b, h, &rng);
            else if (grp == 1) nacc += u1_patch_mala_step(&P, (double *)U, (double *)Us, &F, g, gp, v, b, h, &rng);
            else nacc += o2_patch_mala_step(&P, (o2_t *)U, (o2_t *)Us, &F, g, gp, v, b, h, &rng);
        }
        acc = (double)nacc / (double)ntest;
        if (acc >= 0.988) break;
        h *= 0.65;
    }

    free(U); free(Us); free(g); free(gp); free(v);
    patch_free(&P); host_free(&H);
    *acc_out = acc;
    return h;
}

/* ---------- Exported Production Ball Chain Runner (With Optional #72 Section 5 Shell Healing!) ----------
 * If shell_T > 0.0:
 *   1. Initialize host in `ext_mode` (2 = central frustrated, 3 = O(2) Alice-domain frustrated).
 *   2. Evolve ONLY the thin shell [R, R+1] by exact reversible MALA for continuous time `shell_T`
 *      at step `h_shell`, holding BOTH interior B_R AND far exterior > R+1 strictly frozen!
 *   3. Record shell diagnostics (W_p^shell, W_12^shell, alice_shell, shell_acc) in stats_out[6..9].
 * Then (for BOTH Exp A with shell_T == 0 and Exp B with shell_T >= 0):
 *   4. Warm up interior B_R (holding exterior strictly frozen!) by n_metro_int local Metropolis sweeps
 *      followed by n_burn_mala interior MALA steps at step `h_ball`.
 *   5. Run n_samples * stride interior MALA steps, recording obs[15] at every sample and mean gn2[4].
 *
 * stats_out[10]:
 *   [0] ball_acc_rate
 *   [1..4] mean(gn2[0..3])
 *   [5] mean_ball_alice_frac
 *   [6] shell_W_all (after shell healing)
 *   [7] shell_W_12  (after shell healing)
 *   [8] shell_alice_frac (after shell healing)
 *   [9] shell_acc_rate (or 1.0 if shell_T == 0)
 */
void run_ball_mala_chain(
    int grp, int L_host, double R, int ext_mode, double b,
    double shell_T, double h_shell,
    double h_ball, int n_host_sweeps, int n_metro_int, int n_burn_mala,
    int n_samples, int stride, uint64_t seed,
    double *obs_series_out, double *stats_out
) {
    host_t H; host_init(&H, L_host);
    patch_t B; patch_init_subset(&H, R, 0, &B);
    patch_t Sh; patch_init_subset(&H, R, 1, &Sh);
    int E = H.Nlinks;
    rng_t rng; rng_seed(&rng, seed);

    size_t elem_sz = (grp == 0) ? sizeof(quat_t) : ((grp == 1) ? sizeof(double) : sizeof(o2_t));
    int dim = (grp == 0) ? 3 : 1;
    void *U = malloc((size_t)E * elem_sz);

    /* Step 1: Initialize exterior (and host) */
    init_host_config(grp, &H, ext_mode, b, n_host_sweeps, &rng, U);

    /* Step 2: Optional thin-shell [R, R+1] healing evolution P_{z, T} */
    double shell_acc = 1.0;
    if (shell_T > 0.0 && Sh.n_act > 0) {
        int n_sh_steps = (int)llround(shell_T / h_shell);
        if (n_sh_steps < 1) n_sh_steps = 1;
        double h_eff = shell_T / (double)n_sh_steps;
        int nsa = Sh.n_act;
        void *Us = malloc((size_t)nsa * elem_sz);
        double *gs = (double *)malloc((size_t)(dim * nsa) * sizeof(double));
        double *gsp = (double *)malloc((size_t)(dim * nsa) * sizeof(double));
        double *vs = (double *)malloc((size_t)(dim * nsa) * sizeof(double));
        double Fs = (grp == 0) ? su2_patch_F_and_grad(&Sh, (quat_t *)U, b, gs)
                  : (grp == 1) ? u1_patch_F_and_grad(&Sh, (double *)U, b, gs)
                               : o2_patch_F_and_grad(&Sh, (o2_t *)U, b, gs);
        long acc_s = 0;
        for (int k = 0; k < n_sh_steps; k++) {
            if (grp == 0) acc_s += su2_patch_mala_step(&Sh, (quat_t *)U, (quat_t *)Us, &Fs, gs, gsp, vs, b, h_eff, &rng);
            else if (grp == 1) acc_s += u1_patch_mala_step(&Sh, (double *)U, (double *)Us, &Fs, gs, gsp, vs, b, h_eff, &rng);
            else acc_s += o2_patch_mala_step(&Sh, (o2_t *)U, (o2_t *)Us, &Fs, gs, gsp, vs, b, h_eff, &rng);
        }
        shell_acc = (double)acc_s / (double)n_sh_steps;
        free(Us); free(gs); free(gsp); free(vs);
    }

    /* Record shell plaquette diagnostics BEFORE relaxing interior (actually shell links are frozen during interior run,
     * wait: shell-incident plaquettes include boundary plaquettes touching B_R, so measure shell diagnostics
     * AFTER interior warmup OR right here? Measure right here after P_{z,T}, AND let's check both!)
     * Wait: on U_ext^frust, interior B_R is ALSO initialized in U_frust at T=0, so after warming up interior B_R
     * to equilibrium given U_ext(T), measuring shell plaqs gives the true conditional equilibrium shell plaq!
     * Wait: even cleaner, measure shell plaquettes right BEFORE interior warmup (pure P_{z,T} output on frozen B_R)
     * — wait: in #72 Section 5, interior B_R is frozen during P_{z,T}, then conditional law mu(.|U_ext(T)) samples B_R!
     * Measuring shell plaquettes AFTER interior warmup reflects the true Gibbs state of the shell+interior boundary! */
    patch_metro_warmup(grp, &H, &B, U, b, n_metro_int, &rng);

    double sh_diag[3] = {0.0, 0.0, 0.0};
    measure_shell_plaqs(grp, &Sh, U, sh_diag);

    /* Step 3: Exact conditional interior ball MALA on B_R */
    int na = B.n_act;
    void *Us = malloc((size_t)na * elem_sz);
    double *g = (double *)malloc((size_t)(dim * na) * sizeof(double));
    double *gp = (double *)malloc((size_t)(dim * na) * sizeof(double));
    double *v = (double *)malloc((size_t)(dim * na) * sizeof(double));
    double *g1 = (double *)malloc((size_t)(dim * na) * sizeof(double));
    double *g2 = (double *)malloc((size_t)(dim * na) * sizeof(double));

    double F = (grp == 0) ? su2_patch_F_and_grad(&B, (quat_t *)U, b, g)
             : (grp == 1) ? u1_patch_F_and_grad(&B, (double *)U, b, g)
                          : o2_patch_F_and_grad(&B, (o2_t *)U, b, g);

    for (int k = 0; k < n_burn_mala; k++) {
        if (grp == 0) (void)su2_patch_mala_step(&B, (quat_t *)U, (quat_t *)Us, &F, g, gp, v, b, h_ball, &rng);
        else if (grp == 1) (void)u1_patch_mala_step(&B, (double *)U, (double *)Us, &F, g, gp, v, b, h_ball, &rng);
        else (void)o2_patch_mala_step(&B, (o2_t *)U, (o2_t *)Us, &F, g, gp, v, b, h_ball, &rng);
    }

    long n_acc = 0, n_steps = (long)n_samples * (long)stride;
    double sum_gn2[4] = {0.0, 0.0, 0.0, 0.0};
    double sum_alice = 0.0;

    for (int s_idx = 0; s_idx < n_samples; s_idx++) {
        for (int k = 0; k < stride; k++) {
            if (grp == 0) n_acc += su2_patch_mala_step(&B, (quat_t *)U, (quat_t *)Us, &F, g, gp, v, b, h_ball, &rng);
            else if (grp == 1) n_acc += u1_patch_mala_step(&B, (double *)U, (double *)Us, &F, g, gp, v, b, h_ball, &rng);
            else n_acc += o2_patch_mala_step(&B, (o2_t *)U, (o2_t *)Us, &F, g, gp, v, b, h_ball, &rng);
        }
        double obs[15], gn2[4], af = 0.0;
        if (grp == 0) su2_ball_measure(&B, (quat_t *)U, g1, g2, obs, gn2);
        else if (grp == 1) u1_ball_measure(&B, (double *)U, g1, g2, obs, gn2);
        else o2_ball_measure(&B, (o2_t *)U, g1, g2, obs, gn2, &af);
        memcpy(obs_series_out + 15 * s_idx, obs, 15 * sizeof(double));
        for (int j = 0; j < 4; j++) sum_gn2[j] += gn2[j];
        sum_alice += af;
    }

    double inv_ns = 1.0 / (double)n_samples;
    stats_out[0] = (double)n_acc / (double)n_steps;
    for (int j = 0; j < 4; j++) stats_out[1 + j] = sum_gn2[j] * inv_ns;
    stats_out[5] = sum_alice * inv_ns;
    stats_out[6] = sh_diag[0];
    stats_out[7] = sh_diag[1];
    stats_out[8] = sh_diag[2];
    stats_out[9] = shell_acc;

    free(U); free(Us); free(g); free(gp); free(v); free(g1); free(g2);
    patch_free(&Sh); patch_free(&B); host_free(&H);
}
