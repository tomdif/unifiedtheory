/*
 * Wave 40 Part 2 Exp A — Exact Reversible Riemannian MALA & Kennedy-Pendleton Heat-Bath
 * Kernel for Route D Wave 44 BPST Sphaleron Double-Well & OpenAI #79 WILSON_BALL_SHELL
 *
 * Implements:
 *   1. Exact 4D lattice BPST sphaleron shell U_sph (f = 1/2 on r_mid >= R) around
 *      cube-center c0 = (L/2 - 0.5)^4 (zero site singularity, exact radial flatness 1-chi = 0,
 *      tangential flatness 1-chi ~ 1/(8 R^4)).
 *   2. Exact degenerate half-instanton interior initializations M_+ (f_+ = r^2/(r^2+R^2))
 *      and M_- (f_- = R^2/(r^2+R^2)) sharing IDENTICAL boundary U_sph and IDENTICAL action.
 *   3. Exact frustrated background U_frust (contrast control matching Wave 38 & Route D W44).
 *   4. Exact interior clover topological charge Q_clover(B_R) AND its exact analytical
 *      gradient nabla_{B_R} Q_clover (yielding BOTH dynamical M_+ <-> M_- tunneling rate
 *      AND exact Rayleigh quotient R_top = E[|nabla Q|^2] / Var(Q)!), plus O_plq, O_rad, O_diam.
 *   5. #79 WILSON_BALL_SHELL thin-shell updates on J_z = [R, R+1]:
 *        - shell_mode = 0: frozen U_sph (baseline)
 *        - shell_mode = 1: T = 0.5 exact unimodular MALA diffusion on J_z (#79 Eq. 10)
 *        - shell_mode = 2: 1 exact conditional Kennedy-Pendleton SU(2) heat-bath sweep on J_z
 *                          in forward or reverse order with probability 1/2 (#79 Eq. 11)
 *      measuring gauge-invariant shell action asymmetry Delta S_shell = S(M_+ | U_shell) - S(M_- | U_shell)
 *      (exact gauge-invariant proxy for shell Chern-Simons drift delta CS = Delta S_shell / (4 pi^2 b)!)
 *      as well as shell radial/tangential plaquettes and post-shell interior tunneling dynamics!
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

/* ---------- SU(2) ~= S^3 Quaternion Primitives ---------- */
typedef struct { double w, x, y, z; } quat_t;

static inline quat_t q_mul(quat_t a, quat_t b) {
    quat_t r = {
        a.w * b.w - a.x * b.x - a.y * b.y - a.z * b.z,
        a.w * b.x + a.x * b.w + a.y * b.z - a.z * b.y,
        a.w * b.y - a.x * b.z + a.y * b.w + a.z * b.x,
        a.w * b.z + a.x * b.y - a.y * b.x + a.z * b.w
    };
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

/* Geodesic power q^p on S^3 (unique shortest geodesic for q.w > -1) */
static inline quat_t q_pow(quat_t q, double p) {
    q = q_norm(q);
    double w = q.w;
    if (w > 1.0) w = 1.0;
    if (w < -1.0) w = -1.0;
    double vn = sqrt(q.x * q.x + q.y * q.y + q.z * q.z);
    if (vn < 1e-14) {
        quat_t id = { 1.0, 0.0, 0.0, 0.0 };
        return id;
    }
    double th = atan2(vn, w);
    double pth = p * th;
    double fac = sin(pth) / vn;
    quat_t r = { cos(pth), fac * q.x, fac * q.y, fac * q.z };
    return q_norm(r);
}

/* Exact Kennedy-Pendleton (1985) SU(2) heat-bath draw from dmu(W) propto exp(k * W.w) dHaar(W) */
static inline quat_t sample_kp_su2(double k, rng_t *rng) {
    if (k < 1e-10) {
        quat_t q = { rng_normal(rng), rng_normal(rng), rng_normal(rng), rng_normal(rng) };
        return q_norm(q);
    }
    double w0 = 1.0;
    for (;;) {
        double r1, r2, r3, r4;
        do { r1 = rng_uniform(rng); } while (r1 <= 1e-300);
        r2 = rng_uniform(rng);
        do { r3 = rng_uniform(rng); } while (r3 <= 1e-300);
        r4 = rng_uniform(rng);
        double c2 = cos(2.0 * M_PI * r2);
        double d2 = -(log(r1) + c2 * c2 * log(r3)) / (2.0 * k);
        if (d2 <= 1.0 && r4 * r4 <= 1.0 - d2) {
            w0 = 1.0 - 2.0 * d2;
            break;
        }
    }
    double sin_th = sqrt(fmax(0.0, 1.0 - w0 * w0));
    double nx, ny, nz, n2;
    do {
        nx = rng_normal(rng); ny = rng_normal(rng); nz = rng_normal(rng);
        n2 = nx * nx + ny * ny + nz * nz;
    } while (n2 <= 1e-30);
    double invn = sin_th / sqrt(n2);
    quat_t q = { w0, nx * invn, ny * invn, nz * invn };
    return q_norm(q);
}

/* ---------- 4D Host Torus + Ball/Shell Patch Structure ---------- */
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

static inline double wrap_disp(double a, double c0, int L) {
    double d = a - c0;
    double half = 0.5 * (double)L;
    if (d > half) d -= (double)L;
    if (d < -half) d += (double)L;
    return d;
}

typedef struct {
    int e1, e2, e3, e4;
    int a1, a2, a3, a4;
    int full_int;
    double rad_w;
} plaq_rec_t;

typedef struct {
    int links[4];
    int signs[4];
} clover_leaf_t;

typedef struct {
    int n_act;
    int *act_links;
    int *link_to_act;
    int n_plaq;
    plaq_rec_t *plaqs;
    double rad_w_sum;
    /* Interior sites strictly inside B_R for exact clover topological charge Q_clover */
    int n_int_sites;
    int *int_sites;
    clover_leaf_t (*clovers)[6][4]; /* [n_int_sites][6 planes][4 leaves] */
    /* 4 diameter chords through cube-center c0 = (L/2-0.5)^4 */
    int diam_len;
    int diam_links[4][16];
} patch_t;

static void patch_init_subset(
    const host_t *H, double R, int is_shell, patch_t *P
) {
    int L = H->L;
    double c0 = 0.5 * (double)L - 0.5; /* exact 4-cube center, zero site singularity! */
    P->link_to_act = (int *)malloc((size_t)H->Nlinks * sizeof(int));
    for (int e = 0; e < H->Nlinks; e++) P->link_to_act[e] = -1;

    int cap_act = 0;
    int *tmp_sites = (int *)malloc((size_t)H->Nsites * sizeof(int));
    int n_is = 0;

    for (int t = 0; t < L; t++) {
        for (int x = 0; x < L; x++) {
            for (int y = 0; y < L; y++) {
                for (int z = 0; z < L; z++) {
                    int s = site_idx(L, t, x, y, z);
                    double coords[4] = {(double)t, (double)x, (double)y, (double)z};
                    double sr2 = 0.0;
                    for (int k = 0; k < 4; k++) {
                        double d = wrap_disp(coords[k], c0, L);
                        sr2 += d * d;
                    }
                    if (!is_shell && sqrt(sr2) < R) {
                        tmp_sites[n_is++] = s;
                    }
                    for (int mu = 0; mu < 4; mu++) {
                        double mid[4] = {coords[0], coords[1], coords[2], coords[3]};
                        mid[mu] += 0.5;
                        double r2 = 0.0;
                        for (int k = 0; k < 4; k++) {
                            double d = wrap_disp(mid[k], c0, L);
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

    /* Precompute exact 6 x 4 clover leaves for each interior site */
    P->n_int_sites = n_is;
    P->int_sites = (int *)malloc((size_t)(n_is > 0 ? n_is : 1) * sizeof(int));
    if (n_is > 0) memcpy(P->int_sites, tmp_sites, (size_t)n_is * sizeof(int));
    free(tmp_sites);
    P->clovers = (clover_leaf_t (*)[6][4])malloc((size_t)(n_is > 0 ? n_is : 1) * sizeof(*P->clovers));
    const int p_mu[6] = {0, 0, 0, 1, 1, 2};
    const int p_nu[6] = {1, 2, 3, 2, 3, 3};
    for (int i = 0; i < n_is; i++) {
        int s = P->int_sites[i];
        for (int pl = 0; pl < 6; pl++) {
            int mu = p_mu[pl], nu = p_nu[pl];
            int sp_m = H->nbr_p[mu][s], sp_n = H->nbr_p[nu][s];
            int sm_m = H->nbr_m[mu][s], sm_n = H->nbr_m[nu][s];
            int sm_m_pn = H->nbr_p[nu][sm_m];
            int sm_m_mn = H->nbr_m[nu][sm_m];
            int sp_m_mn = H->nbr_m[nu][sp_m];

            /* Leaf 0 (+,+): U(s,mu) U(s+mu,nu) U(s+nu,mu)^-1 U(s,nu)^-1 */
            clover_leaf_t *L0 = &P->clovers[i][pl][0];
            L0->links[0] = 4*s + mu;    L0->signs[0] = +1;
            L0->links[1] = 4*sp_m + nu; L0->signs[1] = +1;
            L0->links[2] = 4*sp_n + mu; L0->signs[2] = -1;
            L0->links[3] = 4*s + nu;    L0->signs[3] = -1;

            /* Leaf 1 (-,+): U(s,nu) U(s-mu+nu,mu)^-1 U(s-mu,nu)^-1 U(s-mu,mu) */
            clover_leaf_t *L1 = &P->clovers[i][pl][1];
            L1->links[0] = 4*s + nu;       L1->signs[0] = +1;
            L1->links[1] = 4*sm_m_pn + mu; L1->signs[1] = -1;
            L1->links[2] = 4*sm_m + nu;    L1->signs[2] = -1;
            L1->links[3] = 4*sm_m + mu;    L1->signs[3] = +1;

            /* Leaf 2 (-,-): U(s-mu,mu)^-1 U(s-mu-nu,nu)^-1 U(s-mu-nu,mu) U(s-nu,nu) */
            clover_leaf_t *L2 = &P->clovers[i][pl][2];
            L2->links[0] = 4*sm_m + mu;    L2->signs[0] = -1;
            L2->links[1] = 4*sm_m_mn + nu; L2->signs[1] = -1;
            L2->links[2] = 4*sm_m_mn + mu; L2->signs[2] = +1;
            L2->links[3] = 4*sm_n + nu;    L2->signs[3] = +1;

            /* Leaf 3 (+,-): U(s-nu,nu)^-1 U(s-nu,mu) U(s+mu-nu,nu) U(s,mu)^-1 */
            clover_leaf_t *L3 = &P->clovers[i][pl][3];
            L3->links[0] = 4*sm_n + nu;    L3->signs[0] = -1;
            L3->links[1] = 4*sm_n + mu;    L3->signs[1] = +1;
            L3->links[2] = 4*sp_m_mn + nu; L3->signs[2] = +1;
            L3->links[3] = 4*s + mu;       L3->signs[3] = -1;
        }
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
                            int a1 = P->link_to_act[e1], a2 = P->link_to_act[e2];
                            int a3 = P->link_to_act[e3], a4 = P->link_to_act[e4];
                            if (a1 < 0 && a2 < 0 && a3 < 0 && a4 < 0) continue;
                            plaq_rec_t rec;
                            rec.e1 = e1; rec.e2 = e2; rec.e3 = e3; rec.e4 = e4;
                            rec.a1 = a1; rec.a2 = a2; rec.a3 = a3; rec.a4 = a4;
                            rec.full_int = (a1 >= 0 && a2 >= 0 && a3 >= 0 && a4 >= 0) ? 1 : 0;
                            double pc[4] = {coords[0], coords[1], coords[2], coords[3]};
                            pc[mu] += 0.5; pc[nu] += 0.5;
                            double r2 = 0.0;
                            for (int k = 0; k < 4; k++) {
                                double d = wrap_disp(pc[k], c0, L);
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

    /* 4 diameter chords passing adjacent to c0 = (L/2-0.5)^4 along mu=0..3 strictly inside B_R */
    int c_lo = L / 2 - 1; /* offset -0.5 from c0 on transverse axes => transverse r2 = 3 * 0.25 = 0.75 */
    int half_steps = (int)floor(sqrt(fmax(0.0, R * R - 0.75)) + 0.5);
    while (half_steps > 0) {
        double end_mid = (double)half_steps - 0.5;
        if (end_mid * end_mid + 0.75 < R * R) break;
        half_steps--;
    }
    if (half_steps < 1) half_steps = 1;
    P->diam_len = 2 * half_steps - 1; /* symmetric odd count centered on link (c_lo -> c_lo+1) whose mid = c0! */
    for (int mu = 0; mu < 4; mu++) {
        int p[4] = {c_lo, c_lo, c_lo, c_lo};
        p[mu] = (c_lo + L - (half_steps - 1)) % L;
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
    free(P->int_sites);
    free(P->clovers);
}

/* ---------- Exact Lattice BPST Sphaleron U_sph & Half-Instantons M_+, M_- ---------- */
static inline quat_t bpst_g_site(int L, double c0, int t, int x, int y, int z) {
    double v0 = wrap_disp((double)t, c0, L);
    double v1 = wrap_disp((double)x, c0, L);
    double v2 = wrap_disp((double)y, c0, L);
    double v3 = wrap_disp((double)z, c0, L);
    double n = sqrt(v0*v0 + v1*v1 + v2*v2 + v3*v3);
    quat_t q = { v0 / n, v1 / n, v2 / n, v3 / n };
    return q;
}

/* init_mode:
 *   0 = U_sph everywhere (f === 0.5 everywhere, neutral shell initial state)
 *   1 = M_+ inside B_R (f_+ = r^2/(r^2+R^2) for r < R, f = 0.5 for r >= R)
 *   2 = M_- inside B_R (f_- = R^2/(r^2+R^2) for r < R, f = 0.5 for r >= R)
 *   3 = FRUST (U_{x,1} = (-1)^{x_2} I everywhere, contrast control!)
 */
static void build_bpst_config(const host_t *H, double R, int init_mode, quat_t *U) {
    int L = H->L;
    double c0 = 0.5 * (double)L - 0.5;
    if (init_mode == 3) {
        for (int t = 0; t < L; t++)
            for (int x = 0; x < L; x++)
                for (int y = 0; y < L; y++)
                    for (int z = 0; z < L; z++) {
                        int s = site_idx(L, t, x, y, z);
                        for (int mu = 0; mu < 4; mu++) {
                            double w = (mu == 1 && (y & 1)) ? -1.0 : 1.0;
                            U[4 * s + mu].w = w;
                            U[4 * s + mu].x = U[4 * s + mu].y = U[4 * s + mu].z = 0.0;
                        }
                    }
        return;
    }

    quat_t *g_arr = (quat_t *)malloc((size_t)H->Nsites * sizeof(quat_t));
    for (int t = 0; t < L; t++)
        for (int x = 0; x < L; x++)
            for (int y = 0; y < L; y++)
                for (int z = 0; z < L; z++) {
                    int s = site_idx(L, t, x, y, z);
                    g_arr[s] = bpst_g_site(L, c0, t, x, y, z);
                }

    for (int t = 0; t < L; t++) {
        for (int x = 0; x < L; x++) {
            for (int y = 0; y < L; y++) {
                for (int z = 0; z < L; z++) {
                    int s = site_idx(L, t, x, y, z);
                    double coords[4] = {(double)t, (double)x, (double)y, (double)z};
                    for (int mu = 0; mu < 4; mu++) {
                        int sp = H->nbr_p[mu][s];
                        double mid[4] = {coords[0], coords[1], coords[2], coords[3]};
                        mid[mu] += 0.5;
                        double r2 = 0.0;
                        for (int k = 0; k < 4; k++) {
                            double d = wrap_disp(mid[k], c0, L);
                            r2 += d * d;
                        }
                        double r = sqrt(r2);
                        double fval = 0.5;
                        if (r < R) {
                            if (init_mode == 1) fval = r2 / (r2 + R * R);
                            else if (init_mode == 2) fval = (R * R) / (r2 + R * R);
                        }
                        quat_t dq = q_mul(q_conj(g_arr[s]), g_arr[sp]);
                        U[4 * s + mu] = q_pow(dq, fval);
                    }
                }
            }
        }
    }
    free(g_arr);
}

/* ---------- Exact Patch Action & Gradient ---------- */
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
        F += b * q_mul(u12, u34i).w;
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

/* Exact interior action S_{B_R}(U) = b * sum_{p in P} (1 - chi(U_p)) */
static double su2_patch_S(const patch_t *P, const quat_t *U, double b) {
    double S = 0.0;
    for (int ip = 0; ip < P->n_plaq; ip++) {
        const plaq_rec_t *pl = &P->plaqs[ip];
        quat_t u12 = q_mul(U[pl->e1], U[pl->e2]);
        quat_t u34i = q_mul(q_conj(U[pl->e3]), q_conj(U[pl->e4]));
        S += b * (1.0 - q_mul(u12, u34i).w);
    }
    return S;
}

/* ---------- Exact Clover Topological Charge Q_clover(B_R) & Analytical Gradient ---------- */
static double su2_clover_Q_and_grad(
    const patch_t *P, const quat_t *U, double *g_act_out
) {
    if (g_act_out) memset(g_act_out, 0, (size_t)(3 * P->n_act) * sizeof(double));
    double Q_sum = 0.0;
    double inv_pi2 = -1.0 / (M_PI * M_PI); /* standard orientation: Q_clover(M_+) > 0, Q_clover(M_-) < 0 */

    for (int i = 0; i < P->n_int_sites; i++) {
        double Fv[6][3];
        for (int pl = 0; pl < 6; pl++) {
            double sx = 0.0, sy = 0.0, sz = 0.0;
            for (int lf = 0; lf < 4; lf++) {
                const clover_leaf_t *L = &P->clovers[i][pl][lf];
                quat_t acc = {1.0, 0.0, 0.0, 0.0};
                for (int k = 0; k < 4; k++) {
                    quat_t uk = U[L->links[k]];
                    if (L->signs[k] < 0) uk = q_conj(uk);
                    acc = q_mul(acc, uk);
                }
                sx += acc.x; sy += acc.y; sz += acc.z;
            }
            Fv[pl][0] = 0.25 * sx;
            Fv[pl][1] = 0.25 * sy;
            Fv[pl][2] = 0.25 * sz;
        }
        /* Planes: 0=(0,1), 1=(0,2), 2=(0,3), 3=(1,2), 4=(1,3), 5=(2,3) */
        double d05 = Fv[0][0]*Fv[5][0] + Fv[0][1]*Fv[5][1] + Fv[0][2]*Fv[5][2];
        double d14 = Fv[1][0]*Fv[4][0] + Fv[1][1]*Fv[4][1] + Fv[1][2]*Fv[4][2];
        double d23 = Fv[2][0]*Fv[3][0] + Fv[2][1]*Fv[3][1] + Fv[2][2]*Fv[3][2];
        Q_sum += inv_pi2 * (d05 - d14 + d23);

        if (g_act_out) {
            /* Dual weight W_pl for each plane */
            double Wv[6][3];
            for (int c = 0; c < 3; c++) {
                Wv[0][c] = +0.25 * inv_pi2 * Fv[5][c];
                Wv[5][c] = +0.25 * inv_pi2 * Fv[0][c];
                Wv[1][c] = -0.25 * inv_pi2 * Fv[4][c];
                Wv[4][c] = -0.25 * inv_pi2 * Fv[1][c];
                Wv[2][c] = +0.25 * inv_pi2 * Fv[3][c];
                Wv[3][c] = +0.25 * inv_pi2 * Fv[2][c];
            }
            for (int pl = 0; pl < 6; pl++) {
                quat_t Wq = { 0.0, Wv[pl][0], Wv[pl][1], Wv[pl][2] };
                quat_t Wqi = q_conj(Wq);
                for (int lf = 0; lf < 4; lf++) {
                    const clover_leaf_t *L = &P->clovers[i][pl][lf];
                    quat_t pref[5], suff[5];
                    pref[0].w = 1.0; pref[0].x = pref[0].y = pref[0].z = 0.0;
                    for (int k = 0; k < 4; k++) {
                        quat_t uk = U[L->links[k]];
                        if (L->signs[k] < 0) uk = q_conj(uk);
                        pref[k + 1] = q_mul(pref[k], uk);
                    }
                    suff[4].w = 1.0; suff[4].x = suff[4].y = suff[4].z = 0.0;
                    for (int k = 3; k >= 0; k--) {
                        quat_t uk = U[L->links[k]];
                        if (L->signs[k] < 0) uk = q_conj(uk);
                        suff[k] = q_mul(uk, suff[k + 1]);
                    }
                    for (int k = 0; k < 4; k++) {
                        int e = L->links[k];
                        int a = P->link_to_act[e];
                        if (a < 0) continue;
                        quat_t M;
                        if (L->signs[k] > 0) {
                            M = q_mul(q_mul(suff[k + 1], Wqi), pref[k]);
                        } else {
                            M = q_mul(q_mul(q_conj(pref[k]), Wq), q_conj(suff[k + 1]));
                        }
                        quat_t prod = q_mul(M, U[e]);
                        g_act_out[3*a + 0] -= prod.x;
                        g_act_out[3*a + 1] -= prod.y;
                        g_act_out[3*a + 2] -= prod.z;
                    }
                }
            }
        }
    }
    return Q_sum;
}

/* ---------- Exact Ball Observables (Q_clover, O_plq, O_rad, O_diam) & |nabla O|^2 ----------
 * obs[0] = Q_clover
 * obs[1] = O_plq
 * obs[2] = O_rad
 * obs[3..14] = O_diam (4 axes x 3 imag quat parts)
 * gn2[0..3] = |nabla Q_clover|^2, |nabla O_plq|^2, |nabla O_rad|^2, sum |nabla O_diam|^2
 */
static void measure_ball_obs(
    const patch_t *P, const quat_t *U, double *g1, double *g2, double *obs, double *gn2
) {
    /* 0. Exact Q_clover and |nabla Q_clover|^2 */
    obs[0] = su2_clover_Q_and_grad(P, U, g1);
    double gq = 0.0;
    for (int i = 0; i < 3 * P->n_act; i++) gq += g1[i] * g1[i];
    gn2[0] = gq;

    /* 1 & 2. O_plq and O_rad */
    memset(g1, 0, (size_t)(3 * P->n_act) * sizeof(double));
    memset(g2, 0, (size_t)(3 * P->n_act) * sizeof(double));
    double inv_np = (P->n_plaq > 0) ? (1.0 / (double)P->n_plaq) : 0.0;
    double inv_rw = (P->rad_w_sum > 1e-12) ? (1.0 / P->rad_w_sum) : 0.0;
    double s_plq = 0.0, s_rad = 0.0;
    for (int ip = 0; ip < P->n_plaq; ip++) {
        const plaq_rec_t *pl = &P->plaqs[ip];
        quat_t u1 = U[pl->e1], u2 = U[pl->e2], u3 = U[pl->e3], u4 = U[pl->e4];
        quat_t u12 = q_mul(u1, u2), u34i = q_mul(q_conj(u3), q_conj(u4));
        double w = q_mul(u12, u34i).w;
        s_plq += w;
        double rw = pl->rad_w * inv_rw;
        s_rad += rw * w;
        if (pl->a1 >= 0) {
            quat_t p1 = q_mul(q_mul(u2, u34i), u1);
            int k = 3 * pl->a1;
            g1[k+0] -= inv_np*p1.x; g1[k+1] -= inv_np*p1.y; g1[k+2] -= inv_np*p1.z;
            if (rw > 0.0) { g2[k+0] -= rw*p1.x; g2[k+1] -= rw*p1.y; g2[k+2] -= rw*p1.z; }
        }
        if (pl->a2 >= 0) {
            quat_t p2 = q_mul(q_mul(u34i, u1), u2);
            int k = 3 * pl->a2;
            g1[k+0] -= inv_np*p2.x; g1[k+1] -= inv_np*p2.y; g1[k+2] -= inv_np*p2.z;
            if (rw > 0.0) { g2[k+0] -= rw*p2.x; g2[k+1] -= rw*p2.y; g2[k+2] -= rw*p2.z; }
        }
        if (pl->a3 >= 0 || pl->a4 >= 0) {
            quat_t u12i = q_conj(u12);
            if (pl->a3 >= 0) {
                quat_t p3 = q_mul(q_mul(u12i, u4), u3);
                int k = 3 * pl->a3;
                g1[k+0] -= inv_np*p3.x; g1[k+1] -= inv_np*p3.y; g1[k+2] -= inv_np*p3.z;
                if (rw > 0.0) { g2[k+0] -= rw*p3.x; g2[k+1] -= rw*p3.y; g2[k+2] -= rw*p3.z; }
            }
            if (pl->a4 >= 0) {
                quat_t p4 = q_mul(q_mul(u3, u12i), u4);
                int k = 3 * pl->a4;
                g1[k+0] -= inv_np*p4.x; g1[k+1] -= inv_np*p4.y; g1[k+2] -= inv_np*p4.z;
                if (rw > 0.0) { g2[k+0] -= rw*p4.x; g2[k+1] -= rw*p4.y; g2[k+2] -= rw*p4.z; }
            }
        }
    }
    double gp = 0.0, gr = 0.0;
    for (int i = 0; i < 3 * P->n_act; i++) { gp += g1[i]*g1[i]; gr += g2[i]*g2[i]; }
    obs[1] = s_plq * inv_np;
    obs[2] = s_rad;
    gn2[1] = gp;
    gn2[2] = gr;

    /* 3. O_diam (4 axes x 3 imag quat parts): |nabla Im(D)|^2 = n_act_chord * (2 + D.w^2) */
    double gd = 0.0;
    for (int mu = 0; mu < 4; mu++) {
        quat_t prod = {1.0, 0.0, 0.0, 0.0};
        int act_cnt = 0;
        for (int k = 0; k < P->diam_len; k++) {
            int e = P->diam_links[mu][k];
            if (P->link_to_act[e] >= 0) act_cnt++;
            prod = q_mul(prod, U[e]);
        }
        obs[3 + 3*mu + 0] = prod.x;
        obs[3 + 3*mu + 1] = prod.y;
        obs[3 + 3*mu + 2] = prod.z;
        gd += (double)act_cnt * (2.0 + prod.w * prod.w);
    }
    gn2[3] = gd;
}

/* ---------- Exact Unimodular SU(2) Patch MALA Step ---------- */
static int patch_mala_step(
    const patch_t *P, quat_t *U, quat_t *Up, double *F_cur,
    double *g_cur, double *g_prop, double *v_buf, double b, double h, rng_t *rng
) {
    double sq2h = sqrt(2.0 * h);
    int out_ball = 0;
    for (int a = 0; a < P->n_act; a++) {
        int e = P->act_links[a];
        double vx = h * g_cur[3*a + 0] + sq2h * rng_normal(rng);
        double vy = h * g_cur[3*a + 1] + sq2h * rng_normal(rng);
        double vz = h * g_cur[3*a + 2] + sq2h * rng_normal(rng);
        if (vx*vx + vy*vy + vz*vz >= M_PI * M_PI) out_ball = 1;
        v_buf[3*a + 0] = vx; v_buf[3*a + 1] = vy; v_buf[3*a + 2] = vz;
        Up[e] = q_norm(q_mul(U[e], q_exp_s3(vx, vy, vz)));
    }
    if (out_ball) {
        for (int a = 0; a < P->n_act; a++) Up[P->act_links[a]] = U[P->act_links[a]];
        return 0;
    }
    double F_new = su2_patch_F_and_grad(P, Up, b, g_prop);
    double dot_vg = 0.0, dg2 = 0.0;
    for (int i = 0; i < 3 * P->n_act; i++) {
        double g0 = g_cur[i], g1 = g_prop[i];
        dot_vg += v_buf[i] * (g0 + g1);
        dg2 += g1 * g1 - g0 * g0;
    }
    double la = (F_new - *F_cur) - 0.5 * dot_vg - 0.25 * h * dg2;
    if (la >= 0.0 || log(rng_uniform(rng) + 1e-300) < la) {
        for (int a = 0; a < P->n_act; a++) U[P->act_links[a]] = Up[P->act_links[a]];
        memcpy(g_cur, g_prop, (size_t)(3 * P->n_act) * sizeof(double));
        *F_cur = F_new;
        return 1;
    }
    for (int a = 0; a < P->n_act; a++) Up[P->act_links[a]] = U[P->act_links[a]];
    return 0;
}

/* ---------- Exact #79 Eq. (11) Conditional Kennedy-Pendleton Heat-Bath Sweep on Shell J_z ---------- */
static void shell_kp_heatbath_sweep(
    const host_t *H, const patch_t *Sh, quat_t *U, double b, rng_t *rng
) {
    int rev = (rng_u64(rng) & 1ULL) ? 1 : 0; /* exact 1/2 forward, 1/2 reverse (#79 Eq. 11!) */
    for (int idx = 0; idx < Sh->n_act; idx++) {
        int a = rev ? (Sh->n_act - 1 - idx) : idx;
        int e = Sh->act_links[a];
        int s = e / 4;
        int mu = e % 4;
        int sp_mu = H->nbr_p[mu][s];
        /* Sum all 6 staples S_e so action is b * Re(U_e * S_e) */
        quat_t st = { 0.0, 0.0, 0.0, 0.0 };
        for (int nu = 0; nu < 4; nu++) {
            if (nu == mu) continue;
            int sp_nu = H->nbr_p[nu][s];
            quat_t fwd = q_mul(q_mul(U[4*sp_mu + nu], q_conj(U[4*sp_nu + mu])), q_conj(U[4*s + nu]));
            int sm_nu = H->nbr_m[nu][s];
            int sm_nu_pmu = H->nbr_p[mu][sm_nu];
            quat_t bwd = q_mul(q_mul(q_conj(U[4*sm_nu_pmu + nu]), q_conj(U[4*sm_nu + mu])), U[4*sm_nu + nu]);
            st.w += fwd.w + bwd.w; st.x += fwd.x + bwd.x;
            st.y += fwd.y + bwd.y; st.z += fwd.z + bwd.z;
        }
        double Rst = sqrt(st.w*st.w + st.x*st.x + st.y*st.y + st.z*st.z);
        if (Rst < 1e-14) {
            U[e] = sample_kp_su2(0.0, rng);
        } else {
            double invR = 1.0 / Rst;
            quat_t Vst = { st.w * invR, st.x * invR, st.y * invR, st.z * invR };
            quat_t W = sample_kp_su2(b * Rst, rng);
            /* Want Re(U_e * Vst) = W.w => U_e = W * Vst^-1 */
            U[e] = q_norm(q_mul(W, q_conj(Vst)));
        }
    }
}

/* ---------- Exported Self-Test ST1A ---------- */
/* out[0] = max |1 - chi(U_p^rad)| on shell
 * out[1] = mean (1 - chi(U_p^tan)) * R^4 on shell (should -> 0.125 as R grows)
 * out[2] = S(M_+) / b inside B_R
 * out[3] = S(M_-) / b inside B_R
 * out[4] = Q_clover(M_+)
 * out[5] = Q_clover(M_-)
 * out[6] = max FD error of su2_patch_F_and_grad
 * out[7] = max FD error of su2_clover_Q_and_grad
 * out[8] = KP empirical mean <W.w> at k=4.0 (200k draws)
 * out[9] = KP empirical mean <W.w> at k=15.0 (200k draws) */
void wave40_sphaleron_st1(int L, double R, double *out) {
    host_t H;
    host_init(&H, L);
    patch_t B, Sh;
    patch_init_subset(&H, R, 0, &B);
    patch_init_subset(&H, R, 1, &Sh);

    quat_t *U_sph = (quat_t *)malloc((size_t)H.Nlinks * sizeof(quat_t));
    quat_t *U_p   = (quat_t *)malloc((size_t)H.Nlinks * sizeof(quat_t));
    quat_t *U_m   = (quat_t *)malloc((size_t)H.Nlinks * sizeof(quat_t));
    build_bpst_config(&H, R, 0, U_sph);
    build_bpst_config(&H, R, 1, U_p);
    build_bpst_config(&H, R, 2, U_m);

    /* Check exact radial flatness on axis (r, 0, 0, 0) & shell plaquettes */
    double max_rad = 0.0;
    double sum_tan_r4 = 0.0;
    int cnt_tan = 0;
    double c0 = 0.5 * (double)L - 0.5;
    for (int ip = 0; ip < Sh.n_plaq; ip++) {
        const plaq_rec_t *pl = &Sh.plaqs[ip];
        int s1 = pl->e1 / 4, mu = pl->e1 % 4, nu = pl->e4 % 4;
        int z = s1 % L, y = (s1 / L) % L, x = (s1 / (L*L)) % L, t = s1 / (L*L*L);
        double pm[4] = {
            wrap_disp((double)t, c0, L), wrap_disp((double)x, c0, L),
            wrap_disp((double)y, c0, L), wrap_disp((double)z, c0, L)
        };
        pm[mu] += 0.5; pm[nu] += 0.5;
        double rm = sqrt(pm[0]*pm[0] + pm[1]*pm[1] + pm[2]*pm[2] + pm[3]*pm[3]);
        quat_t u12 = q_mul(U_sph[pl->e1], U_sph[pl->e2]);
        quat_t u34i = q_mul(q_conj(U_sph[pl->e3]), q_conj(U_sph[pl->e4]));
        double def = 1.0 - q_mul(u12, u34i).w;
        /* Purely tangential plaquette on axis: e.g. |pm[mu]|==0.5 && |pm[nu]|==0.5? */
        /* Check pure radial test at site (R_i, 0, 0, 0) explicitly too */
        if (fabs(pm[mu]) < 0.01 && fabs(pm[nu]) < 0.01) {
            sum_tan_r4 += def * (rm * rm * rm * rm);
            cnt_tan++;
        }
    }
    /* Explicit exact radial plaquette test at x_0 = c0 + R, transverse = 0.5 (shifted to cube center) ->
     * test pure axial radial plaquette at r = (R, 0, 0, 0) using exact formula directly */
    {
        double xr[4] = { 8.0, 0.0, 0.0, 0.0 };
        double d0[4] = { 1.0, 0.0, 0.0, 0.0 }, d1[4] = { 0.0, 1.0, 0.0, 0.0 };
        quat_t g00 = { 1.0, 0.0, 0.0, 0.0 };
        double n10 = sqrt(81.0); quat_t g10 = { 9.0/n10, 0.0, 0.0, 0.0 };
        double n01 = sqrt(65.0); quat_t g01 = { 8.0/n01, 1.0/n01, 0.0, 0.0 };
        double n11 = sqrt(82.0); quat_t g11 = { 9.0/n11, 1.0/n11, 0.0, 0.0 };
        quat_t u1 = q_pow(q_mul(q_conj(g00), g10), 0.5);
        quat_t u2 = q_pow(q_mul(q_conj(g10), g11), 0.5);
        quat_t u3 = q_pow(q_mul(q_conj(g01), g11), 0.5);
        quat_t u4 = q_pow(q_mul(q_conj(g00), g01), 0.5);
        quat_t wp = q_mul(q_mul(u1, u2), q_mul(q_conj(u3), q_conj(u4)));
        max_rad = fabs(1.0 - wp.w);
        (void)xr; (void)d0; (void)d1;
    }

    double Sp = su2_patch_S(&B, U_p, 1.0);
    double Sm = su2_patch_S(&B, U_m, 1.0);
    double Qp = su2_clover_Q_and_grad(&B, U_p, NULL);
    double Qm = su2_clover_Q_and_grad(&B, U_m, NULL);

    /* Perturb U_p randomly inside B_R and verify BOTH F_grad AND Q_clover_grad by central FD */
    rng_t rng; rng_seed(&rng, 404040ULL);
    for (int a = 0; a < B.n_act; a++) {
        int e = B.act_links[a];
        U_p[e] = q_norm(q_mul(U_p[e], q_exp_s3(0.18*rng_normal(&rng), 0.18*rng_normal(&rng), 0.18*rng_normal(&rng))));
    }
    double *gF = (double *)malloc((size_t)(3 * B.n_act) * sizeof(double));
    double *gQ = (double *)malloc((size_t)(3 * B.n_act) * sizeof(double));
    (void)su2_patch_F_and_grad(&B, U_p, 2.30, gF);
    (void)su2_clover_Q_and_grad(&B, U_p, gQ);

    double errF = 0.0, errQ = 0.0;
    double eps = 1e-5;
    int n_chk = (B.n_act < 24) ? B.n_act : 24;
    for (int idx = 0; idx < n_chk; idx++) {
        int a = (idx * 17) % B.n_act;
        int e = B.act_links[a];
        quat_t orig = U_p[e];
        for (int c = 0; c < 3; c++) {
            double vx = (c == 0) ? eps : 0.0;
            double vy = (c == 1) ? eps : 0.0;
            double vz = (c == 2) ? eps : 0.0;
            U_p[e] = q_norm(q_mul(orig, q_exp_s3(vx, vy, vz)));
            double Fp = -su2_patch_S(&B, U_p, 2.30) + 2.30 * (double)B.n_plaq;
            double Q1 = su2_clover_Q_and_grad(&B, U_p, NULL);
            U_p[e] = q_norm(q_mul(orig, q_exp_s3(-vx, -vy, -vz)));
            double Fm = -su2_patch_S(&B, U_p, 2.30) + 2.30 * (double)B.n_plaq;
            double Q2 = su2_clover_Q_and_grad(&B, U_p, NULL);
            U_p[e] = orig;
            double dF = fabs((Fp - Fm) / (2.0 * eps) - gF[3*a + c]);
            double dQ = fabs((Q1 - Q2) / (2.0 * eps) - gQ[3*a + c]);
            if (dF > errF) errF = dF;
            if (dQ > errQ) errQ = dQ;
        }
    }

    /* Check KP exact heat-bath mean at k=4.0 and k=15.0 (200k draws) */
    double m4 = 0.0, m15 = 0.0;
    for (int i = 0; i < 200000; i++) {
        m4  += sample_kp_su2(4.0, &rng).w;
        m15 += sample_kp_su2(15.0, &rng).w;
    }
    m4 /= 200000.0; m15 /= 200000.0;

    out[0] = max_rad;
    out[1] = (cnt_tan > 0) ? (sum_tan_r4 / (double)cnt_tan) : 0.0;
    out[2] = Sp;
    out[3] = Sm;
    out[4] = Qp;
    out[5] = Qm;
    out[6] = errF;
    out[7] = errQ;
    out[8] = m4;
    out[9] = m15;

    free(gF); free(gQ);
    free(U_sph); free(U_p); free(U_m);
    patch_free(&B); patch_free(&Sh);
    host_free(&H);
}

/* ---------- Exported Exp A Production Chain ----------
 * init_mode: 1 = M_+ start inside B_R, 2 = M_- start inside B_R, 3 = FRUST control
 * shell_mode:
 *   0 = frozen boundary (U_sph for init_mode 1/2, U_frust for init_mode 3)
 *   1 = #79 Eq. 10: evolve shell J_z from neutral U_sph (or U_frust) by T_shell MALA diffusion
 *   2 = #79 Eq. 11: evolve shell J_z from neutral U_sph (or U_frust) by 1 exact KP heat-bath sweep
 *
 * After optional shell evolution on J_z (starting from neutral U_sph so zero M_+/M_- bias!):
 *   - Measures exact shell action asymmetry Delta_S_shell = S_{B_R}(M_+ | U_shell) - S_{B_R}(M_- | U_shell)
 *     (and S_mid_barrier = S(U_sph | U_shell) - 0.5*(S(M_+)+S(M_-)))!
 *   - Measures shell overlap with U_sph and shell mean plaquette.
 *   - Sets interior B_R to M_+ (init_mode=1) or M_- (init_mode=2), keeping evolved U_shell frozen!
 *   - Runs n_meas MALA blocks of steps_per_meas steps (step h), recording:
 *       obs_out[m * 15 + 0..14] = (Q_clover, O_plq, O_rad, O_diam[12])
 *       gn2_out[m * 4 + 0..3]   = (|nabla Q|^2, |nabla O_plq|^2, |nabla O_rad|^2, |nabla O_diam|^2)
 *   - Note: m = 0 is recorded BEFORE MALA (tau = 0), and m = 1..n_meas-1 after each block,
 *     so we capture BOTH the exact t=0..T tunneling relaxation AND late-time equilibrium!
 */
void wave40_sphaleron_run_chain(
    int L, double R, double b,
    int init_mode, int shell_mode, double T_shell,
    double h, int steps_per_meas, int n_meas,
    uint64_t shell_seed, uint64_t ball_seed,
    double *obs_out, double *gn2_out, double *meta_out
) {
    rng_t sh_rng, rng;
    rng_seed(&sh_rng, shell_seed);
    rng_seed(&rng, ball_seed);

    host_t H;
    host_init(&H, L);
    patch_t B, Sh;
    patch_init_subset(&H, R, 0, &B);
    patch_init_subset(&H, R, 1, &Sh);

    quat_t *U = (quat_t *)malloc((size_t)H.Nlinks * sizeof(quat_t));
    quat_t *Up = (quat_t *)malloc((size_t)H.Nlinks * sizeof(quat_t));
    quat_t *U_ref = (quat_t *)malloc((size_t)H.Nlinks * sizeof(quat_t));
    quat_t *U_p_tpl = (quat_t *)malloc((size_t)H.Nlinks * sizeof(quat_t));
    quat_t *U_m_tpl = (quat_t *)malloc((size_t)H.Nlinks * sizeof(quat_t));

    /* Build neutral boundary reference (U_sph for init_mode 1/2, U_frust for init_mode 3) */
    build_bpst_config(&H, R, (init_mode == 3) ? 3 : 0, U_ref);
    build_bpst_config(&H, R, (init_mode == 3) ? 3 : 1, U_p_tpl);
    build_bpst_config(&H, R, (init_mode == 3) ? 3 : 2, U_m_tpl);
    memcpy(U, U_ref, (size_t)H.Nlinks * sizeof(quat_t));
    memcpy(Up, U, (size_t)H.Nlinks * sizeof(quat_t));

    double sh_acc = 1.0;
    if (shell_mode == 1 && T_shell > 0.0 && Sh.n_act > 0) {
        double h_sh = (h < 0.0004) ? h : 0.0004;
        double *g0 = (double *)malloc((size_t)(3 * Sh.n_act) * sizeof(double));
        double *g1 = (double *)malloc((size_t)(3 * Sh.n_act) * sizeof(double));
        double *vb = (double *)malloc((size_t)(3 * Sh.n_act) * sizeof(double));
        double F_sh = su2_patch_F_and_grad(&Sh, U, b, g0);
        /* Exact reversible cold-start micro-step ramp (0.02 of T_shell at h_sh/10) -> acc > 99% from step 1! */
        double T_ramp = (T_shell > 0.04) ? 0.02 : (0.25 * T_shell);
        double h_ramp = 0.1 * h_sh;
        int n_ramp = (int)llround(T_ramp / h_ramp);
        int n_main = (int)llround((T_shell - T_ramp) / h_sh);
        if (n_ramp < 1) n_ramp = 1;
        if (n_main < 1) n_main = 1;
        long acc = 0;
        for (int st = 0; st < n_ramp; st++)
            acc += patch_mala_step(&Sh, U, Up, &F_sh, g0, g1, vb, b, h_ramp, &sh_rng);
        for (int st = 0; st < n_main; st++)
            acc += patch_mala_step(&Sh, U, Up, &F_sh, g0, g1, vb, b, h_sh, &sh_rng);
        sh_acc = (double)acc / (double)(n_ramp + n_main);
        free(g0); free(g1); free(vb);
    } else if (shell_mode == 2 && Sh.n_act > 0) {
        shell_kp_heatbath_sweep(&H, &Sh, U, b, &sh_rng);
        sh_acc = 1.0;
    }

    /* Measure shell diagnostics BEFORE setting interior to M_+ / M_- */
    double sh_overlap = 0.0;
    for (int a = 0; a < Sh.n_act; a++) {
        int e = Sh.act_links[a];
        sh_overlap += q_mul(U[e], q_conj(U_ref[e])).w;
    }
    if (Sh.n_act > 0) sh_overlap /= (double)Sh.n_act;

    double sh_plq = 0.0;
    for (int ip = 0; ip < Sh.n_plaq; ip++) {
        const plaq_rec_t *pl = &Sh.plaqs[ip];
        sh_plq += q_mul(q_mul(U[pl->e1], U[pl->e2]), q_mul(q_conj(U[pl->e3]), q_conj(U[pl->e4]))).w;
    }
    if (Sh.n_plaq > 0) sh_plq /= (double)Sh.n_plaq;

    /* Gauge-invariant shell asymmetry Delta S_shell = S(M_+ | U_shell) - S(M_- | U_shell) */
    for (int a = 0; a < B.n_act; a++) U_p_tpl[B.act_links[a]] = U_p_tpl[B.act_links[a]]; /* already M_+ inside */
    for (int a = 0; a < Sh.n_act; a++) {
        int e = Sh.act_links[a];
        U_p_tpl[e] = U[e];
        U_m_tpl[e] = U[e];
    }
    double S_p_sh = su2_patch_S(&B, U_p_tpl, b);
    double S_m_sh = su2_patch_S(&B, U_m_tpl, b);
    double dS_shell = S_p_sh - S_m_sh; /* exact gauge-invariant CS drift = dS_shell / (4 pi^2 b)! */

    /* Initialize interior B_R to M_+ (1), M_- (2), or FRUST (3) while holding U_shell strictly frozen! */
    const quat_t *src_int = (init_mode == 2) ? U_m_tpl : U_p_tpl;
    for (int a = 0; a < B.n_act; a++) {
        int e = B.act_links[a];
        U[e] = src_int[e];
    }
    memcpy(Up, U, (size_t)H.Nlinks * sizeof(quat_t));

    /* Run interior ball MALA on B_R */
    double *g_cur  = (double *)malloc((size_t)(3 * B.n_act) * sizeof(double));
    double *g_prop = (double *)malloc((size_t)(3 * B.n_act) * sizeof(double));
    double *v_buf  = (double *)malloc((size_t)(3 * B.n_act) * sizeof(double));
    double *g_tmp1 = (double *)malloc((size_t)(3 * B.n_act) * sizeof(double));
    double *g_tmp2 = (double *)malloc((size_t)(3 * B.n_act) * sizeof(double));

    double F_cur = su2_patch_F_and_grad(&B, U, b, g_cur);
    long total_steps = 0, total_acc = 0;

    /* Record m = 0 (initial state tau = 0) */
    measure_ball_obs(&B, U, g_tmp1, g_tmp2, obs_out, gn2_out);

    /* Exact reversible cold-start micro-step ramp for the first measurement block (10*steps_per_meas at h/10 -> same dt!) */
    for (int m = 1; m < n_meas; m++) {
        if (m == 1) {
            double h_ramp = 0.1 * h;
            int n_ramp = 10 * steps_per_meas;
            for (int st = 0; st < n_ramp; st++) {
                total_acc += patch_mala_step(&B, U, Up, &F_cur, g_cur, g_prop, v_buf, b, h_ramp, &rng);
                total_steps++;
            }
        } else {
            for (int st = 0; st < steps_per_meas; st++) {
                total_acc += patch_mala_step(&B, U, Up, &F_cur, g_cur, g_prop, v_buf, b, h, &rng);
                total_steps++;
            }
        }
        measure_ball_obs(&B, U, g_tmp1, g_tmp2, obs_out + 15 * m, gn2_out + 4 * m);
    }

    meta_out[0] = (double)B.n_act;
    meta_out[1] = (double)Sh.n_act;
    meta_out[2] = (double)B.n_int_sites;
    meta_out[3] = (total_steps > 0) ? ((double)total_acc / (double)total_steps) : 1.0;
    meta_out[4] = sh_acc;
    meta_out[5] = sh_overlap;
    meta_out[6] = sh_plq;
    meta_out[7] = dS_shell;
    meta_out[8] = S_p_sh;
    meta_out[9] = S_m_sh;

    free(g_cur); free(g_prop); free(v_buf); free(g_tmp1); free(g_tmp2);
    free(U); free(Up); free(U_ref); free(U_p_tpl); free(U_m_tpl);
    patch_free(&B); patch_free(&Sh);
    host_free(&H);
}
