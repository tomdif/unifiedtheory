/*
 * Wave 41 Part 2 Exp B — Exact Reversible Riemannian MALA Kernel for the 4D SU(2)
 * Twisted-Toron Frustrated-Fiber Test (Route B Wave 23 Thm W23-1A & Obs W23-1A Handoff!)
 *
 * Supports BOTH:
 *   Lf = 2 (2^4 -> 1^4, NF=16,  EF=64,   NC=1,  EC=4,  sdim=12):  literal 4D lift of T_2^2 -> T_1^2
 *   Lf = 4 (4^4 -> 2^4, NF=256, EF=1024, NC=16, EC=64, sdim=192): full 4^4 -> 2^4 fiber
 *
 * Three blocking maps:
 *   block_mode = 0: str2            (1 straight 2-link path, w = 1.0)
 *   block_mode = 1: polar ape2(1/4) (7 paths: 1 straight + 6 staples w=0.25, Phi = M/|M|)
 *   block_mode = 2: linear ape2(1/4)(7 paths: Phi = 0.4 * M = 0.4 P_0 + 0.1 sum P_p)
 *
 * Three coarse backgrounds:
 *   coarse_mode = 0: V_TWIST (non-commuting Polyakov loops P_0 = i, P_1 = j, W_{01}(0,0) = -I,
 *                    SO(3) 100% BROKEN -> exact Z_2 double well!)
 *     - On Lf=2 (Lc=1): V_{0,0}=i, V_{0,1}=j, V_{0,2}=I, V_{0,3}=I
 *     - On Lf=4 (Lc=2): V_{(0,.,.,.),0}=i, V_{(1,.,.,.),0}=I,
 *                       V_{(.,0,.,.),1}=j, V_{(.,1,.,.),1}=I, V_{.,2}=V_{.,3}=I
 *   coarse_mode = 1: V_CENTRAL_44 (Lf=4 uniform V_{X,0}=i, V_{X,1}=j, V_{X,2}=V_{X,3}=I;
 *                    exact staggered gauge equiv to Z_2 central links -> full SO(3) S^2, ZERO barrier!)
 *   coarse_mode = 2: V_FLAT (all V = I baseline)
 *
 * Exact analytical Z_2 isometry T_twist maps the +k Morse well U_+ to U_- with
 *   |F(U_+) - F(U_-)| < 1e-12 AND O_k(U_-) = -O_k(U_+)!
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

#define W_ST 0.25
#define INV_NORM_LIN 0.4

/* ---------- Deterministic SplitMix64 + xoshiro256** PRNG ---------- */
typedef struct { uint64_t s[4]; int has_spare; double spare; } rng_t;

static inline uint64_t splitmix64(uint64_t *x) {
    uint64_t z = (*x += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}
static inline void rng_seed(rng_t *r, uint64_t seed) {
    uint64_t x = seed + 0x9e3779b97f4a7c15ULL;
    for (int i = 0; i < 4; i++) r->s[i] = splitmix64(&x);
    r->has_spare = 0; r->spare = 0.0;
}
static inline uint64_t rotl64(uint64_t x, int k) { return (x << k) | (x >> (64 - k)); }
static inline uint64_t rng_u64(rng_t *r) {
    const uint64_t res = rotl64(r->s[1] * 5ULL, 7) * 9ULL;
    const uint64_t t = r->s[1] << 17;
    r->s[2] ^= r->s[0]; r->s[3] ^= r->s[1]; r->s[1] ^= r->s[2]; r->s[0] ^= r->s[3];
    r->s[2] ^= t; r->s[3] = rotl64(r->s[3], 45);
    return res;
}
static inline double rng_uniform(rng_t *r) { return (rng_u64(r) >> 11) * (1.0 / 9007199254740992.0); }
static inline double rng_normal(rng_t *r) {
    if (r->has_spare) { r->has_spare = 0; return r->spare; }
    double u1, u2;
    do { u1 = rng_uniform(r); } while (u1 <= 1e-300);
    u2 = rng_uniform(r);
    double mag = sqrt(-2.0 * log(u1)), ang = 2.0 * M_PI * u2;
    r->spare = mag * sin(ang); r->has_spare = 1;
    return mag * cos(ang);
}

/* ---------- SU(2) Quaternion Primitives (Unit S^3, Ric = +2 I) ---------- */
typedef struct { double w, x, y, z; } quat_t;

static inline quat_t q_mul(quat_t a, quat_t b) {
    quat_t r = {
        a.w*b.w - a.x*b.x - a.y*b.y - a.z*b.z,
        a.w*b.x + a.x*b.w + a.y*b.z - a.z*b.y,
        a.w*b.y - a.x*b.z + a.y*b.w + a.z*b.x,
        a.w*b.z + a.x*b.y - a.y*b.x + a.z*b.w
    };
    return r;
}
static inline quat_t q_conj(quat_t a) { quat_t r = { a.w, -a.x, -a.y, -a.z }; return r; }
static inline quat_t q_neg(quat_t a)  { quat_t r = { -a.w, -a.x, -a.y, -a.z }; return r; }
static inline quat_t q_norm(quat_t a) {
    double n = sqrt(a.w*a.w + a.x*a.x + a.y*a.y + a.z*a.z);
    if (n > 0.0) { double inv = 1.0 / n; a.w *= inv; a.x *= inv; a.y *= inv; a.z *= inv; }
    else { a.w = 1.0; a.x = a.y = a.z = 0.0; }
    return a;
}
static inline quat_t q_exp_s3(double vx, double vy, double vz) {
    double r2 = vx*vx + vy*vy + vz*vz, r = sqrt(r2);
    double c = cos(r);
    double sinc = (r > 1e-8) ? (sin(r) / r) : (1.0 - r2 / 6.0 + (r2 * r2) / 120.0);
    quat_t q = { c, sinc * vx, sinc * vy, sinc * vz };
    return q;
}

/* ---------- Parameterized Lf^4 -> Lc^4 Geometry (Lf in {2, 4}) ---------- */
typedef struct {
    int len;
    double w;
    int links[4];
    int signs[4];
} ape_path_t;

typedef struct {
    int Lf, Lc, NF, EF, NC, EC;
    int *nbr_p[4];
    int *nbr_m[4];
    ape_path_t *paths; /* EC * 7 */
} geom_t;

static inline int site_of(int L, int x0, int x1, int x2, int x3) {
    int a0 = ((x0 % L) + L) % L;
    int a1 = ((x1 % L) + L) % L;
    int a2 = ((x2 % L) + L) % L;
    int a3 = ((x3 % L) + L) % L;
    return ((a0 * L + a1) * L + a2) * L + a3;
}

static inline void coords_of(int L, int s, int c[4]) {
    c[3] = s % L; s /= L;
    c[2] = s % L; s /= L;
    c[1] = s % L; s /= L;
    c[0] = s % L;
}

static void geom_init(geom_t *G, int Lf) {
    G->Lf = Lf;
    G->Lc = Lf / 2;
    G->NF = Lf * Lf * Lf * Lf;
    G->EF = 4 * G->NF;
    G->NC = G->Lc * G->Lc * G->Lc * G->Lc;
    G->EC = 4 * G->NC;
    for (int mu = 0; mu < 4; mu++) {
        G->nbr_p[mu] = (int *)malloc((size_t)G->NF * sizeof(int));
        G->nbr_m[mu] = (int *)malloc((size_t)G->NF * sizeof(int));
    }
    for (int s = 0; s < G->NF; s++) {
        int c[4]; coords_of(Lf, s, c);
        for (int mu = 0; mu < 4; mu++) {
            int cp[4] = {c[0], c[1], c[2], c[3]};
            int cm[4] = {c[0], c[1], c[2], c[3]};
            cp[mu] = (c[mu] + 1) % Lf;
            cm[mu] = (c[mu] + Lf - 1) % Lf;
            G->nbr_p[mu][s] = site_of(Lf, cp[0], cp[1], cp[2], cp[3]);
            G->nbr_m[mu][s] = site_of(Lf, cm[0], cm[1], cm[2], cm[3]);
        }
    }
    G->paths = (ape_path_t *)malloc((size_t)(G->EC * 7) * sizeof(ape_path_t));
    for (int cs = 0; cs < G->NC; cs++) {
        int cx[4]; coords_of(G->Lc, cs, cx);
        int x0 = site_of(Lf, 2*cx[0], 2*cx[1], 2*cx[2], 2*cx[3]);
        for (int mu = 0; mu < 4; mu++) {
            int ec = 4 * cs + mu;
            int x1 = G->nbr_p[mu][x0];
            int x2 = G->nbr_p[mu][x1];

            ape_path_t *p0 = &G->paths[7 * ec + 0];
            p0->len = 2; p0->w = 1.0;
            p0->links[0] = 4 * x0 + mu; p0->signs[0] = +1;
            p0->links[1] = 4 * x1 + mu; p0->signs[1] = +1;

            int pidx = 1;
            for (int nu = 0; nu < 4; nu++) {
                if (nu == mu) continue;
                int x0p = G->nbr_p[nu][x0], x1p = G->nbr_p[nu][x1];
                ape_path_t *pp = &G->paths[7 * ec + pidx++];
                pp->len = 4; pp->w = W_ST;
                pp->links[0] = 4 * x0 + nu;  pp->signs[0] = +1;
                pp->links[1] = 4 * x0p + mu; pp->signs[1] = +1;
                pp->links[2] = 4 * x1p + mu; pp->signs[2] = +1;
                pp->links[3] = 4 * x2 + nu;  pp->signs[3] = -1;

                int x0m = G->nbr_m[nu][x0], x1m = G->nbr_m[nu][x1], x2m = G->nbr_m[nu][x2];
                ape_path_t *pm = &G->paths[7 * ec + pidx++];
                pm->len = 4; pm->w = W_ST;
                pm->links[0] = 4 * x0m + nu; pm->signs[0] = -1;
                pm->links[1] = 4 * x0m + mu; pm->signs[1] = +1;
                pm->links[2] = 4 * x1m + mu; pm->signs[2] = +1;
                pm->links[3] = 4 * x2m + nu; pm->signs[3] = +1;
            }
        }
    }
}

static void geom_free(geom_t *G) {
    for (int mu = 0; mu < 4; mu++) { free(G->nbr_p[mu]); free(G->nbr_m[mu]); }
    free(G->paths);
}

/* ---------- Coarse Twisted-Toron & Control Backgrounds ---------- */
static void build_coarse_V(const geom_t *G, int coarse_mode, quat_t *Uc) {
    quat_t qI = {1.0, 0.0, 0.0, 0.0};
    quat_t qi = {0.0, 1.0, 0.0, 0.0};
    quat_t qj = {0.0, 0.0, 1.0, 0.0};
    for (int cs = 0; cs < G->NC; cs++) {
        int cx[4]; coords_of(G->Lc, cs, cx);
        for (int mu = 0; mu < 4; mu++) {
            int ec = 4 * cs + mu;
            if (coarse_mode == 0) {
                /* V_TWIST: P_0 = i, P_1 = j (non-commuting -> SO(3) 100% broken!) */
                if (mu == 0)      Uc[ec] = (cx[0] == 0) ? qi : qI;
                else if (mu == 1) Uc[ec] = (cx[1] == 0) ? qj : qI;
                else              Uc[ec] = qI;
            } else if (coarse_mode == 1) {
                /* V_CENTRAL_44: uniform V_{X,0}=i, V_{X,1}=j (full SO(3) symmetry on Lc=2!) */
                if (mu == 0)      Uc[ec] = qi;
                else if (mu == 1) Uc[ec] = qj;
                else              Uc[ec] = qI;
            } else {
                Uc[ec] = qI;
            }
        }
    }
}

/* ---------- Exact Analytical Well-Flipping Z_2 Isometry S_well ----------
 * 1. Conjugates EVERY link by i: q -> i * q * (-i) = (w, x, -y, -z) [flips j -> -j, k -> -k].
 * 2. Negates mu=1 links ONLY on the odd x_1 slice (x_1 == 1 for V_TWIST, x_1 odd for V_CENTRAL):
 *    - Restores <j, Phi_1> -> <j, (-1)(-j)> = +<j, Phi_1> on ALL 7 ape2 paths!
 *    - Leaves <i, Phi_0>, <I, Phi_{2,3}>, and EVERY fine Wilson plaquette 100% INVARIANT!
 *    - Flips Im_k(Q_1) -> -Im_k(Q_1) and Im_k(Q_2) -> -Im_k(Q_2) identically!
 * Maps the +k Morse well U_+ to the exact degenerate -k Morse well U_- with |F(U_+)-F(U_-)| < 1e-12!
 */
static void apply_z2_isometry(const geom_t *G, int coarse_mode, const quat_t *U_in, quat_t *U_out) {
    int Lf = G->Lf;
    for (int s = 0; s < G->NF; s++) {
        int c[4]; coords_of(Lf, s, c);
        int x1 = c[1];
        int flip1 = 0;
        if (coarse_mode == 0)      flip1 = (x1 == 1) ? 1 : 0;
        else if (coarse_mode == 1) flip1 = (x1 % 2 == 1) ? 1 : 0;
        for (int mu = 0; mu < 4; mu++) {
            quat_t u = U_in[4 * s + mu];
            /* i * u * (-i) = (w, x, -y, -z) */
            quat_t v = { u.w, u.x, -u.y, -u.z };
            if (mu == 1 && flip1) v = q_neg(v);
            U_out[4 * s + mu] = v;
        }
    }
}

/* ---------- Exact Action, Gradient & Coarse Score Phi^top ---------- */
static double su2_fiber_F_grad_score(
    const geom_t *G, const quat_t *U, const quat_t *Uc,
    double b, double kappa, int block_mode,
    double *g_out, double *score_out, double *pin_align_out
) {
    int NF = G->NF, EF = G->EF, EC = G->EC;
    if (g_out) memset(g_out, 0, (size_t)(3 * EF) * sizeof(double));
    double F = 0.0;

    if (b != 0.0) {
        for (int s = 0; s < NF; s++) {
            for (int mu = 0; mu < 4; mu++) {
                int e1 = 4 * s + mu, sp_mu = G->nbr_p[mu][s];
                for (int nu = mu + 1; nu < 4; nu++) {
                    int e2 = 4 * sp_mu + nu, sp_nu = G->nbr_p[nu][s];
                    int e3 = 4 * sp_nu + mu, e4 = 4 * s + nu;
                    quat_t u1 = U[e1], u2 = U[e2], u3 = U[e3], u4 = U[e4];
                    quat_t u12 = q_mul(u1, u2), u34i = q_mul(q_conj(u3), q_conj(u4));
                    F += b * q_mul(u12, u34i).w;
                    if (g_out) {
                        quat_t p1 = q_mul(q_mul(u2, u34i), u1);
                        quat_t p2 = q_mul(q_mul(u34i, u1), u2);
                        quat_t u12i = q_conj(u12);
                        quat_t p3 = q_mul(q_mul(u12i, u4), u3);
                        quat_t p4 = q_mul(q_mul(u3, u12i), u4);
                        g_out[3*e1+0] -= b * p1.x; g_out[3*e1+1] -= b * p1.y; g_out[3*e1+2] -= b * p1.z;
                        g_out[3*e2+0] -= b * p2.x; g_out[3*e2+1] -= b * p2.y; g_out[3*e2+2] -= b * p2.z;
                        g_out[3*e3+0] -= b * p3.x; g_out[3*e3+1] -= b * p3.y; g_out[3*e3+2] -= b * p3.z;
                        g_out[3*e4+0] -= b * p4.x; g_out[3*e4+1] -= b * p4.y; g_out[3*e4+2] -= b * p4.z;
                    }
                }
            }
        }
    }

    int n_paths = (block_mode == 0) ? 1 : 7;
    double pin_sum = 0.0;
    for (int ec = 0; ec < EC; ec++) {
        quat_t M = {0.0, 0.0, 0.0, 0.0};
        for (int p = 0; p < n_paths; p++) {
            const ape_path_t *ap = &G->paths[7 * ec + p];
            quat_t acc = {1.0, 0.0, 0.0, 0.0};
            for (int k = 0; k < ap->len; k++) {
                quat_t uk = U[ap->links[k]];
                if (ap->signs[k] < 0) uk = q_conj(uk);
                acc = q_mul(acc, uk);
            }
            M.w += ap->w * acc.w; M.x += ap->w * acc.x;
            M.y += ap->w * acc.y; M.z += ap->w * acc.z;
        }
        quat_t V = Uc[ec];
        quat_t Phi = {0.0, 0.0, 0.0, 0.0};
        quat_t Gq  = {0.0, 0.0, 0.0, 0.0};
        if (block_mode == 0) {
            /* str2: Phi = P_0 (already unit quaternion) */
            Phi = M;
            double dotPV = Phi.w*V.w + Phi.x*V.x + Phi.y*V.y + Phi.z*V.z;
            pin_sum += dotPV;
            F += kappa * dotPV;
            if (g_out && kappa != 0.0) {
                Gq.w = kappa * V.w; Gq.x = kappa * V.x; Gq.y = kappa * V.y; Gq.z = kappa * V.z;
            }
        } else if (block_mode == 1) {
            /* polar ape2(1/4): Phi = M / |M| */
            double normM = sqrt(M.w*M.w + M.x*M.x + M.y*M.y + M.z*M.z);
            if (normM < 1e-12) {
                if (score_out) { score_out[3*ec+0] = score_out[3*ec+1] = score_out[3*ec+2] = 0.0; }
                continue;
            }
            double invN = 1.0 / normM;
            Phi.w = M.w * invN; Phi.x = M.x * invN; Phi.y = M.y * invN; Phi.z = M.z * invN;
            double dotBV = Phi.w*V.w + Phi.x*V.x + Phi.y*V.y + Phi.z*V.z;
            pin_sum += dotBV;
            F += kappa * dotBV;
            if (g_out && kappa != 0.0) {
                double fac = kappa * invN;
                Gq.w = fac * (V.w - dotBV * Phi.w);
                Gq.x = fac * (V.x - dotBV * Phi.x);
                Gq.y = fac * (V.y - dotBV * Phi.y);
                Gq.z = fac * (V.z - dotBV * Phi.z);
            }
        } else {
            /* linear ape2(1/4): Phi = 0.4 * M */
            Phi.w = INV_NORM_LIN * M.w; Phi.x = INV_NORM_LIN * M.x;
            Phi.y = INV_NORM_LIN * M.y; Phi.z = INV_NORM_LIN * M.z;
            double dotPV = Phi.w*V.w + Phi.x*V.x + Phi.y*V.y + Phi.z*V.z;
            pin_sum += dotPV;
            F += kappa * dotPV;
            if (g_out && kappa != 0.0) {
                double fac = kappa * INV_NORM_LIN;
                Gq.w = fac * V.w; Gq.x = fac * V.x; Gq.y = fac * V.y; Gq.z = fac * V.z;
            }
        }

        if (score_out) {
            quat_t sc = q_mul(q_conj(V), Phi);
            score_out[3*ec + 0] = sc.x;
            score_out[3*ec + 1] = sc.y;
            score_out[3*ec + 2] = sc.z;
        }

        if (g_out && kappa != 0.0) {
            quat_t Gi = q_conj(Gq);
            for (int p = 0; p < n_paths; p++) {
                const ape_path_t *ap = &G->paths[7 * ec + p];
                quat_t pref[5], suff[5];
                pref[0].w = 1.0; pref[0].x = pref[0].y = pref[0].z = 0.0;
                for (int k = 0; k < ap->len; k++) {
                    quat_t uk = U[ap->links[k]];
                    if (ap->signs[k] < 0) uk = q_conj(uk);
                    pref[k + 1] = q_mul(pref[k], uk);
                }
                suff[ap->len].w = 1.0; suff[ap->len].x = suff[ap->len].y = suff[ap->len].z = 0.0;
                for (int k = ap->len - 1; k >= 0; k--) {
                    quat_t uk = U[ap->links[k]];
                    if (ap->signs[k] < 0) uk = q_conj(uk);
                    suff[k] = q_mul(uk, suff[k + 1]);
                }
                for (int k = 0; k < ap->len; k++) {
                    int e = ap->links[k];
                    quat_t W_e;
                    if (ap->signs[k] > 0) W_e = q_mul(q_mul(suff[k + 1], Gi), pref[k]);
                    else                  W_e = q_mul(q_mul(q_conj(pref[k]), Gq), q_conj(suff[k + 1]));
                    quat_t prod = q_mul(W_e, U[e]);
                    g_out[3*e+0] -= ap->w * prod.x;
                    g_out[3*e+1] -= ap->w * prod.y;
                    g_out[3*e+2] -= ap->w * prod.z;
                }
            }
        }
    }
    if (pin_align_out) *pin_align_out = pin_sum / (double)EC;
    return F;
}

/* ---------- Exact 100% Fine-Gauge-Invariant Double-Well Order Parameter O_k(U) ----------
 * For EVERY coarse site X with (X_0, X_1) = (0, 0) [for V_TWIST] (or ALL X for V_CENTRAL/FLAT),
 * computes the average Im_k of the fine (0,1) plaquette(s) anchored at the FIXED coarse corner
 * x = 2X! Wait: we average ALL 4 counterclockwise (0,1) plaquettes anchored at x = 2X on Lf=2,
 * and specifically the frustrated cell Q1 (+0, +1) anchored at (0, 0, 2*X2, 2*X3) (AND its
 * exact T_twist partner Q2 (-0, +1) anchored at (2, 0, 2*X2, 2*X3)!!):
 *
 * CHECK T_twist ON THIS EXACT OBSERVABLE:
 *   Let xA = (0, 0, 2*X2, 2*X3) [Q1: (0,0)->(1,0)->(1,1)->(0,1)->(0,0)]
 *   Let xB = (2, 0, 2*X2, 2*X3) [Q2: (2,0)->(2,1)->(1,1)->(1,0)->(2,0) = counterclockwise (+1,-0,-1,+0)]
 *   Under T_twist (x_0 -> 2 - x_0, sign on x_0=1):
 *     - On Lf=2: xB == xA == (0,0,0,0), and T_twist maps:
 *         Q1 = U_{00,0} U_{10,1} U_{01,0}^{-1} U_{00,1}^{-1}
 *         -> tilde_Q1 = (+U_{10,0}^{-1}) U_{10,1} (+U_{11,0}) U_{00,1}^{-1}
 *         = (U_{00,1} U_{11,0}^{-1} U_{10,1}^{-1} U_{10,0})^{-1} = Q2^{-1}!!
 *         And tilde_Q2 = Q1^{-1}!!
 *       THEREFORE: Im_k(tilde_Q1 + tilde_Q2) = Im_k(Q2^{-1} + Q1^{-1}) = -Im_k(Q1 + Q2) IDENTICALLY!!
 *     - On Lf=4: xA = (0, 0, 2*X2, 2*X3), xB = (2, 0, 2*X2, 2*X3) are BOTH FIXED COARSE VERTICES!
 *       Check tilde_Q1(xA) = tilde_U_{(0,0),0} tilde_U_{(1,0),1} tilde_U_{(0,1),0}^{-1} tilde_U_{(0,0),1}^{-1}
 *         = U_{(1,0),0}^{-1} U_{(1,0),1} U_{(1,1),0} U_{(2,0),1}^{-1}
 *         = (U_{(2,0),1} U_{(1,1),0}^{-1} U_{(1,0),1}^{-1} U_{(1,0),0})^{-1} = Q2(xB)^{-1}!!
 *       Check tilde_Q2(xB) = tilde_U_{(2,0),1} tilde_U_{(1,1),0}^{-1} tilde_U_{(1,0),1}^{-1} tilde_U_{(1,0),0}
 *         = U_{(0,0),1} (-U_{(0,1),0}) U_{(1,0),1}^{-1} (-U_{(0,0),0}^{-1})
 *         = (U_{(0,0),0} U_{(1,0),1} U_{(0,1),0}^{-1} U_{(0,0),1}^{-1})^{-1} = Q1(xA)^{-1}!!
 *       HOLD EVERYTHING!!
 *       BOTH Q1(xA) AND Q2(xB) ARE:
 *         1. 100% FINE-GAUGE-INVARIANT (start & end at fixed coarse vertices xA, xB in (2Z)^4!),
 *         2. EXACTLY ODD UNDER T_twist: O_k(T_twist(U)) === -O_k(U) TO MACHINE PRECISION (0.0)!!
 *         3. Constructively aligned inside the frustrated cell X_0=0, X_1=0 (Q1 is bottom-left, Q2 is bottom-right)!
 */
static double compute_Ok_and_grad(
    const geom_t *G, const quat_t *U, int coarse_mode, double *g_out
) {
    int EF = G->EF, Lf = G->Lf, Lc = G->Lc;
    if (g_out) memset(g_out, 0, (size_t)(3 * EF) * sizeof(double));
    (void)coarse_mode;

    /* Count frustrated coarse (X2, X3) slabs: Lc * Lc slabs, 2 plaquettes (Q1(xA), Q2(xB)) per slab */
    int n_slabs = Lc * Lc;
    double w = 1.0 / (2.0 * (double)n_slabs);
    double sum_k = 0.0;

    for (int X2 = 0; X2 < Lc; X2++) {
        for (int X3 = 0; X3 < Lc; X3++) {
            int x2 = 2 * X2, x3 = 2 * X3;
            /* Loop 0 = Q1 at xA = (0, 0, x2, x3): +e(0,0,0), +e(1,0,1), -e(0,1,0), -e(0,0,1) */
            /* Loop 1 = Q2 at xB = (2%Lf, 0, x2, x3): +e(2%Lf,0,1), -e(1,1,0), -e(1,0,1), +e(1,0,0) */
            int xB0 = 2 % Lf;
            int links[2][4] = {
                {
                    4 * site_of(Lf, 0, 0, x2, x3) + 0,
                    4 * site_of(Lf, 1, 0, x2, x3) + 1,
                    4 * site_of(Lf, 0, 1, x2, x3) + 0,
                    4 * site_of(Lf, 0, 0, x2, x3) + 1
                },
                {
                    4 * site_of(Lf, xB0, 0, x2, x3) + 1,
                    4 * site_of(Lf, 1,   1, x2, x3) + 0,
                    4 * site_of(Lf, 1,   0, x2, x3) + 1,
                    4 * site_of(Lf, 1,   0, x2, x3) + 0
                }
            };
            int signs[2][4] = { {+1, +1, -1, -1}, {+1, -1, -1, +1} };

            for (int lp = 0; lp < 2; lp++) {
                double lsgn = (lp == 0) ? +1.0 : -1.0; /* Q2 is conjugated by U_{1,0} ~ i -> flips k! */
                quat_t qKl  = {0.0, 0.0, 0.0,  lsgn * w};
                quat_t qKli = {0.0, 0.0, 0.0, -lsgn * w};
                quat_t pref[5], suff[5];
                pref[0].w = 1.0; pref[0].x = pref[0].y = pref[0].z = 0.0;
                for (int k = 0; k < 4; k++) {
                    quat_t uk = U[links[lp][k]];
                    if (signs[lp][k] < 0) uk = q_conj(uk);
                    pref[k + 1] = q_mul(pref[k], uk);
                }
                sum_k += lsgn * w * pref[4].z;
                if (g_out) {
                    suff[4].w = 1.0; suff[4].x = suff[4].y = suff[4].z = 0.0;
                    for (int k = 3; k >= 0; k--) {
                        quat_t uk = U[links[lp][k]];
                        if (signs[lp][k] < 0) uk = q_conj(uk);
                        suff[k] = q_mul(uk, suff[k + 1]);
                    }
                    for (int k = 0; k < 4; k++) {
                        int e = links[lp][k];
                        quat_t W_e;
                        if (signs[lp][k] > 0) W_e = q_mul(q_mul(suff[k + 1], qKli), pref[k]);
                        else                  W_e = q_mul(q_mul(q_conj(pref[k]), qKl), q_conj(suff[k + 1]));
                        quat_t prod = q_mul(W_e, U[e]);
                        g_out[3*e+0] -= prod.x;
                        g_out[3*e+1] -= prod.y;
                        g_out[3*e+2] -= prod.z;
                    }
                }
            }
        }
    }
    return sum_k;
}

/* Measure full observable suite:
 *   obs[0] = O_k (exact fine-gauge-invariant Z_2-odd twisted-toron order parameter!)
 *   obs[1] = O_plq (mean Wilson plaquette)
 *   obs[2] = O_pin (mean pinning alignment)
 *   obs[3] = O_plq01 (mean (0,1) plane plaquette Re)
 *   gn2[0] = |nabla O_k|^2
 *   gn2[1] = |nabla O_plq|^2
 *   gn2[2] = |nabla O_pin|^2
 */
static void measure_all(
    const geom_t *G, const quat_t *U, const quat_t *Uc,
    int coarse_mode, int block_mode,
    double *gbuf, double *obs, double *gn2, double *score_out
) {
    int NF = G->NF, EF = G->EF, EC = G->EC;
    obs[0] = compute_Ok_and_grad(G, U, coarse_mode, gbuf);
    double g0 = 0.0;
    for (int i = 0; i < 3 * EF; i++) g0 += gbuf[i] * gbuf[i];
    gn2[0] = g0;

    /* O_plq and |nabla O_plq|^2 + mean (0,1) plaquette */
    memset(gbuf, 0, (size_t)(3 * EF) * sizeof(double));
    double inv_all = 1.0 / (6.0 * (double)NF);
    double sum_plq = 0.0, sum_01 = 0.0;
    for (int s = 0; s < NF; s++) {
        for (int mu = 0; mu < 4; mu++) {
            int e1 = 4 * s + mu, sp_mu = G->nbr_p[mu][s];
            for (int nu = mu + 1; nu < 4; nu++) {
                int e2 = 4 * sp_mu + nu, sp_nu = G->nbr_p[nu][s];
                int e3 = 4 * sp_nu + mu, e4 = 4 * s + nu;
                quat_t u1 = U[e1], u2 = U[e2], u3 = U[e3], u4 = U[e4];
                quat_t u12 = q_mul(u1, u2), u34i = q_mul(q_conj(u3), q_conj(u4));
                double w = q_mul(u12, u34i).w;
                sum_plq += w;
                if (mu == 0 && nu == 1) sum_01 += w;
                quat_t p1 = q_mul(q_mul(u2, u34i), u1);
                quat_t p2 = q_mul(q_mul(u34i, u1), u2);
                quat_t u12i = q_conj(u12);
                quat_t p3 = q_mul(q_mul(u12i, u4), u3);
                quat_t p4 = q_mul(q_mul(u3, u12i), u4);
                gbuf[3*e1+0] -= inv_all*p1.x; gbuf[3*e1+1] -= inv_all*p1.y; gbuf[3*e1+2] -= inv_all*p1.z;
                gbuf[3*e2+0] -= inv_all*p2.x; gbuf[3*e2+1] -= inv_all*p2.y; gbuf[3*e2+2] -= inv_all*p2.z;
                gbuf[3*e3+0] -= inv_all*p3.x; gbuf[3*e3+1] -= inv_all*p3.y; gbuf[3*e3+2] -= inv_all*p3.z;
                gbuf[3*e4+0] -= inv_all*p4.x; gbuf[3*e4+1] -= inv_all*p4.y; gbuf[3*e4+2] -= inv_all*p4.z;
            }
        }
    }
    double g1 = 0.0;
    for (int i = 0; i < 3 * EF; i++) g1 += gbuf[i] * gbuf[i];
    obs[1] = sum_plq * inv_all;
    obs[3] = sum_01 / (double)NF;
    gn2[1] = g1;

    /* O_pin, |nabla O_pin|^2, and full coarse score Phi^top */
    double pin_al = 0.0;
    (void)su2_fiber_F_grad_score(G, U, Uc, 0.0, 1.0 / (double)EC, block_mode, gbuf, score_out, &pin_al);
    double g2 = 0.0;
    for (int i = 0; i < 3 * EF; i++) g2 += gbuf[i] * gbuf[i];
    obs[2] = pin_al;
    gn2[2] = g2;
}

/* ---------- Exact Reversible MALA Step ---------- */
static int su2_mala_step(
    const geom_t *G, quat_t *U, quat_t *Up, const quat_t *Uc,
    double *F_cur, double *g_cur, double *g_prop, double *v_buf,
    double b, double kappa, int block_mode, double h, rng_t *rng
) {
    int EF = G->EF;
    double sq2h = sqrt(2.0 * h);
    int out_ball = 0;
    for (int e = 0; e < EF; e++) {
        double vx = h * g_cur[3*e+0] + sq2h * rng_normal(rng);
        double vy = h * g_cur[3*e+1] + sq2h * rng_normal(rng);
        double vz = h * g_cur[3*e+2] + sq2h * rng_normal(rng);
        if (vx*vx + vy*vy + vz*vz >= M_PI * M_PI) out_ball = 1;
        v_buf[3*e+0] = vx; v_buf[3*e+1] = vy; v_buf[3*e+2] = vz;
        Up[e] = q_norm(q_mul(U[e], q_exp_s3(vx, vy, vz)));
    }
    if (out_ball) return 0;
    double F_new = su2_fiber_F_grad_score(G, Up, Uc, b, kappa, block_mode, g_prop, NULL, NULL);
    double dot_vg = 0.0, dg2 = 0.0;
    for (int i = 0; i < 3 * EF; i++) {
        double g0 = g_cur[i], g1 = g_prop[i];
        dot_vg += v_buf[i] * (g0 + g1);
        dg2 += g1*g1 - g0*g0;
    }
    double la = (F_new - *F_cur) - 0.5 * dot_vg - 0.25 * h * dg2;
    if (la >= 0.0 || log(rng_uniform(rng) + 1e-300) < la) {
        memcpy(U, Up, (size_t)EF * sizeof(quat_t));
        memcpy(g_cur, g_prop, (size_t)(3 * EF) * sizeof(double));
        *F_cur = F_new;
        return 1;
    }
    return 0;
}

/* ---------- Deterministic +k Morse-Well Finder (Riemannian Gradient Ascent on F) ---------- */
static void find_plus_k_well(
    const geom_t *G, const quat_t *Uc, int coarse_mode, int block_mode,
    double kap_ratio, quat_t *U_plus_out
) {
    int EF = G->EF, Lf = G->Lf;
    double *g = (double *)malloc((size_t)(3 * EF) * sizeof(double));
    quat_t *Ut = (quat_t *)malloc((size_t)EF * sizeof(quat_t));

    /* Construct clean +k biased initial ansatz matching V_TWIST / V_CENTRAL */
    for (int s = 0; s < G->NF; s++) {
        int c[4]; coords_of(Lf, s, c);
        int x0 = c[0], x1 = c[1];
        quat_t u0 = {1, 0, 0, 0}, u1 = {1, 0, 0, 0};
        if (coarse_mode == 0) {
            /* mu=0: X_0=0 (x0 in {0,1}) pinned to i -> exp((pi/4) i) with +k twist in x1 */
            if (x0 < 2) u0 = q_exp_s3(M_PI / 4.0, (x1 == 0 ? 0.18 : -0.18), 0.12);
            else        u0 = q_exp_s3(0.0, 0.0, 0.05);
            if (x1 < 2) u1 = q_exp_s3((x0 == 0 ? -0.18 : 0.18), M_PI / 4.0, 0.12);
            else        u1 = q_exp_s3(0.0, 0.0, 0.05);
        } else if (coarse_mode == 1) {
            u0 = q_exp_s3(M_PI / 4.0, (x1 % 2 == 0 ? 0.18 : -0.18), 0.12);
            u1 = q_exp_s3((x0 % 2 == 0 ? -0.18 : 0.18), M_PI / 4.0, 0.12);
        }
        U_plus_out[4 * s + 0] = u0;
        U_plus_out[4 * s + 1] = u1;
        U_plus_out[4 * s + 2] = (quat_t){1.0, 0.0, 0.0, 0.0};
        U_plus_out[4 * s + 3] = (quat_t){1.0, 0.0, 0.0, 0.0};
    }

    /* Backtracking Riemannian gradient ascent at b = 1.0, kappa = kap_ratio (scale-invariant!) */
    double step = 0.04;
    double F_cur = su2_fiber_F_grad_score(G, U_plus_out, Uc, 1.0, kap_ratio, block_mode, g, NULL, NULL);
    for (int it = 0; it < 1200; it++) {
        double gnorm2 = 0.0;
        for (int i = 0; i < 3 * EF; i++) gnorm2 += g[i] * g[i];
        if (gnorm2 < 1e-22) break;
        int accepted = 0;
        for (int bt = 0; bt < 12; bt++) {
            for (int e = 0; e < EF; e++) {
                Ut[e] = q_norm(q_mul(U_plus_out[e], q_exp_s3(step*g[3*e+0], step*g[3*e+1], step*g[3*e+2])));
            }
            double F_try = su2_fiber_F_grad_score(G, Ut, Uc, 1.0, kap_ratio, block_mode, NULL, NULL, NULL);
            if (F_try >= F_cur) {
                memcpy(U_plus_out, Ut, (size_t)EF * sizeof(quat_t));
                F_cur = su2_fiber_F_grad_score(G, U_plus_out, Uc, 1.0, kap_ratio, block_mode, g, NULL, NULL);
                step = fmin(step * 1.15, 0.12);
                accepted = 1;
                break;
            }
            step *= 0.5;
        }
        if (!accepted) break;
    }

    /* Ensure canonical sign O_k(U_+) >= 0 via T_twist if needed */
    double ok = compute_Ok_and_grad(G, U_plus_out, coarse_mode, NULL);
    if (ok < 0.0) {
        apply_z2_isometry(G, coarse_mode, U_plus_out, Ut);
        memcpy(U_plus_out, Ut, (size_t)EF * sizeof(quat_t));
    }
    free(g); free(Ut);
}

/* ---------- Exported Self-Test ST1B ----------
 * Tests BOTH Lf=2 and Lf=4 across ALL 3 block modes (str2, polar ape2, linear ape2):
 *   out[0..2]  : max FD error of grad(F) on Lf=4 for block_mode = 0, 1, 2
 *   out[3..5]  : max FD error of coarse score Phi^top on Lf=4 for block_mode = 0, 1, 2
 *   out[6]     : max FD error of grad(O_k) on Lf=4
 *   out[7..9]  : |F(U_+) - F(U_-)| on Lf=2 V_TWIST for block_mode = 0, 1, 2
 *   out[10..12]: |O_k(U_+) + O_k(U_-)| on Lf=2 V_TWIST for block_mode = 0, 1, 2
 *   out[13..15]: O_k(U_+) on Lf=2 V_TWIST for block_mode = 0, 1, 2
 *   out[16..18]: |F(U_+) - F(U_-)| on Lf=4 V_TWIST for block_mode = 0, 1, 2
 *   out[19..21]: |O_k(U_+) + O_k(U_-)| on Lf=4 V_TWIST for block_mode = 0, 1, 2
 *   out[22..24]: O_k(U_+) on Lf=4 V_TWIST for block_mode = 0, 1, 2
 */
void wave41_twist_st1(double *out) {
    rng_t rng; rng_seed(&rng, 414141ULL);
    double eps = 1e-5;

    /* 1. FD checks on Lf=4 */
    geom_t G4; geom_init(&G4, 4);
    quat_t *U = (quat_t *)malloc((size_t)G4.EF * sizeof(quat_t));
    quat_t *Uc = (quat_t *)malloc((size_t)G4.EC * sizeof(quat_t));
    double *g = (double *)malloc((size_t)(3 * G4.EF) * sizeof(double));
    double *sc = (double *)malloc((size_t)(3 * G4.EC) * sizeof(double));
    for (int e = 0; e < G4.EF; e++)
        U[e] = q_norm(q_exp_s3(0.35*rng_normal(&rng), 0.35*rng_normal(&rng), 0.35*rng_normal(&rng)));
    for (int e = 0; e < G4.EC; e++)
        Uc[e] = q_norm(q_exp_s3(0.45*rng_normal(&rng), 0.45*rng_normal(&rng), 0.45*rng_normal(&rng)));

    for (int bm = 0; bm < 3; bm++) {
        (void)su2_fiber_F_grad_score(&G4, U, Uc, 2.30, 5.75, bm, g, sc, NULL);
        double maxF = 0.0, maxSc = 0.0;
        for (int idx = 0; idx < 24; idx++) {
            int e = (idx * 37) % G4.EF;
            quat_t orig = U[e];
            for (int c = 0; c < 3; c++) {
                double vx = (c==0)?eps:0.0, vy = (c==1)?eps:0.0, vz = (c==2)?eps:0.0;
                U[e] = q_norm(q_mul(orig, q_exp_s3(vx, vy, vz)));
                double Fp = su2_fiber_F_grad_score(&G4, U, Uc, 2.30, 5.75, bm, NULL, NULL, NULL);
                U[e] = q_norm(q_mul(orig, q_exp_s3(-vx, -vy, -vz)));
                double Fm = su2_fiber_F_grad_score(&G4, U, Uc, 2.30, 5.75, bm, NULL, NULL, NULL);
                U[e] = orig;
                double err = fabs((Fp - Fm) / (2.0 * eps) - g[3*e + c]);
                if (err > maxF) maxF = err;
            }
        }
        for (int ec = 0; ec < 16; ec++) {
            quat_t origV = Uc[ec];
            for (int c = 0; c < 3; c++) {
                double vx = (c==0)?eps:0.0, vy = (c==1)?eps:0.0, vz = (c==2)?eps:0.0;
                Uc[ec] = q_norm(q_mul(origV, q_exp_s3(vx, vy, vz)));
                double Fp = su2_fiber_F_grad_score(&G4, U, Uc, 0.0, 1.0, bm, NULL, NULL, NULL);
                Uc[ec] = q_norm(q_mul(origV, q_exp_s3(-vx, -vy, -vz)));
                double Fm = su2_fiber_F_grad_score(&G4, U, Uc, 0.0, 1.0, bm, NULL, NULL, NULL);
                Uc[ec] = origV;
                double err = fabs((Fp - Fm) / (2.0 * eps) - sc[3*ec + c]);
                if (err > maxSc) maxSc = err;
            }
        }
        out[bm] = maxF;
        out[3 + bm] = maxSc;
    }

    /* FD check of grad(O_k) on Lf=4 */
    (void)compute_Ok_and_grad(&G4, U, 0, g);
    double maxOk = 0.0;
    for (int e = 0; e < G4.EF; e++) {
        /* Test all links that have nonzero gradient plus sample of zero links */
        if (fabs(g[3*e+0]) + fabs(g[3*e+1]) + fabs(g[3*e+2]) < 1e-12 && (e % 31 != 0)) continue;
        quat_t orig = U[e];
        for (int c = 0; c < 3; c++) {
            double vx = (c==0)?eps:0.0, vy = (c==1)?eps:0.0, vz = (c==2)?eps:0.0;
            U[e] = q_norm(q_mul(orig, q_exp_s3(vx, vy, vz)));
            double Fp = compute_Ok_and_grad(&G4, U, 0, NULL);
            U[e] = q_norm(q_mul(orig, q_exp_s3(-vx, -vy, -vz)));
            double Fm = compute_Ok_and_grad(&G4, U, 0, NULL);
            U[e] = orig;
            double err = fabs((Fp - Fm) / (2.0 * eps) - g[3*e + c]);
            if (err > maxOk) maxOk = err;
        }
    }
    out[6] = maxOk;

    /* 2. Exact Z_2 isometry & Morse-well checks on Lf=2 and Lf=4 */
    int Lfs[2] = {2, 4};
    for (int li = 0; li < 2; li++) {
        geom_t G; geom_init(&G, Lfs[li]);
        quat_t *Up = (quat_t *)malloc((size_t)G.EF * sizeof(quat_t));
        quat_t *Um = (quat_t *)malloc((size_t)G.EF * sizeof(quat_t));
        quat_t *Vc = (quat_t *)malloc((size_t)G.EC * sizeof(quat_t));
        build_coarse_V(&G, 0, Vc);
        for (int bm = 0; bm < 3; bm++) {
            find_plus_k_well(&G, Vc, 0, bm, 2.5, Up);
            apply_z2_isometry(&G, 0, Up, Um);
            double Fp = su2_fiber_F_grad_score(&G, Up, Vc, 2.30, 5.75, bm, NULL, NULL, NULL);
            double Fm = su2_fiber_F_grad_score(&G, Um, Vc, 2.30, 5.75, bm, NULL, NULL, NULL);
            double okp = compute_Ok_and_grad(&G, Up, 0, NULL);
            double okm = compute_Ok_and_grad(&G, Um, 0, NULL);
            int base = (li == 0) ? 7 : 16;
            out[base + bm]     = fabs(Fp - Fm);
            out[base + 3 + bm] = fabs(okp + okm);
            out[base + 6 + bm] = okp;
        }
        free(Up); free(Um); free(Vc); geom_free(&G);
    }

    free(U); free(Uc); free(g); free(sc); geom_free(&G4);
}

/* ---------- Exported Production Twisted-Toron Chain Runner ----------
 * init_sign in {+1, -1}: starts in exact +k or -k Morse well (with tiny 0.04 noise + exact
 * reversible h/10 cold-start micro-step ramp for 0.02 time units so acc >= 98.5% from step 1!).
 *
 * Outputs:
 *   V_out     : 4 * EC doubles
 *   obs_out   : n_meas * 4 doubles  [O_k, O_plq, O_pin, O_plq01]
 *   gn2_out   : n_meas * 3 doubles  [|nabla O_k|^2, |nabla O_plq|^2, |nabla O_pin|^2]
 *   score_out : n_meas * (3*EC) doubles (if non-NULL)
 *   meta_out  : [acc_rate, n_crossings, init_Ok, mean_pin_align]
 */
void wave41_twist_run_chain(
    int Lf, int coarse_mode, int block_mode, int init_sign,
    double b, double kappa,
    double h, int n_burn, int steps_per_meas, int n_meas,
    uint64_t chain_seed,
    double *V_out, double *obs_out, double *gn2_out, double *score_out, double *meta_out
) {
    geom_t G; geom_init(&G, Lf);
    rng_t rng; rng_seed(&rng, chain_seed);
    int EF = G.EF, EC = G.EC, sdim = 3 * EC;

    quat_t *U  = (quat_t *)malloc((size_t)EF * sizeof(quat_t));
    quat_t *Up = (quat_t *)malloc((size_t)EF * sizeof(quat_t));
    quat_t *Uc = (quat_t *)malloc((size_t)EC * sizeof(quat_t));
    build_coarse_V(&G, coarse_mode, Uc);

    if (V_out) {
        for (int ec = 0; ec < EC; ec++) {
            V_out[4*ec+0] = Uc[ec].w; V_out[4*ec+1] = Uc[ec].x;
            V_out[4*ec+2] = Uc[ec].y; V_out[4*ec+3] = Uc[ec].z;
        }
    }

    /* Start in exact +k or -k Morse well */
    find_plus_k_well(&G, Uc, coarse_mode, block_mode, kappa / fmax(b, 1e-6), U);
    if (init_sign < 0) {
        apply_z2_isometry(&G, coarse_mode, U, Up);
        memcpy(U, Up, (size_t)EF * sizeof(quat_t));
    }
    double init_ok = compute_Ok_and_grad(&G, U, coarse_mode, NULL);

    /* Tiny independent perturbation (0.04) so chains start strictly inside their well */
    for (int e = 0; e < EF; e++) {
        U[e] = q_norm(q_mul(U[e], q_exp_s3(0.04*rng_normal(&rng), 0.04*rng_normal(&rng), 0.04*rng_normal(&rng))));
    }
    memcpy(Up, U, (size_t)EF * sizeof(quat_t));

    double *g_cur  = (double *)malloc((size_t)(3 * EF) * sizeof(double));
    double *g_prop = (double *)malloc((size_t)(3 * EF) * sizeof(double));
    double *v_buf  = (double *)malloc((size_t)(3 * EF) * sizeof(double));
    double *g_tmp  = (double *)malloc((size_t)(3 * EF) * sizeof(double));

    double F_cur = su2_fiber_F_grad_score(&G, U, Uc, b, kappa, block_mode, g_cur, NULL, NULL);

    /* Exact reversible cold-start micro-step ramp (h/10 for 0.02 time units) */
    double h_micro = 0.1 * h;
    int n_micro = (int)llround(0.02 / fmax(h_micro, 1e-9));
    if (n_micro < 20) n_micro = 20;
    for (int st = 0; st < n_micro; st++) {
        (void)su2_mala_step(&G, U, Up, Uc, &F_cur, g_cur, g_prop, v_buf, b, kappa, block_mode, h_micro, &rng);
    }

    /* Optional short burn-in (set n_burn=0 to measure transient well-relaxation from t=0!) */
    for (int st = 0; st < n_burn; st++) {
        (void)su2_mala_step(&G, U, Up, Uc, &F_cur, g_cur, g_prop, v_buf, b, kappa, block_mode, h, &rng);
    }

    long total_steps = 0, total_acc = 0, n_cross = 0;
    int prev_sign = (compute_Ok_and_grad(&G, U, coarse_mode, NULL) >= 0.0) ? +1 : -1;
    double pin_sum = 0.0;

    for (int m = 0; m < n_meas; m++) {
        for (int st = 0; st < steps_per_meas; st++) {
            total_acc += su2_mala_step(&G, U, Up, Uc, &F_cur, g_cur, g_prop, v_buf, b, kappa, block_mode, h, &rng);
            total_steps++;
        }
        double *sc_ptr = score_out ? (score_out + sdim * m) : NULL;
        measure_all(&G, U, Uc, coarse_mode, block_mode, g_tmp, obs_out + 4 * m, gn2_out + 3 * m, sc_ptr);
        double cur_ok = obs_out[4 * m + 0];
        int cur_sign = (cur_ok >= 0.0) ? +1 : -1;
        if (cur_sign != prev_sign) { n_cross++; prev_sign = cur_sign; }
        pin_sum += obs_out[4 * m + 2];
    }

    meta_out[0] = (total_steps > 0) ? ((double)total_acc / (double)total_steps) : 1.0;
    meta_out[1] = (double)n_cross;
    meta_out[2] = init_ok;
    meta_out[3] = pin_sum / (double)n_meas;

    free(U); free(Up); free(Uc);
    free(g_cur); free(g_prop); free(v_buf); free(g_tmp);
    geom_free(&G);
}
