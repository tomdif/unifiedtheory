/*
 * Wave 39 Part 2 Exp B — Exact Reversible Riemannian MALA Kernel for the
 * 4^4 -> 2^4 Multi-Scale ape2(1/4) Pinned Fine Fiber (Supporting Route B Wave 22 Track Omega-1!)
 *
 * Fine lattice: 4^4 (256 sites, 1024 links).
 * Coarse lattice: 2^4 (16 sites, 64 coarse edges e_c = (X, mu)).
 * Pinning log-weight (fixed U_coarse on 2^4):
 *   F_total(U; U_coarse) = b * sum_{p in 4^4} chi(U_p) + kappa * sum_{e_c in 2^4} chi(B_{e_c}(U) U_coarse(e_c)^{-1})
 * where B_{e_c}(U) = Proj_G(M_{e_c}(U)) is the exact polar-projected ape2(w_st=0.25) 7-path block link!
 *
 * Groups: grp=0 SU(2) (S^3), grp=1 U(1) (S^1), grp=2 TRUE O(2) = U(1) rtimes Z_2.
 * Compiles cleanly with: clang -O3 -Wall -Wextra -Werror -shared -fPIC
 */

#include <math.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846264338327950288
#endif

#define LF 4
#define NF 256
#define EF 1024
#define LC 2
#define NC 16
#define EC 64
#define W_ST 0.25

/* ---------- PRNG ---------- */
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

/* ---------- Group Primitives ---------- */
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
static inline double wrap_pi(double a) {
    a = fmod(a + M_PI, 2.0 * M_PI);
    if (a < 0.0) a += 2.0 * M_PI;
    return a - M_PI;
}

typedef struct { int s; double th; } o2_t;
static inline o2_t o2_mul(o2_t a, o2_t b) {
    o2_t r = { a.s ^ b.s, wrap_pi((b.s ? -a.th : a.th) + b.th) };
    return r;
}
static inline o2_t o2_inv(o2_t a) {
    o2_t r = { a.s, wrap_pi(a.s ? a.th : -a.th) };
    return r;
}

/* ---------- 4^4 Fine & 2^4 Coarse Indexing ---------- */
static inline int f_site(int t, int x, int y, int z) {
    return (((t & 3) * 4 + (x & 3)) * 4 + (y & 3)) * 4 + (z & 3);
}
static inline int c_site(int t, int x, int y, int z) {
    return (((t & 1) * 2 + (x & 1)) * 2 + (y & 1)) * 2 + (z & 1);
}
static inline int f_shift(int s, int dir, int delta) {
    int c[4] = { (s >> 6) & 3, (s >> 4) & 3, (s >> 2) & 3, s & 3 };
    c[dir] = (c[dir] + delta + 4) & 3;
    return f_site(c[0], c[1], c[2], c[3]);
}
static inline int c_shift(int s, int dir, int delta) {
    int c[4] = { (s >> 3) & 1, (s >> 2) & 1, (s >> 1) & 1, s & 1 };
    c[dir] = (c[dir] + delta + 2) & 1;
    return c_site(c[0], c[1], c[2], c[3]);
}

/* Precomputed ape2 path table for all 64 coarse edges:
 * Each coarse edge ec = 4*X + mu has 7 paths:
 *   path 0: len=2, w=1.0,  links=[e(x0,mu), e(x1,mu)], signs=[+1, +1]
 *   paths 1..6: len=4, w=W_ST, transverse staples in +-nu (nu != mu) */
typedef struct {
    int len;
    double w;
    int links[4];
    int signs[4];
} ape_path_t;

typedef struct {
    ape_path_t paths[EC][7];
    int link_is_pinned[EF]; /* 1 if link appears in any ape2 path, 0 if unpinned core */
} ape_geom_t;

static void ape_geom_init(ape_geom_t *G) {
    memset(G->link_is_pinned, 0, sizeof(G->link_is_pinned));
    for (int cs = 0; cs < NC; cs++) {
        int cx[4] = { (cs >> 3) & 1, (cs >> 2) & 1, (cs >> 1) & 1, cs & 1 };
        int x0 = f_site(2 * cx[0], 2 * cx[1], 2 * cx[2], 2 * cx[3]);
        for (int mu = 0; mu < 4; mu++) {
            int ec = 4 * cs + mu;
            int x1 = f_shift(x0, mu, +1);
            int x2 = f_shift(x1, mu, +1);

            /* Path 0: straight 2-link */
            ape_path_t *p0 = &G->paths[ec][0];
            p0->len = 2; p0->w = 1.0;
            p0->links[0] = 4 * x0 + mu; p0->signs[0] = +1;
            p0->links[1] = 4 * x1 + mu; p0->signs[1] = +1;

            int pidx = 1;
            for (int nu = 0; nu < 4; nu++) {
                if (nu == mu) continue;
                /* +nu staple: U(x0,nu) U(x0+nu,mu) U(x1+nu,mu) U(x2,nu)^-1 */
                int x0p = f_shift(x0, nu, +1);
                int x1p = f_shift(x1, nu, +1);
                ape_path_t *pp = &G->paths[ec][pidx++];
                pp->len = 4; pp->w = W_ST;
                pp->links[0] = 4 * x0 + nu;  pp->signs[0] = +1;
                pp->links[1] = 4 * x0p + mu; pp->signs[1] = +1;
                pp->links[2] = 4 * x1p + mu; pp->signs[2] = +1;
                pp->links[3] = 4 * x2 + nu;  pp->signs[3] = -1;

                /* -nu staple: U(x0-nu,nu)^-1 U(x0-nu,mu) U(x1-nu,mu) U(x2-nu,nu) */
                int x0m = f_shift(x0, nu, -1);
                int x1m = f_shift(x1, nu, -1);
                int x2m = f_shift(x2, nu, -1);
                ape_path_t *pm = &G->paths[ec][pidx++];
                pm->len = 4; pm->w = W_ST;
                pm->links[0] = 4 * x0m + nu; pm->signs[0] = -1;
                pm->links[1] = 4 * x0m + mu; pm->signs[1] = +1;
                pm->links[2] = 4 * x1m + mu; pm->signs[2] = +1;
                pm->links[3] = 4 * x2m + nu; pm->signs[3] = +1;
            }
            for (int p = 0; p < 7; p++) {
                for (int k = 0; k < G->paths[ec][p].len; k++) {
                    G->link_is_pinned[G->paths[ec][p].links[k]] = 1;
                }
            }
        }
    }
}

/* ---------- Exact Total Action & Gradient (Bare Wilson + Polar-Projected ape2(1/4) Pin!) ---------- */
static double su2_fiber_F_and_grad(
    const ape_geom_t *AG, const quat_t *U, const quat_t *Uc,
    double b, double kappa, double *g_out, double *pin_align_out
) {
    memset(g_out, 0, (size_t)(3 * EF) * sizeof(double));
    double F = 0.0;

    /* 1. Bare 4^4 Wilson action */
    for (int s = 0; s < NF; s++) {
        for (int mu = 0; mu < 4; mu++) {
            int e1 = 4 * s + mu;
            int sp_mu = f_shift(s, mu, +1);
            for (int nu = mu + 1; nu < 4; nu++) {
                int e2 = 4 * sp_mu + nu;
                int sp_nu = f_shift(s, nu, +1);
                int e3 = 4 * sp_nu + mu;
                int e4 = 4 * s + nu;
                quat_t u1 = U[e1], u2 = U[e2], u3 = U[e3], u4 = U[e4];
                quat_t u12 = q_mul(u1, u2);
                quat_t u34i = q_mul(q_conj(u3), q_conj(u4));
                F += b * q_mul(u12, u34i).w;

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

    /* 2. Polar-projected ape2(1/4) pinning: F_pin = kappa * sum_{ec} <M_ec / |M_ec|, V_ec> */
    double pin_sum = 0.0;
    for (int ec = 0; ec < EC; ec++) {
        quat_t M = {0.0, 0.0, 0.0, 0.0};
        quat_t Pvals[7];
        for (int p = 0; p < 7; p++) {
            const ape_path_t *ap = &AG->paths[ec][p];
            quat_t acc = {1.0, 0.0, 0.0, 0.0};
            for (int k = 0; k < ap->len; k++) {
                quat_t uk = U[ap->links[k]];
                if (ap->signs[k] < 0) uk = q_conj(uk);
                acc = q_mul(acc, uk);
            }
            Pvals[p] = acc;
            M.w += ap->w * acc.w; M.x += ap->w * acc.x;
            M.y += ap->w * acc.y; M.z += ap->w * acc.z;
        }
        double normM = sqrt(M.w*M.w + M.x*M.x + M.y*M.y + M.z*M.z);
        if (normM < 1e-12) continue;
        double invN = 1.0 / normM;
        quat_t B = { M.w * invN, M.x * invN, M.y * invN, M.z * invN };
        quat_t V = Uc[ec];
        double dotBV = B.w*V.w + B.x*V.x + B.y*V.y + B.z*V.z;
        pin_sum += dotBV;
        F += kappa * dotBV;

        /* G_ec = (kappa / |M|) * (V - <B, V> B) */
        double fac = kappa * invN;
        quat_t G = {
            fac * (V.w - dotBV * B.w),
            fac * (V.x - dotBV * B.x),
            fac * (V.y - dotBV * B.y),
            fac * (V.z - dotBV * B.z)
        };
        quat_t Gi = q_conj(G);

        for (int p = 0; p < 7; p++) {
            const ape_path_t *ap = &AG->paths[ec][p];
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
                if (ap->signs[k] > 0) {
                    /* Re((C * G^dag * A) * U_e) */
                    W_e = q_mul(q_mul(suff[k + 1], Gi), pref[k]);
                } else {
                    /* Re((A^dag * G * C^dag) * U_e) */
                    W_e = q_mul(q_mul(q_conj(pref[k]), G), q_conj(suff[k + 1]));
                }
                quat_t prod = q_mul(W_e, U[e]);
                g_out[3*e+0] -= ap->w * prod.x;
                g_out[3*e+1] -= ap->w * prod.y;
                g_out[3*e+2] -= ap->w * prod.z;
            }
        }
        (void)Pvals;
    }
    if (pin_align_out) *pin_align_out = pin_sum / (double)EC;
    return F;
}

static double u1_fiber_F_and_grad(
    const ape_geom_t *AG, const double *U, const double *Uc,
    double b, double kappa, double *g_out, double *pin_align_out
) {
    memset(g_out, 0, (size_t)EF * sizeof(double));
    double F = 0.0;
    for (int s = 0; s < NF; s++) {
        for (int mu = 0; mu < 4; mu++) {
            int e1 = 4 * s + mu, sp_mu = f_shift(s, mu, +1);
            for (int nu = mu + 1; nu < 4; nu++) {
                int e2 = 4 * sp_mu + nu, sp_nu = f_shift(s, nu, +1);
                int e3 = 4 * sp_nu + mu, e4 = 4 * s + nu;
                double tp = U[e1] + U[e2] - U[e3] - U[e4];
                F += b * cos(tp);
                double ds = b * sin(tp);
                g_out[e1] -= ds; g_out[e2] -= ds; g_out[e3] += ds; g_out[e4] += ds;
            }
        }
    }
    double pin_sum = 0.0;
    for (int ec = 0; ec < EC; ec++) {
        double Mx = 0.0, My = 0.0, thP[7];
        for (int p = 0; p < 7; p++) {
            const ape_path_t *ap = &AG->paths[ec][p];
            double ang = 0.0;
            for (int k = 0; k < ap->len; k++) ang += (double)ap->signs[k] * U[ap->links[k]];
            thP[p] = ang;
            Mx += ap->w * cos(ang);
            My += ap->w * sin(ang);
        }
        double normM = sqrt(Mx * Mx + My * My);
        if (normM < 1e-12) continue;
        double invN = 1.0 / normM;
        double Bx = Mx * invN, By = My * invN;
        double Vx = cos(Uc[ec]), Vy = sin(Uc[ec]);
        double dotBV = Bx * Vx + By * Vy;
        pin_sum += dotBV;
        F += kappa * dotBV;

        double fac = kappa * invN;
        double Gx = fac * (Vx - dotBV * Bx);
        double Gy = fac * (Vy - dotBV * By);
        for (int p = 0; p < 7; p++) {
            const ape_path_t *ap = &AG->paths[ec][p];
            double dphi = ap->w * (-Gx * sin(thP[p]) + Gy * cos(thP[p]));
            for (int k = 0; k < ap->len; k++) {
                g_out[ap->links[k]] += (double)ap->signs[k] * dphi;
            }
        }
    }
    if (pin_align_out) *pin_align_out = pin_sum / (double)EC;
    return F;
}

static double o2_fiber_F_and_grad(
    const ape_geom_t *AG, const o2_t *U, const o2_t *Uc,
    double b, double kappa, double *g_out, double *pin_align_out
) {
    memset(g_out, 0, (size_t)EF * sizeof(double));
    double F = 0.0;
    for (int s = 0; s < NF; s++) {
        for (int mu = 0; mu < 4; mu++) {
            int e1 = 4 * s + mu, sp_mu = f_shift(s, mu, +1);
            for (int nu = mu + 1; nu < 4; nu++) {
                int e2 = 4 * sp_mu + nu, sp_nu = f_shift(s, nu, +1);
                int e3 = 4 * sp_nu + mu, e4 = 4 * s + nu;
                o2_t u1 = U[e1], u2 = U[e2], u3 = U[e3], u4 = U[e4];
                if ((u1.s ^ u2.s ^ u3.s ^ u4.s) != 0) continue;
                o2_t u12 = o2_mul(u1, u2), u34i = o2_mul(o2_inv(u3), o2_inv(u4));
                F += b * cos(o2_mul(u12, u34i).th);
                g_out[e1] -= b * sin(o2_mul(o2_mul(u2, u34i), u1).th);
                g_out[e2] -= b * sin(o2_mul(o2_mul(u34i, u1), u2).th);
                o2_t u12i = o2_inv(u12);
                g_out[e3] -= b * sin(o2_mul(o2_mul(u12i, u4), u3).th);
                g_out[e4] -= b * sin(o2_mul(o2_mul(u3, u12i), u4).th);
            }
        }
    }
    double pin_sum = 0.0;
    for (int ec = 0; ec < EC; ec++) {
        double Mpx = 0.0, Mpy = 0.0, Mmx = 0.0, Mmy = 0.0;
        o2_t Pvals[7];
        for (int p = 0; p < 7; p++) {
            const ape_path_t *ap = &AG->paths[ec][p];
            o2_t acc = {0, 0.0};
            for (int k = 0; k < ap->len; k++) {
                o2_t uk = U[ap->links[k]];
                if (ap->signs[k] < 0) uk = o2_inv(uk);
                acc = o2_mul(acc, uk);
            }
            Pvals[p] = acc;
            if (acc.s == 0) { Mpx += ap->w * cos(acc.th); Mpy += ap->w * sin(acc.th); }
            else { Mmx += ap->w * cos(acc.th); Mmy += ap->w * sin(acc.th); }
        }
        double rp = sqrt(Mpx*Mpx + Mpy*Mpy), rm = sqrt(Mmx*Mmx + Mmy*Mmy);
        int bs = (rp >= rm) ? 0 : 1;
        double normM = (bs == 0) ? rp : rm;
        if (normM < 1e-12) continue;
        if (bs != Uc[ec].s) continue; /* Tr(C R_th) == 0 -> zero pinning weight & gradient */
        double invN = 1.0 / normM;
        double Bx = ((bs == 0) ? Mpx : Mmx) * invN;
        double By = ((bs == 0) ? Mpy : Mmy) * invN;
        double Vx = cos(Uc[ec].th), Vy = sin(Uc[ec].th);
        double dotBV = Bx * Vx + By * Vy;
        pin_sum += dotBV;
        F += kappa * dotBV;

        double fac = kappa * invN;
        double Gx = fac * (Vx - dotBV * Bx);
        double Gy = fac * (Vy - dotBV * By);
        for (int p = 0; p < 7; p++) {
            if (Pvals[p].s != bs) continue;
            const ape_path_t *ap = &AG->paths[ec][p];
            double dphi = ap->w * (-Gx * sin(Pvals[p].th) + Gy * cos(Pvals[p].th));
            /* Suffix parity s_C for link k in path p */
            int suff_s[5];
            suff_s[ap->len] = 0;
            for (int k = ap->len - 1; k >= 0; k--) suff_s[k] = U[ap->links[k]].s ^ suff_s[k + 1];
            for (int k = 0; k < ap->len; k++) {
                int e = ap->links[k];
                int sc = suff_s[k + 1];
                double dth = (ap->signs[k] > 0)
                    ? (sc ? -1.0 : +1.0)
                    : ((U[e].s ^ sc) ? +1.0 : -1.0);
                g_out[e] += dth * dphi;
            }
        }
    }
    if (pin_align_out) *pin_align_out = pin_sum / (double)EC;
    return F;
}

/* ---------- Fine-Fiber Observables & Exact |nabla O|^2 ----------
 * obs[0] = O_plq_fine  : mean chi(U_p) over all 1536 fine plaquettes
 * obs[1] = O_pin       : mean chi(B_ec(U) U_coarse(ec)^-1) over all 64 coarse pins
 * obs[2] = O_unpin_plq : mean chi(U_p) over fine plaquettes containing at least 2 unpinned links!
 * obs[3..6] = P0, P1, P2, P3 : 4D Polyakov loops on 4^4 (length 4 along each axis mu=0..3)
 * gn2[0..3] = exact |nabla O_plq_fine|^2, |nabla O_pin|^2, |nabla O_unpin_plq|^2, mean |nabla P_mu|^2
 */
static void measure_fiber_obs(
    int grp, const ape_geom_t *AG, const void *U_void, const void *Uc_void,
    double *g1, double *g2, double *obs, double *gn2, double *alice_out
) {
    int dim = (grp == 0) ? 3 : 1;
    memset(g1, 0, (size_t)(dim * EF) * sizeof(double));
    memset(g2, 0, (size_t)(dim * EF) * sizeof(double));

    double inv_all = 1.0 / (6.0 * (double)NF);
    /* Count unpinned-rich plaquettes (>= 2 unpinned links) */
    int n_unp = 0;
    for (int s = 0; s < NF; s++) {
        for (int mu = 0; mu < 4; mu++) {
            int e1 = 4*s+mu, sp_mu = f_shift(s, mu, +1);
            for (int nu = mu + 1; nu < 4; nu++) {
                int e2 = 4*sp_mu+nu, sp_nu = f_shift(s, nu, +1);
                int e3 = 4*sp_nu+mu, e4 = 4*s+nu;
                int unp_cnt = (1 - AG->link_is_pinned[e1]) + (1 - AG->link_is_pinned[e2])
                            + (1 - AG->link_is_pinned[e3]) + (1 - AG->link_is_pinned[e4]);
                if (unp_cnt >= 2) n_unp++;
            }
        }
    }
    double inv_unp = 1.0 / (double)n_unp;
    double sum_plq = 0.0, sum_unp = 0.0;
    int alice_cnt = 0;

    if (grp == 0) {
        const quat_t *U = (const quat_t *)U_void;
        const quat_t *Uc = (const quat_t *)Uc_void;
        for (int s = 0; s < NF; s++) {
            for (int mu = 0; mu < 4; mu++) {
                int e1 = 4*s+mu, sp_mu = f_shift(s, mu, +1);
                for (int nu = mu + 1; nu < 4; nu++) {
                    int e2 = 4*sp_mu+nu, sp_nu = f_shift(s, nu, +1);
                    int e3 = 4*sp_nu+mu, e4 = 4*s+nu;
                    int is_u = ((4 - AG->link_is_pinned[e1] - AG->link_is_pinned[e2]
                                    - AG->link_is_pinned[e3] - AG->link_is_pinned[e4]) >= 2) ? 1 : 0;
                    quat_t u1 = U[e1], u2 = U[e2], u3 = U[e3], u4 = U[e4];
                    quat_t u12 = q_mul(u1, u2), u34i = q_mul(q_conj(u3), q_conj(u4));
                    double w = q_mul(u12, u34i).w;
                    sum_plq += w;
                    if (is_u) sum_unp += w;
                    quat_t p1 = q_mul(q_mul(u2, u34i), u1);
                    quat_t p2 = q_mul(q_mul(u34i, u1), u2);
                    quat_t u12i = q_conj(u12);
                    quat_t p3 = q_mul(q_mul(u12i, u4), u3);
                    quat_t p4 = q_mul(q_mul(u3, u12i), u4);
                    g1[3*e1+0] -= inv_all*p1.x; g1[3*e1+1] -= inv_all*p1.y; g1[3*e1+2] -= inv_all*p1.z;
                    g1[3*e2+0] -= inv_all*p2.x; g1[3*e2+1] -= inv_all*p2.y; g1[3*e2+2] -= inv_all*p2.z;
                    g1[3*e3+0] -= inv_all*p3.x; g1[3*e3+1] -= inv_all*p3.y; g1[3*e3+2] -= inv_all*p3.z;
                    g1[3*e4+0] -= inv_all*p4.x; g1[3*e4+1] -= inv_all*p4.y; g1[3*e4+2] -= inv_all*p4.z;
                    if (is_u) {
                        g2[3*e1+0] -= inv_unp*p1.x; g2[3*e1+1] -= inv_unp*p1.y; g2[3*e1+2] -= inv_unp*p1.z;
                        g2[3*e2+0] -= inv_unp*p2.x; g2[3*e2+1] -= inv_unp*p2.y; g2[3*e2+2] -= inv_unp*p2.z;
                        g2[3*e3+0] -= inv_unp*p3.x; g2[3*e3+1] -= inv_unp*p3.y; g2[3*e3+2] -= inv_unp*p3.z;
                        g2[3*e4+0] -= inv_unp*p4.x; g2[3*e4+1] -= inv_unp*p4.y; g2[3*e4+2] -= inv_unp*p4.z;
                    }
                }
            }
        }
        double gp1 = 0.0, gp2 = 0.0;
        for (int i = 0; i < 3 * EF; i++) { gp1 += g1[i]*g1[i]; gp2 += g2[i]*g2[i]; }
        /* Pin alignment & its exact gradient via su2_fiber_F_and_grad(b=0, kappa=1/64) */
        double pin_al = 0.0;
        (void)su2_fiber_F_and_grad(AG, U, Uc, 0.0, 1.0 / (double)EC, g1, &pin_al);
        double gpin = 0.0;
        for (int i = 0; i < 3 * EF; i++) gpin += g1[i]*g1[i];

        /* 4D Polyakov loops on 4^4 */
        double gP_sum = 0.0;
        double inv64 = 1.0 / 64.0;
        for (int axis = 0; axis < 4; axis++) {
            double psum = 0.0, gsum = 0.0;
            for (int a = 0; a < 4; a++) for (int c = 0; c < 4; c++) for (int d = 0; d < 4; d++) {
                int s0 = (axis == 0) ? f_site(0, a, c, d) : (axis == 1) ? f_site(a, 0, c, d)
                       : (axis == 2) ? f_site(a, c, 0, d) : f_site(a, c, d, 0);
                quat_t prod = {1.0, 0.0, 0.0, 0.0};
                int cur = s0;
                for (int k = 0; k < 4; k++) { prod = q_mul(prod, U[4*cur+axis]); cur = f_shift(cur, axis, +1); }
                double w = prod.w;
                if (w > 1.0) w = 1.0;
                if (w < -1.0) w = -1.0;
                psum += w;
                gsum += 4.0 * (1.0 - w * w);
            }
            obs[3 + axis] = psum * inv64;
            gP_sum += gsum * inv64 * inv64;
        }
        obs[0] = sum_plq * inv_all; obs[1] = pin_al; obs[2] = sum_unp * inv_unp;
        gn2[0] = gp1; gn2[1] = gpin; gn2[2] = gp2; gn2[3] = gP_sum / 4.0;
    } else if (grp == 1) {
        const double *U = (const double *)U_void;
        const double *Uc = (const double *)Uc_void;
        for (int s = 0; s < NF; s++) {
            for (int mu = 0; mu < 4; mu++) {
                int e1 = 4*s+mu, sp_mu = f_shift(s, mu, +1);
                for (int nu = mu + 1; nu < 4; nu++) {
                    int e2 = 4*sp_mu+nu, sp_nu = f_shift(s, nu, +1);
                    int e3 = 4*sp_nu+mu, e4 = 4*s+nu;
                    int is_u = ((4 - AG->link_is_pinned[e1] - AG->link_is_pinned[e2]
                                    - AG->link_is_pinned[e3] - AG->link_is_pinned[e4]) >= 2) ? 1 : 0;
                    double tp = U[e1] + U[e2] - U[e3] - U[e4];
                    double ct = cos(tp), st = sin(tp);
                    sum_plq += ct;
                    if (is_u) sum_unp += ct;
                    double d1 = inv_all * st;
                    g1[e1] -= d1; g1[e2] -= d1; g1[e3] += d1; g1[e4] += d1;
                    if (is_u) {
                        double d2 = inv_unp * st;
                        g2[e1] -= d2; g2[e2] -= d2; g2[e3] += d2; g2[e4] += d2;
                    }
                }
            }
        }
        double gp1 = 0.0, gp2 = 0.0;
        for (int i = 0; i < EF; i++) { gp1 += g1[i]*g1[i]; gp2 += g2[i]*g2[i]; }
        double pin_al = 0.0;
        (void)u1_fiber_F_and_grad(AG, U, Uc, 0.0, 1.0 / (double)EC, g1, &pin_al);
        double gpin = 0.0;
        for (int i = 0; i < EF; i++) gpin += g1[i]*g1[i];

        double gP_sum = 0.0, inv64 = 1.0 / 64.0;
        for (int axis = 0; axis < 4; axis++) {
            double psum = 0.0, gsum = 0.0;
            for (int a = 0; a < 4; a++) for (int c = 0; c < 4; c++) for (int d = 0; d < 4; d++) {
                int s0 = (axis == 0) ? f_site(0, a, c, d) : (axis == 1) ? f_site(a, 0, c, d)
                       : (axis == 2) ? f_site(a, c, 0, d) : f_site(a, c, d, 0);
                double ang = 0.0; int cur = s0;
                for (int k = 0; k < 4; k++) { ang += U[4*cur+axis]; cur = f_shift(cur, axis, +1); }
                psum += cos(ang); gsum += 4.0 * sin(ang) * sin(ang);
            }
            obs[3 + axis] = psum * inv64;
            gP_sum += gsum * inv64 * inv64;
        }
        obs[0] = sum_plq * inv_all; obs[1] = pin_al; obs[2] = sum_unp * inv_unp;
        gn2[0] = gp1; gn2[1] = gpin; gn2[2] = gp2; gn2[3] = gP_sum / 4.0;
    } else {
        const o2_t *U = (const o2_t *)U_void;
        const o2_t *Uc = (const o2_t *)Uc_void;
        for (int s = 0; s < NF; s++) {
            for (int mu = 0; mu < 4; mu++) {
                int e1 = 4*s+mu, sp_mu = f_shift(s, mu, +1);
                for (int nu = mu + 1; nu < 4; nu++) {
                    int e2 = 4*sp_mu+nu, sp_nu = f_shift(s, nu, +1);
                    int e3 = 4*sp_nu+mu, e4 = 4*s+nu;
                    o2_t u1 = U[e1], u2 = U[e2], u3 = U[e3], u4 = U[e4];
                    if ((u1.s ^ u2.s ^ u3.s ^ u4.s) != 0) { alice_cnt++; continue; }
                    int is_u = ((4 - AG->link_is_pinned[e1] - AG->link_is_pinned[e2]
                                    - AG->link_is_pinned[e3] - AG->link_is_pinned[e4]) >= 2) ? 1 : 0;
                    o2_t u12 = o2_mul(u1, u2), u34i = o2_mul(o2_inv(u3), o2_inv(u4));
                    double ct = cos(o2_mul(u12, u34i).th);
                    sum_plq += ct;
                    if (is_u) sum_unp += ct;
                    double s1 = sin(o2_mul(o2_mul(u2, u34i), u1).th);
                    double s2 = sin(o2_mul(o2_mul(u34i, u1), u2).th);
                    o2_t u12i = o2_inv(u12);
                    double s3 = sin(o2_mul(o2_mul(u12i, u4), u3).th);
                    double s4 = sin(o2_mul(o2_mul(u3, u12i), u4).th);
                    g1[e1] -= inv_all*s1; g1[e2] -= inv_all*s2; g1[e3] -= inv_all*s3; g1[e4] -= inv_all*s4;
                    if (is_u) {
                        g2[e1] -= inv_unp*s1; g2[e2] -= inv_unp*s2; g2[e3] -= inv_unp*s3; g2[e4] -= inv_unp*s4;
                    }
                }
            }
        }
        double gp1 = 0.0, gp2 = 0.0;
        for (int i = 0; i < EF; i++) { gp1 += g1[i]*g1[i]; gp2 += g2[i]*g2[i]; }
        double pin_al = 0.0;
        (void)o2_fiber_F_and_grad(AG, U, Uc, 0.0, 1.0 / (double)EC, g1, &pin_al);
        double gpin = 0.0;
        for (int i = 0; i < EF; i++) gpin += g1[i]*g1[i];

        double gP_sum = 0.0, inv64 = 1.0 / 64.0;
        for (int axis = 0; axis < 4; axis++) {
            double psum = 0.0, gsum = 0.0;
            for (int a = 0; a < 4; a++) for (int c = 0; c < 4; c++) for (int d = 0; d < 4; d++) {
                int s0 = (axis == 0) ? f_site(0, a, c, d) : (axis == 1) ? f_site(a, 0, c, d)
                       : (axis == 2) ? f_site(a, c, 0, d) : f_site(a, c, d, 0);
                o2_t prod = {0, 0.0}; int cur = s0;
                for (int k = 0; k < 4; k++) { prod = o2_mul(prod, U[4*cur+axis]); cur = f_shift(cur, axis, +1); }
                if (prod.s == 0) { psum += cos(prod.th); gsum += 4.0 * sin(prod.th) * sin(prod.th); }
            }
            obs[3 + axis] = psum * inv64;
            gP_sum += gsum * inv64 * inv64;
        }
        obs[0] = sum_plq * inv_all; obs[1] = pin_al; obs[2] = sum_unp * inv_unp;
        gn2[0] = gp1; gn2[1] = gpin; gn2[2] = gp2; gn2[3] = gP_sum / 4.0;
    }
    *alice_out = (double)alice_cnt / (6.0 * (double)NF);
}

/* ---------- Exact Fiber MALA Step ---------- */
static int fiber_mala_step(
    int grp, const ape_geom_t *AG, void *U_void, void *Up_void, const void *Uc_void,
    double *F_cur, double *g_cur, double *g_prop, double *v_buf,
    double b, double kappa, double h, rng_t *rng
) {
    double sq2h = sqrt(2.0 * h);
    int out_ball = 0;
    if (grp == 0) {
        quat_t *U = (quat_t *)U_void, *Up = (quat_t *)Up_void;
        for (int e = 0; e < EF; e++) {
            double vx = h*g_cur[3*e+0] + sq2h*rng_normal(rng);
            double vy = h*g_cur[3*e+1] + sq2h*rng_normal(rng);
            double vz = h*g_cur[3*e+2] + sq2h*rng_normal(rng);
            if (vx*vx + vy*vy + vz*vz >= M_PI*M_PI) out_ball = 1;
            v_buf[3*e+0] = vx; v_buf[3*e+1] = vy; v_buf[3*e+2] = vz;
            Up[e] = q_norm(q_mul(U[e], q_exp_s3(vx, vy, vz)));
        }
        if (out_ball) return 0;
        double F_new = su2_fiber_F_and_grad(AG, Up, (const quat_t *)Uc_void, b, kappa, g_prop, NULL);
        double dot_vg = 0.0, dg2 = 0.0;
        for (int i = 0; i < 3 * EF; i++) {
            double g0 = g_cur[i], g1 = g_prop[i];
            dot_vg += v_buf[i] * (g0 + g1);
            dg2 += g1*g1 - g0*g0;
        }
        double la = (F_new - *F_cur) - 0.5*dot_vg - 0.25*h*dg2;
        if (la >= 0.0 || log(rng_uniform(rng) + 1e-300) < la) {
            memcpy(U, Up, EF * sizeof(quat_t));
            memcpy(g_cur, g_prop, 3 * EF * sizeof(double));
            *F_cur = F_new;
            return 1;
        }
        return 0;
    } else if (grp == 1) {
        double *U = (double *)U_void, *Up = (double *)Up_void;
        for (int e = 0; e < EF; e++) {
            double v = h*g_cur[e] + sq2h*rng_normal(rng);
            if (fabs(v) >= M_PI) out_ball = 1;
            v_buf[e] = v; Up[e] = wrap_pi(U[e] + v);
        }
        if (out_ball) return 0;
        double F_new = u1_fiber_F_and_grad(AG, Up, (const double *)Uc_void, b, kappa, g_prop, NULL);
        double dot_vg = 0.0, dg2 = 0.0;
        for (int e = 0; e < EF; e++) {
            double g0 = g_cur[e], g1 = g_prop[e];
            dot_vg += v_buf[e] * (g0 + g1);
            dg2 += g1*g1 - g0*g0;
        }
        double la = (F_new - *F_cur) - 0.5*dot_vg - 0.25*h*dg2;
        if (la >= 0.0 || log(rng_uniform(rng) + 1e-300) < la) {
            memcpy(U, Up, EF * sizeof(double));
            memcpy(g_cur, g_prop, EF * sizeof(double));
            *F_cur = F_new;
            return 1;
        }
        return 0;
    } else {
        o2_t *U = (o2_t *)U_void, *Up = (o2_t *)Up_void;
        for (int e = 0; e < EF; e++) {
            double v = h*g_cur[e] + sq2h*rng_normal(rng);
            if (fabs(v) >= M_PI) out_ball = 1;
            v_buf[e] = v; Up[e].s = U[e].s; Up[e].th = wrap_pi(U[e].th + v);
        }
        if (out_ball) return 0;
        double F_new = o2_fiber_F_and_grad(AG, Up, (const o2_t *)Uc_void, b, kappa, g_prop, NULL);
        double dot_vg = 0.0, dg2 = 0.0;
        for (int e = 0; e < EF; e++) {
            double g0 = g_cur[e], g1 = g_prop[e];
            dot_vg += v_buf[e] * (g0 + g1);
            dg2 += g1*g1 - g0*g0;
        }
        double la = (F_new - *F_cur) - 0.5*dot_vg - 0.25*h*dg2;
        if (la >= 0.0 || log(rng_uniform(rng) + 1e-300) < la) {
            memcpy(U, Up, EF * sizeof(o2_t));
            memcpy(g_cur, g_prop, EF * sizeof(double));
            *F_cur = F_new;
            return 1;
        }
        return 0;
    }
}

/* Generate coarse U_coarse on 2^4:
 *   coarse_mode = 0: FLAT I
 *   coarse_mode = 1: THERM (sampled by blocking a thermalized 4^4 bare Wilson config via ape2(1/4)!)
 *   coarse_mode = 2: FRUST (U_coarse,(X, X+e1) = (-1)^{X2} I, every (1,2) coarse plaquette = -I!) */
static void init_coarse_and_fine(
    int grp, const ape_geom_t *AG, int coarse_mode, double b, rng_t *rng,
    void *U_void, void *Uc_void
) {
    /* Initialize U to flat */
    if (grp == 0) {
        quat_t *U = (quat_t *)U_void, *Uc = (quat_t *)Uc_void;
        for (int e = 0; e < EF; e++) { U[e].w = 1.0; U[e].x = U[e].y = U[e].z = 0.0; }
        for (int e = 0; e < EC; e++) { Uc[e].w = 1.0; Uc[e].x = Uc[e].y = Uc[e].z = 0.0; }
        if (coarse_mode == 2) {
            for (int cs = 0; cs < NC; cs++) {
                int y = (cs >> 1) & 1;
                if (y) Uc[4 * cs + 1].w = -1.0;
            }
        } else if (coarse_mode == 1) {
            /* Thermalize 4^4 bare Wilson config (160 Metropolis sweeps), then extract ape2(1/4) U_coarse! */
            double eps = 1.2 / sqrt(1.0 + b);
            for (int sw = 0; sw < 160; sw++) {
                for (int s = 0; s < NF; s++) {
                    for (int mu = 0; mu < 4; mu++) {
                        int e = 4*s+mu, sp_mu = f_shift(s, mu, +1);
                        quat_t st = {0,0,0,0};
                        for (int nu = 0; nu < 4; nu++) {
                            if (nu == mu) continue;
                            int sp_nu = f_shift(s, nu, +1);
                            quat_t f = q_mul(q_mul(U[4*sp_mu+nu], q_conj(U[4*sp_nu+mu])), q_conj(U[4*s+nu]));
                            int sm_nu = f_shift(s, nu, -1), sm_nu_pmu = f_shift(sm_nu, mu, +1);
                            quat_t bk = q_mul(q_mul(q_conj(U[4*sm_nu_pmu+nu]), q_conj(U[4*sm_nu+mu])), U[4*sm_nu+nu]);
                            st.w += f.w + bk.w; st.x += f.x + bk.x; st.y += f.y + bk.y; st.z += f.z + bk.z;
                        }
                        quat_t u0 = U[e];
                        double f0 = b * q_mul(u0, st).w;
                        for (int hit = 0; hit < 3; hit++) {
                            quat_t u1 = q_norm(q_mul(u0, q_exp_s3(eps*rng_normal(rng), eps*rng_normal(rng), eps*rng_normal(rng))));
                            double f1 = b * q_mul(u1, st).w;
                            if (f1 >= f0 || log(rng_uniform(rng) + 1e-300) < f1 - f0) { u0 = u1; f0 = f1; }
                        }
                        U[e] = u0;
                    }
                }
            }
            for (int ec = 0; ec < EC; ec++) {
                quat_t M = {0,0,0,0};
                for (int p = 0; p < 7; p++) {
                    const ape_path_t *ap = &AG->paths[ec][p];
                    quat_t acc = {1,0,0,0};
                    for (int k = 0; k < ap->len; k++) {
                        quat_t uk = U[ap->links[k]];
                        if (ap->signs[k] < 0) uk = q_conj(uk);
                        acc = q_mul(acc, uk);
                    }
                    M.w += ap->w*acc.w; M.x += ap->w*acc.x; M.y += ap->w*acc.y; M.z += ap->w*acc.z;
                }
                Uc[ec] = q_norm(M);
            }
        }
    } else if (grp == 1) {
        double *U = (double *)U_void, *Uc = (double *)Uc_void;
        memset(U, 0, EF * sizeof(double));
        memset(Uc, 0, EC * sizeof(double));
        if (coarse_mode == 2) {
            for (int cs = 0; cs < NC; cs++) if ((cs >> 1) & 1) Uc[4*cs+1] = M_PI;
        } else if (coarse_mode == 1) {
            double eps = 1.5 / sqrt(1.0 + b);
            for (int sw = 0; sw < 160; sw++) {
                for (int s = 0; s < NF; s++) {
                    for (int mu = 0; mu < 4; mu++) {
                        int e = 4*s+mu, sp_mu = f_shift(s, mu, +1);
                        double u0 = U[e];
                        double f0 = 0.0;
                        for (int nu = 0; nu < 4; nu++) {
                            if (nu == mu) continue;
                            int sp_nu = f_shift(s, nu, +1);
                            f0 += b * cos(u0 + U[4*sp_mu+nu] - U[4*sp_nu+mu] - U[4*s+nu]);
                            int sm_nu = f_shift(s, nu, -1), sm_nu_pmu = f_shift(sm_nu, mu, +1);
                            f0 += b * cos(U[4*sm_nu+mu] + U[4*sm_nu_pmu+nu] - u0 - U[4*sm_nu+nu]);
                        }
                        for (int hit = 0; hit < 3; hit++) {
                            double u1 = wrap_pi(u0 + eps * rng_normal(rng)), f1 = 0.0;
                            for (int nu = 0; nu < 4; nu++) {
                                if (nu == mu) continue;
                                int sp_nu = f_shift(s, nu, +1);
                                f1 += b * cos(u1 + U[4*sp_mu+nu] - U[4*sp_nu+mu] - U[4*s+nu]);
                                int sm_nu = f_shift(s, nu, -1), sm_nu_pmu = f_shift(sm_nu, mu, +1);
                                f1 += b * cos(U[4*sm_nu+mu] + U[4*sm_nu_pmu+nu] - u1 - U[4*sm_nu+nu]);
                            }
                            if (f1 >= f0 || log(rng_uniform(rng) + 1e-300) < f1 - f0) { u0 = u1; f0 = f1; }
                        }
                        U[e] = u0;
                    }
                }
            }
            for (int ec = 0; ec < EC; ec++) {
                double Mx = 0.0, My = 0.0;
                for (int p = 0; p < 7; p++) {
                    const ape_path_t *ap = &AG->paths[ec][p];
                    double ang = 0.0;
                    for (int k = 0; k < ap->len; k++) ang += (double)ap->signs[k] * U[ap->links[k]];
                    Mx += ap->w * cos(ang); My += ap->w * sin(ang);
                }
                Uc[ec] = atan2(My, Mx);
            }
        }
    } else {
        o2_t *U = (o2_t *)U_void, *Uc = (o2_t *)Uc_void;
        for (int e = 0; e < EF; e++) { U[e].s = 0; U[e].th = 0.0; }
        for (int e = 0; e < EC; e++) { Uc[e].s = 0; Uc[e].th = 0.0; }
        if (coarse_mode == 2) {
            for (int cs = 0; cs < NC; cs++) if ((cs >> 1) & 1) Uc[4*cs+1].th = M_PI;
        } else if (coarse_mode == 1) {
            double eps = 1.5 / sqrt(1.0 + b);
            for (int sw = 0; sw < 160; sw++) {
                for (int s = 0; s < NF; s++) {
                    for (int mu = 0; mu < 4; mu++) {
                        int e = 4*s+mu, sp_mu = f_shift(s, mu, +1);
                        o2_t u0 = U[e];
                        double f0 = 0.0;
                        for (int nu = 0; nu < 4; nu++) {
                            if (nu == mu) continue;
                            int sp_nu = f_shift(s, nu, +1);
                            o2_t a2 = U[4*sp_mu+nu], a3 = U[4*sp_nu+mu], a4 = U[4*s+nu];
                            if ((u0.s ^ a2.s ^ a3.s ^ a4.s) == 0)
                                f0 += b * cos(o2_mul(o2_mul(u0, a2), o2_mul(o2_inv(a3), o2_inv(a4))).th);
                            int sm_nu = f_shift(s, nu, -1), sm_nu_pmu = f_shift(sm_nu, mu, +1);
                            o2_t b1 = U[4*sm_nu+mu], b2 = U[4*sm_nu_pmu+nu], b4 = U[4*sm_nu+nu];
                            if ((b1.s ^ b2.s ^ u0.s ^ b4.s) == 0)
                                f0 += b * cos(o2_mul(o2_mul(b1, b2), o2_mul(o2_inv(u0), o2_inv(b4))).th);
                        }
                        for (int hit = 0; hit < 2; hit++) {
                            o2_t u1 = { u0.s, wrap_pi(u0.th + eps * rng_normal(rng)) };
                            double f1 = 0.0;
                            for (int nu = 0; nu < 4; nu++) {
                                if (nu == mu) continue;
                                int sp_nu = f_shift(s, nu, +1);
                                o2_t a2 = U[4*sp_mu+nu], a3 = U[4*sp_nu+mu], a4 = U[4*s+nu];
                                if ((u1.s ^ a2.s ^ a3.s ^ a4.s) == 0)
                                    f1 += b * cos(o2_mul(o2_mul(u1, a2), o2_mul(o2_inv(a3), o2_inv(a4))).th);
                                int sm_nu = f_shift(s, nu, -1), sm_nu_pmu = f_shift(sm_nu, mu, +1);
                                o2_t b1 = U[4*sm_nu+mu], b2 = U[4*sm_nu_pmu+nu], b4 = U[4*sm_nu+nu];
                                if ((b1.s ^ b2.s ^ u1.s ^ b4.s) == 0)
                                    f1 += b * cos(o2_mul(o2_mul(b1, b2), o2_mul(o2_inv(u1), o2_inv(b4))).th);
                            }
                            if (f1 >= f0 || log(rng_uniform(rng) + 1e-300) < f1 - f0) { u0 = u1; f0 = f1; }
                        }
                        /* Discrete s-flip proposal */
                        o2_t uf = { u0.s ^ 1, wrap_pi(2.0 * M_PI * rng_uniform(rng) - M_PI) };
                        double ff = 0.0;
                        for (int nu = 0; nu < 4; nu++) {
                            if (nu == mu) continue;
                            int sp_nu = f_shift(s, nu, +1);
                            o2_t a2 = U[4*sp_mu+nu], a3 = U[4*sp_nu+mu], a4 = U[4*s+nu];
                            if ((uf.s ^ a2.s ^ a3.s ^ a4.s) == 0)
                                ff += b * cos(o2_mul(o2_mul(uf, a2), o2_mul(o2_inv(a3), o2_inv(a4))).th);
                            int sm_nu = f_shift(s, nu, -1), sm_nu_pmu = f_shift(sm_nu, mu, +1);
                            o2_t b1 = U[4*sm_nu+mu], b2 = U[4*sm_nu_pmu+nu], b4 = U[4*sm_nu+nu];
                            if ((b1.s ^ b2.s ^ uf.s ^ b4.s) == 0)
                                ff += b * cos(o2_mul(o2_mul(b1, b2), o2_mul(o2_inv(uf), o2_inv(b4))).th);
                        }
                        if (ff >= f0 || log(rng_uniform(rng) + 1e-300) < ff - f0) { u0 = uf; f0 = ff; }
                        U[e] = u0;
                    }
                }
            }
            for (int ec = 0; ec < EC; ec++) {
                double Mpx = 0.0, Mpy = 0.0, Mmx = 0.0, Mmy = 0.0;
                for (int p = 0; p < 7; p++) {
                    const ape_path_t *ap = &AG->paths[ec][p];
                    o2_t acc = {0, 0.0};
                    for (int k = 0; k < ap->len; k++) {
                        o2_t uk = U[ap->links[k]];
                        if (ap->signs[k] < 0) uk = o2_inv(uk);
                        acc = o2_mul(acc, uk);
                    }
                    if (acc.s == 0) { Mpx += ap->w*cos(acc.th); Mpy += ap->w*sin(acc.th); }
                    else { Mmx += ap->w*cos(acc.th); Mmy += ap->w*sin(acc.th); }
                }
                if (Mpx*Mpx + Mpy*Mpy >= Mmx*Mmx + Mmy*Mmy) { Uc[ec].s = 0; Uc[ec].th = atan2(Mpy, Mpx); }
                else { Uc[ec].s = 1; Uc[ec].th = atan2(Mmy, Mmx); }
            }
        }
    }
    (void)c_shift(0, 0, 1); /* silence unused if needed */
}

/* ---------- Exported Self-Test: Exact ape2(1/4) Pinning & Fiber Gradient FD Check ---------- */
void self_test_fiber_gradients(double b, double kappa, uint64_t seed, double *errs_out) {
    ape_geom_t AG; ape_geom_init(&AG);
    rng_t rng; rng_seed(&rng, seed);
    double eps = 1e-5;

    /* 1. SU(2) */
    {
        quat_t U[EF], Uc[EC];
        double g[3*EF], g1[3*EF], g2[3*EF];
        for (int e = 0; e < EF; e++) { quat_t q = {1.0 + 0.3*rng_normal(&rng), 0.3*rng_normal(&rng), 0.3*rng_normal(&rng), 0.3*rng_normal(&rng)}; U[e] = q_norm(q); }
        for (int e = 0; e < EC; e++) { quat_t q = {rng_normal(&rng), rng_normal(&rng), rng_normal(&rng), rng_normal(&rng)}; Uc[e] = q_norm(q); }
        (void)su2_fiber_F_and_grad(&AG, U, Uc, b, kappa, g, NULL);
        double obs0[7], gn2[4], al = 0.0;
        measure_fiber_obs(0, &AG, U, Uc, g1, g2, obs0, gn2, &al);
        double max_f = 0.0, fd_gn2[4] = {0,0,0,0};
        for (int e = 0; e < EF; e++) {
            quat_t u0 = U[e];
            for (int c = 0; c < 3; c++) {
                double vx = (c==0)?eps:0, vy = (c==1)?eps:0, vz = (c==2)?eps:0;
                double op[7], om[7], tmp[4], al2;
                U[e] = q_norm(q_mul(u0, q_exp_s3(vx, vy, vz)));
                double fp = su2_fiber_F_and_grad(&AG, U, Uc, b, kappa, g1, NULL);
                measure_fiber_obs(0, &AG, U, Uc, g1, g2, op, tmp, &al2);
                U[e] = q_norm(q_mul(u0, q_exp_s3(-vx, -vy, -vz)));
                double fm = su2_fiber_F_and_grad(&AG, U, Uc, b, kappa, g1, NULL);
                measure_fiber_obs(0, &AG, U, Uc, g1, g2, om, tmp, &al2);
                U[e] = u0;
                double err = fabs((fp - fm)/(2.0*eps) - g[3*e+c]);
                if (err > max_f) max_f = err;
                for (int k = 0; k < 3; k++) { double d = (op[k]-om[k])/(2.0*eps); fd_gn2[k] += d*d; }
                for (int k = 0; k < 4; k++) { double d = (op[3+k]-om[3+k])/(2.0*eps); fd_gn2[3] += (d*d)/4.0; }
            }
        }
        errs_out[0] = max_f;
        for (int k = 0; k < 4; k++) errs_out[1 + k] = fabs(gn2[k] - fd_gn2[k]) / (fabs(fd_gn2[k]) + 1e-12);
    }

    /* 2. U(1) */
    {
        double U[EF], Uc[EC], g[EF], g1[EF], g2[EF];
        for (int e = 0; e < EF; e++) U[e] = wrap_pi(0.5 * rng_normal(&rng));
        for (int e = 0; e < EC; e++) Uc[e] = wrap_pi(2.0 * M_PI * rng_uniform(&rng) - M_PI);
        (void)u1_fiber_F_and_grad(&AG, U, Uc, b, kappa, g, NULL);
        double obs0[7], gn2[4], al = 0.0;
        measure_fiber_obs(1, &AG, U, Uc, g1, g2, obs0, gn2, &al);
        double max_f = 0.0, fd_gn2[4] = {0,0,0,0};
        for (int e = 0; e < EF; e++) {
            double u0 = U[e], op[7], om[7], tmp[4], al2;
            U[e] = u0 + eps; double fp = u1_fiber_F_and_grad(&AG, U, Uc, b, kappa, g1, NULL); measure_fiber_obs(1, &AG, U, Uc, g1, g2, op, tmp, &al2);
            U[e] = u0 - eps; double fm = u1_fiber_F_and_grad(&AG, U, Uc, b, kappa, g1, NULL); measure_fiber_obs(1, &AG, U, Uc, g1, g2, om, tmp, &al2);
            U[e] = u0;
            double err = fabs((fp - fm)/(2.0*eps) - g[e]);
            if (err > max_f) max_f = err;
            for (int k = 0; k < 3; k++) { double d = (op[k]-om[k])/(2.0*eps); fd_gn2[k] += d*d; }
            for (int k = 0; k < 4; k++) { double d = (op[3+k]-om[3+k])/(2.0*eps); fd_gn2[3] += (d*d)/4.0; }
        }
        errs_out[5] = max_f;
        double mo = 0.0;
        for (int k = 0; k < 4; k++) { double re = fabs(gn2[k]-fd_gn2[k])/(fabs(fd_gn2[k])+1e-12); if (re > mo) mo = re; }
        errs_out[6] = mo;
    }

    /* 3. TRUE O(2) with mixed s_e (low rate 10% so r_+ != r_- cleanly!) */
    {
        o2_t U[EF], Uc[EC];
        double g[EF], g1[EF], g2[EF];
        for (int e = 0; e < EF; e++) { U[e].s = (rng_uniform(&rng) < 0.08) ? 1 : 0; U[e].th = wrap_pi(0.5 * rng_normal(&rng)); }
        for (int e = 0; e < EC; e++) { Uc[e].s = (rng_uniform(&rng) < 0.25) ? 1 : 0; Uc[e].th = wrap_pi(2.0 * M_PI * rng_uniform(&rng) - M_PI); }
        (void)o2_fiber_F_and_grad(&AG, U, Uc, b, kappa, g, NULL);
        double obs0[7], gn2[4], al = 0.0;
        measure_fiber_obs(2, &AG, U, Uc, g1, g2, obs0, gn2, &al);
        double max_f = 0.0, fd_gn2[4] = {0,0,0,0};
        for (int e = 0; e < EF; e++) {
            double u0 = U[e].th, op[7], om[7], tmp[4], al2;
            U[e].th = wrap_pi(u0 + eps); double fp = o2_fiber_F_and_grad(&AG, U, Uc, b, kappa, g1, NULL); measure_fiber_obs(2, &AG, U, Uc, g1, g2, op, tmp, &al2);
            U[e].th = wrap_pi(u0 - eps); double fm = o2_fiber_F_and_grad(&AG, U, Uc, b, kappa, g1, NULL); measure_fiber_obs(2, &AG, U, Uc, g1, g2, om, tmp, &al2);
            U[e].th = u0;
            double err = fabs((fp - fm)/(2.0*eps) - g[e]);
            if (err > max_f) max_f = err;
            for (int k = 0; k < 3; k++) { double d = (op[k]-om[k])/(2.0*eps); fd_gn2[k] += d*d; }
            for (int k = 0; k < 4; k++) { double d = (op[3+k]-om[3+k])/(2.0*eps); fd_gn2[3] += (d*d)/4.0; }
        }
        errs_out[7] = max_f;
        double mo = 0.0;
        for (int k = 0; k < 4; k++) { double re = fabs(gn2[k]-fd_gn2[k])/(fabs(fd_gn2[k])+1e-12); if (re > mo) mo = re; }
        errs_out[8] = mo;
    }
}

/* ---------- Exported Calibrator & Production Runner for 4^4 -> 2^4 Pinned Fine Fiber ---------- */
double calibrate_fiber_h(
    int grp, int coarse_mode, double b, double kappa, double h_init, uint64_t seed, double *acc_out
) {
    ape_geom_t AG; ape_geom_init(&AG);
    rng_t rng; rng_seed(&rng, seed);
    size_t sz = (grp == 0) ? sizeof(quat_t) : ((grp == 1) ? sizeof(double) : sizeof(o2_t));
    int dim = (grp == 0) ? 3 : 1;
    void *U = malloc(EF * sz), *Up = malloc(EF * sz), *Uc = malloc(EC * sz);
    double *g = (double *)malloc((size_t)(dim * EF) * sizeof(double));
    double *gp = (double *)malloc((size_t)(dim * EF) * sizeof(double));
    double *v = (double *)malloc((size_t)(dim * EF) * sizeof(double));

    init_coarse_and_fine(grp, &AG, coarse_mode, b, &rng, U, Uc);
    double F = (grp == 0) ? su2_fiber_F_and_grad(&AG, (quat_t *)U, (quat_t *)Uc, b, kappa, g, NULL)
             : (grp == 1) ? u1_fiber_F_and_grad(&AG, (double *)U, (double *)Uc, b, kappa, g, NULL)
                          : o2_fiber_F_and_grad(&AG, (o2_t *)U, (o2_t *)Uc, b, kappa, g, NULL);

    /* Short burn-in at h_init before tuning */
    double h = h_init, acc = 0.0;
    for (int tries = 0; tries < 9; tries++) {
        int nacc = 0, ntest = 400;
        for (int k = 0; k < ntest; k++)
            nacc += fiber_mala_step(grp, &AG, U, Up, Uc, &F, g, gp, v, b, kappa, h, &rng);
        acc = (double)nacc / (double)ntest;
        if (acc >= 0.988) break;
        h *= 0.65;
    }
    free(U); free(Up); free(Uc); free(g); free(gp); free(v);
    *acc_out = acc;
    return h;
}

void run_fiber_mala_chain(
    int grp, int coarse_mode, double b, double kappa, double h,
    int n_burn_mala, int n_samples, int stride, uint64_t seed,
    double *obs_series_out, double *stats_out
) {
    ape_geom_t AG; ape_geom_init(&AG);
    rng_t rng; rng_seed(&rng, seed);
    size_t sz = (grp == 0) ? sizeof(quat_t) : ((grp == 1) ? sizeof(double) : sizeof(o2_t));
    int dim = (grp == 0) ? 3 : 1;
    void *U = malloc(EF * sz), *Up = malloc(EF * sz), *Uc = malloc(EC * sz);
    double *g = (double *)malloc((size_t)(dim * EF) * sizeof(double));
    double *gp = (double *)malloc((size_t)(dim * EF) * sizeof(double));
    double *v = (double *)malloc((size_t)(dim * EF) * sizeof(double));
    double *g1 = (double *)malloc((size_t)(dim * EF) * sizeof(double));
    double *g2 = (double *)malloc((size_t)(dim * EF) * sizeof(double));

    init_coarse_and_fine(grp, &AG, coarse_mode, b, &rng, U, Uc);
    double F = (grp == 0) ? su2_fiber_F_and_grad(&AG, (quat_t *)U, (quat_t *)Uc, b, kappa, g, NULL)
             : (grp == 1) ? u1_fiber_F_and_grad(&AG, (double *)U, (double *)Uc, b, kappa, g, NULL)
                          : o2_fiber_F_and_grad(&AG, (o2_t *)U, (o2_t *)Uc, b, kappa, g, NULL);

    /* Longer MALA burn-in from initial U to reach exact conditional fiber equilibrium given U_coarse! */
    for (int k = 0; k < n_burn_mala; k++)
        (void)fiber_mala_step(grp, &AG, U, Up, Uc, &F, g, gp, v, b, kappa, h, &rng);

    long n_acc = 0, n_steps = (long)n_samples * (long)stride;
    double sum_gn2[4] = {0, 0, 0, 0}, sum_alice = 0.0;
    for (int s_idx = 0; s_idx < n_samples; s_idx++) {
        for (int k = 0; k < stride; k++)
            n_acc += fiber_mala_step(grp, &AG, U, Up, Uc, &F, g, gp, v, b, kappa, h, &rng);
        double obs[7], gn2[4], al = 0.0;
        measure_fiber_obs(grp, &AG, U, Uc, g1, g2, obs, gn2, &al);
        memcpy(obs_series_out + 7 * s_idx, obs, 7 * sizeof(double));
        for (int j = 0; j < 4; j++) sum_gn2[j] += gn2[j];
        sum_alice += al;
    }

    double inv_ns = 1.0 / (double)n_samples;
    stats_out[0] = (double)n_acc / (double)n_steps;
    for (int j = 0; j < 4; j++) stats_out[1 + j] = sum_gn2[j] * inv_ns;
    stats_out[5] = sum_alice * inv_ns;

    free(U); free(Up); free(Uc); free(g); free(gp); free(v); free(g1); free(g2);
}
