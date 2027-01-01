/*
 * _mh2c_ape2rp_lab.c — Mechanism Hunt #2C C-Accelerated 4D Lattice Lab
 * Strictly inside route_b_affinity/. Zero root modifications.
 *
 * Implements:
 *   1. Five 4D gauge models:
 *        0 = SU(2) Wilson
 *        1 = SU(2) Heat-Kernel K_b (exact Poisson-summed log K_b, multi-hit MH)
 *        2 = KT-1 4D compact U(1)
 *        3 = KT-2 TRUE 4D O(2) (s in {0,1}, patched small-r rejection)
 *        4 = MH5B-2 (0.2 cos theta + 10.0 cos 2 theta)
 *   2. Four blocking kernels (deterministic B and soft pin alpha):
 *        0 = ape2_4D(1/4)
 *        1 = ape2_RP_full(1/4)   (5-path 3D-spatial in t=2k + 7-path temporal in [2k,2k+2])
 *        2 = ape2_RP_opt(1/2,1/4)(5-path 3D-spatial w_s=1/2 + 7-path temporal w_t=1/4)
 *        3 = ape2_RP_strt(1/4)   (5-path 3D-spatial + 1-path str2_t)
 *   3. Exact observables:
 *        - Spatial & temporal plaquettes p_s, p_t and 1x2 rectangles r_s, r_t (verifying p_t^2 <= r_t!)
 *        - Adjoint / charge-2 plaquettes P_adj
 *        - Exact 4D adjoint covariant Laplacian gap lambda_0(-Delta_U^adj) via Lanczos
 *        - Coarse time-slice connected correlators (plq_f, plq_a, poly_f, poly_a) on L_s^3 x L_t
 */
#include <math.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

/* ---- Fast xoshiro256** RNG ---- */
typedef struct { uint64_t s[4]; } rng_t;

static inline uint64_t rotl64(uint64_t x, int k) { return (x << k) | (x >> (64 - k)); }

static void rng_seed(rng_t *r, uint64_t seed) {
    uint64_t z = seed + 0x9e3779b97f4a7c15ULL;
    for (int i = 0; i < 4; i++) {
        z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
        z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
        r->s[i] = z ^ (z >> 31);
        z += 0x9e3779b97f4a7c15ULL;
    }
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

static inline double rng_gauss(rng_t *r) {
    double u1 = rng_u01(r);
    if (u1 < 1e-15) u1 = 1e-15;
    double u2 = rng_u01(r);
    return sqrt(-2.0 * log(u1)) * cos(2.0 * M_PI * u2);
}

/* ---- Indexing helpers on Lt x Ls x Ls x Ls (mu=0 is time, 1,2,3 spatial) ---- */
static inline int site_idx(int t, int x, int y, int z, int Lt, int Ls) {
    t = ((t % Lt) + Lt) % Lt;
    x = ((x % Ls) + Ls) % Ls;
    y = ((y % Ls) + Ls) % Ls;
    z = ((z % Ls) + Ls) % Ls;
    return (((t * Ls + x) * Ls + y) * Ls + z);
}

static inline int step_site(int idx, int mu, int sgn, int Lt, int Ls) {
    int Ls2 = Ls * Ls, Ls3 = Ls2 * Ls;
    int t = idx / Ls3;
    int rem = idx - t * Ls3;
    int x = rem / Ls2; rem -= x * Ls2;
    int y = rem / Ls;
    int z = rem - y * Ls;
    if (mu == 0) t = (t + sgn + Lt) % Lt;
    else if (mu == 1) x = (x + sgn + Ls) % Ls;
    else if (mu == 2) y = (y + sgn + Ls) % Ls;
    else z = (z + sgn + Ls) % Ls;
    return (((t * Ls + x) * Ls + y) * Ls + z);
}

/* ---- Quaternions (SU(2)) ---- */
typedef struct { double w, x, y, z; } quat_t;

static inline quat_t qmul(quat_t a, quat_t b) {
    quat_t c;
    c.w = a.w*b.w - a.x*b.x - a.y*b.y - a.z*b.z;
    c.x = a.w*b.x + a.x*b.w + a.y*b.z - a.z*b.y;
    c.y = a.w*b.y - a.x*b.z + a.y*b.w + a.z*b.x;
    c.z = a.w*b.z + a.x*b.y - a.y*b.x + a.z*b.w;
    return c;
}

static inline quat_t qconj(quat_t a) { quat_t c = {a.w, -a.x, -a.y, -a.z}; return c; }
static inline quat_t qadd(quat_t a, quat_t b) { quat_t c = {a.w+b.w, a.x+b.x, a.y+b.y, a.z+b.z}; return c; }
static inline quat_t qscale(quat_t a, double s) { quat_t c = {a.w*s, a.x*s, a.y*s, a.z*s}; return c; }
static inline double qnorm(quat_t a) { return sqrt(a.w*a.w + a.x*a.x + a.y*a.y + a.z*a.z); }
static inline quat_t qnormed(quat_t a) {
    double n = qnorm(a);
    if (n < 1e-14) { quat_t id = {1.0, 0.0, 0.0, 0.0}; return id; }
    return qscale(a, 1.0 / n);
}

static quat_t q_rand_haar(rng_t *r) {
    quat_t q = {rng_gauss(r), rng_gauss(r), rng_gauss(r), rng_gauss(r)};
    return qnormed(q);
}

/* Kennedy-Pendleton exact SU(2) heat bath: density proportional to exp(alpha * Re(X)) on S^3 */
static quat_t sample_su2_vmf(rng_t *r, double alpha) {
    if (alpha < 1e-12) return q_rand_haar(r);
    double x0;
    if (alpha < 0.25) {
        /* Direct rejection on S^3 (density proportional to sqrt(1-x0^2) exp(alpha x0)) */
        double M = exp(alpha);
        while (1) {
            double u = 2.0 * rng_u01(r) - 1.0;
            double v = rng_u01(r) * M;
            if (v <= sqrt(fmax(0.0, 1.0 - u*u)) * exp(alpha * u)) { x0 = u; break; }
        }
    } else {
        /* Kennedy-Pendleton */
        while (1) {
            double r1 = rng_u01(r); if (r1 < 1e-15) r1 = 1e-15;
            double r2 = rng_u01(r); if (r2 < 1e-15) r2 = 1e-15;
            double r3 = rng_u01(r);
            double c = cos(2.0 * M_PI * r3);
            double lam2 = -(log(r1) + c * c * log(r2)) / (2.0 * alpha);
            if (lam2 > 1.0) continue;
            double r4 = rng_u01(r);
            if (r4 * r4 <= 1.0 - lam2) {
                x0 = 1.0 - 2.0 * lam2;
                break;
            }
        }
    }
    double rad = sqrt(fmax(0.0, 1.0 - x0 * x0));
    double v1 = rng_gauss(r), v2 = rng_gauss(r), v3 = rng_gauss(r);
    double vn = sqrt(v1*v1 + v2*v2 + v3*v3);
    if (vn < 1e-14) vn = 1.0;
    quat_t q = {x0, rad * v1 / vn, rad * v2 / vn, rad * v3 / vn};
    return q;
}

/* Exact log K_b(theta) up to additive constant on S^3 (b >= 0.4):
 * K_b(theta) = C(b) * (1/sin(theta)) * sum_{m=-3}^{3} (theta + 2*pi*m) * exp(-0.5*b*(theta + 2*pi*m)^2)
 */
double eval_log_hk_su2(double w, double b) {
    if (w > 1.0) w = 1.0;
    if (w < -1.0) w = -1.0;
    double th = acos(w);
    if (th < 1e-4) {
        /* Exact Taylor at th -> 0: (th / sin th) * exp(-0.5*b*th^2) + image terms */
        double th2 = th * th;
        double s = 1.0 + th2/6.0 + (7.0/360.0)*th2*th2; /* th/sin(th) */
        double t0 = s * exp(-0.5 * b * th * th);
        double img = 0.0;
        for (int m = 1; m <= 3; m++) {
            double c = 2.0 * M_PI * m;
            /* ((c+th) e^{-b(c+th)^2/2} - (c-th) e^{-b(c-th)^2/2}) / sin(th) -> 2*(1 - b*c^2)*e^{-b*c^2/2} */
            img += 2.0 * (1.0 - b * c * c) * exp(-0.5 * b * c * c);
        }
        return log(fmax(1e-300, t0 + img));
    }
    if (M_PI - th < 1e-4) {
        double d = M_PI - th;
        /* sin(th) = sin(d) ~ d; pair m=0 (pi-d) with m=-1 (-pi-d), etc. */
        double acc = 0.0;
        for (int m = 0; m <= 3; m++) {
            double c = (2*m + 1) * M_PI;
            double term;
            if (d < 1e-6) {
                term = 2.0 * (b * c * c - 1.0) * exp(-0.5 * b * c * c);
            } else {
                double p1 = (c - d) * exp(-0.5 * b * (c - d) * (c - d));
                double p2 = (c + d) * exp(-0.5 * b * (c + d) * (c + d));
                term = (p1 - p2) / sin(d);
            }
            acc += term;
        }
        return log(fmax(1e-300, acc));
    }
    double sum = 0.0;
    for (int m = -3; m <= 3; m++) {
        double a = th + 2.0 * M_PI * m;
        sum += a * exp(-0.5 * b * a * a);
    }
    return log(fmax(1e-300, sum / sin(th)));
}

/* ---- U(1) / O(2) exact von Mises sampler (patched safe for r < 0.05) ---- */
static double sample_von_mises(rng_t *r, double kappa) {
    if (kappa < 1e-12) return (2.0 * rng_u01(r) - 1.0) * M_PI;
    if (kappa < 0.05) {
        double M = exp(kappa);
        while (1) {
            double th = (2.0 * rng_u01(r) - 1.0) * M_PI;
            if (rng_u01(r) * M <= exp(kappa * cos(th))) return th;
        }
    }
    /* Best-Fisher algorithm */
    double tau = 1.0 + sqrt(1.0 + 4.0 * kappa * kappa);
    double rho = (tau - sqrt(2.0 * tau)) / (2.0 * kappa);
    double rr = (1.0 + rho * rho) / (2.0 * rho);
    while (1) {
        double u1 = rng_u01(r);
        double z = cos(M_PI * u1);
        double f = (1.0 + rr * z) / (rr + z);
        double c = kappa * (rr - f);
        double u2 = rng_u01(r);
        if (u2 < c * (2.0 - c) || u2 <= c * exp(1.0 - c)) {
            double u3 = rng_u01(r);
            double th = (u3 > 0.5 ? 1.0 : -1.0) * acos(fmax(-1.0, fmin(1.0, f)));
            return th;
        }
    }
}

/* MH5B-2 exact single-link update: 6 staples with 0.2 cos(th + phi_k) + 10.0 cos(2*(th + phi_k)) */
static double sample_mh5b2_link(rng_t *r, const double st[6], double cur) {
    /* 12-hit Metropolis with mix of local step + exact Z2 flip + uniform proposal */
    double th = cur;
    double act = 0.0;
    for (int k = 0; k < 6; k++) {
        double a = th + st[k];
        act += 0.2 * cos(a) + 10.0 * cos(2.0 * a);
    }
    for (int h = 0; h < 12; h++) {
        double prop;
        if (h % 4 == 0) prop = th + M_PI; /* exact Z2 flip! */
        else if (h % 4 == 1) prop = (2.0 * rng_u01(r) - 1.0) * M_PI;
        else prop = th + 0.22 * rng_gauss(r);
        double pact = 0.0;
        for (int k = 0; k < 6; k++) {
            double a = prop + st[k];
            pact += 0.2 * cos(a) + 10.0 * cos(2.0 * a);
        }
        double dS = pact - act;
        if (dS >= 0.0 || rng_u01(r) < exp(dS)) {
            th = prop; act = pact;
        }
    }
    th = fmod(th + M_PI, 2.0 * M_PI);
    if (th < 0.0) th += 2.0 * M_PI;
    return th - M_PI;
}

/* ---- O(2) algebra: element (s in {0,1}, th) -> 2x2 matrix:
 * s=0 (rot):  [[c, -s], [s, c]]
 * s=1 (refl): [[c,  s], [s, -c]]
 * Notice: R(th1) R(th2) = R(th1+th2);  R(th1) F(th2) = F(th1+th2);
 *         F(th1) R(th2) = F(th1-th2);  F(th1) F(th2) = R(th1-th2)!
 * Inverse: R(th)^{-1} = R(-th), F(th)^{-1} = F(th)!
 * Trace/2: s=0 => cos(th), s=1 => 0!
 */
typedef struct { int s; double th; } o2_t;

static inline o2_t o2_mul(o2_t a, o2_t b) {
    o2_t c;
    c.s = a.s ^ b.s;
    c.th = (a.s == 0) ? (a.th + b.th) : (a.th - b.th);
    return c;
}
static inline o2_t o2_inv(o2_t a) {
    o2_t c = {a.s, (a.s == 0) ? -a.th : a.th};
    return c;
}

/* Represent 2x2 matrix for O(2) path sums */
typedef struct { double m00, m01, m10, m11; } mat2_t;
static inline mat2_t o2_to_mat2(o2_t a) {
    double c = cos(a.th), s = sin(a.th);
    mat2_t M;
    if (a.s == 0) { M.m00 = c; M.m01 = -s; M.m10 = s; M.m11 = c; }
    else          { M.m00 = c; M.m01 =  s; M.m10 = s; M.m11 = -c; }
    return M;
}
static inline o2_t mat2_polar_o2(mat2_t M) {
    /* Nearest O(2) matrix maximizing Tr(V^T M):
     * For s=0 (rot):  Tr(R(th)^T M) = (m00+m11) cos th + (m10-m01) sin th -> max r0 = hypot(m00+m11, m10-m01)
     * For s=1 (refl): Tr(F(th)^T M) = (m00-m11) cos th + (m01+m10) sin th -> max r1 = hypot(m00-m11, m01+m10)
     */
    double a0 = M.m00 + M.m11, b0 = M.m10 - M.m01;
    double a1 = M.m00 - M.m11, b1 = M.m01 + M.m10;
    double r0 = hypot(a0, b0), r1 = hypot(a1, b1);
    o2_t v;
    if (r0 >= r1) {
        v.s = 0; v.th = (r0 > 1e-14) ? atan2(b0, a0) : 0.0;
    } else {
        v.s = 1; v.th = (r1 > 1e-14) ? atan2(b1, a1) : 0.0;
    }
    return v;
}

/* Sample O(2) from exp(kappa * 0.5 * Tr(V^T M)) using exact BesI0 ratio for branch s=0 vs s=1! */
static double log_bessel_i0(double x) {
    double ax = fabs(x);
    if (ax < 3.75) {
        double t = ax / 3.75; double t2 = t * t;
        double val = 1.0 + t2*(3.5156229 + t2*(3.0899424 + t2*(1.2067492 + t2*(0.2659732 + t2*(0.0360768 + t2*0.0045813)))));
        return log(val);
    } else {
        double t = 3.75 / ax;
        double poly = 0.39894228 + t*(0.01328592 + t*(0.00225319 + t*(-0.00157565 + t*(0.00916281 +
                      t*(-0.02057706 + t*(0.02635537 + t*(-0.01647633 + t*0.00392377)))))));
        return ax - 0.5 * log(ax) + log(poly);
    }
}

static o2_t sample_o2_mat(rng_t *r, mat2_t M, double beta) {
    double a0 = M.m00 + M.m11, b0 = M.m10 - M.m01;
    double a1 = M.m00 - M.m11, b1 = M.m01 + M.m10;
    double r0 = 0.5 * beta * hypot(a0, b0);
    double r1 = 0.5 * beta * hypot(a1, b1);
    double l0 = log_bessel_i0(r0), l1 = log_bessel_i0(r1);
    double lmax = (l0 > l1) ? l0 : l1;
    double p0 = exp(l0 - lmax) / (exp(l0 - lmax) + exp(l1 - lmax));
    o2_t out;
    if (rng_u01(r) < p0) {
        out.s = 0;
        double phi = (r0 > 1e-14) ? atan2(b0, a0) : 0.0;
        out.th = phi + sample_von_mises(r, r0);
    } else {
        out.s = 1;
        double phi = (r1 > 1e-14) ? atan2(b1, a1) : 0.0;
        out.th = phi + sample_von_mises(r, r1);
    }
    return out;
}

/* ---- Sweeps for SU(2) Wilson, SU(2) HK, U(1), O(2), MH5B-2 ---- */
static void su2_staples(const quat_t *U, int site, int mu, int Lt, int Ls, quat_t st[6]) {
    int sp = step_site(site, mu, +1, Lt, Ls);
    int k = 0;
    for (int nu = 0; nu < 4; nu++) {
        if (nu == mu) continue;
        int sn = step_site(site, nu, +1, Lt, Ls);
        /* Forward staple: U(x+mu, nu) U(x+nu, mu)^+ U(x, nu)^+ -> U_e * st_fwd = plaq */
        st[k++] = qmul(qmul(U[sp*4 + nu], qconj(U[sn*4 + mu])), qconj(U[site*4 + nu]));
        /* Backward staple: U(x+mu-nu, nu)^+ U(x-nu, mu)^+ U(x-nu, nu) */
        int sm = step_site(site, nu, -1, Lt, Ls);
        int spm = step_site(sp, nu, -1, Lt, Ls);
        st[k++] = qmul(qmul(qconj(U[spm*4 + nu]), qconj(U[sm*4 + mu])), U[sm*4 + nu]);
    }
}

static void sweep_su2_wilson(quat_t *U, int Lt, int Ls, double b, rng_t *r, int do_or) {
    int V = Lt * Ls * Ls * Ls;
    quat_t st[6];
    for (int s = 0; s < V; s++) {
        for (int mu = 0; mu < 4; mu++) {
            su2_staples(U, s, mu, Lt, Ls, st);
            quat_t sum = {0,0,0,0};
            for (int k = 0; k < 6; k++) sum = qadd(sum, st[k]);
            double kn = qnorm(sum);
            if (!do_or) {
                if (kn < 1e-14) {
                    U[s*4 + mu] = q_rand_haar(r);
                } else {
                    quat_t v = qscale(sum, 1.0 / kn);
                    quat_t x = sample_su2_vmf(r, b * kn);
                    /* Maximize Re(U * sum) = kn * Re(U * v) => U = x * v^+ */
                    U[s*4 + mu] = qmul(x, qconj(v));
                }
            } else if (kn > 1e-12) {
                quat_t v = qscale(sum, 1.0 / kn);
                quat_t u = U[s*4 + mu];
                double d = u.w*v.w - u.x*v.x - u.y*v.y - u.z*v.z; /* Re(u * v) = dot(u, qconj(v)) */
                /* Reflect u across qconj(v): u' = 2 Re(u v) v^+ - u */
                quat_t vc = qconj(v);
                quat_t unew = {2.0*d*vc.w - u.w, 2.0*d*vc.x - u.x, 2.0*d*vc.y - u.y, 2.0*d*vc.z - u.z};
                U[s*4 + mu] = qnormed(unew);
            }
        }
    }
}

static void sweep_su2_hk(quat_t *U, int Lt, int Ls, double b, rng_t *r) {
    int V = Lt * Ls * Ls * Ls;
    quat_t st[6];
    double eps = fmin(1.2, 1.4 / sqrt(fmax(0.4, b)));
    for (int s = 0; s < V; s++) {
        for (int mu = 0; mu < 4; mu++) {
            su2_staples(U, s, mu, Lt, Ls, st);
            quat_t cur = U[s*4 + mu];
            double cur_lp = 0.0;
            for (int k = 0; k < 6; k++) {
                double w = cur.w*st[k].w - cur.x*st[k].x - cur.y*st[k].y - cur.z*st[k].z;
                cur_lp += eval_log_hk_su2(w, b);
            }
            for (int h = 0; h < 6; h++) {
                quat_t prop;
                if (h == 0 && rng_u01(r) < 0.15) {
                    prop = q_rand_haar(r);
                } else {
                    quat_t d = {1.0, eps * rng_gauss(r), eps * rng_gauss(r), eps * rng_gauss(r)};
                    prop = qmul(qnormed(d), cur);
                }
                double plp = 0.0;
                for (int k = 0; k < 6; k++) {
                    double w = prop.w*st[k].w - prop.x*st[k].x - prop.y*st[k].y - prop.z*st[k].z;
                    plp += eval_log_hk_su2(w, b);
                }
                double dL = plp - cur_lp;
                if (dL >= 0.0 || rng_u01(r) < exp(dL)) {
                    cur = prop; cur_lp = plp;
                }
            }
            U[s*4 + mu] = qnormed(cur);
        }
    }
}

static void sweep_u1(double *U, int Lt, int Ls, double b, int is_mh5b2, rng_t *r, int do_or) {
    int V = Lt * Ls * Ls * Ls;
    double st[6];
    for (int s = 0; s < V; s++) {
        for (int mu = 0; mu < 4; mu++) {
            int sp = step_site(s, mu, +1, Lt, Ls);
            int k = 0;
            for (int nu = 0; nu < 4; nu++) {
                if (nu == mu) continue;
                int sn = step_site(s, nu, +1, Lt, Ls);
                st[k++] = U[sp*4 + nu] - U[sn*4 + mu] - U[s*4 + nu];
                int sm = step_site(s, nu, -1, Lt, Ls);
                int spm = step_site(sp, nu, -1, Lt, Ls);
                st[k++] = -U[spm*4 + nu] - U[sm*4 + mu] + U[sm*4 + nu];
            }
            if (is_mh5b2) {
                U[s*4 + mu] = sample_mh5b2_link(r, st, U[s*4 + mu]);
            } else {
                double cs = 0.0, ss = 0.0;
                for (int j = 0; j < 6; j++) { cs += cos(st[j]); ss += sin(st[j]); }
                double R = hypot(cs, ss);
                double phi = atan2(-ss, cs); /* sum cos(th + st_j) = R cos(th - phi) */
                if (!do_or) {
                    U[s*4 + mu] = phi + sample_von_mises(r, b * R);
                } else if (R > 1e-12) {
                    U[s*4 + mu] = 2.0 * phi - U[s*4 + mu];
                }
            }
        }
    }
}

static void sweep_o2(o2_t *U, int Lt, int Ls, double b, rng_t *r) {
    int V = Lt * Ls * Ls * Ls;
    for (int s = 0; s < V; s++) {
        for (int mu = 0; mu < 4; mu++) {
            int sp = step_site(s, mu, +1, Lt, Ls);
            mat2_t M = {0,0,0,0};
            for (int nu = 0; nu < 4; nu++) {
                if (nu == mu) continue;
                int sn = step_site(s, nu, +1, Lt, Ls);
                o2_t s1 = o2_mul(o2_mul(U[sp*4 + nu], o2_inv(U[sn*4 + mu])), o2_inv(U[s*4 + nu]));
                /* Plaq = U_e * s1 => Tr(U_e * s1) = Tr(U_e^T * s1^T) = Tr(U_e^T * s1^{-1}) */
                mat2_t m1 = o2_to_mat2(o2_inv(s1));
                M.m00 += m1.m00; M.m01 += m1.m01; M.m10 += m1.m10; M.m11 += m1.m11;

                int sm = step_site(s, nu, -1, Lt, Ls);
                int spm = step_site(sp, nu, -1, Lt, Ls);
                o2_t s2 = o2_mul(o2_mul(o2_inv(U[spm*4 + nu]), o2_inv(U[sm*4 + mu])), U[sm*4 + nu]);
                mat2_t m2 = o2_to_mat2(o2_inv(s2));
                M.m00 += m2.m00; M.m01 += m2.m01; M.m10 += m2.m10; M.m11 += m2.m11;
            }
            U[s*4 + mu] = sample_o2_mat(r, M, b);
        }
    }
}

/* ---- Blocking kernels (0=ape2_4D, 1=ape2_RP_full, 2=ape2_RP_opt, 3=ape2_RP_strt) ---- */
static void get_kernel_params(int ktype, int mu, double *w0, double *w1, int trans[3], int *ntrans) {
    int is_t = (mu == 0);
    *ntrans = 0;
    if (ktype == 0) { /* ape2_4D(1/4) */
        *w0 = 0.4; *w1 = 0.1;
        for (int a = 0; a < 4; a++) if (a != mu) trans[(*ntrans)++] = a;
    } else if (ktype == 1) { /* ape2_RP_full(1/4) */
        if (is_t) { *w0 = 0.4; *w1 = 0.1; trans[0]=1; trans[1]=2; trans[2]=3; *ntrans=3; }
        else      { *w0 = 0.5; *w1 = 0.125; for (int a = 1; a < 4; a++) if (a != mu) trans[(*ntrans)++] = a; }
    } else if (ktype == 2) { /* ape2_RP_opt(1/2, 1/4) */
        if (is_t) { *w0 = 0.4; *w1 = 0.1; trans[0]=1; trans[1]=2; trans[2]=3; *ntrans=3; }
        else      { *w0 = 1.0/3.0; *w1 = 1.0/6.0; for (int a = 1; a < 4; a++) if (a != mu) trans[(*ntrans)++] = a; }
    } else { /* ape2_RP_strt(1/4) */
        if (is_t) { *w0 = 1.0; *w1 = 0.0; *ntrans=0; }
        else      { *w0 = 0.5; *w1 = 0.125; for (int a = 1; a < 4; a++) if (a != mu) trans[(*ntrans)++] = a; }
    }
}

static void block_su2(const quat_t *U, quat_t *V, int Lt, int Ls, int ktype, double pin_kappa, rng_t *r) {
    int Ltc = Lt / 2, Lsc = Ls / 2;
    for (int t = 0; t < Ltc; t++)
    for (int x = 0; x < Lsc; x++)
    for (int y = 0; y < Lsc; y++)
    for (int z = 0; z < Lsc; z++) {
        int cidx = site_idx(t, x, y, z, Ltc, Lsc);
        int f0 = site_idx(2*t, 2*x, 2*y, 2*z, Lt, Ls);
        for (int mu = 0; mu < 4; mu++) {
            double w0, w1; int trans[3], nt;
            get_kernel_params(ktype, mu, &w0, &w1, trans, &nt);
            int f1 = step_site(f0, mu, +1, Lt, Ls);
            int f2 = step_site(f1, mu, +1, Lt, Ls);
            quat_t str = qmul(U[f0*4 + mu], U[f1*4 + mu]);
            quat_t M = qscale(str, w0);
            for (int ti = 0; ti < nt; ti++) {
                int a = trans[ti];
                for (int sa = -1; sa <= 1; sa += 2) {
                    quat_t p;
                    if (sa == +1) {
                        int g0 = step_site(f0, a, +1, Lt, Ls);
                        int g1 = step_site(g0, mu, +1, Lt, Ls);
                        p = qmul(qmul(U[f0*4 + a], qmul(U[g0*4 + mu], U[g1*4 + mu])), qconj(U[f2*4 + a]));
                    } else {
                        int g0 = step_site(f0, a, -1, Lt, Ls);
                        int g1 = step_site(g0, mu, +1, Lt, Ls);
                        int g2 = step_site(f2, a, -1, Lt, Ls);
                        p = qmul(qmul(qconj(U[g0*4 + a]), qmul(U[g0*4 + mu], U[g1*4 + mu])), U[g2*4 + a]);
                    }
                    M = qadd(M, qscale(p, w1));
                }
            }
            quat_t B = (qnorm(M) > 1e-13) ? qnormed(M) : str;
            if (pin_kappa > 0.0) {
                quat_t noise = sample_su2_vmf(r, pin_kappa);
                V[cidx*4 + mu] = qmul(noise, B);
            } else {
                V[cidx*4 + mu] = B;
            }
        }
    }
}

static void block_u1(const double *U, double *V, int Lt, int Ls, int ktype, double pin_kappa, rng_t *r) {
    int Ltc = Lt / 2, Lsc = Ls / 2;
    for (int t = 0; t < Ltc; t++)
    for (int x = 0; x < Lsc; x++)
    for (int y = 0; y < Lsc; y++)
    for (int z = 0; z < Lsc; z++) {
        int cidx = site_idx(t, x, y, z, Ltc, Lsc);
        int f0 = site_idx(2*t, 2*x, 2*y, 2*z, Lt, Ls);
        for (int mu = 0; mu < 4; mu++) {
            double w0, w1; int trans[3], nt;
            get_kernel_params(ktype, mu, &w0, &w1, trans, &nt);
            int f1 = step_site(f0, mu, +1, Lt, Ls);
            int f2 = step_site(f1, mu, +1, Lt, Ls);
            double str = U[f0*4 + mu] + U[f1*4 + mu];
            double re = w0 * cos(str), im = w0 * sin(str);
            for (int ti = 0; ti < nt; ti++) {
                int a = trans[ti];
                for (int sa = -1; sa <= 1; sa += 2) {
                    double th;
                    if (sa == +1) {
                        int g0 = step_site(f0, a, +1, Lt, Ls);
                        int g1 = step_site(g0, mu, +1, Lt, Ls);
                        th = U[f0*4 + a] + U[g0*4 + mu] + U[g1*4 + mu] - U[f2*4 + a];
                    } else {
                        int g0 = step_site(f0, a, -1, Lt, Ls);
                        int g1 = step_site(g0, mu, +1, Lt, Ls);
                        int g2 = step_site(f2, a, -1, Lt, Ls);
                        th = -U[g0*4 + a] + U[g0*4 + mu] + U[g1*4 + mu] + U[g2*4 + a];
                    }
                    re += w1 * cos(th); im += w1 * sin(th);
                }
            }
            double B = (hypot(re, im) > 1e-13) ? atan2(im, re) : str;
            V[cidx*4 + mu] = (pin_kappa > 0.0) ? (B + sample_von_mises(r, pin_kappa)) : B;
        }
    }
}

static void block_o2(const o2_t *U, o2_t *V, int Lt, int Ls, int ktype, double pin_kappa, rng_t *r) {
    int Ltc = Lt / 2, Lsc = Ls / 2;
    for (int t = 0; t < Ltc; t++)
    for (int x = 0; x < Lsc; x++)
    for (int y = 0; y < Lsc; y++)
    for (int z = 0; z < Lsc; z++) {
        int cidx = site_idx(t, x, y, z, Ltc, Lsc);
        int f0 = site_idx(2*t, 2*x, 2*y, 2*z, Lt, Ls);
        for (int mu = 0; mu < 4; mu++) {
            double w0, w1; int trans[3], nt;
            get_kernel_params(ktype, mu, &w0, &w1, trans, &nt);
            int f1 = step_site(f0, mu, +1, Lt, Ls);
            int f2 = step_site(f1, mu, +1, Lt, Ls);
            o2_t str = o2_mul(U[f0*4 + mu], U[f1*4 + mu]);
            mat2_t M = o2_to_mat2(str);
            M.m00 *= w0; M.m01 *= w0; M.m10 *= w0; M.m11 *= w0;
            for (int ti = 0; ti < nt; ti++) {
                int a = trans[ti];
                for (int sa = -1; sa <= 1; sa += 2) {
                    o2_t p;
                    if (sa == +1) {
                        int g0 = step_site(f0, a, +1, Lt, Ls);
                        int g1 = step_site(g0, mu, +1, Lt, Ls);
                        p = o2_mul(o2_mul(U[f0*4 + a], o2_mul(U[g0*4 + mu], U[g1*4 + mu])), o2_inv(U[f2*4 + a]));
                    } else {
                        int g0 = step_site(f0, a, -1, Lt, Ls);
                        int g1 = step_site(g0, mu, +1, Lt, Ls);
                        int g2 = step_site(f2, a, -1, Lt, Ls);
                        p = o2_mul(o2_mul(o2_inv(U[g0*4 + a]), o2_mul(U[g0*4 + mu], U[g1*4 + mu])), U[g2*4 + a]);
                    }
                    mat2_t mp = o2_to_mat2(p);
                    M.m00 += w1*mp.m00; M.m01 += w1*mp.m01; M.m10 += w1*mp.m10; M.m11 += w1*mp.m11;
                }
            }
            o2_t B = mat2_polar_o2(M);
            if (pin_kappa > 0.0) {
                V[cidx*4 + mu] = sample_o2_mat(r, o2_to_mat2(B), pin_kappa);
            } else {
                V[cidx*4 + mu] = B;
            }
        }
    }
}

/* ---- Measurements: plaquettes (p_s, p_t, p_adj), 1x2 rectangles (r_t long-in-t, r_s long-in-s) ---- */
static void measure_plaq_rect_su2(const quat_t *U, int Lt, int Ls,
                                  double *ps, double *pt, double *padj,
                                  double *rt_long, double *rs_long) {
    int V = Lt * Ls * Ls * Ls;
    double s_ps = 0, s_pt = 0, s_pa = 0, s_rt = 0, s_rs = 0;
    int cnt_s = 0, cnt_t = 0, cnt_rt = 0, cnt_rs = 0;
    for (int s = 0; s < V; s++) {
        for (int mu = 0; mu < 4; mu++) {
            int sm = step_site(s, mu, +1, Lt, Ls);
            for (int nu = mu + 1; nu < 4; nu++) {
                int sn = step_site(s, nu, +1, Lt, Ls);
                quat_t wp = qmul(qmul(U[s*4 + mu], U[sm*4 + nu]), qmul(qconj(U[sn*4 + mu]), qconj(U[s*4 + nu])));
                double pf = wp.w;
                double pa = (4.0 * pf * pf - 1.0) / 3.0; /* (Tr_adj - 0)/3 = (4 w^2 - 1)/3 */
                s_pa += pa;
                if (mu == 0) { s_pt += pf; cnt_t++; }
                else         { s_ps += pf; cnt_s++; }
            }
        }
        /* Rectangles for WILSON_BLOCK_REFLECTION test:
         * r_t: long axis mu=0 (length 2 in time, width 1 in spatial nu=1,2,3):
         *   from s to s+nu: A goes +0, +nu, -0; B goes -0, +nu, +0; r_t = Re(A * B^+)!
         */
        for (int nu = 1; nu < 4; nu++) {
            int sn = step_site(s, nu, +1, Lt, Ls);
            int sp0 = step_site(s, 0, +1, Lt, Ls);
            int sm0 = step_site(s, 0, -1, Lt, Ls);
            int sm0n = step_site(sm0, nu, +1, Lt, Ls);
            quat_t A = qmul(qmul(U[s*4 + 0], U[sp0*4 + nu]), qconj(U[sn*4 + 0]));
            quat_t B = qmul(qmul(qconj(U[sm0*4 + 0]), U[sm0*4 + nu]), U[sm0n*4 + 0]);
            s_rt += A.w*B.w + A.x*B.x + A.y*B.y + A.z*B.z;
            cnt_rt++;
        }
        /* r_s: purely spatial 1x2 rectangles (long axis mu in {1,2,3}, short axis nu in {1,2,3}\{mu}) */
        for (int mu = 1; mu < 4; mu++) {
            int spm = step_site(s, mu, +1, Lt, Ls);
            int smm = step_site(s, mu, -1, Lt, Ls);
            for (int nu = 1; nu < 4; nu++) {
                if (nu == mu) continue;
                int sn = step_site(s, nu, +1, Lt, Ls);
                int smmn = step_site(smm, nu, +1, Lt, Ls);
                quat_t A = qmul(qmul(U[s*4 + mu], U[spm*4 + nu]), qconj(U[sn*4 + mu]));
                quat_t B = qmul(qmul(qconj(U[smm*4 + mu]), U[smm*4 + nu]), U[smmn*4 + mu]);
                s_rs += A.w*B.w + A.x*B.x + A.y*B.y + A.z*B.z;
                cnt_rs++;
            }
        }
    }
    *ps = s_ps / cnt_s; *pt = s_pt / cnt_t; *padj = s_pa / (cnt_s + cnt_t);
    *rt_long = s_rt / cnt_rt; *rs_long = s_rs / cnt_rs;
}

/* ---- Exact 4D Adjoint Covariant Laplacian Gap lambda_0(-Delta_U^adj) for SU(2) via Lanczos ---- */
/* (-Delta_U^adj phi)(x) = 8 phi(x) - sum_{mu=0..3} [ Ad(U(x,mu)) phi(x+mu) + Ad(U(x-mu,mu)^+) phi(x-mu) ] */
static inline void ad_apply(quat_t q, const double v[3], double out[3]) {
    /* Ad(q) v = q (0, v) q^+ */
    double t0 = -q.x*v[0] - q.y*v[1] - q.z*v[2];
    double t1 =  q.w*v[0] + q.y*v[2] - q.z*v[1];
    double t2 =  q.w*v[1] - q.x*v[2] + q.z*v[0];
    double t3 =  q.w*v[2] + q.x*v[1] - q.y*v[0];
    out[0] = -t0*q.x + t1*q.w - t2*q.z + t3*q.y;
    out[1] = -t0*q.y + t1*q.z + t2*q.w - t3*q.x;
    out[2] = -t0*q.z - t1*q.y + t2*q.x + t3*q.w;
}

static double lanczos_adj_gap_su2(const quat_t *U, int Lt, int Ls, int steps, rng_t *r) {
    int V = Lt * Ls * Ls * Ls;
    int N = 3 * V;
    double *q_prev = (double *)calloc(N, sizeof(double));
    double *q_curr = (double *)malloc(N * sizeof(double));
    double *w      = (double *)malloc(N * sizeof(double));
    double norm = 0.0;
    for (int i = 0; i < N; i++) { q_curr[i] = rng_gauss(r); norm += q_curr[i]*q_curr[i]; }
    norm = sqrt(norm);
    for (int i = 0; i < N; i++) q_curr[i] /= norm;

    int m = (steps < N) ? steps : N;
    double *alpha = (double *)calloc(m, sizeof(double));
    double *beta  = (double *)calloc(m + 1, sizeof(double));

    for (int k = 0; k < m; k++) {
        /* w = (-Delta_U^adj) q_curr */
        for (int s = 0; s < V; s++) {
            double acc[3] = {8.0*q_curr[3*s], 8.0*q_curr[3*s+1], 8.0*q_curr[3*s+2]};
            for (int mu = 0; mu < 4; mu++) {
                int sp = step_site(s, mu, +1, Lt, Ls);
                int sm = step_site(s, mu, -1, Lt, Ls);
                double tmp[3];
                ad_apply(U[s*4 + mu], &q_curr[3*sp], tmp);
                acc[0] -= tmp[0]; acc[1] -= tmp[1]; acc[2] -= tmp[2];
                ad_apply(qconj(U[sm*4 + mu]), &q_curr[3*sm], tmp);
                acc[0] -= tmp[0]; acc[1] -= tmp[1]; acc[2] -= tmp[2];
            }
            w[3*s] = acc[0]; w[3*s+1] = acc[1]; w[3*s+2] = acc[2];
        }
        if (k > 0) for (int i = 0; i < N; i++) w[i] -= beta[k] * q_prev[i];
        double a = 0.0;
        for (int i = 0; i < N; i++) a += q_curr[i] * w[i];
        alpha[k] = a;
        double bn2 = 0.0;
        for (int i = 0; i < N; i++) { w[i] -= a * q_curr[i]; bn2 += w[i] * w[i]; }
        double bn = sqrt(bn2);
        beta[k+1] = bn;
        if (bn < 1e-13) { m = k + 1; break; }
        memcpy(q_prev, q_curr, N * sizeof(double));
        for (int i = 0; i < N; i++) q_curr[i] = w[i] / bn;
    }

    /* Bisection on Sturm sequence for smallest eigenvalue of tridiagonal (alpha, beta) in [0, 16] */
    double lo = 0.0, hi = 16.0;
    for (int it = 0; it < 52; it++) {
        double mid = 0.5 * (lo + hi);
        int neg = 0;
        double d = alpha[0] - mid;
        if (d < 0.0) neg++;
        for (int k = 1; k < m; k++) {
            double denom = (fabs(d) < 1e-30) ? (d >= 0 ? 1e-30 : -1e-30) : d;
            d = (alpha[k] - mid) - (beta[k] * beta[k]) / denom;
            if (d < 0.0) neg++;
        }
        if (neg > 0) hi = mid; else lo = mid;
    }
    free(q_prev); free(q_curr); free(w); free(alpha); free(beta);
    return 0.5 * (lo + hi);
}

/* ---- Slice observables for time-slice correlators on Lt x Ls^3 ----
 * For each time slice t in 0..Lt-1, compute 4 real observables:
 *   obs[t][0] = avg spatial fundamental plaquette Re W_p
 *   obs[t][1] = avg spatial adjoint / charge-2 plaquette
 *   obs[t][2] = avg spatial fundamental Polyakov loop (winding around x,y,z)
 *   obs[t][3] = avg spatial adjoint / charge-2 Polyakov loop (winding around x,y,z)
 */
static void slice_obs_su2(const quat_t *U, int Lt, int Ls, double *obs_out) {
    int Ls3 = Ls * Ls * Ls;
    for (int t = 0; t < Lt; t++) {
        double pf = 0, pa = 0, wf = 0, wa = 0;
        for (int x = 0; x < Ls; x++)
        for (int y = 0; y < Ls; y++)
        for (int z = 0; z < Ls; z++) {
            int s = site_idx(t, x, y, z, Lt, Ls);
            for (int mu = 1; mu < 4; mu++) {
                int sm = step_site(s, mu, +1, Lt, Ls);
                for (int nu = mu + 1; nu < 4; nu++) {
                    int sn = step_site(s, nu, +1, Lt, Ls);
                    quat_t wp = qmul(qmul(U[s*4 + mu], U[sm*4 + nu]), qmul(qconj(U[sn*4 + mu]), qconj(U[s*4 + nu])));
                    pf += wp.w;
                    pa += (4.0 * wp.w * wp.w - 1.0) / 3.0;
                }
            }
        }
        /* Spatial Polyakov loops along x, y, z (use Re(W) for fund and (4 w^2 - 1)/3 for adj) */
        for (int dir = 1; dir <= 3; dir++) {
            for (int a = 0; a < Ls; a++)
            for (int b = 0; b < Ls; b++) {
                quat_t prod = {1,0,0,0};
                for (int c = 0; c < Ls; c++) {
                    int x = (dir==1)?c:((dir==2)?a:a);
                    int y = (dir==1)?a:((dir==2)?c:b);
                    int z = (dir==1)?b:((dir==2)?b:c);
                    int s = site_idx(t, x, y, z, Lt, Ls);
                    prod = qmul(prod, U[s*4 + dir]);
                }
                wf += prod.w;
                wa += (4.0 * prod.w * prod.w - 1.0) / 3.0;
            }
        }
        obs_out[4*t + 0] = pf / (3.0 * Ls3);
        obs_out[4*t + 1] = pa / (3.0 * Ls3);
        obs_out[4*t + 2] = wf / (3.0 * Ls * Ls);
        obs_out[4*t + 3] = wa / (3.0 * Ls * Ls);
    }
}

static void slice_obs_u1(const double *U, int Lt, int Ls, double *obs_out) {
    int Ls3 = Ls * Ls * Ls;
    for (int t = 0; t < Lt; t++) {
        double pf = 0, pa = 0, wf = 0, wa = 0;
        for (int x = 0; x < Ls; x++)
        for (int y = 0; y < Ls; y++)
        for (int z = 0; z < Ls; z++) {
            int s = site_idx(t, x, y, z, Lt, Ls);
            for (int mu = 1; mu < 4; mu++) {
                int sm = step_site(s, mu, +1, Lt, Ls);
                for (int nu = mu + 1; nu < 4; nu++) {
                    int sn = step_site(s, nu, +1, Lt, Ls);
                    double th = U[s*4 + mu] + U[sm*4 + nu] - U[sn*4 + mu] - U[s*4 + nu];
                    pf += cos(th);
                    pa += cos(2.0 * th);
                }
            }
        }
        for (int dir = 1; dir <= 3; dir++) {
            for (int a = 0; a < Ls; a++)
            for (int b = 0; b < Ls; b++) {
                double th = 0.0;
                for (int c = 0; c < Ls; c++) {
                    int x = (dir==1)?c:((dir==2)?a:a);
                    int y = (dir==1)?a:((dir==2)?c:b);
                    int z = (dir==1)?b:((dir==2)?b:c);
                    int s = site_idx(t, x, y, z, Lt, Ls);
                    th += U[s*4 + dir];
                }
                wf += cos(th);
                wa += cos(2.0 * th);
            }
        }
        obs_out[4*t + 0] = pf / (3.0 * Ls3);
        obs_out[4*t + 1] = pa / (3.0 * Ls3);
        obs_out[4*t + 2] = wf / (3.0 * Ls * Ls);
        obs_out[4*t + 3] = wa / (3.0 * Ls * Ls);
    }
}

static void slice_obs_o2(const o2_t *U, int Lt, int Ls, double *obs_out) {
    int Ls3 = Ls * Ls * Ls;
    for (int t = 0; t < Lt; t++) {
        double pf = 0, pa = 0, wf = 0, wa = 0;
        for (int x = 0; x < Ls; x++)
        for (int y = 0; y < Ls; y++)
        for (int z = 0; z < Ls; z++) {
            int s = site_idx(t, x, y, z, Lt, Ls);
            for (int mu = 1; mu < 4; mu++) {
                int sm = step_site(s, mu, +1, Lt, Ls);
                for (int nu = mu + 1; nu < 4; nu++) {
                    int sn = step_site(s, nu, +1, Lt, Ls);
                    o2_t wp = o2_mul(o2_mul(U[s*4 + mu], U[sm*4 + nu]), o2_mul(o2_inv(U[sn*4 + mu]), o2_inv(U[s*4 + nu])));
                    pf += (wp.s == 0) ? cos(wp.th) : 0.0;
                    pa += (wp.s == 0) ? cos(2.0 * wp.th) : 0.0; /* neutral spin-2 trace/2 */
                }
            }
        }
        for (int dir = 1; dir <= 3; dir++) {
            for (int a = 0; a < Ls; a++)
            for (int b = 0; b < Ls; b++) {
                o2_t prod = {0, 0.0};
                for (int c = 0; c < Ls; c++) {
                    int x = (dir==1)?c:((dir==2)?a:a);
                    int y = (dir==1)?a:((dir==2)?c:b);
                    int z = (dir==1)?b:((dir==2)?b:c);
                    int s = site_idx(t, x, y, z, Lt, Ls);
                    prod = o2_mul(prod, U[s*4 + dir]);
                }
                wf += (prod.s == 0) ? cos(prod.th) : 0.0;
                wa += (prod.s == 0) ? cos(2.0 * prod.th) : 0.0;
            }
        }
        obs_out[4*t + 0] = pf / (3.0 * Ls3);
        obs_out[4*t + 1] = pa / (3.0 * Ls3);
        obs_out[4*t + 2] = wf / (3.0 * Ls * Ls);
        obs_out[4*t + 3] = wa / (3.0 * Ls * Ls);
    }
}

/* ---- Exported API 1: 2-step cascade + p_t^2 - r_t reflection test on 8^4 -> 4^4 -> 2^4 ---- */
/* Returns 3*5 = 15 numbers per level (j=0,1,2):
 *   out[6*j + 0] = p_s,  out[6*j + 1] = p_t,  out[6*j + 2] = p_adj,
 *   out[6*j + 3] = r_t,  out[6*j + 4] = r_s,  out[6*j + 5] = lambda_0(-Delta_U^adj)
 */
void run_cascade_experiment(int model, double b, int ktype, double pin_alpha,
                            int L, int n_therm, int n_meas, int n_sep,
                            uint64_t seed, double *out18) {
    rng_t rng; rng_seed(&rng, seed);
    memset(out18, 0, 18 * sizeof(double));
    int V0 = L * L * L * L;
    int L1 = L / 2, V1 = L1*L1*L1*L1;
    int L2 = L / 4, V2 = L2*L2*L2*L2;
    double pin_k = (pin_alpha > 0.0) ? (pin_alpha * b) : 0.0;

    if (model == 0 || model == 1) {
        quat_t *U0 = (quat_t *)malloc(4 * V0 * sizeof(quat_t));
        quat_t *U1 = (quat_t *)malloc(4 * V1 * sizeof(quat_t));
        quat_t *U2 = (quat_t *)malloc(4 * V2 * sizeof(quat_t));
        for (int i = 0; i < 4 * V0; i++) { U0[i].w = 1; U0[i].x = U0[i].y = U0[i].z = 0; }
        for (int it = 0; it < n_therm; it++) {
            if (model == 0) { sweep_su2_wilson(U0, L, L, b, &rng, 0); sweep_su2_wilson(U0, L, L, b, &rng, 1); }
            else            { sweep_su2_hk(U0, L, L, b, &rng); }
        }
        for (int m = 0; m < n_meas; m++) {
            for (int s = 0; s < n_sep; s++) {
                if (model == 0) { sweep_su2_wilson(U0, L, L, b, &rng, 0); sweep_su2_wilson(U0, L, L, b, &rng, 1); }
                else            { sweep_su2_hk(U0, L, L, b, &rng); }
            }
            block_su2(U0, U1, L, L, ktype, pin_k, &rng);
            block_su2(U1, U2, L1, L1, ktype, pin_k, &rng);
            const quat_t *Us[3] = {U0, U1, U2};
            int Ls_arr[3] = {L, L1, L2};
            for (int j = 0; j < 3; j++) {
                double ps, pt, pa, rt, rs;
                measure_plaq_rect_su2(Us[j], Ls_arr[j], Ls_arr[j], &ps, &pt, &pa, &rt, &rs);
                double l0 = lanczos_adj_gap_su2(Us[j], Ls_arr[j], Ls_arr[j], 64, &rng);
                out18[6*j + 0] += ps; out18[6*j + 1] += pt; out18[6*j + 2] += pa;
                out18[6*j + 3] += rt; out18[6*j + 4] += rs; out18[6*j + 5] += l0;
            }
        }
        for (int i = 0; i < 18; i++) out18[i] /= (double)n_meas;
        free(U0); free(U1); free(U2);
    } else if (model == 2 || model == 4) {
        int is_mh = (model == 4);
        double *U0 = (double *)calloc(4 * V0, sizeof(double));
        double *U1 = (double *)calloc(4 * V1, sizeof(double));
        double *U2 = (double *)calloc(4 * V2, sizeof(double));
        for (int it = 0; it < n_therm; it++) {
            sweep_u1(U0, L, L, b, is_mh, &rng, 0);
            if (!is_mh) sweep_u1(U0, L, L, b, 0, &rng, 1);
        }
        for (int m = 0; m < n_meas; m++) {
            for (int s = 0; s < n_sep; s++) {
                sweep_u1(U0, L, L, b, is_mh, &rng, 0);
                if (!is_mh) sweep_u1(U0, L, L, b, 0, &rng, 1);
            }
            block_u1(U0, U1, L, L, ktype, pin_k, &rng);
            block_u1(U1, U2, L1, L1, ktype, pin_k, &rng);
            const double *Us[3] = {U0, U1, U2};
            int Ls_arr[3] = {L, L1, L2};
            for (int j = 0; j < 3; j++) {
                int Lj = Ls_arr[j], Vj = Lj*Lj*Lj*Lj;
                double s_ps=0, s_pt=0, s_pa=0, s_rt=0, s_rs=0;
                int cs=0, ct=0, crt=0, crs=0;
                for (int s = 0; s < Vj; s++) {
                    for (int mu = 0; mu < 4; mu++) {
                        int sm = step_site(s, mu, +1, Lj, Lj);
                        for (int nu = mu + 1; nu < 4; nu++) {
                            int sn = step_site(s, nu, +1, Lj, Lj);
                            double th = Us[j][s*4+mu] + Us[j][sm*4+nu] - Us[j][sn*4+mu] - Us[j][s*4+nu];
                            s_pa += cos(2.0 * th);
                            if (mu == 0) { s_pt += cos(th); ct++; }
                            else         { s_ps += cos(th); cs++; }
                        }
                    }
                    for (int nu = 1; nu < 4; nu++) {
                        int sn = step_site(s, nu, +1, Lj, Lj);
                        int sp0 = step_site(s, 0, +1, Lj, Lj);
                        int sm0 = step_site(s, 0, -1, Lj, Lj);
                        int sm0n = step_site(sm0, nu, +1, Lj, Lj);
                        double A = Us[j][s*4+0] + Us[j][sp0*4+nu] - Us[j][sn*4+0];
                        double B = -Us[j][sm0*4+0] + Us[j][sm0*4+nu] + Us[j][sm0n*4+0];
                        s_rt += cos(A - B); crt++;
                    }
                    for (int mu = 1; mu < 4; mu++) {
                        int spm = step_site(s, mu, +1, Lj, Lj);
                        int smm = step_site(s, mu, -1, Lj, Lj);
                        for (int nu = 1; nu < 4; nu++) {
                            if (nu == mu) continue;
                            int sn = step_site(s, nu, +1, Lj, Lj);
                            int smmn = step_site(smm, nu, +1, Lj, Lj);
                            double A = Us[j][s*4+mu] + Us[j][spm*4+nu] - Us[j][sn*4+mu];
                            double B = -Us[j][smm*4+mu] + Us[j][smm*4+nu] + Us[j][smmn*4+mu];
                            s_rs += cos(A - B); crs++;
                        }
                    }
                }
                out18[6*j + 0] += s_ps/cs; out18[6*j + 1] += s_pt/ct; out18[6*j + 2] += s_pa/(cs+ct);
                out18[6*j + 3] += s_rt/crt; out18[6*j + 4] += s_rs/crs; out18[6*j + 5] += 0.0;
            }
        }
        for (int i = 0; i < 18; i++) out18[i] /= (double)n_meas;
        free(U0); free(U1); free(U2);
    } else if (model == 3) {
        o2_t *U0 = (o2_t *)calloc(4 * V0, sizeof(o2_t));
        o2_t *U1 = (o2_t *)calloc(4 * V1, sizeof(o2_t));
        o2_t *U2 = (o2_t *)calloc(4 * V2, sizeof(o2_t));
        for (int it = 0; it < n_therm; it++) sweep_o2(U0, L, L, b, &rng);
        for (int m = 0; m < n_meas; m++) {
            for (int s = 0; s < n_sep; s++) sweep_o2(U0, L, L, b, &rng);
            block_o2(U0, U1, L, L, ktype, pin_k, &rng);
            block_o2(U1, U2, L1, L1, ktype, pin_k, &rng);
            const o2_t *Us[3] = {U0, U1, U2};
            int Ls_arr[3] = {L, L1, L2};
            for (int j = 0; j < 3; j++) {
                int Lj = Ls_arr[j], Vj = Lj*Lj*Lj*Lj;
                double s_ps=0, s_pt=0, s_pa=0, s_rt=0;
                int cs=0, ct=0, crt=0;
                for (int s = 0; s < Vj; s++) {
                    for (int mu = 0; mu < 4; mu++) {
                        int sm = step_site(s, mu, +1, Lj, Lj);
                        for (int nu = mu + 1; nu < 4; nu++) {
                            int sn = step_site(s, nu, +1, Lj, Lj);
                            o2_t wp = o2_mul(o2_mul(Us[j][s*4+mu], Us[j][sm*4+nu]), o2_mul(o2_inv(Us[j][sn*4+mu]), o2_inv(Us[j][s*4+nu])));
                            double pf = (wp.s == 0) ? cos(wp.th) : 0.0;
                            double pa = (wp.s == 0) ? cos(2.0 * wp.th) : 0.0;
                            s_pa += pa;
                            if (mu == 0) { s_pt += pf; ct++; } else { s_ps += pf; cs++; }
                        }
                    }
                    for (int nu = 1; nu < 4; nu++) {
                        int sn = step_site(s, nu, +1, Lj, Lj);
                        int sp0 = step_site(s, 0, +1, Lj, Lj);
                        int sm0 = step_site(s, 0, -1, Lj, Lj);
                        int sm0n = step_site(sm0, nu, +1, Lj, Lj);
                        o2_t A = o2_mul(o2_mul(Us[j][s*4+0], Us[j][sp0*4+nu]), o2_inv(Us[j][sn*4+0]));
                        o2_t B = o2_mul(o2_mul(o2_inv(Us[j][sm0*4+0]), Us[j][sm0*4+nu]), Us[j][sm0n*4+0]);
                        o2_t ab = o2_mul(A, o2_inv(B));
                        s_rt += (ab.s == 0) ? cos(ab.th) : 0.0; crt++;
                    }
                }
                out18[6*j + 0] += s_ps/cs; out18[6*j + 1] += s_pt/ct; out18[6*j + 2] += s_pa/(cs+ct);
                out18[6*j + 3] += s_rt/crt; out18[6*j + 4] += 0.0; out18[6*j + 5] += 0.0;
            }
        }
        for (int i = 0; i < 18; i++) out18[i] /= (double)n_meas;
        free(U0); free(U1); free(U2);
    }
}

/* ---- Exported API 2: Coarse OS-RP Slice Correlators on (Ls^3 x Lt) -> ((Ls/2)^3 x (Lt/2)) ----
 * Stores n_meas * (Lt/2) * 4 coarse slice observables into obs_buf (for exact jackknife & canonical correlation in Python!)
 * Also returns fine mean plaquette & coarse (ps, pt, rt) in meta4[4].
 */
void run_coarse_slice_lab(int model, double b, int ktype, double pin_alpha,
                          int Lt, int Ls, int n_therm, int n_meas, int n_sep,
                          uint64_t seed, double *obs_buf, double *meta4) {
    rng_t rng; rng_seed(&rng, seed);
    int V0 = Lt * Ls * Ls * Ls;
    int Ltc = Lt / 2, Lsc = Ls / 2;
    int V1 = Ltc * Lsc * Lsc * Lsc;
    double pin_k = (pin_alpha > 0.0) ? (pin_alpha * b) : 0.0;
    meta4[0] = meta4[1] = meta4[2] = meta4[3] = 0.0;

    if (model == 0 || model == 1) {
        quat_t *U0 = (quat_t *)malloc(4 * V0 * sizeof(quat_t));
        quat_t *U1 = (quat_t *)malloc(4 * V1 * sizeof(quat_t));
        for (int i = 0; i < 4 * V0; i++) { U0[i].w = 1; U0[i].x = U0[i].y = U0[i].z = 0; }
        for (int it = 0; it < n_therm; it++) {
            if (model == 0) { sweep_su2_wilson(U0, Lt, Ls, b, &rng, 0); sweep_su2_wilson(U0, Lt, Ls, b, &rng, 1); }
            else            { sweep_su2_hk(U0, Lt, Ls, b, &rng); }
        }
        for (int m = 0; m < n_meas; m++) {
            for (int s = 0; s < n_sep; s++) {
                if (model == 0) { sweep_su2_wilson(U0, Lt, Ls, b, &rng, 0); sweep_su2_wilson(U0, Lt, Ls, b, &rng, 1); }
                else            { sweep_su2_hk(U0, Lt, Ls, b, &rng); }
            }
            block_su2(U0, U1, Lt, Ls, ktype, pin_k, &rng);
            slice_obs_su2(U1, Ltc, Lsc, &obs_buf[m * Ltc * 4]);
            double ps, pt, pa, rt, rs;
            measure_plaq_rect_su2(U1, Ltc, Lsc, &ps, &pt, &pa, &rt, &rs);
            meta4[0] += ps; meta4[1] += pt; meta4[2] += rt; meta4[3] += pa;
        }
        for (int i = 0; i < 4; i++) meta4[i] /= (double)n_meas;
        free(U0); free(U1);
    } else if (model == 2 || model == 4) {
        int is_mh = (model == 4);
        double *U0 = (double *)calloc(4 * V0, sizeof(double));
        double *U1 = (double *)calloc(4 * V1, sizeof(double));
        for (int it = 0; it < n_therm; it++) {
            sweep_u1(U0, Lt, Ls, b, is_mh, &rng, 0);
            if (!is_mh) sweep_u1(U0, Lt, Ls, b, 0, &rng, 1);
        }
        for (int m = 0; m < n_meas; m++) {
            for (int s = 0; s < n_sep; s++) {
                sweep_u1(U0, Lt, Ls, b, is_mh, &rng, 0);
                if (!is_mh) sweep_u1(U0, Lt, Ls, b, 0, &rng, 1);
            }
            block_u1(U0, U1, Lt, Ls, ktype, pin_k, &rng);
            slice_obs_u1(U1, Ltc, Lsc, &obs_buf[m * Ltc * 4]);
            /* meta4: ps, pt, rt, pa on U1 */
            double s_ps=0, s_pt=0, s_pa=0; int cs=0, ct=0;
            for (int s = 0; s < V1; s++) {
                for (int mu = 0; mu < 4; mu++) {
                    int sm = step_site(s, mu, +1, Ltc, Lsc);
                    for (int nu = mu + 1; nu < 4; nu++) {
                        int sn = step_site(s, nu, +1, Ltc, Lsc);
                        double th = U1[s*4+mu] + U1[sm*4+nu] - U1[sn*4+mu] - U1[s*4+nu];
                        s_pa += cos(2.0 * th);
                        if (mu == 0) { s_pt += cos(th); ct++; } else { s_ps += cos(th); cs++; }
                    }
                }
            }
            meta4[0] += s_ps/cs; meta4[1] += s_pt/ct; meta4[2] += 0.0; meta4[3] += s_pa/(cs+ct);
        }
        for (int i = 0; i < 4; i++) meta4[i] /= (double)n_meas;
        free(U0); free(U1);
    } else if (model == 3) {
        o2_t *U0 = (o2_t *)calloc(4 * V0, sizeof(o2_t));
        o2_t *U1 = (o2_t *)calloc(4 * V1, sizeof(o2_t));
        for (int it = 0; it < n_therm; it++) sweep_o2(U0, Lt, Ls, b, &rng);
        for (int m = 0; m < n_meas; m++) {
            for (int s = 0; s < n_sep; s++) sweep_o2(U0, Lt, Ls, b, &rng);
            block_o2(U0, U1, Lt, Ls, ktype, pin_k, &rng);
            slice_obs_o2(U1, Ltc, Lsc, &obs_buf[m * Ltc * 4]);
            double s_ps=0, s_pt=0, s_pa=0; int cs=0, ct=0;
            for (int s = 0; s < V1; s++) {
                for (int mu = 0; mu < 4; mu++) {
                    int sm = step_site(s, mu, +1, Ltc, Lsc);
                    for (int nu = mu + 1; nu < 4; nu++) {
                        int sn = step_site(s, nu, +1, Ltc, Lsc);
                        o2_t wp = o2_mul(o2_mul(U1[s*4+mu], U1[sm*4+nu]), o2_mul(o2_inv(U1[sn*4+mu]), o2_inv(U1[s*4+nu])));
                        double pf = (wp.s == 0) ? cos(wp.th) : 0.0;
                        double pa = (wp.s == 0) ? cos(2.0 * wp.th) : 0.0;
                        s_pa += pa;
                        if (mu == 0) { s_pt += pf; ct++; } else { s_ps += pf; cs++; }
                    }
                }
            }
            meta4[0] += s_ps/cs; meta4[1] += s_pt/ct; meta4[2] += 0.0; meta4[3] += s_pa/(cs+ct);
        }
        for (int i = 0; i < 4; i++) meta4[i] /= (double)n_meas;
        free(U0); free(U1);
    }
}
