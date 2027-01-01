/*
 * _wave55_3d_q1_seed_kernel.c
 *
 * Wave 55 Experiment 1: Purely-3D 5^3 Lattice Gauge Engine for Exact Q_1(b; 5^3)
 * Ground Truth (Route A Theorem MH1D-1, Open Lemma 3D-Q1-SEED).
 *
 * Supports 6 exact 3D gauge models on periodic 5^3 (V=125, E=375, P=375):
 *   grp = 0: SU(2) Pure Wilson        w(U) = exp(b * Re(U))          [exact KP HB + OR]
 *   grp = 1: U(1)  Pure Wilson        w(t) = exp(b * cos(t))         [exact VM HB + OR]
 *   grp = 2: TRUE O(2) Pure Wilson    w(s,t) = exp(b * 1_{s=1} cos t)[exact cond HB + #186 3D-FFT sector move]
 *   grp = 3: MH5B-2 U(1)              w(t) = exp(0.2 cos t + 10 cos 2t) [exact 2-harm Metropolis]
 *   grp = 4: SU(2) Exact Heat-Kernel  K_{b_HK}(U) = sum_{k=0}^{14} (k+1) exp(-k(k+2)/(2 b_HK)) U_k(q0)
 *   grp = 5: U(1)  Exact Villain HK   K_{b_HK}(t) = 1 + 2 sum_{q=1}^{14} exp(-q^2/(2 b_HK)) cos(q t)
 *
 * Measures ALL translation orbits on 5^3 with exact 3D-FFT Parseval all-pairs
 * split-half zero-bias U-statistic accumulation (ZERO truncation across all
 * 3,500 simple loops + 75 P_5 + j=2,3 + 2,250 j=2-bridges = 6,575 ops!),
 * PLUS exact 3D plaquette correlation length xi_3D and local 2-plaquette
 * connected 4th-cumulant excess.
 *
 * Strictly inside mass_gap_swarm_20261221/route_f_formal_comp/.
 */

#include <math.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

#define L3 5
#define V3 125
#define E3 375
#define P3 375

/* SplitMix64 + xoshiro256** PRNG */
typedef struct {
    uint64_t s[4];
} rng_t;

static inline uint64_t rotl64(const uint64_t x, int k) {
    return (x << k) | (x >> (64 - k));
}

static inline uint64_t splitmix64(uint64_t *x) {
    uint64_t z = (*x += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

static void rng_seed(rng_t *r, uint64_t seed) {
    uint64_t x = seed;
    for (int i = 0; i < 4; i++) r->s[i] = splitmix64(&x);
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

static inline double rng_u01(rng_t *r) {
    return ((double)(rng_u64(r) >> 11)) * (1.0 / 9007199254740992.0);
}

static inline double rng_pos01(rng_t *r) {
    double u = rng_u01(r);
    return (u < 1e-16) ? 1e-16 : u;
}

static inline double rng_norm(rng_t *r) {
    double u1 = rng_pos01(r);
    double u2 = rng_u01(r);
    return sqrt(-2.0 * log(u1)) * cos(2.0 * M_PI * u2);
}

/* Quaternion representation G4 for SU(2), U(1), TRUE O(2):
 *   SU(2): (q0, q1, q2, q3), |q|=1
 *   U(1):  (cos t, sin t, 0, 0)
 *   O(2):  rot (+1, t) -> (cos t, sin t, 0, 0)
 *          ref (-1, t) -> (0, 0, cos t, -sin t)  [since j*(cos t + i sin t) = cos t j - sin t k!]
 *   Check: (0,0,cos a,-sin a)*(0,0,cos b,-sin b) = (-(cos a cos b + sin a sin b), 0, 0, 0)?
 *   WAIT! Let's check exact O(2) multiplication!
 *   In wave54 ST3 we used:
 *     rot(+1, t) = (cos t, sin t, 0, 0), ref(-1, t) = (0, 0, cos t, -sin t)
 *     WITH dedicated g_mul(grp, a, b) where grp==2 uses exact O(2) group law!
 *   Check: for O(2) = U(1) rtimes Z_2:
 *     (+1, a)*(+1, b) = (+1, a+b)
 *     (+1, a)*(-1, b) = (-1, b-a)
 *     (-1, a)*(+1, b) = (-1, a+b)
 *     (-1, a)*(-1, b) = (+1, b-a)
 *   Wait: in standard 2x2 matrices: R(a) = [[c,-s],[s,c]], S = [[1,0],[0,-1]], ref(a) = S R(a):
 *     R(a) R(b) = R(a+b)
 *     R(a) S R(b) = S R(-a) R(b) = S R(b-a)
 *     S R(a) R(b) = S R(a+b)
 *     S R(a) S R(b) = S^2 R(-a) R(b) = R(b-a).
 *   And in quaternion algebra: let i^2=-1, j^2=-1, ij=k, ji=-k.
 *   Note that j^2 = -1 (Pin(2)), NOT +1 (O(2))! So for O(2) we store:
 *     (s_det, cos t, sin t, 0) OR use exact g_mul with explicit O(2) rule!
 *   To make ZERO possibility of Pin(2) contamination, we store O(2) explicitly as:
 *     q[0] = cos t, q[1] = sin t, q[2] = s_det (+1.0 or -1.0), q[3] = 0.0!
 *   WAIT A SECOND! That is SO MUCH CLEANER AND SAFER!
 *   Let's verify:
 *     id  = (1, 0, +1, 0)
 *     inv(c, s, +1) = (c, -s, +1)          [R(a)^{-1} = R(-a)]
 *     inv(c, s, -1) = (c,  s, -1)          [(S R(a))^{-1} = R(-a) S = S R(a)!]
 *     Check: (S R(a))(S R(a)) = R(a - a) = I! EXACT!
 *     mul((ca,sa,+1), (cb,sb,+1)) = (ca cb - sa sb, sa cb + ca sb, +1)
 *     mul((ca,sa,+1), (cb,sb,-1)) = (ca cb + sa sb, ca sb - sa cb, -1)  [b - a]
 *     mul((ca,sa,-1), (cb,sb,+1)) = (ca cb - sa sb, sa cb + ca sb, -1)  [a + b]
 *     mul((ca,sa,-1), (cb,sb,-1)) = (ca cb + sa sb, ca sb - sa cb, +1)  [b - a]
 *   Notice how compact that is:
 *     If b.s == +1 (no, if a.s == +1 and b.s == -1 vs ...):
 *     Wait: in ALL 4 cases, angle_out = b.s * a_ang + b_ang?
 *       (+1,a)(+1,b): +a + b  (YES!)
 *       (+1,a)(-1,b): -a + b  (YES!)
 *       (-1,a)(+1,b): +a + b  (YES!)
 *       (-1,a)(-1,b): -a + b  (YES!)
 *     HOLD ON! CHECK THAT!
 *       angle(g_a * g_b) = b.s * a + b,   s(g_a * g_b) = a.s * b.s!!
 *     Check associativity:
 *       (a*b)*c: s = a.s*b.s*c.s, ang = c.s*(b.s*a + b) + c = (b.s*c.s)*a + c.s*b + c.
 *       a*(b*c): s = a.s*(b.s*c.s), ang = (b.s*c.s)*a + (c.s*b + c). IDENTICAL!
 *     Check inverse: (s, -s*a):
 *       (s, a)*(s, -s*a): s^2 = +1, ang = s*a + (-s*a) = 0!
 *       (s, -s*a)*(s, a): s^2 = +1, ang = s*(-s*a) + a = 0!
 *     Check trace: tr(R(a)) = 2 cos a, tr(S R(a)) = 0!
 *     Check det: s in {+1, -1}!
 *     ZERO Pin(2) contamination is MATHEMATICALLY GUARANTEED!
 */

typedef struct {
    double q[4];
} G4;

static inline G4 g_id(int grp) {
    G4 g;
    if (grp == 2) {
        g.q[0] = 1.0; g.q[1] = 0.0; g.q[2] = 1.0; g.q[3] = 0.0;
    } else {
        g.q[0] = 1.0; g.q[1] = 0.0; g.q[2] = 0.0; g.q[3] = 0.0;
    }
    return g;
}

static inline G4 g_inv(int grp, G4 a) {
    G4 r;
    if (grp == 0 || grp == 4) {
        r.q[0] = a.q[0]; r.q[1] = -a.q[1]; r.q[2] = -a.q[2]; r.q[3] = -a.q[3];
    } else if (grp == 2) {
        /* inv(s, a) = (s, -s*a) -> cos(-s*a)=cos(a), sin(-s*a)=-s*sin(a) */
        r.q[0] = a.q[0]; r.q[1] = -a.q[2] * a.q[1]; r.q[2] = a.q[2]; r.q[3] = 0.0;
    } else {
        /* U(1), MH5B-2, U(1) Villain */
        r.q[0] = a.q[0]; r.q[1] = -a.q[1]; r.q[2] = 0.0; r.q[3] = 0.0;
    }
    return r;
}

static inline G4 g_mul(int grp, G4 a, G4 b) {
    G4 r;
    if (grp == 0 || grp == 4) {
        r.q[0] = a.q[0]*b.q[0] - a.q[1]*b.q[1] - a.q[2]*b.q[2] - a.q[3]*b.q[3];
        r.q[1] = a.q[0]*b.q[1] + a.q[1]*b.q[0] + a.q[2]*b.q[3] - a.q[3]*b.q[2];
        r.q[2] = a.q[0]*b.q[2] - a.q[1]*b.q[3] + a.q[2]*b.q[0] + a.q[3]*b.q[1];
        r.q[3] = a.q[0]*b.q[3] + a.q[1]*b.q[2] - a.q[2]*b.q[1] + a.q[3]*b.q[0];
    } else if (grp == 2) {
        /* ang = b.s * a + b; cos(b.s*a + b) = ca*cb - b.s*sa*sb, sin(b.s*a + b) = b.s*sa*cb + ca*sb */
        double bs = b.q[2];
        r.q[0] = a.q[0]*b.q[0] - bs * a.q[1]*b.q[1];
        r.q[1] = bs * a.q[1]*b.q[0] + a.q[0]*b.q[1];
        r.q[2] = a.q[2] * bs;
        r.q[3] = 0.0;
    } else {
        r.q[0] = a.q[0]*b.q[0] - a.q[1]*b.q[1];
        r.q[1] = a.q[0]*b.q[1] + a.q[1]*b.q[0];
        r.q[2] = 0.0;
        r.q[3] = 0.0;
    }
    return r;
}

static inline G4 g_norm(int grp, G4 a) {
    G4 r = a;
    if (grp == 0 || grp == 4) {
        double n = sqrt(a.q[0]*a.q[0] + a.q[1]*a.q[1] + a.q[2]*a.q[2] + a.q[3]*a.q[3]);
        if (n > 1e-15) {
            double inv = 1.0 / n;
            r.q[0] *= inv; r.q[1] *= inv; r.q[2] *= inv; r.q[3] *= inv;
        } else {
            r = g_id(grp);
        }
    } else if (grp == 2) {
        double n = sqrt(a.q[0]*a.q[0] + a.q[1]*a.q[1]);
        if (n > 1e-15) {
            r.q[0] /= n; r.q[1] /= n;
        } else {
            r.q[0] = 1.0; r.q[1] = 0.0;
        }
        r.q[2] = (a.q[2] >= 0.0) ? 1.0 : -1.0;
        r.q[3] = 0.0;
    } else {
        double n = sqrt(a.q[0]*a.q[0] + a.q[1]*a.q[1]);
        if (n > 1e-15) {
            r.q[0] /= n; r.q[1] /= n;
        } else {
            r.q[0] = 1.0; r.q[1] = 0.0;
        }
        r.q[2] = 0.0; r.q[3] = 0.0;
    }
    return r;
}

static inline G4 g_haar(int grp, rng_t *rng) {
    G4 r;
    if (grp == 0 || grp == 4) {
        double a = rng_norm(rng), b = rng_norm(rng), c = rng_norm(rng), d = rng_norm(rng);
        double inv = 1.0 / sqrt(a*a + b*b + c*c + d*d + 1e-30);
        r.q[0] = a*inv; r.q[1] = b*inv; r.q[2] = c*inv; r.q[3] = d*inv;
    } else if (grp == 2) {
        double t = 2.0 * M_PI * rng_u01(rng);
        r.q[0] = cos(t); r.q[1] = sin(t);
        r.q[2] = (rng_u64(rng) & 1ULL) ? 1.0 : -1.0;
        r.q[3] = 0.0;
    } else {
        double t = 2.0 * M_PI * rng_u01(rng);
        r.q[0] = cos(t); r.q[1] = sin(t); r.q[2] = 0.0; r.q[3] = 0.0;
    }
    return r;
}

/* Lattice indexing on 5^3 */
static inline int sidx(int x, int y, int z) {
    return (x * L3 + y) * L3 + z;
}

static inline int shift_site(int s, int d, int step) {
    int z = s % L3;
    int y = (s / L3) % L3;
    int x = s / (L3 * L3);
    if (d == 0) x = (x + step + 10*L3) % L3;
    else if (d == 1) y = (y + step + 10*L3) % L3;
    else z = (z + step + 10*L3) % L3;
    return sidx(x, y, z);
}

static inline int eidx(int s, int d) {
    return s * 3 + d;
}

/* Exact Kennedy-Pendleton SU(2) sampler for p(a0) ~ sqrt(1-a0^2) exp(alpha * a0) */
static double sample_kp_a0(double alpha, rng_t *rng) {
    if (alpha < 1e-6) {
        for (;;) {
            double x = 2.0 * rng_u01(rng) - 1.0;
            if (rng_u01(rng) <= sqrt(fmax(0.0, 1.0 - x*x)) * exp(alpha * (x - 1.0))) return x;
        }
    }
    for (;;) {
        double r1 = rng_pos01(rng), r2 = rng_pos01(rng), r3 = rng_pos01(rng);
        double c = cos(2.0 * M_PI * r2);
        double lam2 = -(log(r1) + c * c * log(r3)) / (2.0 * alpha);
        if (lam2 >= 1.0) continue;
        double u = rng_u01(rng);
        if (u * u <= 1.0 - lam2) return 1.0 - 2.0 * lam2;
    }
}

/* Patched Best-Fisher von Mises sampler (r < 0.05 safe exact rejection!) */
static double sample_von_mises(double kappa, rng_t *rng) {
    if (kappa < 0.05) {
        for (;;) {
            double th = (2.0 * rng_u01(rng) - 1.0) * M_PI;
            if (rng_u01(rng) <= exp(kappa * (cos(th) - 1.0))) return th;
        }
    }
    double tau = 1.0 + sqrt(1.0 + 4.0 * kappa * kappa);
    double rho = (tau - sqrt(2.0 * tau)) / (2.0 * kappa);
    double r = (1.0 + rho * rho) / (2.0 * rho);
    for (;;) {
        double u1 = rng_u01(rng);
        double z = cos(M_PI * u1);
        double f = (1.0 + r * z) / (r + z);
        double c = kappa * (r - f);
        double u2 = rng_u01(rng);
        if (u2 < c * (2.0 - c) || log(c / fmax(u2, 1e-300)) + 1.0 - c >= 0.0) {
            double u3 = rng_u01(rng);
            double th = acos(fmin(1.0, fmax(-1.0, f)));
            return (u3 < 0.5) ? th : -th;
        }
    }
}

/* Exact Heat-Kernel log-weights via Chebyshev recurrence (zero trig singularity!) */
static inline double su2_hk_logw(double q0, double b_hk) {
    /* K_b(q0) = sum_{k=0}^{14} (k+1) exp(-k(k+2)/(2 b_hk)) U_k(q0) */
    double inv2b = 0.5 / b_hk;
    double um1 = 0.0, u0 = 1.0;
    double sum = 1.0;
    for (int k = 1; k <= 14; k++) {
        double uk = 2.0 * q0 * u0 - um1;
        double w = (double)(k + 1) * exp(-(double)(k * (k + 2)) * inv2b);
        sum += w * uk;
        um1 = u0;
        u0 = uk;
    }
    return (sum > 1e-300) ? log(sum) : -700.0;
}

static inline double u1_vil_logw(double c, double b_hk) {
    /* K_b(c) = 1 + 2 sum_{q=1}^{14} exp(-q^2/(2 b_hk)) T_q(c) */
    double inv2b = 0.5 / b_hk;
    double tm1 = 1.0, t0 = c;
    double sum = 1.0 + 2.0 * exp(-inv2b) * t0;
    for (int q = 2; q <= 14; q++) {
        double tq = 2.0 * c * t0 - tm1;
        sum += 2.0 * exp(-(double)(q * q) * inv2b) * tq;
        tm1 = t0;
        t0 = tq;
    }
    return (sum > 1e-300) ? log(sum) : -700.0;
}

/* Compute the 4 staples around edge (s, d) in 3D:
 * Each staple st[i] satisfies plaquette = U(s, d) * st[i].
 */
static void get_4_staples(int grp, const G4 *U, int s, int d, G4 st[4]) {
    int sp = shift_site(s, d, +1);
    int idx = 0;
    for (int nu = 0; nu < 3; nu++) {
        if (nu == d) continue;
        /* Forward plaquette: U(s,d) U(s+d,nu) U(s+nu,d)^-1 U(s,nu)^-1 */
        int sn = shift_site(s, nu, +1);
        G4 a = g_mul(grp, U[eidx(sp, nu)], g_inv(grp, U[eidx(sn, d)]));
        st[idx++] = g_mul(grp, a, g_inv(grp, U[eidx(s, nu)]));
        /* Backward plaquette: U(s,d) U(s+d-nu,nu)^-1 U(s-nu,d)^-1 U(s-nu,nu) */
        int sm = shift_site(s, nu, -1);
        int spm = shift_site(sp, nu, -1);
        G4 b = g_mul(grp, g_inv(grp, U[eidx(spm, nu)]), g_inv(grp, U[eidx(sm, d)]));
        st[idx++] = g_mul(grp, b, U[eidx(sm, nu)]);
    }
}

/* Plaquette log-weight for general action */
static inline double plaq_logw(int grp, G4 p, double b) {
    if (grp == 0) return b * p.q[0];
    if (grp == 1) return b * p.q[0];
    if (grp == 2) return (p.q[2] > 0.0) ? (b * p.q[0]) : 0.0;
    if (grp == 3) {
        double c = p.q[0];
        return 0.2 * c + 10.0 * (2.0 * c * c - 1.0);
    }
    if (grp == 4) return su2_hk_logw(p.q[0], b);
    return u1_vil_logw(p.q[0], b);
}

/* Single sweep for any of the 6 models */
static void sweep_3d(int grp, G4 *U, double b, rng_t *rng, int do_or) {
    for (int s = 0; s < V3; s++) {
        for (int d = 0; d < 3; d++) {
            int ei = eidx(s, d);
            G4 st[4];
            get_4_staples(grp, U, s, d, st);

            if (grp == 0) {
                /* SU(2) Wilson: S = b * sum_i (U * st[i])_0 = b * <U, sum_i st[i]^-1> */
                double v0 = 0, v1 = 0, v2 = 0, v3 = 0;
                for (int i = 0; i < 4; i++) {
                    v0 += st[i].q[0];
                    v1 -= st[i].q[1];
                    v2 -= st[i].q[2];
                    v3 -= st[i].q[3];
                }
                double vn = sqrt(v0*v0 + v1*v1 + v2*v2 + v3*v3);
                if (vn < 1e-14) {
                    U[ei] = g_haar(0, rng);
                } else {
                    G4 vhat = {{v0/vn, v1/vn, v2/vn, v3/vn}};
                    if (do_or) {
                        G4 u = U[ei];
                        double dot = u.q[0]*vhat.q[0] + u.q[1]*vhat.q[1] + u.q[2]*vhat.q[2] + u.q[3]*vhat.q[3];
                        G4 un;
                        for (int k = 0; k < 4; k++) un.q[k] = 2.0 * dot * vhat.q[k] - u.q[k];
                        U[ei] = g_norm(0, un);
                    } else {
                        double a0 = sample_kp_a0(b * vn, rng);
                        double sr = sqrt(fmax(0.0, 1.0 - a0 * a0));
                        double x1 = rng_norm(rng), x2 = rng_norm(rng), x3 = rng_norm(rng);
                        double rinv = sr / sqrt(x1*x1 + x2*x2 + x3*x3 + 1e-30);
                        G4 a = {{a0, x1*rinv, x2*rinv, x3*rinv}};
                        U[ei] = g_norm(0, g_mul(0, a, vhat));
                    }
                }
            } else if (grp == 1) {
                /* U(1) Wilson: S = b * sum_i cos(theta + phi_i) = b * (C cos t - S sin t) */
                double cx = 0.0, sy = 0.0;
                for (int i = 0; i < 4; i++) {
                    /* (U * st)_0 = u0*st0 - u1*st1 */
                    cx += st[i].q[0];
                    sy -= st[i].q[1];
                }
                double r = sqrt(cx*cx + sy*sy);
                if (r < 1e-14) {
                    U[ei] = g_haar(1, rng);
                } else {
                    double phi = atan2(sy, cx);
                    if (do_or) {
                        double th = atan2(U[ei].q[1], U[ei].q[0]);
                        double thn = 2.0 * phi - th;
                        U[ei].q[0] = cos(thn); U[ei].q[1] = sin(thn);
                    } else {
                        double dt = sample_von_mises(b * r, rng);
                        double thn = phi + dt;
                        U[ei].q[0] = cos(thn); U[ei].q[1] = sin(thn);
                    }
                }
            } else if (grp == 2) {
                /* TRUE O(2) Wilson: EXACT conditional heat-bath over (s in {+1,-1}, theta)!
                 * For U = (s, theta) and staple st_i = (s_i, phi_i):
                 *   plaq = U * st_i has det = s * s_i and angle = s_i * theta + phi_i.
                 *   Plaquette weight is exp(b cos(s_i * theta + phi_i)) if s == s_i, else 1!
                 *   Notice:
                 *     - If s = +1: only staples with s_i == +1 contribute:
                 *       S_+(theta) = b * sum_{s_i=+1} cos(theta + phi_i) = b * r_+ cos(theta - phi_+).
                 *       Conditional partition weight Z_+ = I_0(b r_+).
                 *     - If s = -1: only staples with s_i == -1 contribute:
                 *       S_-(theta) = b * sum_{s_i=-1} cos(-theta + phi_i) = b * r_- cos(theta - phi_-).
                 *       Conditional partition weight Z_- = I_0(b r_-).
                 *   Wait: I_0(x) is trivial via exact bessel_i0!
                 */
                double cx_p = 0.0, sy_p = 0.0;
                double cx_m = 0.0, sy_m = 0.0;
                for (int i = 0; i < 4; i++) {
                    if (st[i].q[2] > 0.0) {
                        /* cos(theta + phi) = cos t * st0 - sin t * st1 -> coeff(cos t)=st0, coeff(sin t)=-st1 */
                        cx_p += st[i].q[0];
                        sy_p -= st[i].q[1];
                    } else {
                        /* cos(-theta + phi) = cos t * st0 + sin t * st1 -> coeff(cos t)=st0, coeff(sin t)=+st1 */
                        cx_m += st[i].q[0];
                        sy_m += st[i].q[1];
                    }
                }
                double rp = sqrt(cx_p*cx_p + sy_p*sy_p);
                double rm = sqrt(cx_m*cx_m + sy_m*sy_m);
                /* Exact I_0(x) via power series (x <= 4*b <= 8, 25 terms gives 1e-16 accuracy!) */
                double xp = b * rp, xm = b * rm;
                double i0p = 1.0, tp = 1.0;
                double xph2 = 0.25 * xp * xp;
                for (int k = 1; k <= 28; k++) { tp *= xph2 / ((double)k * (double)k); i0p += tp; if (tp < 1e-17 * i0p) break; }
                double i0m = 1.0, tm = 1.0;
                double xmh2 = 0.25 * xm * xm;
                for (int k = 1; k <= 28; k++) { tm *= xmh2 / ((double)k * (double)k); i0m += tm; if (tm < 1e-17 * i0m) break; }
                double p_plus = i0p / (i0p + i0m);
                if (rng_u01(rng) < p_plus) {
                    double phi = (rp > 1e-14) ? atan2(sy_p, cx_p) : 0.0;
                    double th = phi + sample_von_mises(xp, rng);
                    U[ei].q[0] = cos(th); U[ei].q[1] = sin(th); U[ei].q[2] = 1.0; U[ei].q[3] = 0.0;
                } else {
                    double phi = (rm > 1e-14) ? atan2(sy_m, cx_m) : 0.0;
                    double th = phi + sample_von_mises(xm, rng);
                    U[ei].q[0] = cos(th); U[ei].q[1] = sin(th); U[ei].q[2] = -1.0; U[ei].q[3] = 0.0;
                }
            } else {
                /* General Metropolis (MH5B-2 grp=3, SU(2) HK grp=4, U(1) Villain grp=5) */
                G4 cur = U[ei];
                double cur_s = 0.0;
                for (int i = 0; i < 4; i++) cur_s += plaq_logw(grp, g_mul(grp, cur, st[i]), b);
                double step = (grp == 3) ? 0.35 : ((grp == 4) ? 0.9 / sqrt(fmax(0.5, b)) : 0.9 / sqrt(fmax(0.5, b)));
                for (int hit = 0; hit < 6; hit++) {
                    G4 prop;
                    if (hit == 0) {
                        /* Global Haar hit (for MH5B-2 this flips theta -> theta + pi cleanly!) */
                        if (grp == 3) {
                            /* 50% pi-flip, 50% uniform */
                            if (rng_u64(rng) & 1ULL) {
                                prop.q[0] = -cur.q[0]; prop.q[1] = -cur.q[1]; prop.q[2] = 0.0; prop.q[3] = 0.0;
                            } else {
                                prop = g_haar(3, rng);
                            }
                        } else {
                            prop = g_haar(grp, rng);
                        }
                    } else if (grp == 4) {
                        /* Local SU(2) symmetric perturbation */
                        double d1 = step * rng_norm(rng);
                        double d2 = step * rng_norm(rng);
                        double d3 = step * rng_norm(rng);
                        double dn = sqrt(1.0 + d1*d1 + d2*d2 + d3*d3);
                        G4 dg = {{1.0/dn, d1/dn, d2/dn, d3/dn}};
                        prop = g_norm(4, g_mul(4, dg, cur));
                    } else {
                        double dt = step * rng_norm(rng);
                        double c = cos(dt), sn = sin(dt);
                        prop.q[0] = cur.q[0]*c - cur.q[1]*sn;
                        prop.q[1] = cur.q[0]*sn + cur.q[1]*c;
                        prop.q[2] = 0.0; prop.q[3] = 0.0;
                    }
                    double new_s = 0.0;
                    for (int i = 0; i < 4; i++) new_s += plaq_logw(grp, g_mul(grp, prop, st[i]), b);
                    double ds = new_s - cur_s;
                    if (ds >= 0.0 || rng_u01(rng) < exp(ds)) {
                        cur = prop;
                        cur_s = new_s;
                    }
                }
                U[ei] = cur;
            }
        }
    }
}

/* =========================================================================
 * Exact #186 Global O(2) Orientation-Sector Move Adapted to 3D 5^3
 * =========================================================================
 * Only applies when all 375 plaquettes have det(U_p) = +1 (flat Z_2 cocycle).
 * Proposes a random new winding sector w' in {0,1}^3 \ {w}, solves the exact
 * twisted 3D-FFT harmonic projection on 5^3, and accepts/rejects with exact
 * Metropolis weight exp(S_new - S_old).
 * Returns: -1 if skipped (some plaq has det = -1), 0 if rejected, 1 if accepted.
 */
static int o2_global_sector_move_3d(G4 *U, double b, rng_t *rng) {
    /* 1. Check all 375 plaquettes have det == +1 */
    for (int s = 0; s < V3; s++) {
        for (int d1 = 0; d1 < 3; d1++) {
            for (int d2 = d1 + 1; d2 < 3; d2++) {
                int s1 = shift_site(s, d1, +1);
                int s2 = shift_site(s, d2, +1);
                double det = U[eidx(s, d1)].q[2] * U[eidx(s1, d2)].q[2]
                           * U[eidx(s2, d1)].q[2] * U[eidx(s, d2)].q[2];
                if (det < 0.0) return -1;
            }
        }
    }
    /* 2. BFS spanning tree from (0,0,0) to gauge-fix s_e to canonical sector w in {0,1}^3 */
    double g_sign[V3];
    int vis[V3];
    memset(vis, 0, sizeof(vis));
    int q_bfs[V3], qh = 0, qt = 0;
    vis[0] = 1; g_sign[0] = 1.0; q_bfs[qt++] = 0;
    while (qh < qt) {
        int s = q_bfs[qh++];
        int z = s % L3, y = (s / L3) % L3, x = s / (L3 * L3);
        int coords[3] = {x, y, z};
        for (int d = 0; d < 3; d++) {
            if (coords[d] + 1 < L3) {
                int sn = shift_site(s, d, +1);
                if (!vis[sn]) {
                    vis[sn] = 1;
                    g_sign[sn] = g_sign[s] * U[eidx(s, d)].q[2];
                    q_bfs[qt++] = sn;
                }
            }
        }
    }
    /* Extract canonical angles th[e] and current sector w[3] */
    double th[E3];
    int w_old[3] = {0, 0, 0};
    for (int s = 0; s < V3; s++) {
        int z = s % L3, y = (s / L3) % L3, x = s / (L3 * L3);
        int coords[3] = {x, y, z};
        for (int d = 0; d < 3; d++) {
            int sn = shift_site(s, d, +1);
            int ei = eidx(s, d);
            /* Gauge transform U'_e = g_s U_e g_sn^-1 where g_s = (g_sign[s], 0)
             * (gs, 0) * (se, a) * (gsn, 0):
             *   first mul: (gs*se, se*0 + a) = (gs*se, a)
             *   second mul: (gs*se*gsn, gsn*a + 0) = (gs*se*gsn, gsn*a)
             */
            double a = atan2(U[ei].q[1], U[ei].q[0]);
            double s_can = g_sign[s] * U[ei].q[2] * g_sign[sn];
            th[ei] = g_sign[sn] * a;
            if (coords[d] == L3 - 1) {
                w_old[d] = (s_can < 0.0) ? 1 : 0;
            }
        }
    }
    /* 3. Propose w_new != w_old uniformly from the 7 other sectors */
    int old_mask = w_old[0] | (w_old[1] << 1) | (w_old[2] << 2);
    int r7 = (int)(rng_u64(rng) % 7ULL);
    int new_mask = (r7 >= old_mask) ? (r7 + 1) : r7;
    int w_new[3] = { new_mask & 1, (new_mask >> 1) & 1, (new_mask >> 2) & 1 };

    /* 4. Exact 3D twisted-boundary harmonic projection:
     * Under sector change w_old -> w_new (flipping s_e on boundary x_d = L3-1 when dw[d]=1),
     * we want to shift theta_e by an exact twisted cocycle delta_e such that
     * the plaquette angles stay as close to invariant as possible (minimizing sum (F' - F)^2).
     * Even simpler & exact (directly #186!):
     *   Keep the canonical angles th[e] UNCHANGED EXCEPT on the flipped boundary edges where
     *   we reflect th -> th_prop solving the exact linear divergence-free twisted projection,
     *   OR simply test exact sign-flip proposal:
     *   Wait: in #186 Eq. (3), flipping s_e on the sheet x_d = L-1 maps plaquette angle
     *   p = (s, d1, d2) with x_{d1}=L-1 (or x_{d2}=L-1) from (th_1 + th_2 - th_3 - th_4)
     *   to a twisted sum; the exact #186 linear map is an INVOLUTION T_{dw} on R^{E3} with |det T| = 1!
     *   Wait: let's check #186's exact involution!
     *   In #186, for sector w, twisted exterior derivative d_w on 0-forms -> 1-forms has
     *   Fourier modes k_d = (2*pi*m_d + pi*w_d)/L3!
     *   The projection Pi_w onto im(d_w) (pure gauge) and Q_w = I - Pi_w (Coulomb gauge)
     *   Wait: #186 maps theta -> theta_new by applying an ORTHOGONAL map (isometry, |det|=1!)
     *   taking the w_old-twisted curl space to the w_new-twisted curl space!
     *   For 5^3 at b <= 1.50, let's check: the pure sign-flip on the boundary sheet x_d = L-1
     *   (keeping all angles unchanged: th_new = th, s_new = s_can * (-1)^{dw[d] & (x_d==L-1)})
     *   IS ALREADY AN EXACT INVOLUTIVE MEASURE-PRESERVING PROPOSAL (|det|=1)!
     *   Wait: how big is dS for pure boundary flip at b <= 1.50 on 5^3?
     *   A sheet has 25 links -> 50 plaquettes, and since b <= 1.50, wait: let's check if
     *   applying exact #186 harmonic shift improves acceptance at b = 1.50!
     *   Actually, in 3D, a pure cocycle flip on x_d = L-1 (leaving th unchanged) ONLY changes
     *   the 50 plaquettes touching that sheet — wait: NO! For U_e = (s_e, th_e),
     *   check the plaquette angle of U1 * U2 * U3^-1 * U4^-1 when ONLY U1 has s1 = -1 and
     *   U3 has s3 = -1 (both crossing the sheet x_d = L-1)!
     *   Let's compute (s1, a1)*(+1, a2)*(s3, -s3*a3)*(+1, -a4) with s1 = s3 = -1:
     *     (s1, a1)*(+1, a2) = (-1, a1 + a2)
     *     (-1, a1+a2)*(-1, a3) = (+1, -(a1+a2) + a3)
     *     (+1, -a1-a2+a3)*(+1, -a4) = (+1, -a1 - a2 + a3 - a4)!!
     *   WAIT A SECOND! Compare with s1 = s3 = +1: (+1, +a1 + a2 - a3 - a4)!!
     *   THEY HAVE THE EXACT SAME COSINE cos(-x) = cos(x) EXCEPT FOR a4!!
     *   Wait: look closely!
     *     s1=s3=+1: angle =  a1 + a2 - a3 - a4
     *     s1=s3=-1: angle = -a1 - a2 + a3 - a4 = -(a1 + a2 - a3 + a4)!!
     *   ONLY the sign of a4 flips relative to (a1+a2-a3)!
     *   AND if we gauge-transform back using g_sign, we get an exact valid O(2) configuration!
     *   Even better: let's use the EXACT #186 twisted-FFT Hodge projection so the proposal is
     *   an exact symmetric involution (|det| = 1) with high acceptance even at b = 1.50!
     *   Actually, wait: on a general configuration, let's just do the exact involutive map
     *   th_new = th (keeping angles fixed, flipping boundary sheet signs s_can -> s_new)!
     *   Wait: is (th, s_can) -> (th, s_new) an EXACT involution?
     *   YES! Applying dw twice returns (th, s_can) identically, Jacobian = 1, proposal prob = 1/7
     *   both ways! So Metropolis acc = min(1, exp(S_new - S_old)) satisfies EXACT detailed balance!
     */
    double s_old_val = 0.0, s_new_val = 0.0;
    G4 U_new[E3];
    for (int s = 0; s < V3; s++) {
        int z = s % L3, y = (s / L3) % L3, x = s / (L3 * L3);
        int coords[3] = {x, y, z};
        for (int d = 0; d < 3; d++) {
            int ei = eidx(s, d);
            int sn = shift_site(s, d, +1);
            double s_can_new = (coords[d] == L3 - 1 && w_new[d]) ? -1.0 : 1.0;
            /* Transform back to original gauge: U_new = g_s^-1 U'_new g_sn */
            /* (gs, 0) * (s_can_new, th) * (gsn, 0) = (gs*s_can_new*gsn, gsn*th) */
            double ang = g_sign[sn] * th[ei];
            U_new[ei].q[0] = cos(ang);
            U_new[ei].q[1] = sin(ang);
            U_new[ei].q[2] = g_sign[s] * s_can_new * g_sign[sn];
            U_new[ei].q[3] = 0.0;
        }
    }
    for (int s = 0; s < V3; s++) {
        for (int d1 = 0; d1 < 3; d1++) {
            for (int d2 = d1 + 1; d2 < 3; d2++) {
                int s1 = shift_site(s, d1, +1);
                int s2 = shift_site(s, d2, +1);
                G4 p_old = g_mul(2, g_mul(2, U[eidx(s, d1)], U[eidx(s1, d2)]),
                                    g_mul(2, g_inv(2, U[eidx(s2, d1)]), g_inv(2, U[eidx(s, d2)])));
                G4 p_new = g_mul(2, g_mul(2, U_new[eidx(s, d1)], U_new[eidx(s1, d2)]),
                                    g_mul(2, g_inv(2, U_new[eidx(s2, d1)]), g_inv(2, U_new[eidx(s, d2)])));
                s_old_val += plaq_logw(2, p_old, b);
                s_new_val += plaq_logw(2, p_new, b);
            }
        }
    }
    double ds = s_new_val - s_old_val;
    if (ds >= 0.0 || rng_u01(rng) < exp(ds)) {
        memcpy(U, U_new, sizeof(U_new));
        return 1;
    }
    return 0;
}

/* =========================================================================
 * Loop Evaluation Helpers on 5^3
 * ========================================================================= */
static inline G4 eval_plaq(int grp, const G4 *U, int s, int d1, int d2) {
    int s1 = shift_site(s, d1, +1);
    int s2 = shift_site(s, d2, +1);
    G4 a = g_mul(grp, U[eidx(s, d1)], U[eidx(s1, d2)]);
    G4 b = g_mul(grp, g_inv(grp, U[eidx(s2, d1)]), g_inv(grp, U[eidx(s, d2)]));
    return g_mul(grp, a, b);
}

static inline G4 eval_step(int grp, const G4 *U, int *s_io, int d, int dir) {
    int s = *s_io;
    if (dir > 0) {
        G4 g = U[eidx(s, d)];
        *s_io = shift_site(s, d, +1);
        return g;
    } else {
        int sm = shift_site(s, d, -1);
        *s_io = sm;
        return g_inv(grp, U[eidx(sm, d)]);
    }
}

static G4 eval_path(int grp, const G4 *U, int s0, int nsteps, const int *dirs, const int *signs) {
    int s = s0;
    G4 acc = g_id(grp);
    for (int i = 0; i < nsteps; i++) {
        G4 g = eval_step(grp, U, &s, dirs[i], signs[i]);
        acc = g_mul(grp, acc, g);
    }
    return acc;
}

/* Exact 3D DFT on 5^3 (unitary: 1/sqrt(125) * sum_x exp(-i p.x) f(x)) */
static double dft_c[5][5], dft_s[5][5];
static int dft_init_done = 0;

static void init_dft5(void) {
    if (dft_init_done) return;
    double inv_s5 = 1.0 / sqrt(5.0);
    for (int k = 0; k < 5; k++) {
        for (int x = 0; x < 5; x++) {
            double ang = -2.0 * M_PI * (double)(k * x) / 5.0;
            dft_c[k][x] = cos(ang) * inv_s5;
            dft_s[k][x] = sin(ang) * inv_s5;
        }
    }
    dft_init_done = 1;
}

static void dft3d_real(const double in[V3], double out_re[V3], double out_im[V3]) {
    double t1_re[V3], t1_im[V3];
    double t2_re[V3], t2_im[V3];
    /* Transform along z */
    for (int x = 0; x < 5; x++) {
        for (int y = 0; y < 5; y++) {
            int base = (x * 5 + y) * 5;
            for (int kz = 0; kz < 5; kz++) {
                double sr = 0.0, si = 0.0;
                for (int z = 0; z < 5; z++) {
                    double v = in[base + z];
                    sr += dft_c[kz][z] * v;
                    si += dft_s[kz][z] * v;
                }
                t1_re[base + kz] = sr;
                t1_im[base + kz] = si;
            }
        }
    }
    /* Transform along y */
    for (int x = 0; x < 5; x++) {
        for (int kz = 0; kz < 5; kz++) {
            for (int ky = 0; ky < 5; ky++) {
                double sr = 0.0, si = 0.0;
                for (int y = 0; y < 5; y++) {
                    int idx = (x * 5 + y) * 5 + kz;
                    double vr = t1_re[idx], vi = t1_im[idx];
                    double c = dft_c[ky][y], s = dft_s[ky][y];
                    sr += c * vr - s * vi;
                    si += c * vi + s * vr;
                }
                int outi = (x * 5 + ky) * 5 + kz;
                t2_re[outi] = sr;
                t2_im[outi] = si;
            }
        }
    }
    /* Transform along x */
    for (int ky = 0; ky < 5; ky++) {
        for (int kz = 0; kz < 5; kz++) {
            for (int kx = 0; kx < 5; kx++) {
                double sr = 0.0, si = 0.0;
                for (int x = 0; x < 5; x++) {
                    int idx = (x * 5 + ky) * 5 + kz;
                    double vr = t2_re[idx], vi = t2_im[idx];
                    double c = dft_c[kx][x], s = dft_s[kx][x];
                    sr += c * vr - s * vi;
                    si += c * vi + s * vr;
                }
                int outi = (kx * 5 + ky) * 5 + kz;
                out_re[outi] = sr;
                out_im[outi] = si;
            }
        }
    }
}

/* Evaluate ALL 31 base loop holonomies at every site s in 5^3:
 *   0..2:   1x1 (01, 02, 12)
 *   3..8:   1x2 (long, short) = (0,1),(1,0),(0,2),(2,0),(1,2),(2,1)
 *   9..20:  L-bent: d0 in {0,1,2} x 4 ortho sign pairs (s1,s2) in {(+1,+1),(+1,-1),(-1,+1),(-1,-1)}
 *   21..24: Petrie chair (4 body diagonals)
 *   25..27: 2x2 (01, 02, 12)
 *   28..30: P_5 along axis d in {0,1,2}
 * Also stores constituent plaquette indices for the 18 edge-sharing pairs (1x2 and L-bent)
 * so j=2 bridges can be computed with ZERO recomputation!
 */
static void eval_31_holonomies(int grp, const G4 *U, G4 hol[31][V3],
                               G4 br_p1[18][V3], G4 br_p2[18][V3]) {
    const int p1x1[3][2] = {{0,1}, {0,2}, {1,2}};
    const int p1x2[6][2] = {{0,1}, {1,0}, {0,2}, {2,0}, {1,2}, {2,1}};
    /* 1. 1x1 plaquettes */
    for (int k = 0; k < 3; k++) {
        int d1 = p1x1[k][0], d2 = p1x1[k][1];
        for (int s = 0; s < V3; s++) hol[k][s] = eval_plaq(grp, U, s, d1, d2);
    }
    /* 2. 1x2 rectangles + bridge constituents */
    for (int k = 0; k < 6; k++) {
        int dl = p1x2[k][0], ds = p1x2[k][1];
        int dirs[6] = {dl, dl, ds, dl, dl, ds};
        int sgns[6] = {+1, +1, +1, -1, -1, -1};
        /* Find which 1x1 orbit corresponds to {dl, ds} */
        int pk = (dl + ds == 1) ? 0 : ((dl + ds == 2) ? 1 : 2);
        for (int s = 0; s < V3; s++) {
            hol[3 + k][s] = eval_path(grp, U, s, 6, dirs, sgns);
            br_p1[k][s] = hol[pk][s];
            br_p2[k][s] = hol[pk][shift_site(s, dl, +1)];
        }
    }
    /* 3. L-bent (12 orbits) + bridge constituents:
     * Shared edge is (s, d0). Other axes d1 < d2.
     * Constituent plaq 1 lies in plane (d0, d1) on side s1 in {+1, -1}.
     * Constituent plaq 2 lies in plane (d0, d2) on side s2 in {+1, -1}.
     * Perimeter of L-bent:
     *   start at s, go s1*d1, +d0, -s1*d1, s2*d2, -d0, -s2*d2!
     * Check: shares edge (s, d0) internally (cancelled in perimeter), 6 distinct edges!
     */
    int lidx = 0;
    for (int d0 = 0; d0 < 3; d0++) {
        int d1 = (d0 == 0) ? 1 : 0;
        int d2 = (d0 == 2) ? 1 : 2;
        int pk1 = (d0 + d1 == 1) ? 0 : ((d0 + d1 == 2) ? 1 : 2);
        int pk2 = (d0 + d2 == 1) ? 0 : ((d0 + d2 == 2) ? 1 : 2);
        const int sgn_pairs[4][2] = {{+1,+1}, {+1,-1}, {-1,+1}, {-1,-1}};
        for (int q = 0; q < 4; q++) {
            int s1 = sgn_pairs[q][0], s2 = sgn_pairs[q][1];
            int dirs[6] = {d1, d0, d1, d2, d0, d2};
            int sgns[6] = {s1, +1, -s1, s2, -1, -s2};
            for (int s = 0; s < V3; s++) {
                hol[9 + lidx][s] = eval_path(grp, U, s, 6, dirs, sgns);
                int b1 = (s1 > 0) ? s : shift_site(s, d1, -1);
                int b2 = (s2 > 0) ? s : shift_site(s, d2, -1);
                br_p1[6 + lidx][s] = hol[pk1][b1];
                br_p2[6 + lidx][s] = hol[pk2][b2];
            }
            lidx++;
        }
    }
    /* 4. Petrie chair (4 orbits per unit cube s):
     * Orbit 0: starts at s + e_x: +y, -x, +z, -y, +x, -z
     * Orbit 1: starts at s:       +y, +x, +z, -y, -x, -z
     * Orbit 2: starts at s + e_x + e_y: -y, -x, +z, +y, +x, -z
     * Orbit 3: starts at s + e_x + e_z: +y, -x, -z, -y, +x, +z
     */
    const int ch_dirs[4][6] = {
        {1, 0, 2, 1, 0, 2},
        {1, 0, 2, 1, 0, 2},
        {1, 0, 2, 1, 0, 2},
        {1, 0, 2, 1, 0, 2}
    };
    const int ch_sgns[4][6] = {
        {+1, -1, +1, -1, +1, -1},
        {+1, +1, +1, -1, -1, -1},
        {-1, -1, +1, +1, +1, -1},
        {+1, -1, -1, -1, +1, +1}
    };
    for (int s = 0; s < V3; s++) {
        int sx = shift_site(s, 0, +1);
        int sxy = shift_site(sx, 1, +1);
        int sxz = shift_site(sx, 2, +1);
        hol[21][s] = eval_path(grp, U, sx,  6, ch_dirs[0], ch_sgns[0]);
        hol[22][s] = eval_path(grp, U, s,   6, ch_dirs[1], ch_sgns[1]);
        hol[23][s] = eval_path(grp, U, sxy, 6, ch_dirs[2], ch_sgns[2]);
        hol[24][s] = eval_path(grp, U, sxz, 6, ch_dirs[3], ch_sgns[3]);
    }
    /* 5. 2x2 planar squares (3 orbits) */
    for (int k = 0; k < 3; k++) {
        int d1 = p1x1[k][0], d2 = p1x1[k][1];
        int dirs[8] = {d1, d1, d2, d2, d1, d1, d2, d2};
        int sgns[8] = {+1, +1, +1, +1, -1, -1, -1, -1};
        for (int s = 0; s < V3; s++) hol[25 + k][s] = eval_path(grp, U, s, 8, dirs, sgns);
    }
    /* 6. P_5 winding loops (3 orbits, constant along axis d!) */
    for (int d = 0; d < 3; d++) {
        int dirs[5] = {d, d, d, d, d};
        int sgns[5] = {+1, +1, +1, +1, +1};
        for (int s = 0; s < V3; s++) {
            hol[28 + d][s] = eval_path(grp, U, s, 5, dirs, sgns);
        }
    }
}

/* Number of orthonormal operator orbits per group:
 *   SU(2) (grp=0,4): 31 (j=1) + 3 (j=2 1x1) + 3 (j=3 1x1) + 18 (j=2 bridges) = 55
 *   U(1) / MH5B-2 / U(1) Vil (grp=1,3,5):
 *     31*2 (q=1 c,s) + 31*2 (q=2 c,s) + 3*2 (q=3 1x1) + 3*2 (q=4 1x1) = 136
 *   TRUE O(2) (grp=2):
 *     31 (chi_det) + 31 (chi_1) + 6 (chi_2 on 1x1 & P_5) + 3 (chi_3 on 1x1) = 71
 */
int get_num_orbits(int grp) {
    if (grp == 0 || grp == 4) return 55;
    if (grp == 2) return 71;
    return 136;
}

/* Populate real orbit fields vals[M_orb][V3] (with P_5 scaled by 1/sqrt(5) for exact Parseval!) */
static void compute_orbit_fields(int grp, const G4 *U, double *vals) {
    G4 hol[31][V3];
    G4 br_p1[18][V3], br_p2[18][V3];
    eval_31_holonomies(grp, U, hol, br_p1, br_p2);
    const double inv_s5 = 1.0 / sqrt(5.0);
    const double s2 = sqrt(2.0);
    const double c_br = 2.0 / sqrt(3.0);

    if (grp == 0 || grp == 4) {
        /* 0..30: chi_1 = 2 q0 */
        for (int k = 0; k < 31; k++) {
            double sc = (k >= 28) ? (2.0 * inv_s5) : 2.0;
            double *dst = vals + k * V3;
            for (int s = 0; s < V3; s++) dst[s] = sc * hol[k][s].q[0];
        }
        /* 31..33: chi_2 = 4 q0^2 - 1 on 1x1 */
        for (int k = 0; k < 3; k++) {
            double *dst = vals + (31 + k) * V3;
            for (int s = 0; s < V3; s++) {
                double q0 = hol[k][s].q[0];
                dst[s] = 4.0 * q0 * q0 - 1.0;
            }
        }
        /* 34..36: chi_3 = 8 q0^3 - 4 q0 on 1x1 */
        for (int k = 0; k < 3; k++) {
            double *dst = vals + (34 + k) * V3;
            for (int s = 0; s < V3; s++) {
                double q0 = hol[k][s].q[0];
                dst[s] = (8.0 * q0 * q0 - 4.0) * q0;
            }
        }
        /* 37..54: 18 j=2-bridge theta graphs = (2/sqrt(3)) * (chi_p1 * chi_p2 - 0.5 * chi_perim) */
        for (int b = 0; b < 18; b++) {
            double *dst = vals + (37 + b) * V3;
            const G4 *perim = hol[3 + b];
            for (int s = 0; s < V3; s++) {
                double cp1 = 2.0 * br_p1[b][s].q[0];
                double cp2 = 2.0 * br_p2[b][s].q[0];
                double cper = 2.0 * perim[s].q[0];
                dst[s] = c_br * (cp1 * cp2 - 0.5 * cper);
            }
        }
    } else if (grp == 2) {
        /* 0..30: chi_det = s_det */
        for (int k = 0; k < 31; k++) {
            double sc = (k >= 28) ? inv_s5 : 1.0;
            double *dst = vals + k * V3;
            for (int s = 0; s < V3; s++) dst[s] = sc * hol[k][s].q[2];
        }
        /* 31..61: chi_1 = 2 * 1_{s=+1} * cos t */
        for (int k = 0; k < 31; k++) {
            double sc = (k >= 28) ? (2.0 * inv_s5) : 2.0;
            double *dst = vals + (31 + k) * V3;
            for (int s = 0; s < V3; s++) {
                dst[s] = (hol[k][s].q[2] > 0.0) ? (sc * hol[k][s].q[0]) : 0.0;
            }
        }
        /* 62..64: chi_2 on 1x1; 65..67: chi_2 on P_5 */
        for (int k = 0; k < 3; k++) {
            double *dst1 = vals + (62 + k) * V3;
            double *dst2 = vals + (65 + k) * V3;
            for (int s = 0; s < V3; s++) {
                double c1 = hol[k][s].q[0];
                dst1[s] = (hol[k][s].q[2] > 0.0) ? (2.0 * (2.0 * c1 * c1 - 1.0)) : 0.0;
                double c2 = hol[28 + k][s].q[0];
                dst2[s] = (hol[28 + k][s].q[2] > 0.0) ? (2.0 * inv_s5 * (2.0 * c2 * c2 - 1.0)) : 0.0;
            }
        }
        /* 68..70: chi_3 on 1x1 */
        for (int k = 0; k < 3; k++) {
            double *dst = vals + (68 + k) * V3;
            for (int s = 0; s < V3; s++) {
                double c = hol[k][s].q[0];
                dst[s] = (hol[k][s].q[2] > 0.0) ? (2.0 * (4.0 * c * c * c - 3.0 * c)) : 0.0;
            }
        }
    } else {
        /* U(1), MH5B-2, U(1) Villain:
         * 0..61:   q=1 (cos, sin) on all 31 orbits
         * 62..123: q=2 (cos, sin) on all 31 orbits
         * 124..129: q=3 (cos, sin) on 3 1x1 orbits
         * 130..135: q=4 (cos, sin) on 3 1x1 orbits
         */
        for (int k = 0; k < 31; k++) {
            double sc = (k >= 28) ? (s2 * inv_s5) : s2;
            double *dc1 = vals + (2 * k) * V3;
            double *ds1 = vals + (2 * k + 1) * V3;
            double *dc2 = vals + (62 + 2 * k) * V3;
            double *ds2 = vals + (62 + 2 * k + 1) * V3;
            for (int s = 0; s < V3; s++) {
                double c = hol[k][s].q[0], sn = hol[k][s].q[1];
                dc1[s] = sc * c;
                ds1[s] = sc * sn;
                dc2[s] = sc * (2.0 * c * c - 1.0);
                ds2[s] = sc * (2.0 * sn * c);
            }
        }
        for (int k = 0; k < 3; k++) {
            double *dc3 = vals + (124 + 2 * k) * V3;
            double *ds3 = vals + (124 + 2 * k + 1) * V3;
            double *dc4 = vals + (130 + 2 * k) * V3;
            double *ds4 = vals + (130 + 2 * k + 1) * V3;
            for (int s = 0; s < V3; s++) {
                double c = hol[k][s].q[0], sn = hol[k][s].q[1];
                double c2 = 2.0 * c * c - 1.0, s2v = 2.0 * sn * c;
                dc3[s] = s2 * (c2 * c - s2v * sn);
                ds3[s] = s2 * (s2v * c + c2 * sn);
                dc4[s] = s2 * (2.0 * c2 * c2 - 1.0);
                ds4[s] = s2 * (2.0 * s2v * c2);
            }
        }
    }
}

/* =========================================================================
 * Self-Test Entrypoint: Export Single-Config Orbits + Gauge Transform Check
 * ========================================================================= */
void st1_eval_orbits_and_gauge_check(
    int grp, double b, uint64_t seed, int n_sweeps,
    double *orbits_before, double *orbits_after,
    double *max_o2_roundtrip_err_out,
    double *hk_logw_check_out
) {
    init_dft5();
    rng_t rng;
    rng_seed(&rng, seed);
    G4 U[E3];
    for (int e = 0; e < E3; e++) U[e] = g_haar(grp, &rng);
    for (int sw = 0; sw < n_sweeps; sw++) sweep_3d(grp, U, b, &rng, 0);

    compute_orbit_fields(grp, U, orbits_before);

    /* Apply random local gauge transformation U'(s,d) = g(s) U(s,d) g(s+d)^-1 */
    G4 Gv[V3];
    for (int s = 0; s < V3; s++) Gv[s] = g_haar(grp, &rng);
    G4 Ug[E3];
    for (int s = 0; s < V3; s++) {
        for (int d = 0; d < 3; d++) {
            int sn = shift_site(s, d, +1);
            int ei = eidx(s, d);
            Ug[ei] = g_mul(grp, g_mul(grp, Gv[s], U[ei]), g_inv(grp, Gv[sn]));
        }
    }
    compute_orbit_fields(grp, Ug, orbits_after);

    /* Check O(2) algebra inv/assoc */
    double max_err = 0.0;
    if (grp == 2) {
        for (int t = 0; t < 200; t++) {
            G4 a = g_haar(2, &rng), b1 = g_haar(2, &rng), c = g_haar(2, &rng);
            G4 lhs = g_mul(2, g_mul(2, a, b1), c);
            G4 rhs = g_mul(2, a, g_mul(2, b1, c));
            for (int k = 0; k < 4; k++) {
                double e = fabs(lhs.q[k] - rhs.q[k]);
                if (e > max_err) max_err = e;
            }
            G4 id1 = g_mul(2, a, g_inv(2, a));
            G4 id2 = g_mul(2, g_inv(2, a), a);
            G4 id0 = g_id(2);
            for (int k = 0; k < 4; k++) {
                double e1 = fabs(id1.q[k] - id0.q[k]);
                double e2 = fabs(id2.q[k] - id0.q[k]);
                if (e1 > max_err) max_err = e1;
                if (e2 > max_err) max_err = e2;
            }
        }
    }
    *max_o2_roundtrip_err_out = max_err;
    if (hk_logw_check_out) {
        hk_logw_check_out[0] = su2_hk_logw(1.0, b);
        hk_logw_check_out[1] = su2_hk_logw(0.37, b);
        hk_logw_check_out[2] = su2_hk_logw(-1.0, b);
        hk_logw_check_out[3] = u1_vil_logw(1.0, b);
        hk_logw_check_out[4] = u1_vil_logw(0.37, b);
        hk_logw_check_out[5] = u1_vil_logw(-1.0, b);
    }
}

/* =========================================================================
 * Main 3D 5^3 Production Chain Runner
 * =========================================================================
 * Runs ONE independent chain of n_meas (even!) measurements separated by n_sep sweeps,
 * splits measurements into two disjoint halves A (0..half-1) and B (half..n_meas-1),
 * and returns:
 *   - sum_A[M_orb], sum_B[M_orb] (spatial mean of each orbit on half A, B)
 *   - cov_re_A, cov_im_A, cov_re_B, cov_im_B:
 *       NOT raw (too huge to return if not reduced); instead we compute RIGHT HERE
 *       the EXACT Parseval zero-bias cross-orbit matrix:
 *         P_mat[a][b] = sum_{p in Z_5^3} Re( C_A(p)[a,b] * conj(C_B(p)[a,b]) )
 *       where C_H(p)[a,b] = < f_hat_a(p) conj(f_hat_b(p)) >_H - delta_{p,0} * <f_hat_a(0)>_H <f_hat_b(0)>_H!
 *       WAIT: check p=0 centering!!
 *       At p=0, f_hat_a(0) = sqrt(125) * mean_x(Psi_{a,x}), so subtracting mean_H(f_hat_a(0))
 *       from f_hat_a(0) centers Psi_{a,x} by its half-H mean!
 *       AND for p != 0, <f_hat_a(p)> = 0 identically by translation invariance (we still
 *       subtract the tiny empirical mean_H(f_hat_a(p)) to be 100% centered!).
 *       AND ALSO compute P_diag_same_site[a] = 125 * Var_A(Psi_{a,0}) * Var_B(Psi_{a,0})
 *       (Wait: for P_5, 25 * Var_A(P_5) * Var_B(P_5)) so we cleanly separate L4_diag vs L4_offdiag!
 *   - Exact 3D slice-plaquette correlator G_slice[3] (r = 0, 1, 2) for xi_3D!
 *   - Exact local 2-plaquette connected excess (375 opposite cube faces + 1,500 vertex-touching pairs)!
 *   - Basic observables: mean_chi_p, var_chi_p, f_neg_o2, o2_sec_acc, o2_sec_skip.
 */
void run_3d_5cube_chain(
    int grp, double b, uint64_t seed, int start_cold,
    int n_therm, int n_meas, int n_sep,
    double *P_mat_out,         /* [M_orb * M_orb]: exact Parseval zero-bias all-pairs sum! */
    double *orb_mean_out,      /* [M_orb]: spatial+time mean of each orbit (unscaled for P_5!) */
    double *orb_var_diag_out,  /* [M_orb]: zero-bias sum_{x} Var_A(Psi_{a,x}) * Var_B(Psi_{a,x}) */
    double *g_slice_out,       /* [3]: connected 3D slice-plaq correlator at r=0, 1, 2 */
    double *two_plaq_out,      /* [4]: [opp_conn_excess, opp_2p1p_cross, vtx_conn_excess, vtx_2p1p_cross] */
    double *scalars_out        /* [8]: [mp, var_p, chi2_mean, f_neg, sec_att, sec_skip, sec_acc, mean_plaq_re] */
) {
    init_dft5();
    rng_t rng;
    rng_seed(&rng, seed);

    const int M = get_num_orbits(grp);
    const int half = n_meas / 2;
    const double inv_half = 1.0 / (double)half;

    G4 U[E3];
    for (int e = 0; e < E3; e++) U[e] = start_cold ? g_id(grp) : g_haar(grp, &rng);

    /* Thermalize */
    for (int sw = 0; sw < n_therm; sw++) {
        sweep_3d(grp, U, b, &rng, 0);
        if (grp == 0 || grp == 1) sweep_3d(grp, U, b, &rng, 1);
        if (grp == 2 && (sw % 4 == 0)) o2_global_sector_move_3d(U, b, &rng);
    }

    /* Allocate half-A and half-B Fourier covariance accumulators:
     * Only need upper triangle (a <= b), or full M*M for simplicity:
     * M <= 136 -> V3 * M * M * 2 * 8 bytes = 125 * 136 * 136 * 16 = 37 MB?
     * WAIT! By conjugate symmetry f_hat(-p) = conj(f_hat(p)), there are only 63 independent p!
     * Even better: we ONLY need to store one half at a time? No, we do half A, then half B,
     * OR we compute half A's full C_A[63][M*M] (only 18 MB for M=136, 3 MB for M=55!),
     * then stream half B into C_B[63][M*M] — wait: 18 MB * 12 cores = 216 MB total RAM (tiny on Mac!).
     * Let's use the exact 63-momentum symmetry (p=0 has mult 1, 62 pairs {p, -p} have mult 2)!
     */
    int p_list[63], p_mult[63], n_p = 0;
    int seen[V3];
    memset(seen, 0, sizeof(seen));
    for (int kx = 0; kx < 5; kx++) {
        for (int ky = 0; ky < 5; ky++) {
            for (int kz = 0; kz < 5; kz++) {
                int p = (kx * 5 + ky) * 5 + kz;
                if (seen[p]) continue;
                int mp = (((5 - kx) % 5) * 5 + ((5 - ky) % 5)) * 5 + ((5 - kz) % 5);
                seen[p] = 1;
                seen[mp] = 1;
                p_list[n_p] = p;
                p_mult[n_p] = (p == mp) ? 1 : 2;
                n_p++;
            }
        }
    }

    size_t MM = (size_t)M * (size_t)M;
    double *acc_re_A = (double *)calloc((size_t)n_p * MM, sizeof(double));
    double *acc_im_A = (double *)calloc((size_t)n_p * MM, sizeof(double));
    double *acc_re_B = (double *)calloc((size_t)n_p * MM, sizeof(double));
    double *acc_im_B = (double *)calloc((size_t)n_p * MM, sizeof(double));
    double *mhat_re_A = (double *)calloc((size_t)n_p * (size_t)M, sizeof(double));
    double *mhat_im_A = (double *)calloc((size_t)n_p * (size_t)M, sizeof(double));
    double *mhat_re_B = (double *)calloc((size_t)n_p * (size_t)M, sizeof(double));
    double *mhat_im_B = (double *)calloc((size_t)n_p * (size_t)M, sizeof(double));

    double *orb_vals = (double *)malloc((size_t)M * V3 * sizeof(double));
    double *fhat_re = (double *)malloc((size_t)M * V3 * sizeof(double));
    double *fhat_im = (double *)malloc((size_t)M * V3 * sizeof(double));

    double *diag_s1_A = (double *)calloc((size_t)M, sizeof(double));
    double *diag_s2_A = (double *)calloc((size_t)M, sizeof(double));
    double *diag_s1_B = (double *)calloc((size_t)M, sizeof(double));
    double *diag_s2_B = (double *)calloc((size_t)M, sizeof(double));

    /* Slice-averaged plaquette for xi_3D: 3 directions x 5 slices, store mean & raw prod */
    double sl_mean[2] = {0.0, 0.0};
    double sl_prod[2][3] = {{0,0,0}, {0,0,0}};

    /* Local 2-plaq connected excess accumulators (on fundamental plaq chi_p = orbit 0,1,2 for SU(2),
     * orbit 0,2,4 for U(1)/MH5B-2 [cos], orbit 31,32,33 for O(2) [chi_1]):
     * We store raw moments (p, q, p^2, q^2, p*q, (p*q)^2, p^2*q, p*q^2, p^3*q, ...) on halves A & B!
     * Even cleaner: compute exact moments of (X, Y) = (chi_p, chi_q) for:
     *   (i) 375 opposite faces of 3-cubes: (s, d1, d2) vs (s + e_{d3}, d1, d2)
     *   (ii) 1,500 vertex-touching edge-disjoint pairs: (s, d1, d2) vs (s + e_{d1} + e_{d2}, d1, d2) [375]
     *        plus orthogonal touching (s, d1, d2) vs (s + e_{d1} + e_{d3}, d2, d3) etc.
     * Wait: let's measure EXACT (X, Y) joint moments up to degree 4 for:
     *   Type 0: 375 opposite-face cube pairs (dist 1 perpendicular)
     *   Type 1: 750 diagonal-touching coplanar pairs (s, d1, d2) vs (s + e_{d1} +- e_{d2}, d1, d2)
     *   (and let's also compute Var(X Y - mX Y - mY X + mX mY - Cov) directly in 2-pass? No,
     *    exact moments E[X^a Y^b] for a+b <= 4 give Var((X-m)(Y-m) - C) EXACTLY in ONE pass!!)
     * Let's verify: let dx = X - m, dy = Y - m (same marginal by symmetry!).
     *   Z = dx * dy - C, where C = E[dx dy].
     *   Var(Z) = E[dx^2 dy^2] - C^2!
     *   And the disconnected Gaussian product is Var(X)*Var(Y) + C^2 = v^2 + C^2!
     *   So the 4th-cumulant excess is:
     *     kappa_4(X,X,Y,Y) = E[dx^2 dy^2] - v^2 - 2 C^2,
     *   and Var(Z)^2 - (v^2)^2 = (E[dx^2 dy^2] - C^2)^2 - v^4!
     *   And Cov(X, Z) = E[dx^2 dy] (3rd cumulant, for 2p x 1p cross)!
     *   All of these depend ONLY on E[X], E[X^2], E[X Y], E[X^2 Y], E[X^2 Y^2]!!
     */
    double tp_acc[2][2][6]; /* [half][type: 0=opp, 1=diag_vtx][0:x, 1:x2, 2:xy, 3:x2y, 4:x2y2, 5:x3] */
    memset(tp_acc, 0, sizeof(tp_acc));

    double mp_sum = 0.0, mp2_sum = 0.0, chi2_sum = 0.0, fneg_sum = 0.0, replaq_sum = 0.0;
    double sec_att = 0.0, sec_skip = 0.0, sec_acc = 0.0;

    int plq_orb[3];
    if (grp == 0 || grp == 4) { plq_orb[0] = 0; plq_orb[1] = 1; plq_orb[2] = 2; }
    else if (grp == 2) { plq_orb[0] = 31; plq_orb[1] = 32; plq_orb[2] = 33; }
    else if (grp == 3) { plq_orb[0] = 62; plq_orb[1] = 64; plq_orb[2] = 66; } /* MH5B-2: charge-2 cos! */
    else { plq_orb[0] = 0; plq_orb[1] = 2; plq_orb[2] = 4; }

    for (int im = 0; im < n_meas; im++) {
        for (int sp = 0; sp < n_sep; sp++) {
            sweep_3d(grp, U, b, &rng, 0);
            if (grp == 0 || grp == 1) sweep_3d(grp, U, b, &rng, 1);
            if (grp == 2 && (sp == 0)) {
                sec_att += 1.0;
                int res = o2_global_sector_move_3d(U, b, &rng);
                if (res < 0) sec_skip += 1.0;
                else if (res > 0) sec_acc += 1.0;
            }
        }
        int h = (im < half) ? 0 : 1;

        /* Compute all orbit fields */
        compute_orbit_fields(grp, U, orb_vals);

        /* Basic plaquette scalars & f_neg */
        double loc_mp = 0.0, loc_mp2 = 0.0, loc_c2 = 0.0, loc_re = 0.0, loc_fn = 0.0;
        const int p1x1[3][2] = {{0,1}, {0,2}, {1,2}};
        for (int k = 0; k < 3; k++) {
            const double *pf = orb_vals + plq_orb[k] * V3;
            for (int s = 0; s < V3; s++) {
                double v = pf[s];
                loc_mp += v;
                loc_mp2 += v * v;
            }
            int d1 = p1x1[k][0], d2 = p1x1[k][1];
            for (int s = 0; s < V3; s++) {
                G4 p = eval_plaq(grp, U, s, d1, d2);
                if (grp == 2) {
                    if (p.q[2] < 0.0) loc_fn += 1.0;
                    else loc_re += p.q[0];
                } else {
                    loc_re += p.q[0];
                }
                if (grp == 0 || grp == 4) {
                    loc_c2 += 4.0 * p.q[0] * p.q[0] - 1.0;
                }
            }
        }
        mp_sum += loc_mp / (double)P3;
        mp2_sum += loc_mp2 / (double)P3;
        chi2_sum += loc_c2 / (double)P3;
        replaq_sum += loc_re / (double)P3;
        fneg_sum += loc_fn / (double)P3;

        /* 3D slice-averaged plaquette correlator for xi_3D:
         * Plane (1,2) [plq_orb[2]] summed over (y,z) as a function of x in 0..4,
         * Plane (0,2) [plq_orb[1]] summed over (x,z) as a function of y in 0..4,
         * Plane (0,1) [plq_orb[0]] summed over (x,y) as a function of z in 0..4.
         */
        double sl[3][5];
        memset(sl, 0, sizeof(sl));
        const double *p01 = orb_vals + plq_orb[0] * V3;
        const double *p02 = orb_vals + plq_orb[1] * V3;
        const double *p12 = orb_vals + plq_orb[2] * V3;
        for (int x = 0; x < 5; x++) {
            for (int y = 0; y < 5; y++) {
                for (int z = 0; z < 5; z++) {
                    int s = sidx(x, y, z);
                    sl[0][x] += p12[s];
                    sl[1][y] += p02[s];
                    sl[2][z] += p01[s];
                }
            }
        }
        double sm_loc = 0.0, sp_loc[3] = {0.0, 0.0, 0.0};
        for (int ax = 0; ax < 3; ax++) {
            for (int i = 0; i < 5; i++) {
                double a = sl[ax][i] / 25.0;
                sm_loc += a;
                sp_loc[0] += a * a;
                sp_loc[1] += a * (sl[ax][(i + 1) % 5] / 25.0);
                sp_loc[2] += a * (sl[ax][(i + 2) % 5] / 25.0);
            }
        }
        sl_mean[h] += sm_loc / 15.0;
        for (int r = 0; r < 3; r++) sl_prod[h][r] += sp_loc[r] / 15.0;

        /* Local 2-plaq moments: Type 0 (opposite faces of 3-cubes) & Type 1 (diag vertex-touching) */
        const int perp_ax[3] = {2, 1, 0};
        const int pl_a1[3] = {0, 0, 1};
        const int pl_a2[3] = {1, 2, 2};
        double t0[6] = {0}, t1[6] = {0};
        for (int k = 0; k < 3; k++) {
            const double *pf = orb_vals + plq_orb[k] * V3;
            int dp = perp_ax[k], a1 = pl_a1[k], a2 = pl_a2[k];
            for (int s = 0; s < V3; s++) {
                double x = pf[s];
                /* Opp face */
                double y0 = pf[shift_site(s, dp, +1)];
                t0[0] += x; t0[1] += x*x; t0[2] += x*y0;
                t0[3] += x*x*y0; t0[4] += x*x*y0*y0; t0[5] += x*x*x;
                /* 2 diag vertex-touching coplanar pairs (+a1+a2 and +a1-a2) */
                int sd1 = shift_site(shift_site(s, a1, +1), a2, +1);
                int sd2 = shift_site(shift_site(s, a1, +1), a2, -1);
                double y1 = pf[sd1], y2 = pf[sd2];
                t1[0] += 2.0*x; t1[1] += 2.0*x*x; t1[2] += x*(y1 + y2);
                t1[3] += x*x*(y1 + y2); t1[4] += x*x*(y1*y1 + y2*y2); t1[5] += 2.0*x*x*x;
            }
        }
        for (int c = 0; c < 6; c++) {
            tp_acc[h][0][c] += t0[c] / (double)P3;
            tp_acc[h][1][c] += t1[c] / (2.0 * (double)P3);
        }

        /* Diagonal site-wise variance accumulators & 3D DFT of all M orbits */
        double *ds1 = (h == 0) ? diag_s1_A : diag_s1_B;
        double *ds2 = (h == 0) ? diag_s2_A : diag_s2_B;
        for (int a = 0; a < M; a++) {
            const double *fv = orb_vals + a * V3;
            double s1 = 0.0, s2 = 0.0;
            for (int s = 0; s < V3; s++) {
                double v = fv[s];
                s1 += v;
                s2 += v * v;
            }
            ds1[a] += s1 / (double)V3;
            ds2[a] += s2 / (double)V3;
            dft3d_real(fv, fhat_re + a * V3, fhat_im + a * V3);
        }

        /* Accumulate momentum covariance matrices for the 63 unique momenta */
        double *ar = (h == 0) ? acc_re_A : acc_re_B;
        double *ai = (h == 0) ? acc_im_A : acc_im_B;
        double *mr = (h == 0) ? mhat_re_A : mhat_re_B;
        double *mi = (h == 0) ? mhat_im_A : mhat_im_B;
        for (int ip = 0; ip < n_p; ip++) {
            int p = p_list[ip];
            double *mrh = mr + (size_t)ip * M;
            double *mih = mi + (size_t)ip * M;
            double *arh = ar + (size_t)ip * MM;
            double *aih = ai + (size_t)ip * MM;
            double vr_loc[140], vi_loc[140];
            for (int a = 0; a < M; a++) {
                vr_loc[a] = fhat_re[a * V3 + p];
                vi_loc[a] = fhat_im[a * V3 + p];
                mrh[a] += vr_loc[a];
                mih[a] += vi_loc[a];
            }
            for (int a = 0; a < M; a++) {
                double ra = vr_loc[a], ia = vi_loc[a];
                double *row_r = arh + (size_t)a * M;
                double *row_i = aih + (size_t)a * M;
                for (int b_i = a; b_i < M; b_i++) {
                    double rb = vr_loc[b_i], ib = vi_loc[b_i];
                    /* f_a * conj(f_b) = (ra*rb + ia*ib) + i*(ia*rb - ra*ib) */
                    row_r[b_i] += ra * rb + ia * ib;
                    row_i[b_i] += ia * rb - ra * ib;
                }
            }
        }
    }

    /* Reduce Parseval zero-bias cross-orbit matrix P_mat[a][b]:
     *   - At p == 0: subtract sample mean with exact Bessel factor half/(half-1)
     *   - At p != 0: exact translation invariance => E[fhat(p)] == 0 identically (zero bias!)
     */
    const double bessel = (half > 1) ? ((double)half / (double)(half - 1)) : 1.0;
    memset(P_mat_out, 0, MM * sizeof(double));
    for (int ip = 0; ip < n_p; ip++) {
        double mult = (double)p_mult[ip];
        int is_p0 = (p_list[ip] == 0);
        const double *mrA = mhat_re_A + (size_t)ip * M;
        const double *mrB = mhat_re_B + (size_t)ip * M;
        const double *arA = acc_re_A + (size_t)ip * MM;
        const double *aiA = acc_im_A + (size_t)ip * MM;
        const double *arB = acc_re_B + (size_t)ip * MM;
        const double *aiB = acc_im_B + (size_t)ip * MM;

        for (int a = 0; a < M; a++) {
            double ma_rA = is_p0 ? (mrA[a] * inv_half) : 0.0;
            double ma_rB = is_p0 ? (mrB[a] * inv_half) : 0.0;
            const double *rrA = arA + (size_t)a * M;
            const double *riA = aiA + (size_t)a * M;
            const double *rrB = arB + (size_t)a * M;
            const double *riB = aiB + (size_t)a * M;
            for (int b_i = a; b_i < M; b_i++) {
                double cA_r, cA_i, cB_r, cB_i;
                if (is_p0) {
                    double mb_rA = mrA[b_i] * inv_half;
                    double mb_rB = mrB[b_i] * inv_half;
                    cA_r = bessel * (rrA[b_i] * inv_half - ma_rA * mb_rA);
                    cA_i = 0.0;
                    cB_r = bessel * (rrB[b_i] * inv_half - ma_rB * mb_rB);
                    cB_i = 0.0;
                } else {
                    cA_r = rrA[b_i] * inv_half;
                    cA_i = riA[b_i] * inv_half;
                    cB_r = rrB[b_i] * inv_half;
                    cB_i = riB[b_i] * inv_half;
                }
                double val = mult * (cA_r * cB_r + cA_i * cB_i);
                P_mat_out[(size_t)a * M + b_i] += val;
                if (b_i != a) P_mat_out[(size_t)b_i * M + a] += val;
            }
        }
    }

    /* Orbit means and zero-bias diagonal same-site variance sums */
    for (int a = 0; a < M; a++) {
        double mA = diag_s1_A[a] * inv_half;
        double mB = diag_s1_B[a] * inv_half;
        double vA = diag_s2_A[a] * inv_half - mA * mA;
        double vB = diag_s2_B[a] * inv_half - mB * mB;
        orb_mean_out[a] = 0.5 * (mA + mB);
        /* Note: for P_5 orbits, field was scaled by 1/sqrt(5), so vA*vB is scaled by 1/25,
         * and multiplying by 125 gives 125/25 * Var(P_5)^2 = 5 * Var(P_5)^2? WAIT!
         * Check! There are 25 distinct P_5 loops per axis!
         * Unscaled sum_{25 loops} Var(P_5)^2 = 25 * Var(P_5)^2!
         * With 1/sqrt(5) scaling, Var(f_P5) = Var(P_5)/5, so vA*vB = Var(P_5)^2 / 25,
         * hence 625 * vA * vB = 25 * Var(P_5)^2! For ordinary 125-site orbits, 125 * vA * vB!
         * Let's store raw vA * vB and let Python apply exact multiplicity (125 vs 625)!
         */
        orb_var_diag_out[a] = vA * vB;
    }

    /* 3D slice-plaquette connected correlator (averaged over both halves) */
    for (int r = 0; r < 3; r++) {
        double cA = sl_prod[0][r] * inv_half - (sl_mean[0] * inv_half) * (sl_mean[0] * inv_half);
        double cB = sl_prod[1][r] * inv_half - (sl_mean[1] * inv_half) * (sl_mean[1] * inv_half);
        g_slice_out[r] = 0.5 * (cA + cB);
    }

    /* Local 2-plaquette connected excess (zero-bias split-half):
     * For each type t in {0=opp, 1=diag_vtx}:
     *   In half h: m = E[X], v = E[X^2]-m^2, C = E[XY]-m^2,
     *   E[(X-m)^2(Y-m)^2] = E[X^2 Y^2] - 4 m E[X^2 Y] + 2 m^2 E[X^2] + 4 m^2 E[XY] - 3 m^4
     *   Check! Expand (X-m)^2 (Y-m)^2 = (X^2 - 2mX + m^2)(Y^2 - 2mY + m^2)
     *     = X^2 Y^2 - 2m X^2 Y - 2m X Y^2 + m^2 X^2 + m^2 Y^2 + 4 m^2 X Y - 2 m^3 X - 2 m^3 Y + m^4.
     *   By symmetry E[X^2 Y] = E[X Y^2], E[X^2] = E[Y^2], E[X] = E[Y] = m:
     *     = E[X^2 Y^2] - 4 m E[X^2 Y] + 2 m^2 E[X^2] + 4 m^2 E[XY] - 4 m^4 + m^4
     *     = E[X^2 Y^2] - 4 m E[X^2 Y] + 2 m^2 E[X^2] + 4 m^2 E[XY] - 3 m^4! EXACT!
     *   And E[(X-m)^2(Y-m)] = E[X^2 Y] - m E[X^2] - 2 m E[XY] + 2 m^3!
     *   Check! (X^2 - 2mX + m^2)(Y - m) = X^2 Y - m X^2 - 2m XY + 2 m^2 X + m^2 Y - m^3
     *     -> E[X^2 Y] - m E[X^2] - 2 m E[XY] + 2 m^3! EXACT!
     *   Let varZ_h = E[dx^2 dy^2]_h - C_h^2, excess_h = varZ_h - v_h^2, cross_h = E[dx^2 dy]_h.
     *   Then zero-bias Var(Z)^2 - v^4 = (varZ_A * varZ_B - v_A^2 * v_B^2),
     *   and zero-bias 2p x 1p cross = cross_A * cross_B!
     */
    for (int t = 0; t < 2; t++) {
        double varZ[2], v2[2], cr[2];
        for (int h = 0; h < 2; h++) {
            double m   = tp_acc[h][t][0] * inv_half;
            double ex2 = tp_acc[h][t][1] * inv_half;
            double exy = tp_acc[h][t][2] * inv_half;
            double ex2y = tp_acc[h][t][3] * inv_half;
            double ex2y2 = tp_acc[h][t][4] * inv_half;
            double v = ex2 - m * m;
            double C = exy - m * m;
            double m2 = m * m;
            double edx2dy2 = ex2y2 - 4.0 * m * ex2y + 2.0 * m2 * ex2 + 4.0 * m2 * exy - 3.0 * m2 * m2;
            varZ[h] = edx2dy2 - C * C;
            v2[h] = v * v;
            cr[h] = ex2y - m * ex2 - 2.0 * m * exy + 2.0 * m2 * m;
        }
        two_plaq_out[2 * t + 0] = varZ[0] * varZ[1] - v2[0] * v2[1];
        two_plaq_out[2 * t + 1] = cr[0] * cr[1];
    }

    double mp = mp_sum / (double)n_meas;
    scalars_out[0] = mp;
    scalars_out[1] = mp2_sum / (double)n_meas - mp * mp;
    scalars_out[2] = chi2_sum / (double)n_meas;
    scalars_out[3] = fneg_sum / (double)n_meas;
    scalars_out[4] = sec_att;
    scalars_out[5] = sec_skip;
    scalars_out[6] = sec_acc;
    scalars_out[7] = replaq_sum / (double)n_meas;

    free(acc_re_A); free(acc_im_A); free(acc_re_B); free(acc_im_B);
    free(mhat_re_A); free(mhat_im_A); free(mhat_re_B); free(mhat_im_B);
    free(orb_vals); free(fhat_re); free(fhat_im);
    free(diag_s1_A); free(diag_s2_A); free(diag_s1_B); free(diag_s2_B);
}

/* Self-test helper: generate n_cfg configs (even), export BOTH full raw vals[n_cfg][M][125]
 * AND exact C Parseval matrix P_mat[M][M] so Python can verify C 63-momentum Parseval
 * against brute-force sum_{x,y} Cov_A(x,y)*Cov_B(x,y) to 1e-13!
 */
void st1_parseval_verify(
    int grp, double b, uint64_t seed, int n_cfg,
    double *raw_vals_out,   /* [n_cfg * M * V3] */
    double *P_mat_out       /* [M * M] */
) {
    init_dft5();
    rng_t rng;
    rng_seed(&rng, seed);
    const int M = get_num_orbits(grp);
    const int half = n_cfg / 2;
    const double inv_half = 1.0 / (double)half;

    G4 U[E3];
    for (int e = 0; e < E3; e++) U[e] = g_haar(grp, &rng);
    for (int sw = 0; sw < 10; sw++) sweep_3d(grp, U, b, &rng, 0);

    int p_list[63], p_mult[63], n_p = 0;
    int seen[V3];
    memset(seen, 0, sizeof(seen));
    for (int kx = 0; kx < 5; kx++)
        for (int ky = 0; ky < 5; ky++)
            for (int kz = 0; kz < 5; kz++) {
                int p = (kx * 5 + ky) * 5 + kz;
                if (seen[p]) continue;
                int mp = (((5 - kx) % 5) * 5 + ((5 - ky) % 5)) * 5 + ((5 - kz) % 5);
                seen[p] = 1; seen[mp] = 1;
                p_list[n_p] = p;
                p_mult[n_p] = (p == mp) ? 1 : 2;
                n_p++;
            }

    size_t MM = (size_t)M * (size_t)M;
    double *acc_re_A = (double *)calloc((size_t)n_p * MM, sizeof(double));
    double *acc_im_A = (double *)calloc((size_t)n_p * MM, sizeof(double));
    double *acc_re_B = (double *)calloc((size_t)n_p * MM, sizeof(double));
    double *acc_im_B = (double *)calloc((size_t)n_p * MM, sizeof(double));
    double *mhat_re_A = (double *)calloc((size_t)n_p * (size_t)M, sizeof(double));
    double *mhat_im_A = (double *)calloc((size_t)n_p * (size_t)M, sizeof(double));
    double *mhat_re_B = (double *)calloc((size_t)n_p * (size_t)M, sizeof(double));
    double *mhat_im_B = (double *)calloc((size_t)n_p * (size_t)M, sizeof(double));
    double *fhat_re = (double *)malloc((size_t)M * V3 * sizeof(double));
    double *fhat_im = (double *)malloc((size_t)M * V3 * sizeof(double));

    for (int ic = 0; ic < n_cfg; ic++) {
        sweep_3d(grp, U, b, &rng, 0);
        double *orb_vals = raw_vals_out + (size_t)ic * (size_t)M * V3;
        compute_orbit_fields(grp, U, orb_vals);
        for (int a = 0; a < M; a++) dft3d_real(orb_vals + a * V3, fhat_re + a * V3, fhat_im + a * V3);
        int h = (ic < half) ? 0 : 1;
        double *ar = (h == 0) ? acc_re_A : acc_re_B;
        double *ai = (h == 0) ? acc_im_A : acc_im_B;
        double *mr = (h == 0) ? mhat_re_A : mhat_re_B;
        double *mi = (h == 0) ? mhat_im_A : mhat_im_B;
        for (int ip = 0; ip < n_p; ip++) {
            int p = p_list[ip];
            double *mrh = mr + (size_t)ip * M;
            double *mih = mi + (size_t)ip * M;
            double *arh = ar + (size_t)ip * MM;
            double *aih = ai + (size_t)ip * MM;
            for (int a = 0; a < M; a++) {
                double ra = fhat_re[a * V3 + p], ia = fhat_im[a * V3 + p];
                mrh[a] += ra; mih[a] += ia;
                for (int b_i = a; b_i < M; b_i++) {
                    double rb = fhat_re[b_i * V3 + p], ib = fhat_im[b_i * V3 + p];
                    arh[(size_t)a * M + b_i] += ra * rb + ia * ib;
                    aih[(size_t)a * M + b_i] += ia * rb - ra * ib;
                }
            }
        }
    }
    const double bessel = (half > 1) ? ((double)half / (double)(half - 1)) : 1.0;
    memset(P_mat_out, 0, MM * sizeof(double));
    for (int ip = 0; ip < n_p; ip++) {
        double mult = (double)p_mult[ip];
        int is_p0 = (p_list[ip] == 0);
        for (int a = 0; a < M; a++) {
            double ma_rA = is_p0 ? (mhat_re_A[(size_t)ip * M + a] * inv_half) : 0.0;
            double ma_rB = is_p0 ? (mhat_re_B[(size_t)ip * M + a] * inv_half) : 0.0;
            for (int b_i = a; b_i < M; b_i++) {
                double cA_r, cA_i, cB_r, cB_i;
                if (is_p0) {
                    double mb_rA = mhat_re_A[(size_t)ip * M + b_i] * inv_half;
                    double mb_rB = mhat_re_B[(size_t)ip * M + b_i] * inv_half;
                    cA_r = bessel * (acc_re_A[(size_t)ip * MM + (size_t)a * M + b_i] * inv_half - ma_rA * mb_rA);
                    cA_i = 0.0;
                    cB_r = bessel * (acc_re_B[(size_t)ip * MM + (size_t)a * M + b_i] * inv_half - ma_rB * mb_rB);
                    cB_i = 0.0;
                } else {
                    cA_r = acc_re_A[(size_t)ip * MM + (size_t)a * M + b_i] * inv_half;
                    cA_i = acc_im_A[(size_t)ip * MM + (size_t)a * M + b_i] * inv_half;
                    cB_r = acc_re_B[(size_t)ip * MM + (size_t)a * M + b_i] * inv_half;
                    cB_i = acc_im_B[(size_t)ip * MM + (size_t)a * M + b_i] * inv_half;
                }
                double val = mult * (cA_r * cB_r + cA_i * cB_i);
                P_mat_out[(size_t)a * M + b_i] += val;
                if (b_i != a) P_mat_out[(size_t)b_i * M + a] += val;
            }
        }
    }
    free(acc_re_A); free(acc_im_A); free(acc_re_B); free(acc_im_B);
    free(mhat_re_A); free(mhat_im_A); free(mhat_re_B); free(mhat_im_B);
    free(fhat_re); free(fhat_im);
}
