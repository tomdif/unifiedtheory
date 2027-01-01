/*
 * _wave18_rp_blocking_kernel.c
 *
 * 12-core C-accelerated 4D Lattice Gauge Monte Carlo kernel for Experiment 2:
 * Head-to-head comparison of THREE 2-step blocking maps (16^4 -> 8^4 -> 4^4)
 * on the EXACT SAME equilibrated fine configurations, for BOTH hard (alpha=inf)
 * and soft (alpha=18, strength 18*b_0) pins, and for BOTH 4D SU(2) and 4D O(2):
 *   Map 0: iso_sym27     (27 offsets, 79 paths on all 4 axes)
 *   Map 1: rp_sym9_sym27 (OpenAI WILSON_BLOCK_REFLECTION §5:
 *                         13 in-plane spatial paths on mu=1,2,3; 79 paths on mu=0)
 *   Map 2: rp_sym9_str2  (Wave 16.5:
 *                         13 in-plane spatial paths on mu=1,2,3; 1 straight-2 path on mu=0)
 *
 * Measures at Step 0 (16^4), Step 1 (8^4), Step 2 (4^4):
 *   - p_t, p_s, r_t (2t x 1s), r_st (1t x 2s), r_ss (1s x 2s)
 *   - Exact 3x3 Schwinger-Dyson force Gram matrix G_{ij} (T, S, R) -> exact (b_t, b_s),
 *     b_SD, 3-param (b_t3, b_s3, c_rect), and RMS force error sqrt(c^T G^-1 c - c_p b_SD)
 *   - Temporal preservation diagnostics: zero-momentum spatial-plaquette correlator
 *     C_sp(dt=0,1,2) and temporal Polyakov loop correlator C_P(dr=0,1,2)!
 */

#include <math.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

/* ---- Xoshiro256** RNG ---- */
typedef struct { uint64_t s[4]; } rng_t;

static inline uint64_t rotl64(uint64_t x, int k) { return (x << k) | (x >> (64 - k)); }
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
    const uint64_t res = rotl64(r->s[1] * 5, 7) * 9;
    const uint64_t t = r->s[1] << 17;
    r->s[2] ^= r->s[0]; r->s[3] ^= r->s[1];
    r->s[1] ^= r->s[2]; r->s[0] ^= r->s[3];
    r->s[2] ^= t; r->s[3] = rotl64(r->s[3], 45);
    return res;
}
static inline double rng_uniform(rng_t *r) {
    return (rng_u64(r) >> 11) * (1.0 / 9007199254740992.0);
}
static inline double rng_uniform_open(rng_t *r) {
    double u = rng_uniform(r);
    return (u < 1e-16) ? 1e-16 : ((u > 1.0 - 1e-16) ? (1.0 - 1e-16) : u);
}
static inline double rng_normal(rng_t *r) {
    double u1 = rng_uniform_open(r), u2 = rng_uniform(r);
    return sqrt(-2.0 * log(u1)) * cos(2.0 * M_PI * u2);
}

static double log_i0(double x) {
    if (x < 0.0) x = -x;
    if (x < 1e-12) return 0.25 * x * x;
    if (x <= 15.0) {
        double y = 0.25 * x * x, term = 1.0, sum = 1.0;
        for (int k = 1; k <= 40; k++) {
            term *= y / ((double)k * (double)k);
            sum += term;
            if (term < 1e-16 * sum) break;
        }
        return log(sum);
    }
    double invx = 1.0 / x, sum = 1.0, term = 1.0;
    for (int k = 1; k <= 12; k++) {
        double c = 2.0 * k - 1.0;
        term *= (c * c) * invx / (8.0 * (double)k);
        sum += term;
    }
    return x - 0.5 * log(2.0 * M_PI * x) + log(sum);
}

static double sample_vm(rng_t *r, double kappa) {
    if (kappa < 1e-12) return 2.0 * M_PI * rng_uniform(r) - M_PI;
    if (kappa < 1e-2) {
        for (;;) {
            double th = 2.0 * M_PI * rng_uniform(r) - M_PI;
            if (rng_uniform(r) <= exp(kappa * (cos(th) - 1.0))) return th;
        }
    }
    if (kappa > 1e6) return rng_normal(r) / sqrt(kappa);
    double tau = 1.0 + sqrt(1.0 + 4.0 * kappa * kappa);
    double rho = (tau - sqrt(2.0 * tau)) / (2.0 * kappa);
    double rv = (1.0 + rho * rho) / (2.0 * rho);
    for (;;) {
        double u1 = rng_uniform(r), u2 = rng_uniform_open(r), u3 = rng_uniform(r);
        double z = cos(M_PI * u1);
        double f = (1.0 + rv * z) / (rv + z);
        double c = kappa * (rv - f);
        if (c * (2.0 - c) - u2 > 0.0 || log(c / u2) + 1.0 - c >= 0.0) {
            if (f > 1.0) f = 1.0;
            if (f < -1.0) f = -1.0;
            double ang = acos(f);
            return (u3 >= 0.5) ? ang : -ang;
        }
    }
}

/* ---- SU(2) & O(2) types ---- */
typedef struct { double a, b, c, d; } quat_t;
typedef struct { int sig; double th; } o2_t;

static inline quat_t q_mul(quat_t x, quat_t y) {
    quat_t r = {
        x.a*y.a - x.b*y.b - x.c*y.c - x.d*y.d,
        x.a*y.b + x.b*y.a + x.c*y.d - x.d*y.c,
        x.a*y.c - x.b*y.d + x.c*y.a + x.d*y.b,
        x.a*y.d + x.b*y.c - x.c*y.b + x.d*y.a
    };
    return r;
}
static inline quat_t q_conj(quat_t x) { quat_t r = { x.a, -x.b, -x.c, -x.d }; return r; }
static inline double q_dot(quat_t x, quat_t y) { return x.a*y.a + x.b*y.b + x.c*y.c + x.d*y.d; }
static quat_t q_haar(rng_t *r) {
    for (;;) {
        double x0 = rng_normal(r), x1 = rng_normal(r), x2 = rng_normal(r), x3 = rng_normal(r);
        double n2 = x0*x0 + x1*x1 + x2*x2 + x3*x3;
        if (n2 > 1e-12) {
            double inv = 1.0 / sqrt(n2);
            quat_t q = { x0*inv, x1*inv, x2*inv, x3*inv };
            return q;
        }
    }
}
static quat_t q_tilt(rng_t *r, double alpha) {
    if (alpha < 1e-10) return q_haar(r);
    double a0;
    if (alpha < 1.5) {
        double emax = exp(alpha), emin = exp(-alpha);
        for (;;) {
            double x = log(emin + rng_uniform(r) * (emax - emin)) / alpha;
            if (x > 1.0) x = 1.0;
            if (x < -1.0) x = -1.0;
            double v = rng_uniform(r);
            if (v * v <= 1.0 - x * x) { a0 = x; break; }
        }
    } else {
        for (;;) {
            double r1 = rng_uniform_open(r), r2 = rng_uniform_open(r), r3 = rng_uniform(r);
            double c = cos(2.0 * M_PI * r3);
            double lam2 = -(log(r1) + c * c * log(r2)) / (2.0 * alpha);
            if (lam2 >= 1.0) continue;
            double r4 = rng_uniform(r);
            if (r4 * r4 <= 1.0 - lam2) { a0 = 1.0 - 2.0 * lam2; break; }
        }
    }
    double rad = sqrt(fmax(0.0, 1.0 - a0 * a0));
    double z = 2.0 * rng_uniform(r) - 1.0, phi = 2.0 * M_PI * rng_uniform(r);
    double s = sqrt(fmax(0.0, 1.0 - z * z));
    quat_t q = { a0, rad * s * cos(phi), rad * s * sin(phi), rad * z };
    return q;
}

static inline o2_t o2_mul(o2_t a, o2_t b) {
    o2_t r = { a.sig ^ b.sig, (b.sig ? -a.th : a.th) + b.th };
    return r;
}
static inline o2_t o2_inv(o2_t a) {
    o2_t r = { a.sig, a.sig ? a.th : -a.th };
    return r;
}
static o2_t o2_tilt(rng_t *r, double kappa) {
    double li0 = log_i0(kappa);
    double p1 = (li0 > 50.0) ? 0.0 : 1.0 / (1.0 + exp(li0));
    o2_t e;
    if (rng_uniform(r) < p1) {
        e.sig = 1;
        e.th = 2.0 * M_PI * rng_uniform(r) - M_PI;
    } else {
        e.sig = 0;
        e.th = sample_vm(r, kappa);
    }
    return e;
}

/* ---- Blocking Path Table ---- */
typedef struct {
    int len;
    int steps[8];
    double w;
} path_t;

typedef struct {
    int n_paths[4];
    path_t paths[4][80];
} bmap_t;

/* Next permutation helper for small int arrays (len <= 3) */
static int next_perm(int *a, int n) {
    int i = n - 2;
    while (i >= 0 && a[i] >= a[i + 1]) i--;
    if (i < 0) return 0;
    int j = n - 1;
    while (a[j] <= a[i]) j--;
    int tmp = a[i]; a[i] = a[j]; a[j] = tmp;
    for (int l = i + 1, r = n - 1; l < r; l++, r--) {
        tmp = a[l]; a[l] = a[r]; a[r] = tmp;
    }
    return 1;
}

/*
 * map_type:
 *   0 = iso_sym27     (79 paths all 4 dirs)
 *   1 = rp_sym9_sym27 (mu=0: 79 paths; mu=1,2,3: 13 in-plane spatial paths)
 *   2 = rp_sym9_str2  (mu=0: 1 straight-2 path; mu=1,2,3: 13 in-plane spatial paths)
 */
static void build_bmap(bmap_t *M, int map_type) {
    for (int mu = 0; mu < 4; mu++) {
        M->n_paths[mu] = 0;
        if (map_type == 2 && mu == 0) {
            path_t p;
            p.len = 2; p.steps[0] = 0; p.steps[1] = 0; p.w = 1.0;
            M->paths[mu][0] = p;
            M->n_paths[mu] = 1;
            continue;
        }
        int axes[3], na = 0;
        for (int j = 0; j < 4; j++) {
            if (j == mu) continue;
            if ((map_type == 1 || map_type == 2) && j == 0) continue;
            axes[na++] = j;
        }
        int n_off = (na == 3) ? 27 : 9;
        for (int k = 0; k < n_off; k++) {
            int n = k;
            double w = 1.0;
            int tr[3], ntr = 0;
            for (int a = 0; a < na; a++) {
                int delta = (n % 3) - 1;
                n /= 3;
                if (delta != 0) {
                    w *= 0.25;
                    tr[ntr++] = 2 * axes[a] + (delta < 0 ? 1 : 0);
                } else {
                    w *= 0.5;
                }
            }
            for (int f = 2; f <= ntr; f++) w /= (double)f;
            /* Sort tr ascending for next_perm */
            for (int i = 0; i < ntr; i++)
                for (int j = i + 1; j < ntr; j++)
                    if (tr[i] > tr[j]) { int tmp = tr[i]; tr[i] = tr[j]; tr[j] = tmp; }
            do {
                path_t p;
                int idx = 0;
                for (int i = 0; i < ntr; i++) p.steps[idx++] = tr[i];
                p.steps[idx++] = 2 * mu;
                p.steps[idx++] = 2 * mu;
                for (int i = ntr - 1; i >= 0; i--) p.steps[idx++] = tr[i] ^ 1;
                p.len = idx;
                p.w = w;
                M->paths[mu][M->n_paths[mu]++] = p;
            } while (ntr > 1 && next_perm(tr, ntr));
        }
    }
}

/* ---- Hypercubic L^4 Lattice ---- */
typedef struct {
    int group; /* 0=SU(2), 2=O(2) */
    int L, V;
    int *nb;
    int *par;
    int *doubled;
    quat_t *u_su2;
    o2_t *u_o2;
} cube_t;

static void cube_init(cube_t *C, int group, int L) {
    C->group = group; C->L = L; C->V = L * L * L * L;
    C->nb = (int *)malloc((size_t)(8 * C->V) * sizeof(int));
    C->par = (int *)malloc((size_t)C->V * sizeof(int));
    C->doubled = (int *)malloc((size_t)C->V * sizeof(int));
    for (int t = 0; t < L; t++) {
        int tp = (t + 1) % L, tm = (t + L - 1) % L;
        for (int x = 0; x < L; x++) {
            int xp = (x + 1) % L, xm = (x + L - 1) % L;
            for (int y = 0; y < L; y++) {
                int yp = (y + 1) % L, ym = (y + L - 1) % L;
                for (int z = 0; z < L; z++) {
                    int zp = (z + 1) % L, zm = (z + L - 1) % L;
                    int s = (((t * L + x) * L + y) * L + z);
                    C->par[s] = (t + x + y + z) & 1;
                    C->nb[8*s + 0] = (((tp * L + x) * L + y) * L + z);
                    C->nb[8*s + 1] = (((tm * L + x) * L + y) * L + z);
                    C->nb[8*s + 2] = (((t * L + xp) * L + y) * L + z);
                    C->nb[8*s + 3] = (((t * L + xm) * L + y) * L + z);
                    C->nb[8*s + 4] = (((t * L + x) * L + yp) * L + z);
                    C->nb[8*s + 5] = (((t * L + x) * L + ym) * L + z);
                    C->nb[8*s + 6] = (((t * L + x) * L + y) * L + zp);
                    C->nb[8*s + 7] = (((t * L + x) * L + y) * L + zm);
                    int L2 = 2 * L;
                    C->doubled[s] = ((((2*t) * L2 + (2*x)) * L2 + (2*y)) * L2 + (2*z));
                }
            }
        }
    }
    C->u_su2 = (group == 0) ? (quat_t *)malloc((size_t)(4 * C->V) * sizeof(quat_t)) : NULL;
    C->u_o2  = (group == 2) ? (o2_t *)malloc((size_t)(4 * C->V) * sizeof(o2_t)) : NULL;
}

static void cube_free(cube_t *C) {
    free(C->nb); free(C->par); free(C->doubled);
    free(C->u_su2); free(C->u_o2);
}

static void cube_init_state(cube_t *C, rng_t *r, int cold) {
    int E = 4 * C->V;
    if (C->group == 0) {
        quat_t id = {1, 0, 0, 0};
        for (int i = 0; i < E; i++) C->u_su2[i] = cold ? id : q_haar(r);
    } else {
        o2_t id = {0, 0.0};
        for (int i = 0; i < E; i++) {
            if (cold) C->u_o2[i] = id;
            else {
                C->u_o2[i].sig = (rng_u64(r) & 1ULL) ? 1 : 0;
                C->u_o2[i].th = 2.0 * M_PI * rng_uniform(r) - M_PI;
            }
        }
    }
}

static void cube_sweep(cube_t *C, rng_t *r, double b, int reflect) {
    for (int mu = 0; mu < 4; mu++) {
        for (int p = 0; p < 2; p++) {
            for (int s = 0; s < C->V; s++) {
                if (C->par[s] != p) continue;
                int smu = C->nb[8*s + 2*mu];
                if (C->group == 0) {
                    quat_t h = {0, 0, 0, 0};
                    for (int nu = 0; nu < 4; nu++) {
                        if (nu == mu) continue;
                        int snu = C->nb[8*s + 2*nu];
                        quat_t vp = q_mul(q_mul(C->u_su2[4*s + nu], C->u_su2[4*snu + mu]),
                                          q_conj(C->u_su2[4*smu + nu]));
                        int sm_nu = C->nb[8*s + 2*nu + 1];
                        int smu_mnu = C->nb[8*smu + 2*nu + 1];
                        quat_t vn = q_mul(q_mul(q_conj(C->u_su2[4*sm_nu + nu]), C->u_su2[4*sm_nu + mu]),
                                          C->u_su2[4*smu_mnu + nu]);
                        h.a += vp.a + vn.a; h.b += vp.b + vn.b;
                        h.c += vp.c + vn.c; h.d += vp.d + vn.d;
                    }
                    double nrm = sqrt(q_dot(h, h));
                    if (nrm < 1e-14) { if (!reflect) C->u_su2[4*s + mu] = q_haar(r); }
                    else {
                        double inv = 1.0 / nrm;
                        quat_t w = { h.a*inv, h.b*inv, h.c*inv, h.d*inv };
                        if (reflect) {
                            quat_t u = C->u_su2[4*s + mu];
                            double d2 = 2.0 * q_dot(w, u);
                            quat_t un = { d2*w.a - u.a, d2*w.b - u.b, d2*w.c - u.c, d2*w.d - u.d };
                            double ui = 1.0 / sqrt(q_dot(un, un));
                            un.a *= ui; un.b *= ui; un.c *= ui; un.d *= ui;
                            C->u_su2[4*s + mu] = un;
                        } else {
                            C->u_su2[4*s + mu] = q_mul(q_tilt(r, b * nrm), w);
                        }
                    }
                } else {
                    double h0x = 0, h0y = 0, h1x = 0, h1y = 0;
                    for (int nu = 0; nu < 4; nu++) {
                        if (nu == mu) continue;
                        int snu = C->nb[8*s + 2*nu];
                        o2_t vp = o2_mul(o2_mul(C->u_o2[4*s + nu], C->u_o2[4*snu + mu]),
                                         o2_inv(C->u_o2[4*smu + nu]));
                        if (vp.sig == 0) { h0x += cos(vp.th); h0y += sin(vp.th); }
                        else             { h1x += cos(vp.th); h1y += sin(vp.th); }
                        int sm_nu = C->nb[8*s + 2*nu + 1];
                        int smu_mnu = C->nb[8*smu + 2*nu + 1];
                        o2_t vn = o2_mul(o2_mul(o2_inv(C->u_o2[4*sm_nu + nu]), C->u_o2[4*sm_nu + mu]),
                                         C->u_o2[4*smu_mnu + nu]);
                        if (vn.sig == 0) { h0x += cos(vn.th); h0y += sin(vn.th); }
                        else             { h1x += cos(vn.th); h1y += sin(vn.th); }
                    }
                    h0x *= b; h0y *= b; h1x *= b; h1y *= b;
                    if (reflect) {
                        int sg = C->u_o2[4*s + mu].sig;
                        double hx = sg ? h1x : h0x, hy = sg ? h1y : h0y;
                        if (hypot(hx, hy) > 1e-14) {
                            double th = 2.0 * atan2(hy, hx) - C->u_o2[4*s + mu].th;
                            if (th > M_PI) th -= 2.0 * M_PI;
                            if (th < -M_PI) th += 2.0 * M_PI;
                            C->u_o2[4*s + mu].th = th;
                        }
                    } else {
                        double r0 = hypot(h0x, h0y), r1 = hypot(h1x, h1y);
                        double diff = log_i0(r1) - log_i0(r0);
                        double p1 = (diff > 50.0) ? 1.0 : ((diff < -50.0) ? 0.0 : 1.0 / (1.0 + exp(-diff)));
                        int sg = (rng_uniform(r) < p1) ? 1 : 0;
                        C->u_o2[4*s + mu].sig = sg;
                        double hx = sg ? h1x : h0x, hy = sg ? h1y : h0y, nrm = sg ? r1 : r0;
                        if (nrm < 1e-14) C->u_o2[4*s + mu].th = 2.0 * M_PI * rng_uniform(r) - M_PI;
                        else {
                            double th = atan2(hy, hx) + sample_vm(r, nrm);
                            if (th > M_PI) th -= 2.0 * M_PI;
                            if (th < -M_PI) th += 2.0 * M_PI;
                            C->u_o2[4*s + mu].th = th;
                        }
                    }
                }
            }
        }
    }
}

static inline quat_t cube_along_su2(const cube_t *C, int s, int dir) {
    return (dir & 1) ? q_conj(C->u_su2[4 * C->nb[8*s + dir] + (dir >> 1)])
                     : C->u_su2[4 * s + (dir >> 1)];
}
static inline o2_t cube_along_o2(const cube_t *C, int s, int dir) {
    return (dir & 1) ? o2_inv(C->u_o2[4 * C->nb[8*s + dir] + (dir >> 1)])
                     : C->u_o2[4 * s + (dir >> 1)];
}

static void cube_block(
    cube_t *dst, const cube_t *src, const bmap_t *M,
    const quat_t *noise_su2, const o2_t *noise_o2
) {
    for (int mu = 0; mu < 4; mu++) {
        int np = M->n_paths[mu];
        for (int s = 0; s < dst->V; s++) {
            int fx = dst->doubled[s];
            if (dst->group == 0) {
                quat_t sum = {0, 0, 0, 0};
                for (int ip = 0; ip < np; ip++) {
                    const path_t *p = &M->paths[mu][ip];
                    int cur = fx;
                    quat_t prod = {1, 0, 0, 0};
                    for (int k = 0; k < p->len; k++) {
                        int d = p->steps[k];
                        prod = q_mul(prod, cube_along_su2(src, cur, d));
                        cur = src->nb[8*cur + d];
                    }
                    sum.a += p->w * prod.a; sum.b += p->w * prod.b;
                    sum.c += p->w * prod.c; sum.d += p->w * prod.d;
                }
                double nrm = sqrt(q_dot(sum, sum));
                quat_t pol = (nrm > 1e-14)
                    ? (quat_t){ sum.a/nrm, sum.b/nrm, sum.c/nrm, sum.d/nrm }
                    : (quat_t){ 1.0, 0.0, 0.0, 0.0 };
                dst->u_su2[4*s + mu] = noise_su2 ? q_mul(noise_su2[4*s + mu], pol) : pol;
            } else {
                double v0x = 0, v0y = 0, v1x = 0, v1y = 0;
                for (int ip = 0; ip < np; ip++) {
                    const path_t *p = &M->paths[mu][ip];
                    int cur = fx;
                    o2_t prod = {0, 0.0};
                    for (int k = 0; k < p->len; k++) {
                        int d = p->steps[k];
                        prod = o2_mul(prod, cube_along_o2(src, cur, d));
                        cur = src->nb[8*cur + d];
                    }
                    if (prod.sig == 0) { v0x += p->w * cos(prod.th); v0y += p->w * sin(prod.th); }
                    else               { v1x += p->w * cos(prod.th); v1y += p->w * sin(prod.th); }
                }
                o2_t pol;
                double n0 = v0x*v0x + v0y*v0y, n1 = v1x*v1x + v1y*v1y;
                if (n0 >= n1) {
                    pol.sig = 0;
                    pol.th = (n0 > 1e-28) ? atan2(v0y, v0x) : 0.0;
                } else {
                    pol.sig = 1;
                    pol.th = (n1 > 1e-28) ? atan2(v1y, v1x) : 0.0;
                }
                dst->u_o2[4*s + mu] = noise_o2 ? o2_mul(noise_o2[4*s + mu], pol) : pol;
            }
        }
    }
}

/*
 * Measure 17 observables on a cube_t (L >= 4):
 *  0: p_t   (temporal plaquette)
 *  1: p_s   (spatial plaquette)
 *  2: r_t   (2t x 1s reflected temporal rectangle)
 *  3: r_st  (1t x 2s rectangle)
 *  4: r_ss  (1s x 2s spatial rectangle)
 *  5..10: G_{00}, G_{01}, G_{02}, G_{11}, G_{12}, G_{22} (3x3 force Gram matrix for T, S, R)
 *  11: C_sp_var = Var_t(S_slice(t))      (dt=0 connected spatial-plaquette slice correlator)
 *  12: C_sp_1   = Cov_t(S(t), S(t+1))    (dt=1)
 *  13: C_sp_2   = Cov_t(S(t), S(t+2))    (dt=2)
 *  14: C_P_0    = <|P(x)|^2>             (temporal Polyakov loop dr=0)
 *  15: C_P_1    = <P(x) P(x+e_i)>        (dr=1)
 *  16: C_P_2    = <P(x) P(x+2 e_i)>      (dr=2)
 */
#define N_OBS 17

static void cube_measure(const cube_t *C, double out[N_OBS], int do_force) {
    memset(out, 0, N_OBS * sizeof(double));
    int V = C->V, L = C->L;
    quat_t *grad_q = NULL;
    double *grad_o = NULL;
    if (do_force) {
        if (C->group == 0) grad_q = (quat_t *)calloc((size_t)(12 * V), sizeof(quat_t));
        else               grad_o = (double *)calloc((size_t)(12 * V), sizeof(double));
    }

    for (int x = 0; x < V; x++) {
        for (int mu = 0; mu < 4; mu++) {
            for (int nu = 0; nu < 4; nu++) {
                if (mu == nu) continue;
                int y = C->nb[8*x + 2*nu];
                if (C->group == 0) {
                    quat_t s_l = C->u_su2[4*x + nu];
                    quat_t f = q_mul(q_mul(cube_along_su2(C, x, 2*mu),
                                           C->u_su2[4 * C->nb[8*x + 2*mu] + nu]),
                                     q_conj(cube_along_su2(C, y, 2*mu)));
                    quat_t h = q_mul(q_mul(cube_along_su2(C, x, 2*mu + 1),
                                           C->u_su2[4 * C->nb[8*x + 2*mu + 1] + nu]),
                                     q_conj(cube_along_su2(C, y, 2*mu + 1)));
                    double p = 0.5 * (q_dot(s_l, f) + q_dot(s_l, h));
                    double r = q_dot(f, h);
                    out[(mu * nu == 0) ? 0 : 1] += p;
                    out[(mu == 0) ? 2 : ((nu == 0) ? 3 : 4)] += r;
                    if (do_force) {
                        /* Differentiate plaquette (mu<nu) and rectangle (all mu!=nu) */
                        int m2 = 2 * mu, n2 = 2 * nu;
                        if (mu < nu) {
                            int word[4] = { m2, n2, m2 + 1, n2 + 1 };
                            int id[4], rev[4], w = x;
                            quat_t pre[5], lk[4];
                            pre[0] = (quat_t){1, 0, 0, 0};
                            for (int j = 0; j < 4; j++) {
                                int k = word[j], z = C->nb[8*w + k];
                                id[j] = 4 * ((k & 1) ? z : w) + (k >> 1);
                                lk[j] = cube_along_su2(C, w, k);
                                rev[j] = k & 1;
                                pre[j + 1] = q_mul(pre[j], lk[j]);
                                w = z;
                            }
                            quat_t post = {1, 0, 0, 0};
                            int ti = (mu == 0) ? 0 : 1;
                            for (int i = 3; i >= 0; i--) {
                                quat_t q;
                                if (rev[i]) { post = q_mul(lk[i], post); q = q_mul(post, pre[i]); }
                                else { quat_t tq = q_mul(post, pre[i + 1]); q = (quat_t){-tq.a,-tq.b,-tq.c,-tq.d}; post = q_mul(lk[i], post); }
                                q.a = 0.0;
                                quat_t *g = &grad_q[3 * id[i] + ti];
                                g->b += q.b; g->c += q.c; g->d += q.d;
                            }
                        }
                        if (L > 2) {
                            int word[6] = { m2, n2, m2 + 1, m2 + 1, n2 + 1, m2 };
                            int id[6], rev[6], w = x;
                            quat_t pre[7], lk[6];
                            pre[0] = (quat_t){1, 0, 0, 0};
                            for (int j = 0; j < 6; j++) {
                                int k = word[j], z = C->nb[8*w + k];
                                id[j] = 4 * ((k & 1) ? z : w) + (k >> 1);
                                lk[j] = cube_along_su2(C, w, k);
                                rev[j] = k & 1;
                                pre[j + 1] = q_mul(pre[j], lk[j]);
                                w = z;
                            }
                            quat_t post = {1, 0, 0, 0};
                            for (int i = 5; i >= 0; i--) {
                                quat_t q;
                                if (rev[i]) { post = q_mul(lk[i], post); q = q_mul(post, pre[i]); }
                                else { quat_t tq = q_mul(post, pre[i + 1]); q = (quat_t){-tq.a,-tq.b,-tq.c,-tq.d}; post = q_mul(lk[i], post); }
                                q.a = 0.0;
                                quat_t *g = &grad_q[3 * id[i] + 2];
                                g->b += q.b; g->c += q.c; g->d += q.d;
                            }
                        }
                    }
                } else {
                    o2_t s_l = C->u_o2[4*x + nu];
                    o2_t f = o2_mul(o2_mul(cube_along_o2(C, x, 2*mu),
                                           C->u_o2[4 * C->nb[8*x + 2*mu] + nu]),
                                    o2_inv(cube_along_o2(C, y, 2*mu)));
                    o2_t h = o2_mul(o2_mul(cube_along_o2(C, x, 2*mu + 1),
                                           C->u_o2[4 * C->nb[8*x + 2*mu + 1] + nu]),
                                    o2_inv(cube_along_o2(C, y, 2*mu + 1)));
                    double pf = (s_l.sig == f.sig) ? cos(s_l.th - f.th) : 0.0;
                    double ph = (s_l.sig == h.sig) ? cos(s_l.th - h.th) : 0.0;
                    double r  = (f.sig == h.sig) ? cos(f.th - h.th) : 0.0;
                    out[(mu * nu == 0) ? 0 : 1] += 0.5 * (pf + ph);
                    out[(mu == 0) ? 2 : ((nu == 0) ? 3 : 4)] += r;
                    if (do_force) {
                        /* For O(2), d/d(th_e) cos(loop_th) on sig_loop == 0:
                           trace each oriented loop keeping parity sign of th_e */
                        int m2 = 2 * mu, n2 = 2 * nu;
                        if (mu < nu) {
                            int word[4] = { m2, n2, m2 + 1, n2 + 1 };
                            int id[4], rev[4], w = x;
                            o2_t lk[4], prod = {0, 0.0};
                            for (int j = 0; j < 4; j++) {
                                int k = word[j], z = C->nb[8*w + k];
                                id[j] = 4 * ((k & 1) ? z : w) + (k >> 1);
                                lk[j] = cube_along_o2(C, w, k);
                                rev[j] = k & 1;
                                prod = o2_mul(prod, lk[j]);
                                w = z;
                            }
                            if (prod.sig == 0) {
                                double s_sin = -sin(prod.th);
                                int suf_sig = 0;
                                int ti = (mu == 0) ? 0 : 1;
                                for (int i = 3; i >= 0; i--) {
                                    /* Derivative of prod.th w.r.t. u[id[i]].th:
                                       if rev[i]==0: lk[i].th = +th -> sign (-1)^suf_sig
                                       if rev[i]==1: lk[i]=inv(u): if u.sig==0 then -th, if u.sig==1 then +th! */
                                    int sgn_lk = (rev[i] && (lk[i].sig == 0)) ? -1 : 1;
                                    int sgn = (suf_sig ? -sgn_lk : sgn_lk);
                                    grad_o[3 * id[i] + ti] += (double)sgn * s_sin;
                                    suf_sig ^= lk[i].sig;
                                }
                            }
                        }
                        if (L > 2) {
                            int word[6] = { m2, n2, m2 + 1, m2 + 1, n2 + 1, m2 };
                            int id[6], rev[6], w = x;
                            o2_t lk[6], prod = {0, 0.0};
                            for (int j = 0; j < 6; j++) {
                                int k = word[j], z = C->nb[8*w + k];
                                id[j] = 4 * ((k & 1) ? z : w) + (k >> 1);
                                lk[j] = cube_along_o2(C, w, k);
                                rev[j] = k & 1;
                                prod = o2_mul(prod, lk[j]);
                                w = z;
                            }
                            if (prod.sig == 0) {
                                double s_sin = -sin(prod.th);
                                int suf_sig = 0;
                                for (int i = 5; i >= 0; i--) {
                                    int sgn_lk = (rev[i] && (lk[i].sig == 0)) ? -1 : 1;
                                    int sgn = (suf_sig ? -sgn_lk : sgn_lk);
                                    grad_o[3 * id[i] + 2] += (double)sgn * s_sin;
                                    suf_sig ^= lk[i].sig;
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    out[0] /= 6.0 * (double)V;
    out[1] /= 6.0 * (double)V;
    out[2] /= 3.0 * (double)V;
    out[3] /= 3.0 * (double)V;
    out[4] /= 6.0 * (double)V;

    if (do_force) {
        double inv4V = 1.0 / (4.0 * (double)V);
        if (C->group == 0) {
            for (int e = 0; e < 4 * V; e++) {
                int k = 5;
                for (int i = 0; i < 3; i++)
                    for (int j = i; j < 3; j++)
                        out[k++] += q_dot(grad_q[3*e + i], grad_q[3*e + j]) * inv4V;
            }
            free(grad_q);
        } else {
            for (int e = 0; e < 4 * V; e++) {
                int k = 5;
                for (int i = 0; i < 3; i++)
                    for (int j = i; j < 3; j++)
                        out[k++] += grad_o[3*e + i] * grad_o[3*e + j] * inv4V;
            }
            free(grad_o);
        }
    }

    /* Zero-momentum spatial-plaquette slice averages S(t) */
    int V3 = L * L * L;
    double *S_t = (double *)calloc((size_t)L, sizeof(double));
    double S_mean = 0.0;
    for (int t = 0; t < L; t++) {
        double st = 0.0;
        int base = t * V3;
        for (int sp = 0; sp < V3; sp++) {
            int s = base + sp;
            for (int mu = 1; mu < 4; mu++) {
                int smu = C->nb[8*s + 2*mu];
                for (int nu = mu + 1; nu < 4; nu++) {
                    int snu = C->nb[8*s + 2*nu];
                    if (C->group == 0) {
                        quat_t p = q_mul(q_mul(C->u_su2[4*s+mu], C->u_su2[4*smu+nu]),
                                         q_conj(q_mul(C->u_su2[4*s+nu], C->u_su2[4*snu+mu])));
                        st += p.a;
                    } else {
                        o2_t p = o2_mul(o2_mul(C->u_o2[4*s+mu], C->u_o2[4*smu+nu]),
                                        o2_inv(o2_mul(C->u_o2[4*s+nu], C->u_o2[4*snu+mu])));
                        if (p.sig == 0) st += cos(p.th);
                    }
                }
            }
        }
        S_t[t] = st / (3.0 * (double)V3);
        S_mean += S_t[t];
    }
    S_mean /= (double)L;
    for (int dt = 0; dt <= 2; dt++) {
        double cdt = 0.0;
        for (int t = 0; t < L; t++) {
            cdt += (S_t[t] - S_mean) * (S_t[(t + dt) % L] - S_mean);
        }
        out[11 + dt] = cdt / (double)L;
    }
    free(S_t);

    /* Temporal Polyakov loop P(x,y,z) = (1/2) Tr prod_{t=0}^{L-1} U_0(t,x,y,z) */
    double *P = (double *)malloc((size_t)V3 * sizeof(double));
    for (int sp = 0; sp < V3; sp++) {
        if (C->group == 0) {
            quat_t prod = {1, 0, 0, 0};
            for (int t = 0; t < L; t++) prod = q_mul(prod, C->u_su2[4*(t*V3 + sp) + 0]);
            P[sp] = prod.a;
        } else {
            o2_t prod = {0, 0.0};
            for (int t = 0; t < L; t++) prod = o2_mul(prod, C->u_o2[4*(t*V3 + sp) + 0]);
            P[sp] = (prod.sig == 0) ? cos(prod.th) : 0.0;
        }
    }
    double cp0 = 0.0, cp1 = 0.0, cp2 = 0.0;
    for (int x = 0; x < L; x++) {
        for (int y = 0; y < L; y++) {
            for (int z = 0; z < L; z++) {
                int sp = (x * L + y) * L + z;
                double p0 = P[sp];
                cp0 += p0 * p0;
                int sx1 = (((x + 1) % L) * L + y) * L + z;
                int sy1 = (x * L + ((y + 1) % L)) * L + z;
                int sz1 = (x * L + y) * L + ((z + 1) % L);
                cp1 += p0 * (P[sx1] + P[sy1] + P[sz1]) / 3.0;
                int sx2 = (((x + 2) % L) * L + y) * L + z;
                int sy2 = (x * L + ((y + 2) % L)) * L + z;
                int sz2 = (x * L + y) * L + ((z + 2) % L);
                cp2 += p0 * (P[sx2] + P[sy2] + P[sz2]) / 3.0;
            }
        }
    }
    out[14] = cp0 / (double)V3;
    out[15] = cp1 / (double)V3;
    out[16] = cp2 / (double)V3;
    free(P);
}

/*
 * Run ONE independent 16^4 -> 8^4 -> 4^4 chain measuring:
 *   row 0: bare fine L^4 (Step 0)
 *   for soft in {0 (hard), 1 (soft 18*b)}:
 *     for map_type in {0 (iso_sym27), 1 (rp_sym9_sym27), 2 (rp_sym9_str2)}:
 *       row = 1 + 6*soft + 2*map_type     : Step 1 (L/2)^4
 *       row = 1 + 6*soft + 2*map_type + 1 : Step 2 (L/4)^4
 * Total 13 rows x N_OBS (=17) doubles written to out_rows[13 * 17].
 */
void run_rp_blocking_chain(
    int group, int L, double b,
    int n_warm, int n_meas, int n_skip,
    int cold, uint64_t seed,
    double *out_rows
) {
    rng_t r_mc, r_pin;
    rng_seed(&r_mc, seed);
    rng_seed(&r_pin, seed ^ 0x72a6676766c4e574ULL);

    cube_t fine, c1, c2;
    cube_init(&fine, group, L);
    cube_init(&c1, group, L / 2);
    cube_init(&c2, group, L / 4);
    cube_init_state(&fine, &r_mc, cold);

    bmap_t maps[3];
    for (int m = 0; m < 3; m++) build_bmap(&maps[m], m);

    quat_t *e1_q = (group == 0) ? (quat_t *)malloc((size_t)(4 * c1.V) * sizeof(quat_t)) : NULL;
    quat_t *e2_q = (group == 0) ? (quat_t *)malloc((size_t)(4 * c2.V) * sizeof(quat_t)) : NULL;
    o2_t   *e1_o = (group == 2) ? (o2_t *)malloc((size_t)(4 * c1.V) * sizeof(o2_t)) : NULL;
    o2_t   *e2_o = (group == 2) ? (o2_t *)malloc((size_t)(4 * c2.V) * sizeof(o2_t)) : NULL;

    for (int w = 0; w < n_warm; w++) {
        cube_sweep(&fine, &r_mc, b, 0);
        cube_sweep(&fine, &r_mc, b, 1);
    }

    memset(out_rows, 0, (size_t)(13 * N_OBS) * sizeof(double));
    double obs[N_OBS];

    for (int k = 0; k < n_meas; k++) {
        for (int sk = 0; sk < n_skip; sk++) {
            cube_sweep(&fine, &r_mc, b, 0);
            cube_sweep(&fine, &r_mc, b, 1);
        }
        /* Row 0: fine lattice (include force so we verify bare (b_t,b_s)==(b,b)!) */
        cube_measure(&fine, obs, 1);
        for (int j = 0; j < N_OBS; j++) out_rows[0 * N_OBS + j] += obs[j];

        for (int soft = 0; soft <= 1; soft++) {
            if (soft) {
                double kappa = 18.0 * b;
                if (group == 0) {
                    for (int i = 0; i < 4 * c1.V; i++) e1_q[i] = q_tilt(&r_pin, kappa);
                    for (int i = 0; i < 4 * c2.V; i++) e2_q[i] = q_tilt(&r_pin, kappa);
                } else {
                    for (int i = 0; i < 4 * c1.V; i++) e1_o[i] = o2_tilt(&r_pin, kappa);
                    for (int i = 0; i < 4 * c2.V; i++) e2_o[i] = o2_tilt(&r_pin, kappa);
                }
            }
            for (int mt = 0; mt < 3; mt++) {
                int row1 = 1 + 6 * soft + 2 * mt;
                int row2 = row1 + 1;
                if (soft) {
                    cube_block(&c1, &fine, &maps[mt], e1_q, e1_o);
                    cube_block(&c2, &c1,   &maps[mt], e2_q, e2_o);
                } else {
                    cube_block(&c1, &fine, &maps[mt], NULL, NULL);
                    cube_block(&c2, &c1,   &maps[mt], NULL, NULL);
                }
                cube_measure(&c1, obs, 1);
                for (int j = 0; j < N_OBS; j++) out_rows[row1 * N_OBS + j] += obs[j];
                cube_measure(&c2, obs, 1);
                for (int j = 0; j < N_OBS; j++) out_rows[row2 * N_OBS + j] += obs[j];
            }
        }
    }

    double invM = 1.0 / (double)n_meas;
    for (int i = 0; i < 13 * N_OBS; i++) out_rows[i] *= invM;

    free(e1_q); free(e2_q); free(e1_o); free(e2_o);
    cube_free(&fine); cube_free(&c1); cube_free(&c2);
}
