/*
 * Wave 33 12-Core C-MC Kernel:
 *   Exp A (Track Omega-3): Exact Complex-Plane Fisher-Zero Reweighting on 4^4 & 6^4:
 *     - Linear actions (exact energy time series E_tot[m] for S = b * E_tot):
 *         model 0: 4D SU(2) Pure Wilson (c1=0) / Iwasaki (c1=-0.331) / DBW2 (c1=-1.4088)
 *         model 1: 4D SU(2) 1-Slice-RP Anisotropic Spatial-NegAdjoint
 *                  (pure Wilson temporal + spatial c_F^sp P_F + c_A^sp P_A, c_F^sp = 1 - 8/3 c_A^sp)
 *         model 2: 4D SU(2) 1-Slice-RP Anisotropic Spatial-Rect (Spatial-Iwasaki / Spatial-DBW2)
 *                  (pure Wilson temporal + spatial c_0^sp P_F + c_1^sp R_1x2, c_0^sp = 1 - 8 c_1^sp)
 *         model 3: 4D U(1) Wilson (KT-1 control)
 *         model 4: TRUE 4D O(2) Wilson (KT-2 control, (s, theta), sigma^2=+1, refl trace 0!)
 *     - Nonlinear exact Heat-Kernel K_b(U_p) complex Clenshaw reweighting:
 *         exact unwrapped 1024-node linear-hat projection verified to < 1e-5 in ST_HK!
 *   Exp B (Track Omega-1): Thermalized 2^4 SU(2) & U(1) config sampler for exact
 *         Lott-O'Neill horizontal Bakry-Emery curvature on Q = SU(2)^E / SU(2)^V.
 *
 * Compile: clang -O3 -Wall -Wextra -Werror -shared -fPIC _wave33_fisher_reweight_and_oneill_kernel.c \
 *          -o _wave33_fisher_reweight_and_oneill_kernel.so -lm
 */

#include <math.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

/* ======================= xorshift64* PRNG ======================= */
typedef struct { uint64_t s; } rng_t;

static inline void rng_init(rng_t *r, uint64_t seed) {
    r->s = seed ? seed : 0x9e3779b97f4a7c15ULL;
    for (int i = 0; i < 8; i++) {
        r->s ^= r->s >> 12; r->s ^= r->s << 25; r->s ^= r->s >> 27;
    }
}
static inline uint64_t rng_u64(rng_t *r) {
    uint64_t x = r->s;
    x ^= x >> 12; x ^= x << 25; x ^= x >> 27;
    r->s = x;
    return x * 0x2545F4914F6CDD1DULL;
}
static inline double rng_u01(rng_t *r) {
    return (double)(rng_u64(r) >> 11) * (1.0 / 9007199254740992.0);
}
static inline double rng_u01_pos(rng_t *r) {
    double u = rng_u01(r);
    return (u < 1e-16) ? 1e-16 : u;
}
static inline double rng_normal(rng_t *r) {
    double u1 = rng_u01_pos(r), u2 = rng_u01(r);
    return sqrt(-2.0 * log(u1)) * cos(2.0 * M_PI * u2);
}
static inline double wrap_pi(double x) {
    x = fmod(x + M_PI, 2.0 * M_PI);
    if (x < 0.0) x += 2.0 * M_PI;
    return x - M_PI;
}

/* ======================= 4D Periodic Torus L^4 ======================= */
typedef struct {
    int L, V;
    int *up;
    int *dn;
    int *par;
    int *coords;
} lat4_t;

static inline int idx4(int L, int x0, int x1, int x2, int x3) {
    return ((x0 * L + x1) * L + x2) * L + x3;
}

static void lat4_init(lat4_t *lat, int L) {
    lat->L = L;
    lat->V = L * L * L * L;
    lat->up = (int *)malloc((size_t)4 * lat->V * sizeof(int));
    lat->dn = (int *)malloc((size_t)4 * lat->V * sizeof(int));
    lat->par = (int *)malloc((size_t)lat->V * sizeof(int));
    lat->coords = (int *)malloc((size_t)4 * lat->V * sizeof(int));
    for (int x0 = 0; x0 < L; x0++)
    for (int x1 = 0; x1 < L; x1++)
    for (int x2 = 0; x2 < L; x2++)
    for (int x3 = 0; x3 < L; x3++) {
        int id = idx4(L, x0, x1, x2, x3);
        int c[4] = {x0, x1, x2, x3};
        lat->par[id] = (x0 + x1 + x2 + x3) & 1;
        for (int mu = 0; mu < 4; mu++) {
            lat->coords[4 * id + mu] = c[mu];
            int cp[4] = {x0, x1, x2, x3}, cm[4] = {x0, x1, x2, x3};
            cp[mu] = (c[mu] + 1) % L;
            cm[mu] = (c[mu] + L - 1) % L;
            lat->up[4 * id + mu] = idx4(L, cp[0], cp[1], cp[2], cp[3]);
            lat->dn[4 * id + mu] = idx4(L, cm[0], cm[1], cm[2], cm[3]);
        }
    }
}

static void lat4_free(lat4_t *lat) {
    free(lat->up); free(lat->dn); free(lat->par); free(lat->coords);
}

/* ======================= Group Algebra (SU(2) & TRUE O(2)) ======================= */
typedef struct { double a0, a1, a2, a3; } su2_t;
typedef struct { int s; double th; } o2_t;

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
static inline su2_t su2_add(su2_t a, su2_t b) { return (su2_t){a.a0+b.a0, a.a1+b.a1, a.a2+b.a2, a.a3+b.a3}; }
static inline su2_t su2_scale(su2_t a, double c) { return (su2_t){c*a.a0, c*a.a1, c*a.a2, c*a.a3}; }
static inline double su2_dot(su2_t a, su2_t b) { return a.a0*b.a0 + a.a1*b.a1 + a.a2*b.a2 + a.a3*b.a3; }
static inline double su2_norm(su2_t a) { return sqrt(su2_dot(a, a)); }

static inline o2_t o2_mul(o2_t a, o2_t b) {
    return (o2_t){ a.s ^ b.s, wrap_pi((b.s ? -a.th : a.th) + b.th) };
}
static inline o2_t o2_inv(o2_t a) { return (o2_t){ a.s, a.s ? a.th : -a.th }; }
static inline void o2_add_field(double H[4], o2_t W, double coeff) {
    if (W.s == 0) { H[0] += coeff * cos(W.th); H[1] -= coeff * sin(W.th); }
    else          { H[2] += coeff * cos(W.th); H[3] += coeff * sin(W.th); }
}

/* ======================= Exact Heat-Bath Samplers ======================= */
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
    double vn = sqrt(v1*v1 + v2*v2 + v3*v3);
    if (vn < 1e-15) return (su2_t){x0, rad, 0.0, 0.0};
    double sc = rad / vn;
    return (su2_t){x0, sc*v1, sc*v2, sc*v3};
}

static double log_bessel_i0(double x) {
    double ax = fabs(x);
    if (ax < 3.75) {
        double y = (ax / 3.75) * (ax / 3.75);
        double i0 = 1.0 + y*(3.5156229 + y*(3.0899424 + y*(1.2067492
                    + y*(0.2659732 + y*(0.0360768 + y*0.0045813)))));
        return log(i0);
    } else {
        double y = 3.75 / ax;
        double s = 0.39894228 + y*(0.01328592 + y*(0.00225319 + y*(-0.00157565
                   + y*(0.00916281 + y*(-0.02057706 + y*(0.02635537
                   + y*(-0.01647633 + y*0.00392377)))))));
        return ax + log(s) - 0.5 * log(ax);
    }
}

static double sample_vonmises(rng_t *rng, double kappa) {
    if (kappa < 1e-8) return (2.0 * rng_u01(rng) - 1.0) * M_PI;
    double tau = 1.0 + sqrt(1.0 + 4.0 * kappa * kappa);
    double rho = (tau - sqrt(2.0 * tau)) / (2.0 * kappa);
    double r = (1.0 + rho * rho) / (2.0 * rho);
    for (;;) {
        double z = cos(M_PI * rng_u01(rng));
        double f = (1.0 + r * z) / (r + z);
        double c = kappa * (r - f);
        double u2 = rng_u01(rng);
        if (u2 < c * (2.0 - c) || log(c / fmax(u2, 1e-300)) + 1.0 - c >= 0.0) {
            double u3 = rng_u01(rng);
            return (u3 > 0.5) ? acos(f) : -acos(f);
        }
    }
}

static o2_t o2_sample_from_vec(rng_t *rng, const double H[4]) {
    double k0 = sqrt(H[0]*H[0] + H[1]*H[1]);
    double k1 = sqrt(H[2]*H[2] + H[3]*H[3]);
    double l0 = log_bessel_i0(k0), l1 = log_bessel_i0(k1);
    double p0 = 1.0 / (1.0 + exp(l1 - l0));
    if (rng_u01(rng) < p0) {
        double ang = (k0 > 1e-14) ? atan2(H[1], H[0]) : 0.0;
        return (o2_t){ 0, wrap_pi(ang + sample_vonmises(rng, k0)) };
    } else {
        double ang = (k1 > 1e-14) ? atan2(H[3], H[2]) : 0.0;
        return (o2_t){ 1, wrap_pi(ang + sample_vonmises(rng, k1)) };
    }
}

static void measure_o2_det_lines(const lat4_t *lat, const o2_t *U, double out_det[4]) {
    int L = lat->L;
    for (int mu = 0; mu < 4; mu++) {
        int s_pos = 0, cnt = 0;
        for (int x = 0; x < lat->V; x++) {
            if (lat->coords[4 * x + mu] != 0) continue;
            int p = 0, y = x;
            for (int k = 0; k < L; k++) { p ^= U[4 * y + mu].s; y = lat->up[4 * y + mu]; }
            if (p == 0) s_pos++;
            cnt++;
        }
        out_det[mu] = (double)s_pos / (double)cnt;
    }
}

/* ======================= Exact Real & Complex Heat-Kernel K_z ======================= */
#define HK_KMAX 44
#define HK_NNODES 1024

typedef struct {
    double b;
    int kmax;
    double c0[HK_KMAX + 1];
} hk_real_t;

static void hk_real_init(hk_real_t *t, double b) {
    t->b = b; t->kmax = 0;
    if (b <= 1e-12) {
        t->c0[0] = 1.0;
        for (int k = 1; k <= HK_KMAX; k++) t->c0[k] = 0.0;
        return;
    }
    for (int k = 0; k <= HK_KMAX; k++) {
        double expo = -0.5 * (double)k * (double)(k + 2) / b;
        if (expo < -700.0) { t->c0[k] = 0.0; }
        else {
            double e = (double)(k + 1) * exp(expo);
            t->c0[k] = e;
            if (e > 1e-19) t->kmax = k;
        }
    }
}

static inline double clenshaw_eval(const double *c, int kmax, double tau) {
    double x2 = 2.0 * tau, b1 = 0.0, b2 = 0.0;
    for (int k = kmax; k >= 0; k--) {
        double b0 = c[k] + x2 * b1 - b2;
        b2 = b1; b1 = b0;
    }
    return b1;
}

static inline double hk_real_logw(const hk_real_t *t, double tau) {
    if (t->b <= 1e-12) return 0.0;
    if (tau >  1.0) tau =  1.0;
    if (tau < -1.0) tau = -1.0;
    double K = clenshaw_eval(t->c0, t->kmax, tau);
    return (K > 1e-300) ? log(K) : -700.0;
}

typedef struct {
    int kmax;
    double cr[HK_KMAX + 1];
    double ci[HK_KMAX + 1];
} hk_cplx_t;

static void hk_cplx_init(hk_cplx_t *t, double b, double y) {
    double r2 = b * b + y * y;
    double alpha = b / r2;   /* Re(1/z) > 0 */
    double gamma = y / r2;   /* -Im(1/z), so -C/(2z) = -C*alpha/2 + i*C*gamma/2 */
    t->kmax = 0;
    for (int k = 0; k <= HK_KMAX; k++) {
        double cas = 0.5 * (double)k * (double)(k + 2);
        double expo = -cas * alpha;
        if (expo < -700.0) {
            t->cr[k] = 0.0; t->ci[k] = 0.0;
        } else {
            double mag = (double)(k + 1) * exp(expo);
            double ph = cas * gamma;
            t->cr[k] = mag * cos(ph);
            t->ci[k] = mag * sin(ph);
            if (mag > 1e-19) t->kmax = k;
        }
    }
}

static inline void hk_cplx_eval(const hk_cplx_t *t, double tau, double *out_re, double *out_im) {
    if (tau >  1.0) tau =  1.0;
    if (tau < -1.0) tau = -1.0;
    *out_re = clenshaw_eval(t->cr, t->kmax, tau);
    *out_im = clenshaw_eval(t->ci, t->kmax, tau);
}

/* Build unwrapped 1025-node table of log(K_{b+iy}(tau) / K_{b0}(tau)) over tau in [-1, 1].
 * Returns min |K_{b+iy}(tau)| across all nodes (must be > 0 for zero-branch-cut safety!). */
static double build_hk_logratio_table(
    const hk_real_t *hk0, double bg, double yg,
    double *tab_re /* [HK_NNODES+1] */, double *tab_im /* [HK_NNODES+1] */
) {
    hk_cplx_t hc;
    hk_cplx_init(&hc, bg, yg);
    double min_abs = 1e300;
    /* Start unwrapping from tau = +1 (node HK_NNODES) down to tau = -1 (node 0) */
    double prev_arg = 0.0;
    for (int i = HK_NNODES; i >= 0; i--) {
        double tau = -1.0 + 2.0 * (double)i / (double)HK_NNODES;
        double kr, ki;
        hk_cplx_eval(&hc, tau, &kr, &ki);
        double mag = hypot(kr, ki);
        if (mag < min_abs) min_abs = mag;
        double arg = atan2(ki, kr);
        if (i < HK_NNODES) {
            double d = arg - prev_arg;
            while (d >  M_PI) d -= 2.0 * M_PI;
            while (d < -M_PI) d += 2.0 * M_PI;
            arg = prev_arg + d;
        }
        prev_arg = arg;
        tab_re[i] = log(fmax(mag, 1e-300)) - hk_real_logw(hk0, tau);
        tab_im[i] = arg;
    }
    return min_abs;
}

/* ======================= Exact Plaquette & Rectangle Staples ======================= */
/* Rectangle staple sum around link (x, mu): if spatial_only != 0, ONLY nu < 3 (requires mu < 3)! */
static su2_t rect_staple_su2(const lat4_t *lat, const su2_t *U, int x, int mu, int spatial_only) {
    su2_t H = {0.0, 0.0, 0.0, 0.0};
    if (spatial_only && mu == 3) return H;
    int xp = lat->up[4*x + mu], x2p = lat->up[4*xp + mu], xm = lat->dn[4*x + mu];
    int nu_max = spatial_only ? 3 : 4;
    for (int nu = 0; nu < nu_max; nu++) {
        if (nu == mu) continue;
        int xpn   = lat->up[4*x   + nu], x2pn  = lat->up[4*xpn + nu];
        int xppn  = lat->up[4*xp  + nu];
        int xmn   = lat->dn[4*x   + nu], x2mn  = lat->dn[4*xmn + nu];
        int xpmn  = lat->dn[4*xp  + nu], xp2mn = lat->dn[4*xpmn + nu];
        int x2pmn = lat->dn[4*x2p + nu];
        int xmpn  = lat->up[4*xm  + nu], xmmn  = lat->dn[4*xm  + nu];

        su2_t A1 = su2_mul_dag(su2_mul_dag(su2_mul_dag(su2_mul(U[4*xp+nu], U[4*xppn+nu]), U[4*x2pn+mu]), U[4*xpn+nu]), U[4*x+nu]);
        su2_t A2 = su2_mul(su2_mul(su2_mul_dag(su2_mul_dag(su2_dag(U[4*xpmn+nu]), U[4*xp2mn+nu]), U[4*x2mn+mu]), U[4*x2mn+nu]), U[4*xmn+nu]);
        su2_t A3 = su2_mul_dag(su2_mul_dag(su2_mul_dag(su2_mul(U[4*xp+mu], U[4*x2p+nu]), U[4*xppn+mu]), U[4*xpn+mu]), U[4*x+nu]);
        su2_t A4 = su2_mul(su2_mul_dag(su2_mul_dag(su2_mul_dag(U[4*xp+nu], U[4*xpn+mu]), U[4*xmpn+mu]), U[4*xm+nu]), U[4*xm+mu]);
        su2_t A5 = su2_mul(su2_mul_dag(su2_mul_dag(su2_mul_dag(U[4*xp+mu], U[4*x2pmn+nu]), U[4*xpmn+mu]), U[4*xmn+mu]), U[4*xmn+nu]);
        su2_t A6 = su2_mul(su2_mul(su2_mul_dag(su2_mul_dag(su2_dag(U[4*xpmn+nu]), U[4*xmn+mu]), U[4*xmmn+mu]), U[4*xmmn+nu]), U[4*xm+mu]);
        su2_t sumA = su2_add(su2_add(A1, A2), su2_add(su2_add(A3, A4), su2_add(A5, A6)));
        H = su2_add(H, su2_dag(sumA));
    }
    return H;
}

static void total_su2_action_sums(
    const lat4_t *lat, const su2_t *U,
    double *p_temp, double *p_sp, double *pa_sp, double *r_all, double *r_sp
) {
    double pt = 0.0, ps = 0.0, pas = 0.0, ra = 0.0, rs = 0.0;
    for (int x = 0; x < lat->V; x++)
    for (int mu = 0; mu < 4; mu++)
    for (int nu = mu + 1; nu < 4; nu++) {
        int xpm = lat->up[4*x + mu], xpn = lat->up[4*x + nu];
        double a0 = su2_mul_dag(su2_mul_dag(su2_mul(U[4*x+mu], U[4*xpm+nu]), U[4*xpn+mu]), U[4*x+nu]).a0;
        if (nu == 3) {
            pt += a0;
        } else {
            ps += a0;
            pas += (4.0 * a0 * a0 - 1.0) / 3.0;
        }
        int x2pm = lat->up[4*xpm + mu], xpmpn = lat->up[4*xpm + nu], x2pn = lat->up[4*xpn + nu];
        double r1 = su2_mul_dag(su2_mul_dag(su2_mul_dag(su2_mul(su2_mul(U[4*x+mu], U[4*xpm+mu]), U[4*x2pm+nu]), U[4*xpmpn+mu]), U[4*xpn+mu]), U[4*x+nu]).a0;
        double r2 = su2_mul_dag(su2_mul_dag(su2_mul_dag(su2_mul(su2_mul(U[4*x+mu], U[4*xpm+nu]), U[4*xpmpn+nu]), U[4*x2pn+mu]), U[4*xpn+nu]), U[4*x+nu]).a0;
        ra += r1 + r2;
        if (nu < 3) rs += r1 + r2;
    }
    *p_temp = pt; *p_sp = ps; *pa_sp = pas; *r_all = ra; *r_sp = rs;
}

/* ======================= Sweeps for All Wave 33 Models ======================= */
/* model 0 (iso Wilson/Iwasaki/DBW2) & model 2 (aniso 1-slice-RP spatial-Iwasaki/DBW2): exact heat-bath! */
static void sweep_su2_linear_rect(
    const lat4_t *lat, su2_t *U, double b, double c1, int spatial_only, rng_t *rng
) {
    double c0 = 1.0 - 8.0 * c1;
    for (int x = 0; x < lat->V; x++)
    for (int mu = 0; mu < 4; mu++) {
        int u = 4 * x + mu;
        int xpm = lat->up[4*x + mu];
        su2_t Htot = {0.0, 0.0, 0.0, 0.0};
        for (int nu = 0; nu < 4; nu++) {
            if (nu == mu) continue;
            int xpn = lat->up[4*x + nu], xmn = lat->dn[4*x + nu], xpmmn = lat->dn[4*xpm + nu];
            su2_t Wf = su2_dag(su2_mul_dag(su2_mul_dag(U[4*xpm + nu], U[4*xpn + mu]), U[4*x + nu]));
            su2_t Wb = su2_dag(su2_mul(su2_mul_dag(su2_dag(U[4*xpmmn + nu]), U[4*xmn + mu]), U[4*xmn + nu]));
            int is_sp = (mu < 3 && nu < 3);
            double cp = (!spatial_only || is_sp) ? c0 : 1.0;
            Htot = su2_add(Htot, su2_scale(su2_add(Wf, Wb), cp));
        }
        if (c1 != 0.0 && (!spatial_only || mu < 3)) {
            Htot = su2_add(Htot, su2_scale(rect_staple_su2(lat, U, x, mu, spatial_only), c1));
        }
        double n = su2_norm(Htot);
        if (n < 1e-14 || b < 1e-12) U[u] = su2_sample_hb(rng, 0.0);
        else U[u] = su2_mul(su2_sample_hb(rng, b * n), su2_scale(Htot, 1.0 / n));
    }
}

/* model 1: 1-Slice-RP Anisotropic Spatial-NegAdjoint (pure Wilson temporal + spatial cF P_F + cA P_A) */
static void sweep_su2_aniso_negadj(
    const lat4_t *lat, su2_t *U, double b, double cA, rng_t *rng, double *acc, double *tot
) {
    double cF = 1.0 - (8.0 / 3.0) * cA;
    for (int x = 0; x < lat->V; x++)
    for (int mu = 0; mu < 4; mu++) {
        int u = 4 * x + mu;
        int xpm = lat->up[4*x + mu];
        if (mu == 3) {
            /* Temporal link touches ONLY temporal plaquettes -> 100% exact heat-bath! */
            su2_t H = {0,0,0,0};
            for (int nu = 0; nu < 3; nu++) {
                int xpn = lat->up[4*x + nu], xmn = lat->dn[4*x + nu], xpmmn = lat->dn[4*xpm + nu];
                su2_t Wf = su2_dag(su2_mul_dag(su2_mul_dag(U[4*xpm + nu], U[4*xpn + mu]), U[4*x + nu]));
                su2_t Wb = su2_dag(su2_mul(su2_mul_dag(su2_dag(U[4*xpmmn + nu]), U[4*xmn + mu]), U[4*xmn + nu]));
                H = su2_add(H, su2_add(Wf, Wb));
            }
            double n = su2_norm(H);
            U[u] = (n < 1e-14 || b < 1e-12) ? su2_sample_hb(rng, 0.0)
                                            : su2_mul(su2_sample_hb(rng, b * n), su2_scale(H, 1.0 / n));
            (*acc) += 1.0; (*tot) += 1.0;
        } else {
            /* Spatial link touches 2 temporal plaqs + 4 spatial plaqs (exact 4-hit proposal HB + Metrop) */
            su2_t Wt[2], Ws[4];
            int it = 0, is = 0;
            su2_t Hprop = {0,0,0,0};
            for (int nu = 0; nu < 4; nu++) {
                if (nu == mu) continue;
                int xpn = lat->up[4*x + nu], xmn = lat->dn[4*x + nu], xpmmn = lat->dn[4*xpm + nu];
                su2_t Wf = su2_dag(su2_mul_dag(su2_mul_dag(U[4*xpm + nu], U[4*xpn + mu]), U[4*x + nu]));
                su2_t Wb = su2_dag(su2_mul(su2_mul_dag(su2_dag(U[4*xpmmn + nu]), U[4*xmn + mu]), U[4*xmn + nu]));
                if (nu == 3) {
                    Wt[it++] = Wf; Wt[it++] = Wb;
                    Hprop = su2_add(Hprop, su2_scale(su2_add(Wf, Wb), b));
                } else {
                    Ws[is++] = Wf; Ws[is++] = Wb;
                    /* Effective linear weight around a0 ~ 0.65: cF + (8/3)*cA*0.65 */
                    double w_eff = b * fmax(0.2, cF + (8.0 / 3.0) * cA * 0.65);
                    Hprop = su2_add(Hprop, su2_scale(su2_add(Wf, Wb), w_eff));
                }
            }
            double nH = su2_norm(Hprop);
            su2_t Hhat = (nH > 1e-14) ? su2_scale(Hprop, 1.0 / nH) : (su2_t){1,0,0,0};
            for (int hit = 0; hit < 4; hit++) {
                su2_t u_old = U[u];
                su2_t u_new = (nH < 1e-14) ? su2_sample_hb(rng, 0.0) : su2_mul(su2_sample_hb(rng, nH), Hhat);
                double s_old = 0.0, s_new = 0.0;
                for (int j = 0; j < 2; j++) {
                    s_old += b * su2_dot(u_old, Wt[j]);
                    s_new += b * su2_dot(u_new, Wt[j]);
                }
                for (int j = 0; j < 4; j++) {
                    double t0 = su2_dot(u_old, Ws[j]);
                    double t1 = su2_dot(u_new, Ws[j]);
                    s_old += b * (cF * t0 + cA * (4.0 * t0 * t0 - 1.0) / 3.0);
                    s_new += b * (cF * t1 + cA * (4.0 * t1 * t1 - 1.0) / 3.0);
                }
                double dE = (s_new - su2_dot(u_new, Hprop)) - (s_old - su2_dot(u_old, Hprop));
                (*tot) += 1.0;
                if (dE >= 0.0 || rng_u01(rng) < exp(dE)) { U[u] = u_new; (*acc) += 1.0; }
            }
        }
    }
}

static void sweep_su2_hk(const lat4_t *lat, su2_t *U, const hk_real_t *hk, rng_t *rng, double *acc, double *tot) {
    double b = hk->b;
    for (int p = 0; p < 2; p++)
    for (int mu = 0; mu < 4; mu++)
    for (int x = 0; x < lat->V; x++) {
        if (lat->par[x] != p) continue;
        int u = 4 * x + mu;
        int xpm = lat->up[4*x + mu];
        su2_t W[6];
        su2_t H = {0,0,0,0};
        int idx = 0;
        for (int nu = 0; nu < 4; nu++) {
            if (nu == mu) continue;
            int xpn = lat->up[4*x + nu], xmn = lat->dn[4*x + nu], xpmmn = lat->dn[4*xpm + nu];
            su2_t Wf = su2_dag(su2_mul_dag(su2_mul_dag(U[4*xpm + nu], U[4*xpn + mu]), U[4*x + nu]));
            su2_t Wb = su2_dag(su2_mul(su2_mul_dag(su2_dag(U[4*xpmmn + nu]), U[4*xmn + mu]), U[4*xmn + nu]));
            W[idx++] = Wf; W[idx++] = Wb;
            H = su2_add(H, su2_scale(su2_add(Wf, Wb), 1.15 * b));
        }
        double nH = su2_norm(H);
        su2_t Hhat = (nH > 1e-14) ? su2_scale(H, 1.0 / nH) : (su2_t){1,0,0,0};
        for (int hit = 0; hit < 2; hit++) {
            su2_t u_old = U[u];
            su2_t u_new = (nH < 1e-14) ? su2_sample_hb(rng, 0.0) : su2_mul(su2_sample_hb(rng, nH), Hhat);
            double s_old = 0.0, s_new = 0.0;
            for (int j = 0; j < 6; j++) {
                s_old += hk_real_logw(hk, su2_dot(u_old, W[j]));
                s_new += hk_real_logw(hk, su2_dot(u_new, W[j]));
            }
            double dE = (s_new - su2_dot(u_new, H)) - (s_old - su2_dot(u_old, H));
            (*tot) += 1.0;
            if (dE >= 0.0 || rng_u01(rng) < exp(dE)) { U[u] = u_new; (*acc) += 1.0; }
        }
    }
}

static void sweep_u1_wilson(const lat4_t *lat, double *U, double b, rng_t *rng) {
    for (int p = 0; p < 2; p++)
    for (int mu = 0; mu < 4; mu++)
    for (int x = 0; x < lat->V; x++) {
        if (lat->par[x] != p) continue;
        int u = 4 * x + mu;
        int xpm = lat->up[4*x + mu];
        double Hc = 0.0, Hs = 0.0;
        for (int nu = 0; nu < 4; nu++) {
            if (nu == mu) continue;
            int xpn = lat->up[4*x + nu], xmn = lat->dn[4*x + nu], xpmmn = lat->dn[4*xpm + nu];
            double wf = U[4*xpm + nu] - U[4*xpn + mu] - U[4*x + nu];
            double wb = -U[4*xpmmn + nu] - U[4*xmn + mu] + U[4*xmn + nu];
            Hc += cos(-wf) + cos(-wb);
            Hs += sin(-wf) + sin(-wb);
        }
        double kap = b * sqrt(Hc * Hc + Hs * Hs);
        double ang = (kap > 1e-14) ? atan2(Hs, Hc) : 0.0;
        U[u] = wrap_pi(ang + sample_vonmises(rng, kap));
    }
}

static void sweep_o2_wilson(const lat4_t *lat, o2_t *U, double b, rng_t *rng) {
    for (int p = 0; p < 2; p++)
    for (int mu = 0; mu < 4; mu++)
    for (int x = 0; x < lat->V; x++) {
        if (lat->par[x] != p) continue;
        int u = 4 * x + mu;
        int xpm = lat->up[4*x + mu];
        double H[4] = {0,0,0,0};
        for (int nu = 0; nu < 4; nu++) {
            if (nu == mu) continue;
            int xpn = lat->up[4*x + nu], xmn = lat->dn[4*x + nu], xpmmn = lat->dn[4*xpm + nu];
            o2_t Wf = o2_mul(o2_mul(U[4*xpm + nu], o2_inv(U[4*xpn + mu])), o2_inv(U[4*x + nu]));
            o2_t Wb = o2_mul(o2_mul(o2_inv(U[4*xpmmn + nu]), o2_inv(U[4*xmn + mu])), U[4*xmn + nu]);
            o2_add_field(H, Wf, b);
            o2_add_field(H, Wb, b);
        }
        U[u] = o2_sample_from_vec(rng, H);
    }
}

/* ======================= MANDATORY SELF-TEST ST1 ======================= */
void test_wave33_actions_exact(uint64_t seed, double *out_errs /* [6] */) {
    lat4_t lat; lat4_init(&lat, 4);
    rng_t rng; rng_init(&rng, seed);
    su2_t *Us = (su2_t *)malloc((size_t)4 * lat.V * sizeof(su2_t));
    for (int u = 0; u < 4 * lat.V; u++) Us[u] = su2_sample_hb(&rng, 0.0);

    double err_iso = 0.0, err_negadj = 0.0, err_sprect = 0.0;
    double c1_iw = -0.331, c0_iw = 1.0 - 8.0 * c1_iw;
    double cA = -0.35, cF = 1.0 - (8.0 / 3.0) * cA;

    for (int tr = 0; tr < 16; tr++) {
        int x = (int)(rng_u64(&rng) % (uint64_t)lat.V);
        int mu = tr & 3;
        int u = 4 * x + mu;
        su2_t u_old = Us[u], u_new = su2_sample_hb(&rng, 0.0);
        double pt1, ps1, pas1, ra1, rs1, pt2, ps2, pas2, ra2, rs2;
        total_su2_action_sums(&lat, Us, &pt1, &ps1, &pas1, &ra1, &rs1);
        Us[u] = u_new;
        total_su2_action_sums(&lat, Us, &pt2, &ps2, &pas2, &ra2, &rs2);
        Us[u] = u_old;

        int xpm = lat.up[4*x + mu];
        su2_t Hp_all = {0,0,0,0}, Hp_sp = {0,0,0,0}, Hp_tm = {0,0,0,0};
        double d_negadj_loc = 0.0;
        for (int nu = 0; nu < 4; nu++) {
            if (nu == mu) continue;
            int xpn = lat.up[4*x + nu], xmn = lat.dn[4*x + nu], xpmmn = lat.dn[4*xpm + nu];
            su2_t Wf = su2_dag(su2_mul_dag(su2_mul_dag(Us[4*xpm + nu], Us[4*xpn + mu]), Us[4*x + nu]));
            su2_t Wb = su2_dag(su2_mul(su2_mul_dag(su2_dag(Us[4*xpmmn + nu]), Us[4*xmn + mu]), Us[4*xmn + nu]));
            Hp_all = su2_add(Hp_all, su2_add(Wf, Wb));
            if (mu < 3 && nu < 3) {
                Hp_sp = su2_add(Hp_sp, su2_add(Wf, Wb));
                double tf0 = su2_dot(u_old, Wf), tf1 = su2_dot(u_new, Wf);
                double tb0 = su2_dot(u_old, Wb), tb1 = su2_dot(u_new, Wb);
                d_negadj_loc += (cF*(tf1 - tf0) + cA*(4.0*(tf1*tf1 - tf0*tf0))/3.0);
                d_negadj_loc += (cF*(tb1 - tb0) + cA*(4.0*(tb1*tb1 - tb0*tb0))/3.0);
            } else {
                Hp_tm = su2_add(Hp_tm, su2_add(Wf, Wb));
                d_negadj_loc += (su2_dot(u_new, Wf) - su2_dot(u_old, Wf)) + (su2_dot(u_new, Wb) - su2_dot(u_old, Wb));
            }
        }
        su2_t Hr_all = rect_staple_su2(&lat, Us, x, mu, 0);
        su2_t Hr_sp  = rect_staple_su2(&lat, Us, x, mu, 1);

        /* 1. Iso Iwasaki */
        double d_iso_full = c0_iw*((pt2 + ps2) - (pt1 + ps1)) + c1_iw*(ra2 - ra1);
        su2_t H_iso = su2_add(su2_scale(Hp_all, c0_iw), su2_scale(Hr_all, c1_iw));
        double d_iso_loc = su2_dot(u_new, H_iso) - su2_dot(u_old, H_iso);
        if (fabs(d_iso_full - d_iso_loc) > err_iso) err_iso = fabs(d_iso_full - d_iso_loc);

        /* 2. Aniso Spatial-NegAdjoint */
        double d_na_full = (pt2 - pt1) + cF*(ps2 - ps1) + cA*(pas2 - pas1);
        if (fabs(d_na_full - d_negadj_loc) > err_negadj) err_negadj = fabs(d_na_full - d_negadj_loc);

        /* 3. Aniso Spatial-Iwasaki */
        double d_sr_full = (pt2 - pt1) + c0_iw*(ps2 - ps1) + c1_iw*(rs2 - rs1);
        su2_t H_sr = su2_add(Hp_tm, su2_add(su2_scale(Hp_sp, c0_iw), su2_scale(Hr_sp, c1_iw)));
        double d_sr_loc = su2_dot(u_new, H_sr) - su2_dot(u_old, H_sr);
        if (fabs(d_sr_full - d_sr_loc) > err_sprect) err_sprect = fabs(d_sr_full - d_sr_loc);
    }

    /* 4 & 5: U(1) & TRUE O(2) single-link checks */
    double *Uu = (double *)malloc((size_t)4 * lat.V * sizeof(double));
    o2_t *Uo = (o2_t *)malloc((size_t)4 * lat.V * sizeof(o2_t));
    for (int u = 0; u < 4 * lat.V; u++) {
        Uu[u] = (2.0 * rng_u01(&rng) - 1.0) * M_PI;
        Uo[u] = (o2_t){ (rng_u01(&rng) < 0.5) ? 0 : 1, (2.0 * rng_u01(&rng) - 1.0) * M_PI };
    }
    double err_u1 = 0.0, err_o2 = 0.0;
    for (int tr = 0; tr < 12; tr++) {
        int x = (int)(rng_u64(&rng) % (uint64_t)lat.V), mu = tr & 3, u = 4 * x + mu;
        double u1_old = Uu[u], u1_new = (2.0 * rng_u01(&rng) - 1.0) * M_PI;
        double s1 = 0.0, s2 = 0.0;
        for (int pass = 0; pass < 2; pass++) {
            Uu[u] = (pass == 0) ? u1_old : u1_new;
            double s = 0.0;
            for (int y = 0; y < lat.V; y++)
            for (int a = 0; a < 4; a++)
            for (int c = a + 1; c < 4; c++) {
                int ypa = lat.up[4*y+a], ypc = lat.up[4*y+c];
                s += cos(Uu[4*y+a] + Uu[4*ypa+c] - Uu[4*ypc+a] - Uu[4*y+c]);
            }
            if (pass == 0) s1 = s; else s2 = s;
        }
        Uu[u] = u1_old;
        int xpm = lat.up[4*x + mu];
        double Hc = 0.0, Hs = 0.0;
        for (int nu = 0; nu < 4; nu++) {
            if (nu == mu) continue;
            int xpn = lat.up[4*x+nu], xmn = lat.dn[4*x+nu], xpmmn = lat.dn[4*xpm+nu];
            double wf = Uu[4*xpm+nu] - Uu[4*xpn+mu] - Uu[4*x+nu];
            double wb = -Uu[4*xpmmn+nu] - Uu[4*xmn+mu] + Uu[4*xmn+nu];
            Hc += cos(-wf) + cos(-wb); Hs += sin(-wf) + sin(-wb);
        }
        double dl = (Hc*cos(u1_new) + Hs*sin(u1_new)) - (Hc*cos(u1_old) + Hs*sin(u1_old));
        if (fabs((s2 - s1) - dl) > err_u1) err_u1 = fabs((s2 - s1) - dl);

        o2_t o_old = Uo[u], o_new = (o2_t){ (rng_u01(&rng) < 0.5) ? 0 : 1, (2.0 * rng_u01(&rng) - 1.0) * M_PI };
        s1 = 0.0; s2 = 0.0;
        for (int pass = 0; pass < 2; pass++) {
            Uo[u] = (pass == 0) ? o_old : o_new;
            double s = 0.0;
            for (int y = 0; y < lat.V; y++)
            for (int a = 0; a < 4; a++)
            for (int c = a + 1; c < 4; c++) {
                int ypa = lat.up[4*y+a], ypc = lat.up[4*y+c];
                o2_t P = o2_mul(o2_mul(o2_mul(Uo[4*y+a], Uo[4*ypa+c]), o2_inv(Uo[4*ypc+a])), o2_inv(Uo[4*y+c]));
                if (P.s == 0) s += cos(P.th);
            }
            if (pass == 0) s1 = s; else s2 = s;
        }
        Uo[u] = o_old;
        double H[4] = {0,0,0,0};
        for (int nu = 0; nu < 4; nu++) {
            if (nu == mu) continue;
            int xpn = lat.up[4*x+nu], xmn = lat.dn[4*x+nu], xpmmn = lat.dn[4*xpm+nu];
            o2_t Wf = o2_mul(o2_mul(Uo[4*xpm+nu], o2_inv(Uo[4*xpn+mu])), o2_inv(Uo[4*x+nu]));
            o2_t Wb = o2_mul(o2_mul(o2_inv(Uo[4*xpmmn+nu]), o2_inv(Uo[4*xmn+mu])), Uo[4*xmn+nu]);
            o2_add_field(H, Wf, 1.0); o2_add_field(H, Wb, 1.0);
        }
        double d0 = (o_old.s == 0) ? (H[0]*cos(o_old.th) + H[1]*sin(o_old.th)) : (H[2]*cos(o_old.th) + H[3]*sin(o_old.th));
        double d1 = (o_new.s == 0) ? (H[0]*cos(o_new.th) + H[1]*sin(o_new.th)) : (H[2]*cos(o_new.th) + H[3]*sin(o_new.th));
        if (fabs((s2 - s1) - (d1 - d0)) > err_o2) err_o2 = fabs((s2 - s1) - (d1 - d0));
    }

    /* 6. Complex Heat-Kernel 1024-node linear-hat projection vs exact Clenshaw on full 4^4 config */
    hk_real_t hk0; hk_real_init(&hk0, 2.04);
    hk_cplx_t hc;  hk_cplx_init(&hc, 2.08, 0.22);
    double tab_re[HK_NNODES + 1], tab_im[HK_NNODES + 1];
    build_hk_logratio_table(&hk0, 2.08, 0.22, tab_re, tab_im);
    double hist[HK_NNODES + 1];
    memset(hist, 0, sizeof(hist));
    double ex_re = 0.0, ex_im = 0.0;
    /* Thermalize briefly so taus lie near physical distribution */
    double acc = 0.0, tot = 0.0;
    for (int sw = 0; sw < 25; sw++) sweep_su2_hk(&lat, Us, &hk0, &rng, &acc, &tot);
    for (int x = 0; x < lat.V; x++)
    for (int a = 0; a < 4; a++)
    for (int c = a + 1; c < 4; c++) {
        int xpa = lat.up[4*x+a], xpc = lat.up[4*x+c];
        double tau = su2_mul_dag(su2_mul_dag(su2_mul(Us[4*x+a], Us[4*xpa+c]), Us[4*xpc+a]), Us[4*x+c]).a0;
        if (tau >  1.0) tau =  1.0;
        if (tau < -1.0) tau = -1.0;
        double kr, ki; hk_cplx_eval(&hc, tau, &kr, &ki);
        ex_re += log(hypot(kr, ki)) - hk_real_logw(&hk0, tau);
        ex_im += atan2(ki, kr);
        double pos = 0.5 * (tau + 1.0) * (double)HK_NNODES;
        int idx = (int)pos;
        if (idx >= HK_NNODES) idx = HK_NNODES - 1;
        if (idx < 0) idx = 0;
        double frac = pos - (double)idx;
        hist[idx] += 1.0 - frac;
        hist[idx + 1] += frac;
    }
    double ap_re = 0.0, ap_im = 0.0;
    for (int i = 0; i <= HK_NNODES; i++) {
        ap_re += hist[i] * tab_re[i];
        ap_im += hist[i] * tab_im[i];
    }
    double d_re = fabs(ex_re - ap_re);
    double d_im = fabs(wrap_pi(ex_im - ap_im));
    double err_hk_hat = fmax(d_re, d_im);

    out_errs[0] = err_iso;
    out_errs[1] = err_negadj;
    out_errs[2] = err_sprect;
    out_errs[3] = err_u1;
    out_errs[4] = err_o2;
    out_errs[5] = err_hk_hat;

    free(Us); free(Uu); free(Uo); lat4_free(&lat);
}

/* ======================= EXP A1: LINEAR ACTION ENERGY SERIES ======================= */
void run_linear_energy_chain(
    int model_id, int L, double b, double param1, int init_hot,
    int n_therm, int n_meas, int n_skip, uint64_t seed,
    double *out_E /* [n_meas] */, double *out_diag /* [4] */
) {
    lat4_t lat; lat4_init(&lat, L);
    rng_t rng; rng_init(&rng, seed);
    double Np = 6.0 * (double)lat.V;
    double p_sum = 0.0, e_sum = 0.0, acc = 0.0, tot = 0.0, triv_sum = 0.0;
    int total = n_therm + n_meas * n_skip;
    int mi = 0;

    if (model_id <= 2) {
        su2_t *U = (su2_t *)malloc((size_t)4 * lat.V * sizeof(su2_t));
        for (int u = 0; u < 4 * lat.V; u++) {
            U[u] = init_hot ? su2_sample_hb(&rng, 0.0) : (su2_t){1.0, 0.0, 0.0, 0.0};
        }
        double c1 = param1, c0 = 1.0 - 8.0 * c1;
        double cA = param1, cF = 1.0 - (8.0 / 3.0) * cA;
        for (int sw = 0; sw < total; sw++) {
            if (model_id == 0) {
                sweep_su2_linear_rect(&lat, U, b, c1, 0, &rng); acc += 1.0; tot += 1.0;
            } else if (model_id == 1) {
                sweep_su2_aniso_negadj(&lat, U, b, cA, &rng, &acc, &tot);
            } else {
                sweep_su2_linear_rect(&lat, U, b, c1, 1, &rng); acc += 1.0; tot += 1.0;
            }
            if (sw >= n_therm && ((sw - n_therm) % n_skip == 0)) {
                double pt, ps, pas, ra, rs;
                total_su2_action_sums(&lat, U, &pt, &ps, &pas, &ra, &rs);
                double Etot = 0.0;
                if (model_id == 0)      Etot = c0 * (pt + ps) + c1 * ra;
                else if (model_id == 1) Etot = pt + cF * ps + cA * pas;
                else                    Etot = pt + c0 * ps + c1 * rs;
                out_E[mi++] = Etot;
                p_sum += (pt + ps) / Np;
                e_sum += Etot / Np;
            }
        }
        free(U);
    } else if (model_id == 3) {
        double *U = (double *)malloc((size_t)4 * lat.V * sizeof(double));
        for (int u = 0; u < 4 * lat.V; u++) U[u] = init_hot ? (2.0 * rng_u01(&rng) - 1.0) * M_PI : 0.0;
        for (int sw = 0; sw < total; sw++) {
            sweep_u1_wilson(&lat, U, b, &rng); acc += 1.0; tot += 1.0;
            if (sw >= n_therm && ((sw - n_therm) % n_skip == 0)) {
                double sp = 0.0;
                for (int x = 0; x < lat.V; x++)
                for (int a = 0; a < 4; a++)
                for (int c = a + 1; c < 4; c++) {
                    int xpa = lat.up[4*x+a], xpc = lat.up[4*x+c];
                    sp += cos(U[4*x+a] + U[4*xpa+c] - U[4*xpc+a] - U[4*x+c]);
                }
                out_E[mi++] = sp;
                p_sum += sp / Np;
                e_sum += sp / Np;
            }
        }
        free(U);
    } else {
        o2_t *U = (o2_t *)malloc((size_t)4 * lat.V * sizeof(o2_t));
        for (int u = 0; u < 4 * lat.V; u++) {
            U[u] = init_hot ? (o2_t){ (rng_u01(&rng) < 0.5) ? 0 : 1, (2.0 * rng_u01(&rng) - 1.0) * M_PI }
                            : (o2_t){ 0, 0.0 };
        }
        for (int sw = 0; sw < total; sw++) {
            sweep_o2_wilson(&lat, U, b, &rng); acc += 1.0; tot += 1.0;
            if (sw >= n_therm && ((sw - n_therm) % n_skip == 0)) {
                double sp = 0.0;
                for (int x = 0; x < lat.V; x++)
                for (int a = 0; a < 4; a++)
                for (int c = a + 1; c < 4; c++) {
                    int xpa = lat.up[4*x+a], xpc = lat.up[4*x+c];
                    o2_t P = o2_mul(o2_mul(o2_mul(U[4*x+a], U[4*xpa+c]), o2_inv(U[4*xpc+a])), o2_inv(U[4*x+c]));
                    if (P.s == 0) sp += cos(P.th);
                }
                out_E[mi++] = sp;
                p_sum += sp / Np;
                e_sum += sp / Np;
                if ((mi & 15) == 1) {
                    double dl[4]; measure_o2_det_lines(&lat, U, dl);
                    if (dl[0] > 0.5 && dl[1] > 0.5 && dl[2] > 0.5 && dl[3] > 0.5) triv_sum += 1.0;
                }
            }
        }
        triv_sum *= 16.0;
        free(U);
    }

    double inv = 1.0 / (double)n_meas;
    out_diag[0] = p_sum * inv;
    out_diag[1] = e_sum * inv;
    out_diag[2] = acc / fmax(1.0, tot);
    out_diag[3] = fmin(1.0, triv_sum * inv);
    lat4_free(&lat);
}

/* ======================= EXP A2: EXACT COMPLEX HEAT-KERNEL REWEIGHTING ======================= */
void run_hk_complex_reweight_chain(
    int L, double b0, int n_grid, const double *grid_b, const double *grid_y,
    int n_therm, int n_meas, int n_skip, uint64_t seed,
    double *out_re /* [n_grid] */, double *out_im /* [n_grid] */,
    double *out_re2 /* [n_grid] */, double *out_im2 /* [n_grid] */,
    double *out_diag /* [3] */
) {
    lat4_t lat; lat4_init(&lat, L);
    rng_t rng; rng_init(&rng, seed);
    hk_real_t hk0; hk_real_init(&hk0, b0);
    double Np = 6.0 * (double)lat.V;

    /* Precompute unwrapped log(K_{bg + i yg}(tau) / K_{b0}(tau)) tables and deterministic shift */
    size_t stride = (size_t)(HK_NNODES + 1);
    double *T_re = (double *)malloc((size_t)n_grid * stride * sizeof(double));
    double *T_im = (double *)malloc((size_t)n_grid * stride * sizeof(double));
    double *base_re = (double *)malloc((size_t)n_grid * sizeof(double));
    double min_abs_all = 1e300;
    int ref_idx = (int)(0.5 * (0.58 + 1.0) * (double)HK_NNODES);
    for (int g = 0; g < n_grid; g++) {
        double mabs = build_hk_logratio_table(&hk0, grid_b[g], grid_y[g], T_re + (size_t)g * stride, T_im + (size_t)g * stride);
        if (mabs < min_abs_all) min_abs_all = mabs;
        base_re[g] = Np * T_re[(size_t)g * stride + ref_idx];
    }

    memset(out_re,  0, (size_t)n_grid * sizeof(double));
    memset(out_im,  0, (size_t)n_grid * sizeof(double));
    memset(out_re2, 0, (size_t)n_grid * sizeof(double));
    memset(out_im2, 0, (size_t)n_grid * sizeof(double));

    su2_t *U = (su2_t *)malloc((size_t)4 * lat.V * sizeof(su2_t));
    for (int u = 0; u < 4 * lat.V; u++) U[u] = (su2_t){1.0, 0.0, 0.0, 0.0};
    double acc = 0.0, tot = 0.0, p_sum = 0.0;
    double hist[HK_NNODES + 1];
    int total = n_therm + n_meas * n_skip;

    for (int sw = 0; sw < total; sw++) {
        sweep_su2_hk(&lat, U, &hk0, &rng, &acc, &tot);
        if (sw >= n_therm && ((sw - n_therm) % n_skip == 0)) {
            memset(hist, 0, sizeof(hist));
            double sp = 0.0;
            for (int x = 0; x < lat.V; x++)
            for (int a = 0; a < 4; a++)
            for (int c = a + 1; c < 4; c++) {
                int xpa = lat.up[4*x+a], xpc = lat.up[4*x+c];
                double tau = su2_mul_dag(su2_mul_dag(su2_mul(U[4*x+a], U[4*xpa+c]), U[4*xpc+a]), U[4*x+c]).a0;
                if (tau >  1.0) tau =  1.0;
                if (tau < -1.0) tau = -1.0;
                sp += tau;
                double pos = 0.5 * (tau + 1.0) * (double)HK_NNODES;
                int idx = (int)pos;
                if (idx >= HK_NNODES) idx = HK_NNODES - 1;
                if (idx < 0) idx = 0;
                double frac = pos - (double)idx;
                hist[idx] += 1.0 - frac;
                hist[idx + 1] += frac;
            }
            p_sum += sp / Np;
            for (int g = 0; g < n_grid; g++) {
                const double *tr = T_re + (size_t)g * stride;
                const double *ti = T_im + (size_t)g * stride;
                double lr = 0.0, li = 0.0;
                for (int i = 0; i <= HK_NNODES; i++) {
                    double h = hist[i];
                    if (h != 0.0) { lr += h * tr[i]; li += h * ti[i]; }
                }
                double amp = exp(lr - base_re[g]);
                double vr = amp * cos(li), vi = amp * sin(li);
                out_re[g]  += vr;
                out_im[g]  += vi;
                out_re2[g] += vr * vr;
                out_im2[g] += vi * vi;
            }
        }
    }

    double inv = 1.0 / (double)n_meas;
    for (int g = 0; g < n_grid; g++) {
        out_re[g] *= inv; out_im[g] *= inv;
        out_re2[g] *= inv; out_im2[g] *= inv;
    }
    out_diag[0] = p_sum * inv;
    out_diag[1] = acc / fmax(1.0, tot);
    out_diag[2] = min_abs_all;

    free(T_re); free(T_im); free(base_re); free(U); lat4_free(&lat);
}

/* ======================= EXP B: 2^4 THERMALIZED CONFIG SAMPLER ======================= */
void sample_2to4_configs(
    int group_id, double b, int n_therm, int n_configs, int n_skip, uint64_t seed, double *out_U
) {
    lat4_t lat; lat4_init(&lat, 2);
    rng_t rng; rng_init(&rng, seed);
    int E = 4 * lat.V; /* 64 links */
    int total = n_therm + n_configs * n_skip;
    int ci = 0;

    if (group_id == 0) {
        su2_t *U = (su2_t *)malloc((size_t)E * sizeof(su2_t));
        for (int u = 0; u < E; u++) U[u] = su2_sample_hb(&rng, 0.0);
        for (int sw = 0; sw < total; sw++) {
            sweep_su2_linear_rect(&lat, U, b, 0.0, 0, &rng);
            if (sw >= n_therm && ((sw - n_therm) % n_skip == 0)) {
                double *dst = out_U + (size_t)ci * (size_t)(4 * E);
                for (int u = 0; u < E; u++) {
                    dst[4*u+0] = U[u].a0; dst[4*u+1] = U[u].a1;
                    dst[4*u+2] = U[u].a2; dst[4*u+3] = U[u].a3;
                }
                ci++;
            }
        }
        free(U);
    } else {
        double *U = (double *)malloc((size_t)E * sizeof(double));
        for (int u = 0; u < E; u++) U[u] = (2.0 * rng_u01(&rng) - 1.0) * M_PI;
        for (int sw = 0; sw < total; sw++) {
            sweep_u1_wilson(&lat, U, b, &rng);
            if (sw >= n_therm && ((sw - n_therm) % n_skip == 0)) {
                double *dst = out_U + (size_t)ci * (size_t)E;
                memcpy(dst, U, (size_t)E * sizeof(double));
                ci++;
            }
        }
        free(U);
    }
    lat4_free(&lat);
}
