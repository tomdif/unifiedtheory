/*
 * _wave27_flip_array_roughness_kernel.c
 *
 * Wave 27 Exp B — Exact 4D SU(2) Conditional Measure Sampler for `WILSON_SYM27_FLIP_ARRAY.md`
 * Roughness Obstruction Head-to-Head:
 *   - scheme_id = 0: Golden 7-path `ape2(w = 1/4)` (at alpha = 4.0)
 *   - scheme_id = 1: Exact 79-path binomial `sym27` (at alpha = 18.0)
 *
 * Supports arbitrary even fine tori L0 x L1 x L2 x L3 (specifically 8^4 [N=1] and 16x8^3 [N=2])
 * with exact O(1) incremental M_c[f] polar-average tracking, exact independence-MH + symmetric
 * random-walk MH updates (100% exact detailed balance), and four initialization ensembles:
 *   init_mode = 0: Cold start (U == I everywhere)
 *   init_mode = 1: OpenAI exact abelian 2-star seed (c = 13/20) on each flip cell
 *   init_mode = 2: Route E non-abelian Pauli hedgehog 2-star seed (c = 13/20) on each flip cell
 *   init_mode = 3: Hot start (uniform Haar SU(2))
 *
 * Compile:
 *   clang -O3 -Wall -Wextra -Werror -shared -fPIC _wave27_flip_array_roughness_kernel.c -o _wave27_flip_array_roughness_kernel.so -lm
 */

#include <math.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

typedef struct { uint64_t s[4]; } rng_t;

static inline uint64_t rotl64(const uint64_t x, int k) { return (x << k) | (x >> (64 - k)); }

static inline uint64_t splitmix64(uint64_t *x) {
    uint64_t z = (*x += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

static void rng_init(rng_t *r, uint64_t seed) {
    uint64_t x = seed ^ 0x9b8c7d6e5f4a3b21ULL;
    for (int i = 0; i < 4; i++) r->s[i] = splitmix64(&x);
}

static inline uint64_t rng_u64(rng_t *r) {
    const uint64_t res = rotl64(r->s[1] * 5ULL, 7) * 9ULL;
    const uint64_t t = r->s[1] << 17;
    r->s[2] ^= r->s[0]; r->s[3] ^= r->s[1]; r->s[1] ^= r->s[2]; r->s[0] ^= r->s[3];
    r->s[2] ^= t; r->s[3] = rotl64(r->s[3], 45);
    return res;
}

static inline double rng_u01(rng_t *r) { return (rng_u64(r) >> 11) * (1.0 / 9007199254740992.0); }
static inline double rng_u01_pos(rng_t *r) { double u = rng_u01(r); return u < 1e-15 ? 1e-15 : u; }
static inline double rng_normal(rng_t *r) {
    double u1 = rng_u01_pos(r), u2 = rng_u01(r);
    return sqrt(-2.0 * log(u1)) * cos(2.0 * M_PI * u2);
}

typedef struct { double a0, a1, a2, a3; } su2_t;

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
static inline su2_t su2_dag_mul(su2_t a, su2_t b) { return su2_mul(su2_dag(a), b); }
static inline su2_t su2_add(su2_t a, su2_t b) { return (su2_t){a.a0+b.a0, a.a1+b.a1, a.a2+b.a2, a.a3+b.a3}; }
static inline su2_t su2_sub(su2_t a, su2_t b) { return (su2_t){a.a0-b.a0, a.a1-b.a1, a.a2-b.a2, a.a3-b.a3}; }
static inline su2_t su2_scale(su2_t a, double c) { return (su2_t){c*a.a0, c*a.a1, c*a.a2, c*a.a3}; }
static inline double su2_dot(su2_t a, su2_t b) { return a.a0*b.a0 + a.a1*b.a1 + a.a2*b.a2 + a.a3*b.a3; }
static inline double su2_norm(su2_t a) { return sqrt(su2_dot(a, a)); }

static inline su2_t su2_proj(su2_t m) {
    double n = su2_norm(m);
    return (n > 1e-14) ? su2_scale(m, 1.0 / n) : (su2_t){1.0, 0.0, 0.0, 0.0};
}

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

static su2_t su2_small_rot(rng_t *r, double eps) {
    /* Symmetric isotropic rotation around identity */
    double v1 = eps * rng_normal(r), v2 = eps * rng_normal(r), v3 = eps * rng_normal(r);
    double vn = sqrt(v1*v1 + v2*v2 + v3*v3);
    if (vn < 1e-15) return (su2_t){1.0, 0.0, 0.0, 0.0};
    double c = cos(vn), s = sin(vn) / vn;
    return (su2_t){c, s*v1, s*v2, s*v3};
}

/* ---- Rectangular Lattice ---- */
typedef struct {
    int L[4], V;
    int *up, *dn, *par, *coords;
} rlat_t;

static inline int r_idx(const int L[4], int x0, int x1, int x2, int x3) {
    return ((x0 * L[1] + x1) * L[2] + x2) * L[3] + x3;
}

static void rlat_init(rlat_t *lat, int L0, int L1, int L2, int L3) {
    lat->L[0] = L0; lat->L[1] = L1; lat->L[2] = L2; lat->L[3] = L3;
    lat->V = L0 * L1 * L2 * L3;
    lat->up = (int *)malloc((size_t)lat->V * 4 * sizeof(int));
    lat->dn = (int *)malloc((size_t)lat->V * 4 * sizeof(int));
    lat->par = (int *)malloc((size_t)lat->V * sizeof(int));
    lat->coords = (int *)malloc((size_t)lat->V * 4 * sizeof(int));
    for (int x0 = 0; x0 < L0; x0++)
    for (int x1 = 0; x1 < L1; x1++)
    for (int x2 = 0; x2 < L2; x2++)
    for (int x3 = 0; x3 < L3; x3++) {
        int id = r_idx(lat->L, x0, x1, x2, x3);
        int c[4] = {x0, x1, x2, x3};
        lat->par[id] = (x0 + x1 + x2 + x3) & 1;
        for (int mu = 0; mu < 4; mu++) {
            lat->coords[4*id + mu] = c[mu];
            int cp[4] = {c[0], c[1], c[2], c[3]}; cp[mu] = (cp[mu] + 1) % lat->L[mu];
            int cm[4] = {c[0], c[1], c[2], c[3]}; cm[mu] = (cm[mu] + lat->L[mu] - 1) % lat->L[mu];
            lat->up[4*id + mu] = r_idx(lat->L, cp[0], cp[1], cp[2], cp[3]);
            lat->dn[4*id + mu] = r_idx(lat->L, cm[0], cm[1], cm[2], cm[3]);
        }
    }
}

static void rlat_free(rlat_t *lat) { free(lat->up); free(lat->dn); free(lat->par); free(lat->coords); }

/* ---- Generic Blocking Map (7-path ape2 or 79-path sym27) with Grouped Fine-Link Incidence ---- */
typedef struct {
    int len;
    int lnk[8];
    int dag[8];
    double w;
} bpath_t;

typedef struct {
    int p_idx;  /* index in [0, n_paths) of coarse edge f */
    int pos;    /* position along path where fine link u sits */
} pinc_t;

typedef struct {
    int Nf, Nc, n_paths;
    bpath_t *paths;   /* Nc * n_paths */
    /* For each fine link u: groups g in [u_grp_off[u], u_grp_off[u+1])
       Each group g corresponds to a distinct coarse link grp_edge[g],
       with path incidences in [grp_inc_off[g], grp_inc_off[g+1]). */
    int *u_grp_off;
    int *grp_edge;
    int *grp_inc_off;
    pinc_t *inc_list;
    int max_grps_per_u;
    int max_incs_per_u;
} bmap_t;

typedef struct { int len; int ax[8]; int dr[8]; double w; } ptmpl_t;

static int build_templates(int scheme_id, double w_ape, int mu, ptmpl_t out[79]) {
    int np = 0;
    if (scheme_id == 0) {
        /* 7-path ape2(w_ape) */
        double norm = 1.0 + 6.0 * w_ape;
        out[np].len = 2; out[np].w = 1.0 / norm;
        out[np].ax[0] = mu; out[np].dr[0] = 1;
        out[np].ax[1] = mu; out[np].dr[1] = 1;
        np++;
        for (int nu = 0; nu < 4; nu++) {
            if (nu == mu) continue;
            for (int sgn = 1; sgn >= -1; sgn -= 2) {
                out[np].len = 4; out[np].w = w_ape / norm;
                out[np].ax[0] = nu; out[np].dr[0] = sgn;
                out[np].ax[1] = mu; out[np].dr[1] = 1;
                out[np].ax[2] = mu; out[np].dr[2] = 1;
                out[np].ax[3] = nu; out[np].dr[3] = -sgn;
                np++;
            }
        }
        return np; /* 7 */
    } else {
        /* Exact 79-path binomial sym27 */
        int tr[3], ti = 0;
        for (int nu = 0; nu < 4; nu++) if (nu != mu) tr[ti++] = nu;
        const double wt1d[3] = {0.25, 0.5, 0.25}; /* for sh = -1, 0, +1 */
        const int p2[2][2] = {{0,1},{1,0}};
        const int p3[6][3] = {{0,1,2},{0,2,1},{1,0,2},{1,2,0},{2,0,1},{2,1,0}};
        for (int s0 = -1; s0 <= 1; s0++)
        for (int s1 = -1; s1 <= 1; s1++)
        for (int s2 = -1; s2 <= 1; s2++) {
            int sh[3] = {s0, s1, s2};
            double wsh = wt1d[s0+1] * wt1d[s1+1] * wt1d[s2+1];
            int nz_ax[3], nz_dr[3], k = 0;
            for (int i = 0; i < 3; i++) if (sh[i] != 0) { nz_ax[k] = tr[i]; nz_dr[k] = sh[i]; k++; }
            if (k == 0) {
                out[np].len = 2; out[np].w = wsh;
                out[np].ax[0] = mu; out[np].dr[0] = 1;
                out[np].ax[1] = mu; out[np].dr[1] = 1;
                np++;
            } else if (k == 1) {
                out[np].len = 4; out[np].w = wsh;
                out[np].ax[0] = nz_ax[0]; out[np].dr[0] = nz_dr[0];
                out[np].ax[1] = mu;       out[np].dr[1] = 1;
                out[np].ax[2] = mu;       out[np].dr[2] = 1;
                out[np].ax[3] = nz_ax[0]; out[np].dr[3] = -nz_dr[0];
                np++;
            } else if (k == 2) {
                for (int ip = 0; ip < 2; ip++) {
                    out[np].len = 6; out[np].w = wsh / 2.0;
                    int a0 = nz_ax[p2[ip][0]], d0 = nz_dr[p2[ip][0]];
                    int a1 = nz_ax[p2[ip][1]], d1 = nz_dr[p2[ip][1]];
                    out[np].ax[0] = a0; out[np].dr[0] = d0;
                    out[np].ax[1] = a1; out[np].dr[1] = d1;
                    out[np].ax[2] = mu; out[np].dr[2] = 1;
                    out[np].ax[3] = mu; out[np].dr[3] = 1;
                    out[np].ax[4] = a1; out[np].dr[4] = -d1;
                    out[np].ax[5] = a0; out[np].dr[5] = -d0;
                    np++;
                }
            } else {
                for (int ip = 0; ip < 6; ip++) {
                    out[np].len = 8; out[np].w = wsh / 6.0;
                    int a0 = nz_ax[p3[ip][0]], d0 = nz_dr[p3[ip][0]];
                    int a1 = nz_ax[p3[ip][1]], d1 = nz_dr[p3[ip][1]];
                    int a2 = nz_ax[p3[ip][2]], d2 = nz_dr[p3[ip][2]];
                    out[np].ax[0] = a0; out[np].dr[0] = d0;
                    out[np].ax[1] = a1; out[np].dr[1] = d1;
                    out[np].ax[2] = a2; out[np].dr[2] = d2;
                    out[np].ax[3] = mu; out[np].dr[3] = 1;
                    out[np].ax[4] = mu; out[np].dr[4] = 1;
                    out[np].ax[5] = a2; out[np].dr[5] = -d2;
                    out[np].ax[6] = a1; out[np].dr[6] = -d1;
                    out[np].ax[7] = a0; out[np].dr[7] = -d0;
                    np++;
                }
            }
        }
        return np; /* 79 */
    }
}

typedef struct { int f, p_idx, pos; } raw_inc_t;

static int cmp_raw_inc(const void *pa, const void *pb) {
    const raw_inc_t *a = (const raw_inc_t *)pa;
    const raw_inc_t *b = (const raw_inc_t *)pb;
    if (a->f != b->f) return (a->f < b->f) ? -1 : 1;
    if (a->p_idx != b->p_idx) return (a->p_idx < b->p_idx) ? -1 : 1;
    return (a->pos < b->pos) ? -1 : (a->pos > b->pos ? 1 : 0);
}

static void build_bmap(const rlat_t *flat, const rlat_t *clat, int scheme_id, double w_ape, bmap_t *m) {
    m->Nf = 4 * flat->V;
    m->Nc = 4 * clat->V;
    ptmpl_t tmpl[4][79];
    int np = 0;
    for (int mu = 0; mu < 4; mu++) np = build_templates(scheme_id, w_ape, mu, tmpl[mu]);
    m->n_paths = np;
    m->paths = (bpath_t *)malloc((size_t)m->Nc * (size_t)np * sizeof(bpath_t));

    int *u_cnt = (int *)calloc((size_t)m->Nf, sizeof(int));
    for (int X = 0; X < clat->V; X++) {
        int x_start = r_idx(flat->L, 2*clat->coords[4*X+0], 2*clat->coords[4*X+1],
                            2*clat->coords[4*X+2], 2*clat->coords[4*X+3]);
        for (int mu = 0; mu < 4; mu++) {
            int f = 4 * X + mu;
            bpath_t *fp = m->paths + (size_t)f * (size_t)np;
            for (int ip = 0; ip < np; ip++) {
                const ptmpl_t *tp = &tmpl[mu][ip];
                fp[ip].len = tp->len;
                fp[ip].w = tp->w;
                int cur = x_start;
                for (int k = 0; k < tp->len; k++) {
                    int ax = tp->ax[k], dr = tp->dr[k];
                    if (dr == 1) {
                        int u = 4 * cur + ax;
                        fp[ip].lnk[k] = u;
                        fp[ip].dag[k] = 0;
                        u_cnt[u]++;
                        cur = flat->up[4*cur + ax];
                    } else {
                        cur = flat->dn[4*cur + ax];
                        int u = 4 * cur + ax;
                        fp[ip].lnk[k] = u;
                        fp[ip].dag[k] = 1;
                        u_cnt[u]++;
                    }
                }
            }
        }
    }

    int *raw_off = (int *)malloc((size_t)(m->Nf + 1) * sizeof(int));
    raw_off[0] = 0;
    for (int u = 0; u < m->Nf; u++) raw_off[u + 1] = raw_off[u] + u_cnt[u];
    int tot_inc = raw_off[m->Nf];
    raw_inc_t *raw = (raw_inc_t *)malloc((size_t)tot_inc * sizeof(raw_inc_t));
    int *cur_off = (int *)malloc((size_t)m->Nf * sizeof(int));
    memcpy(cur_off, raw_off, (size_t)m->Nf * sizeof(int));

    for (int f = 0; f < m->Nc; f++) {
        const bpath_t *fp = m->paths + (size_t)f * (size_t)np;
        for (int ip = 0; ip < np; ip++) {
            for (int k = 0; k < fp[ip].len; k++) {
                int u = fp[ip].lnk[k];
                int idx = cur_off[u]++;
                raw[idx].f = f; raw[idx].p_idx = ip; raw[idx].pos = k;
            }
        }
    }

    /* Sort each fine link's raw incidences by coarse edge f, then group */
    int tot_grps = 0;
    m->u_grp_off = (int *)malloc((size_t)(m->Nf + 1) * sizeof(int));
    m->u_grp_off[0] = 0;
    m->max_grps_per_u = 0;
    m->max_incs_per_u = 0;
    for (int u = 0; u < m->Nf; u++) {
        int a = raw_off[u], b = raw_off[u + 1], cnt = b - a;
        if (cnt > m->max_incs_per_u) m->max_incs_per_u = cnt;
        if (cnt > 1) qsort(raw + a, (size_t)cnt, sizeof(raw_inc_t), cmp_raw_inc);
        int ng = 0;
        for (int i = a; i < b; i++) if (i == a || raw[i].f != raw[i - 1].f) ng++;
        tot_grps += ng;
        m->u_grp_off[u + 1] = tot_grps;
        if (ng > m->max_grps_per_u) m->max_grps_per_u = ng;
    }

    m->grp_edge    = (int *)malloc((size_t)tot_grps * sizeof(int));
    m->grp_inc_off = (int *)malloc((size_t)(tot_grps + 1) * sizeof(int));
    m->inc_list    = (pinc_t *)malloc((size_t)tot_inc * sizeof(pinc_t));
    int g = 0, oi = 0;
    for (int u = 0; u < m->Nf; u++) {
        int a = raw_off[u], b = raw_off[u + 1];
        for (int i = a; i < b; i++) {
            if (i == a || raw[i].f != raw[i - 1].f) {
                m->grp_edge[g] = raw[i].f;
                m->grp_inc_off[g] = oi;
                g++;
            }
            m->inc_list[oi].p_idx = raw[i].p_idx;
            m->inc_list[oi].pos   = raw[i].pos;
            oi++;
        }
    }
    m->grp_inc_off[tot_grps] = oi;

    free(u_cnt); free(raw_off); free(raw); free(cur_off);
}

static void free_bmap(bmap_t *m) {
    free(m->paths); free(m->u_grp_off); free(m->grp_edge); free(m->grp_inc_off); free(m->inc_list);
}

static inline su2_t eval_path_su2(const bpath_t *pt, const su2_t *U) {
    su2_t acc = {1.0, 0.0, 0.0, 0.0};
    for (int k = 0; k < pt->len; k++) {
        su2_t Uk = pt->dag[k] ? su2_dag(U[pt->lnk[k]]) : U[pt->lnk[k]];
        acc = su2_mul(acc, Uk);
    }
    return acc;
}

static inline void eval_LR_su2(const bpath_t *pt, int pos, const su2_t *U, su2_t *L_out, su2_t *R_out) {
    su2_t L = {1.0, 0.0, 0.0, 0.0};
    for (int k = 0; k < pos; k++) {
        su2_t Uk = pt->dag[k] ? su2_dag(U[pt->lnk[k]]) : U[pt->lnk[k]];
        L = su2_mul(L, Uk);
    }
    su2_t R = {1.0, 0.0, 0.0, 0.0};
    for (int k = pos + 1; k < pt->len; k++) {
        su2_t Uk = pt->dag[k] ? su2_dag(U[pt->lnk[k]]) : U[pt->lnk[k]];
        R = su2_mul(R, Uk);
    }
    *L_out = L; *R_out = R;
}

static void recompute_all_M(const bmap_t *m, const su2_t *U, su2_t *M_c) {
    for (int f = 0; f < m->Nc; f++) {
        su2_t acc = {0.0, 0.0, 0.0, 0.0};
        const bpath_t *fp = m->paths + (size_t)f * (size_t)m->n_paths;
        for (int ip = 0; ip < m->n_paths; ip++) {
            acc = su2_add(acc, su2_scale(eval_path_su2(fp + ip, U), fp[ip].w));
        }
        M_c[f] = acc;
    }
}

static void place_2star_seed(const rlat_t *flat, const rlat_t *clat, int flip_mode, int hedgehog, double c, su2_t *U) {
    int Nf = 4 * flat->V;
    for (int i = 0; i < Nf; i++) U[i] = (su2_t){1.0, 0.0, 0.0, 0.0};
    if (flip_mode == 0) return;
    double s = sqrt(fmax(0.0, 1.0 - c * c));
    for (int X = 0; X < clat->V; X++) {
        int c0 = clat->coords[4*X+0], c1 = clat->coords[4*X+1],
            c2 = clat->coords[4*X+2], c3 = clat->coords[4*X+3];
        if ((c0 & 3) != 0 || (c1 & 3) != 0 || (c2 & 3) != 0 || (c3 & 3) != 0) continue;
        /* Centers a = (2c0, 2c1, 2c2, 2c3), b = a + 2 e_0 */
        int a = r_idx(flat->L, 2*c0, 2*c1, 2*c2, 2*c3);
        int b = flat->up[4 * flat->up[4*a + 0] + 0];
        for (int i = 1; i <= 3; i++) {
            su2_t qp = {c, 0.0, 0.0, 0.0}, qm = {c, 0.0, 0.0, 0.0};
            if (!hedgehog) {
                qp.a1 =  s; qm.a1 = -s;
            } else {
                if (i == 1)      { qp.a1 = s; qm.a1 = -s; }
                else if (i == 2) { qp.a2 = s; qm.a2 = -s; }
                else             { qp.a3 = s; qm.a3 = -s; }
            }
            /* Outward +i from a is U[4*a + i] = qp; outward -i from a is U[4*dn(a,i) + i]^dag = qm => U = qm^dag = qp! */
            U[4*a + i] = qp;
            U[4*flat->dn[4*a + i] + i] = su2_dag(qm);
            /* At b: outward +i is qm, outward -i is qp => U[4*dn(b,i) + i] = qp^dag = qm! */
            U[4*b + i] = qm;
            U[4*flat->dn[4*b + i] + i] = su2_dag(qp);
        }
    }
}

typedef struct {
    su2_t *M_rest;
    su2_t *M_try;
    su2_t *L_arr;
    su2_t *R_arr;
    double *w_arr;
    int *dag_arr;
} sweep_ws_t;

static void ws_init(sweep_ws_t *ws, const bmap_t *m) {
    ws->M_rest  = (su2_t *)malloc((size_t)m->max_grps_per_u * sizeof(su2_t));
    ws->M_try   = (su2_t *)malloc((size_t)m->max_grps_per_u * sizeof(su2_t));
    ws->L_arr   = (su2_t *)malloc((size_t)m->max_incs_per_u * sizeof(su2_t));
    ws->R_arr   = (su2_t *)malloc((size_t)m->max_incs_per_u * sizeof(su2_t));
    ws->w_arr   = (double *)malloc((size_t)m->max_incs_per_u * sizeof(double));
    ws->dag_arr = (int *)malloc((size_t)m->max_incs_per_u * sizeof(int));
}
static void ws_free(sweep_ws_t *ws) {
    free(ws->M_rest); free(ws->M_try); free(ws->L_arr); free(ws->R_arr); free(ws->w_arr); free(ws->dag_arr);
}

static void sweep_flip_array(
    const rlat_t *flat, const bmap_t *m, const double *V_sgn,
    double b0, double alpha, su2_t *U, su2_t *M_c, sweep_ws_t *ws,
    double rw_eps, int n_rw_hits, rng_t *rng,
    double *acc_hb, double *tot_hb, double *acc_rw, double *tot_rw
) {
    double kap = b0 * alpha;
    for (int p = 0; p < 2; p++)
    for (int mu = 0; mu < 4; mu++)
    for (int x = 0; x < flat->V; x++) {
        if (flat->par[x] != p) continue;
        int u = 4 * x + mu;

        /* 1. Plaquette staple H_pl (scaled by b0) */
        su2_t H_pl = {0.0, 0.0, 0.0, 0.0};
        if (b0 > 1e-12) {
            int xpm = flat->up[4*x + mu];
            for (int nu = 0; nu < 4; nu++) {
                if (nu == mu) continue;
                int xpn = flat->up[4*x + nu];
                su2_t Wf = su2_dag(su2_mul_dag(su2_mul_dag(U[4*xpm + nu], U[4*xpn + mu]), U[4*x + nu]));
                int xmn = flat->dn[4*x + nu], xpmmn = flat->dn[4*xpm + nu];
                su2_t Wb = su2_dag(su2_mul(su2_mul_dag(su2_dag(U[4*xpmmn + nu]), U[4*xmn + mu]), U[4*xmn + nu]));
                H_pl = su2_add(H_pl, su2_add(Wf, Wb));
            }
            H_pl = su2_scale(H_pl, b0);
        }

        int g0 = m->u_grp_off[u], g1 = m->u_grp_off[u + 1];
        int ng = g1 - g0;

        /* 2. Precompute M_rest[k] and per-incidence (L, R, w, dag) + linearized H_pin (strictly U[u]-independent!) */
        su2_t H_pin = {0.0, 0.0, 0.0, 0.0};
        double S_pin_old = 0.0;
        int ii = 0;
        if (ng > 0 && kap > 1e-12) {
            for (int k = 0; k < ng; k++) {
                int g = g0 + k;
                int f = m->grp_edge[g];
                double vs = V_sgn[f];
                su2_t M_old = M_c[f];
                S_pin_old += kap * vs * su2_proj(M_old).a0;

                int i0 = m->grp_inc_off[g], i1 = m->grp_inc_off[g + 1];
                su2_t dM_old = {0.0, 0.0, 0.0, 0.0};
                const bpath_t *fp = m->paths + (size_t)f * (size_t)m->n_paths;
                int ii_start = ii;
                for (int idx = i0; idx < i1; idx++) {
                    pinc_t inc = m->inc_list[idx];
                    const bpath_t *pt = fp + inc.p_idx;
                    su2_t L, R;
                    eval_LR_su2(pt, inc.pos, U, &L, &R);
                    int isd = pt->dag[inc.pos];
                    ws->L_arr[ii] = L; ws->R_arr[ii] = R; ws->w_arr[ii] = pt->w; ws->dag_arr[ii] = isd;
                    su2_t Ug = isd ? su2_dag(U[u]) : U[u];
                    dM_old = su2_add(dM_old, su2_scale(su2_mul(su2_mul(L, Ug), R), pt->w));
                    ii++;
                }
                ws->M_rest[k] = su2_sub(M_old, dM_old);
                double denom = fmax(0.5, su2_norm(ws->M_rest[k]));
                double sc_base = (kap * vs) / denom;
                su2_t Ve = {1.0, 0.0, 0.0, 0.0};
                for (int j = ii_start; j < ii; j++) {
                    su2_t f_lin = ws->dag_arr[j] ? su2_mul(su2_mul_dag(ws->R_arr[j], Ve), ws->L_arr[j])
                                                 : su2_mul_dag(su2_dag_mul(ws->L_arr[j], Ve), ws->R_arr[j]);
                    H_pin = su2_add(H_pin, su2_scale(f_lin, sc_base * ws->w_arr[j]));
                }
            }
        }

        double S_pl_old = su2_dot(U[u], H_pl);

        /* 3. Exact Independence Heat-Bath MH Hit */
        {
            su2_t H_tot = su2_add(H_pl, H_pin);
            double nrm_tot = su2_norm(H_tot);
            su2_t H_hat = (nrm_tot > 1e-12) ? su2_scale(H_tot, 1.0 / nrm_tot) : (su2_t){1.0, 0.0, 0.0, 0.0};
            su2_t X = su2_sample_hb(rng, nrm_tot);
            su2_t Up = (nrm_tot > 1e-12) ? su2_mul(X, H_hat) : X;

            if (ng == 0 || kap <= 1e-12) {
                U[u] = Up;
                S_pl_old = su2_dot(Up, H_pl);
                (*acc_hb) += 1.0; (*tot_hb) += 1.0;
            } else {
                double S_pl_new = su2_dot(Up, H_pl);
                double S_pin_new = 0.0;
                int jj = 0;
                for (int k = 0; k < ng; k++) {
                    int g = g0 + k;
                    int f = m->grp_edge[g];
                    int cnt = m->grp_inc_off[g + 1] - m->grp_inc_off[g];
                    su2_t M_new = ws->M_rest[k];
                    for (int c = 0; c < cnt; c++, jj++) {
                        su2_t Ug = ws->dag_arr[jj] ? su2_dag(Up) : Up;
                        M_new = su2_add(M_new, su2_scale(su2_mul(su2_mul(ws->L_arr[jj], Ug), ws->R_arr[jj]), ws->w_arr[jj]));
                    }
                    ws->M_try[k] = M_new;
                    S_pin_new += kap * V_sgn[f] * su2_proj(M_new).a0;
                }
                double lin_old = su2_dot(U[u], H_tot);
                double lin_new = su2_dot(Up, H_tot);
                double dE = (S_pl_new + S_pin_new - lin_new) - (S_pl_old + S_pin_old - lin_old);
                (*tot_hb) += 1.0;
                if (dE >= 0.0 || rng_u01(rng) < exp(dE)) {
                    U[u] = Up;
                    S_pl_old = S_pl_new; S_pin_old = S_pin_new;
                    for (int k = 0; k < ng; k++) M_c[m->grp_edge[g0 + k]] = ws->M_try[k];
                    (*acc_hb) += 1.0;
                }
            }
        }

        /* 4. Symmetric Random-Walk MH Hits (smoothly explores small-||M|| flipped basins!) */
        if (ng > 0 && kap > 1e-12 && n_rw_hits > 0) {
            for (int hr = 0; hr < n_rw_hits; hr++) {
                su2_t dR = su2_small_rot(rng, rw_eps);
                su2_t Up = su2_proj(su2_mul(dR, U[u]));
                double S_pl_new = su2_dot(Up, H_pl);
                double S_pin_new = 0.0;
                int jj = 0;
                for (int k = 0; k < ng; k++) {
                    int g = g0 + k;
                    int f = m->grp_edge[g];
                    int cnt = m->grp_inc_off[g + 1] - m->grp_inc_off[g];
                    su2_t M_new = ws->M_rest[k];
                    for (int c = 0; c < cnt; c++, jj++) {
                        su2_t Ug = ws->dag_arr[jj] ? su2_dag(Up) : Up;
                        M_new = su2_add(M_new, su2_scale(su2_mul(su2_mul(ws->L_arr[jj], Ug), ws->R_arr[jj]), ws->w_arr[jj]));
                    }
                    ws->M_try[k] = M_new;
                    S_pin_new += kap * V_sgn[f] * su2_proj(M_new).a0;
                }
                double dE = (S_pl_new + S_pin_new) - (S_pl_old + S_pin_old);
                (*tot_rw) += 1.0;
                if (dE >= 0.0 || rng_u01(rng) < exp(dE)) {
                    U[u] = Up;
                    S_pl_old = S_pl_new; S_pin_old = S_pin_new;
                    for (int k = 0; k < ng; k++) M_c[m->grp_edge[g0 + k]] = ws->M_try[k];
                    (*acc_rw) += 1.0;
                }
            }
        }
    }
}

static void measure_config(
    const rlat_t *flat, const bmap_t *m, const double *V_sgn,
    const su2_t *U, const su2_t *M_c, double alpha,
    double *E_out, double *P_out, double *S_out,
    double *r200_frac, double *r050_cnt, double *r100_cnt, double *max_chord,
    double *re_Be_flip, double *min_norm_c
) {
    double E = 0.0, max_ch = 0.0;
    long n_r200 = 0, n_r050 = 0, n_r100 = 0;
    long n_plaq = 6L * (long)flat->V;
    const double thr200 = 1.0 / (2.0 * 200.0 * 200.0); /* |U_p - 1| > 1/200 <=> 1 - Re U_p > 1/80000 */
    const double thr050 = 0.5 * 0.50 * 0.50;           /* |U_p - 1| > 0.50  <=> 1 - Re U_p > 0.125 */
    const double thr100 = 0.5 * 1.00 * 1.00;           /* |U_p - 1| > 1.00  <=> 1 - Re U_p > 0.500 */

    for (int x = 0; x < flat->V; x++)
    for (int mu = 0; mu < 4; mu++)
    for (int nu = mu + 1; nu < 4; nu++) {
        int xpm = flat->up[4*x + mu], xpn = flat->up[4*x + nu];
        double re_p = su2_mul_dag(su2_mul_dag(su2_mul(U[4*x+mu], U[4*xpm+nu]), U[4*xpn+mu]), U[4*x+nu]).a0;
        double om = 1.0 - re_p;
        if (om < 0.0) om = 0.0;
        E += om;
        if (om > thr200) n_r200++;
        if (om > thr050) n_r050++;
        if (om > thr100) n_r100++;
        double ch = sqrt(2.0 * om);
        if (ch > max_ch) max_ch = ch;
    }

    double P = 0.0, sum_be_flip = 0.0, mn = 1e9;
    int n_flip = 0;
    for (int f = 0; f < m->Nc; f++) {
        double nr = su2_norm(M_c[f]);
        if (nr < mn) mn = nr;
        su2_t B = (nr > 1e-14) ? su2_scale(M_c[f], 1.0 / nr) : (su2_t){1.0, 0.0, 0.0, 0.0};
        P += 1.0 - V_sgn[f] * B.a0;
        if (V_sgn[f] < 0.0) { sum_be_flip += B.a0; n_flip++; }
    }

    *E_out = E; *P_out = P; *S_out = E + alpha * P;
    *r200_frac = (double)n_r200 / (double)n_plaq;
    *r050_cnt  = (double)n_r050;
    *r100_cnt  = (double)n_r100;
    *max_chord = max_ch;
    *re_Be_flip = (n_flip > 0) ? (sum_be_flip / (double)n_flip) : 1.0;
    *min_norm_c = mn;
}

/*
 * Exact deterministic self-test (returns 8 diagnostic values):
 *   [0] sym27 2-star (c=13/20) E (exact 22.26)
 *   [1] sym27 2-star (c=13/20) M_e.a0 (exact -17/1600 = -0.010625)
 *   [2] sym27 2-star (c=13/20) P (exact 0.09458939...)
 *   [3] sym27 2-star (c=13/20) S_18 (exact 23.962609...)
 *   [4] ape2(1/4) 2-star (c=0.40) E (exact 34.56)
 *   [5] ape2(1/4) 2-star (c=0.40) M_e.a0 (exact -0.008)
 *   [6] ape2(1/4) 2-star (c=0.40) P (exact > 2.13)
 *   [7] max incremental vs fresh M_c error after full sweep on sym27 (must be < 1e-12!)
 */
void test_wave27_flip_array_exact(double *out8) {
    rlat_t flat, clat;
    rlat_init(&flat, 8, 8, 8, 8);
    rlat_init(&clat, 4, 4, 4, 4);
    bmap_t m_s27, m_ape;
    build_bmap(&flat, &clat, 1, 0.25, &m_s27);
    build_bmap(&flat, &clat, 0, 0.25, &m_ape);

    double *V_sgn = (double *)malloc((size_t)m_s27.Nc * sizeof(double));
    for (int f = 0; f < m_s27.Nc; f++) V_sgn[f] = 1.0;
    V_sgn[0] = -1.0;

    su2_t *U = (su2_t *)malloc((size_t)m_s27.Nf * sizeof(su2_t));
    su2_t *M = (su2_t *)malloc((size_t)m_s27.Nc * sizeof(su2_t));
    su2_t *M_chk = (su2_t *)malloc((size_t)m_s27.Nc * sizeof(su2_t));

    /* 1. sym27 2-star at c = 13/20 */
    place_2star_seed(&flat, &clat, 1, 0, 0.65, U);
    recompute_all_M(&m_s27, U, M);
    double E, P, S, r200, r050, r100, mch, be, mn;
    measure_config(&flat, &m_s27, V_sgn, U, M, 18.0, &E, &P, &S, &r200, &r050, &r100, &mch, &be, &mn);
    out8[0] = E; out8[1] = M[0].a0; out8[2] = P; out8[3] = S;

    /* 2. ape2(1/4) 2-star at c = 0.40 */
    place_2star_seed(&flat, &clat, 1, 0, 0.40, U);
    recompute_all_M(&m_ape, U, M);
    measure_config(&flat, &m_ape, V_sgn, U, M, 4.0, &E, &P, &S, &r200, &r050, &r100, &mch, &be, &mn);
    out8[4] = E; out8[5] = M[0].a0; out8[6] = P;

    /* 3. Incremental M_c vs fresh recomputation after full sweep on sym27 */
    rng_t rng; rng_init(&rng, 279991ULL);
    for (int i = 0; i < m_s27.Nf; i++) U[i] = su2_sample_hb(&rng, 2.0);
    recompute_all_M(&m_s27, U, M);
    sweep_ws_t ws; ws_init(&ws, &m_s27);
    double ah = 0, th = 0, ar = 0, tr = 0;
    sweep_flip_array(&flat, &m_s27, V_sgn, 4.0, 18.0, U, M, &ws, 0.10, 1, &rng, &ah, &th, &ar, &tr);
    recompute_all_M(&m_s27, U, M_chk);
    double max_err = 0.0;
    for (int f = 0; f < m_s27.Nc; f++) {
        double err = su2_norm(su2_sub(M[f], M_chk[f]));
        if (err > max_err) max_err = err;
    }
    out8[7] = max_err;

    ws_free(&ws); free(V_sgn); free(U); free(M); free(M_chk);
    free_bmap(&m_s27); free_bmap(&m_ape); rlat_free(&flat); rlat_free(&clat);
}

/*
 * Production conditional-measure chain runner for Wave 27 Exp B.
 * Output layout in out_buf (length 12):
 *   [0]  E_mean        (total fine plaquette action sum_p (1 - Re U_p))
 *   [1]  P_mean        (total coarse pin cost sum_f (1 - V_sgn[f] Re B_f))
 *   [2]  S_mean        (total action E + alpha * P)
 *   [3]  r200_frac     (fraction of fine plaquettes with |U_p - 1| > 1/200)
 *   [4]  r050_cnt      (count of fine plaquettes with |U_p - 1| > 0.50)
 *   [5]  r100_cnt      (count of fine plaquettes with |U_p - 1| > 1.00)
 *   [6]  max_chord     (mean max_p |U_p - 1|)
 *   [7]  re_Be_flip    (mean Re B_e on the N flipped coarse links: -1 flipped basin vs +1 smooth!)
 *   [8]  min_norm_c    (mean min_f ||M_f||)
 *   [9]  acc_hb        (independence HB-MH acceptance rate)
 *   [10] acc_rw        (symmetric RW-MH acceptance rate)
 *   [11] N_flips       (number of reversed coarse links N)
 */
void run_flip_array_chain(
    int scheme_id,  /* 0 = ape2(0.25), 1 = sym27 */
    int L0, int L1, int L2, int L3,
    int flip_mode,  /* 0 = unflipped V==I, 1 = positive-density flip array */
    int init_mode,  /* 0 = cold I, 1 = abelian 2-star c=0.65, 2 = Pauli hedgehog c=0.65, 3 = hot Haar */
    double b0,
    double alpha,
    int n_therm,
    int n_meas,
    int n_skip,
    uint64_t seed,
    double *out_buf /* length 12 */
) {
    memset(out_buf, 0, 12 * sizeof(double));
    rlat_t flat, clat;
    rlat_init(&flat, L0, L1, L2, L3);
    rlat_init(&clat, L0/2, L1/2, L2/2, L3/2);
    bmap_t m;
    build_bmap(&flat, &clat, scheme_id, 0.25, &m);

    double *V_sgn = (double *)malloc((size_t)m.Nc * sizeof(double));
    int n_flips = 0;
    for (int f = 0; f < m.Nc; f++) V_sgn[f] = 1.0;
    if (flip_mode == 1) {
        for (int X = 0; X < clat.V; X++) {
            int c0 = clat.coords[4*X+0], c1 = clat.coords[4*X+1],
                c2 = clat.coords[4*X+2], c3 = clat.coords[4*X+3];
            if ((c0 & 3) == 0 && (c1 & 3) == 0 && (c2 & 3) == 0 && (c3 & 3) == 0) {
                V_sgn[4*X + 0] = -1.0;
                n_flips++;
            }
        }
    }

    rng_t rng; rng_init(&rng, seed);
    su2_t *U = (su2_t *)malloc((size_t)m.Nf * sizeof(su2_t));
    su2_t *M_c = (su2_t *)malloc((size_t)m.Nc * sizeof(su2_t));
    if (init_mode == 0) {
        for (int i = 0; i < m.Nf; i++) U[i] = (su2_t){1.0, 0.0, 0.0, 0.0};
    } else if (init_mode == 1) {
        place_2star_seed(&flat, &clat, flip_mode, 0, 0.65, U);
    } else if (init_mode == 2) {
        place_2star_seed(&flat, &clat, flip_mode, 1, 0.65, U);
    } else {
        for (int i = 0; i < m.Nf; i++) U[i] = su2_sample_hb(&rng, 0.0);
    }
    recompute_all_M(&m, U, M_c);

    sweep_ws_t ws; ws_init(&ws, &m);
    double rw_eps = (b0 > 1e-6) ? (0.45 / sqrt(b0 * (6.0 + 0.5 * alpha))) : 0.5;
    int n_rw = (b0 > 1e-6) ? 1 : 0;

    double ah = 0.0, th = 0.0, ar = 0.0, tr = 0.0;
    for (int t = 0; t < n_therm; t++) {
        sweep_flip_array(&flat, &m, V_sgn, b0, alpha, U, M_c, &ws, rw_eps, n_rw, &rng, &ah, &th, &ar, &tr);
        if ((t & 15) == 15) recompute_all_M(&m, U, M_c); /* eliminate any FP drift */
    }
    recompute_all_M(&m, U, M_c);

    ah = th = ar = tr = 0.0;
    double acc[9]; memset(acc, 0, sizeof(acc));
    for (int im = 0; im < n_meas; im++) {
        for (int sk = 0; sk < n_skip; sk++)
            sweep_flip_array(&flat, &m, V_sgn, b0, alpha, U, M_c, &ws, rw_eps, n_rw, &rng, &ah, &th, &ar, &tr);
        if ((im & 15) == 15) recompute_all_M(&m, U, M_c);
        double E, P, S, r200, r050, r100, mch, be, mn;
        measure_config(&flat, &m, V_sgn, U, M_c, alpha, &E, &P, &S, &r200, &r050, &r100, &mch, &be, &mn);
        acc[0] += E; acc[1] += P; acc[2] += S; acc[3] += r200;
        acc[4] += r050; acc[5] += r100; acc[6] += mch; acc[7] += be; acc[8] += mn;
    }

    double invM = 1.0 / (double)n_meas;
    for (int k = 0; k < 9; k++) out_buf[k] = acc[k] * invM;
    out_buf[9]  = (th > 0.0) ? (ah / th) : 1.0;
    out_buf[10] = (tr > 0.0) ? (ar / tr) : 1.0;
    out_buf[11] = (double)n_flips;

    ws_free(&ws); free(V_sgn); free(U); free(M_c);
    free_bmap(&m); rlat_free(&flat); rlat_free(&clat);
}
