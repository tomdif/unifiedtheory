/* ============================================================================
 * PRODUCTION ZERO-FLOAT-TRUST LAYERED CANONICAL-DAG Q-KRAFT VERIFIER
 * Wave 26 (Route C — Pillar 4: 4D SU(2) Spin-Foam Polymer Expansion)
 *
 * ZERO floating-point variables, ZERO <math.h>, ZERO float64 trust anywhere!
 * Every nonnegative real upper bound x >= 0 is represented by an integer N_x
 * at fixed scale SCALE = 2^50 satisfying x <= N_x / 2^50.
 *
 * Arithmetic invariants (100% pure integer, outward-rounded upward):
 *   - add(a, b)      = a + b  (exact integer addition, overflow checked)
 *   - mul_ceil(a, b) = (((__uint128_t)a * (__uint128_t)b) + (SCALE - 1)) >> 50
 *     satisfies (a / 2^50) * (b / 2^50) <= mul_ceil(a, b) / 2^50 identically.
 *   - Canonical merging under full Aut(Z^4) = Z^4 x| B_4 (order 384) sorts
 *     the nQ integer R_fut_lam factors inside compute_H so H is BIT-FOR-BIT
 *     IDENTICAL across every isomorphic representative (exact equality assert).
 *   - All input tables are certified in 160-bit FLINT Arb by Python.
 * ============================================================================ */

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <inttypes.h>

#define SCALE_BITS 50
#define SCALE      (1ULL << SCALE_BITS)
#define MAX_U64_VAL (1ULL << 62)

#define GRID 32
#define SHIFT 15
#define MAX_PLAQS (32*32*32*32*6)
#define MAX_EDGES (32*32*32*32*4)

#define MAX_FIN  20
#define MAX_ACT  48
#define MAX_FORB 96
#define MAX_Q    72

static inline uint64_t mul_ceil(uint64_t a, uint64_t b) {
    if (a == 0 || b == 0) return 0;
    if (a > MAX_U64_VAL || b > MAX_U64_VAL) {
        fprintf(stderr, "FATAL mul_ceil input overflow: %" PRIu64 " * %" PRIu64 "\n", a, b);
        exit(9);
    }
    __uint128_t prod = ((__uint128_t)a * (__uint128_t)b) + (SCALE - 1);
    __uint128_t res = prod >> SCALE_BITS;
    if (res > MAX_U64_VAL) {
        fprintf(stderr, "FATAL mul_ceil output overflow\n");
        exit(9);
    }
    return (uint64_t)res;
}

static inline uint64_t add_u64_checked(uint64_t a, uint64_t b) {
    if (a > MAX_U64_VAL || b > MAX_U64_VAL || a + b > MAX_U64_VAL) {
        fprintf(stderr, "FATAL add_u64 overflow\n");
        exit(9);
    }
    return a + b;
}

static inline __uint128_t mul_ceil_128(uint64_t a, uint64_t b) {
    if (a == 0 || b == 0) return 0;
    if (a > MAX_U64_VAL || b > MAX_U64_VAL) {
        fprintf(stderr, "FATAL mul_ceil_128 input overflow\n");
        exit(9);
    }
    return (((__uint128_t)a * (__uint128_t)b) + (SCALE - 1)) >> SCALE_BITS;
}

static void print_u128(__uint128_t v) {
    if (v == 0) { putchar('0'); return; }
    char buf[48];
    int n = 0;
    while (v > 0) {
        buf[n++] = (char)('0' + (int)(v % 10));
        v /= 10;
    }
    while (n > 0) putchar(buf[--n]);
}

/* ============================================================================
 * 4D Lattice Geometry & Full Hyperoctahedral Group B_4 (order 384)
 * ============================================================================ */

static inline int pack_e(int x0, int x1, int x2, int x3, int d) {
    int a0 = x0 + SHIFT, a1 = x1 + SHIFT, a2 = x2 + SHIFT, a3 = x3 + SHIFT;
    if ((unsigned)a0 >= GRID || (unsigned)a1 >= GRID || (unsigned)a2 >= GRID || (unsigned)a3 >= GRID) {
        fprintf(stderr, "FATAL pack_e out of bounds: %d %d %d %d\n", x0, x1, x2, x3);
        exit(2);
    }
    return (((((a0 << 5) | a1) << 5) | a2) << 5 | a3) * 4 + d;
}

static inline void unpack_e(int eid, int c[4], int *d) {
    *d = eid & 3; eid >>= 2;
    c[3] = (eid & 31) - SHIFT; eid >>= 5;
    c[2] = (eid & 31) - SHIFT; eid >>= 5;
    c[1] = (eid & 31) - SHIFT; eid >>= 5;
    c[0] = (eid & 31) - SHIFT;
}

static inline int plaq_plane(int a, int b) {
    static const int tbl[4][4] = {
        {-1,  0,  1,  2},
        { 0, -1,  3,  4},
        { 1,  3, -1,  5},
        { 2,  4,  5, -1}
    };
    return tbl[a][b];
}

static const int PL_AX[6][2] = {{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}};

static inline int pack_p(int x0, int x1, int x2, int x3, int pl) {
    int a0 = x0 + SHIFT, a1 = x1 + SHIFT, a2 = x2 + SHIFT, a3 = x3 + SHIFT;
    if ((unsigned)a0 >= GRID || (unsigned)a1 >= GRID || (unsigned)a2 >= GRID || (unsigned)a3 >= GRID) {
        fprintf(stderr, "FATAL pack_p out of bounds: %d %d %d %d\n", x0, x1, x2, x3);
        exit(2);
    }
    return (((((a0 << 5) | a1) << 5) | a2) << 5 | a3) * 6 + pl;
}

static inline void unpack_p(int pid, int c[4], int *pl) {
    *pl = pid % 6; pid /= 6;
    c[3] = (pid & 31) - SHIFT; pid >>= 5;
    c[2] = (pid & 31) - SHIFT; pid >>= 5;
    c[1] = (pid & 31) - SHIFT; pid >>= 5;
    c[0] = (pid & 31) - SHIFT;
}

static int edge_plaqs[MAX_EDGES][6];
static uint8_t edge_plaq_d2[MAX_EDGES][6];
static uint8_t edge_valid_interior[MAX_EDGES];
static int plaq_edges_tbl[MAX_PLAQS][4];
static uint8_t plaq_verts[MAX_PLAQS][4][4];
static uint8_t plaq_valid_interior[MAX_PLAQS];

static int B4_perm[384][4];
static int B4_sgn[384][4];
static int B4_pl_map[384][6];

static void init_geom_and_B4(void) {
    memset(edge_valid_interior, 0, sizeof(edge_valid_interior));
    memset(plaq_valid_interior, 0, sizeof(plaq_valid_interior));
    for (int x0 = -SHIFT + 1; x0 < GRID - SHIFT - 1; x0++)
    for (int x1 = -SHIFT + 1; x1 < GRID - SHIFT - 1; x1++)
    for (int x2 = -SHIFT + 1; x2 < GRID - SHIFT - 1; x2++)
    for (int x3 = -SHIFT + 1; x3 < GRID - SHIFT - 1; x3++) {
        for (int d = 0; d < 4; d++) {
            int eid = pack_e(x0, x1, x2, x3, d);
            edge_valid_interior[eid] = 1;
            int idx = 0;
            for (int d2 = 0; d2 < 4; d2++) {
                if (d2 == d) continue;
                int pl = plaq_plane(d, d2);
                edge_plaqs[eid][idx] = pack_p(x0, x1, x2, x3, pl);
                edge_plaq_d2[eid][idx] = (uint8_t)d2;
                idx++;
                int c2[4] = {x0, x1, x2, x3}; c2[d2]--;
                edge_plaqs[eid][idx] = pack_p(c2[0], c2[1], c2[2], c2[3], pl);
                edge_plaq_d2[eid][idx] = (uint8_t)d2;
                idx++;
            }
        }
        for (int pl = 0; pl < 6; pl++) {
            int pid = pack_p(x0, x1, x2, x3, pl);
            plaq_valid_interior[pid] = 1;
            int a = PL_AX[pl][0], b = PL_AX[pl][1];
            int ca[4] = {x0, x1, x2, x3}; ca[a]++;
            int cb[4] = {x0, x1, x2, x3}; cb[b]++;
            plaq_edges_tbl[pid][0] = pack_e(x0, x1, x2, x3, a);
            plaq_edges_tbl[pid][1] = pack_e(x0, x1, x2, x3, b);
            plaq_edges_tbl[pid][2] = pack_e(ca[0], ca[1], ca[2], ca[3], b);
            plaq_edges_tbl[pid][3] = pack_e(cb[0], cb[1], cb[2], cb[3], a);
            int k = 0;
            for (int da = 0; da <= 1; da++)
            for (int db = 0; db <= 1; db++) {
                int v[4] = {x0, x1, x2, x3}; v[a] += da; v[b] += db;
                for (int i = 0; i < 4; i++) plaq_verts[pid][k][i] = (uint8_t)(v[i] + SHIFT);
                k++;
            }
        }
    }
    int op = 0;
    for (int a = 0; a < 4; a++)
    for (int b = 0; b < 4; b++) if (b != a)
    for (int c = 0; c < 4; c++) if (c != a && c != b) {
        int d = 6 - a - b - c;
        int p[4] = {a, b, c, d};
        for (int s = 0; s < 16; s++) {
            for (int i = 0; i < 4; i++) {
                B4_perm[op][i] = p[i];
                B4_sgn[op][i] = ((s >> i) & 1) ? -1 : 1;
            }
            for (int pl = 0; pl < 6; pl++) {
                B4_pl_map[op][pl] = plaq_plane(p[PL_AX[pl][0]], p[PL_AX[pl][1]]);
            }
            op++;
        }
    }
}

/* ============================================================================
 * Certified 160-bit Arb Integer-Ceiling Tables (loaded from stdin)
 * ============================================================================ */

static uint64_t N_w_map[4];
static uint64_t N_wcube_lam12, N_lam;
static uint64_t N_e2a2f, N_e2a2b, N_e2a4, N_e2a6;
static uint64_t N_e2bh[7][7];
static uint64_t N_w1_pow[32], N_wh_pow[32];
static uint64_t N_rlam_pow[21];
static uint64_t N_Rfut_lam[7][7][7][2][2];

static void load_tables_from_stdin(int *mode, int *max_depth, int *keep_per_layer,
                                   uint64_t *prune_thresh, uint64_t *stop_thresh) {
    if (scanf("%d %d %d %" SCNu64 " %" SCNu64, mode, max_depth, keep_per_layer, prune_thresh, stop_thresh) != 5) {
        fprintf(stderr, "FATAL header read\n"); exit(1);
    }
    N_w_map[0] = 0;
    if (scanf("%" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64,
              &N_w_map[1], &N_w_map[2], &N_w_map[3], &N_wcube_lam12, &N_lam) != 5) {
        fprintf(stderr, "FATAL weights read\n"); exit(1);
    }
    if (scanf("%" SCNu64 " %" SCNu64 " %" SCNu64 " %" SCNu64,
              &N_e2a2f, &N_e2a2b, &N_e2a4, &N_e2a6) != 4) {
        fprintf(stderr, "FATAL e2a read\n"); exit(1);
    }
    memset(N_e2bh, 0, sizeof(N_e2bh));
    for (int d = 2; d <= 6; d++) {
        for (int h = 1; h <= d; h++) {
            if (scanf("%" SCNu64, &N_e2bh[d][h]) != 1) {
                fprintf(stderr, "FATAL e2bh read\n"); exit(1);
            }
        }
    }
    for (int i = 0; i < 32; i++) {
        if (scanf("%" SCNu64, &N_w1_pow[i]) != 1) { fprintf(stderr, "FATAL w1_pow\n"); exit(1); }
    }
    for (int i = 0; i < 32; i++) {
        if (scanf("%" SCNu64, &N_wh_pow[i]) != 1) { fprintf(stderr, "FATAL wh_pow\n"); exit(1); }
    }
    for (int i = 0; i <= 20; i++) {
        if (scanf("%" SCNu64, &N_rlam_pow[i]) != 1) { fprintf(stderr, "FATAL rlam_pow\n"); exit(1); }
    }
    /* Initialize sentinel UINT64_MAX so any missing entry triggers immediate abort */
    for (int u = 0; u < 7; u++)
    for (int f = 0; f < 7; f++)
    for (int h0 = 0; h0 < 7; h0++)
    for (int po = 0; po < 2; po++)
    for (int fl = 0; fl < 2; fl++)
        N_Rfut_lam[u][f][h0][po][fl] = UINT64_MAX;

    int n_ent = 0;
    if (scanf("%d", &n_ent) != 1) { fprintf(stderr, "FATAL n_ent\n"); exit(1); }
    for (int i = 0; i < n_ent; i++) {
        int u, f, h0, po, fl;
        uint64_t val;
        if (scanf("%d %d %d %d %d %" SCNu64, &u, &f, &h0, &po, &fl, &val) != 6) {
            fprintf(stderr, "FATAL Rfut entry\n"); exit(1);
        }
        N_Rfut_lam[u][f][h0][po][fl] = val;
    }
}

/* ============================================================================
 * Canonical State & Open-Addressing Hash Table
 * ============================================================================ */

typedef struct {
    uint64_t hash;
    uint64_t W;
    uint64_t H;
    uint8_t D, n_act, n_forb, nc, cbc;
    int fin_e[MAX_FIN];
    int act_pt[MAX_ACT];
    int forb_p[MAX_FORB];
} State;

static inline void sort_ints(int *a, int n) {
    for (int i = 1; i < n; i++) {
        int x = a[i], j = i - 1;
        while (j >= 0 && a[j] > x) { a[j + 1] = a[j]; j--; }
        a[j + 1] = x;
    }
}

static inline void sort_u64(uint64_t *a, int n) {
    for (int i = 1; i < n; i++) {
        uint64_t x = a[i]; int j = i - 1;
        while (j >= 0 && a[j] > x) { a[j + 1] = a[j]; j--; }
        a[j + 1] = x;
    }
}

static void canonicalize(int D, const int *fin_in, int na, const int *act_p, const uint8_t *act_t,
                         int nf, const int *forb_in, State *out) {
    int fc[MAX_FIN][4], fd[MAX_FIN];
    int mn[4] = {99, 99, 99, 99}, mx[4] = {-99, -99, -99, -99};
    for (int i = 0; i < D; i++) {
        unpack_e(fin_in[i], fc[i], &fd[i]);
        for (int a = 0; a < 4; a++) {
            int v0 = fc[i][a];
            int v1 = v0 + (a == fd[i] ? 1 : 0);
            if (v0 < mn[a]) mn[a] = v0;
            if (v1 > mx[a]) mx[a] = v1;
        }
    }
    int spans[4] = {mx[0] - mn[0], mx[1] - mn[1], mx[2] - mn[2], mx[3] - mn[3]};
    int sorted_sp[4] = {spans[0], spans[1], spans[2], spans[3]};
    sort_ints(sorted_sp, 4);

    int ac[MAX_ACT][4], apl[MAX_ACT];
    for (int i = 0; i < na; i++) unpack_p(act_p[i], ac[i], &apl[i]);
    int bc[MAX_FORB][4], bpl[MAX_FORB];
    for (int i = 0; i < nf; i++) unpack_p(forb_in[i], bc[i], &bpl[i]);

    int best_fin[MAX_FIN], best_act[MAX_ACT], best_forb[MAX_FORB];
    int has_best = 0;
    int tmp_fin[MAX_FIN], tmp_act[MAX_ACT], tmp_forb[MAX_FORB];

    for (int op = 0; op < 384; op++) {
        int ok_sp = 1;
        for (int orig = 0; orig < 4; orig++) {
            if (spans[orig] != sorted_sp[B4_perm[op][orig]]) { ok_sp = 0; break; }
        }
        if (!ok_sp) continue;

        int shift[4];
        for (int orig = 0; orig < 4; orig++) {
            int dst = B4_perm[op][orig];
            int sg = B4_sgn[op][orig];
            shift[dst] = (sg > 0) ? -mn[orig] : mx[orig];
        }

        for (int i = 0; i < D; i++) {
            int nc[4];
            for (int orig = 0; orig < 4; orig++) {
                int dst = B4_perm[op][orig];
                nc[dst] = B4_sgn[op][orig] * fc[i][orig] + shift[dst];
            }
            int od = fd[i];
            int nd = B4_perm[op][od];
            if (B4_sgn[op][od] < 0) nc[nd]--;
            tmp_fin[i] = pack_e(nc[0], nc[1], nc[2], nc[3], nd);
        }
        sort_ints(tmp_fin, D);

        int cmp = 0;
        if (has_best) {
            for (int i = 0; i < D; i++) {
                if (tmp_fin[i] != best_fin[i]) { cmp = (tmp_fin[i] < best_fin[i]) ? -1 : 1; break; }
            }
            if (cmp > 0) continue;
        }

        for (int i = 0; i < na; i++) {
            int nc[4];
            for (int orig = 0; orig < 4; orig++) {
                int dst = B4_perm[op][orig];
                nc[dst] = B4_sgn[op][orig] * ac[i][orig] + shift[dst];
            }
            int pl = apl[i];
            int a1 = PL_AX[pl][0], a2 = PL_AX[pl][1];
            if (B4_sgn[op][a1] < 0) nc[B4_perm[op][a1]]--;
            if (B4_sgn[op][a2] < 0) nc[B4_perm[op][a2]]--;
            int npl = B4_pl_map[op][pl];
            tmp_act[i] = (pack_p(nc[0], nc[1], nc[2], nc[3], npl) << 2) | act_t[i];
        }
        sort_ints(tmp_act, na);

        if (has_best && cmp == 0) {
            for (int i = 0; i < na; i++) {
                if (tmp_act[i] != best_act[i]) { cmp = (tmp_act[i] < best_act[i]) ? -1 : 1; break; }
            }
            if (cmp > 0) continue;
        }

        for (int i = 0; i < nf; i++) {
            int nc[4];
            for (int orig = 0; orig < 4; orig++) {
                int dst = B4_perm[op][orig];
                nc[dst] = B4_sgn[op][orig] * bc[i][orig] + shift[dst];
            }
            int pl = bpl[i];
            int a1 = PL_AX[pl][0], a2 = PL_AX[pl][1];
            if (B4_sgn[op][a1] < 0) nc[B4_perm[op][a1]]--;
            if (B4_sgn[op][a2] < 0) nc[B4_perm[op][a2]]--;
            int npl = B4_pl_map[op][pl];
            tmp_forb[i] = pack_p(nc[0], nc[1], nc[2], nc[3], npl);
        }
        sort_ints(tmp_forb, nf);

        if (has_best && cmp == 0) {
            for (int i = 0; i < nf; i++) {
                if (tmp_forb[i] != best_forb[i]) { cmp = (tmp_forb[i] < best_forb[i]) ? -1 : 1; break; }
            }
            if (cmp > 0) continue;
        }

        has_best = 1;
        memcpy(best_fin, tmp_fin, D * sizeof(int));
        memcpy(best_act, tmp_act, na * sizeof(int));
        memcpy(best_forb, tmp_forb, nf * sizeof(int));
    }

    out->D = (uint8_t)D; out->n_act = (uint8_t)na; out->n_forb = (uint8_t)nf;
    memcpy(out->fin_e, best_fin, D * sizeof(int));
    memcpy(out->act_pt, best_act, na * sizeof(int));
    memcpy(out->forb_p, best_forb, nf * sizeof(int));
    uint64_t h = 14695981039346656037ULL;
    h ^= (uint64_t)((D << 16) | (na << 8) | nf); h *= 1099511628211ULL;
    for (int i = 0; i < D; i++)  { h ^= (uint64_t)best_fin[i];  h *= 1099511628211ULL; }
    for (int i = 0; i < na; i++) { h ^= (uint64_t)best_act[i];  h *= 1099511628211ULL; }
    for (int i = 0; i < nf; i++) { h ^= (uint64_t)best_forb[i]; h *= 1099511628211ULL; }
    out->hash = h;
}

static int state_eq(const State *a, const State *b) {
    if (a->hash != b->hash || a->D != b->D || a->n_act != b->n_act ||
        a->n_forb != b->n_forb || a->nc != b->nc || a->cbc != b->cbc) return 0;
    if (memcmp(a->fin_e, b->fin_e, a->D * sizeof(int)) != 0) return 0;
    if (memcmp(a->act_pt, b->act_pt, a->n_act * sizeof(int)) != 0) return 0;
    if (memcmp(a->forb_p, b->forb_p, a->n_forb * sizeof(int)) != 0) return 0;
    return 1;
}

typedef struct {
    State *pool;
    int count, cap;
    int *buckets;
    int nbuckets;
} LayerMap;

static void lmap_init(LayerMap *lm, int init_cap) {
    lm->count = 0; lm->cap = init_cap;
    lm->pool = (State*)malloc((size_t)init_cap * sizeof(State));
    int nb = 1; while (nb < init_cap * 2) nb <<= 1;
    lm->nbuckets = nb;
    lm->buckets = (int*)malloc((size_t)nb * sizeof(int));
    if (!lm->pool || !lm->buckets) { fprintf(stderr, "FATAL OOM\n"); exit(10); }
    memset(lm->buckets, -1, (size_t)nb * sizeof(int));
}

static void lmap_free(LayerMap *lm) {
    free(lm->pool); free(lm->buckets);
    lm->pool = NULL; lm->buckets = NULL; lm->count = 0;
}

static void lmap_grow(LayerMap *lm) {
    lm->cap *= 2;
    lm->pool = (State*)realloc(lm->pool, (size_t)lm->cap * sizeof(State));
    int nb = lm->nbuckets * 2;
    lm->nbuckets = nb;
    free(lm->buckets);
    lm->buckets = (int*)malloc((size_t)nb * sizeof(int));
    if (!lm->pool || !lm->buckets) { fprintf(stderr, "FATAL OOM grow\n"); exit(10); }
    memset(lm->buckets, -1, (size_t)nb * sizeof(int));
    int mask = nb - 1;
    for (int i = 0; i < lm->count; i++) {
        int b = (int)(lm->pool[i].hash & (uint64_t)mask);
        while (lm->buckets[b] != -1) b = (b + 1) & mask;
        lm->buckets[b] = i;
    }
}

static int lmap_add(LayerMap *lm, const State *st) {
    if (lm->count >= lm->cap || lm->count * 2 >= lm->nbuckets) lmap_grow(lm);
    int mask = lm->nbuckets - 1;
    int b = (int)(st->hash & (uint64_t)mask);
    while (lm->buckets[b] != -1) {
        int idx = lm->buckets[b];
        if (state_eq(&lm->pool[idx], st)) {
            /* EXACT BIT-FOR-BIT INTEGER EQUALITY ON H! */
            if (lm->pool[idx].H != st->H) {
                fprintf(stderr, "FATAL BIT-EXACT H MISMATCH ON MERGE: %" PRIu64 " vs %" PRIu64 "\n",
                        lm->pool[idx].H, st->H);
                exit(3);
            }
            lm->pool[idx].W = add_u64_checked(lm->pool[idx].W, st->W);
            return 0;
        }
        b = (b + 1) & mask;
    }
    int idx = lm->count++;
    lm->pool[idx] = *st;
    lm->buckets[b] = idx;
    return 1;
}

static uint8_t p_status[MAX_PLAQS];
static uint8_t e_status[MAX_EDGES];

static int check_cbc_arrays(int D, int na, const int *act_p, const uint8_t *act_t, int nQ, int nc) {
    if (nc || na > 6 || D + nQ > 12) return 0;
    uint8_t t0 = act_t[0];
    for (int i = 1; i < na; i++) if (act_t[i] != t0) return 0;
    int mn[4] = {99, 99, 99, 99}, mx[4] = {-1, -1, -1, -1};
    for (int i = 0; i < na; i++) {
        int pid = act_p[i];
        if (!plaq_valid_interior[pid]) { fprintf(stderr, "FATAL plaq_valid_interior\n"); exit(6); }
        for (int k = 0; k < 4; k++)
        for (int a = 0; a < 4; a++) {
            int v = plaq_verts[pid][k][a];
            if (v < mn[a]) mn[a] = v;
            if (v > mx[a]) mx[a] = v;
        }
    }
    int ax = 0;
    for (int a = 0; a < 4; a++) {
        int sp = mx[a] - mn[a];
        if (sp > 1) return 0;
        if (sp > 0) ax++;
    }
    return ax <= 3;
}

static uint64_t compute_H_int128(int D, int nQ, const int *Q_e, int cbc) {
    uint64_t fac[MAX_Q];
    for (int i = 0; i < nQ; i++) {
        int e = Q_e[i];
        if (!edge_valid_interior[e]) { fprintf(stderr, "FATAL edge_valid_interior\n"); exit(6); }
        int u = 0, f = 0, h0 = 0, odd = 0, d2_0 = -1, d2_1 = -1;
        for (int s = 0; s < 6; s++) {
            int p = edge_plaqs[e][s];
            uint8_t st = p_status[p];
            if (st >= 1 && st <= 3) {
                u++;
                if (st != 1) h0++;
                if (st == 1 || st == 3) odd ^= 1;
                if (u == 1) d2_0 = edge_plaq_d2[e][s];
                else if (u == 2) d2_1 = edge_plaq_d2[e][s];
            } else if (st == 4) f++;
        }
        int fl = (u == 2 && h0 == 0 && d2_0 == d2_1) ? 1 : 0;
        uint64_t v = N_Rfut_lam[u][f][h0][odd][fl];
        if (v == UINT64_MAX) {
            fprintf(stderr, "FATAL missing R_fut_lam entry (%d,%d,%d,%d,%d)\n", u, f, h0, odd, fl);
            exit(8);
        }
        fac[i] = v;
    }
    /* Sort factors ascending so mul_ceil product is 100% invariant under Aut(Z^4) permutations! */
    sort_u64(fac, nQ);
    uint64_t prod_q = SCALE;
    for (int i = 0; i < nQ; i++) {
        prod_q = mul_ceil(prod_q, fac[i]);
    }
    int Emin = cbc ? 12 : 20;
    int rem = Emin - D - nQ;
    if (rem < 0) rem = 0;
    if (rem > 20) { fprintf(stderr, "FATAL rem > 20\n"); exit(7); }
    return mul_ceil(prod_q, N_rlam_pow[rem]);
}

static int cmp_state_desc_int128(const void *pa, const void *pb) {
    const State *a = (const State*)pa, *b = (const State*)pb;
    if (a->cbc != b->cbc) return (int)b->cbc - (int)a->cbc;
    __uint128_t ha = (__uint128_t)a->W * (__uint128_t)a->H;
    __uint128_t hb = (__uint128_t)b->W * (__uint128_t)b->H;
    if (hb > ha) return 1;
    if (hb < ha) return -1;
    return 0;
}

static void run_layered_dag_int128(int max_depth, int keep_per_layer,
                                   uint64_t prune_thresh, uint64_t stop_thresh) {
    LayerMap cur; lmap_init(&cur, 4096);
    __uint128_t pru_h = 0, cl_nc = 0;
    int cubes = 0;

    int e0 = pack_e(0, 0, 0, 0, 0);
    for (int code = 0; code < 4096; code++) {
        int n1 = 0, nE = 0, nO = 0;
        for (int s = 0; s < 6; s++) {
            int t = (code >> (2 * s)) & 3;
            if (t == 1) n1++; else if (t == 2) nE++; else if (t == 3) nO++;
        }
        int d = n1 + nE + nO;
        if (d < 2 || ((n1 + nO) & 1)) continue;
        if (d == 2 && !(n1 == 2 || nE == 2 || nO == 2)) continue;

        int fin_in[1] = {e0}, act_p[6], forb_in[6], Q_e[24];
        uint8_t act_t[6];
        int na = 0, nf = 0, nQ = 0, k1 = 0, kh = 0, d2_0 = -1, d2_1 = -1;
        uint64_t wp = SCALE;
        e_status[e0] = 2;
        for (int s = 0; s < 6; s++) {
            int t = (code >> (2 * s)) & 3, p = edge_plaqs[e0][s];
            if (t > 0) {
                act_p[na] = p; act_t[na] = (uint8_t)t; na++;
                p_status[p] = (uint8_t)t;
                if (t == 1) k1++; else kh++;
                wp = mul_ceil(wp, N_w_map[t]);
                if (na == 1) d2_0 = edge_plaq_d2[e0][s];
                else if (na == 2) d2_1 = edge_plaq_d2[e0][s];
                for (int j = 0; j < 4; j++) {
                    int ee = plaq_edges_tbl[p][j];
                    if (e_status[ee] == 0) { e_status[ee] = 1; Q_e[nQ++] = ee; }
                }
            } else { forb_in[nf++] = p; p_status[p] = 4; }
        }
        int is_flat = (d == 2 && kh == 0 && d2_0 == d2_1);
        uint64_t le = (kh == 0) ? (d == 2 ? (is_flat ? N_e2a2f : N_e2a2b) : (d == 4 ? N_e2a4 : N_e2a6)) : N_e2bh[d][kh];
        uint64_t W0 = mul_ceil(N_lam, le);
        W0 = mul_ceil(W0, wp);
        W0 = mul_ceil(W0, N_w1_pow[10 + 3 * k1]);
        W0 = mul_ceil(W0, N_wh_pow[10 + 3 * kh]);
        int nc = (d > 2 || is_flat) ? 1 : 0;
        int cbc = check_cbc_arrays(1, na, act_p, act_t, nQ, nc);
        uint64_t H0 = compute_H_int128(1, nQ, Q_e, cbc);

        State st;
        canonicalize(1, fin_in, na, act_p, act_t, nf, forb_in, &st);
        st.W = W0; st.H = H0; st.nc = (uint8_t)nc; st.cbc = (uint8_t)cbc;
        lmap_add(&cur, &st);

        for (int i = 0; i < na; i++) p_status[act_p[i]] = 0;
        for (int i = 0; i < nf; i++) p_status[forb_in[i]] = 0;
        e_status[e0] = 0;
        for (int i = 0; i < nQ; i++) e_status[Q_e[i]] = 0;
    }

    __uint128_t best_F = ((__uint128_t)1 << 120);
    int best_D = 0, last_D = 0, last_states = 0;
    __uint128_t best_act = 0, best_pru = 0, best_cl = 0;
    long long tot_merges_all = 0, tot_children_all = 0;

    for (int D = 1; D <= max_depth; D++) {
        qsort(cur.pool, (size_t)cur.count, sizeof(State), cmp_state_desc_int128);
        __uint128_t act_tot = 0;
        for (int i = 0; i < cur.count; i++) {
            act_tot += mul_ceil_128(cur.pool[i].W, cur.pool[i].H);
        }
        __uint128_t F_tot = (__uint128_t)N_wcube_lam12 + cl_nc + pru_h + act_tot;
        if (F_tot < best_F) {
            best_F = F_tot; best_D = D;
            best_act = act_tot; best_pru = pru_h; best_cl = cl_nc;
        }
        last_D = D; last_states = cur.count;
        if ((stop_thresh > 0 && F_tot <= (__uint128_t)stop_thresh) || D == max_depth) break;

        int expand_n = cur.count < keep_per_layer ? cur.count : keep_per_layer;
        for (int i = expand_n; i < cur.count; i++) {
            pru_h += mul_ceil_128(cur.pool[i].W, cur.pool[i].H);
        }

        LayerMap nxt; lmap_init(&nxt, expand_n * 4 < 4096 ? 4096 : expand_n * 4);
        for (int idx = 0; idx < expand_n; idx++) {
            State *nd = &cur.pool[idx];
            __uint128_t nd_h = mul_ceil_128(nd->W, nd->H);
            if (!nd->cbc && nd_h < (__uint128_t)prune_thresh) { pru_h += nd_h; continue; }
            if (nd->D >= MAX_FIN - 1 || nd->n_act >= MAX_ACT - 6 || nd->n_forb >= MAX_FORB - 6) {
                pru_h += nd_h; continue;
            }
            int act_p[MAX_ACT]; uint8_t act_t[MAX_ACT];
            for (int i = 0; i < nd->n_act; i++) {
                act_p[i] = nd->act_pt[i] >> 2;
                act_t[i] = (uint8_t)(nd->act_pt[i] & 3);
                p_status[act_p[i]] = act_t[i];
            }
            for (int i = 0; i < nd->n_forb; i++) p_status[nd->forb_p[i]] = 4;
            for (int i = 0; i < nd->D; i++) e_status[nd->fin_e[i]] = 2;
            int Q_e[MAX_Q], nQ = 0;
            for (int i = 0; i < nd->n_act; i++) {
                if (!plaq_valid_interior[act_p[i]]) { fprintf(stderr, "FATAL plaq_valid\n"); exit(6); }
                for (int j = 0; j < 4; j++) {
                    int ee = plaq_edges_tbl[act_p[i]][j];
                    if (e_status[ee] == 0) {
                        if (nQ >= MAX_Q) { fprintf(stderr, "FATAL Q overflow\n"); exit(7); }
                        e_status[ee] = 1; Q_e[nQ++] = ee;
                    }
                }
            }
            if (nQ >= MAX_Q - 18) {
                pru_h += nd_h;
                for (int i = 0; i < nd->n_act; i++) p_status[act_p[i]] = 0;
                for (int i = 0; i < nd->n_forb; i++) p_status[nd->forb_p[i]] = 0;
                for (int i = 0; i < nd->D; i++) e_status[nd->fin_e[i]] = 0;
                for (int i = 0; i < nQ; i++) e_status[Q_e[i]] = 0;
                continue;
            }

            int best_i = -1, best_c = 99, best_u = -1, best_e = 99999999;
            for (int i = 0; i < nQ; i++) {
                int e = Q_e[i];
                if (!edge_valid_interior[e]) { fprintf(stderr, "FATAL edge_valid\n"); exit(6); }
                int u = 0, c = 0;
                for (int s = 0; s < 6; s++) {
                    uint8_t st = p_status[edge_plaqs[e][s]];
                    if (st >= 1 && st <= 3) u++; else if (st == 0) c++;
                }
                if (best_i < 0 || c < best_c || (c == best_c && (u > best_u || (u == best_u && e < best_e)))) {
                    best_i = i; best_c = c; best_u = u; best_e = e;
                }
            }
            int e = best_e;
            int act_d2[6], free_p[6], free_d2[6];
            int u = 0, c = 0, h0 = 0, base_odd = 0, base_t0 = 0;
            for (int s = 0; s < 6; s++) {
                int p = edge_plaqs[e][s];
                uint8_t st = p_status[p];
                if (st >= 1 && st <= 3) {
                    act_d2[u] = edge_plaq_d2[e][s];
                    if (u == 0) base_t0 = st;
                    if (st != 1) h0++;
                    if (st == 1 || st == 3) base_odd ^= 1;
                    u++;
                } else if (st == 0) { free_p[c] = p; free_d2[c] = edge_plaq_d2[e][s]; c++; }
            }
            int u1 = u - h0;
            int n_ch = 1 << (2 * c);
            e_status[e] = 2;

            int fin_ch[MAX_FIN]; memcpy(fin_ch, nd->fin_e, (size_t)nd->D * sizeof(int)); fin_ch[nd->D] = e;
            int forb_ch[MAX_FORB]; memcpy(forb_ch, nd->forb_p, (size_t)nd->n_forb * sizeof(int));

            for (int code = 0; code < n_ch; code++) {
                int k1 = 0, kh = 0, add_odd = 0, first_t = 0, first_d2 = -1;
                uint64_t wp = SCALE;
                for (int s = 0; s < c; s++) {
                    int t = (code >> (2 * s)) & 3;
                    if (t > 0) {
                        if (t == 1) k1++; else kh++;
                        wp = mul_ceil(wp, N_w_map[t]);
                        if (t == 1 || t == 3) add_odd ^= 1;
                        if (first_t == 0) { first_t = t; first_d2 = free_d2[s]; }
                    }
                }
                int k = k1 + kh, d = u + k;
                if (d < 2 || ((base_odd ^ add_odd) & 1)) continue;
                int h_tot = h0 + kh;
                if (d == 2 && h_tot > 0) {
                    if (h0 == 0) continue;
                    if (u == 1 && first_t != base_t0) continue;
                }
                int is_flat = 0; uint64_t le;
                if (h_tot == 0 && d == 2) {
                    int d2_1 = (k == 0) ? act_d2[1] : first_d2;
                    is_flat = (act_d2[0] == d2_1);
                    le = is_flat ? N_e2a2f : N_e2a2b;
                } else if (h_tot == 0) le = (d == 4) ? N_e2a4 : N_e2a6;
                else le = N_e2bh[d][h_tot];

                uint64_t W_new = mul_ceil(nd->W, N_lam);
                W_new = mul_ceil(W_new, le);
                W_new = mul_ceil(W_new, wp);
                W_new = mul_ceil(W_new, N_w1_pow[10 + 3 * k1 - u1]);
                W_new = mul_ceil(W_new, N_wh_pow[10 + 3 * kh - h0]);

                int na_c = nd->n_act, nf_c = nd->n_forb;
                int add_Q[18], n_addQ = 0;
                for (int s = 0; s < c; s++) {
                    int t = (code >> (2 * s)) & 3, p = free_p[s];
                    if (t > 0) {
                        act_p[na_c] = p; act_t[na_c] = (uint8_t)t; na_c++;
                        p_status[p] = (uint8_t)t;
                        if (!plaq_valid_interior[p]) { fprintf(stderr, "FATAL plaq_valid add\n"); exit(6); }
                        for (int j = 0; j < 4; j++) {
                            int ee = plaq_edges_tbl[p][j];
                            if (e_status[ee] == 0) { e_status[ee] = 1; add_Q[n_addQ++] = ee; }
                        }
                    } else { forb_ch[nf_c++] = p; p_status[p] = 4; }
                }

                int Q_ch[MAX_Q], nQ_c = 0;
                for (int i = 0; i < nQ; i++) if (i != best_i) Q_ch[nQ_c++] = Q_e[i];
                for (int i = 0; i < n_addQ; i++) Q_ch[nQ_c++] = add_Q[i];

                if (nQ_c == 0) {
                    if (nd->D + 1 == 12 && na_c == 6) {
                        /* Hard algebraic verification: MUST be monochromatic bent unit 3-cube */
                        if (!nd->cbc || nd->nc || d != 2 || is_flat) {
                            fprintf(stderr, "FATAL non-cube closed at D=12, na=6\n"); exit(4);
                        }
                        uint8_t t0 = act_t[0];
                        for (int i = 1; i < 6; i++) {
                            if (act_t[i] != t0) { fprintf(stderr, "FATAL non-mono cube\n"); exit(4); }
                        }
                        cubes++;
                    } else {
                        cl_nc += (__uint128_t)W_new;
                    }
                } else {
                    int nc_c = (nd->nc || d > 2 || is_flat) ? 1 : 0;
                    int cbc_c = nd->cbc ? check_cbc_arrays(nd->D + 1, na_c, act_p, act_t, nQ_c, nc_c) : 0;
                    uint64_t H_c = compute_H_int128(nd->D + 1, nQ_c, Q_ch, cbc_c);
                    __uint128_t h_c = mul_ceil_128(W_new, H_c);
                    if (!cbc_c && h_c < (__uint128_t)prune_thresh) {
                        pru_h += h_c;
                    } else {
                        State st;
                        canonicalize(nd->D + 1, fin_ch, na_c, act_p, act_t, nf_c, forb_ch, &st);
                        st.W = W_new; st.H = H_c; st.nc = (uint8_t)nc_c; st.cbc = (uint8_t)cbc_c;
                        tot_children_all++;
                        if (!lmap_add(&nxt, &st)) tot_merges_all++;
                    }
                }

                for (int s = 0; s < c; s++) p_status[free_p[s]] = 0;
                for (int i = 0; i < n_addQ; i++) e_status[add_Q[i]] = 0;
            }

            for (int i = 0; i < nd->n_act; i++) p_status[act_p[i]] = 0;
            for (int i = 0; i < nd->n_forb; i++) p_status[nd->forb_p[i]] = 0;
            for (int i = 0; i < nd->D; i++) e_status[nd->fin_e[i]] = 0;
            for (int i = 0; i < nQ; i++) e_status[Q_e[i]] = 0;
        }
        lmap_free(&cur);
        cur = nxt;
    }
    lmap_free(&cur);

    printf("{\"mode\":0,\"scale_bits\":%d,\"best_D\":%d,\"last_D\":%d,\"last_states\":%d,\"cubes\":%d,"
           "\"tot_children\":%lld,\"tot_merges\":%lld,\"N_F\":",
           SCALE_BITS, best_D, last_D, last_states, cubes, tot_children_all, tot_merges_all);
    print_u128(best_F);
    printf(",\"N_act\":"); print_u128(best_act);
    printf(",\"N_pru\":"); print_u128(best_pru);
    printf(",\"N_cl\":");  print_u128(best_cl);
    printf("}\n");
}

static void audit_3cubes_exact_int128(void) {
    LayerMap cur; lmap_init(&cur, 256);
    int e0 = pack_e(0, 0, 0, 0, 0);
    for (int code = 0; code < 4096; code++) {
        int n1 = 0, nE = 0, nO = 0;
        for (int s = 0; s < 6; s++) {
            int t = (code >> (2 * s)) & 3;
            if (t == 1) n1++; else if (t == 2) nE++; else if (t == 3) nO++;
        }
        int d = n1 + nE + nO;
        if (d != 2 || !(n1 == 2 || nE == 2 || nO == 2)) continue;
        int fin_in[1] = {e0}, act_p[6], forb_in[6], Q_e[24]; uint8_t act_t[6];
        int na = 0, nf = 0, nQ = 0, k1 = 0, kh = 0, d2_0 = -1, d2_1 = -1;
        uint64_t wp = SCALE;
        e_status[e0] = 2;
        for (int s = 0; s < 6; s++) {
            int t = (code >> (2 * s)) & 3, p = edge_plaqs[e0][s];
            if (t > 0) {
                act_p[na] = p; act_t[na] = (uint8_t)t; na++; p_status[p] = (uint8_t)t;
                if (t == 1) k1++; else kh++; wp = mul_ceil(wp, N_w_map[t]);
                if (na == 1) d2_0 = edge_plaq_d2[e0][s]; else if (na == 2) d2_1 = edge_plaq_d2[e0][s];
                for (int j = 0; j < 4; j++) {
                    int ee = plaq_edges_tbl[p][j];
                    if (e_status[ee] == 0) { e_status[ee] = 1; Q_e[nQ++] = ee; }
                }
            } else { forb_in[nf++] = p; p_status[p] = 4; }
        }
        if (d2_0 != d2_1) {
            uint64_t le = (kh == 0) ? N_e2a2b : N_e2bh[2][2];
            uint64_t W0 = mul_ceil(N_lam, le);
            W0 = mul_ceil(W0, wp);
            W0 = mul_ceil(W0, N_w1_pow[10 + 3 * k1]);
            W0 = mul_ceil(W0, N_wh_pow[10 + 3 * kh]);
            State st; canonicalize(1, fin_in, na, act_p, act_t, nf, forb_in, &st);
            st.W = W0; st.H = SCALE; st.nc = 0; st.cbc = 1;
            lmap_add(&cur, &st);
        }
        for (int i = 0; i < na; i++) p_status[act_p[i]] = 0;
        for (int i = 0; i < nf; i++) p_status[forb_in[i]] = 0;
        e_status[e0] = 0; for (int i = 0; i < nQ; i++) e_status[Q_e[i]] = 0;
    }
    __uint128_t got_tot = 0;
    int got_leaves = 0;
    for (int D = 1; D <= 12; D++) {
        LayerMap nxt; lmap_init(&nxt, 256);
        for (int idx = 0; idx < cur.count; idx++) {
            State *nd = &cur.pool[idx];
            int act_p[MAX_ACT]; uint8_t act_t[MAX_ACT];
            for (int i = 0; i < nd->n_act; i++) { act_p[i] = nd->act_pt[i] >> 2; act_t[i] = (uint8_t)(nd->act_pt[i] & 3); p_status[act_p[i]] = act_t[i]; }
            for (int i = 0; i < nd->n_forb; i++) p_status[nd->forb_p[i]] = 4;
            for (int i = 0; i < nd->D; i++) e_status[nd->fin_e[i]] = 2;
            int Q_e[MAX_Q], nQ = 0;
            for (int i = 0; i < nd->n_act; i++)
                for (int j = 0; j < 4; j++) { int ee = plaq_edges_tbl[act_p[i]][j]; if (e_status[ee] == 0) { e_status[ee] = 1; Q_e[nQ++] = ee; } }
            int best_i = -1, best_c = 99, best_u = -1, best_e = 99999999;
            for (int i = 0; i < nQ; i++) {
                int e = Q_e[i], u = 0, c = 0;
                for (int s = 0; s < 6; s++) { uint8_t stp = p_status[edge_plaqs[e][s]]; if (stp >= 1 && stp <= 3) u++; else if (stp == 0) c++; }
                if (best_i < 0 || c < best_c || (c == best_c && (u > best_u || (u == best_u && e < best_e)))) { best_i = i; best_c = c; best_u = u; best_e = e; }
            }
            int e = best_e, act_d2[6], free_p[6], free_d2[6], u = 0, c = 0, h0 = 0, base_odd = 0, base_t0 = 0;
            for (int s = 0; s < 6; s++) {
                int p = edge_plaqs[e][s]; uint8_t stp = p_status[p];
                if (stp >= 1 && stp <= 3) { act_d2[u] = edge_plaq_d2[e][s]; if (u == 0) base_t0 = stp; if (stp != 1) h0++; if (stp == 1 || stp == 3) base_odd ^= 1; u++; }
                else if (stp == 0) { free_p[c] = p; free_d2[c] = edge_plaq_d2[e][s]; c++; }
            }
            int u1 = u - h0, n_ch = 1 << (2 * c); e_status[e] = 2;
            int fin_ch[MAX_FIN]; memcpy(fin_ch, nd->fin_e, (size_t)nd->D * sizeof(int)); fin_ch[nd->D] = e;
            int forb_ch[MAX_FORB]; memcpy(forb_ch, nd->forb_p, (size_t)nd->n_forb * sizeof(int));
            for (int code = 0; code < n_ch; code++) {
                int k1 = 0, kh = 0, aodd = 0, ft = 0, fd2 = -1; uint64_t wp = SCALE;
                for (int s = 0; s < c; s++) {
                    int t = (code >> (2 * s)) & 3;
                    if (t > 0) { if (t == 1) k1++; else kh++; wp = mul_ceil(wp, N_w_map[t]); if (t == 1 || t == 3) aodd ^= 1; if (ft == 0) { ft = t; fd2 = free_d2[s]; } }
                }
                int k = k1 + kh, d = u + k;
                if (d != 2 || ((base_odd ^ aodd) & 1)) continue;
                int h_tot = h0 + kh;
                if (h_tot > 0 && (h0 == 0 || (u == 1 && ft != base_t0))) continue;
                int d2_1 = (k == 0) ? act_d2[1] : fd2;
                if (act_d2[0] == d2_1) continue;
                uint64_t le = (h_tot == 0) ? N_e2a2b : N_e2bh[2][2];
                uint64_t Wn = mul_ceil(nd->W, N_lam);
                Wn = mul_ceil(Wn, le);
                Wn = mul_ceil(Wn, wp);
                Wn = mul_ceil(Wn, N_w1_pow[10 + 3 * k1 - u1]);
                Wn = mul_ceil(Wn, N_wh_pow[10 + 3 * kh - h0]);
                int na_c = nd->n_act, nf_c = nd->n_forb, add_Q[18], n_addQ = 0;
                for (int s = 0; s < c; s++) {
                    int t = (code >> (2 * s)) & 3, p = free_p[s];
                    if (t > 0) {
                        act_p[na_c] = p; act_t[na_c] = (uint8_t)t; na_c++; p_status[p] = (uint8_t)t;
                        for (int j = 0; j < 4; j++) { int ee = plaq_edges_tbl[p][j]; if (e_status[ee] == 0) { e_status[ee] = 1; add_Q[n_addQ++] = ee; } }
                    } else { forb_ch[nf_c++] = p; p_status[p] = 4; }
                }
                int Q_ch[MAX_Q], nQ_c = 0;
                for (int i = 0; i < nQ; i++) if (i != best_i) Q_ch[nQ_c++] = Q_e[i];
                for (int i = 0; i < n_addQ; i++) Q_ch[nQ_c++] = add_Q[i];
                if (nQ_c == 0) {
                    if (nd->D + 1 == 12 && na_c == 6) { got_tot += (__uint128_t)Wn; got_leaves++; }
                } else if (check_cbc_arrays(nd->D + 1, na_c, act_p, act_t, nQ_c, 0)) {
                    State st; canonicalize(nd->D + 1, fin_ch, na_c, act_p, act_t, nf_c, forb_ch, &st);
                    st.W = Wn; st.H = SCALE; st.nc = 0; st.cbc = 1;
                    lmap_add(&nxt, &st);
                }
                for (int s = 0; s < c; s++) p_status[free_p[s]] = 0;
                for (int i = 0; i < n_addQ; i++) e_status[add_Q[i]] = 0;
            }
            for (int i = 0; i < nd->n_act; i++) p_status[act_p[i]] = 0;
            for (int i = 0; i < nd->n_forb; i++) p_status[nd->forb_p[i]] = 0;
            for (int i = 0; i < nd->D; i++) e_status[nd->fin_e[i]] = 0;
            for (int i = 0; i < nQ; i++) e_status[Q_e[i]] = 0;
        }
        lmap_free(&cur); cur = nxt;
    }
    lmap_free(&cur);
    printf("{\"mode\":1,\"scale_bits\":%d,\"got_leaves\":%d,\"N_got_cubes\":", SCALE_BITS, got_leaves);
    print_u128(got_tot);
    printf("}\n");
}

int main(void) {
    init_geom_and_B4();
    int mode = 0, max_depth = 10, keep_per_layer = 50000;
    uint64_t prune_thresh = 0, stop_thresh = 0;
    load_tables_from_stdin(&mode, &max_depth, &keep_per_layer, &prune_thresh, &stop_thresh);
    if (mode == 1) {
        audit_3cubes_exact_int128();
    } else {
        run_layered_dag_int128(max_depth, keep_per_layer, prune_thresh, stop_thresh);
    }
    return 0;
}
