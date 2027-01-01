/*
 * Wave 28 (Route C — Pillar 4):
 *   ZERO-FLOAT-TRUST __uint128_t PARALLEL FLAT-VS-BENT MULTI-STAR-CAPS PREFIX TREE
 *   (SCALE = 2^55, exact flat-vs-bent star geometry, optional frontier active vertices,
 *    deterministic root-subtree std::thread parallelism, strict NDEBUG guard)
 *
 * Extends prefix_tree_w28_int128.cpp with disjoint multi-star cap multiplication
 * (WILSON_STAR_CAPS.md §§3-4) upgraded with:
 *   1. Exact flat-vs-bent degree-2 geometry tracking INSIDE every vertex star solve(G):
 *      both local moves (g[2,1] = 1 vs g[2,0] = 2^{1/6}) and local caps future[a][f][flat]
 *      retain exact coplanar-opposite geometry using an injective 128-bit cache key!
 *   2. Optional frontier active-vertex inspection (--frontier 1): also evaluates disjoint
 *      stars centered at active-link endpoints (n <= 8) having u >= 2 or f >= 1!
 *   3. Deterministic root-level std::thread parallelism (--threads N): summed in strict
 *      index order 0..M-1 (100% bit-for-bit identical to --threads 1!).
 *
 * Strictly inside route_c_crossover/. ZERO floating-point variables, ZERO <cmath>.
 */
#if defined(NDEBUG)
#error "Wave 28 star_caps_flatbent_w28_int128.cpp requires assertions enabled"
#endif

#include <algorithm>
#include <atomic>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <memory>
#include <thread>
#include <vector>

namespace {

using U = unsigned long long;
using W = __uint128_t;
using Byte = unsigned char;
static_assert(sizeof(U) == 8, "64-bit unsigned long long required");

constexpr int B = 55;
constexpr U ONE = 1ULL << B;
constexpr U LIMIT = 1ULL << 63;

inline U mul_up(U x, U y) {
    W r = (W(x) * W(y) + W(ONE - 1ULL)) >> B;
    assert(r < W(LIMIT));
    return static_cast<U>(r);
}

inline U add_chk(U x, U y) {
    assert(x < LIMIT && y < LIMIT && x + y < LIMIT);
    return x + y;
}

inline U from_wide_up(W r) {
    assert(r < (W(1) << 125));
    r = (r + W(ONE - 1ULL)) >> B;
    assert(r < W(LIMIT));
    return static_cast<U>(r);
}

constexpr int MAX_D = 26;
constexpr int MAX_Q = 18 + 14 * MAX_D + 16;
constexpr int SITES = 1 << 24;
constexpr int ORIGIN = 32 * (1 + 64 + 4096 + 262144);
constexpr int CBIT = 20; // 1M entries (~24 MB) per worker thread

inline constexpr int stride(int i) { return 1 << (6 * i); }
inline int popcnt(unsigned n) { return __builtin_popcount(n); }

inline int plane_id(int i, int j) {
    static constexpr int M[4][4] = {
        {-1, 0, 1, 2},
        {0, -1, 3, 4},
        {1, 3, -1, 5},
        {2, 4, 5, -1},
    };
    return M[i][j];
}

// Read-only global tables populated once before worker threads spawn.
U g_price[128][7][7][7][2] = {};
bool g_seen[128][7][2] = {};
U g_future[128][7][2] = {};
U g_tau = 0;
int g_depth = 0;
U g_floorval = 0;
int g_mode = 2;
bool g_use_flat_star = true;
bool g_use_frontier = false;

constexpr Byte INC_LUT[4] = {0, 1, 9, 9};
inline int incr_token(int a, int t) { return (a + INC_LUT[t]) ^ ((t & 1) << 6); }

struct Move {
    U w;
    int code;
};

struct MoveList {
    std::vector<Move> moves;
};

constexpr int LIST_SIZE = 128 * 7 * 64;
MoveList g_lists[LIST_SIZE];
bool g_list_ready[LIST_SIZE] = {};

inline int list_key(int a, int c, int fm) {
    assert(0 <= a && a < 128 && 0 <= c && c <= 6 && 0 <= fm && fm < 64);
    return (a * 7 + c) * 64 + fm;
}

int pair_key_root(int code) {
    int r[3];
    for (int i = 0; i < 3; ++i) {
        int u = code & 3;
        int v = (code >> 2) & 3;
        code >>= 4;
        r[i] = std::min(u, v) + 4 * std::max(u, v);
    }
    std::sort(r, r + 3);
    return r[0] + 16 * r[1] + 256 * r[2];
}

void build_list(int a, int c, int fm) {
    const int key = list_key(a, c, fm);
    if (g_list_ready[key]) return;
    g_list_ready[key] = true;
    auto& lst = g_lists[key];
    const int n = 1 << (2 * c);
    U root_acc[4096] = {};
    for (int k = 0; k < n; ++k) {
        int i = 0, j = 0, z = 0, aim = 0;
        for (int t = 0; t < c; ++t) {
            const int b = (k >> (2 * t)) & 3;
            i += (b == 1);
            j += (b == 2);
            z += (b == 3);
            if (b == 1) aim |= (1 << t);
        }
        int flat = 0;
        if (a == 0 && i == 2) flat = (pair_key_root(k) == (5 << 8)) ? 1 : 0;
        if ((a & 7) == 1 && i == 1) flat = (fm & aim) ? 1 : 0;
        if ((a & 7) == 2 && i == 0) flat = fm;
        const U v = g_price[a][i][j][z][flat];
        if (!v) continue;
        if (a == 0) {
            const int m = pair_key_root(k);
            root_acc[m] = add_chk(root_acc[m], v);
        } else {
            lst.moves.push_back({v, k});
        }
    }
    if (a == 0) {
        for (int k = 0; k < n; ++k) {
            if (root_acc[k]) lst.moves.push_back({root_acc[k], k});
        }
    }
    assert(lst.moves.size() <= 4096);
    for (const auto& m : lst.moves) assert(m.w < 4 * ONE);
    std::sort(lst.moves.begin(), lst.moves.end(), [](const Move& x, const Move& y) {
        return x.w > y.w || (x.w == y.w && x.code < y.code);
    });
}

void precompute_all_lists() {
    build_list(0, 6, 0);
    for (int u = 1; u <= 6; ++u) {
        for (int h = 0; h <= u; ++h) {
            for (int p = 0; p < 2; ++p) {
                if (h == 0 && p != (u & 1)) continue;
                const int a = u + 8 * h + 64 * p;
                for (int c = 0; c <= 6 - u; ++c) {
                    if (u == 1) {
                        build_list(a, c, 0);
                        for (int bit = 0; bit < c; ++bit) build_list(a, c, 1 << bit);
                    } else if (u == 2) {
                        build_list(a, c, 0);
                        build_list(a, c, 1);
                    } else {
                        build_list(a, c, 0);
                    }
                }
            }
        }
    }
}

void load_input() {
    int b = 0, n = 0;
    assert(std::scanf("%d%d%llu%llu%d%d", &b, &g_depth, &g_tau, &g_floorval, &g_mode, &n) == 6);
    assert(b == B && g_depth >= 1 && g_depth <= MAX_D && g_tau > 0 && g_tau <= ONE && n > 0);
    assert(g_floorval < ONE && (g_mode == 1 || g_mode == 2));
    while (n--) {
        int a = 0, i = 0, j = 0, k = 0, f = 0;
        U w = 0;
        assert(std::scanf("%d%d%d%d%d%llu", &a, &i, &j, &k, &f, &w) == 6);
        assert(0 <= a && a < 128 && 0 <= i && 0 <= j && 0 <= k && i + j + k + (a & 7) <= 6);
        assert(0 <= f && f < 2 && !g_price[a][i][j][k][f] && w > 0);
        g_price[a][i][j][k][f] = w;
    }
    assert(std::scanf("%d", &n) == 1 && n > 0);
    while (n--) {
        int a = 0, f = 0, g = 0;
        U w = 0;
        assert(std::scanf("%d%d%d%llu", &a, &f, &g, &w) == 4);
        assert(0 < a && a < 128 && 0 <= f && f + (a & 7) <= 6 && 0 <= g && g < 2 && w <= g_tau);
        assert(!g_seen[a][f][g]);
        g_seen[a][f][g] = true;
        g_future[a][f][g] = w;
    }
    precompute_all_lists();
}

struct Edge {
    Byte a, f, g;
};

inline Edge edge_after(Edge cur, int t, int dir) {
    const int u = cur.a & 7;
    if (!t) {
        cur.f++;
    } else {
        cur.a = static_cast<Byte>(incr_token(cur.a, t));
        cur.g = static_cast<Byte>(u == 0 ? dir : (u == 1 && cur.g == dir));
    }
    assert((cur.a & 7) + cur.f <= 6);
    return cur;
}

inline U edge_cap(Edge c) {
    if (!c.a) return ONE;
    const int flat = ((c.a & 7) == 2 && c.g) ? 1 : 0;
    assert(g_seen[c.a][c.f][flat]);
    return g_future[c.a][c.f][flat];
}

inline U local_cap(int a, int n_free, int geom) {
    if (!a) return ONE;
    const int f = 6 - (a & 7) - n_free;
    const int flat = (g_use_flat_star && (a & 7) == 2 && ((a >> 3) & 7) == 0 && geom == 1) ? 1 : 0;
    assert(a < 128 && 0 <= f && f <= 5 && g_seen[a][f][flat]);
    return g_future[a][f][flat];
}

struct Slot {
    int face;
    int id[3];
    Edge was[3];
    Edge now[4][3];
    int dir[3];
    U bound[4];
};

struct StarGraph {
    Byte a[8];
    Byte f[8];
    Byte g[8]; // exact geometry: if h==0 && u==1: axis 0..3; if h==0 && u==2: flat 0..1; else 0
};

struct Cache128 {
    U klo;
    U khi;
    U val;
};

struct StarCand {
    int site;
    int dep;
    U ratio;
};

struct DepthStats {
    U hits[MAX_D + 1] = {};
    U cheapest[MAX_D + 1] = {};
    U skipped[MAX_D + 1] = {};
    U cutcalls[MAX_D + 1] = {};
    U prior[MAX_D + 1] = {};
    U aftercost[MAX_D + 1] = {};
};

inline int ed_at(int x, int i) { return 4 * (x - (i & 1) * stride(i >> 1)) + (i >> 1); }
inline int slot_at(int x, int i, int j) {
    return 6 * (x - (i & 1) * stride(i >> 1) - (j & 1) * stride(j >> 1)) + plane_id(i >> 1, j >> 1);
}

struct Workspace {
    std::vector<Edge> edges;
    std::vector<Byte> faces;
    std::vector<Byte> level;
    std::vector<Byte> touch;
    std::vector<Byte> visited;
    std::vector<Cache128> tbl;
    int active[MAX_Q] = {};
    int fin[MAX_D + 2] = {};

    Workspace()
        : edges(4 * SITES, Edge{0, 0, 0}),
          faces(6 * SITES, 0),
          level(SITES, 0),
          touch(4 * SITES, 0),
          visited(SITES, 0),
          tbl(1ULL << CBIT, Cache128{0ULL, 0ULL, 0ULL}) {}

    int collect_slots(int e, Slot* s, int& fm) const {
        const int site = e / 4;
        const int i = e & 3;
        for (int j = 0; j < 4; ++j) {
            const int t = (site / stride(j)) & 63;
            assert(2 < t && t < 61);
        }
        int k = 0;
        const Edge cur = edges[e];
        fm = ((cur.a & 7) == 2 && cur.g) ? 1 : 0;
        for (int j = 0; j < 4; ++j) {
            if (j == i) continue;
            const int pl = plane_id(i, j);
            for (int neg = 0; neg < 2; ++neg) {
                const int x = site - neg * stride(j);
                const int p = x * 6 + pl;
                if (faces[p]) continue;
                Slot& q = s[k];
                q.face = p;
                q.id[0] = x * 4 + j;
                q.id[1] = (x + stride(i)) * 4 + j;
                q.id[2] = (x + (1 - neg) * stride(j)) * 4 + i;
                q.dir[0] = q.dir[1] = i;
                q.dir[2] = j;
                if ((cur.a & 7) == 1 && cur.g == j) fm |= (1 << k);
                ++k;
            }
        }
        assert(k + (cur.a & 7) + cur.f == 6);
        return k;
    }

    void prep_slot(Slot& s) const {
        for (int j = 0; j < 3; ++j) s.was[j] = edges[s.id[j]];
        for (int t = 0; t < 4; ++t) {
            U v = ONE;
            for (int j = 0; j < 3; ++j) {
                const Edge e = s.now[t][j] = edge_after(s.was[j], t, s.dir[j]);
                v = mul_up(v, edge_cap(e));
            }
            s.bound[t] = v;
        }
    }

    int choose_active(int q) const {
        int best = -1;
        int best_score = 999999;
        for (int i = 0; i < q; ++i) {
            const int e = active[i];
            const Edge v = edges[e];
            const int u = v.a & 7;
            int x = level[e / 4];
            int y = level[e / 4 + stride(e & 3)];
            if (x < y) std::swap(x, y);
            const int s = (g_mode == 1) ? (512 * (6 - u - v.f) - 64 * u - 8 * x - y)
                                        : (512 * (6 - u - v.f) - 64 * x - 8 * y - u);
            if (s < best_score || (s == best_score && e < active[best])) {
                best_score = s;
                best = i;
            }
        }
        return best;
    }

    U solve_star(StarGraph g) {
        U base = ONE;
        U ind = ONE;
        int idx[8];
        int score[8];
        int n = 0;
        bool needed = false;
        for (int i = 0; i < 8; ++i) {
            const int a = g.a[i];
            const int c = popcnt(g.f[i]);
            if (!c) {
                if (a) base = mul_up(base, local_cap(a, 0, g.g[i]));
                continue;
            }
            if (a) {
                needed = true;
                ind = mul_up(ind, local_cap(a, c, g.g[i]));
            }
            score[i] = (a ? 0 : 65536) + c * 256 + a;
            int m = n++;
            while (m && score[i] < score[idx[m - 1]]) {
                idx[m] = idx[m - 1];
                --m;
            }
            idx[m] = i;
        }
        assert(n <= 8);
        if (!base || !ind || !needed) return mul_up(base, ind);

        // Canonicalize axis labels (0..3 -> 0..3) and erase dead u==1 geometry!
        // A u==1, h==0 node v's axis gv can ONLY ever form a flat pair if some neighbor
        // j in g.f[v] has (j >> 1) == gv; otherwise gv is dead (mapped to 0 with flag bit 0).
        int ax_map[4] = {-1, -1, -1, -1};
        int next_ax = 0;
        auto canon_ax = [&](int ax) -> int {
            if (ax_map[ax] < 0) ax_map[ax] = next_ax++;
            return ax_map[ax];
        };

        // Build injective 128-bit cache key (klo, khi).
        // For each node i = 0..n-1:
        //   code in 0..35 (6 bits), flat_tag in 0..3 (2 bits):
        //     u==1,h==0: if unique neighbor j in g.f[v] has (j>>1)==gv -> 1 + (0..2)? No, store bit in khi!
        //   Even cleaner: store 1-bit has_flat_opp in bit 6 of klo, and if u==1 && has_flat_opp,
        //   the unique neighbor j in g.f[v] with (j>>1)==gv has canon_ax(j>>1) == canon_ax(gv),
        //   so storing canon_ax(v>>1) for each node PLUS 1 bit (u==2 ? flat : has_flat_opp) +
        //   2-bit canon_ax(gv) (when has_flat_opp, else 0) is 100% canonical!
        U klo = 0;
        U khi = static_cast<U>(n) << 44;
        if (g_use_flat_star) {
            for (int i = 0; i < n; ++i) (void)canon_ax(idx[i] >> 1);
        }
        for (int i = 0; i < n; ++i) {
            const int v = idx[i];
            const int a = g.a[v];
            const int u = a & 7;
            const int h = (a >> 3) & 7;
            assert(!a || u + popcnt(g.f[v]) <= 6);
            const int code = u * u + (h ? 2 * h - 1 + (a >> 6) : 0);
            assert(code < 36 && h <= u && (h || (u % 2 == (a >> 6))));
            int gg = 0;
            if (g_use_flat_star && h == 0) {
                if (u == 1) {
                    const int gv_raw = g.g[v] & 3;
                    bool has_opp = false;
                    for (int j = 0; j < 8; ++j) {
                        if ((g.f[v] & (1U << j)) && (j >> 1) == gv_raw) {
                            has_opp = true;
                            break;
                        }
                    }
                    if (has_opp) {
                        // canon_ax(gv_raw) is in 0..3; since (v>>1) != gv_raw, it's one of 3 other axes!
                        // Encode (1 + rank among {0,1,2,3}\{ax_v}) in {1, 2, 3} -> fits in 2 bits!
                        const int cgv = canon_ax(gv_raw);
                        const int cv = canon_ax(v >> 1);
                        assert(cgv != cv);
                        gg = 1 + (cgv > cv ? cgv - 1 : cgv); // strictly in {1, 2, 3}!
                    } else {
                        gg = 0; // dead geometry!
                    }
                } else if (u == 2) {
                    gg = g.g[v] & 1;
                }
            }
            const int ax = g_use_flat_star ? canon_ax(v >> 1) : 0;
            klo |= static_cast<U>(code | (gg << 6)) << (8 * i);
            khi |= static_cast<U>(ax) << (2 * i);
            for (int j = 0; j < i; ++j) {
                if (g.f[v] & (1U << idx[j])) {
                    khi |= 1ULL << (16 + i * (i - 1) / 2 + j);
                }
            }
        }
        assert(khi != 0);
        const U hmix = ((klo ^ (klo >> 29)) * 0x9e3779b97f4a7c15ULL) ^
                       ((khi ^ (khi >> 23)) * 0xbf58476d1ce4e5b9ULL);
        auto& slot = tbl[(hmix ^ (hmix >> 31)) >> (64 - CBIT)];
        if (slot.klo == klo && slot.khi == khi) {
            return mul_up(base, slot.val);
        }

        const int v = idx[0];
        const int av = g.a[v];
        const int gv = g.g[v];
        const int v_axis = v >> 1;
        const int c = popcnt(g.f[v]);
        assert(c > 0 && av > 0);

        const Byte fv_orig = g.f[v];
        for (int i = 0; i < 8; ++i) {
            if (!(fv_orig & (1U << i)) && !g.f[i] && i != v) {
                g.a[i] = 0;
                g.g[i] = 0;
            }
        }
        int nei[6];
        int m = 0;
        int fm = 0;
        for (int k = 1; k < n; ++k) {
            const int i = idx[k];
            if (fv_orig & (1U << i)) {
                if (g_use_flat_star && (av & 7) == 1 && ((av >> 3) & 7) == 0 && (i >> 1) == gv) {
                    fm |= (1 << m);
                }
                nei[m++] = i;
                assert(g.f[i] & (1U << v));
                g.f[i] ^= static_cast<Byte>(1U << v);
            }
        }
        assert(m == c);
        if (g_use_flat_star && (av & 7) == 2 && ((av >> 3) & 7) == 0 && gv == 1) {
            fm = 1;
        }
        const int lkey = list_key(av, c, fm);
        assert(g_list_ready[lkey]);
        const auto& ls = g_lists[lkey];

        g.f[v] = 0;
        g.a[v] = 0;
        g.g[v] = 0;

        U x = 0;
        for (const auto& mov : ls.moves) {
            int w = mov.code;
            StarGraph h = g;
            for (int i = 0; i < m; ++i) {
                const int t = w & 3;
                w >>= 2;
                if (!t) continue;
                const int j = nei[i];
                const int old_a = g.a[j];
                const int old_u = old_a & 7;
                const int new_a = incr_token(old_a, t);
                h.a[j] = static_cast<Byte>(new_a);
                if (g_use_flat_star) {
                    const int new_h = (new_a >> 3) & 7;
                    if (new_h == 0) {
                        if (old_u == 0) h.g[j] = static_cast<Byte>(v_axis);
                        else if (old_u == 1) h.g[j] = static_cast<Byte>(g.g[j] == v_axis ? 1 : 0);
                        else h.g[j] = 0;
                    } else {
                        h.g[j] = 0;
                    }
                }
            }
            const U val = solve_star(h);
            x = add_chk(x, mul_up(val, mov.w));
            if (x >= ind) {
                x = ind;
                break;
            }
        }
        slot = Cache128{klo, khi, x};
        return mul_up(base, x);
    }

    bool conflict_sites(int x, int y) const {
        if (x == y) return true;
        for (int i = 0; i < 8; ++i) {
            const int a = x + ((i & 1) ? -1 : 1) * stride(i >> 1);
            if (a == y) {
                const int e = ed_at(x, i);
                return (edges[e].f + (edges[e].a & 7)) < 6;
            }
            for (int j = 0; j < i; ++j) {
                if ((i >> 1) != (j >> 1) && a + ((j & 1) ? -1 : 1) * stride(j >> 1) == y) {
                    return !faces[slot_at(x, i, j)];
                }
            }
        }
        return false;
    }

    int collect_star(int x, U& ratio, bool is_frontier) {
        for (int j = 0; j < 4; ++j) {
            const int t = (x / stride(j)) & 63;
            assert(1 < t && t < 62);
        }
        StarGraph g{};
        int n_act = 0;
        int n_open = 0;
        bool has_tight = false;
        U lo = ONE;
        for (int i = 0; i < 8; ++i) {
            const Edge b = edges[ed_at(x, i)];
            if ((b.a & 7) + b.f == 6) continue;
            n_open++;
            int avail = 0;
            for (int j = 0; j < 8; ++j) {
                if ((i >> 1) != (j >> 1) && !faces[slot_at(x, i, j)]) {
                    avail |= (1 << j);
                }
            }
            assert(popcnt(static_cast<unsigned>(avail)) == 6 - (b.a & 7) - b.f);
            g.a[i] = b.a;
            g.f[i] = static_cast<Byte>(avail);
            g.g[i] = (((b.a >> 3) & 7) == 0 && ((b.a & 7) == 1 || (b.a & 7) == 2)) ? b.g : 0;
            if (b.a) {
                n_act++;
                if ((b.a & 7) >= 2 || b.f >= 1) has_tight = true;
                lo = static_cast<U>((W(lo) * W(edge_cap(b))) >> B);
            }
        }
        if (!n_act || !lo) return 0;
        if (is_frontier && n_open == 8 && !has_tight) return 0;
        const U value = solve_star(g);
        if (value >= lo) return 0;
        ratio = static_cast<U>((W(value) * W(ONE) + W(lo) - 1) / W(lo));
        return n_act;
    }

    U prod_gain(int d, int q, int e, U& outside) {
        StarCand cands[2 * MAX_D + 2 * MAX_Q];
        int vis_list[2 * MAX_D + 2 * MAX_Q];
        int n_vis = 0;
        int n = 0;

        auto try_site = [&](int x, bool is_frontier) {
            if (visited[x]) return;
            visited[x] = 1;
            vis_list[n_vis++] = x;
            U v = 0;
            if (collect_star(x, v, is_frontier)) {
                int dep = 0;
                for (int side = 0; side < 2; ++side) {
                    const int l = e / 4 + side * stride(e & 3);
                    if (x == l) dep = 1;
                    for (int i = 0; i < 8; ++i) {
                        if ((i >> 1) != (e & 3) && x == l + ((i & 1) ? -1 : 1) * stride(i >> 1) &&
                            !faces[slot_at(l, 2 * (e & 3) + side, i)]) {
                            dep = 1;
                        }
                    }
                }
                cands[n++] = {x, dep, v};
            }
        };

        for (int j = 0; j < d; ++j) {
            const int fe = fin[j];
            try_site(fe / 4, false);
            try_site(fe / 4 + stride(fe & 3), false);
        }
        if (g_use_frontier) {
            for (int j = 0; j < q; ++j) {
                const int ae = active[j];
                try_site(ae / 4, true);
                try_site(ae / 4 + stride(ae & 3), true);
            }
        }
        for (int j = 0; j < n_vis; ++j) visited[vis_list[j]] = 0;

        std::sort(cands, cands + n, [](const StarCand& x, const StarCand& y) {
            return (x.ratio == y.ratio) ? (x.site < y.site) : (x.ratio < y.ratio);
        });
        U acc = ONE;
        outside = ONE;
        int m = 0;
        for (int j = 0; j < n; ++j) {
            bool ok = true;
            for (int k = 0; k < m; ++k) {
                if (conflict_sites(cands[k].site, cands[j].site)) {
                    ok = false;
                    break;
                }
            }
            if (ok) {
                acc = mul_up(acc, cands[j].ratio);
                if (!cands[j].dep) outside = mul_up(outside, cands[j].ratio);
                cands[m++] = cands[j];
            }
        }
        return acc;
    }

    U run_rec(int d, int q, U mass, U bound, DepthStats& st) {
        st.hits[d]++;
        assert(mass < LIMIT);
        if (!q) return mass;
        U before = mul_up(mass, bound);
        if (d && (!before || d >= g_depth || before <= g_floorval)) {
            st.cutcalls[d]++;
            return before;
        }
        const int at = choose_active(q);
        assert(0 <= at && at < q);
        std::swap(active[at], active[q - 1]);
        const int e = active[--q];
        fin[d] = e;
        U outside = ONE;
        if (d) {
            const U gain = prod_gain(d, q, e, outside);
            before = mul_up(before, gain);
            if (before <= g_floorval) {
                st.cutcalls[d]++;
                active[q] = e;
                std::swap(active[at], active[q]);
                return before;
            }
        }
        level[e / 4]++;
        level[e / 4 + stride(e & 3)]++;

        Slot s[6];
        int fm = 0;
        const int c = collect_slots(e, s, fm);
        const int key = list_key(edges[e].a, c, fm);
        assert(g_list_ready[key]);
        const auto& lst = g_lists[key];
        edges[e].f = static_cast<Byte>(edges[e].f + c);

        U fixed = ONE;
        for (int j = 0; j < c; ++j) {
            prep_slot(s[j]);
            for (int k : s[j].id) {
                assert(k != e && !touch[k]);
                touch[k] = 1;
            }
        }
        for (int j = 0; j < q; ++j) {
            if (!touch[active[j]]) fixed = mul_up(fixed, edge_cap(edges[active[j]]));
        }
        for (int j = 0; j < c; ++j) {
            for (int k : s[j].id) touch[k] = 0;
        }

        U sum = 0;
        W rough = 0;
        if (fixed) {
            for (const auto& m : lst.moves) {
                int code = m.code;
                U v = fixed;
                for (int j = 0; j < c; ++j) {
                    v = mul_up(v, s[j].bound[code & 3]);
                    code >>= 2;
                }
                if (!v) continue;
                const U next = mul_up(mass, m.w);
                if (d + 1 == g_depth || mul_up(next, v) <= g_floorval) {
                    st.cheapest[d]++;
                    rough += W(m.w) * W(v);
                    continue;
                }
                int nq = q;
                code = m.code;
                for (int j = 0; j < c; ++j) {
                    const int t = code & 3;
                    code >>= 2;
                    faces[s[j].face] = static_cast<Byte>(t ? t : 4);
                    for (int z = 0; z < 3; ++z) {
                        const int o = s[j].id[z];
                        edges[o] = s[j].now[t][z];
                        if (t && !s[j].was[z].a) {
                            assert(nq < MAX_Q);
                            active[nq++] = o;
                        }
                    }
                }
                const U res = run_rec(d + 1, nq, next, v, st);
                sum = add_chk(sum, res);
                for (int j = 0; j < c; ++j) {
                    faces[s[j].face] = 0;
                    for (int z = 0; z < 3; ++z) edges[s[j].id[z]] = s[j].was[z];
                }
                if (d && sum >= before) {
                    st.skipped[d]++;
                    break;
                }
            }
        }
        sum = add_chk(sum, mul_up(outside, mul_up(mass, from_wide_up(rough))));
        edges[e].f = static_cast<Byte>(edges[e].f - c);
        level[e / 4]--;
        level[e / 4 + stride(e & 3)]--;
        active[q] = e;
        std::swap(active[at], active[q]);
        st.prior[d] = add_chk(st.prior[d], before);
        st.aftercost[d] = add_chk(st.aftercost[d], sum);
        return d ? std::min(sum, before) : sum;
    }
};

struct RootTask {
    int code;
    U next_mass;
    U v_bound;
};

} // namespace

int main(int argc, char** argv) {
    int n_threads = 1;
    for (int i = 1; i < argc; ++i) {
        if (std::strcmp(argv[i], "--threads") == 0 && i + 1 < argc) {
            n_threads = std::atoi(argv[++i]);
        } else if (std::strcmp(argv[i], "--no-flat-star") == 0) {
            g_use_flat_star = false;
        } else if (std::strcmp(argv[i], "--frontier") == 0) {
            g_use_frontier = true;
        }
    }
    assert(n_threads >= 1 && n_threads <= 16);

    load_input();

    auto root_ws = std::make_unique<Workspace>();
    const int root_e = 4 * ORIGIN;
    Slot root_s[6];
    int root_fm = 0;
    const int root_c = root_ws->collect_slots(root_e, root_s, root_fm);
    assert(root_c == 6 && root_fm == 0);
    for (int j = 0; j < 6; ++j) root_ws->prep_slot(root_s[j]);
    const auto& root_list = g_lists[list_key(0, 6, 0)];

    DepthStats total_st;
    total_st.hits[0] = 1;
    total_st.prior[0] = ONE;

    W root_rough = 0;
    std::vector<RootTask> tasks;
    for (const auto& m : root_list.moves) {
        int code = m.code;
        U v = ONE;
        for (int j = 0; j < 6; ++j) {
            v = mul_up(v, root_s[j].bound[code & 3]);
            code >>= 2;
        }
        if (!v) continue;
        const U next_mass = mul_up(ONE, m.w);
        if (1 == g_depth || mul_up(next_mass, v) <= g_floorval) {
            total_st.cheapest[0]++;
            root_rough += W(m.w) * W(v);
        } else {
            tasks.push_back({m.code, next_mass, v});
        }
    }

    const size_t n_tasks = tasks.size();
    std::vector<U> task_res(n_tasks, 0);
    std::vector<DepthStats> task_st(n_tasks);

    const int use_threads = std::min<int>(n_threads, static_cast<int>(std::max<size_t>(1, n_tasks)));
    if (use_threads == 1) {
        root_ws->fin[0] = root_e;
        root_ws->edges[root_e].f = 6;
        root_ws->level[root_e / 4]++;
        root_ws->level[root_e / 4 + stride(root_e & 3)]++;
        for (size_t idx = 0; idx < n_tasks; ++idx) {
            int nq = 0;
            int code = tasks[idx].code;
            for (int j = 0; j < 6; ++j) {
                const int t = code & 3;
                code >>= 2;
                root_ws->faces[root_s[j].face] = static_cast<Byte>(t ? t : 4);
                for (int z = 0; z < 3; ++z) {
                    const int o = root_s[j].id[z];
                    root_ws->edges[o] = root_s[j].now[t][z];
                    if (t && !root_s[j].was[z].a) {
                        assert(nq < MAX_Q);
                        root_ws->active[nq++] = o;
                    }
                }
            }
            task_res[idx] = root_ws->run_rec(1, nq, tasks[idx].next_mass, tasks[idx].v_bound, task_st[idx]);
            for (int j = 0; j < 6; ++j) {
                root_ws->faces[root_s[j].face] = 0;
                for (int z = 0; z < 3; ++z) root_ws->edges[root_s[j].id[z]] = root_s[j].was[z];
            }
        }
    } else {
        root_ws.reset();
        std::atomic<size_t> cursor(0);
        auto worker = [&]() {
            auto ws = std::make_unique<Workspace>();
            ws->fin[0] = root_e;
            ws->edges[root_e].f = 6;
            ws->level[root_e / 4]++;
            ws->level[root_e / 4 + stride(root_e & 3)]++;
            while (true) {
                const size_t idx = cursor.fetch_add(1, std::memory_order_relaxed);
                if (idx >= n_tasks) break;
                int nq = 0;
                int code = tasks[idx].code;
                for (int j = 0; j < 6; ++j) {
                    const int t = code & 3;
                    code >>= 2;
                    ws->faces[root_s[j].face] = static_cast<Byte>(t ? t : 4);
                    for (int z = 0; z < 3; ++z) {
                        const int o = root_s[j].id[z];
                        ws->edges[o] = root_s[j].now[t][z];
                        if (t && !root_s[j].was[z].a) {
                            assert(nq < MAX_Q);
                            ws->active[nq++] = o;
                        }
                    }
                }
                task_res[idx] = ws->run_rec(1, nq, tasks[idx].next_mass, tasks[idx].v_bound, task_st[idx]);
                for (int j = 0; j < 6; ++j) {
                    ws->faces[root_s[j].face] = 0;
                    for (int z = 0; z < 3; ++z) ws->edges[root_s[j].id[z]] = root_s[j].was[z];
                }
            }
        };
        std::vector<std::thread> pool;
        pool.reserve(static_cast<size_t>(use_threads));
        for (int t = 0; t < use_threads; ++t) pool.emplace_back(worker);
        for (auto& th : pool) th.join();
    }

    U out = 0;
    for (size_t idx = 0; idx < n_tasks; ++idx) {
        out = add_chk(out, task_res[idx]);
        for (int d = 1; d <= g_depth; ++d) {
            total_st.hits[d] += task_st[idx].hits[d];
            total_st.cheapest[d] += task_st[idx].cheapest[d];
            total_st.skipped[d] += task_st[idx].skipped[d];
            total_st.cutcalls[d] += task_st[idx].cutcalls[d];
            total_st.prior[d] = add_chk(total_st.prior[d], task_st[idx].prior[d]);
            total_st.aftercost[d] = add_chk(total_st.aftercost[d], task_st[idx].aftercost[d]);
        }
    }
    out = add_chk(out, mul_up(ONE, from_wide_up(root_rough)));
    total_st.aftercost[0] = out;

    std::printf("%llu\n", out);
    for (int i = 0; i <= g_depth; ++i) {
        std::printf("%d %llu %llu %llu %llu %llu %llu\n", i, total_st.hits[i], total_st.cheapest[i],
                    total_st.skipped[i], total_st.cutcalls[i], total_st.prior[i], total_st.aftercost[i]);
    }
    return 0;
}
