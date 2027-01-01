/*
 * Wave 28 (Route C — Pillar 4):
 *   ZERO-FLOAT-TRUST __uint128_t PARALLEL DIRECT BRANCH-AND-BOUND PREFIX TREE
 *   (SCALE = 2^55, deterministic root-subtree parallelism, NDEBUG guard)
 *
 * Computes a certified upward-rounded integer upper bound (in units of 2^-55) on the
 * rooted closed-surface activity sum mu(lam) for 4D SU(2) spin-foam polymers, using:
 *   - Exact 4D lattice geometry (64^4 workspace centered at (32,32,32,32), supporting
 *     depths up to maxD = 24 with strict coordinate margin 2 < t < 61),
 *   - Exact flat-vs-bent degree-2 tracking on all pending links,
 *   - Per-link monotone future caps C_e = min(tau * lam / ell, fv(u, f, h, p, flat)),
 *   - Exact min(before, sum_children) branch-and-bound with early cutoff and grouped
 *     tiny-branch upward rounding in 128-bit integer arithmetic,
 *   - Optional deterministic multi-threading across independent depth-1 root subtrees
 *     (accumulated in fixed index order 0..M-1: bit-for-bit identical to 1 thread!).
 *
 * Strictly inside route_c_crossover/. ZERO floating-point variables, ZERO <cmath>.
 */
#if defined(NDEBUG)
#error "Wave 28 prefix_tree_w28_int128.cpp requires assertions enabled"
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
#include <unordered_map>
#include <vector>

namespace {

using U = unsigned long long;
using W = __uint128_t;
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

constexpr int MAX_D = 24;
constexpr int MAX_Q = 18 + 14 * MAX_D + 16;
constexpr int SITES = 1 << 24;
constexpr int ORIGIN = 32 * (1 + 64 + 4096 + 262144);

inline constexpr int stride(int i) { return 1 << (6 * i); }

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

constexpr unsigned char INC_LUT[4] = {0, 1, 9, 9};
inline int incr_token(int a, int t) { return (a + INC_LUT[t]) ^ ((t & 1) << 6); }

struct Move {
    U w;
    int code;
};

struct MoveList {
    std::vector<Move> moves;
};

// Precomputed move lists indexed directly by (a, c, fm) so worker threads are 100% lock-free!
// a in 0..127, c in 0..6, fm in 0..63 -> 128 * 7 * 64 = 57,344 slots.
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
    // Root: a == 0, c == 6, fm == 0
    build_list(0, 6, 0);
    // All reachable non-root (a, c, fm)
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
    assert(g_floorval < ONE && (g_mode == 1 || g_mode == 2 || g_mode == 3));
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
    unsigned char a, f, g;
};

inline Edge edge_after(Edge cur, int t, int dir) {
    const int u = cur.a & 7;
    if (!t) {
        cur.f++;
    } else {
        cur.a = static_cast<unsigned char>(incr_token(cur.a, t));
        cur.g = static_cast<unsigned char>(u == 0 ? dir : (u == 1 && cur.g == dir));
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

struct Slot {
    int face;
    int id[3];
    Edge was[3];
    Edge now[4][3];
    int dir[3];
    U bound[4];
};

struct DepthStats {
    U hits[MAX_D + 1] = {};
    U cheapest[MAX_D + 1] = {};
    U skipped[MAX_D + 1] = {};
    U cutcalls[MAX_D + 1] = {};
    U prior[MAX_D + 1] = {};
    U aftercost[MAX_D + 1] = {};
};

struct Workspace {
    std::vector<Edge> edges;
    std::vector<unsigned char> faces;
    std::vector<unsigned char> level;
    std::vector<unsigned char> touch;
    int active[MAX_Q] = {};

    Workspace()
        : edges(4 * SITES, Edge{0, 0, 0}),
          faces(6 * SITES, 0),
          level(SITES, 0),
          touch(4 * SITES, 0) {}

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
        long long best_score = (1LL << 60);
        for (int i = 0; i < q; ++i) {
            const int e = active[i];
            const Edge v = edges[e];
            const int u = v.a & 7;
            int x = level[e / 4];
            int y = level[e / 4 + stride(e & 3)];
            if (x < y) std::swap(x, y);
            long long s = 0;
            if (g_mode == 1) {
                s = 512LL * (6 - u - v.f) - 64LL * u - 8LL * x - y;
            } else if (g_mode == 2) {
                s = 512LL * (6 - u - v.f) - 64LL * x - 8LL * y - u;
            } else {
                // Mode 3: prioritize highest vertex saturation first, then fewest open slots.
                s = -512LL * x - 64LL * y + 16LL * (6 - u - v.f) - u;
            }
            if (s < best_score || (s == best_score && e < active[best])) {
                best_score = s;
                best = i;
            }
        }
        return best;
    }

    U run_rec(int d, int q, U mass, U bound, DepthStats& st) {
        st.hits[d]++;
        assert(mass < LIMIT);
        if (!q) return mass;
        const U before = mul_up(mass, bound);
        if (d && (!before || d >= g_depth || before <= g_floorval)) {
            st.cutcalls[d]++;
            return before;
        }
        const int at = choose_active(q);
        assert(0 <= at && at < q);
        std::swap(active[at], active[q - 1]);
        const int e = active[--q];
        level[e / 4]++;
        level[e / 4 + stride(e & 3)]++;

        Slot s[6];
        int fm = 0;
        const int c = collect_slots(e, s, fm);
        const int key = list_key(edges[e].a, c, fm);
        assert(g_list_ready[key]);
        const auto& lst = g_lists[key];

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
                    faces[s[j].face] = static_cast<unsigned char>(t ? t : 4);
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
        sum = add_chk(sum, mul_up(mass, from_wide_up(rough)));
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
        }
    }
    assert(n_threads >= 1 && n_threads <= 16);

    load_input();

    // Prepare root expansion (d = 0) cleanly on a small root workspace.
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
        root_ws->level[root_e / 4]++;
        root_ws->level[root_e / 4 + stride(root_e & 3)]++;
        for (size_t idx = 0; idx < n_tasks; ++idx) {
            int nq = 0;
            int code = tasks[idx].code;
            for (int j = 0; j < 6; ++j) {
                const int t = code & 3;
                code >>= 2;
                root_ws->faces[root_s[j].face] = static_cast<unsigned char>(t ? t : 4);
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
        root_ws.reset(); // free main workspace before spawning worker workspaces
        std::atomic<size_t> cursor(0);
        auto worker = [&]() {
            auto ws = std::make_unique<Workspace>();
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
                    ws->faces[root_s[j].face] = static_cast<unsigned char>(t ? t : 4);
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

    // Deterministic index-order summation (bit-for-bit identical for any thread count!).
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
