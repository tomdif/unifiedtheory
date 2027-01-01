/*
 * Wave 28 (Route C — Pillar 4):
 *   ZERO-FLOAT-TRUST __uint128_t FLAT-VS-BENT CONDITIONAL-END VERTEX-CLOSURE ENGINE
 *
 * Conditions on the centered queued link 0 (perpendicular directions {2..7}) and outputs
 * every valid assignment's 6-slot code, fresh-link count, step weight (including exact
 * flat-vs-bent weight on link 0), and BOTH processing-order star closures of the remaining
 * vertex star (tracking exact flat-vs-bent geometry throughout!).
 *
 * Strictly inside route_c_crossover/. ZERO floating-point variables, ZERO <cmath>,
 * strict NDEBUG guard, SCALE = 2^50 (cap 2^62).
 */
#ifdef NDEBUG
#error "Wave 28 link_ends_flatbent_w28_int128.cpp requires checked assertions"
#endif

#include <cassert>
#include <cstdint>
#include <cstdio>
#include <unordered_map>
#include <vector>

namespace {

using u64 = unsigned long long;
static_assert(sizeof(u64) == 8, "64-bit unsigned long long required");

constexpr u64 SCALE_ONE = 1ULL << 50;
constexpr u64 MAX_NUM   = 1ULL << 62;

inline u64 mul_ceil_u128(u64 a, u64 b) {
    assert(a <= MAX_NUM && b <= MAX_NUM);
    unsigned __int128 prod = static_cast<unsigned __int128>(a) * static_cast<unsigned __int128>(b);
    unsigned __int128 res  = (prod + static_cast<unsigned __int128>(SCALE_ONE - 1ULL)) >> 50;
    assert(res <= static_cast<unsigned __int128>(MAX_NUM));
    return static_cast<u64>(res);
}

struct State {
    u64 lo;
    u64 hi;
    bool operator==(const State& o) const noexcept { return lo == o.lo && hi == o.hi; }
};

struct StateHash {
    size_t operator()(const State& s) const noexcept {
        u64 h1 = s.lo * 0x9e3779b97f4a7c15ULL;
        u64 h2 = s.hi * 0xbf58476d1ce4e5b9ULL;
        h1 ^= (h1 >> 30);
        h2 ^= (h2 >> 27);
        return static_cast<size_t>(h1 ^ (h2 + 0x9e3779b97f4a7c15ULL + (h1 << 6) + (h1 >> 2)));
    }
};

inline unsigned get_node(const State& s, int i) {
    if (i < 4) return static_cast<unsigned>((s.lo >> (16 * i)) & 0xFFFFULL);
    return static_cast<unsigned>((s.hi >> (16 * (i - 4))) & 0xFFFFULL);
}

inline void set_node(State& s, int i, unsigned val) {
    if (i < 4) {
        s.lo = (s.lo & ~(0xFFFFULL << (16 * i))) | (static_cast<u64>(val) << (16 * i));
    } else {
        const int k = i - 4;
        s.hi = (s.hi & ~(0xFFFFULL << (16 * k))) | (static_cast<u64>(val) << (16 * k));
    }
}

struct RowItem {
    int code;
    u64 w;
};

std::vector<RowItem> g_rows[7][7][7][2][2];
bool g_present[7][7][7][2][2] = {};
u64 g_u1_flat_w[7] = {};
bool g_u1_flat_present[7] = {};

std::unordered_map<State, u64, StateHash> g_memo;
unsigned g_free0[8] = {};

u64 eval_vertex_star(const State& st, bool alt_order) {
    auto it = g_memo.find(st);
    if (it != g_memo.end()) return it->second;

    unsigned alive_mask = 0;
    for (int i = 0; i < 8; ++i) {
        if ((get_node(st, i) & 128U) != 0) alive_mask |= (1U << i);
    }

    int pick = -1;
    int best_score = 1000;
    for (int step = 0; step < 8; ++step) {
        const int i = alt_order ? (7 - step) : step;
        const unsigned nb = get_node(st, i);
        const int u = static_cast<int>(nb & 7U);
        if (u == 0) continue;
        const int h = static_cast<int>((nb >> 3) & 7U);
        const int n_free = __builtin_popcount(g_free0[i] & alive_mask);
        assert((alive_mask & (1U << i)) != 0);
        assert(h <= u && u + n_free <= 6);
        const int score = alt_order ? n_free : (10 * n_free - u);
        if (score < best_score) {
            best_score = score;
            pick = i;
        }
    }

    if (pick < 0) return SCALE_ONE;

    const unsigned pnode = get_node(st, pick);
    const int u = static_cast<int>(pnode & 7U);
    const int h = static_cast<int>((pnode >> 3) & 7U);
    const int p = static_cast<int>((pnode >> 6) & 1U);
    const int geom = static_cast<int>((pnode >> 8) & 7U);
    const unsigned fmask = g_free0[pick] & alive_mask;
    const int n_free = __builtin_popcount(fmask);
    const int f = 6 - u - n_free;
    assert(1 <= u && u <= 6 && 0 <= h && h <= u && 0 <= f && f <= 5);

    const int flat_row = (u == 2 && h == 0 && p == 0 && geom == 1) ? 1 : 0;
    assert(g_present[u][f][h][p][flat_row]);
    const auto& row_items = g_rows[u][f][h][p][flat_row];

    int dirs[6];
    int n_dirs = 0;
    for (unsigned m = fmask; m != 0; m &= (m - 1)) {
        dirs[n_dirs++] = __builtin_ctz(m);
    }
    assert(n_dirs == n_free);

    int flat_slot_idx = -1;
    if (u == 1 && h == 0 && geom < 4) {
        assert(g_u1_flat_present[f]);
        for (int s = 0; s < n_dirs; ++s) {
            if ((dirs[s] >> 1) == geom) {
                assert(flat_slot_idx == -1);
                flat_slot_idx = s;
            }
        }
    }
    const int pick_axis = pick >> 1;

    State base = st;
    set_node(base, pick, 0U);

    u64 acc = 0;
    for (const auto& item : row_items) {
        State child = base;
        int code = item.code;
        int added_fund_slot = -1;
        int added_cnt = 0;
        int added_hi = 0;

        for (int s = 0; s < n_dirs; ++s) {
            const int c = code & 3;
            code >>= 2;
            if (c == 0) continue;
            added_cnt++;
            if (c >= 2) added_hi++;
            else added_fund_slot = s;

            const int d = dirs[s];
            const unsigned nb = get_node(child, d);
            assert((nb & 128U) != 0);
            const int du = static_cast<int>(nb & 7U);
            const int dh = static_cast<int>((nb >> 3) & 7U);
            const int dp = static_cast<int>((nb >> 6) & 1U);
            const int dg = static_cast<int>((nb >> 8) & 7U);

            const int nu = du + 1;
            const int nh = dh + (c >= 2 ? 1 : 0);
            const int np = dp ^ (c & 1);
            int ng = 0;
            if (nh == 0) {
                if (nu == 1) ng = pick_axis;
                else if (nu == 2) ng = (dg == pick_axis) ? 1 : 0;
            }
            assert(nu <= 6 && nh <= nu);
            const unsigned nval = static_cast<unsigned>(nu | (nh << 3) | (np << 6) | 128 | (ng << 8));
            set_node(child, d, nval);
        }
        assert(code == 0);

        u64 w_step = item.w;
        if (flat_slot_idx >= 0 && added_cnt == 1 && added_hi == 0 && added_fund_slot == flat_slot_idx) {
            w_step = g_u1_flat_w[f];
        }

        const u64 sub = eval_vertex_star(child, alt_order);
        const u64 term = mul_ceil_u128(w_step, sub);
        acc += term;
        assert(acc <= MAX_NUM);
    }

    g_memo.emplace(st, acc);
    return acc;
}

} // namespace

int main() {
    int n_rows = 0;
    assert(std::scanf("%d", &n_rows) == 1 && n_rows > 0);
    for (int r = 0; r < n_rows; ++r) {
        int u = 0, f = 0, h = 0, p = 0, fl = 0, n_words = 0;
        assert(std::scanf("%d%d%d%d%d%d", &u, &f, &h, &p, &fl, &n_words) == 6);
        assert(1 <= u && u <= 6 && 0 <= f && f <= 6 - u && 0 <= h && h <= u);
        assert(0 <= p && p <= 1 && 0 <= fl && fl <= 1 && 0 <= n_words && n_words <= 1024);
        assert(!g_present[u][f][h][p][fl]);
        g_present[u][f][h][p][fl] = true;
        int prev_code = -1;
        auto& vec = g_rows[u][f][h][p][fl];
        vec.reserve(static_cast<size_t>(n_words));
        for (int w = 0; w < n_words; ++w) {
            RowItem item{0, 0};
            assert(std::scanf("%d%llu", &item.code, &item.w) == 2);
            assert(item.code > prev_code && item.code < (1 << (2 * (6 - u - f))));
            assert(item.w > 0 && item.w <= MAX_NUM);
            prev_code = item.code;
            vec.push_back(item);
        }
    }

    int n_flat = 0;
    assert(std::scanf("%d", &n_flat) == 1 && n_flat == 6);
    for (int k = 0; k < n_flat; ++k) {
        int f = 0;
        u64 w = 0;
        assert(std::scanf("%d%llu", &f, &w) == 2);
        assert(0 <= f && f <= 5 && w > 0 && w <= MAX_NUM);
        g_u1_flat_w[f] = w;
        g_u1_flat_present[f] = true;
    }

    int n_shapes = 0;
    assert(std::scanf("%d", &n_shapes) == 1 && n_shapes > 0);
    for (int sc = 0; sc < n_shapes; ++sc) {
        unsigned mask = 0;
        assert(std::scanf("%u", &mask) == 1 && mask < 256U && (mask & 1U));
        for (int i = 0; i < 8; ++i) {
            assert(std::scanf("%u", &g_free0[i]) == 1);
            assert((g_free0[i] & ~mask) == 0);
            assert((g_free0[i] & (3U << (2 * (i / 2)))) == 0);
            assert(((mask & (1U << i)) != 0) || g_free0[i] == 0);
        }
        int u_arr[8], h_arr[8], g_arr[8];
        unsigned queued = 0;
        for (int i = 0; i < 8; ++i) {
            assert(std::scanf("%d", &u_arr[i]) == 1 && 0 <= u_arr[i] && u_arr[i] <= 2);
            assert(u_arr[i] == 0 || ((mask & (1U << i)) != 0));
            if (u_arr[i] > 0) queued |= (1U << i);
        }
        for (int i = 0; i < 8; ++i) {
            assert(std::scanf("%d", &h_arr[i]) == 1 && 0 <= h_arr[i] && h_arr[i] <= 1);
            assert(h_arr[i] <= u_arr[i]);
        }
        for (int i = 0; i < 8; ++i) {
            assert(std::scanf("%d", &g_arr[i]) == 1 && 0 <= g_arr[i] && g_arr[i] <= 4);
            if (u_arr[i] == 0 || h_arr[i] > 0) assert(g_arr[i] == 0);
            if (u_arr[i] == 2) assert(g_arr[i] <= 1);
        }
        assert((queued & 1U) != 0);

        State init_st{0ULL, 0ULL};
        for (int i = 0; i < 8; ++i) {
            for (int j = 0; j < 8; ++j) {
                assert(((g_free0[i] >> j) & 1U) == ((g_free0[j] >> i) & 1U));
            }
            const int alive = static_cast<int>((mask >> i) & 1U);
            const int p_init = (u_arr[i] + h_arr[i]) & 1;
            const unsigned nval = static_cast<unsigned>(
                u_arr[i] | (h_arr[i] << 3) | (p_init << 6) | (alive << 7) | (g_arr[i] << 8)
            );
            set_node(init_st, i, nval);
        }

        // Condition explicitly on link 0!
        const unsigned pnode0 = get_node(init_st, 0);
        const int u0 = static_cast<int>(pnode0 & 7U);
        const int h0 = static_cast<int>((pnode0 >> 3) & 7U);
        const int p0 = static_cast<int>((pnode0 >> 6) & 1U);
        const int geom0 = static_cast<int>((pnode0 >> 8) & 7U);
        const unsigned fmask0 = g_free0[0] & mask;
        const int n_free0 = __builtin_popcount(fmask0);
        const int f0 = 6 - u0 - n_free0;
        assert(1 <= u0 && u0 <= 2 && 0 <= f0 && f0 <= 5);

        const int flat_row0 = (u0 == 2 && h0 == 0 && p0 == 0 && geom0 == 1) ? 1 : 0;
        assert(g_present[u0][f0][h0][p0][flat_row0]);
        const auto& actions = g_rows[u0][f0][h0][p0][flat_row0];
        assert(!actions.empty());

        int dirs0[6];
        int n_dirs0 = 0;
        for (unsigned m = fmask0; m != 0; m &= (m - 1)) dirs0[n_dirs0++] = __builtin_ctz(m);
        assert(n_dirs0 == n_free0);

        int flat_slot0 = -1;
        if (u0 == 1 && h0 == 0 && geom0 < 4) {
            assert(g_u1_flat_present[f0]);
            for (int s = 0; s < n_dirs0; ++s) {
                if ((dirs0[s] >> 1) == geom0) {
                    assert(flat_slot0 == -1);
                    flat_slot0 = s;
                }
            }
        }

        State base = init_st;
        set_node(base, 0, 0U);

        std::printf("%zu", actions.size());
        for (int ord = 0; ord <= 1; ++ord) {
            g_memo.clear();
            for (const auto& item : actions) {
                State child = base;
                int code_loc = item.code;
                unsigned full_code = 0;
                unsigned fresh = 0;
                int added_fund_slot = -1;
                int added_cnt = 0;
                int added_hi = 0;
                for (int s = 0; s < n_dirs0; ++s) {
                    const int c = code_loc & 3;
                    code_loc >>= 2;
                    if (c == 0) continue;
                    added_cnt++;
                    if (c >= 2) added_hi++;
                    else added_fund_slot = s;

                    const int d = dirs0[s];
                    assert(2 <= d && d <= 7);
                    full_code |= static_cast<unsigned>(c) << (2 * (d - 2));
                    if (!(queued & (1U << d))) fresh++;

                    const unsigned nb = get_node(child, d);
                    assert((nb & 128U) != 0);
                    const int du = static_cast<int>(nb & 7U);
                    const int dh = static_cast<int>((nb >> 3) & 7U);
                    const int dp = static_cast<int>((nb >> 6) & 1U);
                    const int dg = static_cast<int>((nb >> 8) & 7U);
                    const int nu = du + 1;
                    const int nh = dh + (c >= 2 ? 1 : 0);
                    const int np = dp ^ (c & 1);
                    int ng = 0;
                    if (nh == 0) {
                        if (nu == 1) ng = 0; // link 0 has axis 0!
                        else if (nu == 2) ng = (dg == 0) ? 1 : 0;
                    }
                    assert(nu <= 6 && nh <= nu);
                    set_node(child, d, static_cast<unsigned>(nu | (nh << 3) | (np << 6) | 128 | (ng << 8)));
                }
                assert(code_loc == 0);

                u64 w_step = item.w;
                if (flat_slot0 >= 0 && added_cnt == 1 && added_hi == 0 && added_fund_slot == flat_slot0) {
                    w_step = g_u1_flat_w[f0];
                }
                const u64 r = eval_vertex_star(child, ord == 1);
                if (ord == 0) {
                    std::printf(" %u %u %llu", full_code, fresh, w_step);
                }
                std::printf(" %llu", r);
            }
        }
        std::printf("\n");
    }
    return 0;
}
