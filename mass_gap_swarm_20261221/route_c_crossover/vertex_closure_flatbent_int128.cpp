/*
 * Wave 28 (Route C — Pillar 4):
 *   ZERO-FLOAT-TRUST __uint128_t FLAT-VS-BENT FULL VERTEX-CLOSURE ENGINE (1,418 B_4-ORBITS)
 *
 * Extends Wave 27's vertex_closure_int128.cpp by tracking exact opposite-axis geometry
 * (flat vs. bent degree-2 pure spin-1/2 pairs) per unfinalized incident direction:
 *   - For u == 1, h == 0: geom in {0,1,2,3} stores the exact axis of the unique active
 *     fundamental neighbor (geom == 4 = unknown, conservatively treated as bent).
 *     If the single added fundamental plaquette lies on the same axis (opposite direction),
 *     the step uses the exact flat weight g*(2,1) = 1.0 instead of bent g*(2,0) = 2^{1/6}!
 *   - For u == 2, h == 0: geom == 1 certifies that the two active fundamental neighbors
 *     are opposite (flat), so the empty-word d=2 exit uses g*(2,1) = 1.0 instead of 2^{1/6}!
 *   - All arithmetic is strictly checked 64/128-bit upward-ceiling integer arithmetic at
 *     SCALE = 2^50 (cap 2^62), ZERO floating-point variables, ZERO <cmath>/<math.h>,
 *     strict NDEBUG guard, evaluating BOTH deterministic processing orders per shape!
 *
 * Strictly inside route_c_crossover/.
 */
#ifdef NDEBUG
#error "Wave 28 vertex_closure_flatbent_int128.cpp requires checked assertions"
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

/*
 * 16-bit per-node encoding (8 nodes packed into State {lo, hi}):
 *   bits  0..2 : u (0..6)
 *   bits  3..5 : h (0..u)
 *   bit   6    : p (0..1)
 *   bit   7    : alive (0..1)
 *   bits  8..10: geom (0..4):
 *                  if h==0 && u==1: 0..3 = exact active neighbor axis, 4 = unknown
 *                  if h==0 && u==2: 1 = guaranteed flat, 0 = bent/unknown
 *                  otherwise: 0 (canonicalized)
 */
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

/*
 * Input rows:
 *   g_rows[u][f][h][p][flat_flag]
 *   - For u == 2, h == 0, p == 0: flat_flag in {0 (bent), 1 (flat)} gives exact code=0 weight!
 *   - For u == 1, h == 0, p == 1: flat_flag == 0 stores bent weights for all words,
 *     and flat_flag == 1 stores the single flat weight for i=1, j=0, l=0 (d=2, h=0)!
 *   - For all other (u, f, h, p): flat_flag == 0 only.
 */
struct RowItem {
    int code;
    u64 w;
};

std::vector<RowItem> g_rows[7][7][7][2][2];
bool g_present[7][7][7][2][2] = {};
u64 g_u1_flat_w[7] = {};  /* indexed by f in 0..5: exact weight of a flat (i=1,j=0,l=0) move at u=1,h=0,p=1 */
bool g_u1_flat_present[7] = {};

std::unordered_map<State, u64, StateHash> g_memo;
unsigned g_free0[8] = {};
u64 g_transitions = 0;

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
    g_transitions += static_cast<u64>(row_items.size());

    int dirs[6];
    int n_dirs = 0;
    for (unsigned m = fmask; m != 0; m &= (m - 1)) {
        dirs[n_dirs++] = __builtin_ctz(m);
    }
    assert(n_dirs == n_free);

    /* For u == 1, h == 0 with known axis geom in 0..3, check if opposite direction is in dirs[]. */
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
                if (nu == 1) {
                    ng = pick_axis;
                } else if (nu == 2) {
                    /* old state had du==1, dh==0: guaranteed flat iff pick_axis == dg! */
                    ng = (dg == pick_axis) ? 1 : 0;
                }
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

    /* Read the 6 exact u=1, h=0, p=1 flat d=2 single-step weights (for f = 0..5). */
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
    for (int s = 0; s < n_shapes; ++s) {
        unsigned mask = 0;
        assert(std::scanf("%u", &mask) == 1 && mask < 256U);
        for (int i = 0; i < 8; ++i) {
            assert(std::scanf("%u", &g_free0[i]) == 1);
            assert((g_free0[i] & ~mask) == 0);
            assert((g_free0[i] & (3U << (2 * (i / 2)))) == 0);
            assert(((mask & (1U << i)) != 0) || g_free0[i] == 0);
        }
        int u_arr[8], h_arr[8], g_arr[8];
        for (int i = 0; i < 8; ++i) {
            assert(std::scanf("%d", &u_arr[i]) == 1 && 0 <= u_arr[i] && u_arr[i] <= 2);
            assert(u_arr[i] == 0 || ((mask & (1U << i)) != 0));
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
        for (int ord = 0; ord < 2; ++ord) {
            g_memo.clear();
            g_transitions = 0;
            const u64 val = eval_vertex_star(init_st, ord == 1);
            std::printf("%llu %zu %llu%c", val, g_memo.size(), g_transitions, ord == 1 ? '\n' : ' ');
        }
    }
    return 0;
}
