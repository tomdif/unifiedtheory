/*
 * Wave 27 (Route C — Pillar 4):
 *   ZERO-FLOAT-TRUST __uint128_t FULL VERTEX-CLOSURE ENGINE (1,418 B_4-ORBITS)
 *
 * Implements the exact local vertex-star recursion closing all queued incident
 * links at a vertex v (up to 7 steps) using strictly checked 64-bit / 128-bit
 * upward-ceiling integer arithmetic at fixed scale SCALE = 2^50 (max cap 2^62).
 *
 * ZERO floating-point variables, ZERO <cmath>/<math.h>, strict NDEBUG guard.
 * Evaluates BOTH deterministic processing orders (min free slots with max active
 * tie-break ascending, and min free slots descending) and prints:
 *   res_ord0 memo_ord0 trans_ord0 res_ord1 memo_ord1 trans_ord1
 * per input vertex shape.
 *
 * Strictly inside route_c_crossover/.
 */
#ifdef NDEBUG
#error "Wave 27 vertex_closure_int128.cpp requires checked assertions (do not pass -DNDEBUG)"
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

struct RowItem {
    int code;
    u64 w;
};

struct CompiledMove {
    u64 add_mask;
    u64 flip_mask;
    u64 w;
};

std::vector<RowItem> g_rows[7][7][7][2];
bool g_present[7][7][7][2] = {};
std::unordered_map<unsigned, std::vector<CompiledMove>> g_move_cache;
std::unordered_map<u64, u64> g_memo;
unsigned g_free0[8] = {};
u64 g_transitions = 0;

/*
 * State encoding (64-bit word, 8 bytes = 8 signed incident directions 0..7):
 *   byte i = u + 8*h + 64*p + 128*alive
 * where:
 *   u in 0..6 (active incident plaquettes, 3 bits)
 *   h in 0..u (active high-spin plaquettes, 3 bits)
 *   p in 0..1 (odd-spin parity, 1 bit)
 *   alive in 0..1 (1 if not yet finalized, 1 bit)
 */
const std::vector<CompiledMove>& get_moves(int node_byte, unsigned free_mask) {
    const unsigned key = (static_cast<unsigned>(node_byte) << 8) | free_mask;
    auto it = g_move_cache.find(key);
    if (it != g_move_cache.end()) return it->second;

    auto& out = g_move_cache[key];
    const int u = node_byte & 7;
    const int h = (node_byte >> 3) & 7;
    const int p = (node_byte >> 6) & 1;
    const int n_free = __builtin_popcount(free_mask);
    const int f = 6 - u - n_free;
    assert(1 <= u && u <= 6 && 0 <= h && h <= u && 0 <= f && f <= 5);
    assert(g_present[u][f][h][p]);

    out.reserve(g_rows[u][f][h][p].size());
    for (const auto& item : g_rows[u][f][h][p]) {
        int code = item.code;
        u64 add_m = 0;
        u64 flip_m = 0;
        for (unsigned m = free_mask; m != 0; m &= (m - 1)) {
            const int dir = __builtin_ctz(m);
            const int c = code & 3;
            code >>= 2;
            if (c > 0) {
                /* c == 1 -> +1 to u; c in {2,3} -> +1 to u and +1 to h (= +9). */
                add_m |= (c == 1 ? 1ULL : 9ULL) << (8 * dir);
            }
            if ((c & 1) != 0) {
                flip_m |= 64ULL << (8 * dir);
            }
        }
        assert(code == 0);
        out.push_back({add_m, flip_m, item.w});
    }
    return out;
}

u64 eval_vertex_star(u64 state, bool alt_order) {
    auto it = g_memo.find(state);
    if (it != g_memo.end()) return it->second;

    unsigned alive_mask = 0;
    for (int i = 0; i < 8; ++i) {
        if (((state >> (8 * i)) & 128ULL) != 0) {
            alive_mask |= (1U << i);
        }
    }

    int pick = -1;
    int best_score = 1000;
    for (int step = 0; step < 8; ++step) {
        const int i = alt_order ? (7 - step) : step;
        const int u = static_cast<int>((state >> (8 * i)) & 7ULL);
        if (u == 0) continue;
        const int h = static_cast<int>((state >> (8 * i + 3)) & 7ULL);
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

    const u64 next_base = state & ~(255ULL << (8 * pick));
    const int node_byte = static_cast<int>((state >> (8 * pick)) & 127ULL);
    const unsigned fmask = g_free0[pick] & alive_mask;
    const auto& moves = get_moves(node_byte, fmask);
    g_transitions += static_cast<u64>(moves.size());

    u64 acc = 0;
    for (const auto& mv : moves) {
        /* Every incremented neighbor has >= 1 free slot => u, h <= 5 => no byte carry. */
        const u64 child = (next_base + mv.add_mask) ^ mv.flip_mask;
        const u64 sub = eval_vertex_star(child, alt_order);
        const u64 term = mul_ceil_u128(mv.w, sub);
        acc += term;
        assert(acc <= MAX_NUM);
    }
    g_memo.emplace(state, acc);
    return acc;
}

} // namespace

int main() {
    int n_rows = 0;
    assert(std::scanf("%d", &n_rows) == 1 && n_rows > 0);
    for (int r = 0; r < n_rows; ++r) {
        int u = 0, f = 0, h = 0, p = 0, n_words = 0;
        assert(std::scanf("%d%d%d%d%d", &u, &f, &h, &p, &n_words) == 5);
        assert(1 <= u && u <= 6 && 0 <= f && f <= 6 - u && 0 <= h && h <= u);
        assert(0 <= p && p <= 1 && 0 <= n_words && n_words <= 1024);
        assert(!g_present[u][f][h][p]);
        g_present[u][f][h][p] = true;

        int prev_code = -1;
        auto& vec = g_rows[u][f][h][p];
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
        u64 init_state = 0;
        for (int i = 0; i < 8; ++i) {
            int u = 0;
            assert(std::scanf("%d", &u) == 1 && 0 <= u && u <= 2);
            assert(u == 0 || ((mask & (1U << i)) != 0));
            for (int j = 0; j < 8; ++j) {
                assert(((g_free0[i] >> j) & 1U) == ((g_free0[j] >> i) & 1U));
            }
            const u64 byte_val = static_cast<u64>(u + 64 * (u & 1) + 128 * static_cast<int>((mask >> i) & 1U));
            init_state |= byte_val << (8 * i);
        }
        for (int ord = 0; ord < 2; ++ord) {
            g_memo.clear();
            g_transitions = 0;
            const u64 val = eval_vertex_star(init_state, ord == 1);
            std::printf("%llu %zu %llu%c", val, g_memo.size(), g_transitions, ord == 1 ? '\n' : ' ');
        }
    }
    return 0;
}
