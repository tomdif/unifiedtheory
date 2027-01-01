// Finite checks for WILSON_LOWEST_SITE.md. The two builds share the
// earlier verified state encodings. See wilson_lowest_site.py.
#ifdef LOWEST_LOCAL
#define WILSON_CONDITIONAL_ENDS
#include "wilson_vertex_closure.cpp"

// S has one node, and T consists of two fundamental contacts to it.
// Process both T nodes first. Apply only discounts already determined.
static U two_tips(U state, unsigned pair, unsigned left, int s) {
    if (!left)
        return close_star(state, false);
    int e = __builtin_ctz(left);
    unsigned mask = 0;
    for (int j = 0; j < 8; j++)
        if ((state >> (8 * j)) & 128)
            mask |= 1U << j;
    int a = (state >> (8 * e)) & 127;
    assert((mask & left) == left && (a & 7));
    U next = state & ~(255ULL << (8 * e));
    U sum = 0;
    for (auto m : options(a, mask & free0[e])) {
        U w = m.w;
        if (a == 65 && __builtin_popcountll(m.add) == 1) {
            // One new fundamental. A high insertion would have two set bits.
            int j = __builtin_ctzll(m.add) / 8;
            if (!(pair & (1U << j)))
                w = mul(w, (s ^ 1) == j ? 1003062783760422ULL : 1062708000719465ULL);
        }
        U v = two_tips((next + m.add) ^ m.flip, pair, left ^ (1U << e), s);
        sum += mul(w, v);
        assert(sum <= max_num);
    }
    return sum;
}

int main() {
    int count = read_prices();
    while (count--) {
        unsigned mask;
        assert(std::scanf("%u", &mask) == 1 && mask < 256);
        for (int i = 0; i < 8; ++i) {
            assert(std::scanf("%u", &free0[i]) == 1);
            assert(!(free0[i] & ~mask) && !(free0[i] & (3U << (2 * (i / 2)))));
            assert((mask & (1U << i)) || !free0[i]);
        }
        U state = 0;
        unsigned active = 0;
        for (int i = 0; i < 8; ++i) {
            int u;
            assert(std::scanf("%d", &u) == 1 && 0 <= u && u <= 2);
            if (u)
                active |= 1U << i;
            for (int j = 0; j < 8; ++j)
                assert(((free0[i] >> j) & 1) == ((free0[j] >> i) & 1));
            state |= U(u + 64 * (u & 1) + 128 * ((mask >> i) & 1)) << (8 * i);
        }
        assert(active && !(active & ~mask));
        unsigned n, tips;
        assert(std::scanf("%u%u", &tips, &n) == 2 && tips <= 1 && n > 0 && n <= 256);
        if (tips) {
            assert(__builtin_popcount(mask) == 7 && __builtin_popcount(active) == 2);
            for (int i = 0; i < 8; ++i)
                if (active & (1U << i)) {
                    assert(((state >> (8 * i)) & 127) == 65);
                    assert(__builtin_popcount(free0[i]) == 5);
                    assert((i / 2) != (__builtin_ctz(255U ^ mask) / 2));
                }
        }
        memo.clear();
        for (unsigned r = 0; r < n; ++r) {
            U v = state;
            unsigned change;
            assert(std::scanf("%u", &change) == 1 && change < 256 && !(change & ~active));
            for (int i = 0; i < 8; ++i)
                if (change & (1U << i)) {
                    // 65 -> 9, 2 -> 74
                    v ^= 72ULL << (8 * i);
                }
            U val = tips && !change ? two_tips(v, active, active, __builtin_ctz(255U ^ mask))
                                    : close_star(v, false);
            std::printf("%llu ", val);
        }
        std::printf("\n");
    }
    return 0;
}
#else
// The unmodified prefix of wilson_star_caps.cpp before its main function.
#include "lowest_star_engine.h"
#include <cstdlib>

static bool lower(int x) {
    for (int i = 0; i < 4; i++) {
        int t = x / stride(i) % 64 - 32;
        if (t)
            return t < 0;
    }
    return false;
}

// Forbid every face whose least vertex is negative in the lexicographic order.
// Sites beyond this neighborhood are never inspected in the bounded prefix.
static void boundary(int x, int i, int radius) {
    if (i < 4) {
        for (int z = -radius; z <= radius; z++)
            boundary(x + z * stride(i), i + 1, radius - std::abs(z));
        return;
    }
    if (lower(x)) {
        for (int k = 0; k < 6; k++)
            faces[6 * x + k] = 4;
        for (int k = 0; k < 4; k++)
            edges[4 * x + k].f = 6;
    } else {
        for (int j = 0; j < 4; j++)
            if (lower(x - stride(j))) {
                level[x]++;
                for (int k = 0; k < 4; k++)
                    if (j != k)
                        edges[4 * x + k].f++;
            }
    }
}

// There are three available slots at the first link, on distinct axes.
// No symmetry is assumed between the four choices of this link.
static void first_list() {
    assert(lists.empty());
    List &l = lists[3 << 6];
    for (int code = 0; code < 64; code++) {
        int n[4] = {};
        for (int j = 0; j < 3; j++)
            n[(code >> (2 * j)) & 3]++;
        U v = price[0][n[1]][n[2]][n[3]][0];
        assert(v < 4 * one);
        if (v)
            l.moves.push_back({v, code});
    }
    std::sort(l.moves.begin(), l.moves.end(),
              [](Move a, Move b) { return a.w > b.w || (a.w == b.w && a.code < b.code); });
    assert(&getlist(0, 3, 0) == &l);
}

int main(int argc, char **argv) {
    assert(argc == 2 && argv[1][0] >= '0' && argv[1][0] <= '3' && !argv[1][1]);
    load();
    assert(tau == one && depth <= 24);
    boundary(origin, 0, depth + 5);
    first_list();
    active[0] = 4 * origin + argv[1][0] - '0';
    Edge root = edges[active[0]];
    assert(!root.a && root.f == 3);
    U out = run(0, 1, one, one);
    std::printf("%llu\n", out);
    for (int i = 0; i <= depth; i++)
        std::printf("%d %llu %llu %llu %llu %llu %llu\n", i, hits[i], cheapest[i], skipped[i],
                    cutcalls[i], prior[i], aftercost[i]);
    return 0;
}
#endif
