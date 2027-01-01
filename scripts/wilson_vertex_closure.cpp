// Local vertex bound. Each number is a nonnegative numerator at scale 2^50.
// See WILSON_VERTEX_CLOSURE.md. Compile with assertions enabled.
#ifdef NDEBUG
#error "The certificate uses checked integer arithmetic"
#endif

#include <cassert>
#include <cstdio>
#include <unordered_map>
#include <vector>

using U = unsigned long long;
static_assert(sizeof(U) == 8, "64-bit words required");
constexpr U one = 1ULL << 50;
constexpr U max_num = 1ULL << 62;

static U mul(U a, U b) {
    assert(a <= max_num && b <= max_num);
    __uint128_t x = ((__uint128_t)a*b + one - 1) >> 50;
    assert(x <= max_num);
    return (U)x;
}

struct Item { int code; U w; };
struct Word { U add, flip, w; };
static std::vector<Item> words[7][7][7][2];
static bool present[7][7][7][2];
static std::unordered_map<unsigned, std::vector<Word>> moves;
static std::unordered_map<U,U> memo;
static unsigned free0[8];
static U transitions;

// node = u + 8h + 64p. The top bit, if present, means not yet finalized.
// Free slots are the original neighbors still unfinalized. A choice applies
// increments to the corresponding neighbor bytes and toggles their parities.
static const std::vector<Word>& options(int node, unsigned mask) {
    const unsigned key = node*256 + mask;
    auto hit = moves.find(key);
    if (hit != moves.end()) return hit->second;
    auto& actions = moves[key];
    const int u = node&7, h = (node>>3)&7, p = (node>>6)&1;
    const int f = 6-u-__builtin_popcount(mask);
    assert(0 < u && u <= 6 && h <= u && 0 <= f && f <= 5);
    assert(present[u][f][h][p]);
    for (auto word : words[u][f][h][p]) {
        int code = word.code;
        U add = 0, flip = 0;
        for (unsigned m=mask; m; m &= m-1) {
            const int i = __builtin_ctz(m), c = code&3;
            code >>= 2;
            if (c > 0) add |= (c == 1 ? 1ULL : 9ULL) << (8*i);
            if (c&1) flip |= 64ULL << (8*i);
        }
        assert(code == 0);
        actions.push_back({add, flip, word.w});
    }
    return actions;
}

// No reference into memo is held over a recursive call. Rehashes of moves
// preserve pointers to its elements. A move list is never modified after use.
static U close_star(U state, bool reverse) {
    auto hit = memo.find(state);
    if (hit != memo.end()) return hit->second;
    unsigned mask = 0;
    int e = -1, price = 100;
    for (int i=0; i<8; ++i)
        if ((state >> (8*i)) & 128) mask |= 1U << i;
    for (int j=0; j<8; ++j) {
        const int i = reverse ? 7-j : j;
        const int u = (state >> (8*i)) & 7;
        if (!u) continue;
        const int h = (state >> (8*i+3)) & 7;
        const int c = __builtin_popcount(free0[i]&mask);
        assert((mask & (1U << i)) && h <= u && u+c <= 6);
        const int score = reverse ? c : 10*c-u;
        if (score < price) { price = score; e = i; }
    }
    if (e < 0) return one;
    const U next = state & ~(255ULL << (8*e));
    const auto& actions = options(int(state >> (8*e)) & 127, free0[e]&mask);
    transitions += actions.size();
    U sum = 0;
    for (auto a : actions) {
        // Each recipient has at least this one free slot, hence its
        // count and high count are both <= 5. Byte addition cannot carry.
        const U r = close_star((next + a.add) ^ a.flip, reverse);
        sum += mul(a.w, r);
        assert(sum <= max_num);
    }
    memo.emplace(state, sum);
    return sum;
}

static int read_prices() {
    int count;
    assert(std::scanf("%d", &count) == 1 && count > 0);
    while (count--) {
        int u,f,h,p,n;
        assert(std::scanf("%d%d%d%d%d", &u,&f,&h,&p,&n) == 5);
        assert(1 <= u && u <= 6 && 0 <= f && f <= 6-u && 0 <= h && h <= u);
        assert(0 <= p && p <= 1 && 0 <= n && n <= 1024);
        assert(!present[u][f][h][p]);
        present[u][f][h][p] = true;
        int previous = -1;
        for (int i=0; i<n; ++i) {
            Item a;
            assert(std::scanf("%d%llu", &a.code,&a.w) == 2);
            assert(a.code > previous && a.code < (1 << (2*(6-u-f))));
            assert(0 < a.w && a.w <= max_num);
            previous = a.code;
            words[u][f][h][p].push_back(a);
        }
    }
    assert(std::scanf("%d", &count) == 1 && count > 0);
    return count;
}

#ifndef WILSON_CONDITIONAL_ENDS
int main() {
    int count = read_prices();
    while (count--) {
        unsigned mask;
        assert(std::scanf("%u", &mask) == 1 && mask < 256);
        for (int i=0; i<8; ++i) {
            assert(std::scanf("%u", &free0[i]) == 1);
            assert(!(free0[i]&~mask) && !(free0[i]&(3U << (2*(i/2)))));
            assert((mask&(1U<<i)) || !free0[i]);
        }
        U state = 0;
        for (int i=0; i<8; ++i) {
            int u;
            assert(std::scanf("%d", &u) == 1 && 0 <= u && u <= 2);
            assert(!u || (mask&(1U<<i)));
            for (int j=0; j<8; ++j)
                assert(((free0[i]>>j)&1) == ((free0[j]>>i)&1));
            state |= U(u + 64*(u%2) + 128*((mask>>i)&1)) << (8*i);
        }
        for (int j=0; j<2; ++j) {
            memo.clear();
            transitions = 0;
            U res = close_star(state, j == 1);
            std::printf("%llu %zu %llu%c", res, memo.size(), transitions, j ? '\n' : ' ');
        }
    }
}
#endif
