// Condition on the first link. Return each assignment and both possible
// end-processing orders to the exact Python comparison in wilson_link_ends.py.
#define WILSON_CONDITIONAL_ENDS
#include "wilson_vertex_closure.cpp"

int main() {
    int count = read_prices();
    while (count--) {
        unsigned mask;
        assert(std::scanf("%u", &mask) == 1 && mask < 256 && (mask & 1));
        for (int i = 0; i < 8; ++i) {
            assert(std::scanf("%u", &free0[i]) == 1);
            assert(!(free0[i] & ~mask) && !(free0[i] & (3U << (2 * (i / 2)))));
            assert((mask & (1U << i)) || !free0[i]);
        }
        U state = 0;
        unsigned queued = 0;
        for (int i = 0; i < 8; ++i) {
            int u;
            assert(std::scanf("%d", &u) == 1 && 0 <= u && u <= 2);
            assert(!u || (mask & (1U << i)));
            if (u)
                queued |= 1U << i;
            for (int j = 0; j < 8; ++j)
                assert(((free0[i] >> j) & 1) == ((free0[j] >> i) & 1));
            state |= U(u + 64 * (u % 2) + 128 * ((mask >> i) & 1)) << (8 * i);
        }
        assert(queued & 1);
        const U next = state & ~255ULL;
        const auto &actions = options(state & 127, free0[0]);
        assert(!actions.empty());
        std::printf("%zu", actions.size());
        for (int rev = 0; rev <= 1; ++rev) {
            memo.clear();
            transitions = 0;
            for (auto a : actions) {
                unsigned code = 0, fresh = 0;
                for (int i = 2; i < 8; ++i) {
                    const int val = (a.add >> (8 * i)) & 255;
                    if (!val)
                        continue;
                    assert(val == 1 || val == 9);
                    if (!(queued & (1U << i)))
                        ++fresh;
                    const unsigned bit = (a.flip >> (8 * i + 6)) & 1;
                    assert(val == 9 || bit);
                    const unsigned c = (val == 1 ? 1 : 2 + bit);
                    code |= c << (2 * (i - 2));
                }
                const U r = close_star((next + a.add) ^ a.flip, rev == 1);
                if (!rev)
                    std::printf(" %u %u %llu", code, fresh, a.w);
                std::printf(" %llu", r);
            }
        }
        std::printf("\n");
    }
}
