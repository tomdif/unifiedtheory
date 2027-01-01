// A positive test vector on nonbacktracking words with recent returns.
// Z^3 uses L=100 since the checked memory is at most 12.
// Compile with -ftrapv and assertions enabled.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
#ifdef NDEBUG
#error Assertions must be enabled.
#endif

using WordStep = std::array<int, 5>;
constexpr int rho = 683;  // numerator with denominator 1000

template<int R, int L>
void upper() {
    using Word = std::array<int, R - 1>;
    std::vector<Word> words;
    auto grow = [&](auto&& self, Word w, int i, int used) -> void {
        if (i == R - 1) {
            words.push_back(w);
            return;
        }
        // New axes enter with positive sign, in order of first appearance.
        for (int a = 0; a <= std::min(5, 2 * used); ++a) {
            if (i > 0 && (w[i-1] ^ a) == 1) continue;
            w[i] = a;
            self(self, w, i+1, std::max(used, 1 + a/2));
        }
    };
    grow(grow, Word{}, 0, 0);
    assert(std::is_sorted(words.begin(), words.end()));
    assert(words.size() < 2000000);
    std::vector<WordStep> graph;
    for (auto w : words) {
        WordStep next{};
        int k = 0;
        for (int a = 0; a < 6; ++a) {
            if ((a ^ w.back()) == 1) continue;
            int z[3] = {};
            bool hit = false;
            for (int j = R-1; j >= 0; --j) {
                int d = j == R-1 ? a : w[j];
                z[d/2] += 1 - 2*(d%2);
                if (z[0]%L == 0 && z[1]%L == 0 && z[2]%L == 0)
                    hit = true;
            }
            // Recanonicalize the last R-1 directions.
            int table[6] = {-1,-1,-1,-1,-1,-1};
            int used = 0;
            Word v{};
            for (int j = 1; j <= R-1; ++j) {
                int d = j == R-1 ? a : w[j];
                if (table[d] < 0) {
                    table[d] = used++;
                    table[d ^ 1] = used++;
                }
                v[j-1] = table[d];
            }
            auto it = std::lower_bound(words.begin(), words.end(), v);
            assert(it != words.end() && *it == v);
            int index = int(it - words.begin());
            next[k++] = hit ? -index-1 : index;
        }
        assert(k == 5);
        graph.push_back(next);
    }

    // Only the last exact quotient test is needed, with no convergence
    // assumption on the preceding search for a test vector.
    std::vector<long long> v(graph.size(), 1000000000000LL), x(v);
    for (int step = 1; step <= 45; ++step) {
        long long hi = 0, lo = 6000000000LL;
        int j = 0;
        for (auto h : graph) {
            long long a = 0;
            for (int k : h) a += k < 0 ? rho*v[-k-1] : 1000*v[k];
            assert(0 < v[j] && v[j] <= 1000000000000LL);
            long long q = (long long)(((__int128)a*1000000 + v[j]-1) / v[j]);
            hi = std::max(hi, q);
            lo = std::min(lo, q);
            x[j++] = (a+4999)/5000;
        }
        if (step == 45) {
            std::cout << R << ' ' << L << ' ' << rho << ' ' << graph.size()
                      << ' ' << lo << ' ' << hi << ' '
                      << *std::min_element(v.begin(),v.end()) << ' '
                      << *std::max_element(v.begin(),v.end()) << '\n';
        }
        v.swap(x);
    }
}

int main() {
    upper<10, 100>();
    upper<12, 5>();
    upper<10, 4>();
}

