// Integer upper bounds on rooted closed surfaces. See WILSON_FRONTIER.md.
#if defined(NDEBUG)
#error "Build with assertions enabled"
#endif
#include <cstdio>

#include <cassert>
#include <algorithm>
#include <vector>

#include <unordered_map>
using U = unsigned long long;
using W = __uint128_t;
constexpr int B = 55;
constexpr U one = 1ULL << B, limit = 1ULL << 63;
static U mul(U x, U y) {
    W r = (W(x) * y + one - 1) >> B;
    assert(r < limit);
    return U(r);
}
static U add(U x, U y) {
    assert(x < limit && y < limit && x + y < limit);
    return x + y;
}
static U fromwide(W r) {
    assert(r < (W(1) << 125));
    r = (r + one - 1) >> B;
    assert(r < limit);
    return U(r);
}
constexpr int maxD = 24, maxQ = 18 + 14 * maxD + 8;
static U price[128][7][7][7][2]; // u+8h+64p,i,j,k,flat
static bool seen[128][7][2];
static U future[128][7][2];
static U tau;
static int depth;
static U floorval, refine;
static unsigned char inc[4] = {0, 1, 9, 9};
static int incr(int a, int t) { return (a + inc[t]) ^ ((t & 1) << 6); }
struct Move {
    U w;
    int code;
};
struct List {
    std::vector<Move> moves;
};
static std::unordered_map<int, List> lists;
static int pair_key(int code) {
    // Sort each pair of slots, then sort the three pairs (root only).
    int r[3];
    for (int i = 0; i < 3; i++) {
        int u = code & 3, v = (code >> 2) & 3;
        code >>= 4;
        r[i] = std::min(u, v) + 4 * std::max(u, v);
    }
    std::sort(r, r + 3);
    return r[0] + 16 * r[1] + 256 * r[2];
}
static const List &getlist(int a, int c, int fm) {
    // If initial count=1, fm points to the possible continuation in the same plane.
    // For count=2 the flag means the two incoming slots are opposite.
    const int key = (a << 10) + (c << 6) + fm;
    auto it = lists.find(key);
    if (it != lists.end())
        return it->second;
    auto &l = lists[key];
    int n = 1 << (2 * c);
    U root[4096] = {};
    for (int k = 0; k < n; k++) {
        int i = 0, j = 0, z = 0, aim = 0;
        for (int t = 0; t < c; t++) {
            int b = (k >> (2 * t)) & 3;
            i += b == 1;
            j += b == 2;
            z += b == 3;
            if (b == 1)
                aim |= 1 << t;
        }
        int flat = 0;
        if (a == 0 && i == 2)
            flat = pair_key(k) == (5 << 8);
        if ((a & 7) == 1 && i == 1)
            flat = bool(fm & aim);
        if ((a & 7) == 2 && i == 0)
            flat = fm;
        U v = price[a][i][j][z][flat];
        if (!v)
            continue;
        if (a == 0) {
            int m = pair_key(k);
            root[m] = add(root[m], v);
        } else
            l.moves.push_back({v, k});
    }
    if (!a)
        for (int k = 0; k < n; k++)
            if (root[k])
                l.moves.push_back({root[k], k});
    // At most 4096 products of this numerator and a factor <= one go into the accumulator.
    assert(l.moves.size() <= 4096);
    for (auto m : l.moves)
        assert(m.w < 4 * one);
    std::sort(l.moves.begin(), l.moves.end(),
              [](const Move &x, const Move &y) { return x.w > y.w || (x.w == y.w && x.code < y.code); });
    return l;
}
static void load() {
    int b, n;
    assert(scanf("%d%d%llu%llu%llu%d", &b, &depth, &tau, &floorval, &refine, &n) == 6);
    assert(b == B && depth >= 1 && depth <= maxD && tau > 0 && tau <= one && n > 0);
    assert(floorval < one && (refine == 1 || refine == 2));
    while (n--) {
        int a, i, j, k, f;
        U w;
        assert(scanf("%d%d%d%d%d%llu", &a, &i, &j, &k, &f, &w) == 6);
        assert(0 <= a && a < 128 && 0 <= i && 0 <= j && 0 <= k && i + j + k + (a & 7) <= 6 && 0 <= f &&
               f < 2);
        assert(!price[a][i][j][k][f] && w > 0);
        price[a][i][j][k][f] = w;
    }
    assert(scanf("%d", &n) == 1 && n > 0);
    while (n--) {
        int a, f, g;
        U w;
        assert(scanf("%d%d%d%llu", &a, &f, &g, &w) == 4);
        assert(0 < a && a < 128 && 0 <= f && f + (a & 7) <= 6 && 0 <= g && g < 2 && w <= tau);
        assert(!seen[a][f][g]);
        seen[a][f][g] = true;
        future[a][f][g] = w;
    }
}
constexpr int stride(int i) { return 1 << (6 * i); }
constexpr int sites = 1 << 24;
constexpr int origin = 32 * (1 + 64 + 4096 + 262144);
// Each base coordinate is centered at 32. 24 expansions fit with spare room.
static int plane(int i, int j) {
    static constexpr int m[4][4] = {{-1, 0, 1, 2}, {0, -1, 3, 4}, {1, 3, -1, 5}, {2, 4, 5, -1}};
    return m[i][j];
}
struct Edge {
    unsigned char a, f, g;
}; // encoded counts, forbidden count, first plane index or flat bit
static Edge after(Edge cur, int t, int dir) {
    int u = cur.a & 7;
    if (!t)
        cur.f++;
    else {
        cur.a = incr(cur.a, t);
        cur.g = u == 0 ? dir : (u == 1 && cur.g == dir);
    }
    assert((cur.a & 7) + cur.f <= 6);
    return cur;
}
static U cap(Edge c) {
    if (!c.a)
        return one;
    int flat = ((c.a & 7) == 2 && c.g);
    assert(seen[c.a][c.f][flat]);
    return future[c.a][c.f][flat];
}
static Edge edges[4 * sites];
static unsigned char faces[6 * sites]; // free=0, forbidden=4
static int active[maxQ];
static unsigned long long hits[maxD + 1], cheapest[maxD + 1], skipped[maxD + 1], cutcalls[maxD + 1];
static U prior[maxD + 1], aftercost[maxD + 1];
struct Slot {
    int face, id[3];
    Edge was[3], now[4][3];
    int dir[3];
    U bound[4];
};
// Every still free square using e has three other, unfinished edges.
// Different slots give disjoint triples, checked again in run.
static int slots(int e, Slot *s, int &fm) {
    const int site = e / 4, i = e & 3;
    for (int j = 0; j < 4; j++) {
        const int t = (site / stride(j)) & 63;
        assert(2 < t && t < 61);
    }
    int k = 0;
    const Edge cur = edges[e];
    fm = (cur.a & 7) == 2 && cur.g;
    for (int j = 0; j < 4; j++)
        if (j != i) {
            int pl = plane(i, j);
            for (int neg = 0; neg < 2; neg++) {
                int x = site - neg * stride(j);
                int p = x * 6 + pl;
                if (faces[p])
                    continue;
                Slot &q = s[k];
                q.face = p;
                q.id[0] = x * 4 + j;
                q.id[1] = (x + stride(i)) * 4 + j;
                q.id[2] = (x + (1 - neg) * stride(j)) * 4 + i;
                q.dir[0] = q.dir[1] = i;
                q.dir[2] = j;
                if ((cur.a & 7) == 1 && cur.g == j)
                    fm |= 1 << k;
                k++;
            }
        }
    assert(k + (cur.a & 7) + cur.f == 6);
    return k;
}
static void prep(Slot &s) {
    for (int j = 0; j < 3; j++)
        s.was[j] = edges[s.id[j]];
    for (int t = 0; t < 4; t++) {
        U v = one;
        for (int j = 0; j < 3; j++) {
            Edge e = s.now[t][j] = after(s.was[j], t, s.dir[j]);
            v = mul(v, cap(e));
        }
        s.bound[t] = v;
    }
}
static unsigned char level[sites];
// level[x] counts processed links at the lattice vertex x.
static int choose(int q) {
    int best = -1, score = 999999;
    for (int i = 0; i < q; i++) {
        Edge v = edges[active[i]];
        const int u = v.a & 7;
        const int e = active[i];
        int x = level[e / 4], y = level[e / 4 + stride(e & 3)];
        if (x < y)
            std::swap(x, y);
        // Prefer fewer remaining slots. Mode 2 next favors vertices with more finished neighbors.
        const int s = (refine == 1) ? (512 * (6 - u - v.f) - 64 * u - 8 * x - y)
                                    : 512 * (6 - u - v.f) - 64 * x - 8 * y - u;
        if (s < score || (s == score && active[i] < active[best])) {
            score = s;
            best = i;
        }
    }
    return best;
}
static unsigned char touch[4 * sites];
// Upper bound in units of 2^-55. mass pays the entire prefix.
// bound pays its pending links. Keep the better of the current bound
// and the expansion. At the empty prefix only the expansion is valid.
static U run(int d, int q, U mass, U bound) {
    hits[d]++;
    assert(mass < limit);
    if (!q)
        return mass;
    U before = mul(mass, bound);
    if (d && (!before || d >= depth || before <= floorval)) {
        cutcalls[d]++;
        return before;
    }
    int at = choose(q);
    assert(0 <= at && at < q);
    std::swap(active[at], active[q - 1]);
    int e = active[--q];
    level[e / 4]++;
    level[e / 4 + stride(e & 3)]++;
    Slot s[6];
    int fm, c = slots(e, s, fm);
    const auto &list = getlist(edges[e].a, c, fm);
    U fixed = one;
    for (int j = 0; j < c; j++) {
        prep(s[j]);
        for (int k : s[j].id) {
            assert(k != e && !touch[k]);
            touch[k] = 1;
        }
    }
    for (int j = 0; j < q; j++)
        if (!touch[active[j]])
            fixed = mul(fixed, cap(edges[active[j]]));
    for (int j = 0; j < c; j++)
        for (int k : s[j].id)
            touch[k] = 0;
    U sum = 0;
    W rough = 0;
    if (fixed)
        for (auto m : list.moves) {
            int code = m.code;
            U v = fixed;
            for (int j = 0; j < c; j++) {
                v = mul(v, s[j].bound[code & 3]);
                code >>= 2;
            }
            if (!v)
                continue;
            U next = mul(mass, m.w);
            if (d + 1 == depth || mul(next, v) <= floorval) {
                // Group tiny siblings before upward rounding. v pays all
                // remaining queued links after this exact assignment.
                cheapest[d]++;
                rough += W(m.w) * v;
                continue;
            }
            int nq = q;
            code = m.code;
            for (int j = 0; j < c; j++) {
                int t = code & 3;
                code >>= 2;
                faces[s[j].face] = t ? t : 4;
                for (int z = 0; z < 3; z++) {
                    int o = s[j].id[z];
                    edges[o] = s[j].now[t][z];
                    if (t && !s[j].was[z].a) {
                        assert(nq < maxQ);
                        active[nq++] = o;
                    }
                }
            }
            U res = run(d + 1, nq, next, v);
            sum = add(sum, res);
            for (int j = 0; j < c; j++) {
                faces[s[j].face] = 0;
                for (int z = 0; z < 3; z++)
                    edges[s[j].id[z]] = s[j].was[z];
            }
            if (d && sum >= before) {
                skipped[d]++;
                break;
            }
        }
    sum = add(sum, mul(mass, fromwide(rough)));
    level[e / 4]--;
    level[e / 4 + stride(e & 3)]--;
    active[q] = e;
    std::swap(active[at], active[q]);
    prior[d] = add(prior[d], before);
    aftercost[d] = add(aftercost[d], sum);
    return d ? std::min(sum, before) : sum;
}
int main() {
    load();
    active[0] = 4 * origin;
    U out = run(0, 1, one, one);
    printf("%llu\n", out);
    for (int i = 0; i <= depth; i++)
        printf("%d %llu %llu %llu %llu %llu %llu\n", i, hits[i], cheapest[i], skipped[i], cutcalls[i],
               prior[i], aftercost[i]);
}
