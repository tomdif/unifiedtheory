// Integer enclosure for the marked contact tree in WILSON_PARALLEL_CONTACTS.md.
// Arguments are the eight-bit mask, the three-bit seam character and the pass type.
// Output has the degree and four (lower,upper) pairs in units of 2^(-180).
#ifdef NDEBUG
#error Assertions must be enabled
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
using namespace std;
constexpr int V = 216, E = 648, N = 68, NR = N + 2;
using Hi = __int128_t;
constexpr int WORD = 60;
constexpr int64_t B0 = int64_t(1) << WORD;
constexpr int64_t Low = B0 - 1;
constexpr Hi U2 = Hi(B0) * B0;

// Signed fixed point with denominator B0^3. An I holds the numerator
// hi * B0 + lo with 0 <= lo < B0. The high part has eight spare bits.
struct I {
    Hi hi;
    int64_t lo;
    constexpr I() : hi(0), lo(0) {}
    constexpr I(int x) : hi(x < 0 ? -1 : 0), lo(x & Low) {}
    constexpr I(Hi a, int64_t b) : hi(a), lo(b) {}
    constexpr bool operator<(I b) const { return hi < b.hi || (hi == b.hi && lo < b.lo); }
    constexpr bool operator<=(I b) const { return !(b < *this); }
    constexpr bool operator>(I b) const { return b < *this; }
    constexpr bool operator>=(I b) const { return !(b > *this); }
    constexpr bool operator==(I b) const { return hi == b.hi && lo == b.lo; }
    constexpr bool operator!() const { return hi == 0 && lo == 0; }
    constexpr I operator+(I b) const {
        int64_t t = lo + b.lo;
        return I(hi + b.hi + (t >> WORD), t & Low);
    }
    constexpr I operator-(I b) const {
        int64_t t = lo - b.lo;
        return I(hi - b.hi + (t >> WORD), t & Low);
    }
    constexpr I operator-() const { return I() - *this; }
    constexpr I &operator+=(I b) { return *this = *this + b; }
    constexpr I &operator-=(I b) { return *this = *this - b; }
    I floorDiv(int n) const {
        Hi r = hi % n;
        Hi a = hi / n;
        if (r < 0) {
            r += n;
            a--;
        }
        return I(a, int64_t((r * B0 + lo) / n));
    }
    constexpr I operator*(int n) const {
        Hi p = Hi(lo) * n;
        return I(hi * n + (p >> WORD), p & Low);
    }
};
constexpr I operator*(int a, I b) { return b * a; }
constexpr I unit = I(U2, 0);
// Discarded fraction in [0,1), two nonnegative terms <1, one <1/B0.
inline I prod(I x, I y) {
    int64_t a = x.hi >> WORD, b = x.hi & Low, c = x.lo;
    int64_t d = y.hi >> WORD, e = y.hi & Low, f = y.lo;
    Hi tail = Hi(a) * f + Hi(b) * e + Hi(c) * d;
    Hi mid = Hi(a) * e + Hi(b) * d + (tail >> WORD);
    return I(Hi(a) * d + (mid >> WORD), mid & Low);
}
inline I upmul(I a, I b) { return prod(a, b) + 4; }
inline I ab(I a) { return a < 0 ? -a : a; }
string str(I a) {
    if (a < 0)
        return "-" + str(-a);
    string s;
    do {
        I b = a.floorDiv(10);
        s += char('0' + int((a - b * 10).lo));
        a = b;
    } while (!!a);
    reverse(s.begin(), s.end());
    return s;
}

struct F {
    I l = 0, h = 0;
    F() = default;
    F(int a) : l(a * unit), h(l) {}
    F(I m, I n) : l(m), h(n) { assert(m <= n); }
    I mag() const { return max(ab(l), ab(h)); }
    I width() const { return h - l; }
    F &operator+=(F a) {
        l += a.l;
        h += a.h;
        return *this;
    }
    F &operator-=(F a) {
        l -= a.h;
        h -= a.l;
        return *this;
    }
    F operator-() const { return F(-h, -l); }
    F operator+(F a) const { return F(l + a.l, h + a.h); }
    F operator-(F a) const { return F(l - a.h, h - a.l); }
    F operator*(F b) const {
        if ((!l && !h) || (!b.l && !b.h))
            return F(0);
        assert(mag() <= 4 * unit && b.mag() <= 4 * unit);
        I q = prod(l, b.l), r = prod(l, b.h), s = prod(h, b.l), t = prod(h, b.h);
        return F(min(min(q, r), min(s, t)), max(max(q, r), max(s, t)) + 4);
    }
    F operator/(int d) const {
        assert(d > 0);
        return F(l.floorDiv(d), -(-h).floorDiv(d));
    }
};
F operator*(int i, F b) {
    assert(i >= 0);
    return F(i * b.l, i * b.h);
}
F frac(int i, int d) {
    assert(i >= 0 && i <= d && d > 0);
    I q = unit.floorDiv(d);
    I r = unit - q * d;
    I a = q * i + (r * i).floorDiv(d);
    return F(a, a + 1);
}
ostream &operator<<(ostream &o, F a) { return o << str(a.l) << " " << str(a.h); }
using P = array<F, NR>;
// All series in the first argument have even powers.
F coef(P const &x, P const &y, int n) {
    F v = 0;
    for (int i = 0; i <= n; i += 2)
        v += x[i] * y[n - i];
    return v;
}
void exponent(P const &x, P &y, int n) {
    if (!n)
        y[0] = 1;
    else {
        F v = 0;
        for (int i = 2; i <= n; i += 2)
            v += i * (x[i] * y[n - i]);
        y[n] = v / n;
    }
}
// Bipartite matrix indexing. The first index is the ordinary vertex.
int alt(int i) { return ((i / 36) + (i / 6) % 6 + i % 6) % 2; }
int orderV[V], nums[2][V / 2];
void prepareV() {
    int k[2] = {};
    for (int i = 0; i < V; i++) {
        int r = alt(i);
        nums[r][k[r]] = i;
        orderV[i] = k[r]++;
    }
    assert(k[0] == V / 2 && k[1] == V / 2);
}

constexpr int stride[3] = {36, 6, 1};
int plusx(int a, int j) {
    int d = stride[j];
    return a + (a / d % 6 == 5 ? -5 : 1) * d;
}
array<int, 2> tips[E];
array<int, 6> adj[V], nbr[V];
array<int, 4> plaq[E], inc[E];
array<int, 13> linked[E];
bool dis[E], cut[E], disq[E];
// The marked pass is at the origin. F1 and F2 are its links.
int typ, F1, F2, J1, J2;
void init(int mask, int flux) {
    int n[V] = {}, ne[E] = {};
    for (int v = 0; v < V; v++)
        for (int j = 0; j < 3; j++) {
            int e = 3 * v + j, u = plusx(v, j);
            tips[e] = {v, u};
            cut[e] = (v > u) && ((flux >> j) & 1);
            int a = n[v]++, b = n[u]++;
            adj[v][a] = e;
            adj[u][b] = e;
            nbr[v][a] = u;
            nbr[u][b] = v;
            int m = 0, k = (j + 1) % 3, l = (j + 2) % 3;
            plaq[e] = {3 * v + k, 3 * v + l, 3 * plusx(v, l) + k, 3 * plusx(v, k) + l};
            for (int t : plaq[e]) {
                inc[t][ne[t]++] = e;
                m++;
            }
            assert(m == 4);
            dis[e] = false;
        }
    int x[4] = {6, 30, 1, 5};
    for (int i = 0; i < 4; i++)
        if ((mask >> i) & 1)
            dis[3 * x[i]] = true;
    F1 = 0;
    F2 = typ == 0 ? 1 : 3 * 180;
    J1 = 36;
    J2 = typ == 0 ? 6 : 180;
    int y[4] = {36, 180, 1, 5};
    for (int i = 0; i < 4; i++)
        if ((mask >> (i + 4)) & 1)
            dis[typ == 0 ? 3 * y[i] + 1 : 3 * (180 + x[i])] = true;
    if (typ == 2) {
        dis[1] = dis[2] = dis[30 * 3 + 1] = dis[5 * 3 + 2] = true;
    }
    for (int a = 0; a < E; a++) {
        assert(ne[a] == 4);
        int i = 0;
        linked[a][i++] = a;
        disq[a] = false;
        for (int e : plaq[a]) {
            if (dis[e])
                disq[a] = true;
            for (int b : inc[e])
                if (b != a)
                    linked[a][i++] = b;
        }
        assert(i == 13 && n[a / 3] == 6);
        auto list = linked[a];
        sort(list.begin(), list.end());
        assert(adjacent_find(list.begin(), list.end()) == list.end());
    }
}
// R is the inverse of the vertex matrix as a formal power series.
// Store one parity and compute one triangle only. Entries are centers
// with one common rigorous bound rad per coefficient.
struct Kernel {
    P G[E], K[E], D[V], mark[E];
    I R[NR][V][V / 2];
    I mag[NR] = {}, rad[NR] = {}, U[NR] = {}, W[NR] = {};
    F val(int m, int i, int j) const {
        assert((alt(i) ^ alt(j)) == (m & 1));
        I a = R[m][i][orderV[j]];
        return F(a - rad[m], a + rad[m]);
    }
    F pairmark(int e, int f, int i, int j, int n) {
        F z = 0;
        for (int a = 1; a < n; a++)
            for (int b = 1; a + b <= n; b++) {
                F x = (a % 2 ? K[e][a] : -G[e][a]), y = (b % 2 ? K[f][b] : -G[f][b]);
                z += x * y * val(n - a - b, a % 2 ? i : 0, b % 2 ? j : 0);
            }
        return z;
    }
    void start() {
        for (int i = 0; i < V; i++)
            R[0][i][orderV[i]] = unit;
        mag[0] = unit;
    }
    void invert(int m) {
        // Uniform row bounds on the magnitudes and widths of the input matrices.
        for (int i = 0; i < V; i++) {
            I a = 0, b = 0;
            if (m % 2)
                for (int e : adj[i]) {
                    a += K[e][m].mag();
                    b += K[e][m].width();
                }
            else {
                a = D[i][m].mag();
                b = D[i][m].width();
            }
            U[m] = max(U[m], a);
            W[m] = max(W[m], b);
        }
        I total = 0;
        for (int d = 1; d <= m; d++) {
            total += U[d];
            assert(total <= 2 * unit && W[d] <= 4 * unit);
            rad[m] += upmul(U[d], rad[m - d]) + upmul(W[d], mag[m - d]) + 24;
        }
        assert(total <= 2 * unit && rad[m] < unit);
        for (int i = 0; i < V; i++) {
            int parity = alt(i) ^ (m & 1), start = orderV[i] + ((m & 1) && alt(i));
            I *dst = R[m][i];
            auto apply = [&](I z, const I *src) {
                if (!z)
                    return;
                for (int j = start; j < V / 2; j++)
                    dst[j] += prod(z, src[j]);
            };
            for (int d = 2; d <= m; d += 2)
                apply(-D[i][d].l, R[m - d][i]);
            for (int j = 0; j < 6; j++) {
                int e = adj[i][j], q = nbr[i][j];
                for (int d = 1; d <= m; d += 2)
                    apply(K[e][d].l, R[m - d][q]);
            }
            for (int j = start; j < V / 2; j++) {
                mag[m] = max(mag[m], ab(dst[j]));
                R[m][nums[parity][j]][orderV[i]] = dst[j];
            }
        }
        assert(mag[m] <= unit);
    }

    void step(int n, P *L, F w) {
        // x=z w L. K=x(1+G), G=x K
        for (int e = 0; e < E; e++)
            if (!dis[e]) {
                F s = cut[e] ? -w : w;
                K[e][n - 1] = s * (L[e][n - 2] + coef(L[e], G[e], n - 2));
                G[e][n] = s * coef(L[e], K[e], n - 1);
                for (int u : tips[e])
                    D[u][n] += G[e][n];
            }
        invert(n - 1);
        for (int e = 0; e < E; e++)
            if (!dis[e]) {
                int i = tips[e][0], j = tips[e][1];
                F y = G[e][n];
                for (int k = 2; k <= n; k += 2) {
                    y -= (G[e][k] + coef(G[e], G[e], k)) * (val(n - k, i, i) + val(n - k, j, j));
                    y += (K[e][k - 1] + 2 * coef(G[e], K[e], k - 1)) * val(n - k + 1, i, j);
                }
                mark[e][n] = y;
            }
        if (n < N)
            invert(n);
    }
};
Kernel K[2];
P U[E], Vx[V], A[E], A4[E], C[E], S[E], Hm[E], Gx[E], J[E];
P L[E], Lexp[E], Z[E], T3[E], T4[E], T5[E];
P CM;
// Fixed point variables U, Hm and J. Update in ascending degree.
F w = frac(156650, 1000000), t = frac(958696, 1000000), rate = frac(867 * 867, 1000000),
  pen = frac(429, 1000);
void run() {
    const F z4 = w * w * w * w * (F(1) + 3 * t * t * t * t);
    for (auto &k : K)
        k.start();
    for (int n = 2; n <= N; n += 2) {
        for (int e = 0; e < E; e++)
            if (!dis[e]) {
                L[e][n - 2] = U[e][n - 2];
                for (int p : inc[e])
                    L[e][n - 2] += Hm[p][n - 2];
                exponent(L[e], Lexp[e], n - 2);
            }
        K[0].step(n, Lexp, w);
        K[1].step(n, Lexp, w * t);
        if (n < 4)
            continue;
        for (int p = 0; p < E; p++)
            if (!disq[p]) {
                int m = n - 4;
                for (int e : plaq[p]) {
                    Z[p][m] += U[e][m];
                    T3[p][m] += L[e][m];
                }
                T4[p][m] = Z[p][m];
                for (int r : linked[p])
                    T4[p][m] += Hm[r][m];
                exponent(Z[p], S[p], m);
                exponent(T3[p], T5[p], m);
                exponent(T4[p], Gx[p], m);
                Hm[p][n] = z4 * rate * Gx[p][m];
            }
        if (n >= 6)
            for (int e = 0; e < E; e++) {
                C[e][n] = K[0].mark[e][n] + 3 * K[1].mark[e][n];
                for (int p : inc[e])
                    C[e][n] -= z4 * T5[p][n - 4];
            }
        for (int p = 0; p < E; p++)
            if (!disq[p]) {
                for (int e : plaq[p])
                    J[p][n] += rate * C[e][n];
                for (int r : linked[p])
                    J[p][n] += coef(Hm[r], J[r], n);
                int m = n - 4;
                A4[p][n] = z4 * (Gx[p][m] - S[p][m] + coef(Gx[p], J[p], m));
            }
        for (int e = 0; e < E; e++) {
            F y = C[e][n];
            for (int p : inc[e])
                y += A4[p][n];
            A[e][n] = y;
            CM[n] += y / n;
            for (int v : tips[e])
                Vx[v][n] += y;
        }
        for (int e = 0; e < E; e++) {
            for (int v : tips[e])
                U[e][n] += Vx[v][n] / 4 - pen * A[e][n];
        }
        F cp = K[0].pairmark(F1, F2, J1, J2, n) + 3 * K[1].pairmark(F1, F2, J1, J2, n);
        F rp = cp;
        if (typ == 0)
            rp += A4[2][n] - z4 * T5[2][n - 4];
        if (n == 4 || n == 6 || n == 18 || n == N) {
            F s = 0;
            for (int f : adj[0])
                if (f != 0) {
                    int j = tips[f][0] + tips[f][1];
                    s += K[0].pairmark(0, f, 36, j, n);
                }
            F d = s - K[0].mark[0][n];
            assert(d.l <= 0 && d.h >= 0);
        }
        cout << n << " " << CM[n] << " " << A[0][n] << " " << rp << " " << cp << "\n";
    }
}
int main(int argc, char **argv) {
    assert(argc == 4);
    typ = atoi(argv[3]);
    assert(0 <= typ && typ < 3 && 0 <= atoi(argv[1]) && atoi(argv[1]) < 256 && 0 <= atoi(argv[2]) &&
           atoi(argv[2]) < 8);
    prepareV();
    init(atoi(argv[1]), atoi(argv[2]));
    run();
}
