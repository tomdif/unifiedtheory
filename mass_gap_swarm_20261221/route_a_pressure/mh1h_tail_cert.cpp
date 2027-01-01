// Checked int64/int128 outward-rounded C++17 UBSan certifier for Theorem MH1H-2:
// (1) Straight-vs-Turn Theorem E126-1 (zero extra DP state, exact corner c_v=0 on straight m_v=1!)
// (2) Exact 2D (n1, k, r) zero-undercounting vertex-disjoint-square-peeled B_8-core recurrence!
// Compile: g++ -O3 -std=c++17 -Wall -Wextra -Werror -ftrapv -fsanitize=signed-integer-overflow,undefined
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <string>
#include <vector>

#ifdef NDEBUG
#error Assertions are required for certified outward rounding.
#endif

using namespace std;
using I = int64_t;
using Big = __int128_t;

constexpr int L = 6, V = L * L * L, tail_v = 180, den = 1000, N = 260;
constexpr I planeUnit = 100000000000LL;   // 10^11
constexpr I unit      = 10000000000000LL; // 10^13
using Vec   = array<I, V>;
using Row   = array<I, V + 1>;
using Point = array<int, 3>;

static inline I up_div(I x, I y) {
    assert(y > 0);
    return x <= 0 ? x / y : (x + y - 1) / y;
}

static inline I up_big(Big x, Big y) {
    assert(y > 0);
    Big z = (x <= 0) ? (x / y) : ((x + y - 1) / y);
    assert(z < (Big(1) << 62) && z > -(Big(1) << 62));
    return I(z);
}

static inline I upper_pos(Big x, I y) {
    assert(x >= 0 && y > 0);
    Big z = (x + y - 1) / y;
    assert(z < (Big(1) << 62));
    return I(z);
}

static inline I mult_u(I x, I y) {
    assert(x >= 0 && y >= 0);
    return upper_pos(Big(x) * y, unit);
}

static int pack(Point x) {
    int i = 0;
    for (int y : x) i = i * L + (y % L + L) % L;
    return i;
}
static Point decode(int i) { return {i / (L * L), i / L % L, i % L}; }
static int shifted(int i, int h) {
    auto p = decode(i);
    p[h % 3] += h < 3 ? 1 : -1;
    return pack(p);
}

struct Plane { I a = 0; Vec b{}; };
using Table = array<Plane, V + 1>;
struct Child { array<int, V> map; int v; bool is_straight; };
static array<Child, 5> moves;

static void build_moves() {
    int j = 0;
    for (int h : {0, 1, 2, 4, 5}) {
        auto &o = moves[j++];
        int sign = h < 3 ? 1 : -1;
        o.v = shifted(0, h);
        o.is_straight = (h == 0);
        for (int i = 0; i < V; i++) {
            auto p = decode(i);
            p[h % 3] -= sign;
            swap(p[0], p[h % 3]);
            p[0] *= sign;
            o.map[i] = pack(p);
        }
        assert(o.v != 0 && o.v != tail_v && o.map[o.v] == 0 && o.map[0] == tail_v);
        auto chk = o.map;
        sort(chk.begin(), chk.end());
        for (int i = 0; i < V; i++) assert(chk[i] == i);
    }
}

static Plane step_plane(const Table &old, int r, int rate, int gam_m, I cap) {
    int t = r - 2;
    Big a = 0;
    array<Big, V> b{};
    Vec temp{};
    for (const auto &s : moves) {
        const auto &p = s.map;
        const auto &hit = old[r];
        assert(hit.b[0] == 0 && hit.b[tail_v] == 0);
        I wm = s.is_straight ? gam_m : den;
        if (r == V) {
            Big sh = hit.a;
            for (I x : hit.b) sh += x;
            a += Big(wm) * rate * sh;
            continue;
        }
        const auto &fresh = old[r + 1];
        assert(fresh.b[0] == 0 && fresh.b[tail_v] == 0);
        I base = den * (fresh.a + fresh.b[p[tail_v]]);
        a += Big(wm) * base;
        for (int i = 1; i < V; i++) if (i != tail_v) b[i] += Big(wm) * den * fresh.b[p[i]];
        if (t == 0) continue;
        I delta = rate * (hit.a + hit.b[p[tail_v]]) - base;
        if (t > 1) {
            int n = 0;
            for (int i = 1; i < V; i++) if (i != tail_v && i != s.v)
                temp[n++] = rate * hit.b[p[i]] - den * fresh.b[p[i]];
            assert(n == V - 3 && t - 1 < n);
            nth_element(temp.begin(), temp.begin() + t - 1, temp.begin() + n, greater<I>());
            for (int i = 0; i < t - 1; i++) delta += temp[i];
        }
        b[s.v] += Big(wm) * delta;
    }
    Big sum = 0;
    for (Big w : b) sum += w;
    Big mean = sum / (V - 2);
    Big denom = Big(5) * den * den;
    Plane q;
    q.a = up_big(a + Big(t) * mean, denom);
    assert(q.a >= 0);
    if (q.a >= cap) { q.a = cap; return q; }
    if (t) for (int i = 1; i < V; i++) if (i != tail_v) q.b[i] = up_big(b[i] - mean, denom);
    return q;
}

static Row average_plane(const Table &a, int rate) {
    Row ans{};
    Vec x{};
    for (int r = 0; r <= V; r++) {
        const auto &f = a[min(V, r + 2)];
        I val = f.a;
        if (r + 2 >= V) {
            for (I v : f.b) val += v;
            for (int k = V; k < r + 2; k++) val = up_div(val * rate, den);
        } else if (r > 0) {
            int k = 0;
            I sum = 0;
            for (int i = 1; i < V; i++) if (i != tail_v) { x[k++] = f.b[i]; sum += f.b[i]; }
            assert(k == V - 2 && r < k);
            nth_element(x.begin(), x.begin() + r - 1, x.begin() + k);
            val += up_big(Big(r) * sum + Big(2 * r) * max<I>(0, x[r - 1]), V);
        }
        assert(val >= 0);
        ans[r] = min(val, planeUnit) * (unit / planeUnit);
    }
    return ans;
}

// Mode --gen225: Checked int64/int128 outward-rounded 1,296-state Generalized #225 Eq. (3)
// single-component all-topology chord-charging DP!
// Usage: ./mh1h_tail_cert_bin --gen225 <W_step_e13> <f_e13> <rho_rev_e13> <f_end_e13> <N_max>
static int run_gen225(int argc, char **argv) {
    assert(argc == 7);
    I W_u    = stoll(argv[2]); // ceil(W_step * 10^13)
    I f_u    = stoll(argv[3]); // ceil(f * 10^13)
    I rho_u  = stoll(argv[4]); // ceil(rho_rev * 10^13)
    I fend_u = stoll(argv[5]); // ceil(f^4 * 10^13) or ceil(f^8 * 10^13)
    int Nmax = stoi(argv[6]);
    assert(W_u > 0 && f_u >= unit && rho_u > 0 && rho_u <= unit && fend_u >= unit && Nmax >= 4 && Nmax <= 220);

    array<I, 6> fpow{};
    fpow[0] = unit;
    for (int c = 1; c <= 5; c++) fpow[c] = mult_u(fpow[c - 1], f_u);

    array<I, 6> coef_un{}, coef_oc{};
    for (int c = 0; c <= 5; c++) {
        coef_un[c] = mult_u(W_u, fpow[c]);
        coef_oc[c] = (c >= 1) ? mult_u(W_u, mult_u(fpow[c - 1], rho_u)) : 0;
    }

    // State: pos * 6 + d (0 <= pos < 216, 0 <= d < 6). Origin = 0, first step d0 = 0 (+x) -> pos1 = shifted(0, 0).
    int pos1 = shifted(0, 0);
    array<I, 6 * V> R{}, R2{};
    // Base rem = 1: single step from pos into origin 0, dir e != (d+3)%6 and e != 3 (no backtrack on d0=0).
    I base_step = mult_u(W_u, fend_u);
    for (int pos = 0; pos < V; pos++) {
        for (int d = 0; d < 6; d++) {
            I s = 0;
            for (int e = 0; e < 6; e++) {
                if (e == (d + 3) % 6 || e == 3) continue;
                if (shifted(pos, e) == 0) s = upper_pos(Big(s) + base_step, 1);
            }
            R[pos * 6 + d] = s;
        }
    }

    for (int rem = 2; rem < Nmax; rem++) {
        for (int pos = 0; pos < V; pos++) {
            for (int d = 0; d < 6; d++) {
                array<I, 5> ys{};
                int idx = 0;
                for (int e = 0; e < 6; e++) {
                    if (e == (d + 3) % 6) continue;
                    ys[idx++] = R[shifted(pos, e) * 6 + e];
                }
                assert(idx == 5);
                sort(ys.begin(), ys.end(), greater<I>());
                I best = 0;
                for (int c = 0; c <= 5; c++) {
                    Big s_un = 0, s_oc = 0;
                    for (int j = 0; j < 5 - c; j++) s_un += ys[j];
                    for (int j = 5 - c; j < 5; j++) s_oc += ys[j];
                    Big tot = Big(coef_un[c]) * s_un + Big(coef_oc[c]) * s_oc;
                    I cand = upper_pos(tot, unit);
                    if (cand > best) best = cand;
                }
                R2[pos * 6 + d] = best;
            }
        }
        R = R2;
        int n = rem + 1;
        if (n % 2 == 0) {
            I R_root = R[pos1 * 6 + 0];
            // Single-component #213 bound g[n] = (2 * 1296 / n) * W_step * R_root
            I g_n = upper_pos(Big(2592) * Big(mult_u(W_u, R_root)), n);
            cout << "GEN225 " << n << ' ' << R_root << ' ' << g_n << '\n';
        }
    }
    return 0;
}

// Mode --short <max_n>: Exact simple-polygon face-contact histogram enumerator on 6^3 (n = 6..max_n).
// Emits: SHORT n flux_wt n3 d0 d1 d2 d3 d4 count
namespace short_census {
struct Move { int next, edge, wind; };
static Move cmoves[216][6];
static int cdist0[216], cfaces[648][4], cnf[648];
static int chits[648], cused[216], cpath[20], cdirs[20];
static map<array<int, 8>, uint64_t> ccount;
static int climit = 16;

static int cstep(int x, int d) {
    int s = d < 2 ? 1 : (d < 4 ? 6 : 36);
    int a = x / s % 6;
    return x + s * ((a + (d % 2 ? 5 : 1)) % 6 - a);
}

static void prepare() {
    for (int x = 0; x < 216; ++x) {
        cdist0[x] = 0;
        for (int d = 0; d < 6; ++d) {
            int y = cstep(x, d), src = (d % 2) ? y : x;
            int wind = (abs(y - x) == 5 * (d < 2 ? 1 : (d < 4 ? 6 : 36))) ? (1 << (d / 2)) : 0;
            cmoves[x][d] = {y, 3 * src + d / 2, wind};
        }
        for (int t = 1; t <= 36; t *= 6) cdist0[x] += min(x / t % 6, 6 - x / t % 6);
    }
    for (int e = 0; e < 648; ++e) cnf[e] = 0;
    int num = 0;
    for (int x = 0; x < 216; ++x)
        for (int a = 0; a < 6; a += 2)
            for (int b = a + 2; b < 6; b += 2) {
                for (int e : {cmoves[x][a].edge, cmoves[x][b].edge,
                              cmoves[cmoves[x][a].next][b].edge, cmoves[cmoves[x][b].next][a].edge}) {
                    assert(cnf[e] < 4);
                    cfaces[e][cnf[e]++] = num;
                }
                ++num;
            }
    assert(num == 648);
    for (int e = 0; e < 648; ++e) assert(cnf[e] == 4);
}

static void record_cycle(int n, int flux, int axes) {
    array<int, 8> k{};
    k[0] = n;
    k[1] = __builtin_popcount(unsigned(flux));
    for (int i = 0; i < n; ++i)
        for (int p : cfaces[cpath[i]]) {
            int h = ++chits[p];
            assert(h < 4);
            k[2] += (h == 3);
        }
    int U = 0;
    for (int i = 0; i < n; ++i) {
        int t = 0;
        for (int p : cfaces[cpath[i]]) t += (chits[p] == 2);
        ++k[3 + t];
        U += (cdirs[i] == (cdirs[(i + 2) % n] ^ 1));
    }
    assert(k[2] == U);
    for (int i = 0; i < n; ++i) for (int p : cfaces[cpath[i]]) chits[p] = 0;
    assert(1 <= axes && axes <= 3);
    ccount[k] += (axes == 1) ? 6ULL : ((axes == 2) ? 24ULL : 48ULL);
}

static void dfs(int x, int pos, int axes, int flux) {
    int maxd = min(6, 2 * axes + 1);
    for (int d = 0; d < maxd; ++d) {
        const auto u = cmoves[x][d];
        int n = pos + 1;
        if (n + cdist0[u.next] > climit) continue;
        if (cused[u.next] && u.next) continue;
        cpath[pos] = u.edge;
        cdirs[pos] = d;
        int h = axes + (d == 2 * axes);
        if (u.next == 0) {
            if (n >= 6) record_cycle(n, flux ^ u.wind, h);
        } else if (n < climit) {
            cused[u.next] = 1;
            dfs(u.next, n, h, flux ^ u.wind);
            cused[u.next] = 0;
        }
    }
}

static int run(int max_n) {
    assert(max_n >= 6 && max_n <= 18 && max_n % 2 == 0);
    climit = max_n;
    prepare();
    cused[0] = 1;
    cpath[0] = cmoves[0][0].edge;
    cdirs[0] = 0;
    int x1 = cmoves[0][0].next;
    cused[x1] = 1;
    dfs(x1, 1, 1, cmoves[0][0].wind);
    for (const auto &kv : ccount) {
        const auto &k = kv.first;
        uint64_t raw = kv.second;
        uint64_t num = raw * 216ULL;
        uint64_t den_c = uint64_t(2 * k[0]);
        assert(num % den_c == 0);
        uint64_t cnt = num / den_c;
        cout << "SHORT " << k[0] << ' ' << k[1] << ' ' << k[2] << ' '
             << k[3] << ' ' << k[4] << ' ' << k[5] << ' ' << k[6] << ' ' << k[7] << ' '
             << cnt << '\n';
    }
    return 0;
}
} // namespace short_census

// Run one certified config (mode: "all" or "all_and_core")
// Input arguments via command line:
//   ./mh1h_tail_cert_bin <tag> <rho_i> <gam_m> <w5_u_e13> <q4_u_e13> <do_core:0|1>
//   OR ./mh1h_tail_cert_bin --gen225 <W_step_e13> <f_e13> <rho_rev_e13> <f_end_e13> <N_max>
//   OR ./mh1h_tail_cert_bin --short <max_n>
int main(int argc, char **argv) {
    static_assert(unit % planeUnit == 0 && V == 216);
    assert(argc >= 3);
    if (string(argv[1]) == "--gen225") {
        return run_gen225(argc, argv);
    }
    if (string(argv[1]) == "--short") {
        assert(argc == 3);
        return short_census::run(stoi(argv[2]));
    }
    assert(argc == 7);
    string tag    = argv[1];
    int rho_i     = stoi(argv[2]);
    int gam_m     = stoi(argv[3]);
    I w5_u        = stoll(argv[4]); // ceil(5 * w_mc * unit)
    I q4_u        = stoll(argv[5]); // ceil(4 * w_mc^4 * unit)
    int do_core   = stoi(argv[6]);
    assert(rho_i >= 683 && rho_i <= 1000 && gam_m >= 500 && gam_m <= 1000);

    build_moves();

    // 1. Weighted non-backtracking transitions raw[n], lastMax[n] (straight = gam_m/den, turn = 1):
    array<I, 6 * V> a{}, b{};
    array<I, N + 1> raw{}, lastMax{};
    a[0] = unit;
    for (int n = 1; n <= N; n++) {
        for (int i = 0; i < V; i++) for (int h = 0; h < 6; h++) {
            int j = shifted(i, (h + 3) % 6);
            Big s = 0;
            for (int k = 0; k < 6; k++) if (k != (h + 3) % 6) {
                I wm = (k == h) ? gam_m : den;
                s += Big(wm) * a[6 * j + k];
            }
            b[6 * i + h] = upper_pos(s, 5 * den);
        }
        swap(a, b);
        raw[n] = upper_pos(Big(6 * V) * a[0], 1);
        lastMax[n] = upper_pos(Big(6 * V) * (*max_element(a.begin(), a.end())), 1);
    }
    assert(raw[2] == 0 && raw[4] == 82944 * (unit / 10000)); // squares have 0 straight steps!

    // 2. Build 14 rates from rho_i up to 1000
    vector<int> rates;
    rates.push_back(rho_i);
    for (int q : {820, 830, 845, 860, 875, 890, 905, 920, 935, 950, 965, 980, 1000}) {
        if (q > rho_i) rates.push_back(q);
    }

    // 3. Build exact prefix-bridge & chord cost tables cost[idx][n][r]
    vector<vector<Row>> cost(rates.size(), vector<Row>(N + 1));
    vector<array<I, N + 1>> pwr(rates.size());
    for (size_t idx = 0; idx < rates.size(); idx++) {
        int rate = rates[idx];
        vector<Row> p(N + 1);
        Table ta, tb;
        for (auto &f : ta) f.a = planeUnit;
        p[0] = average_plane(ta, rate);
        array<I, N + 3> geo{};
        geo[0] = planeUnit;
        for (int i = 1; i <= N + 2; i++) geo[i] = up_div(geo[i - 1] * rate, den);
        for (int j = 1; j <= N - 2; j++) {
            for (int r = 2; r <= V; r++) tb[r] = step_plane(ta, r, rate, gam_m, geo[max(0, j + r - V)]);
            swap(ta, tb);
            p[j] = average_plane(ta, rate);
        }
        pwr[idx][0] = unit;
        for (int j = 1; j <= N; j++) pwr[idx][j] = up_div(pwr[idx][j - 1] * rho_i, rate);
        for (int n = 4; n <= N; n += 2) {
            auto &y = cost[idx][n];
            for (int r = 0; r <= V; r++) {
                I chord = upper_pos(Big(raw[n]) * ((V - r) * planeUnit + Big(r) * geo[n]), V * planeUnit);
                I z = chord;
                for (int m = 2; m <= min(n, 20); m++) z = min(z, mult_u(p[n - m][r], lastMax[m]));
                y[r] = r ? min(z, y[r - 1]) : z;
            }
        }
    }

    // 4. All-topology list recurrence f_all[n][r] (exact #213 Eq. (3)-(4) outward-rounded int64!)
    vector<Row> f_all(N + 1);
    f_all[0].fill(unit);
    for (int n = 4; n <= N; n += 2) {
        Row accum{};
        for (int m = 4; m <= n; m += 2) {
            const auto &rest = f_all[n - m];
            Row best;
            best.fill(I(1) << 62);
            for (size_t i = 0; i < rates.size(); i++) {
                int q = rates[i];
                I val = 0;
                for (int r = V; r >= 0; r--) {
                    I direct = mult_u(pwr[i][m], rest[r]);
                    I adv = upper_pos(Big(q) * val, rho_i);
                    val = min(rest[r], max(direct, adv));
                    best[r] = min(best[r], mult_u(val, cost[i][m][r]));
                }
            }
            for (int r = 0; r <= V; r++) accum[r] = upper_pos(Big(accum[r]) + Big(2) * best[r], 1);
        }
        for (int r = 0; r <= V; r++) {
            f_all[n][r] = up_div(accum[r], n);
            if (r) f_all[n][r] = min(f_all[n][r], f_all[n][r - 1]);
        }
    }

    // 5. Optional exact 2D (n1, k, r) zero-undercounting square-peeled core recurrence in int64!
    // Precompute exact outward-rounded powers of (5*w_mc)^n and rho^j in units of `unit`!
    array<I, N + 1> w5_pow{};
    w5_pow[0] = unit;
    for (int n = 1; n <= N; n++) w5_pow[n] = mult_u(w5_pow[n - 1], w5_u);

    array<I, 10> rho_pow{};
    rho_pow[0] = unit;
    for (int j = 1; j < 10; j++) rho_pow[j] = up_div(rho_pow[j - 1] * rho_i, den);

    array<I, N + 1> W_core_u{}; // in units of `unit` (already multiplied by (5*w_mc)^n!)
    if (do_core) {
        int Kmax = N / 4;
        vector<Row> H(Kmax + 1);
        H[0].fill(unit);
        I q4_sq = mult_u(q4_u, q4_u);
        for (int k = 1; k <= Kmax; k++) {
            for (int r = 0; r <= V; r++) {
                Big b1 = 0;
                if (r > 0) {
                    I mx1 = 0;
                    for (int j = 1; j <= 4; j++)
                        mx1 = max(mx1, mult_u(rho_pow[j], H[k - 1][min(V, r + 4 - j)]));
                    b1 = Big(min(648, 12 * r)) * mult_u(q4_u, mx1);
                }
                Big b2 = 0;
                if (k >= 2) {
                    I t20 = 0, t12 = 0;
                    for (int js = 0; js <= 3; js++)
                        t20 = max(t20, mult_u(rho_pow[1 + js], H[k - 2][min(V, r + 7 - js)]));
                    for (int js = 0; js <= 2; js++)
                        t12 = max(t12, mult_u(rho_pow[2 + js], H[k - 2][min(V, r + 6 - js)]));
                    I t1 = mult_u(rho_pow[4], H[k - 2][min(V, r + 4)]);
                    Big inner = Big(20) * t20 + Big(12) * t12 + Big(t1);
                    I inner_u = upper_pos(inner, 1);
                    b2 = Big(648) * mult_u(q4_sq, inner_u);
                }
                H[k][r] = upper_pos(b1 + b2, k);
            }
        }
        // 2D recurrence: for each k = 0..Kmax, solve n1 = 0, 6, 8, ..., N - 4k
        for (int k = 0; k <= Kmax; k++) {
            int n1_max = N - 4 * k;
            vector<Row> fc(n1_max + 1);
            fc[0] = H[k];
            if (k > 0) W_core_u[4 * k] = upper_pos(Big(W_core_u[4 * k]) + fc[0][0], 1);
            for (int n1 = 6; n1 <= n1_max; n1 += 2) {
                Row acc{};
                for (int m = 6; m <= n1; m += 2) {
                    if (n1 - m > 0 && n1 - m < 6) continue;
                    const auto &rest = fc[n1 - m];
                    Row best;
                    best.fill(I(1) << 62);
                    for (size_t i = 0; i < rates.size(); i++) {
                        for (int r = 0; r <= V; r++) {
                            I B_r = 0;
                            int smax = min(V, r + m);
                            for (int s = r; s <= smax; s++) {
                                I cand = mult_u(pwr[i][m + r - s], rest[s]);
                                if (cand > B_r) B_r = cand;
                            }
                            I term = mult_u(B_r, cost[i][m][r]);
                            if (term < best[r]) best[r] = term;
                        }
                    }
                    for (int r = 0; r <= V; r++) acc[r] = upper_pos(Big(acc[r]) + Big(2) * best[r], 1);
                }
                for (int r = 0; r <= V; r++) fc[n1][r] = up_div(acc[r], n1);
                I contrib = mult_u(fc[n1][0], w5_pow[n1]);
                W_core_u[n1 + 4 * k] = upper_pos(Big(W_core_u[n1 + 4 * k]) + contrib, 1);
            }
        }
    }

    // Output machine-readable rows: TAG n raw[n] f_all[n][0] W_core_u[n]
    for (int n = 4; n <= N; n += 2) {
        cout << tag << ' ' << n << ' ' << raw[n] << ' ' << f_all[n][0] << ' ' << W_core_u[n] << '\n';
    }
    return 0;
}
