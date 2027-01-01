// Mechanism Hunt #2E — Exact Checked-__int128_t 6^3 Geometry & 7/12 Occupied-Site DP (N = 180)
// Self-contained combinatorial & integer-arithmetic certificate for verify_mechanism_hunt2e.py.
// Zero floating-point arithmetic in ANY count or DP bound!
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <tuple>
#include <vector>
using namespace std;

using I = int64_t;
using Big = __int128_t;

constexpr int L = 6, V = L * L * L, E = 3 * V, P = 3 * V;
constexpr int tail_v = 180; // vertex (-1, 0, 0) = (5, 0, 0) = 5*36 = 180
constexpr int den = 1000, rho = 667, N_DP = 180;
constexpr I planeUnit = 100000000000LL;   // 10^11
constexpr I unit      = 10000000000000LL; // 10^13
constexpr array<int, 17> rates = {
    667, 680, 695, 710, 725, 740, 755, 770, 785,
    800, 820, 840, 865, 895, 930, 970, 1000
};

using Vec   = array<I, V>;
using Row   = array<I, V + 1>;
using Point = array<int, 3>;

static inline I up(I x, int y) { return x <= 0 ? x / y : (x + y - 1) / y; }
static inline I upper(Big x, I y) {
    assert(x >= 0 && y > 0);
    Big z = (x + y - 1) / y;
    assert(z < (Big(1) << 62));
    return I(z);
}
static inline I mult(I x, I y) { return upper(Big(x) * y, unit); }
static inline int pack(Point x) {
    int i = 0;
    for (int y : x) i = i * L + (y % L + L) % L;
    return i;
}
static inline Point decode(int i) { return {i / (L * L), (i / L) % L, i % L}; }
static inline int shifted(int i, int h) {
    auto p = decode(i);
    p[h % 3] += (h < 3 ? 1 : -1);
    return pack(p);
}

// ============================================================================
// PART 1: EXACT 6^3 LATTICE GEOMETRY
// ============================================================================
int adj_v[V][6], adj_e[V][6];
int plaq_e[P][4], edge_p[E][4], plaq_pl[P];
bool cofacial[E][E];

void init_geom() {
    int dx[6] = {1, -1, 0, 0, 0, 0};
    int dy[6] = {0, 0, 1, -1, 0, 0};
    int dz[6] = {0, 0, 0, 0, 1, -1};
    for (int v = 0; v < V; v++) {
        auto p = decode(v);
        for (int d = 0; d < 6; d++) {
            int nv = pack({p[0] + dx[d], p[1] + dy[d], p[2] + dz[d]});
            adj_v[v][d] = nv;
            int ax = d / 2, base = (d % 2 == 0) ? v : nv;
            adj_e[v][d] = base * 3 + ax;
        }
    }
    int ec[E] = {0}, pid = 0;
    for (int v = 0; v < V; v++) {
        int pls[3][2] = {{0, 1}, {0, 2}, {1, 2}};
        for (int pl = 0; pl < 3; pl++) {
            int a = pls[pl][0], b = pls[pl][1];
            int va = adj_v[v][2 * a], vb = adj_v[v][2 * b];
            int es[4] = {v * 3 + a, va * 3 + b, vb * 3 + a, v * 3 + b};
            for (int i = 0; i < 4; i++) {
                plaq_e[pid][i] = es[i];
                edge_p[es[i]][ec[es[i]]++] = pid;
            }
            for (int i = 0; i < 4; i++)
                for (int j = 0; j < 4; j++)
                    cofacial[es[i]][es[j]] = true;
            plaq_pl[pid] = pl;
            pid++;
        }
    }
    assert(pid == P);
    for (int e = 0; e < E; e++) assert(ec[e] == 4);
}

struct B216 {
    uint64_t w[4] = {0, 0, 0, 0};
    void set(int i) { w[i >> 6] |= (1ULL << (i & 63)); }
    int inter(const B216& o) const {
        return __builtin_popcountll(w[0] & o.w[0]) + __builtin_popcountll(w[1] & o.w[1])
             + __builtin_popcountll(w[2] & o.w[2]) + __builtin_popcountll(w[3] & o.w[3]);
    }
};

struct B648 {
    uint64_t w[11] = {0};
    void set(int i) { w[i >> 6] |= (1ULL << (i & 63)); }
    bool intersects(const B648& o) const {
        for (int i = 0; i < 11; i++) if (w[i] & o.w[i]) return true;
        return false;
    }
};

static bool share_rem_plaq(int e1, int e2, int d1, int d2) {
    if (e1 == e2) return true;
    for (int i = 0; i < 4; i++) {
        int p = edge_p[e1][i];
        if (p == d1 || p == d2) continue;
        for (int j = 0; j < 4; j++) if (edge_p[e2][j] == p) return true;
    }
    return false;
}

static int exact_mis(const int* es, int n, int cap = 16) {
    uint16_t conf[16];
    for (int i = 0; i < n; i++) {
        uint16_t m = 0;
        for (int j = 0; j < n; j++) if (cofacial[es[i]][es[j]]) m |= (1u << j);
        conf[i] = m;
    }
    // Greedy lower bound
    uint16_t av = (1u << n) - 1;
    int best = 0;
    while (av) {
        int i = __builtin_ctz(av);
        best++;
        av &= ~conf[i];
    }
    if (best >= cap) return cap;
    auto dfs = [&](auto& self, uint16_t avail, int cnt) -> void {
        if (best >= cap) return;
        if (cnt + __builtin_popcount(avail) <= best) return;
        if (!avail) { best = max(best, cnt); return; }
        int i = __builtin_ctz(avail);
        self(self, avail & ~conf[i], cnt + 1);
        if (best >= cap) return;
        self(self, avail & ~(1u << i), cnt);
    };
    dfs(dfs, (1u << n) - 1, 0);
    return min(best, cap);
}

struct Cyc {
    B216 vm;
    B648 pm;
    int typ;     // for len=6: 0=planar, 1=bent, 2=wind, 3=chair
    int mis;
    bool winding;
};

vector<Cyc> enum_unrooted(int len, bool only_v0) {
    vector<Cyc> out;
    int pv[16], pe[16];
    bool vis[V] = {false};
    int dx[6] = {1, -1, 0, 0, 0, 0};
    int dy[6] = {0, 0, 1, -1, 0, 0};
    int dz[6] = {0, 0, 0, 0, 1, -1};
    int hi = only_v0 ? 1 : V;
    for (int v0 = 0; v0 < hi; v0++) {
        vis[v0] = true; pv[0] = v0;
        for (int d0 = 0; d0 < 6; d0++) {
            int v1 = adj_v[v0][d0];
            if (v1 <= v0) continue;
            vis[v1] = true; pv[1] = v1; pe[0] = adj_e[v0][d0];
            auto dfs = [&](auto& self, int depth, int cur, int last_d, int sx, int sy, int sz) -> void {
                int rem = len - depth;
                if (rem == 1) {
                    for (int d = 0; d < 6; d++) {
                        if (d == (last_d ^ 1)) continue;
                        if (adj_v[cur][d] == v0 && cur > v1) {
                            pe[depth] = adj_e[cur][d];
                            int fx = sx + dx[d], fy = sy + dy[d], fz = sz + dz[d];
                            Cyc ci;
                            ci.winding = (fx != 0 || fy != 0 || fz != 0);
                            ci.mis = exact_mis(pe, len);
                            for (int i = 0; i < len; i++) {
                                ci.vm.set(pv[i]);
                                for (int j = 0; j < 4; j++) ci.pm.set(edge_p[pe[i]][j]);
                            }
                            ci.typ = 3;
                            if (len == 6) {
                                if (ci.winding) ci.typ = 2;
                                else if (ci.mis == 2) {
                                    bool sx0 = true, sy0 = true, sz0 = true;
                                    auto p0 = decode(pv[0]);
                                    for (int i = 1; i < 6; i++) {
                                        auto pi = decode(pv[i]);
                                        if (pi[0] != p0[0]) sx0 = false;
                                        if (pi[1] != p0[1]) sy0 = false;
                                        if (pi[2] != p0[2]) sz0 = false;
                                    }
                                    ci.typ = (sx0 || sy0 || sz0) ? 0 : 1;
                                } else ci.typ = 3; // chair6
                            }
                            out.push_back(ci);
                        }
                    }
                    return;
                }
                auto p0 = decode(v0), pc = decode(cur);
                int dist = min(abs(pc[0] - p0[0]), L - abs(pc[0] - p0[0]))
                         + min(abs(pc[1] - p0[1]), L - abs(pc[1] - p0[1]))
                         + min(abs(pc[2] - p0[2]), L - abs(pc[2] - p0[2]));
                if (dist > rem) return;
                for (int d = 0; d < 6; d++) {
                    if (d == (last_d ^ 1)) continue;
                    int nv = adj_v[cur][d];
                    if (nv <= v0 || vis[nv]) continue;
                    vis[nv] = true;
                    pv[depth + 1] = nv;
                    pe[depth] = adj_e[cur][d];
                    self(self, depth + 1, nv, d, sx + dx[d], sy + dy[d], sz + dz[d]);
                    vis[nv] = false;
                }
            };
            dfs(dfs, 1, v1, d0, dx[d0], dy[d0], dz[d0]);
            vis[v1] = false;
        }
        vis[v0] = false;
    }
    return out;
}

// ============================================================================
// PART 2: EXACT WALK HISTOGRAMS (m = 4, 6, 8, 10, 12, 14) + SIMPLE 12/14 MIS
// ============================================================================
int vis_cnt[V];
int64_t hist_m[15][15];
int64_t s12_mis[15], s14_mis[15];
int path_e_dfs[16];

void dfs_walks(int v, int last_d, int depth, int distinct, int max_m) {
    int rem = max_m - depth;
    for (int d = 0; d < 6; d++) {
        if (d == (last_d ^ 1)) continue;
        int nv = adj_v[v][d];
        int nd = depth + 1;
        path_e_dfs[depth] = adj_e[v][d];
        if (nv == 0 && nd >= 4 && (nd % 2 == 0) && d != 1) {
            hist_m[nd][distinct] += 1;
            if (nd == 12 && distinct == 12) s12_mis[exact_mis(path_e_dfs, 12, 6)]++;
            if (nd == 14 && distinct == 14) s14_mis[exact_mis(path_e_dfs, 14, 6)]++;
        }
        if (nd < max_m) {
            auto p = decode(nv);
            int dist = min(p[0], L - p[0]) + min(p[1], L - p[1]) + min(p[2], L - p[2]);
            if (dist <= max_m - nd) {
                int add = (vis_cnt[nv] == 0) ? 1 : 0;
                vis_cnt[nv]++;
                dfs_walks(nv, d, nd, distinct + add, max_m);
                vis_cnt[nv]--;
            }
        }
    }
}

// ============================================================================
// PART 3: CHECKED-__int128_t #213 + 7/12 LOCAL-NEIGHBORHOOD DP (N = 180)
// ============================================================================
struct Plane { I a = 0; Vec b{}; };
using Table = array<Plane, V + 1>;
struct Child { array<int, V> map; int v; };
array<Child, 5> moves;

void build_moves() {
    int j = 0;
    for (int h : {0, 1, 2, 4, 5}) {
        auto& o = moves[j++];
        int sign = (h < 3) ? 1 : -1;
        o.v = shifted(0, h);
        for (int i = 0; i < V; i++) {
            auto p = decode(i);
            p[h % 3] -= sign;
            swap(p[0], p[h % 3]);
            p[0] *= sign;
            o.map[i] = pack(p);
        }
        assert(o.v != 0 && o.v != tail_v && o.map[o.v] == 0 && o.map[0] == tail_v);
    }
}

Plane step_plane(const Table& old, int r, int rate, I cap) {
    int t = r - 2;
    I a = 0;
    Vec b{}, temp{};
    for (const auto& s : moves) {
        const auto& p = s.map;
        const auto& hit = old[r];
        if (r == V) {
            a += rate * hit.a;
            for (I x : hit.b) a += rate * x;
            continue;
        }
        const auto& fresh = old[r + 1];
        I base = den * (fresh.a + fresh.b[p[tail_v]]);
        a += base;
        for (int i = 1; i < V; i++) if (i != tail_v) b[i] += den * fresh.b[p[i]];
        if (t == 0) continue;
        I delta = rate * (hit.a + hit.b[p[tail_v]]) - base;
        if (t > 1) {
            int n = 0;
            for (int i = 1; i < V; i++)
                if (i != tail_v && i != s.v) temp[n++] = rate * hit.b[p[i]] - den * fresh.b[p[i]];
            nth_element(temp.begin(), temp.begin() + t - 1, temp.begin() + n, greater<I>());
            for (int i = 0; i < t - 1; i++) delta += temp[i];
        }
        b[s.v] += delta;
    }
    I sum = 0;
    for (I w : b) sum += w;
    I mean = sum / (V - 2);
    Plane q;
    q.a = up(a + t * mean, 5 * den);
    if (q.a >= cap) { q.a = cap; return q; }
    for (int i = 1; i < V; i++) if (i != tail_v) q.b[i] = up(b[i] - den * mean, 5 * den);
    return q;
}

I power_rate(int rate, int e) {
    I x = unit;
    for (int i = 0; i < e; i++) x = upper(Big(x) * rate, den);
    return x;
}

I average_plane(const Plane& p, int r) {
    if (r == 0) return p.a;
    if (r >= V - 2) { I s = p.a; for (I x : p.b) s += x; return s; }
    array<I, V - 2> vals{};
    int n = 0;
    I sum = 0;
    for (int i = 1; i < V; i++) if (i != tail_v) { vals[n++] = p.b[i]; sum += p.b[i]; }
    nth_element(vals.begin(), vals.begin() + r - 1, vals.end());
    I top = max<I>(0, vals[r - 1]);
    return p.a + up(r * sum + 2 * r * top, V);
}

int main() {
    init_geom();
    build_moves();

    // 1. Single-layer magnetic row census (exact verification of {1, 585, 28, 24, 10})
    {
        int p0 = 0;
        map<pair<int, int>, int> mag_row;
        for (int q = 1; q < P; q++) {
            // Find max (i+j, min(i,j)) of sides of p0 outside q and sides of q outside p0 with NO shared remaining plaquette!
            int best_s = 0, best_m = 0, bi = 0, bj = 0;
            for (int m1 = 1; m1 < 16; m1++) for (int m2 = 1; m2 < 16; m2++) {
                vector<int> s1, s2;
                bool ok = true;
                for (int a = 0; a < 4; a++) if (m1 & (1 << a)) {
                    int e = plaq_e[p0][a];
                    for (int b = 0; b < 4; b++) if (plaq_e[q][b] == e) ok = false;
                    s1.push_back(e);
                }
                for (int b = 0; b < 4; b++) if (m2 & (1 << b)) {
                    int e = plaq_e[q][b];
                    for (int a = 0; a < 4; a++) if (plaq_e[p0][a] == e) ok = false;
                    s2.push_back(e);
                }
                if (!ok || s1.empty() || s2.empty()) continue;
                for (int e1 : s1) for (int e2 : s2) if (share_rem_plaq(e1, e2, p0, q)) ok = false;
                if (!ok) continue;
                int c1 = (int)s1.size(), c2 = (int)s2.size();
                int sm = c1 + c2, mn = min(c1, c2);
                if (sm > best_s || (sm == best_s && mn > best_m)) {
                    best_s = sm; best_m = mn; bi = mn; bj = max(c1, c2);
                }
            }
            mag_row[{bi, bj}]++;
        }
        assert((mag_row[{4, 4}] == 585 && mag_row[{3, 4}] == 28 && mag_row[{3, 3}] == 24 && mag_row[{2, 2}] == 10));
        cout << "MAG_ROW 1 585 28 24 10\n";
    }

    // 2. Exact 6-cycle census + square-hit census + PBW_J1_CNT
    auto c6_v0 = enum_unrooted(6, true);
    auto c6_all = enum_unrooted(6, false);
    assert(c6_all.size() == 4860);
    {
        int tcnt[4] = {0};
        for (auto& c : c6_all) tcnt[c.typ]++;
        assert(tcnt[0] == 1296 && tcnt[1] == 2592 && tcnt[2] == 108 && tcnt[3] == 864);
        // Compute square-hit histogram for each of the 4 types (using all 4860 cycles directly -> 100% exact!)
        // Precompute vertex masks and edge sets of all 648 squares
        B216 p_vm[P];
        bool p_has_e[P][E] = {{false}};
        for (int p = 0; p < P; p++) {
            for (int t = 0; t < 4; t++) {
                int e = plaq_e[p][t];
                p_has_e[p][e] = true;
                int v = e / 3, ax = e % 3;
                p_vm[p].set(v);
                p_vm[p].set(adj_v[v][2 * ax]);
            }
        }
        // Re-check with exact 6-cycle edges
        int64_t rem64_j[5] = {0}; // j = 1..4 remaining (6+4) touching pairs after removing edge-disj j=1 on pbw
        int64_t pbw_j1 = 0;
        // Count via c6_v0? Wait: 4860 * 648 = 3.1M -> takes 0.02s directly on ALL 4860!
        // We need exact edge disjointness for j=1 (actually j=1 vertex overlap => AUTOMATICALLY edge-disjoint since an edge has 2 vertices!!).
        for (auto& c : c6_all) {
            for (int p = 0; p < P; p++) {
                int ov = c.vm.inter(p_vm[p]);
                if (ov == 0) continue;
                if (ov == 1 && c.typ <= 2) pbw_j1++;
                else rem64_j[ov]++;
            }
        }
        assert(pbw_j1 == 101088);
        cout << "C6_TYPES " << tcnt[0] << " " << tcnt[1] << " " << tcnt[2] << " " << tcnt[3] << "\n";
        cout << "PBW_J1 " << pbw_j1 << "\n";
        cout << "REM64_J " << rem64_j[1] << " " << rem64_j[2] << " " << rem64_j[3] << " " << rem64_j[4] << "\n";
    }

    // 3. Exact 8-cycle census (all 44,712 contractible + 6,480 winding = 51,192, plus exact two-ear (Type, j_planar)!)
    auto c8_v0 = enum_unrooted(8, true);
    auto c8_all = enum_unrooted(8, false);
    assert(c8_all.size() == 51192);
    {
        int pv[10], pe[10]; bool vis[V] = {false};
        int dx[6] = {1, -1, 0, 0, 0, 0}, dy[6] = {0, 0, 1, -1, 0, 0}, dz[6] = {0, 0, 0, 0, 1, -1};
        int mis4 = 0, ears4 = 0;
        map<pair<int, int>, int> two_ear;
        for (int v0 = 0; v0 < V; v0++) {
            vis[v0] = true; pv[0] = v0;
            for (int d0 = 0; d0 < 6; d0++) {
                int v1 = adj_v[v0][d0]; if (v1 <= v0) continue;
                vis[v1] = true; pv[1] = v1; pe[0] = adj_e[v0][d0];
                auto dfs = [&](auto& self, int depth, int cur, int last_d, int sx, int sy, int sz) -> void {
                    int rem = 8 - depth;
                    if (rem == 1) {
                        for (int d = 0; d < 6; d++) {
                            if (d == (last_d ^ 1)) continue;
                            if (adj_v[cur][d] == v0 && cur > v1) {
                                if (sx + dx[d] != 0 || sy + dy[d] != 0 || sz + dz[d] != 0) continue;
                                pe[depth] = adj_e[cur][d];
                                if (exact_mis(pe, 8) >= 4) { mis4++; continue; }
                                vector<int> ears;
                                for (int p = 0; p < P; p++) {
                                    int cnt = 0;
                                    for (int i = 0; i < 4; i++) for (int j = 0; j < 8; j++) if (plaq_e[p][i] == pe[j]) cnt++;
                                    if (cnt >= 3) ears.push_back(p);
                                }
                                if (ears.size() == 4) { ears4++; continue; }
                                assert(ears.size() == 2);
                                int p1 = ears[0], p2 = ears[1];
                                vector<int> ep1, ep2; int miss1 = -1, miss2 = -1;
                                for (int i = 0; i < 4; i++) {
                                    int e = plaq_e[p1][i]; bool in = false;
                                    for (int j = 0; j < 8; j++) if (pe[j] == e) in = true;
                                    if (in) ep1.push_back(e); else miss1 = e;
                                }
                                for (int i = 0; i < 4; i++) {
                                    int e = plaq_e[p2][i]; bool in = false;
                                    for (int j = 0; j < 8; j++) if (pe[j] == e) in = true;
                                    if (in) ep2.push_back(e); else miss2 = e;
                                }
                                int d_sq = -1;
                                for (int i = 0; i < 4; i++) {
                                    int p = edge_p[miss1][i];
                                    for (int j = 0; j < 4; j++) if (edge_p[miss2][j] == p) d_sq = p;
                                }
                                assert(d_sq != -1);
                                int j_pl = int(plaq_pl[p1] == plaq_pl[d_sq]) + int(plaq_pl[p2] == plaq_pl[d_sq]);
                                int bsum = 0, bmin = 0, bk2 = 0;
                                for (int m1 = 1; m1 < 8; m1++) for (int m2 = 1; m2 < 8; m2++) {
                                    vector<int> sel; int c1 = 0, c2 = 0;
                                    for (int i = 0; i < 3; i++) if (m1 & (1 << i)) { sel.push_back(ep1[i]); c1++; }
                                    for (int i = 0; i < 3; i++) if (m2 & (1 << i)) { sel.push_back(ep2[i]); c2++; }
                                    bool ok = true;
                                    for (size_t a = 0; a < sel.size() && ok; a++)
                                        for (size_t b = a + 1; b < sel.size() && ok; b++)
                                            if (share_rem_plaq(sel[a], sel[b], p1, p2)) ok = false;
                                    if (ok && (c1 + c2 > bsum || (c1 + c2 == bsum && min(c1, c2) > bmin))) {
                                        bsum = c1 + c2; bmin = min(c1, c2); bk2 = bmin;
                                    }
                                }
                                assert(bsum >= 5 && bk2 >= 2);
                                two_ear[{bk2, j_pl}]++;
                            }
                        }
                        return;
                    }
                    auto p0 = decode(v0), pc = decode(cur);
                    int dist = min(abs(pc[0] - p0[0]), L - abs(pc[0] - p0[0]))
                             + min(abs(pc[1] - p0[1]), L - abs(pc[1] - p0[1]))
                             + min(abs(pc[2] - p0[2]), L - abs(pc[2] - p0[2]));
                    if (dist > rem) return;
                    for (int d = 0; d < 6; d++) {
                        if (d == (last_d ^ 1)) continue;
                        int nv = adj_v[cur][d]; if (nv <= v0 || vis[nv]) continue;
                        vis[nv] = true; pv[depth + 1] = nv; pe[depth] = adj_e[cur][d];
                        self(self, depth + 1, nv, d, sx + dx[d], sy + dy[d], sz + dz[d]);
                        vis[nv] = false;
                    }
                };
                dfs(dfs, 1, v1, d0, dx[d0], dy[d0], dz[d0]);
                vis[v1] = false;
            }
            vis[v0] = false;
        }
        assert(mis4 == 16200 && ears4 == 1296);
        assert((two_ear[{2, 1}] == 10368 && two_ear[{2, 2}] == 2592));
        assert((two_ear[{3, 0}] == 7776 && two_ear[{3, 1}] == 5184 && two_ear[{3, 2}] == 1296));
        cout << "OCT8 " << mis4 << " " << ears4 << " " << two_ear[{2, 1}] << " " << two_ear[{2, 2}]
             << " " << two_ear[{3, 0}] << " " << two_ear[{3, 1}] << " " << two_ear[{3, 2}] << "\n";
    }

    // 4. Simple 10-cycles (all 767,232: 520,992 contractible + 246,240 winding)
    auto c10_all = enum_unrooted(10, false);
    assert(c10_all.size() == 767232);
    {
        int64_t c10_c[10] = {0}, c10_w = 0;
        for (auto& c : c10_all) {
            if (c.winding) c10_w++;
            else c10_c[min(c.mis, 6)]++;
        }
        assert(c10_c[4] == 265680 && c10_c[5] == 225504 && c10_c[6] == 29808 && c10_w == 246240);
        cout << "C10 " << c10_c[4] << " " << c10_c[5] << " " << c10_c[6] << " " << c10_w << "\n";
    }

    // 5. Exact walk histograms m=4..14 + simple 12 & 14 MIS!
    vis_cnt[0] = 1; vis_cnt[adj_v[0][0]] = 1;
    path_e_dfs[0] = adj_e[0][0];
    dfs_walks(adj_v[0][0], 0, 1, 2, 14);
    for (int m = 4; m <= 14; m += 2) {
        cout << "HIST " << m;
        for (int d = 1; d <= m; d++) {
            hist_m[m][d] *= (6 * V);
            cout << " " << hist_m[m][d];
        }
        cout << "\n";
    }
    cout << "S12_MIS";
    for (int k = 4; k <= 6; k++) { assert((s12_mis[k] * 1296) % 24 == 0); cout << " " << (s12_mis[k] * 1296 / 24); }
    cout << "\n";
    cout << "S14_MIS";
    for (int k = 4; k <= 6; k++) { assert((s14_mis[k] * 1296) % 28 == 0); cout << " " << (s14_mis[k] * 1296 / 28); }
    cout << "\n";

    // 6. Exact canonical pmask_all pair counts: (6+6), (6+8), (6+10), (8+8)!
    {
        // (6+6)
        int64_t t66[8] = {0}, ncof66[3] = {0}, cof66[3] = {0};
        for (auto& a : c6_v0) for (auto& b : c6_all) {
            int ov = a.vm.inter(b.vm);
            if (ov > 0) t66[ov]++;
            else {
                int cat = (a.typ == 0 || b.typ == 0) ? 0 : ((a.typ >= 2 && b.typ >= 2) ? 1 : 2);
                if (a.pm.intersects(b.pm)) cof66[cat]++; else ncof66[cat]++;
            }
        }
        cout << "T66_ORD";
        for (int j = 1; j <= 6; j++) { t66[j] *= 36; assert(t66[j] % 2 == 0); cout << " " << t66[j]; }
        cout << "\n";
        cout << "N66_TYPED";
        for (int i = 0; i < 3; i++) { assert((ncof66[i] * 36) % 2 == 0); cout << " " << (ncof66[i] * 36 / 2); }
        for (int i = 0; i < 3; i++) { assert((cof66[i] * 36) % 2 == 0);  cout << " " << (cof66[i] * 36 / 2); }
        cout << "\n";

        // (6+8)
        int64_t t68[8] = {0}, nc68_6 = 0, nc68_5 = 0, c68_4 = 0, c68_3 = 0;
        for (auto& a : c6_v0) for (auto& b : c8_all) {
            int ov = a.vm.inter(b.vm);
            if (ov > 0) t68[ov]++;
            else if (a.pm.intersects(b.pm)) { if (b.mis >= 4) c68_4++; else c68_3++; }
            else { if (a.mis + b.mis >= 6) nc68_6++; else nc68_5++; }
        }
        cout << "T68";
        for (int j = 1; j <= 6; j++) cout << " " << (t68[j] * 36);
        cout << "\n";
        cout << "N68_TYPED " << (nc68_6 * 36) << " " << (nc68_5 * 36) << " " << (c68_4 * 36) << " " << (c68_3 * 36) << "\n";

        // (6+10)
        int64_t t610[8] = {0}, nc610 = 0, c610 = 0;
        for (auto& a : c6_v0) for (auto& b : c10_all) {
            int ov = a.vm.inter(b.vm);
            if (ov > 0) t610[ov]++;
            else if (a.pm.intersects(b.pm)) c610++;
            else nc610++;
        }
        cout << "T610";
        for (int j = 1; j <= 6; j++) cout << " " << (t610[j] * 36);
        cout << "\n";
        cout << "N610 " << (nc610 * 36) << " " << (c610 * 36) << "\n";

        // (8+8)
        int64_t t88[10] = {0}, nc88 = 0, c88 = 0;
        for (auto& a : c8_v0) for (auto& b : c8_all) {
            int ov = a.vm.inter(b.vm);
            if (ov > 0) t88[ov]++;
            else if (a.pm.intersects(b.pm)) c88++;
            else nc88++;
        }
        cout << "T88_ORD";
        for (int j = 1; j <= 8; j++) { t88[j] *= 27; cout << " " << t88[j]; }
        cout << "\n";
        assert((nc88 * 27) % 2 == 0 && (c88 * 27) % 2 == 0);
        cout << "N88_UNORD " << (nc88 * 27 / 2) << " " << (c88 * 27 / 2) << "\n";
    }

    // 7. Exact E118-1 Bent 1-layer Gram census + 2-layer F_INDEP census!
    {
        struct Bent { int p, q; int bdy[6]; int sel4[4]; B648 ic; bool in_all7[E]; bool in_ic[P]; };
        vector<Bent> bs;
        for (int e = 0; e < E; e++) for (int i = 0; i < 4; i++) for (int j = i + 1; j < 4; j++) {
            int p = edge_p[e][i], q = edge_p[e][j];
            if (plaq_pl[p] == plaq_pl[q]) continue;
            Bent b{}; b.p = p; b.q = q;
            int k = 0;
            for (int t = 0; t < 4; t++) if (plaq_e[p][t] != e) b.bdy[k++] = plaq_e[p][t];
            for (int t = 0; t < 4; t++) if (plaq_e[q][t] != e) b.bdy[k++] = plaq_e[q][t];
            for (int t = 0; t < 6; t++) b.in_all7[b.bdy[t]] = true;
            b.in_all7[e] = true;
            for (int t = 0; t < 6; t++) for (int u = 0; u < 4; u++) {
                int pp = edge_p[b.bdy[t]][u];
                b.ic.set(pp); b.in_ic[pp] = true;
            }
            bool found = false;
            for (int a = 0; a < 3 && !found; a++) for (int b_ = a + 1; b_ < 3 && !found; b_++)
                for (int c = 3; c < 6 && !found; c++) for (int d = c + 1; d < 6 && !found; d++) {
                    int es[4] = {b.bdy[a], b.bdy[b_], b.bdy[c], b.bdy[d]};
                    bool ok = true;
                    for (int u = 0; u < 4 && ok; u++) for (int v = u + 1; v < 4 && ok; v++)
                        if (share_rem_plaq(es[u], es[v], p, q)) ok = false;
                    if (ok) { for (int u = 0; u < 4; u++) b.sel4[u] = es[u]; found = true; }
                }
            assert(found);
            bs.push_back(b);
        }
        assert(bs.size() == 2592);
        auto& b0 = bs[0];
        // Classify every b1 in bs into 4 disjoint classes for 1-layer Gram row sum:
        //  cat 0: ic_disj (b0.ic cap b1.ic == empty -> ALL 8 links independent, ZERO touching plaquettes!)
        //  cat 1: non-ic_disj, YET all 4 links of b0.sel4 AND all 4 links of b1.sel4 are disjoint from opposite all7 AND mutually non-cofacial after deleting {p0,q0,p1,q1}, with k_touch = |b0.ic cap b1.ic| <= 6!
        //  cat 2: free >= 3 links in b0.sel4 avoiding b1.all7 (only touching Phi_{b1} on <= k_phi plaquettes)
        //  cat 3: remaining pairs (<= 2 free links: only 1 diag + 19!)
        int c_ic_disj = 0, c_8ind_touch = 0, c_f4_only = 0, c_f3 = 0, c_rest = 0;
        int max_ic_inter_8ind = 0, max_phi_touch_f4 = 0, max_phi_touch_f3 = 0;
        for (auto& b1 : bs) {
            if (!b0.ic.intersects(b1.ic)) { c_ic_disj++; continue; }
            // Count |b0.ic cap b1.ic|
            int ic_ov = 0;
            for (int pp = 0; pp < P; pp++) if (b0.in_ic[pp] && b1.in_ic[pp]) ic_ov++;
            // Check if all 8 links (b0.sel4 + b1.sel4) are pairwise disjoint from each other's all7 and share no plaquette outside {p0,q0,p1,q1}!
            bool all8_ok = (b0.p != b1.p && b0.p != b1.q && b0.q != b1.p && b0.q != b1.q);
            if (all8_ok) {
                for (int u = 0; u < 4; u++) if (b1.in_all7[b0.sel4[u]] || b0.in_all7[b1.sel4[u]]) all8_ok = false;
                for (int u = 0; u < 4 && all8_ok; u++) for (int v = 0; v < 4 && all8_ok; v++) {
                    for (int w = 0; w < 4; w++) {
                        int pp = edge_p[b0.sel4[u]][w];
                        if (pp == b0.p || pp == b0.q || pp == b1.p || pp == b1.q) continue;
                        for (int z = 0; z < 4; z++) if (edge_p[b1.sel4[v]][z] == pp) all8_ok = false;
                    }
                }
            }
            if (all8_ok) {
                c_8ind_touch++;
                max_ic_inter_8ind = max(max_ic_inter_8ind, ic_ov);
                continue;
            }
            // Otherwise count best free links in any valid sel4(b0) avoiding b1.all7
            int best_nf = 0, best_pt = 18;
            for (int a = 0; a < 3; a++) for (int b_ = a + 1; b_ < 3; b_++)
                for (int c = 3; c < 6; c++) for (int d = c + 1; d < 6; d++) {
                    int es[4] = {b0.bdy[a], b0.bdy[b_], b0.bdy[c], b0.bdy[d]};
                    bool ok = true;
                    for (int u = 0; u < 4 && ok; u++) for (int v = u + 1; v < 4 && ok; v++)
                        if (share_rem_plaq(es[u], es[v], b0.p, b0.q)) ok = false;
                    if (!ok) continue;
                    int nf = 0;
                    bool sel_p[P] = {false};
                    for (int u = 0; u < 4; u++) if (!b1.in_all7[es[u]]) {
                        nf++;
                        for (int w = 0; w < 4; w++) sel_p[edge_p[es[u]][w]] = true;
                    }
                    int pt = 0;
                    for (int pp = 0; pp < P; pp++) if (sel_p[pp] && b1.in_ic[pp]) pt++;
                    if (nf > best_nf || (nf == best_nf && pt < best_pt)) { best_nf = nf; best_pt = pt; }
                }
            if (best_nf == 4) { c_f4_only++; max_phi_touch_f4 = max(max_phi_touch_f4, best_pt); }
            else if (best_nf == 3) { c_f3++; max_phi_touch_f3 = max(max_phi_touch_f3, best_pt); }
            else c_rest++;
        }
        assert(c_ic_disj + c_8ind_touch + c_f4_only + c_f3 + c_rest == 2592);
        cout << "BENT_GRAM " << c_ic_disj << " " << c_8ind_touch << " " << max_ic_inter_8ind
             << " " << c_f4_only << " " << max_phi_touch_f4 << " " << c_f3 << " " << max_phi_touch_f3 << " " << c_rest << "\n";

        // 2-layer F_INDEP for B_8^(>=1)
        bool sel4_p[P] = {false};
        for (int u = 0; u < 4; u++) for (int w = 0; w < 4; w++) sel4_p[edge_p[b0.sel4[u]][w]] = true;
        int f_ind[5] = {0};
        for (int f0 = 0; f0 < P; f0++) {
            if (b0.in_ic[f0]) continue;
            int nf = 0;
            for (int t = 0; t < 4; t++) {
                int e = plaq_e[f0][t];
                bool bad = false;
                for (int w = 0; w < 4; w++) {
                    int pp = edge_p[e][w];
                    if (pp == f0 || pp == b0.p || pp == b0.q) continue;
                    if (sel4_p[pp]) bad = true;
                }
                if (!bad) nf++;
            }
            f_ind[nf]++;
        }
        assert(f_ind[0] + f_ind[1] + f_ind[2] + f_ind[3] + f_ind[4] == 630);
        cout << "F_INDEP " << f_ind[0] << " " << f_ind[1] << " " << f_ind[2] << " " << f_ind[3] << " " << f_ind[4] << "\n";
    }

    // 8. Exact Checked-__int128_t 7/12 Occupied-Site DP up to N_DP = 180!
    const int A = 6 * V;
    vector<array<int, 5>> next_arc(A);
    for (int v = 0; v < V; v++)
        for (int d = 0; d < 6; d++) {
            int nv = adj_v[v][d], k = 0;
            for (int d2 = 0; d2 < 6; d2++) if (d2 != (d ^ 1)) next_arc[v * 6 + d][k++] = nv * 6 + d2;
        }
    vector<I> prob(A, 0), nxt(A, 0);
    prob[0] = unit;
    vector<I> c_m(N_DP + 1, 0), max_ph(21, 0);
    max_ph[0] = unit;
    for (int step_i = 1; step_i <= N_DP; step_i++) {
        fill(nxt.begin(), nxt.end(), 0);
        for (int a = 0; a < A; a++) {
            if (prob[a] == 0) continue;
            I share = upper(prob[a], 5);
            for (int nb : next_arc[a]) nxt[nb] += share;
        }
        prob.swap(nxt);
        c_m[step_i] = upper(Big(A) * prob[0], 1);
        if (step_i <= 20) { I mx = 0; for (I x : prob) mx = max(mx, x); max_ph[step_i] = mx; }
    }

    vector<array<Row, 17>> A_tab(N_DP + 1);
    for (int qi = 0; qi < 17; qi++) {
        int rate = rates[qi];
        Table cur{};
        for (int r = 2; r <= V; r++) cur[r].a = planeUnit;
        for (int t = 0; t <= N_DP - 2; t++) {
            for (int r = 0; r <= V; r++) {
                if (r == 0) A_tab[t][qi][r] = upper(Big(cur[2].a) * unit, planeUnit);
                else if (r < V - 2) A_tab[t][qi][r] = upper(Big(average_plane(cur[r + 2], r)) * unit, planeUnit);
                else {
                    I base = upper(Big(average_plane(cur[V], V - 2)) * unit, planeUnit);
                    A_tab[t][qi][r] = mult(base, power_rate(rate, r + 2 - V));
                }
            }
            if (t < N_DP - 2) {
                Table nx{};
                for (int r = 2; r <= V; r++) {
                    I cap = upper(Big(power_rate(rate, max(0, t + 1 + r - V))) * planeUnit, unit);
                    nx[r] = step_plane(cur, r, rate, cap);
                }
                cur = nx;
            }
        }
    }

    vector<array<Row, 17>> C_tab(N_DP + 1);
    for (int m = 4; m <= N_DP; m += 2) {
        for (int qi = 0; qi < 17; qi++) {
            int rate = rates[qi];
            for (int r = 0; r <= V; r++) {
                I chord;
                if (m <= 14) {
                    Big acc = 0, p5 = 1;
                    for (int i = 0; i < m; i++) p5 *= 5;
                    for (int d = 1; d <= m; d++) {
                        if (hist_m[m][d] == 0) continue;
                        I qmd = power_rate(rate, m - d), qd = power_rate(rate, d);
                        I fac = unit - (Big(unit - qd) * r) / V;
                        acc += Big(hist_m[m][d]) * mult(qmd, fac);
                    }
                    chord = upper(acc, (I)p5); // Note: 5^14 = 6,103,515,625 < 2^33 fits in int64_t!
                } else {
                    I qm = power_rate(rate, m);
                    I fac = unit - (Big(unit - qm) * r) / V;
                    chord = mult(c_m[m], fac);
                }
                I best = chord;
                for (int h = 2; h <= min(m, 20); h++) {
                    I pref = mult(upper(Big(A) * max_ph[h], 1), A_tab[m - h][qi][r]);
                    if (pref < best) best = pref;
                }
                C_tab[m][qi][r] = best;
            }
            for (int r = 1; r <= V; r++) C_tab[m][qi][r] = min(C_tab[m][qi][r], C_tab[m][qi][r - 1]);
        }
    }

    // Stage 1: F6[n][r] (words of length m >= 6 ONLY)
    vector<Row> F6(N_DP + 1);
    for (int r = 0; r <= V; r++) F6[0][r] = unit;
    for (int n = 6; n <= N_DP; n += 2) {
        Row acc{};
        for (int m = 6; m <= n; m += 2) {
            int l = n - m;
            if (l == 2 || l == 4) continue;
            Row best_m; best_m.fill((I(1) << 61));
            for (int qi = 0; qi < 17; qi++) {
                int rate = rates[qi];
                I am = unit;
                for (int i = 0; i < m; i++) am = upper(Big(am) * rho, rate);
                array<I, V + 2> B{}; B[V + 1] = 0;
                for (int r = V; r >= 0; r--) {
                    I v1 = mult(am, F6[l][r]);
                    I v2 = (r < V) ? upper(Big(B[r + 1]) * rate, rho) : 0;
                    B[r] = min(F6[l][r], max(v1, v2));
                }
                for (int r = 0; r <= V; r++) {
                    I val = mult(C_tab[m][qi][r], B[r]);
                    if (val < best_m[r]) best_m[r] = val;
                }
            }
            for (int r = 0; r <= V; r++) acc[r] += best_m[r];
        }
        for (int r = 0; r <= V; r++) F6[n][r] = upper(Big(2) * acc[r], n);
        for (int r = 1; r <= V; r++) F6[n][r] = min(F6[n][r], F6[n][r - 1]);
    }

    // Stage 2: F4[n][r] WITH 3-LINE 7/12 LOCAL-NEIGHBORHOOD SQUARE-HIT THEOREM!
    vector<Row> F4(N_DP + 1);
    for (int r = 0; r <= V; r++) F4[0][r] = unit;
    for (int n = 4; n <= N_DP; n += 4) {
        for (int r = 0; r <= V; r++) {
            I c1 = 0;
            if (r >= 4) {
                I wj[5] = {0, 0, 0, 0, 0};
                for (int j = 1; j <= 4; j++) {
                    int s = min(V, r + 4 - j);
                    int j_eff = max(j, 4 - (V - r));
                    wj[j] = mult(power_rate(rho, j_eff), F4[n - 4][s]);
                }
                I W_ge2 = max({upper(wj[2], 2), upper(wj[3], 3), upper(wj[4], 4)});
                I w_max = max({wj[1], wj[2], wj[3], wj[4]});
                Big b1;
                if (wj[1] >= W_ge2) {
                    int N1 = min(5 * r, 648);
                    b1 = Big(N1) * wj[1] + Big(12 * r - N1) * W_ge2;
                } else {
                    b1 = Big(12 * r) * W_ge2;
                }
                Big b2 = Big(648) * w_max;
                c1 = upper(Big(16) * min(b1, b2), Big(n) * 625);
            } else if (r >= 1) {
                int nhit = min(5184, 96 * r);
                I b1 = 0;
                for (int s = r; s <= min(V, r + 3); s++)
                    b1 = max(b1, mult(power_rate(rho, 4 - (s - r)), F4[n - 4][s]));
                c1 = upper(Big(2) * nhit * b1, Big(n) * 625);
            }
            I c2 = 0;
            if (n >= 8) {
                int ovs[3][3] = {{8, 4, 4}, {96, 2, 6}, {160, 1, 7}};
                for (auto& ov : ovs) {
                    I b2 = 0;
                    for (int s = r; s <= min(V, r + ov[2]); s++) {
                        int j = ov[1] + (ov[2] - (s - r));
                        b2 = max(b2, mult(power_rate(rho, j), F4[n - 8][s]));
                    }
                    c2 += upper(Big(5184) * ov[0] * b2, Big(n) * 390625);
                }
            }
            F4[n][r] = c1 + c2;
        }
    }

    cout << "C16_0 " << C_tab[16][0][0] << "\n";
    for (int n = 6; n <= N_DP; n += 2) {
        I s_rest = 0; // Lists with AT LEAST ONE 4-cycle (n2 >= 4)!
        for (int n1 = 0; n1 < n; n1 += 2) {
            int n2 = n - n1;
            if (n2 % 4 != 0) continue;
            if (n1 == 0) s_rest += F4[n2][0];
            else if (n1 >= 6) {
                int rmax = min(V, n1);
                I f4m = 0;
                for (int r = 4; r <= rmax; r++) f4m = max(f4m, F4[n2][r]);
                s_rest += mult(F6[n1][0], f4m);
            }
        }
        I s_tot = F6[n][0] + s_rest;
        cout << "DP " << n << " " << s_tot << " " << F6[n][0] << " " << s_rest << "\n";
    }
    return 0;
}
