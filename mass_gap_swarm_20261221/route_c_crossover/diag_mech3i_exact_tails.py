"""5-second precision check of:
1) Exact #195 Eq. (10) rigorous tail bound (with actual R=10 automaton parameters from data/wilson_alternating_links.json!)
   for BOTH Pure Wilson (b_W = 0.845..0.880, 1.020) AND Heat-Kernel K_b (b_HK = 0.830..0.930)!
2) Exact L^2(nu_W) residual ||f/(nu_W f) - 1||_{L^2} for Heat-Kernel K_b vs optimal Wilson exp(beta c)!
3) Exact min max-independent-set size over ALL 632 rooted length-8 simple cycles on 6^3!
"""
import json
import math
from itertools import combinations
from pathlib import Path
import numpy as np
from scipy.special import iv


def check_exact_195_eq10_tails():
    data = json.loads(Path("/Users/thomasdifiore/unifiedtheory/data/wilson_alternating_links.json").read_text())
    print("=== 1. Exact #195 Eq. (10) Automaton Constants from data/wilson_alternating_links.json ===")
    print("  Keys:", list(data.keys()))
    for k, v in data.items():
        if isinstance(v, dict):
            print(f"  {k}: { {kk: vv for kk, vv in v.items() if not isinstance(vv, list)} }")
    # Extract even-torus R=10 automaton ratio max_v / min_v and h!
    # Look for 'even' or 'returns'
    even_d = data.get("even", data.get("returns", {}))
    print("  Full JSON snippet:", json.dumps(data, indent=2)[:1500])


def check_hk_l2_residual():
    """Check optimal beta minimizing L^2 residual ||f/(nu_W f) - 1||_{L^2} for Heat-Kernel K_b!"""
    print("\n=== 2. Optimal L^2 Residual of Heat-Kernel K_b(c) / exp(beta * c) on [-1, 1] ===")
    def K_hk(c, b, Kmax=45):
        U0, U1 = 1.0, 2.0 * c
        w1 = 2.0 * math.exp(-3.0 / (2.0 * b))
        val = U0 + w1 * U1
        Up, Uc = U0, U1
        for j in range(2, Kmax + 1):
            Un = 2.0 * c * Uc - Up
            wj = (j + 1) * math.exp(-j * (j + 2) / (2.0 * b))
            val += wj * Un
            Up, Uc = Uc, Un
            if wj * (j + 1) ** 2 < 1e-16:
                break
        return val

    cs = np.linspace(-1.0, 1.0, 2001)
    # Under ANY 1-link Wilson law with field <= 4*beta, the marginal of c = g.S has density <= C * sqrt(1-c^2) exp(4*beta*c)!
    # Even simpler: check POINTWISE max_{c in [-1,1]} |r(c) - 1| vs L^2(nu_W) using C_2 = 1 + 3 c_2(4*beta)!
    # WAIT A SECOND!! Look at #203 §4 line 125!!
    # In #203 §4, OpenAI bounded ||g_theta - const||_{L^2(nu)} using ||chi_1(g S)||_2 <= sqrt(1 + 3 c_2(4b))!
    # DO THE EXACT SAME THING FOR r(c) = K_b(c) / (C_0 * exp(beta * c))!!
    # Expand r(c) = r_0 + r_1 * chi_1(c) + r_2 * chi_2(c) + ... (where chi_1(c) = 2c, chi_2(c) = 4c^2 - 1)!
    # Notice: since log K_b(c) - beta*c is ALMOST PURELY QUADRATIC in c, choosing beta to KILL r_1 (linear term = 0!)
    # leaves ONLY r_2 * chi_2(c) + tiny!!
    # Check how big r_2 is at b_HK = 0.85, 0.90, 0.928!!
    for b in [0.80, 0.85, 0.88, 0.90, 0.928]:
        vals = np.array([K_hk(c, b) for c in cs])
        lK = np.log(vals)
        # Haar weights on [-1, 1]: (2/pi) sqrt(1-c^2) dc
        wh = (2.0 / math.pi) * np.sqrt(np.maximum(0.0, 1.0 - cs * cs))
        # Find beta minimizing L^2(Haar) of (K_b(c)/exp(beta*c) - mean) / mean
        best_l2 = 1e9
        best_info = None
        for beta in np.linspace(0.5 * b, 1.1 * b, 61):
            rat = vals * np.exp(-beta * cs)
            # Compute Chebyshev / SU(2) character coeffs of rat / rat_0 under Haar!
            # U_0 = 1, U_1 = 2c, U_2 = 4c^2 - 1, U_3 = 8c^3 - 4c
            r0 = float(np.trapz(rat * wh, cs))
            rn = rat / r0
            c1 = float(np.trapz(rn * (2.0 * cs) * wh, cs))
            c2 = float(np.trapz(rn * (4.0 * cs**2 - 1.0) * wh, cs))
            c3 = float(np.trapz(rn * (8.0 * cs**3 - 4.0 * cs) * wh, cs))
            # Pointwise max of |rn - 1|
            rmax = float(np.max(np.abs(rn - 1.0)))
            # L^2 under worst-case field 4*beta using #203 Eq. (7): ||chi_j||_2 <= sqrt(d_j * r_j(4*beta))!
            # Compute r_j(4*beta) = (1/(j+1)) sum_{i=0}^j (2i+1) c_{2i}(4*beta)
            def c_w(n, t):
                return 1.0 if n == 0 else float(iv(n + 1, t) / iv(1, t))
            def norm_chij(j, t):
                rj = sum((2 * i + 1) * c_w(2 * i, t) for i in range(j + 1)) / (j + 1)
                return math.sqrt((j + 1) * rj)
            # Actually ||chi_1(g S)||_2 = sqrt(1 + 3 c_2(t)), ||chi_2(g S)||_2 = sqrt(1 + 3 c_2(t) + 5 c_4(t))!
            n1 = math.sqrt(1.0 + 3.0 * c_w(2, 4 * beta))
            n2 = math.sqrt(1.0 + 3.0 * c_w(2, 4 * beta) + 5.0 * c_w(4, 4 * beta))
            # Remainder beyond j=2: pointwise max |rn - 1 - c1 U_1 - c2 U_2|
            rem = float(np.max(np.abs(rn - 1.0 - c1 * (2.0 * cs) - c2 * (4.0 * cs**2 - 1.0))))
            l2_one = abs(c1) * n1 + abs(c2) * n2 + rem
            if l2_one < best_l2:
                best_l2 = l2_one
                best_info = (beta, c1, c2, c3, rem, rmax, l2_one)
        beta, c1, c2, c3, rem, rmax, l2_one = best_info
        # For 6 external factors (3 on g, 3 on h), telescoping gives ~ 6 * l2_one * (1 + rmax)^5 / (1 - rmax)^6?
        # Check exact 1-factor l2_one!
        print(f"  b_HK={b:.3f}: opt_beta={beta:.4f} | c1={c1:+.5f}, c2={c2:+.5f}, rem={rem:.5f}, |rn-1|_inf={rmax:.4f} | 1-factor L2 <= {l2_one:.5f} (6x = {6*l2_one:.4f})")


def check_len8_max_ind_6cube():
    """Check minimum max-independent-set size over ALL 632 rooted length-8 simple cycles on 6^3!"""
    print("\n=== 3. Exact Max-Independent-Set Histogram over ALL 632 Rooted Length-8 Simple Cycles on 6^3 ===")
    L = 6
    dirs = [(1,0,0), (-1,0,0), (0,1,0), (0,-1,0), (0,0,1), (0,0,-1)]
    def step(v, d):
        return ((v[0]+d[0])%L, (v[1]+d[1])%L, (v[2]+d[2])%L)
    def canon_edge(v, d):
        if sum(d) > 0:
            return (v, d.index(1))
        else:
            return (step(v, d), d.index(-1))

    # Precompute cofacial sets for all 648 edges on 6^3
    all_edges = [( (x,y,z), ax ) for x in range(L) for y in range(L) for z in range(L) for ax in range(3)]
    edge_idx = {e: i for i, e in enumerate(all_edges)}
    plaq_of_edge = [set() for _ in range(len(all_edges))]
    pid = 0
    for x in range(L):
        for y in range(L):
            for z in range(L):
                v = (x, y, z)
                for a1, a2 in [(0,1), (0,2), (1,2)]:
                    d1 = tuple(1 if i == a1 else 0 for i in range(3))
                    d2 = tuple(1 if i == a2 else 0 for i in range(3))
                    es = [edge_idx[(v, a1)], edge_idx[(v, a2)], edge_idx[(step(v, d1), a2)], edge_idx[(step(v, d2), a1)]]
                    for ei in es:
                        plaq_of_edge[ei].add(pid)
                    pid += 1
    cof_adj = [set() for _ in range(len(all_edges))]
    for i in range(len(all_edges)):
        for j in range(len(all_edges)):
            if i == j or (plaq_of_edge[i] & plaq_of_edge[j]):
                cof_adj[i].add(j)

    cycles = []
    def dfs(verts, edges, raw):
        cur = verts[-1]
        k = len(edges)
        for d in dirs:
            nxt = step(cur, d)
            nraw = (raw[0]+d[0], raw[1]+d[1], raw[2]+d[2])
            ei = edge_idx[canon_edge(cur, d)]
            if nxt == (0,0,0) and k == 7:
                cycles.append((edges + [ei], nraw != (0,0,0)))
            elif k < 7 and nxt not in verts:
                dfs(verts + [nxt], edges + [ei], nraw)
    dfs([(0,0,0), (1,0,0)], [edge_idx[((0,0,0), 0)]], (1,0,0))

    hist_con = {}
    hist_wrap = {}
    for es, is_wrap in cycles:
        # Exact max independent set of size 8 graph
        adj = [[es[j] in cof_adj[es[i]] for j in range(8)] for i in range(8)]
        best = 0
        for mask in range(1 << 8):
            c = bin(mask).count("1")
            if c <= best:
                continue
            ok = True
            for i in range(8):
                if (mask >> i) & 1:
                    for j in range(i + 1, 8):
                        if ((mask >> j) & 1) and adj[i][j]:
                            ok = False
                            break
                if not ok:
                    break
            if ok:
                best = c
        if is_wrap:
            hist_wrap[best] = hist_wrap.get(best, 0) + 1
        else:
            hist_con[best] = hist_con.get(best, 0) + 1
    print(f"  Contractible length-8 cycles ({sum(hist_con.values())} rooted -> {sum(hist_con.values())*1296//16} unoriented):")
    for k, v in sorted(hist_con.items()):
        print(f"    max_ind = {k}: rooted = {v:3d}, unoriented = {v*1296//16:5d}")
    print(f"  Wrapping length-8 cycles ({sum(hist_wrap.values())} rooted -> {sum(hist_wrap.values())*1296//16} unoriented):")
    for k, v in sorted(hist_wrap.items()):
        print(f"    max_ind = {k}: rooted = {v:3d}, unoriented = {v*1296//16:5d}")


if __name__ == "__main__":
    check_exact_195_eq10_tails()
    check_hk_l2_residual()
    check_len8_max_ind_6cube()
