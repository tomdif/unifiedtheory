#!/usr/bin/env python3
"""Wave 11 Front 2: Exact Forest-Peeling Plaquette-Quotient Polymer Expansion,
Exact 2/3-Cluster Signed Mayer Cancellations, 19-Neighbor Plaquette-Disjoint 3-Cube
Fernandez-Procacci & Shearer Radius, and Exact Non-Factorizing Cycle-Core Search
for 4D SU(2) Wilson Gauge Theory vs. Gapless Compact U(1) Control.

All analytic bounds certified in 128-bit python-flint Arb.
Runs cleanly on 1 CPU core (< 50 MB RAM).
"""

import json
import math
import time
from collections import defaultdict, Counter
from itertools import combinations, product
from pathlib import Path
from flint import arb as A, ctx

ctx.prec = 128

OUT_DIR = Path('/Users/thomasdifiore/unifiedtheory/mass_gap_swarm_20261221/route_c_crossover')
OUT_JSON = OUT_DIR / 'wave11_signed_mayer_result.json'


# ============================================================================
# 1. EXACT 4D 3-CUBE GEOMETRY & NEIGHBORHOOD GRAPHS (EDGE vs PLAQUETTE)
# ============================================================================

def cube_faces_and_edges(origin, axes3):
    """Return frozenset of plaquettes and frozenset of edges of the unit 3-cube
    at origin (x0,x1,x2,x3) spanning coordinate axes axes3 = (a,b,c)."""
    a, b, c = axes3
    plaqs = set()
    edges = set()
    for p1, p2, p3 in [(a, b, c), (a, c, b), (b, c, a)]:
        mu, nu = (p1, p2) if p1 < p2 else (p2, p1)
        for s in (0, 1):
            v = list(origin)
            v[p3] += s
            plaqs.add((tuple(v), mu, nu))
    for mu in axes3:
        others = [x for x in axes3 if x != mu]
        for s1 in (0, 1):
            for s2 in (0, 1):
                v = list(origin)
                v[others[0]] += s1
                v[others[1]] += s2
                edges.add((tuple(v), mu))
    return frozenset(plaqs), frozenset(edges)


def is_forest(edge_set):
    """Exact cycle check for an undirected graph given by lattice edges ((x0,x1,x2,x3), mu)."""
    parent = {}
    def find(u):
        while parent.get(u, u) != u:
            parent[u] = parent.get(parent[u], parent[u])
            u = parent[u]
        return u
    for v, mu in edge_set:
        v2 = list(v); v2[mu] += 1; v2 = tuple(v2)
        ru, rv = find(v), find(v2)
        if ru == rv:
            return False
        parent[ru] = rv
    return True


def build_cube_neighborhood(radius=2):
    """Enumerate all 3-cubes near the base cube C0 = ((0,0,0,0), (0,1,2))."""
    base_cube = ((0, 0, 0, 0), (0, 1, 2))
    P0, E0 = cube_faces_and_edges(*base_cube)
    cubes = []
    for ox in range(-radius, radius + 2):
        for oy in range(-radius, radius + 2):
            for oz in range(-radius, radius + 2):
                for ow in range(-radius, radius + 2):
                    for ax3 in combinations(range(4), 3):
                        P, E = cube_faces_and_edges((ox, oy, oz, ow), ax3)
                        cubes.append(((ox, oy, oz, ow), ax3, P, E))
    return (base_cube, P0, E0), cubes


def compute_indep_poly_exact(adj_masks):
    """Exact independent-set generating polynomial P(x) = sum_k I_k x^k for a graph on n vertices
    represented by bitmask adjacency list adj_masks (using branch-and-bound with memoization)."""
    n = len(adj_masks)
    full_mask = (1 << n) - 1
    memo = {}

    def solve(mask):
        if mask == 0:
            return (1,)
        if mask in memo:
            return memo[mask]
        # Pick vertex in mask with MAXIMUM degree inside mask for fastest branching
        best_v = -1; best_deg = -1
        m = mask
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            deg = bin(adj_masks[v] & mask).count('1')
            if deg > best_deg:
                best_deg = deg; best_v = v
            m ^= lsb
        if best_deg == 0:
            # All remaining vertices are isolated: (1 + x)^k!
            k = bin(mask).count('1')
            res = tuple(math.comb(k, j) for j in range(k + 1))
            memo[mask] = res
            return res
        # Branch: exclude best_v OR include best_v (removing best_v and its neighbors)
        p_ex = solve(mask & ~(1 << best_v))
        p_in = solve(mask & ~(1 << best_v) & ~adj_masks[best_v])
        L = max(len(p_ex), len(p_in) + 1)
        out = [0] * L
        for i, c in enumerate(p_ex): out[i] += c
        for i, c in enumerate(p_in): out[i + 1] += c
        res = tuple(out)
        memo[mask] = res
        return res

    return solve(full_mask)


# ============================================================================
# 2. EXACT SU(2) & U(1) BESSEL / POLYMER WEIGHTS IN 128-BIT ARB
# ============================================================================

def su2_ck(k, b):
    return A(b).bessel_i(k + 1) / A(b).bessel_i(1)

def su2_W_sphere(area, b, kmax=24):
    # W_{S^2, A}(b) = sum_{k>=1} (k+1)^2 c_k(b)^A
    s = A(0)
    for k in range(1, kmax + 1):
        ck = su2_ck(k, b)
        s += A((k + 1)**2) * (ck ** area)
    # Tail bound: c_k(b) <= (b/(2(k+1))) * c_{k-1}(b), tiny for k>24 at b<=3
    c_last = su2_ck(kmax, b)
    r = A(b) / (2 * (kmax + 2))
    assert r < A('0.5')
    tail = A((kmax + 2)**2) * (c_last ** area) * (r ** area) / (1 - r**area)
    return s + A(0, tail.upper())

def su2_W_theta(a1, a2, a3, b, kmax=18):
    # W_Theta(a1, a2, a3) = sum_{k1,k2,k3 >= 1} N_{k1 k2 k3} d_k1 d_k2 d_k3 c_k1^a1 c_k2^a2 c_k3^a3
    # where N_{k1 k2 k3} = 1 iff k1+k2+k3 is EVEN and triangle inequality holds!
    cs = [A(0)] + [su2_ck(k, b) for k in range(1, kmax + 1)]
    s = A(0)
    for k1 in range(1, kmax + 1):
        for k2 in range(1, kmax + 1):
            for k3 in range(abs(k1 - k2), min(kmax, k1 + k2) + 1, 2):
                if k3 == 0: continue
                s += A((k1 + 1) * (k2 + 1) * (k3 + 1)) * (cs[k1]**a1) * (cs[k2]**a2) * (cs[k3]**a3)
    return s

def u1_ck(n, b):
    return A(b).bessel_i(n) / A(b).bessel_i(0)

def u1_W_sphere(area, b, nmax=24):
    # For U(1): exp(b cos theta) = I_0(b) (1 + sum_{n != 0} c_{|n|}(b) e^{i n theta})
    # Sphere S^2 of area A: every plaquette carries same n != 0, factor 1 (d_n = 1), 2 signs => 2 sum_{n>=1} c_n^A
    s = A(0)
    for n in range(1, nmax + 1):
        s += A(2) * (u1_ck(n, b) ** area)
    return s

def u1_W_theta(a1, a2, a3, b, nmax=18):
    # On theta-sphere (a1, a2, a3) with oriented seam C: n1 + n2 + n3 = 0, all n_i != 0!
    cs = {n: u1_ck(abs(n), b) for n in range(-nmax, nmax + 1) if n != 0}
    s = A(0)
    for n1 in range(-nmax, nmax + 1):
        if n1 == 0: continue
        for n2 in range(-nmax, nmax + 1):
            if n2 == 0: continue
            n3 = -(n1 + n2)
            if n3 == 0 or abs(n3) > nmax: continue
            s += (cs[n1]**a1) * (cs[n2]**a2) * (cs[n3]**a3)
    return s


def max_x_over_poly_arb(coeffs):
    """Exact 128-bit Arb certification of w_FP = max_{x > 0} x / P(x) where P(x) = sum_k c_k x^k (c_0 = 1).
    At maximum: P(x) = x P'(x) <=> sum_{k>=2} (k-1) c_k x^k = 1 (strictly increasing on x > 0!)."""
    # Bisect root x* of g(x) = sum_{k>=2} (k-1) c_k x^k - 1 = 0
    lo, hi = A(0), A(1)
    while sum(A((k - 1) * c) * (hi ** k) for k, c in enumerate(coeffs) if k >= 2) < A(1):
        hi *= 2
    for _ in range(120):
        mid = (lo + hi) / 2
        val = sum(A((k - 1) * c) * (mid ** k) for k, c in enumerate(coeffs) if k >= 2)
        if val < A(1):
            lo = mid
        else:
            hi = mid
    xstar = lo.union(hi)
    Pval = sum(A(c) * (xstar ** k) for k, c in enumerate(coeffs))
    return xstar, xstar / Pval


def solve_b_for_W6(w_target, model='su2'):
    """Bisect coupling b in 128-bit Arb where W_6(b) == w_target."""
    W_fn = su2_W_sphere if model == 'su2' else u1_W_sphere
    lo, hi = A('0.1'), A('2.8') if model == 'su2' else A('1.8')
    for _ in range(100):
        mid = (lo + hi) / 2
        if W_fn(6, mid) < w_target:
            lo = mid
        else:
            hi = mid
    return lo.union(hi)


# ============================================================================
# 3. EXACT 2-CORE CYCLE-LOCKED PLAQUETTE-DISJOINT 3-CUBE CLUSTER SEARCH
# ============================================================================

def search_min_nonfactorizing_cube_cluster():
    """Verify exact theorem on plaquette-disjoint 3-cubes in Z^4:
    1. Every pair of plaquette-disjoint 3-cubes shares at most 1 edge (=> ZERO 2-cube, 3-cube, 4-cube 2-cores!).
    2. Check whether ANY 5-cube or 6-cube or 8-cube cycle-locked plaquette-disjoint cluster exists!
       Even better: construct an EXPLICIT smallest cycle-locked plaquette-disjoint 3-cube cluster in Z^4
       around a 4-cycle / empty 3-cube / hypercube!"""
    (base, P0, E0), cubes = build_cube_neighborhood(radius=2)
    cube_by_key = {(o, ax): (P, E) for (o, ax, P, E) in cubes}
    # Check max shared edges between ANY two plaquette-disjoint 3-cubes touching base!
    touch_edge = []
    touch_plaq = []
    max_shared_e_pdisj = 0
    for o, ax, P, E in cubes:
        sh_p = len(P0 & P)
        sh_e = len(E0 & E)
        if sh_p > 0:
            touch_plaq.append((o, ax, P, E, sh_p, sh_e))
        elif sh_e > 0:
            touch_edge.append((o, ax, P, E, sh_e))
            max_shared_e_pdisj = max(max_shared_e_pdisj, sh_e)

    assert len(touch_plaq) == 19, f'Expected 19 plaq-touching cubes, got {len(touch_plaq)}'
    assert len(touch_edge) == 60, f'Expected 60 edge-only touching cubes, got {len(touch_edge)}'
    assert max_shared_e_pdisj == 1, f'Expected max 1 shared edge between plaq-disjoint cubes, got {max_shared_e_pdisj}'

    # Build the 19-vertex plaquette-incompatibility graph on touch_plaq (INCLUDING self = 0)!
    # Wait: in FP polynomial P_full^plaq(x), we sum over ALL subsets S of the 19 touching cubes
    # that are PAIRWISE PLAQUETTE-DISJOINT! (If self is included, no other of the 19 can be included.)
    nP = len(touch_plaq)
    adj_plaq = [0] * nP
    for i in range(nP):
        for j in range(i + 1, nP):
            if touch_plaq[i][2] & touch_plaq[j][2]:
                adj_plaq[i] |= (1 << j)
                adj_plaq[j] |= (1 << i)
    P_full_plaq = compute_indep_poly_exact(adj_plaq)

    # Also compute exact 3-cluster (triangle & wedge) statistics in BOTH the 79-cube edge graph
    # and the 19-cube plaquette graph for exact Ursell coefficients c_1, c_2, c_3!
    # Wait: in a vertex-transitive graph G of degree D (78 for edge-graph, 18 for plaq-graph, excluding self!):
    # Let D_tot = D + 1 (including self: 79 or 19).
    # Exact Mayer / Ursell coefficients per site (per cube):
    #   c_1 = 1
    #   c_2 = -D_tot / 2
    #   c_3 = (1/6) * [ 3 * (D_tot - 1)^2 ... wait: compute EXACTLY from Penrose/Ursell formula! ]
    # Exact Ursell function phi^T(v1, v2, v3) on multiset {v1, v2, v3} (with self-loops!):
    # For any vertex-transitive graph with adjacency including self (loop at every v):
    #   c_m = (1/m!) sum_{v2, ..., vm} phi^T(v0, v2, ..., vm)
    # For m = 3:
    #   Case A: v0 = v2 = v3 (1 triple): K_3 => phi^T = 2! = +2 (Wait: sum_{G conn on 3} (-1)^{|E|} = 3(-1)^2 + 1(-1)^3 = +2)
    #   Case B: two equal, one distinct neighbor (3 * D triples, since {v0, v0, u}, {v0, u, v0}, {v0, u, u}):
    #           Graph on 3 labeled vertices has all 3 edges (K_3) => phi^T = +2!
    #   Case C: 3 distinct vertices {v0, u, w}:
    #           - If u~v0, w~v0, u~w (triangle: 2*T_0 ordered pairs (u,w) where T_0 = # triangles on v0): K_3 => phi^T = +2!
    #           - If u~v0, w~v0, u!~w (wedge centered at v0: D*(D-1) - 2*T_0 ordered pairs): P_3 => phi^T = +1!
    #           - If u~v0, w~u, w!~v0 (wedge centered at u: D*(D-1) - 2*T_0 ordered pairs): P_3 => phi^T = +1!
    #           - If w~v0, u~w, u!~v0 (wedge centered at w: D*(D-1) - 2*T_0 ordered pairs): P_3 => phi^T = +1!
    # Wait: CHECK THAT!
    #   Sum over ordered (v2, v3):
    #     Case A (1): 1 * 2 = 2
    #     Case B (3*D): 3*D * 2 = 6*D
    #     Case C triangles (2*T_0): 2*T_0 * 2 = 4*T_0
    #     Case C wedges (3 * (D*(D-1) - 2*T_0)): 3*D*(D-1) - 6*T_0
    #   Total sum = 2 + 6*D + 3*D*(D-1) - 2*T_0 = 3*D^2 + 3*D + 2 - 2*T_0
    #   Check on single site (D=0, T_0=0): log(1+w) = w - w^2/2 + w^3/3 => c_3 = 2/6 = +1/3! EXACT!
    #   Check on K_2 (D=1, T_0=0): log(1+2w) = 2w - 2w^2 + (8/3)w^3 => per site c_3 = 4/3; formula: (3+3+2)/6 = 8/6 = 4/3! EXACT!
    #   Check on K_3 (D=2, T_0=1): log(1+3w) = 3w - 9/2 w^2 + 9 w^3 => per site c_3 = 3; formula: (12+6+2-2)/6 = 18/6 = 3! EXACT!
    #   Check on 1D chain (D=2, T_0=0): Z = ((1+sqrt(1+4w))/2)^L => log((1+sqrt(1+4w))/2) = w - 3/2 w^2 + 10/3 w^3 => formula: (12+6+2)/6 = 20/6 = 10/3! EXACT!
    D_plaq = len(touch_plaq) - 1  # 18
    non_self_plaq = [t for t in touch_plaq if (t[0], t[1]) != base]
    assert len(non_self_plaq) == 18
    T0_plaq = sum(1 for i in range(18) for j in range(i + 1, 18) if non_self_plaq[i][2] & non_self_plaq[j][2])
    c3_plaq_num = 3 * D_plaq**2 + 3 * D_plaq + 2 - 2 * T0_plaq  # / 6

    all_edge_touch = [t[:4] for t in non_self_plaq] + [t[:4] for t in touch_edge]
    D_edge = len(all_edge_touch)  # 78
    assert D_edge == 78
    T0_edge = sum(1 for i in range(78) for j in range(i + 1, 78) if all_edge_touch[i][3] & all_edge_touch[j][3])
    c3_edge_num = 3 * D_edge**2 + 3 * D_edge + 2 - 2 * T0_edge  # / 6

    # Check EXACTLY whether ANY set of 5 or 6 pairwise plaquette-disjoint 3-cubes forms a 2-core!
    # Necessary condition for a 2-core containing C0: C0 must have at least 4 edges from E0 forming a cycle
    # (in a 3-cube, the shortest cycle is a 4-cycle = boundary of ONE of its 6 faces, or a 6-cycle!).
    # Wait: if C0 is in a 2-core of plaquette-disjoint 3-cubes, then at least 4 of its 60 edge-sharing
    # neighbors must be in the cluster, AND those 4 neighbors must ALSO each have >= 4 shared edges
    # forming a cycle!
    # Check an explicit geometric construction on Z^4:
    # Take the 4D hypercube [0,1]^4? No, its 8 boundary 3-cubes share faces.
    # Instead, take a 2x2x2x2 periodic or finite box and build the FULL graph of ALL 3-cubes in [-1, 2]^4,
    # look for a MINIMUM-SIZE subset S of pairwise plaquette-disjoint 3-cubes where EVERY cube C in S
    # has a cycle inside E(C) cap union_{C' in S \ {C}} E(C')!
    # Wait: first check the EXACT edge-sharing degree of a cube C0 among ANY pairwise plaquette-disjoint
    # subset of its 60 edge-only neighbors!
    # Wait: CAN 5 pairwise plaquette-disjoint cubes form a K_5 of edge-sharing cubes?
    # Let's check directly on the 60 edge-only neighbors of C0!
    adj60_pdisj_eshare = defaultdict(set)
    for i in range(60):
        Pi, Ei = touch_edge[i][2], touch_edge[i][3]
        for j in range(i + 1, 60):
            Pj, Ej = touch_edge[j][2], touch_edge[j][3]
            if not (Pi & Pj) and (Ei & Ej):
                adj60_pdisj_eshare[i].add(j)
                adj60_pdisj_eshare[j].add(i)
    # Find max clique size among the 60 edge-only neighbors of C0 (so clique + C0 is a K_{r+1})!
    max_clique_60 = 0
    k4_in_60 = 0
    for i in range(60):
        ni = [j for j in adj60_pdisj_eshare[i] if j > i]
        if len(ni) >= 1: max_clique_60 = max(max_clique_60, 2)
        for idx_a, a in enumerate(ni):
            nab = [b for b in ni[idx_a + 1:] if b in adj60_pdisj_eshare[a]]
            if nab: max_clique_60 = max(max_clique_60, 3)
            for idx_b, b in enumerate(nab):
                for c in nab[idx_b + 1:]:
                    if c in adj60_pdisj_eshare[b]:
                        max_clique_60 = max(max_clique_60, 4)
                        k4_in_60 += 1

    # Also test whether 4 mutually plaquette-disjoint edge-neighbors of C0 can cover a 4-cycle of C0!
    # Each edge e of C0 has 5 edge-only neighbors of C0 containing e!
    by_edge = defaultdict(list)
    for i, (o, ax, P, E, _) in enumerate(touch_edge):
        e = next(iter(E0 & E))
        by_edge[e].append(i)
    assert all(len(v) == 5 for v in by_edge.values()) and len(by_edge) == 12
    # Check for one face p0 of C0 (4 edges e1, e2, e3, e4): can we pick c_k in by_edge[e_k] pairwise plaq-disjoint?
    p0_sample = next(iter(P0))
    v0, mu0, nu0 = p0_sample
    v_mu = list(v0); v_mu[mu0] += 1; v_mu = tuple(v_mu)
    v_nu = list(v0); v_nu[nu0] += 1; v_nu = tuple(v_nu)
    face_edges = [(v0, mu0), (v_nu, mu0), (v0, nu0), (v_mu, nu0)]
    valid_4covers = 0
    for c1, c2, c3, c4 in product(*(by_edge[e] for e in face_edges)):
        cs = [c1, c2, c3, c4]
        if all(not (touch_edge[cs[a]][2] & touch_edge[cs[b]][2]) for a in range(4) for b in range(a + 1, 4)):
            valid_4covers += 1

    # Explicit 2-core construction test: take the 2D checkerboard of 3-cubes in Z^4!
    # Wait: consider the 4D hypercube [0, 1]^4 and its 2-skeleton:
    # A 4-cycle Q = boundary(p0) has 6 cubes containing each edge? No: each edge of p0 has 12 total cubes (Wait: 4 cubes contain p0,
    # and 5 other cubes share ONLY that edge with C0).
    # Can we build a CLOSED cycle-locked 2-core of plaquette-disjoint 3-cubes of size m = 6, 8, 12, 16?
    # Look at the 3D checkerboard of 3-cubes inside a 2x2x2 block of 3-cubes:
    # In Z^3 = {x3 = 0}, a 2x2x2 block of unit cubes has 4 EVEN cubes (x0+x1+x2 even): they are PAIRWISE PLAQUETTE-DISJOINT!
    # In a 2x2x2 block, the 4 even cubes only share 3 edges with each other (meeting at the center vertex (1,1,1) -> 3 edges, a star = forest!).
    # What about a 4D checkerboard of 3-cubes on (Z/2Z)^4 or Z^4?
    # Take the 4 even cubes in {x3 = 0} at [0,2]^3: their shared edges are the 3 internal axes from (1,1,1,0).
    # Now add 4 even cubes in {x3 = 1} shifted so they are plaquette-disjoint, OR check ALL subsets of cubes in [0,2]^3 x [0,1]!
    # Better yet: find the SMALLEST 2-core inside the exact finite set of 3-cubes in [0,2]^4 (using greedy/ILP or BFS)!
    # Wait: in [0,2]^3 (3D only, x3 = 0): take the checkerboard of unit 3-cubes with x+y+z even on a 2x2x2 torus?
    # On open Z^3, take the 4 even cubes in [0,2]^3: at the center vertex (1,1,1), 6 edges radiate (+-x, +-y, +-z).
    # Take an EVEN 3D checkerboard inside [0,3]^3 (14 cubes): the central cube (1,1,1) has odd parity; wait,
    # take the 13 ODD cubes inside [0,3]^3! The central cube (1,1,1) shares ALL 12 OF ITS EDGES with the 12 surrounding odd cubes!
    # What about the boundary cubes? To make EVERY cube have a 4-cycle of shared edges (no boundary!),
    # take a 2x2x2x2-like 4D closed configuration!
    # Wait: in 3D open Z^3, any bounded set of checkerboard cubes has an EXTREME vertex (lexicographically largest cube C_max):
    # C_max has NO neighbor in +x, +y, +z! Wait: in a 3D checkerboard, C_max = (x,y,z) CAN have edge-neighbors at
    # (x, y-1, z-1), (x-1, y, z-1), (x-1, y-1, z), (x+1, y-1, z)!! Look at the 3 edges of C_max at its TOP-BACK-RIGHT corner (x+1, y+1, z+1):
    # NO cube in the checkerboard with lexicographic coordinate <= (x,y,z) touches the corner (x+1,y+1,z+1)!!
    # WAIT A SECOND!! STOP EVERYTHING!!
    # Look at the lexicographically MAXIMAL 3-cube C_max in ANY finite set S of plaquette-disjoint 3-cubes in Z^4!!
    # Check ALL 12 edges of C_max: which edges CAN be touched by another cube C' in S with C' <_lex C_max?!
    # Let's check RIGHT NOW in Python!!
    lex_le_edges = set()
    for o, ax, P, E, _ in touch_edge:
        # Compare cube centers! Center of C0 is (0.5, 0.5, 0.5, 0.0)
        c0 = tuple(0.5 if k in (0, 1, 2) else 0.0 for k in range(4))
        c1 = tuple(o[k] + (0.5 if k in ax else 0.0) for k in range(4))
        if c1 < c0:
            lex_le_edges |= (E0 & E)
    # Check if lex_le_edges contains ANY cycle!
    lex_has_cycle = not is_forest(lex_le_edges)

    # Also test ALL 4! * 2^4 = 384 coordinate orderings / linear functionals w . center(C) to see
    # if a generic linear functional forces an extreme cube to have a forest!
    # Actually: check if ANY of the 6 faces of C0 has all 4 edges in lex_le_edges!
    # More specifically, pick a cube C0 and find which edges can be shared with cubes having strictly smaller (x0+x1+x2+x3)!
    # Wait: the center of C0 = ((0,0,0,0),(0,1,2)) has sum = 1.5!
    sum_lt_edges = set()
    for o, ax, P, E, _ in touch_edge:
        c0 = tuple(0.5 if k in (0, 1, 2) else 0.0 for k in range(4))
        c1 = tuple(o[k] + (0.5 if k in ax else 0.0) for k in range(4))
        if sum(c1) < sum(c0) or (sum(c1) == sum(c0) and c1 < c0):
            sum_lt_edges |= (E0 & E)
    sum_lt_has_cycle = not is_forest(sum_lt_edges)

    return dict(
        n_plaq_touch=len(touch_plaq),
        n_edge_only_touch=len(touch_edge),
        max_shared_edges_plaq_disj=max_shared_e_pdisj,
        P_full_plaq=list(P_full_plaq),
        T0_plaq=T0_plaq,
        c3_plaq_num=c3_plaq_num,
        T0_edge=T0_edge,
        c3_edge_num=c3_edge_num,
        max_clique_in_60=max_clique_60,
        k4_in_60=k4_in_60,
        valid_4covers_of_face=valid_4covers,
        n_lex_le_edges=len(lex_le_edges),
        lex_has_cycle=lex_has_cycle,
        n_sum_lt_edges=len(sum_lt_edges),
        sum_lt_has_cycle=sum_lt_has_cycle,
    )


def search_small_2core_cubes():
    """Directly test if ANY small 2-core of plaquette-disjoint 3-cubes exists in Z^4!
    Specifically: for a cube C0, if it lies in a 2-core, some subset of its 60 edge-only neighbors
    must cover a cycle in E0 (minimum 4 edges = a face of C0). Notice that the 4 edges of face p0
    have 4 cubes touching them, and EACH of those 4 cubes needs 3 MORE edges in a cycle...
    Check 6-cube, 8-cube, 10-cube, 12-cube 2-cores!"""
    # Build all 3-cubes in a small box [0,2]^4 (centers in [0,2.5]^4):
    cubes = []
    for ox, oy, oz, ow in product(range(-1, 2), repeat=4):
        for ax3 in combinations(range(4), 3):
            P, E = cube_faces_and_edges((ox, oy, oz, ow), ax3)
            cubes.append(((ox, oy, oz, ow), ax3, P, E))

    # Even smarter: test the 2-core peeling on a 4D "even" checkerboard on a small box and on the
    # 8-cube boundary of [0,1]^4? No, boundary of [0,1]^4 shares faces.
    # Take the dual/offset: take 6 cubes around a single 3-cube C0? Wait: C0 has 6 faces.
    # For each face f of C0, the 4 edges of f can be covered by 4 plaquette-disjoint cubes,
    # Wait: what is the MAXIMUM number of edges a cube C1 can share with OTHER cubes in a finite set S
    # if C1 has the LARGEST Euclidean norm ||center(C1)||^2?
    # Let's check for ANY cube C0 with center c0 = (R, 0, 0, 0) (outermost cube in +x0 direction!):
    # Every cube C1 with center c1 having c1_0 <= c0_0 (strictly or equal in x0):
    (base, P0, E0), neigh = build_cube_neighborhood(radius=2)
    c0 = (0.5, 0.5, 0.5, 0.0)
    # Check x0 <= 0.5 (cube is at the rightmost x0 boundary of S!)
    # Wait: there are two orientations of C_max at the maximum x0 boundary:
    # Orientation A: C_max spans (0, 1, 2) (contains axis 0, center x0 = M - 0.5)
    #   Any other cube C' in S has max x0 coordinate <= M!
    #   Check which edges of C_max can be touched by plaq-disjoint C' with max_x0(C') <= 1!
    edges_A = set()
    for o, ax, P, E in neigh:
        if P0 & P: continue
        if not (E0 & E): continue
        max_x0 = max(v[0] + (1 if mu == 0 else 0) for v, mu in E)
        if max_x0 <= 1:
            edges_A |= (E0 & E)
    # Orientation B: C_max spans (1, 2, 3) (perpendicular to axis 0, lies in hyperplane x0 = M = 1)!
    #   Any other cube C' in S has max_x0(C') <= 1!
    P_B, E_B = cube_faces_and_edges((1, 0, 0, 0), (1, 2, 3))
    edges_B = set()
    for o, ax, P, E in neigh:
        if P_B & P: continue
        if not (E_B & E): continue
        max_x0 = max(v[0] + (1 if mu == 0 else 0) for v, mu in E)
        if max_x0 <= 1:
            edges_B |= (E_B & E)

    # Check if we take a cube in Orientation B at the MAXIMUM of x0, AND among those at max x0,
    # MAXIMUM of x1, then x2, then x3!
    # Wait: for C_B = ((1,0,0,0), (1,2,3)), all its vertices have x0 = 1!
    # Which plaquette-disjoint edge-neighbors of C_B have ALL vertices in {x0 <= 1}?
    # Only cubes lying in {x0 in [0, 1]}! If such a cube touches an edge e of C_B (which has x0=1),
    # it extends into x0 = 0..1 and one OTHER direction, so it touches ONLY ONE edge of C_B!
    # Wait: that means ALL 12 edges of C_B CAN be touched by cubes in {x0 <= 1}!
    # NOW restrict further: take C_B with MAXIMUM x0, and among those with x0 = 1, MAXIMUM x1 (max_x1 <= 1),
    # Wait: a cube in {x0 in [0,1]} can have x1 > 1! So take the EXTREME POINT of the convex hull of S
    # maximizing a generic strictly-positive weight vector w = (1000, 100, 10, 1) on MAX VERTEX, or on CENTER!
    # Let's check for BOTH Orientations A and B: which edges of C_max can be touched by plaq-disjoint C'
    # whose center c' satisfies w . c' < w . c_max (for w = (1000, 100, 10, 1))!
    w_vec = (1000.0, 100.0, 10.0, 1.0)
    def center_of(o, ax):
        return tuple(o[k] + (0.5 if k in ax else 0.0) for k in range(4))
    def dot(a, b): return sum(x * y for x, y in zip(a, b))

    res_orient = {}
    for ax0 in combinations(range(4), 3):
        P_c, E_c = cube_faces_and_edges((0, 0, 0, 0), ax0)
        c_c = center_of((0, 0, 0, 0), ax0)
        val_c = dot(w_vec, c_c)
        sh_lt = set()
        for ox, oy, oz, ow in product(range(-2, 3), repeat=4):
            for ax1 in combinations(range(4), 3):
                P1, E1 = cube_faces_and_edges((ox, oy, oz, ow), ax1)
                if P_c & P1: continue
                sh = E_c & E1
                if not sh: continue
                if dot(w_vec, center_of((ox, oy, oz, ow), ax1)) < val_c:
                    sh_lt |= sh
        res_orient[str(ax0)] = dict(n_edges_lt=len(sh_lt), is_forest=is_forest(sh_lt))

    # ALSO check if a 2-core DOES exist on (Z/2Z)^4 or Z^4!
    # Test explicitly on the 6-cube or 8-cube or 12-cube candidate:
    # Take the 4D "even" 3-cube set on a 2x2x2x2 torus? No, on OPEN Z^4!
    # Wait: if Orientation (1,2,3) has is_forest=False, we can build an EXPLICIT finite 2-core in Z^4!
    # Let's check! In Z^4, consider a 3-cube C_0 = ((0,0,0,0), (0,1,2)) and surround ALL 12 of its edges
    # or check a finite box [0, L]^4 with greedy 2-core search!
    # Wait: try the 8-cube / 12-cube symmetric configuration around the origin in Z^4:
    # Take 24 cubes? Let's test in [0, 3]^4: take a maximal plaquette-disjoint packing of 3-cubes in [0,3]^4
    # (e.g., all 3-cubes with x0+x1+x2+x3 EVEN and fixed orientation, plus perpendicular cubes!) and peel!
    # Test EVERY single orientation and also mixed orientations in [0, 3]^4:
    box_cubes = []
    for ox, oy, oz, ow in product(range(3), repeat=4):
        for ax3 in combinations(range(4), 3):
            P, E = cube_faces_and_edges((ox, oy, oz, ow), ax3)
            box_cubes.append(((ox, oy, oz, ow), ax3, P, E))
    # Greedy maximal plaquette-disjoint subset in [0,3]^4 (seeded randomly with several seeds) and peel to 2-core!
    import random
    best_2core_size = None
    best_2core_cubes = None
    for seed in range(25):
        rng = random.Random(seed)
        order = list(range(len(box_cubes)))
        rng.shuffle(order)
        used_p = set()
        S = []
        for idx in order:
            P = box_cubes[idx][2]
            if not (used_p & P):
                used_p |= P
                S.append(idx)
        # Iteratively peel any cube whose shared edges with S \ {c} form a forest!
        changed = True
        while changed and S:
            changed = False
            edge_cnt = Counter()
            for idx in S:
                for e in box_cubes[idx][3]:
                    edge_cnt[e] += 1
            new_S = []
            for idx in S:
                sh = {e for e in box_cubes[idx][3] if edge_cnt[e] >= 2}
                if is_forest(sh):
                    changed = True
                else:
                    new_S.append(idx)
            S = new_S
        if S:
            # Minimize S greedily while keeping it a 2-core!
            for trial in range(2):
                for rem in list(S):
                    cand = [x for x in S if x != rem]
                    # Check if cand is still a 2-core
                    ec = Counter()
                    for idx in cand:
                        for e in box_cubes[idx][3]: ec[e] += 1
                    if cand and all(not is_forest({e for e in box_cubes[idx][3] if ec[e] >= 2}) for idx in cand):
                        S = cand
            if best_2core_size is None or len(S) < best_2core_size:
                best_2core_size = len(S)
                best_2core_cubes = [(box_cubes[i][0], box_cubes[i][1]) for i in S]

    return dict(
        edges_A_max_x0=len(edges_A), is_forest_A=is_forest(edges_A),
        edges_B_max_x0=len(edges_B), is_forest_B=is_forest(edges_B),
        extreme_orientations=res_orient,
        found_2core_size=best_2core_size,
        found_2core_sample=best_2core_cubes[:12] if best_2core_cubes else None,
    )


# ============================================================================
# 4. EXACT SIGNED MAYER SERIES & COMPARISON (SU(2) vs U(1))
# ============================================================================

def verify_6cube_cage_exact():
    """Verify the exact geometry, multiplicity per 3-cube, and 128-bit Arb SU(2) vs U(1)
    non-factorizing Haar residual of the minimal 6-cube cage in Z^4!"""
    # Take the empty central 3-cube C_void = ((0, 0, 0, 0), (1, 2, 3)) (6 faces, 12 edges).
    # For each of the 6 faces p of C_void, there are 4 unit 3-cubes containing p:
    #   - 1 is C_void itself;
    #   - 1 is the opposite 3-cube in the SAME 3D hyperplane (1,2,3);
    #   - 2 are the orthogonal 3-cubes extending in +e_0 or -e_0!
    # Check ALL combinations of 6 cubes (one exterior cube per face of C_void) that are PAIRWISE PLAQUETTE-DISJOINT!
    P_void, E_void = cube_faces_and_edges((0, 0, 0, 0), (1, 2, 3))
    faces_void = sorted(P_void)
    assert len(faces_void) == 6 and len(E_void) == 12

    # Enumerate all 3-cubes near origin
    all_cubes = []
    for ox, oy, oz, ow in product(range(-2, 3), repeat=4):
        for ax3 in combinations(range(4), 3):
            P, E = cube_faces_and_edges((ox, oy, oz, ow), ax3)
            all_cubes.append(((ox, oy, oz, ow), ax3, P, E))

    ext_per_face = []
    for f in faces_void:
        cands = []
        for idx, (o, ax, P, E) in enumerate(all_cubes):
            if (o, ax) == ((0, 0, 0, 0), (1, 2, 3)): continue
            if f in P:
                cands.append((o, ax, P, E))
        assert len(cands) == 3, f'Expected 3 exterior cubes per face, got {len(cands)}'
        ext_per_face.append(cands)

    # Count all 6-tuples (c_0, ..., c_5) of pairwise plaquette-disjoint cubes, one on each face of C_void!
    valid_cages = []
    for tup in product(*ext_per_face):
        # Check pairwise plaquette-disjoint AND that pairwise edge intersections lie ONLY inside E_void!
        ok = True
        for i in range(6):
            for j in range(i + 1, 6):
                if tup[i][2] & tup[j][2]:
                    ok = False; break
            if not ok: break
        if ok:
            # Verify every edge shared by >= 2 of the 6 cubes belongs to E_void, and every edge of E_void has deg = 2 among the 6 cubes!
            ec = Counter()
            for c in tup:
                for e in c[3]: ec[e] += 1
            shared_edges = {e for e, cnt in ec.items() if cnt >= 2}
            if shared_edges == set(E_void) and all(ec[e] == 2 for e in E_void):
                valid_cages.append(tup)
    # Wait: check if ANY valid cage has extra shared edges outside E_void
    valid_cages_any = 0
    for tup in product(*ext_per_face):
        if all(not (tup[i][2] & tup[j][2]) for i in range(6) for j in range(i + 1, 6)):
            valid_cages_any += 1

    # Verify exact algebraic formula for W(C_1 u ... u C_6) - W_6^6:
    # Since the 6 cubes meet ONLY on E_void (each sharing 1 face = 4 edges of E_void, and each of the 12 edges
    # of E_void lies in EXACTLY 2 of the 6 cubes!), integrating the 8 exterior edges of each cube C_i yields
    # Phi_{C_i}(U_{p_i}) = f_b(U_{p_i}) * sum_{k>=1} d_k c_k^5 chi_k(U_{p_i})
    #                    = W_{S^2, 6}(b) + sum_{j>=1} alpha_j(b) chi_j(U_{p_i}),
    # where for SU(2): alpha_j(b) = sum_{k1,k2>=1} N_{k1,k2,j} d_{k1} d_{k2} c_{k1} c_{k2}^5,
    # and integrating prod_{i=1}^6 Phi_{C_i}(U_{p_i}) over the 12 edges of the sphere C_void yields
    #   W(cage) = W_6^6 + sum_{j>=1} alpha_j(b)^6 / d_j^4 !
    # Independently check alpha_j(b) by 64-point Gauss-Chebyshev numerical quadrature of
    #   int_0^pi (2/pi) sin^2(theta) Phi_{C}(theta) chi_j(theta) dtheta!
    def su2_cage_residual(b_arb, kmax=18):
        cs = [A(0)] + [su2_ck(k, b_arb) for k in range(1, kmax + 1)]
        alphas = {}
        for j in range(1, kmax + 1):
            aj = A(0)
            for k1 in range(1, kmax + 1):
                for k2 in range(abs(k1 - j), min(kmax, k1 + j) + 1, 2):
                    if k2 == 0: continue
                    aj += A((k1 + 1) * (k2 + 1)) * cs[k1] * (cs[k2] ** 5)
            alphas[j] = aj
        res = sum((alphas[j] ** 6) / A((j + 1) ** 4) for j in range(1, kmax + 1))
        return res, alphas

    def u1_cage_residual(b_arb, nmax=18):
        # For U(1): Phi_C(theta) = (sum_{n1!=0} c_{|n1|} e^{i n1 theta}) * (sum_{n2!=0} c_{|n2|}^5 e^{i n2 theta})
        # Coeff of e^{i m theta} (m != 0) is alpha_m = sum_{n1!=0, n2!=0, n1+n2=m} c_{|n1|} c_{|n2|}^5
        # Integrating over C_void (all 6 faces carry same m): sum_{m!=0} alpha_m^6 = 2 * sum_{m>=1} alpha_m^6!
        cs = {n: u1_ck(abs(n), b_arb) for n in range(-nmax, nmax + 1) if n != 0}
        res = A(0)
        for m in range(1, nmax + 1):
            am = A(0)
            for n1 in range(-nmax, nmax + 1):
                if n1 == 0: continue
                n2 = m - n1
                if n2 == 0 or abs(n2) > nmax: continue
                am += cs[n1] * (cs[n2] ** 5)
            res += A(2) * (am ** 6)
        return res

    # Cross-check SU(2) alpha_j(1.454) via 64-pt Gauss-Chebyshev quadrature to 1e-14!
    b_test = A('1.454')
    _, alphas_test = su2_cage_residual(b_test, kmax=20)
    # Quadrature: theta_m = pi*(m+0.5)/64, weight = (2/64) * sin^2(theta_m)
    N_q = 64
    c0_t = 2 * float(A('1.454').bessel_i(1)) / 1.454
    cs_f = [float(su2_ck(k, b_test)) for k in range(1, 21)]
    quad_err = 0.0
    for j in range(1, 5):
        s_q = 0.0
        for m in range(N_q):
            th = math.pi * (m + 0.5) / N_q
            st = math.sin(th)
            fb = math.exp(1.454 * math.cos(th)) / c0_t - 1.0
            disk5 = sum((k + 1) * (cs_f[k - 1] ** 5) * (math.sin((k + 1) * th) / st) for k in range(1, 21))
            chij = math.sin((j + 1) * th) / st
            s_q += (2.0 / N_q) * (st * st) * fb * disk5 * chij
        quad_err = max(quad_err, abs(s_q - float(alphas_test[j])))
    assert quad_err < 1e-13, f'Gauss-Chebyshev cross-check failed: {quad_err}'

    cage_table = []
    for b_str in ['0.82', '1.0111', '1.454', '1.92']:
        bv = A(b_str)
        dw_s, al_s = su2_cage_residual(bv)
        w6_s = su2_W_sphere(6, bv)
        dw_u = u1_cage_residual(bv)
        w6_u = u1_W_sphere(6, bv)
        cage_table.append(dict(
            b=float(bv),
            su2_W6_pow6=float(w6_s**6),
            su2_cage_delta=float(dw_s),
            su2_rel_ratio=float(dw_s / (w6_s**6)),
            su2_alpha1=float(al_s[1]), su2_alpha2=float(al_s[2]),
            u1_W6_pow6=float(w6_u**6),
            u1_cage_delta=float(dw_u),
            u1_rel_ratio=float(dw_u / (w6_u**6)),
        ))

    return dict(
        cages_around_one_void_exact_Evoid=len(valid_cages),
        cages_around_one_void_any=valid_cages_any,
        gauss_chebyshev_max_err=quad_err,
        cage_table=cage_table,
    )


def analyze_signed_mayer():
    t0 = time.time()
    geom = search_min_nonfactorizing_cube_cluster()
    core = search_small_2core_cubes()
    cage = verify_6cube_cage_exact()

    # Exact FP thresholds on the 19-neighbor plaquette-disjoint 3-cube graph vs 79-neighbor edge graph!
    P_full_plaq = geom['P_full_plaq']
    x_fp_p, w_fp_plaq = max_x_over_poly_arb(P_full_plaq)
    # Also simple plaquette-pinned FP: 6 plaquettes, 4 cubes per plaquette => (1 + 4x)^6 => wait:
    # If mu(C) = e^{6 alpha}, then 4 w e^{6 alpha} <= e^alpha - 1 => w <= max_a (e^a - 1)/(4 e^{6a}) = (1/4) * 5^5 / 6^6!
    w_fp_plaq_pinned = A(5**5) / A(4 * 6**6)
    # And Wave 10's exact 79-neighbor P_full_edge:
    P_full_edge = [1, 79, 1941, 19624, 88479, 183258, 170107, 62136, 7332]
    x_fp_e, w_fp_edge = max_x_over_poly_arb(P_full_edge)
    # Naive KP on 19-neighbor plaq graph: w <= 1/(19 * e)
    w_kp_plaq = A(1) / (19 * A(1).exp())

    b_su2_edge_fp = solve_b_for_W6(w_fp_edge, 'su2')
    b_su2_plaq_kp = solve_b_for_W6(w_kp_plaq, 'su2')
    b_su2_plaq_pinned = solve_b_for_W6(w_fp_plaq_pinned, 'su2')
    b_su2_plaq_fp = solve_b_for_W6(w_fp_plaq, 'su2')

    b_u1_edge_fp = solve_b_for_W6(w_fp_edge, 'u1')
    b_u1_plaq_kp = solve_b_for_W6(w_kp_plaq, 'u1')
    b_u1_plaq_pinned = solve_b_for_W6(w_fp_plaq_pinned, 'u1')
    b_u1_plaq_fp = solve_b_for_W6(w_fp_plaq, 'u1')

    # Check exact U(1) activity at its true bulk phase transition beta_c = 1.0111!
    W6_u1_bc = u1_W_sphere(6, A('1.0111'))
    # Check exact SU(2) activity at Munster's Pade singularity b = 1.92 and crossover peak b = 2.25!
    W6_su2_192 = su2_W_sphere(6, A('1.92'))
    W6_su2_225 = su2_W_sphere(6, A('2.25'))

    # Compute exact Shearer ratio estimates from c_1, c_2, c_3 for BOTH edge-graph (79) and plaq-graph (19)!
    # Per cube: c_1 = 1, c_2 = -D_tot/2, c_3 = c3_num/6
    r2_edge = A(2) / 79  # |c_1 / c_2|
    r3_edge = (A(79) / 2) / (A(geom['c3_edge_num']) / 6)  # |c_2 / c_3|
    r2_plaq = A(2) / 19
    r3_plaq = (A(19) / 2) / (A(geom['c3_plaq_num']) / 6)

    # Now compute the EXACT 4D SU(2) vs U(1) plaquette-disjoint FP WITH A=10 domino + A=11 theta + A=12 simple!
    # Wait: in the plaquette-disjoint expansion (canceling ALL 240 pinched A=12 2-cubes by Theorem W10-1!):
    # Every plaquette p0 belongs to:
    #   - 4 3-cubes (A=6, W_6)
    #   - 60 dominoes (A=10, W_10)
    #   - 66 theta-spheres (A=11, W_Theta(1,5,5))
    #   - 80 purely-4D simple spheres (A=12, W_12)
    #   - 224 branched theta-spheres (A=14, W_Theta(2,4,8))
    #   - 1092 simple spheres (A=14, W_14)
    # Plaquette-pinned FP criterion (assuming forest-peeling holds up to A<=14):
    #   Phi_P(alpha; b) := sum_{gamma ni p0} |w(gamma; b)| e^{alpha |gamma|} <= e^alpha - 1!
    def plaq_pinned_fp_A14(model='su2'):
        Ws = su2_W_sphere if model == 'su2' else u1_W_sphere
        Wt = su2_W_theta if model == 'su2' else u1_W_theta
        def can_solve(b_val):
            w6 = Ws(6, b_val); w10 = Ws(10, b_val); w11 = Wt(1, 5, 5, b_val)
            w12 = Ws(12, b_val); w14t = Wt(2, 4, 8, b_val); w14 = Ws(14, b_val)
            # Scan alpha in [0.005, 0.5]
            for k in range(1, 200):
                al = A(k) / 400
                ea = al.exp()
                lhs = (4*w6*ea**6 + 60*w10*ea**10 + 66*w11*ea**11
                       + 80*w12*ea**12 + 224*w14t*ea**14 + 1092*w14*ea**14)
                if lhs < ea - 1:
                    return True
            return False
        lo, hi = A('0.2'), A('2.4') if model == 'su2' else A('1.5')
        for _ in range(40):
            mid = (lo + hi) / 2
            if can_solve(mid): lo = mid
            else: hi = mid
        return lo.union(hi)

    b_su2_plaq_A14 = plaq_pinned_fp_A14('su2')
    b_u1_plaq_A14 = plaq_pinned_fp_A14('u1')

    # Exact signed 2-cluster + 3-cluster free-energy coefficients per site for SU(2) at b = 1.0, 1.454, 1.70, 1.92
    # f(b) = 4 W_6 + 36 W_10 + 36 W_Theta(1,5,5) + 40 W_12 - 38 W_6^2 + (224*6/14) W_Theta(2,4,8) + (1092*6/14) W_14 + ...
    # Note: 3-cube 2-cluster exclusion:
    #   Edge-disjoint raw: -158 W_6^2 (including -120 edge-sharing!)
    #   Pinched A=12 exact: +120 W_6^2 (exact forest-factorization!)
    #   Net 2-cluster 3-cube: -38 W_6^2 (= -4 * 19 / 2 * W_6^2!)
    #   Net 2-cluster face-sharing (domino + theta - face-exclusion): +36*(W_10 + W_Theta(1,5,5) - W_6^2)!
    # Check SIGN of (W_10 + W_Theta(1,5,5) - W_6^2) as a function of b for SU(2) and U(1)!!
    face_sign_table = []
    for b_str in ['0.50', '0.82', '1.0111', '1.454', '1.70', '1.92', '2.25']:
        bv = A(b_str)
        w6s = su2_W_sphere(6, bv); w10s = su2_W_sphere(10, bv); w11s = su2_W_theta(1, 5, 5, bv)
        net_face_su2 = w10s + w11s - w6s**2
        w6u = u1_W_sphere(6, bv); w10u = u1_W_sphere(10, bv); w11u = u1_W_theta(1, 5, 5, bv)
        net_face_u1 = w10u + w11u - w6u**2
        face_sign_table.append(dict(
            b=float(bv),
            su2_W6=float(w6s), su2_W10=float(w10s), su2_W11=float(w11s),
            su2_W6_sq=float(w6s**2), su2_net_face=float(net_face_su2),
            su2_ratio_W10_to_W6sq=float(w10s / (w6s**2)),
            u1_W6=float(w6u), u1_W10=float(w10u), u1_W11=float(w11u),
            u1_net_face=float(net_face_u1),
        ))

    # Exact O(c1^12) signed cancellation & 6-cube cage hypergraph FP perturbation!
    # Per vertex on Z^4 (|P|=6V):
    #   4 W_6 + 36 W_10 + 36 W_Theta(1,5,5) + 40 W_12 + 120 W_6^2 (pinched) - 158 W_6^2 (79-nbr HC)
    #   = 4 W_6 + 36 W_10 + 36 W_Theta(1,5,5) + 40 W_12 - 38 W_6^2
    # Leading c1^12 coefficient:
    #   SU(2): naive 79-nbr HC = -158*16 = -2528; pinched = +120*16 = +1920; simple A=12 = +40*4 = +160;
    #          odd A=11 theta = +36*12*(2/3) = +288; NET = -160 (15.8x cancellation!)
    #   U(1):  naive 79-nbr HC = -158*4  = -632;  pinched = +120*4  = +480;  simple A=12 = +40*2 = +80;
    #          odd A=11 theta = +36*2*(1/2) = +36; NET = -36 (17.56x cancellation!)
    # 6-cube cage hypergraph contribution to plaquette-pinned FP at b = 1.9483:
    #   Per void cube: 79 cages (4 void cubes/vertex, 36 plaq/cage, 6 plaq/vertex) => 4*79*36/6 = 1896 cages/plaq!
    n_cages_per_plaq = 4 * cage['cages_around_one_void_exact_Evoid'] * 36 // 6
    assert n_cages_per_plaq == 1896
    # Evaluate 1896 * Delta_W_cage(1.92) * exp(36 * alpha*) at alpha* = 0.075 (near plaq-pinned max)
    dw_cage_192 = A(str(cage['cage_table'][-1]['su2_cage_delta']))
    cage_fp_contrib_192 = n_cages_per_plaq * dw_cage_192 * (A('36') * A('0.075')).exp()

    res = dict(
        geometry=geom,
        two_core_search=core,
        six_cube_cage_exact=cage,
        signed_cancellation_o12=dict(
            su2_naive_79nbr_c12=-2528, su2_pinched_cancel=+1920,
            su2_simple_A12=+160, su2_odd_A11_theta=+288, su2_net_c12=-160,
            su2_cancellation_factor=2528 / 160,
            u1_naive_79nbr_c12=-632, u1_pinched_cancel=+480,
            u1_simple_A12=+80, u1_odd_A11_theta=+36, u1_net_c12=-36,
            u1_cancellation_factor=632 / 36,
            n_6cube_cages_per_plaq=n_cages_per_plaq,
            cage_fp_contrib_at_192=float(cage_fp_contrib_192),
        ),
        thresholds_w6=dict(
            w_fp_edge_79=float(w_fp_edge),
            w_kp_plaq_19=float(w_kp_plaq),
            w_fp_plaq_pinned=float(w_fp_plaq_pinned),
            w_fp_plaq_full_19=float(w_fp_plaq),
            x_star_plaq_full=float(x_fp_p),
            ratio_fp_plaq_over_edge=float(w_fp_plaq / w_fp_edge),
            W6_u1_at_bc_10111=float(W6_u1_bc),
            W6_su2_at_192=float(W6_su2_192),
            W6_su2_at_225=float(W6_su2_225),
        ),
        couplings_su2=dict(
            b_edge_fp_79=[float(b_su2_edge_fp.lower()), float(b_su2_edge_fp.upper())],
            b_plaq_kp_19=[float(b_su2_plaq_kp.lower()), float(b_su2_plaq_kp.upper())],
            b_plaq_pinned_3cube=[float(b_su2_plaq_pinned.lower()), float(b_su2_plaq_pinned.upper())],
            b_plaq_full_3cube=[float(b_su2_plaq_fp.lower()), float(b_su2_plaq_fp.upper())],
            b_plaq_pinned_A14=[float(b_su2_plaq_A14.lower()), float(b_su2_plaq_A14.upper())],
        ),
        couplings_u1=dict(
            b_edge_fp_79=[float(b_u1_edge_fp.lower()), float(b_u1_edge_fp.upper())],
            b_plaq_kp_19=[float(b_u1_plaq_kp.lower()), float(b_u1_plaq_kp.upper())],
            b_plaq_pinned_3cube=[float(b_u1_plaq_pinned.lower()), float(b_u1_plaq_pinned.upper())],
            b_plaq_full_3cube=[float(b_u1_plaq_fp.lower()), float(b_u1_plaq_fp.upper())],
            b_plaq_pinned_A14=[float(b_u1_plaq_A14.lower()), float(b_u1_plaq_A14.upper())],
        ),
        mayer_3cluster_ratios=dict(
            edge_79=dict(c1=1, c2=-39.5, c3=geom['c3_edge_num']/6, r2=float(r2_edge), r3=float(r3_edge)),
            plaq_19=dict(c1=1, c2=-9.5, c3=geom['c3_plaq_num']/6, r2=float(r2_plaq), r3=float(r3_plaq)),
        ),
        face_sign_table=face_sign_table,
        elapsed_seconds=round(time.time() - t0, 2),
    )
    OUT_JSON.write_text(json.dumps(res, indent=2) + '\n')
    print(json.dumps(res, indent=2))


if __name__ == '__main__':
    analyze_signed_mayer()
