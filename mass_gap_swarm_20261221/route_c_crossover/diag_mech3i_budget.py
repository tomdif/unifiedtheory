"""Fast exploratory diagnostic for MECHANISM_HUNT3I on 6^3 and 5^3 at b_W = 1.020."""
import math
from itertools import combinations, product
from flint import arb, ctx

ctx.prec = 160


def bessel_u(b):
    b_a = arb(b)
    return float(b_a.bessel_i(2) / b_a.bessel_i(1))


def bessel_ck(k, b):
    b_a = arb(b)
    return float(b_a.bessel_i(k + 1) / b_a.bessel_i(1))


def check_6cube_seams(b=1.02):
    """Count exact disjoint plaquette pairs/triples on antipodal reflection planes of 6^3."""
    L = 6
    def edge(x, d):
        return (tuple(z % L for z in x), d)
    def add(x, d):
        return tuple((z + (j == d)) % L for j, z in enumerate(x))

    plaqs = []
    # Map each plaquette to its 4 edges and its (axis, coord) layer memberships
    layer_plaqs = {}  # (d, c) -> list of plaq indices
    for x in product(range(L), repeat=3):
        for i, j in combinations(range(3), 2):
            p = frozenset((edge(x, i), edge(x, j), edge(add(x, i), j), edge(add(x, j), i)))
            idx = len(plaqs)
            plaqs.append(p)
            layer_plaqs.setdefault((i, x[i]), []).append(idx)
            layer_plaqs.setdefault((j, x[j]), []).append(idx)

    # On 6^3, a single reflection plane across x_d = c + 1/2 cuts BOTH layer (d, c) and (d, (c+3)%6)
    planes = []
    for d in range(3):
        for c in range(3):
            P = sorted(set(layer_plaqs[(d, c)] + layer_plaqs[(d, c + 3)]))
            planes.append(((d, c), P))
    print(f"6^3: total plaqs = {len(plaqs)}, plaqs per antipodal reflection plane = {len(planes[0][1])}")

    # Single-layer pairs (like Wave 108)
    single_pairs = set()
    for plist in layer_plaqs.values():
        for a, b_idx in combinations(plist, 2):
            if not (plaqs[a] & plaqs[b_idx]):
                single_pairs.add((min(a, b_idx), max(a, b_idx)))
    # Check distinct edge unions
    edge_unions_single = {plaqs[a] | plaqs[b_idx] for a, b_idx in single_pairs}
    print(f"Single-layer disjoint pairs: {len(single_pairs)}, distinct edge unions: {len(edge_unions_single)}")

    # Antipodal-plane pairs (both cut layers of ONE reflection!)
    anti_pairs = set()
    for _, plist in planes:
        for a, b_idx in combinations(plist, 2):
            if not (plaqs[a] & plaqs[b_idx]):
                anti_pairs.add((min(a, b_idx), max(a, b_idx)))
    edge_unions_anti = {plaqs[a] | plaqs[b_idx] for a, b_idx in anti_pairs}
    print(f"Antipodal-plane disjoint pairs: {len(anti_pairs)}, distinct edge unions: {len(edge_unions_anti)}")

    # Count vertex-disjoint triples on antipodal planes (sampled or exact? 144 choose 3 = 487,344 -> fast!)
    # Check vertex-disjointness for guaranteed unique spin-network decomposition!
    p_verts = []
    for x in product(range(L), repeat=3):
        for i, j in combinations(range(3), 2):
            vs = frozenset((x, add(x, i), add(x, j), add(add(x, i), j)))
            p_verts.append(vs)

    # Exact vertex-disjoint pairs & triples on antipodal planes
    # Precompute non-overlapping adjacency
    vdisj = [set() for _ in range(len(plaqs))]
    for i in range(len(plaqs)):
        for j in range(i + 1, len(plaqs)):
            if not (p_verts[i] & p_verts[j]):
                vdisj[i].add(j)

    anti_vtriples = set()
    for _, plist in planes:
        pset = set(plist)
        for idx_a, a in enumerate(plist):
            cand_b = [x for x in plist[idx_a + 1:] if x in vdisj[a]]
            for idx_b, b_i in enumerate(cand_b):
                for c_i in cand_b[idx_b + 1:]:
                    if c_i in vdisj[b_i]:
                        anti_vtriples.add((a, b_i, c_i))
    print(f"Antipodal-plane vertex-disjoint triples: {len(anti_vtriples)}")

    # Also on a SINGLE antipodal plane (144 plaquettes), how big is the vertex-disjoint independent-set polynomial?
    # Partition 144 plaquettes into 36 disjoint 2x2-like groups or just compute exact r=1,2,3,4 on 1 plane + all 9 planes!
    # Wait: even simpler! On ONE plane (d=2, c=0 -> layers z=0 and z=3), take ONLY the xz-plaquettes at even x (3*6 = 18 on z=0, 18 on z=3 = 36 pairwise VERTEX-DISJOINT plaquettes!!):
    # Wait: 36 vertex-disjoint plaquettes on ONE plane gives (1 + 4 u^6)^36 = 1.0313 (small compared to all 9 planes!)
    u = bessel_u(b)
    w1 = 4 * (u ** 6)
    z2_single = 1 + len(plaqs) * w1 + len(single_pairs) * (w1 ** 2)
    z2_anti2 = 1 + len(plaqs) * w1 + len(anti_pairs) * (w1 ** 2)
    z2_anti3 = z2_anti2 + len(anti_vtriples) * (w1 ** 3)
    print(f"b={b}, u={u:.8f}, 4u^6={w1:.8f}")
    print(f"  Z2_lb (Wave 108 single-layer pairs) = {z2_single:.6f}")
    print(f"  Z2_lb (antipodal-plane pairs)       = {z2_anti2:.6f}")
    print(f"  Z2_lb (antipodal pairs + vtriples)  = {z2_anti3:.6f}")
    # Compare against ideal independent sea exp(648 * 4 u^6)
    print(f"  Ideal indep sea exp(648 * 4u^6)     = {math.exp(len(plaqs) * w1):.6f}")
    # Also check how big 648 u^4 * 0.030854909 / z2 is
    cov_196 = 0.030854909
    p4_num = len(plaqs) * (u ** 4) * cov_196
    print(f"  P4 numerator (648 u^4 * 0.030855)   = {p4_num:.6f}")
    print(f"  P4 / Z2_anti3                       = {p4_num / z2_anti3:.6f}")
    print(f"  Remaining budget vs 0.092195        = {0.092195 - p4_num / z2_anti3:.6f}")


def check_loop_counts_6cube(b=1.02):
    """Exact counts of length 4, 6, 8 simple loops (incl. wrapping) on 6^3 and true/bounded contributions."""
    u = bessel_u(b)
    c2 = bessel_ck(2, b)
    c3 = bessel_ck(3, b)
    print(f"\nb={b}: u={u:.6f}, c2={c2:.6f}, c3={c3:.6f}, u^4={u**4:.6e}, c2^4={c2**4:.6e}")
    # Length 4 on 6^3: 648 elementary squares
    # Length 6 on 6^3:
    #   Contractible: 3*216*2 = 1296 flat 2x1 rectangles? Let's check by exact DFS from origin (0,0,0) with first step +x!
    L = 6
    dirs = [(1,0,0), (-1,0,0), (0,1,0), (0,-1,0), (0,0,1), (0,0,-1)]
    def step(v, d):
        return ((v[0]+d[0])%L, (v[1]+d[1])%L, (v[2]+d[2])%L)

    # Enumerate all simple cycles starting at (0,0,0) with first step +x of length <= 8
    counts = {4: 0, 6: 0, 8: 0}
    wrap_counts = {4: 0, 6: 0, 8: 0}
    l6_types = {}

    def dfs(path, raw_pos, max_len):
        cur = path[-1]
        cur_len = len(path) - 1
        for d in dirs:
            nxt = step(cur, d)
            nraw = (raw_pos[0]+d[0], raw_pos[1]+d[1], raw_pos[2]+d[2])
            if nxt == (0,0,0) and cur_len >= 3:
                L_cyc = cur_len + 1
                if L_cyc in counts:
                    counts[L_cyc] += 1
                    is_wrap = (nraw != (0,0,0))
                    if is_wrap:
                        wrap_counts[L_cyc] += 1
                    if L_cyc == 6:
                        # Classify length-6 loop by bounding box (or wrap)
                        if is_wrap:
                            key = "wrap_6"
                        else:
                            # raw vertices
                            rverts = [(0,0,0)]
                            # reconstruct from path steps? simpler: check span of visited mod 6
                            # Use raw_pos by passing raw_path
                            key = "contractible"
                        l6_types[key] = l6_types.get(key, 0) + 1
            elif cur_len + 1 < max_len and nxt not in path:
                dfs(path + [nxt], nraw, max_len)

    dfs([(0,0,0), (1,0,0)], (1,0,0), 8)
    # Convert rooted oriented (+x) counts to unoriented loops on 6^3:
    # Total oriented edges on 6^3 = 6 * 216 = 1296. Each unoriented loop of length n has 2n oriented edges.
    # By symmetry all 6 orientations at all 216 vertices are identical!
    print("Exact simple cycles on 6^3:")
    for n in [4, 6, 8]:
        unoriented = counts[n] * 6 * 216 // (2 * n)
        unoriented_wrap = wrap_counts[n] * 6 * 216 // (2 * n)
        print(f"  n={n}: rooted(+x)={counts[n]} (wrap={wrap_counts[n]}) => unoriented={unoriented} (wrap={unoriented_wrap}), N*u^n={unoriented*(u**n):.6f}")

    # Classify the 22 contractible + 1 wrap length-6 cycles rooted at +x by max non-cofacial subset size!
    # Also compute exact 4-plaquette higher-spin j=2 (648 * c2^4 * 9?)
    print(f"Higher-spin j=2 single squares (648 * c2^4 * [raw 9 vs 1]): raw 9*648*c2^4 = {9*648*(c2**4):.6f}, 648*c2^4 = {648*(c2**4):.6f}")
    # Check 2-square edge-sharing (2x1 with shared rung -> k_rung=2, 6 bdy edges k=1): 1296 + 2592 = 3888 pairs!
    # Weight: c2 * u^6!
    print(f"Edge-sharing 2-square (k_rung=2, 6 bdy k=1): ~3888 * c2 * u^6 = {3888*c2*(u**6):.6f} (with #195 factor ~0.25: {3888*c2*(u**6)*0.25:.6f})")

    # Check exact 3-state greedy non-cofacial rate vs #195 at b=1.02
    print("\n--- Compare long-loop rates at b=1.02 ---")
    w_195 = 0.19547
    h_195 = 4.89933
    print(f"#195 on 6^3: w={w_195:.5f}, h={h_195:.5f}, rate={w_195*h_195:.5f}")
    # Greedy 3-state non-cofacial NBW transition matrix:
    # State 0: just selected edge e_t in I (weight q)
    # State 1: skipped edge e_t after 90-deg turn from selected edge (weight 1)
    # State 2: skipped edge e_t after U-turn? No, NBW has NO U-turn!
    # WAIT A SECOND!! CHECK THAT!!
    # In a NONBACKTRACKING walk, there are NO U-turns!!
    # Let's check cofaciality along a NBW!
    # Suppose e_t is selected (say +x from (0,0,0) to (1,0,0)).
    # Next step e_{t+1}:
    #   - 1 straight step (+x): does (+x at (1,0,0)) share a plaquette with (+x at (0,0,0))? NO! Collinear edges NEVER share a plaquette!
    #   - 4 bent steps (+y, -y, +z, -z at (1,0,0)): YES, each shares 1 plaquette with e_t!
    # Suppose e_{t+1} is a bent step (say +y from (1,0,0) to (1,1,0)), so we SKIP e_{t+1} (state 1).
    # Now from state 1 (after e_t=+x, e_{t+1}=+y), what are the 5 NBW choices for e_{t+2} from (1,1,0)?
    #   - +y (straight): edge (1,1,0)->(1,2,0). Does it share a plaquette with e_t=(0,0,0)->(1,0,0)? NO!
    #   - +x: edge (1,1,0)->(2,1,0). Does it share a plaquette with e_t=(0,0,0)->(1,0,0)? NO! (distance >1)
    #   - -x: edge (1,1,0)->(0,1,0)!! YES!! Parallel opposite edge of the (x,y) plaquette with e_t!!
    #   - +z, -z: edges (1,1,0)->(1,1,+-1). Do they share a plaquette with e_t? NO!
    # SO FROM STATE 1: 4 of the 5 NBW steps are NON-COFACIAL with e_t (can be SELECTED -> state 0 with weight q!),
    # and ONLY 1 step (-x, closing 3 sides of a square) is cofacial with e_t -> goes to state 2 (weight 1)!
    # From state 2 (e_t=+x, e_{t+1}=+y, e_{t+2}=-x at (0,1,0)):
    #   - -y returns to (0,0,0) and shares the plaquette with e_t (closing the square!) -> 1 step stays cofacial!
    #   - +y, -x, +z, -z (4 steps): NONE share a plaquette with e_t!
    # Let's compute exact Perron eigenvalue of M(q) = [[q, 4, 0], [4q, 0, 1], [4q, 0, 1]]!
    # Wait: state 1 and state 2 have IDENTICAL outgoing transitions in local-3-step memory!
    # M_2x2(q) = [[q, 4], [4q, 1]]!!
    for label, q in [("worst |A|=|B|=4 (0.5672)", 0.56717),
                     ("avg |A|=|B|=3 (0.4934)", 0.4934),
                     ("avg |A|=|B|=2.5 (0.4484)", 0.4484),
                     ("ortho |A|=|B|=2.5 (0.3782)", 0.3782)]:
        # eigenvalues of [[q, 4], [4q, 1]]: lam^2 - (q+1)lam + q - 16q = 0 -> lam^2 - (q+1)lam - 15q = 0
        lam = 0.5 * ((q + 1) + math.sqrt((q + 1)**2 + 60 * q))
        print(f"  2-state local greedy ({label}): lam={lam:.5f}, u*lam={u*lam:.5f}")


if __name__ == "__main__":
    check_6cube_seams(1.02)
    check_loop_counts_6cube(1.02)
