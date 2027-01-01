"""Four-party SLOCC conversion separated by the Euclidean spectral point.

Place A,B,C,D cyclically on a unit square. Let H, V, D be products of
two dimension-q Bell wires: horizontal, vertical, and diagonal matchings.
The source H ⊕ V has two orthogonal blocks at EVERY party (a coherent
shared flag). The target is D. All claims about rates use asymptotic
tensor restriction over C. Inputs can be unnormalized.

Theorem 1.1 in the OpenAI Euclidean prices preprint gives normalized
log2 wire prices equal to Euclidean length divided by the square's mean
width 2. Multiplicativity and additivity give F(H ⊕ V) = 2q and
F(D) = q**sqrt(2). The proof needs no values of F on unknown tensors.

For the noncrossing quantum spectral points, the log_q value on each
matching is its number of crossed wires averaged against a distribution
of compatible cuts. A four-party compatible family contains at most one
balanced cut. On each such family, the SAME side matching has at least
the target's price for every cut in the family. The code verifies this
pointwise certificate, hence all real probability weights at once.

An extra check at q=8 distinguishes this result from a claim about
arbitrary crossing entropy functionals. Details are in the function
check_crossing_lower_entropy. Only stdlib is needed. Run with python3.

The optimization over all Euclidean placements is proved in
EUCLIDEAN_MATCHING_CONVERSION.md. The companion sampling below computes
three-dimensional widths directly from projected ranges.

Primary sources:
https://github.com/openai/math/blob/main/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf
https://arxiv.org/abs/2611.34664
https://arxiv.org/abs/2604.18283
"""

from fractions import Fraction
from itertools import combinations, product
from math import comb, cos, cosh, dist, log, log2, pi, sin, sqrt


PARTIES = "ABCD"
HORIZONTAL = ("AB", "CD")
VERTICAL = ("AD", "BC")
DIAGONAL = ("AC", "BD")
SINGLETONS = tuple(PARTIES)
BALANCED = ("AB", "AC", "AD")  # one representative per complementary pair
CUTS = SINGLETONS + BALANCED


def matching_support(matching, q, offset=0):
    """Nonzero coordinates (all with amplitude one) of two Bell wires."""
    for labels in product(range(offset, offset + q), repeat=2):
        coord = dict.fromkeys(PARTIES)
        for edge, label in zip(matching, labels):
            for party in edge:
                coord[party] = label
        yield tuple(coord[p] for p in PARTIES)


def flattening_rank(support, cut):
    """Build the actual flattening, then eliminate sparse rows exactly over Q."""
    rows = {}
    for coord in support:
        left = tuple(x for p, x in zip(PARTIES, coord) if p in cut)
        right = tuple(x for p, x in zip(PARTIES, coord) if p not in cut)
        row = rows.setdefault(left, {})
        row[right] = row.get(right, Fraction(0)) + 1

    basis = {}
    for row in rows.values():
        while row:
            pivot = min(row)
            value = row[pivot]
            if pivot not in basis:
                basis[pivot] = {k: a / value for k, a in row.items()}
                break
            for k, a in basis[pivot].items():
                updated = row.get(k, 0) - value * a
                if updated:
                    row[k] = updated
                else:
                    row.pop(k, None)
    return len(basis)


def crossed_wires(matching, cut):
    return sum((a in cut) != (b in cut) for a, b in matching)


def check_plain_graphs():
    """Four side qubit pairs versus two copies of the two diagonal pairs."""
    cycle, demand = HORIZONTAL + VERTICAL, DIAGONAL * 2
    assert all(crossed_wires(cycle, c) == crossed_wires(demand, c) == 2
               for c in SINGLETONS)
    assert (crossed_wires(cycle, "AB"), crossed_wires(demand, "AB")) == (2, 4)

    # On every GHZ subset the cut integral recovers the square spectral price.
    positions = ((0, 0), (1, 0), (1, 1), (0, 1))
    weights = {c: (1-1/sqrt(2))/2 for c in SINGLETONS}
    weights.update({"AB": (sqrt(2)-1)/2, "AD": (sqrt(2)-1)/2, "AC": 0.})
    assert abs(sum(weights.values())-1) < 1e-14
    for size in range(1, 5):
        for indices in combinations(range(4), size):
            labels = {PARTIES[i] for i in indices}
            cut_price = sum(weight for cut, weight in weights.items()
                            if labels.intersection(cut) and labels.difference(cut))
            perimeter = sum(dist(positions[i], positions[j])
                            for i, j in zip(indices, indices[1:] + indices[:1]))
            assert abs(cut_price-perimeter/4) < 1e-14


def compatible(cut1, cut2):
    a, b, parties = set(cut1), set(cut2), set(PARTIES)
    return any(not cell for cell in (a & b, a - b, b - a, parties - (a | b)))


def certify_laminar_families():
    """Enumerate all cut families and certify the whole weight simplex of each."""
    count = 0
    for size in range(1, len(CUTS) + 1):
        for family in combinations(CUTS, size):
            if all(compatible(a, b) for a, b in combinations(family, 2)):
                assert any(
                    all(crossed_wires(side, cut) >= crossed_wires(DIAGONAL, cut)
                        for cut in family)
                    for side in (HORIZONTAL, VERTICAL)
                ), family
                count += 1
    assert count == 63
    return count


def check_conversion(q):
    source = list(matching_support(HORIZONTAL, q)) + list(matching_support(VERTICAL, q, q))
    target = list(matching_support(DIAGONAL, q))
    print(f"wire dimension {q}, source/target local dimensions {2*q}/{q}")
    for cut in CUTS:
        actual = (flattening_rank(source, cut), flattening_rank(target, cut))
        expected = (sum(q**crossed_wires(side, cut) for side in (HORIZONTAL, VERTICAL)),
                    q**crossed_wires(DIAGONAL, cut))
        assert actual == expected and actual[0] >= actual[1], (cut, actual, expected)
        print(f"  {cut:>2} | complement: {actual[0]:3} >= {actual[1]}")
    bound = log2(2*q) / (sqrt(2)*log2(q))
    print(f"  Euclidean values {2*q} < {q**sqrt(2):.9f}, asymptotic rate <= {bound:.9f}")


def certify_threshold():
    """Within this family q=6 is the least wire dimension with a strict gap."""
    # 7/5 < sqrt(2) < 10/7. Thus 5^(sqrt(2)-1) < 2 < 6^(sqrt(2)-1).
    assert 7**2 < 2 * 5**2 and 2 * 7**2 < 10**2
    assert 5**3 < 2**7 and 6**2 > 2**5
    # At q=8 the rate is 4/(3 sqrt(2)), strictly less than one.
    assert 4**2 < 3**2 * 2


def check_achievable_protocol():
    """Obtain 1/2 + 1/(2 log2(q)) diagonal matchings per source in the limit.

    In n=4k copies, project the correlated branch flags onto strings of
    weight n/2. Local permutations controlled by the flags put every
    surviving payload into the same order. The flags factor out as a
    four-party GHZ of dimension binom(n,n/2). The remaining square has
    n/2 dimension-q Bell wires on each side. Routing k copies of each
    path below supplies n/2 matchings. Each factor q^2 in the GHZ
    dimension supplies a further matching by splitting the common
    label into two q-valued labels and erasing the unneeded endpoints.
    Since 2^n/(n+1) <= binom(n,n/2) <= 2^n, this yields the stated rate.
    """
    paths = ("ABC", "ADC", "BAD", "BCD")
    edges = [frozenset(edge) for path in paths for edge in zip(path, path[1:])]
    assert all(edges.count(frozenset(edge)) == 2 for edge in HORIZONTAL + VERTICAL)
    assert [path[0] + path[-1] for path in paths] == ["AC", "AC", "BD", "BD"]
    for n in (4, 8, 16, 64):
        assert 2**n <= (n+1)*comb(n, n//2) and comb(n, n//2) <= 2**n


def check_crossing_lower_entropy():
    """Certify a one-copy crossing lower entropy obstruction for q=8.

    Give equal weight to AB|CD and AD|BC. A normalized local image
    psi=a+b has a rank-one horizontal branch and a rank-one vertical
    branch on their respective cuts. Either cut has total rank <=65.
    Write A=||a||, B=||b||.

    If both norms <=2, 1=|<psi,a+b>| implies overlap >=1/4 with at
    least one normalized branch. One cut has a Schmidt probability
    >=1/16, so its entropy is <=h(1/16)+(15/16)log2(64).

    If B>2, the vertical branch divided by B has horizontal-cut Schmidt
    coefficients u_i v_j, products of two normalized Schmidt lists of
    length <=8. Since -a approximates b to norm 1 with rank <=1 on that
    cut, 1-u_1^2 v_1^2 <=1/B^2. Keeping i=1 or j=1 leaves squared error
    B^2(1-u_1^2)(1-v_1^2) <=1/B^2. Adding a back gives a rank <=16
    approximation to psi with squared error <1/4. At least 3/4 of the
    Schmidt mass lies in the top 16, so entropy is <=h(1/4)
    +(3/4)log2(16)+(1/4)log2(49). A>2 is symmetric.

    In both cases the other cut has entropy <=log2(65). Exponentiating
    the two entropy comparisons gives the exact integer checks below.
    The target has 6 bits on both cuts. This one-copy calculation alone
    gives no asymptotic rate for the generally supermultiplicative lower
    quantum functional.
    """
    assert 65**16 * 16**16 * 64**15 < 64**32 * 15**15
    assert 65**4 * 4**4 * 16**3 * 49 < 64**8 * 3**3


def check_placements():
    """Compare the all-placement bound with independently integrated widths."""
    count = 20000
    directions = []
    for j in range(count):
        z = 1-2*(j+.5)/count
        r = sqrt(1-z*z)
        angle = pi*(3-sqrt(5))*j
        directions.append((r*cos(angle), r*sin(angle), z))
    cases = (
        ((1, 0, 0), (0, 1, 0), (0, 0, 0)),  # square, expressed via half-diagonals
        ((1, 0, 0), (.6, .8, 0), (0, 0, 0)),
        ((1, 0, 0), (.6, .8, 0), (.3, -.1, .7)),
        ((.4, .7, -.2), (-.6, .1, .8), (.8, .5, -.6)),
    )
    for index, (u, v, offset) in enumerate(cases):
        pts = [tuple(s*w[i]+t*offset[i]/2 for i in range(3))
               for w, s, t in ((u, 1, 1), (v, 1, -1), (u, -1, 1), (v, -1, -1))]
        A, B, C, D = pts
        h, v_cost, d = dist(A, B)+dist(C, D), dist(A, D)+dist(B, C), dist(A, C)+dist(B, D)
        total = 0.
        for normal in directions:
            projected = [sum(x*n for x, n in zip(point, normal)) for point in pts]
            total += max(projected)-min(projected)
        width = 2*total/count  # Normalize the average width in R^3 to a segment's length.
        if offset == (0, 0, 0):
            assert abs(width-(h+v_cost)/2) < .00005
        bound = width*log(8**(h/width)+8**(v_cost/width))/(d*log(8))
        print(f"  placement {index+1}: Euclidean upper bound {bound:.8f}")
        assert bound >= 4/(3*sqrt(2))-.00001
    for q in (2, 3, 4, 5, 6, 8, 16):
        L = log(q)
        best = min((L+log(2))/(sqrt(2)*L), log(1+q*q)/(2*L))
        for j in range(1001):
            x = j/1000
            rectangle = (L+log(2*cosh(L*x)))/(sqrt(2*(1+x*x))*L)
            assert rectangle >= best-1e-13


if __name__ == "__main__":
    check_plain_graphs()
    certify_threshold()
    print(f"Certified all {certify_laminar_families()} nonempty compatible cut families.")
    for q in (6, 8):
        check_conversion(q)
    check_achievable_protocol()
    print("Certified square routes and balanced-flag counting; at q=8 the achievable rate is >= 2/3.")
    check_crossing_lower_entropy()
    print("At q=8 a crossing lower entropy also detects the one-copy obstruction.")
    check_placements()
