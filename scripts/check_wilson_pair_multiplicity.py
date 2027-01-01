"""Finite sanity checks for WILSON_PAIR_MULTIPLICITY.md."""
from fractions import Fraction as F
import json


def truncation():
    cases = 0
    for n in range(1, 41):
        for h in (1, 2, 3, 4, 7):
            # Square numerators make the order-1/2 effective rank rational.
            a = [1+((23*i+7*h) % (n+3))**h for i in range(n)]
            a.sort(reverse=True)
            z = sum(v*v for v in a)
            p = [F(v*v, z) for v in a]
            R = F(sum(a)**2, z)
            assert 1 <= R <= n
            for eta in (F(1, 100), F(1, 10), F(1, 5)):
                total = F()
                for rank, w in enumerate(p, 1):
                    total += w
                    if total >= 1-eta:
                        break
                assert rank <= R/eta**2
                assert sum(w for w in p if w < eta**2/R) <= eta
                good = [w for w in p[:rank] if w >= eta/rank]
                assert sum(good) >= 1-2*eta
                cases += 1
    return cases


def geometry():
    tests = 0
    for P in range(32, 161, 8):
        first = range(P//8, P//4+1)
        assert all(P//4 <= x+y <= P//2 for x in first for y in first)
        for eps in (F(1, 32), F(1, 16), F(1, 8)):
            bad = sum(min(i, P-i) < eps*P for i in range(P))
            # Fraction failing in at least one of the other two coordinates.
            assert 1-F((P-bad)**2, P**2) <= 4*eps+F(2, P)
            tests += 1
    # Six-dimensional shell row bound with difference of order sixteen.
    for r in range(1, 1025):
        shell = (2*r+1)**6-(2*r-1)**6
        assert shell == 384*r**5 + 320*r**3 + 24*r
        assert F(shell, r**8) <= F(728, r**3)
    return tests


def holder():
    tests = 0
    for P in (8, 12, 16, 32):
        for D0 in (1, 3, 5, 15):
            for d in (3, 9, 27):
                L = P*D0*d
                K = P*D0
                assert K % 4 == 0 and d % 2 == 1
                assert F(1, K)+F(d, L) == F(1, K//2)
                for n in range(1, K//2):
                    assert F(n, K//2)+F(L-2*n*d, L) == 1
                    tests += 1
    return tests


def threshold():
    # For D > g*g/(2*(g-gprime)), 1-exp(-g/D) >= g/D-g^2/(2D^2).
    cases = 0
    for g in (F(1, 5), F(1), F(3)):
        b = 3*g/8
        gp = 7*g/8
        for D in range(1, 129):
            if D <= g*g/(2*(g-gp)):
                continue
            assert 2*b < gp < g-g*g/(2*D)
            assert F(384)/(1-2*b/gp) == 2688
            cases += 1
    return cases


if __name__ == "__main__":
    print(json.dumps({
        "scope": "Exact finite scalar and geometry checks. No Wilson trace, multiplicity or mass evaluated.",
        "thermal_truncations": truncation(),
        "box_counts": geometry(),
        "six_dimensional_shells": 1024,
        "holder_exponent_checks": holder(),
        "linear_log_thresholds": threshold(),
    }, indent=2, sort_keys=True))
