"""Exact finite diagnostics for WILSON_SHIFT_CELLS.md."""
from fractions import Fraction as F
from itertools import product
import json


def differences():
    # Physical gaps can have fractional parts, measured here in 1/D units.
    steps = 0
    for a, b, D, d in product((F(2, 5), F(7, 8), F(1)), (F(3, 7), F(7, 8), F(1)),
                              (1, 2, 3), (15, 28, 50)):
        def weight(n):
            return a**n*b**(d*D-n)
        r = (a/b)**D
        coeff = [1, -2, 1]
        for n in range(5*D, (d-5)*D+1):
            changed = sum(coeff[i]*coeff[j]*weight(n+D*(i-j))
                          for i, j in product(range(3), repeat=2))
            assert changed == weight(n)*(1-r)**2*(1-1/r)**2
            slack = F(min(n, d*D-n), D) - 3
            # (4/e)^4 < 16 by e > 2.
            assert 0 <= changed*slack**4 <= 16*(weight(D)+weight((d-1)*D))
            steps += 1
    return steps


def padding():
    cases = 0
    for a, b, D, w in product((F(2, 5), F(7, 8), F(1)), (F(4, 9), F(7, 8), F(1)),
                              (1, 3), (2, 5)):
        P = 24
        for p in ([1], [1,-1], [1,0,3,-2], [4,-1,-7,1,3]):
            N = len(p)-1
            y = sum(c*a**(n*D)*b**((N-n)*D) for n, c in enumerate(p))
            scalar = sum(c*(a/b)**(n*D) for n, c in enumerate(p))
            assert y**2*b**((P-2*w-2*N)*D) == scalar**2*b**((P-2*w)*D)
            assert a**((P-2*w)*D) == b**((P-2*w)*D)*(a/b)**((P-2*w)*D)
            cases += 1
    return cases


def annuli():
    results = []
    for P in (16, 32, 48, 64):
        D = 3
        L = P*D
        B = {(x,y,z) for x,y,z in product(range(-P//4, P//4+1), repeat=3)
             if (P//8)**2 < x*x+y*y+z*z < (P//4)**2}
        boundary = sum((x-1,y,z) not in B for x,y,z in B)
        assert boundary <= 2*(P//2+1)**2
        worst = 0
        for H in ((L//4, 0, 0), (L//2, 0, 0), (L//4+1, 3, 7), (-L//3, L//2, 1)):
            def allowed(q):
                angle = sum(i*j for i,j in zip(q,H)) % L
                return 8*min(angle,L-angle) < L
            occ = {q for q in B if allowed(q)}
            assert all((x+1,y,z) not in occ for x,y,z in occ)
            assert 2*len(occ) <= len(B)+boundary
            worst = max(worst,len(occ))
        results.append(dict(P=P, cells=len(B), max_allowed=worst, runs=boundary))
    return results


if __name__ == "__main__":
    print(json.dumps(dict(
        scope="Finite transfer identities and annulus arithmetic. No Wilson spectrum or mass certified.",
        difference_cases=differences(), padding_cases=padding(), annuli=annuli()),
        sort_keys=True, indent=2))
