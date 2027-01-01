"""Finite source and trigonometric sums for WILSON_SOURCE_UPPER.md."""
from fractions import Fraction as Q
from math import cos, exp
import json

if not __debug__:
    raise RuntimeError('Run without -O for the checks')


def verify():
    c = Q(11, 12)**3/4
    count = 0
    for L in range(2, 130):
        u = [Q(L-j, L) for j in range(1, L)]
        assert 1+2*sum(u) == L
        assert 2*sum(j*j*w for j, w in enumerate(u, 1)) == Q(L*(L*L-1), 6)
        assert 2*sum(j*w for j, w in enumerate(u, 1)) == Q((L-1)*(L+1), 3)
        assert 2*sum(w*(1-Q(j, L)) for j, w in enumerate(u, 1)) >= Q(L, 4)
        for j in range(25):
            angle = j/(24*L)
            transverse = 1+2*sum(float(w)*cos(k*angle) for k, w in enumerate(u, 1))
            temporal = 2*sum(float(w)*exp(-(k-0.5)*angle) for k, w in enumerate(u, 1))
            assert transverse >= float(Q(11, 12)*L)-1e-12
            assert temporal >= L/4
            assert temporal*transverse**3 >= float(c*L**4)
            count += 1
    pairs = 0
    for values in ([0, 1], [1, 4, -9], [3, 3, 3, 3], [-2, 1, 1, 8, -5]):
        n = len(values)
        variance = Q(sum(x*x for x in values), n)-Q(sum(values), n)**2
        assert 2*variance == Q(sum((x-y)**2 for x in values for y in values), n*n)
        for i in range(1, 13):
            h = i/40
            pair = sum(exp(h*x) for x in values)*sum(exp(-h*x) for x in values)/(n*n)
            assert pair+1.e-12 >= 1 + h*h*float(variance)
            pairs += 1
    return {'c_star': str(c), 'triangular_angular_tests': count, 'source_pairs': pairs,
            'scope': 'Finite inequalities. No bound on the Wilson source response is assumed.'}


if __name__ == '__main__':
    print(json.dumps(verify(), indent=2, sort_keys=True))
