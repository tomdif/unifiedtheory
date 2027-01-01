"""Gauge-invariant tests of a face boost using an ordered SU(2) puncture bath."""

from bisect import bisect_left
from fractions import Fraction
from itertools import accumulate, combinations
from math import isqrt

import numpy as np

from tensor_corner_regge import GAMMA


PAIRS = list(combinations(range(4),2))
INCIDENCE = np.array([[int(k in pair) for k in range(4)] for pair in PAIRS])
SCALE = 10**13


def area(n):
    return np.pi*GAMMA*np.sqrt(n*(n+2.))


def area_bounds(n):
    # Rational enclosures for pi and for the critical gamma in section 10.
    lo = Fraction('3.14159265358979323846')*Fraction('.274066858232829995')
    hi = Fraction('3.14159265358979323847')*Fraction('.274066858232829997')
    def floor_at(q):
        return isqrt((SCALE*q.numerator)**2*n*(n+2))//q.denominator
    return floor_at(lo),floor_at(hi)+1


def expand_magnetic(poly,n):
    sums = [0,*accumulate(poly)]
    return [sums[min(k+1,len(poly))]-sums[max(0,k-n)] for k in range(len(poly)+n)]


class SingletCounts:
    """Count ordered, variable-length bath states in certified Casimir area windows."""

    def __init__(self,limit):
        bounds = [area_bounds(n) for n in range(2*limit+2)]
        ceiling = limit*SCALE
        rows = []
        def visit(first,repeat,count,ways,lo,hi,poly):
            last_weight = len(poly)-1
            if last_weight%2==0:
                middle = last_weight//2
                mult = poly[middle]-(poly[middle-1] if middle else 0)
                if mult:
                    rows.append((lo,hi,ways*mult))
            for n in range(first,len(bounds)):
                left,right = bounds[n]
                if lo+left>=ceiling:
                    break
                copies = repeat+1 if n==first else 1
                new_ways,rem = divmod(ways*(count+1),copies)
                assert not rem
                visit(n,copies,count+1,new_ways,lo+left,hi+right,expand_magnetic(poly,n))
        visit(1,0,0,1,0,0,[1])
        rows.sort()
        self.lower = [lo for lo,_,_ in rows]
        self.upper = sorted((hi,v) for _,hi,v in rows)
        self.upper_keys = [hi for hi,_ in self.upper]
        self.low_sum = [0,*accumulate(v for _,_,v in rows)]
        self.high_sum = [0,*accumulate(v for _,v in self.upper)]

    def count(self,lo,hi,local=()):
        a,b = map(sum,zip(*[area_bounds(n) for n in local])) if local else (0,0)
        def below(value):
            included = self.high_sum[bisect_left(self.upper_keys,value*SCALE-b)]
            possible = self.low_sum[bisect_left(self.lower,value*SCALE-a)]
            assert included==possible, 'an interval endpoint needs a finer arithmetic enclosure'
            return included
        return below(hi)-below(lo)


def check_bath():
    counts = SingletCounts(52)
    assert counts.count(0,1)==1 and counts.count(2,3)==1
    assert counts.count(4,5)==1
    for cutoff in (25,35,45):
        # Each local vector is an individually normalized pair of singlets.
        table = [[counts.count(cutoff,cutoff+4,(n,n,r,r)) for r in (1,2,3)] for n in (1,2,3)]
        assert all(value>0 for row in table for value in row)
        exact = Fraction(table[0][0]*table[1][1],table[0][1]*table[1][0])
        assert exact!=1
        print(f'  shell [{cutoff},{cutoff+4}), multiplicity table {table[0][:2]}, {table[1][:2]}; '
              f'cross ratio {float(exact):.7f}, first gap {np.log(table[0][0]/table[1][0]):.7f}',flush=True)
    print(f'  infinite-bath common dimensionless pair gap {2*(area(2)-area(1)):.7f}',flush=True)


def sector_labels(cut):
    from itertools import product
    for n in product(range(cut+1),repeat=4):
        for k in range(abs(n[0]-n[1]),n[0]+n[1]+1,2):
            if abs(n[2]-n[3])<=k<=n[2]+n[3] and (n[2]+n[3]-k)%2==0:
                yield n,k


def check_faces():
    target = np.diff(area(np.arange(10)))/(2*np.pi)
    pairs = INCIDENCE@np.broadcast_to(target,(4,len(target)))
    reconstructed = np.linalg.lstsq(INCIDENCE,pairs,rcond=None)[0]
    np.testing.assert_allclose(reconstructed,np.broadcast_to(target,reconstructed.shape),atol=1e-14)
    np.testing.assert_array_equal(INCIDENCE.T@INCIDENCE,2*np.eye(4)+np.ones((4,4)))
    # Removing the odd cycles leaves a bipartite ambiguity.
    cycle = INCIDENCE[[0,3,5,2]]
    np.testing.assert_array_equal(cycle@np.array([1,-1,1,-1]),np.zeros(4))
    kmax = 4
    states = list(sector_labels(kmax))
    labels = np.array([n for n,k in states])
    thermal = area(labels).sum(axis=1)
    probs = np.exp(-thermal)
    probs /= probs.sum()
    angle = .61
    open_turn = np.diag(probs)
    quarter = np.diag(probs**.25)
    np.testing.assert_allclose(np.linalg.matrix_power(quarter,4),open_turn,atol=1e-16)
    weights = np.array([.25,-.11,.19,-.05])
    alt = thermal/(2*np.pi)+np.sum(labels**2*weights,axis=1)
    actual = thermal/(2*np.pi)
    # Two preparations have exactly the same reflected Gram; their real-time
    # transitions on the pair (0,1) have different KMS detailed balance.
    rank_one = [(1,1,1,1),(2,2,1,1)]
    x,y = [states.index((n,0)) for n in rank_one]
    jump = np.log(probs[x]/probs[y])
    assert abs(2*np.pi*(actual[y]-actual[x])-jump)<1e-12
    assert abs(2*np.pi*(alt[y]-alt[x])-jump)>1.
    for generator in (actual,alt):
        one_sided = np.exp(1j*angle*generator)*np.sqrt(probs)
        np.testing.assert_allclose(abs(one_sided)**2,probs,atol=2e-16)
    print(f'  {len(states)} invariant basis states; wrong common-flow pair KMS defect '
          f'{2*np.pi*(alt[y]-alt[x])-jump:.7f}',flush=True)


if __name__=='__main__':
    check_bath()
    check_faces()
