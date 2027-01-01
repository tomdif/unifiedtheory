"""Exact on-shell and static tests of the filled-band covariant interpolation."""

from fractions import Fraction
from itertools import combinations, product

import numpy as np


PAIRS = list(combinations(range(4), 2))


def hodge(signature):
    matrix = np.zeros((6, 6), dtype=int)
    for p, (a, b) in enumerate(PAIRS):
        for q, (c, d) in enumerate(PAIRS):
            indices = [a, b, c, d]
            if len(set(indices)) == 4:
                inversions = sum(i > j for i, j in combinations(indices, 2))
                matrix[p, q] = (-1)**inversions * signature[c] * signature[d]
    return matrix


def wave_curvature(direction, cross):
    """Twice the linearized Riemann curvature as a map of two-forms."""
    k = [-1, 0, 0, direction]
    pol = np.zeros((4, 4), dtype=int)
    if cross:
        pol[1, 2] = pol[2, 1] = 1
    else:
        pol[1, 1], pol[2, 2] = 1, -1
    signature = [-1, 1, 1, 1]
    def component(a, b, c, d):
        return (k[d]*k[b]*pol[a,c] + k[c]*k[a]*pol[b,d]
                - k[c]*k[b]*pol[a,d] - k[d]*k[a]*pol[b,c])
    ricci = [[sum(signature[i]*component(i,a,i,b) for i in range(4))
              for b in range(4)] for a in range(4)]
    assert not np.any(ricci)
    return np.array([[component(a,b,c,d)*signature[c]*signature[d]
                      for (c,d) in PAIRS] for (a,b) in PAIRS])


def static_tests():
    star = hodge([1]*4)
    unit = np.eye(6, dtype=int)
    assert np.array_equal(star@star,unit)
    # Orthonormal pair ordering 01,02,03 / 12,13,23. Static geometries
    # have no off-diagonal block. Ultrastatic ones have zero temporal block.
    spatial = np.array([[2,3,7],[3,5,11],[7,11,13]])
    curvature = np.zeros((6,6),dtype=int)
    curvature[3:,3:] = spatial
    def deformation(r):
        return 8*np.trace(r@r@star@r@star)
    assert deformation(curvature)==0
    curvature[:3,:3] = [[9,5,4],[5,-3,2],[4,2,1]]
    assert np.trace(curvature@star@curvature)==0
    # Ricci-flat type D in the positive-curvature sphere convention.
    field = np.diag([2,-1,-1,-1,-1,2])
    assert np.array_equal(star@field@star,field)
    assert deformation(field)==8*np.trace(field@field@field)!=0
    # For Schwarzschild r_h^3 / r^9 factors out; curvature operator
    # eigenvalues are (1,-1/2,-1/2,-1/2,-1/2,1) r_h/r^3.
    schwarzschild = Fraction(8*int(np.trace(field@field@field)),2**3)
    assert schwarzschild==12
    # Radial integral of the published local coefficient in Schwarzschild
    # units M=1, including period and solid angle; pi squared is factored out.
    schwarzschild_heat = 32*(Fraction(9,7*5*2**5)-Fraction(194,63*6*2**6))
    assert schwarzschild_heat==Fraction(1,1890)
    # Scalar integrated heat coefficient in units of I_1; ratio of
    # Mellin moments to the normalized Einstein term for the 4D trace.
    heat = (Fraction(-9)+Fraction(44,9)+Fraction(40,9))/5040
    moment = 6*Fraction(5,2)*Fraction(3,2)
    assert heat==Fraction(1,15120) and moment*heat==Fraction(1,672)
    print(f"Integrated heat coefficient {heat}; cubic/Einstein prefactor {moment*heat}; "
          f"Schwarzschild I_1 coefficient {schwarzschild}")


def forward_contact():
    star = hodge([-1,1,1,1])
    assert np.array_equal(star@star,-np.eye(6,dtype=int))
    plus = wave_curvature(1,False)
    cross = wave_curvature(-1,True)
    def pontryagin(r):
        # r stores twice R, canceling the factor four from the two index-pair sums.
        return int(np.trace(r@star@r))
    assert pontryagin(plus)==pontryagin(cross)==0
    mixed = pontryagin(plus+cross)
    assert mixed!=0
    def four_linear(waves):
        # Four-variable mixed forward difference of the homogeneous quartic.
        value = 0
        for choices in product((0,1),repeat=4):
            total = sum(t*r for t,r in zip(choices,waves))
            value += (-1)**sum(choices)*pontryagin(total)**2
        return value
    # The outgoing waves taken incoming have opposite k, the same curvature.
    coefficient = four_linear([plus,cross,plus,cross])
    assert coefficient==4*mixed**2
    assert four_linear([plus,wave_curvature(-1,False)]*2)==0
    print(f"Oppositely directed plus/cross waves: mixed Pontryagin {mixed}, "
          f"quartic forward coefficient {coefficient}; plus/plus control 0")


if __name__ == "__main__":
    static_tests()
    forward_contact()
