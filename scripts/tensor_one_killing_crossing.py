"""Exact local spacetime jets of a two-lump, polarized, one-Killing vacuum development."""

from fractions import Fraction as F
from math import factorial


class Jet:
    """Ordinary Taylor coefficients in t,x,y, truncated at total degree four."""

    order = 4
    origin = (0, 0, 0)

    def __init__(self, terms=0):
        self.terms = terms if isinstance(terms, dict) else {self.origin: F(terms)}

    def __add__(self, other):
        other = as_jet(other)
        terms = self.terms.copy()
        for power, value in other.terms.items():
            terms[power] = terms.get(power, 0) + value
        return Jet({p: v for p, v in terms.items() if v})

    __radd__ = __add__

    def __neg__(self):
        return Jet({p: -v for p, v in self.terms.items()})

    def __sub__(self, other):
        return self + (-as_jet(other))

    def __rsub__(self, other):
        return as_jet(other) + (-self)

    def __mul__(self, other):
        terms = {}
        for a, v in self.terms.items():
            for b, w in as_jet(other).terms.items():
                if sum(a) + sum(b) > self.order:
                    continue
                p = tuple(i+j for i, j in zip(a, b))
                terms[p] = terms.get(p, 0) + v*w
        return Jet({p: v for p, v in terms.items() if v})

    __rmul__ = __mul__

    def diff(self, axis):
        terms = {}
        for power, v in self.terms.items():
            if power[axis]:
                p = list(power)
                p[axis] -= 1
                terms[tuple(p)] = power[axis]*v
        return Jet(terms)

    def at_origin(self):
        return self.terms.get(self.origin, F(0))

    def power(self, exponent, leading=1):
        """The caller supplies the exact rational value of constant**exponent."""
        c = self.at_origin()
        delta = self * (1/c) - 1
        result = term = Jet(1)
        for n in range(1, self.order+1):
            term = term * delta * (F(exponent-n+1, n))
            result += term
        return result*leading

    def exp_zero(self):
        assert not self.at_origin()
        result = term = Jet(1)
        for n in range(1, self.order+1):
            term *= self
            result += term * F(1, factorial(n))
        return result


def as_jet(value):
    return value if isinstance(value, Jet) else Jet(value)


def determinant(matrix):
    a, b, c = matrix
    return (a[0]*(b[1]*c[2]-b[2]*c[1]) - a[1]*(b[0]*c[2]-b[2]*c[0]) +
            a[2]*(b[0]*c[1]-b[1]*c[0]))


def direct_curvature(metric, inv_diagonal):
    """Coordinate Ricci through degree two. The supplied inverse is exact through degree three."""
    dims = len(metric)
    connection = [[[inv_diagonal[k] * F(1,2) *
                    (metric[j][k].diff(i) + metric[i][k].diff(j) - metric[i][j].diff(k))
                    for j in range(dims)] for i in range(dims)] for k in range(dims)]
    return [[sum(connection[k][i][j].diff(k) - connection[k][i][k].diff(j)
                 + sum(connection[k][k][l]*connection[l][i][j] -
                       connection[k][j][l]*connection[l][i][k] for l in range(dims))
                 for k in range(dims)) for j in range(dims)] for i in range(dims)]


def through_degree_two(jet):
    return {powers: value for powers, value in jet.terms.items() if sum(powers) <= 2}


def main():
    t, x, y = (Jet({tuple(int(i == j) for i in range(3)): F(1)}) for j in range(3))
    radii = [(1 + (x-1)*(x-1) + y*y)*F(1,2),
             (1 + x*x + (y-1)*(y-1))*F(1,2)]
    weights = [F(1,16), F(3,16)]
    conformal = Jet(1)
    f2 = Jet(0)
    for radius, weight in zip(radii, weights):
        conformal *= radius.power(-2*weight)
        f2 += weight * radius.power(-2)
    inverse = conformal.power(-1)
    speed = (f2*inverse).power(F(1,2), F(1,2))
    lap_conformal = sum(conformal.diff(i).diff(i) for i in (1,2))
    grad_conformal = sum(conformal.diff(i)*conformal.diff(i) for i in (1,2))
    constraint = -inverse*inverse*(lap_conformal-inverse*grad_conformal)-2*speed*speed
    assert not through_degree_two(constraint)
    wave_laplacian = inverse*(speed.diff(1).diff(1)+speed.diff(2).diff(2))
    third = wave_laplacian+2*speed*speed*speed
    field = t*speed + t*t*t*third*F(1,6)
    assert third.at_origin()-wave_laplacian.at_origin() == F(1,4)

    # Time reversal of (g3,psi) sends (t,psi) to (-t,-psi).
    # The displayed base metric is exact through time degree three.
    spatial = conformal*(1-t*t*speed*speed)
    g = [Jet(-1), spatial, spatial]
    gi = [Jet(-1), spatial.power(-1), spatial.power(-1)]
    dfield = [field.diff(i) for i in range(3)]
    field_norm = sum(z*v*v for z, v in zip(gi, dfield))
    factor = (2*field).exp_zero()
    ricci = []
    for i in range(3):
        row = []
        for j in range(3):
            hess = dfield[i].diff(j)
            for k in range(3):
                connection = ((g[k].diff(i) if k == j else 0) +
                              (g[k].diff(j) if k == i else 0) -
                              (g[i].diff(k) if i == j else 0))
                hess -= gi[k]*connection*dfield[k]*F(1,2)
            row.append(factor*(gi[i]*(hess+3*dfield[i]*dfield[j]) -
                               (field_norm if i == j else 0)))
        ricci.append(row)
    # Independently compute the physical base Ricci from the four-jet of its metric.
    # q''(0)=-2 pi² q; conformal variation of the spatial Ricci yields the time-four term.
    lap_speed2 = inverse*sum((speed*speed).diff(i).diff(i) for i in (1,2))
    t4 = t*t*t*t
    atten = (-2*field).exp_zero()
    physical = [[Jet(0) for j in range(3)] for i in range(3)]
    physical[0][0] = -atten
    for i in (1,2):
        for j in (1,2):
            correction = speed.diff(i)*speed.diff(j)*F(1,3)
            if i == j:
                correction -= conformal*lap_speed2*F(1,12)
            physical[i][j] = atten*((spatial if i == j else 0) + t4*correction)
    raised = [factor*g_inverse for g_inverse in gi]
    direct = direct_curvature(physical, raised)
    for i in range(3):
        for j in range(3):
            assert not through_degree_two(direct[i][j]*raised[i]-ricci[i][j])
    squared = [[sum(ricci[i][k]*ricci[k][j] for k in range(3))
                for j in range(3)] for i in range(3)]
    u = sum(squared[i][i] for i in range(3))
    v = sum(squared[i][j]*ricci[j][i] for i in range(3) for j in range(3))
    w = factor*sum(gi[i]*u.diff(i)*u.diff(i) for i in range(3))
    jacobian = [[a.diff(i).at_origin() for i in range(3)] for a in (u, v, w)]
    rank_witness = determinant(jacobian)
    assert rank_witness == F(-5528893977945, 70368744177664)
    print('pi, Delta_q pi, actual third derivative:', speed.at_origin(), wave_laplacian.at_origin(), third.at_origin())
    print('physical three-base invariant gradients:', jacobian)
    print('one-Killing determinant:', rank_witness)


if __name__ == '__main__':
    main()
