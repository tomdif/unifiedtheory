"""Exact second insertion jets of the 3-3 common star, using rational arithmetic."""

from dataclasses import dataclass
from itertools import combinations

from sympy import Matrix, QQ, Rational, diag, ones, symbols, trace, zeros
from sympy.polys.fields import field


@dataclass(frozen=True)
class Jet:
    """Quadratic Taylor polynomial at s=0, with no higher coefficients."""
    const: object
    linear: object = 0
    quadratic: object = 0

    def __add__(self, other):
        other = other if isinstance(other, Jet) else Jet(other)
        return Jet(self.const+other.const, self.linear+other.linear, self.quadratic+other.quadratic)

    __radd__ = __add__

    def __neg__(self):
        return Jet(-self.const, -self.linear, -self.quadratic)

    def __sub__(self, other):
        return self + (-other)

    def __mul__(self, other):
        other = other if isinstance(other, Jet) else Jet(other)
        return Jet(self.const*other.const, self.const*other.linear+self.linear*other.const,
                   self.quadratic*other.const+self.linear*other.linear+self.const*other.quadratic)

    __rmul__ = __mul__

    def inverse(self):
        c = Rational(1, 1)/self.const
        return Jet(c, -self.linear*c**2, self.linear**2*c**3-self.quadratic*c**2)

    def __truediv__(self, other):
        return self * (other if isinstance(other, Jet) else Jet(other)).inverse()


def jets(matrices, convert):
    return [[Jet(*(convert(m[i,j]) for m in matrices)) for j in range(4)] for i in range(4)]


def height_hessian(axis, radius_ratio=2, convert=lambda x: x):
    # Oblique bases make both equilateral triangles and the metric rational.
    triangle = Matrix([[1,0],[0,1],[-1,-1]])
    points = diag(triangle, triangle)
    block = Matrix([[1,Rational(-1,2)],[Rational(-1,2),1]])
    metric = diag(block, radius_ratio*block)
    direction = Matrix.eye(4).row(2*axis)
    change = -ones(4,1)*direction
    result = [[Jet(0),Jet(0)],[Jet(0),Jet(0)]]
    heights = [Matrix([1,1,0,0]), Matrix([0,0,1,1])]
    gram_directions = [(u*ones(1,4)+ones(4,1)*u.T)/2 for u in heights]
    for pair_a in combinations(range(3),2):
        for pair_b in combinations(range(3,6),2):
            base = points.extract(pair_a+pair_b, range(4))
            g0 = base*metric*base.T
            g1 = change*metric*base.T + base*metric*change.T
            g2 = change*metric*change.T
            g = jets([g0,g1,g2], convert)
            q0 = g0.inv()
            q1 = -q0*g1*q0
            q2 = -q0*(g1*q1+g2*q0)
            inverse = [q0,q1,q2]
            q = jets(inverse, convert)
            q_directions = []
            for h in gram_directions:
                q_directions.append(jets([-sum((inverse[i]*h*inverse[d-i] for i in range(d+1)),
                                               zeros(4)) for d in range(3)], convert))
            volume0 = Rational(3,4)*radius_ratio*abs(base.det())  # sqrt(det metric) * |det base|
            volume = Jet(convert(volume0), convert(volume0*trace(base.inv()*change)))
            for i,j in combinations(range(4),2):
                u,v = (k for k in range(4) if k not in (i,j))
                area_squared4 = g[u][u]*g[v][v]-g[u][v]*g[u][v]
                for alpha, h in enumerate(heights):
                    area_numerator = (g[v][v]*h[u]+g[u][u]*h[v]-g[u][v]*(h[u]+h[v]))
                    for beta, dq in enumerate(q_directions):
                        angle_numerator = (dq[i][j] - q[i][j]*
                                           (dq[i][i]/q[i][i]+dq[j][j]/q[j][j])/2)
                        result[alpha][beta] -= volume*area_numerator*angle_numerator/(4*area_squared4)
    assert result[0][1] == result[1][0]
    return result


def check():
    for axis, (radius_squared, other_radius_squared) in enumerate(((1,2),(2,1))):
        k = height_hessian(axis)
        det = k[0][0]*k[1][1]-k[0][1]*k[1][0]
        inverse_entry = k[1-axis][1-axis]/det
        # For a shift s times the first vertex of this triangle, sum(1/b_i)=9+18s².
        inverse_weights = Jet(9,0,18)
        # Exact shifted squared cross-edge lengths give delta'_coarse=3sqrt(3)/R_other².
        gain_squared = Rational(9,4*other_radius_squared**2)*inverse_weights*inverse_weights
        correction = -gain_squared*inverse_entry
        eigenvalue = 2*correction.quadratic/radius_squared
        assert correction.linear == 0 and eigenvalue == (-Rational(81,49),-Rational(324,49))[axis]
        print("A" if axis==0 else "B", "height Hessian at center",
              [[str(x.const) for x in row] for row in k],
              "determinant",det.const, "Cartesian position Hessian",eigenvalue)


def check_all_ratios():
    # r = R_B²/R_A², in units R_A=1. Arithmetic in Q(r) verifies an
    # identity of functions, including the equal-radius specialization.
    rationals, r = field("r", QQ)
    expected_center = [[rationals.from_expr(Rational(27,2)), 27*(1+r)/(2*r)],
                       [27*(1+r)/(2*r), 27/(2*r)]]
    squared_barycentric_sum = Jet(9,0,18)*Jet(9,0,18)
    for axis, (radius_squared, other_radius_squared) in enumerate(((1,r),(r,1))):
        k = height_hessian(axis, symbols("r"), rationals.from_expr)
        for i in range(2):
            for j in range(2):
                assert k[i][j].const == expected_center[i][j] and k[i][j].linear == 0
        if axis == 0:
            assert k[0][0].quadratic == (243*r+216)/(2*r)
            assert k[1][0].quadratic == (81*r+189)/(2*r)
            assert k[1][1].quadratic == 27/r
        det = k[0][0]*k[1][1]-k[0][1]*k[1][0]
        assert det.const == -729*(1+r+r**2)/(4*r**2)
        gain_squared = squared_barycentric_sum*Rational(9,4)/other_radius_squared**2
        correction = -gain_squared*k[1-axis][1-axis]/det
        measured = 2*correction.quadratic/radius_squared
        expected = -81*radius_squared**2/(1+r+r**2)**2
        assert measured == expected
        print("Exact Q(r) curvature in plane", "A" if axis == 0 else "B", measured)


if __name__ == "__main__":
    check()
    check_all_ratios()
