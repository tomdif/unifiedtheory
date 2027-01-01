"""Exact rational cubic Taylor test for the centered Regge insertion and a hinge probe."""

from math import factorial

from flint import fmpq as Q, fmpq_series as Series


def series(coefficients):
    return Series(coefficients, prec=4)


def hinge_jets(radius_a, radius_b, b, u):
    # In pair-sum/pair-difference coordinates the four-vector Gram inverse
    # requires only this two-by-two pair-sum block. The difference eigenvalues
    # of the original Gram matrix are 3/2 and 3, respectively.
    aa, bb = 2*radius_a-Q(3,2), 2*radius_b-3*b/2
    ab = radius_a+radius_b-1-b-u
    det = aa*bb-ab**2
    qa, qb, qab = bb/det, aa/det, -ab/det
    q = [[None]*4 for _ in range(4)]
    for i in range(4):
        for j in range(4):
            if i//2 != j//2:
                q[i][j] = qab/2
            else:
                eig = Q(2, 3) if i < 2 else Q(2, 3)/b
                q[i][j] = ((qa if i < 2 else qb) + (eig if i == j else -eig))/2
    radius = [radius_a]*2 + [radius_b]*2
    hinges = []
    # Symmetry reduces the six complementary face pairs to three distinct types.
    for i,j,inc in ((0,1,1),(2,3,1),(0,2,4)):
        v,w = (k for k in range(4) if k not in (i,j))
        side = 3 if w<2 else 3*b if v>=2 else u+1+b
        x,y = radius[v],radius[w]
        area16 = 4*x*y-(x+y-side)**2  # 16*area²
        base = q[i][i][0]*q[j][j][0]
        den = (q[i][i]*q[j][j]/base).sqrt()
        cos = -q[i][j]/den             # actual cosine = cos/sqrt(base)
        sin_squared = 1-cos**2/base
        sin_ratio = (sin_squared/sin_squared[0]).sqrt()
        # Flat contributions 2pi/n - theta(0) at each interior hinge vanish.
        # 'angle' is its relative angular change divided by the constant
        # 1/sqrt(base*sin_squared[0]). This keeps all operations rational.
        angle = (cos.derivative()/sin_ratio).integral()
        weight2 = area16[0]/(16*base*sin_squared[0])
        w0 = 3*b/8
        assert w0**2 == weight2
        weight = w0*(area16/area16[0]).sqrt()
        hinges.append((i,j,inc,v,w,side,x,y,area16,den,sin_ratio,angle,weight))
    return q, hinges


def derivatives(r, s, b, directions, u):
    q, hinges = hinge_jets(r, s, b, u)
    sums = [sum(row) for row in q]
    output = []
    for kind,axis in directions:
        force = hessian = r*0
        # Each of the nine cells has the same unperturbed geometry. For a
        # position direction average over all ordered pairs of its three
        # entries (-2,1,1). This restores the permutation symmetry used above.
        choices = [(1,1)] if kind=="height" else [(-2,1),(1,-2),(1,1)]
        for pair in choices:
            h = pair+(0,0) if axis==0 else (0,0)+pair
            qh = [sum(x*v for x,v in zip(row,h)) for row in q]
            def dq(i, j):
                return -(qh[i]*sums[j] + sums[i]*qh[j])/2
            for i,j,inc,v,w,side,x,y,area16,den,sin_ratio,angle,weight in hinges:
                weight = weight*(9*inc//len(choices))
                log_deriv = ((y+side-x)*h[v]+(x+side-y)*h[w])/area16
                force += weight*angle*log_deriv
                if kind=="height":
                    continue
                area_second = -(h[v]-h[w])**2/area16-log_deriv**2
                angle_deriv = (-dq(i,j)+q[i][j]*(dq(i,i)/q[i][i]+dq(j,j)/q[j][j])/2)
                hessian += weight*(angle*area_second+log_deriv*angle_deriv/(den*sin_ratio))
        output.append((force, hessian))
    return output


def check(b, make=series):
    heights = [("height",0),("height",1)]
    axes = [("axis",0),("axis",1)]
    first, mixed, last = Q(27,2), Q(27,2)*(1+1/b), Q(27,2)/b
    det = first*last-mixed**2
    r,s,u = make([1]),make([b]),make([0,1])
    for k in range(1,4):
        f,g = [e[0][k] for e in derivatives(r,s,b,heights,u)]
        r += u**k*((mixed*g-last*f)/det)
        s += u**k*((mixed*f-first*g)/det)
    data = derivatives(r,s,b,heights+axes,u)
    assert all(f[k] == 0 for f,_ in data[:2] for k in range(4))
    if make is series:
        print(f"stationary squared radial lengths: {r}, {s}")
    slopes = []
    D = 1+b+b*b
    for axis,(speed2,other,(_,h)) in enumerate(zip([1,b],[b,1],data[2:])):
        # These h's use entries (-2,1,1), whereas a unit Cartesian step in
        # this triangle has radial derivative sqrt(radius_squared)*(-2,1,1).
        h *= speed2
        assert h[0]==h[1]==0 and 2*h[2]==-81*speed2**2/D**2
        slopes.append(h[3]/h[2])
        measured = factorial(3)*h[3]
        expected = (243*(-3*b**3+5*b**2+5*b+5)/D**4 if axis==0 else
                    243*b*b*(5*b**3+5*b**2+5*b-3)/D**4)
        assert measured == expected
        predicted = Q(729)*(b/D)**2 / other**3
        # These signs hold for every positive choice of b.
        excess = (243*(6*b**4+b**3+4*b**2+b+3)/(b*D**4) if axis==0 else
                  243*b**2*(3*b**4+b**3+4*b**2+b+6)/D**4)
        assert predicted-measured == excess
        if make is series:
            print(f"plane {'AB'[axis]}: star d³ Hessian/du³={measured}, "
                  f"hinge={predicted}, difference={measured-predicted}")
    print(f"log ratio slope={slopes[0]-slopes[1]} for squared radii 1,{b}")
    assert slopes[0]-slopes[1] == 8*(b-1)/D


def all_ratios():
    """Repeat the same arithmetic in Q(b)[u]/u⁴ for indeterminate b."""
    from sympy.polys.domains import QQ
    from sympy.polys.rings import ring
    from sympy.polys.ring_series import (rs_diff, rs_integrate, rs_mul, rs_nth_root,
                                         rs_series_inversion, rs_trunc)
    field = QQ.frac_field("b")
    b = field.gens[0]
    ring_u, u = ring("u", field)

    class Jet:
        def __init__(self, poly):
            self.p = poly
        def __getitem__(self, k):
            return self.p.get((k,),field.zero)
        def __str__(self):
            return str(self.p)
        def __neg__(self):
            return Jet(-self.p)
        def __add__(self,v):
            return Jet(self.p+polynomial(v))
        __radd__ = __add__
        def __sub__(self,v):
            return Jet(self.p-polynomial(v))
        def __rsub__(self,v):
            return -self+v
        def __mul__(self,v):
            return Jet(rs_mul(self.p,polynomial(v),u,4))
        __rmul__ = __mul__
        def __truediv__(self,v):
            if isinstance(v,Jet):
                return self*Jet(rs_series_inversion(v.p,u,4))
            return self*(1/field.convert(v))
        def __rtruediv__(self,v):
            return Jet(polynomial(v))/self
        def __pow__(self,n):
            return Jet(rs_trunc(self.p**n,u,4))
        def sqrt(self):
            assert self[0] == 1
            return Jet(rs_nth_root(self.p,2,u,4))
        def derivative(self):
            return Jet(rs_diff(self.p,u))
        def integral(self):
            return Jet(rs_trunc(rs_integrate(self.p,u),u,4))

    def polynomial(v):
        return v.p if isinstance(v,Jet) else ring_u.ground_new(field.convert(v))

    def make(values):
        return Jet(sum((polynomial(y)*u**i for i,y in enumerate(values)), ring_u.zero))

    check(b, make)


if __name__ == "__main__":
    check(Q(2))
    check(Q(3))
    all_ratios()
