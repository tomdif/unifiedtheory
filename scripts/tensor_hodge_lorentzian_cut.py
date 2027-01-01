"""Physical Proca polarization sum, two opposite cut signs and Newton coefficients."""

import mpmath as mp
import sympy as sp


def polarization_sums():
    k,m,e,s = sp.symbols("k m e s", positive=True)
    metric = sp.diag(-1,1,1,1)
    first, second = (sp.Matrix([-e,0,0,sign*k]) for sign in (1,-1))
    def polarizations(sign):
        # Lower components. Transverse and longitudinal polarizations have norm +1.
        return [sp.Matrix([0,1,0,0]), sp.Matrix([0,0,1,0]),
                sp.Matrix([-k/m,0,0,sign*e/m])]
    def traceless_norm(a):
        return sp.trace(a*a)-sp.trace(a)**2/3
    scalar = traceless_norm((first*second.T+second*first.T)[1:,1:])
    vector = 0
    for u in polarizations(1):
        for v in polarizations(-1):
            f1 = first*u.T-u*first.T
            f2 = second*v.T-v*second.T
            stress = -(f1*metric*f2.T+f2*metric*f1.T)+m*m*(u*v.T+v*u.T)
            vector += traceless_norm(stress[1:,1:])
    vector = sp.expand(vector).subs(e**2,k**2+m**2).expand()
    assert sp.simplify(scalar-8*k**4/3) == 0
    assert sp.simplify(6*vector.subs(k**2,s/4-m*m)/s**2 -
                       (13+56*m**2/s+48*m**4/s**2)) == 0
    assert sp.simplify(6*(vector-3*scalar).subs(k**2,s/4-m*m)/s**2-10*(8*m**2+s)/s) == 0


def cut(s):
    s = sp.Integer(s)
    return sum(sign*(1+8*x/s)*sp.sqrt(1-4*x/s)
               for x,sign in enumerate((-1,3,-3,1),1) if 4*x<s)


def main():
    polarization_sums()
    s,x = sp.symbols("s x",positive=True)
    primitive = 2*sp.sqrt(s)*(1-4*x/s)**sp.Rational(3,2)
    shape = (1+8*x/s)*sp.sqrt(1-4*x/s)
    assert sp.simplify(sp.sqrt(s)*sp.diff(primitive,s)-shape) == 0
    assert sp.simplify(cut(5)+13/(5*sp.sqrt(5))) == 0
    assert sp.simplify(cut(10)-(39-9*sp.sqrt(3))/(5*sp.sqrt(5))) == 0
    mp.mp.dps = 50
    for order, value in [(3,9*mp.log(3)-14*mp.log(2)),(2,3*mp.log(3)-4*mp.log(2))]:
        numeric = mp.quad(lambda t: mp.exp(-t)*(-mp.expm1(-t))**order/t**2,[0,1,mp.inf])
        assert abs(numeric-value) < mp.mpf("1e-45")
        print(f"order {order} proper-time Ricci weight {float(value):.10f}")
    print(f"normalized Proca-minus-three-scalar signed cuts {float(cut(5)):.9f}, "
          f"{float(cut(10)):.9f}")


if __name__ == "__main__":
    main()
