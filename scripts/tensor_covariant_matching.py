"""Checks on the proposed four-dimensional matching conditions, in Planck units."""

import math

import sympy as sp


def finite_null_cut():
    R, u, v, k, length = sp.symbols("R u v k L", positive=True)
    theta = 2/(R+u)
    focusing = (u-v)*(R+v)/(R+u)
    angular = ((R+v)/(R+u))**2
    assert sp.factor(sp.diff(focusing, u, 2)+theta*sp.diff(focusing, u)) == 0
    assert focusing.subs(u, v) == 0 and sp.diff(focusing, u).subs(u, v) == 1
    assert sp.factor(sp.diff(angular, u)+theta*angular) == 0 and angular.subs(u, v) == 1
    assert sp.factor((u-v)-focusing-(u-v)**2/(R+u)) == 0
    assert sp.factor(1-angular-(u-v)*(2*R+u+v)/(R+u)**2) == 0
    oscillatory = (sp.exp(sp.I*k*u)-1-sp.I*k*u)/k**2
    assert sp.simplify(sp.diff(oscillatory, u, 2)+sp.exp(sp.I*k*u)) == 0
    assert sp.limit(oscillatory, k, 0) == -u**2/2
    assert sp.factor(-sp.integrate(focusing, (v, 0, u))+u**2/2-u**3/(3*(R+u))) == 0
    memory = R*u/(R+u)
    assert sp.factor(sp.diff(memory,u,2)+theta*sp.diff(memory,u)) == 0
    assert memory.subs(u,0) == 0 and sp.diff(memory,u).subs(u,0) == 1
    cut_compensation = (length-v)*(R+v)/(length*R)
    assert sp.factor((cut_compensation*memory-focusing).subs(u,length)) == 0
    assert sp.limit(sp.limit(cut_compensation, length, sp.oo), R, sp.oo) == 1
    # L* eta annihilates both homogeneous responses after integration by parts.
    probe = sp.Function("eta")(u)
    def green_identity(solution):
        adjoint = sp.diff(probe,u,2)-sp.diff(theta*probe,u)
        direct = sp.diff(solution,u,2)+theta*sp.diff(solution,u)
        boundary = sp.diff(probe,u)*solution-probe*sp.diff(solution,u)-theta*probe*solution
        return sp.simplify(adjoint*solution-probe*direct-sp.diff(boundary,u))
    assert green_identity(sp.Function("a")(u)) == 0
    print("finite-cone kernels, fixed-cut compensation, zero mode and corner-independent probes verified")


def newton_threshold():
    u, rate = sp.symbols("u rate", positive=True)
    weight = (sp.exp(-1)-sp.exp(-2))/(sp.exp(-rate)-sp.exp(-2))
    profile = weight*sp.exp(-rate*u)+(1-weight)*sp.exp(-2*u)
    assert profile.subs(u, 0) == 1
    assert sp.simplify(profile.subs(u, 1)-sp.exp(-1)) == 0
    moment = weight/rate+(1-weight)/2
    assert sp.simplify(sp.integrate(profile, (u, 0, sp.oo))-moment) == 0
    assert sp.simplify(moment.subs(rate, 1)) == 1 and sp.limit(moment, rate, 0, '+') == sp.oo
    gamma_star = 0.274066858232830
    for area_multiple, moment in ((1, 1), (2, 1), (1, 2)):
        z = 1 + 23*moment/(24*math.sqrt(3)*math.pi**2*gamma_star*area_multiple)
        print("area multiple, profile moment, G0/G, bare gamma", area_multiple,
              moment, 1/z, gamma_star*z)


def flow_stability():
    x, y = sp.symbols("x y")
    poly = 14*x**3-41*x**2+59*x-24
    ys = 12*x**2/(14*x**2-15*x+24)
    eta = 4*y*(5*x-9-7*x**2)/(12*x**2+y*(5*x-6))
    beta = sp.Matrix([(2-eta)*(1-x)-y*(5/x-4-5*eta/(6*x)), (2+eta)*y])
    stability = -beta.jacobian([x, y]).subs(y, ys).applyfunc(sp.factor)
    def modulo_at_root(expr):
        numer, denom = sp.cancel(expr).as_numer_denom()
        return sp.rem(numer*sp.invert(denom, poly, x), poly, x).expand()
    trace = (-271404*x**2+22689580*x+1335613)/5136483
    det = 4*(30016*x**2-30070*x+50221)/15063
    assert modulo_at_root(stability.trace()-trace) == 0
    assert modulo_at_root(stability.det()-det) == 0
    lo, hi = (sp.Rational(n, 10**6) for n in (613597, 613599))
    for expr, lower, upper in ((trace, "2.9505", "2.9508"), (det, "11.437", "11.439")):
        # Termwise rational interval arithmetic on a positive interval.
        lower_terms, upper_terms = [], []
        for (deg,), coeff in sp.Poly(expr, x).terms():
            ends = (coeff*lo**deg, coeff*hi**deg)
            lower_terms.append(min(ends))
            upper_terms.append(max(ends))
        assert sp.Rational(lower) < sum(lower_terms) <= sum(upper_terms) < sp.Rational(upper)
    assert sp.Rational("2.9508")**2 < 4*sp.Rational("11.437")
    print("Exact negative-Jacobian trace, determinant and spiral certified on the root bracket")


def reflection_test():
    # Fourier transform of exp[-(1+omega^2)]/(1+omega^2) at |spatial k|=1.
    def covariance(t):
        return (math.exp(-t)*math.erfc(1-t/2)+math.exp(t)*math.erfc(1+t/2))/4
    h = 0.1
    det = covariance(2*h)*covariance(4*h)-covariance(3*h)**2
    assert det < 0
    print("two-time OS determinant for the entire form factor", det)


def anisotropic_data():
    x, y, z = sp.symbols("x y z", positive=True)
    p, q = x+y+z, x*y+y*z+z*x
    schur = (x-y)**2*(x+y-z)+z*(x-z)*(y-z)
    assert sp.expand(p*(p**2-4*q)+9*x*y*z-schur) == 0
    H, k, L = sp.symbols("H k L", real=True, nonzero=True)
    ricci = 2/L**2*sp.eye(3)
    shear = sp.diag(k, -k, 0)
    K = H*sp.eye(3)+shear
    H2 = k**2/3-1/L**2
    def constraint(expr):
        return sp.expand(expr).subs(H**2, H2).expand()
    assert constraint(ricci.trace()+K.trace()**2-(K*K).trace()) == 0
    electric = (ricci+K.trace()*K-K*K).applyfunc(constraint)
    assert electric.trace().expand() == 0
    assert constraint((electric*electric).trace()-4*k**4/3+2*k**2/L**2) == 0
    assert (shear*shear).trace() == 2*k**2
    print("full Bianchi IX shifted wall and unbounded Weyl data at fixed round three-metric verified")


def exterior_response():
    r, M = sp.symbols("r M", positive=True)
    eps, a, c, b1, b2 = sp.symbols("eps a c b1 b2")
    F = 1-2*M/r
    b = sp.Function("b")(r)
    h = sp.Function("h")(r)
    # Areal metric (-exp(2*nu), 1/B, r^2, r^2 sin^2(theta)).
    nu, B = sp.log(F)/2+eps*h, F*(1+eps*b)
    nu1 = sp.diff(nu, r)
    scalar = (2*(1-B)/r**2-2*B*(sp.diff(nu1, r)+nu1**2+2*nu1/r)
              -sp.diff(B, r)*(nu1+2/r))
    linear = sp.diff(scalar, eps).subs(eps, 0).factor()
    flux = -2*r**2*F*sp.diff(h, r)-2*M*h-(2*r-3*M)*b
    assert sp.factor(r**2*linear-sp.diff(flux, r)) == 0
    shape = {b: b1*M/r**3+b2*M**2/r**4, h: b1*M/(3*r**3)+b2*M**2/(6*r**4)}
    assert sp.factor(linear.subs(shape).doit()-(5*b1+2*b2)*M**2/r**6) == 0
    trace_coeff = -24*(c-a)/sp.pi
    coeff = {b1: -8*c/sp.pi, b2: (8*c+12*a)/sp.pi}
    assert sp.simplify((5*b1+2*b2).subs(coeff)-trace_coeff) == 0
    temp = (h+b/2).subs(shape).subs(r, 2*M)
    assert sp.factor(temp-(5*b1+2*b2)/(48*M**2)) == 0
    scalar_fields = {a: sp.Rational(1, 360), c: sp.Rational(1, 120)}
    delta_trace = 12*(c-a)/(5*sp.pi)
    delta_far = 4*c/sp.pi
    ratio = sp.simplify((delta_far/delta_trace).subs(scalar_fields))
    assert ratio == sp.Rational(5, 2)
    print("conformal scalar far-field/trace area ratio", ratio,
          "matched radial coefficients", [v.subs(scalar_fields) for v in coeff.values()])


if __name__ == "__main__":
    finite_null_cut()
    newton_threshold()
    flow_stability()
    reflection_test()
    anisotropic_data()
    exterior_response()
