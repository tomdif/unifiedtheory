"""Exact tests distinguishing nonlinear GR from interactions invisible through five legs."""

from itertools import combinations, permutations

import numpy as np
import sympy as sp
from scipy.integrate import solve_ivp
from scipy.optimize import brentq


def bracket(a, b):
    return a[0]*b[1]-a[1]*b[0]


def chiral_cubic(a, b, c):
    return (bracket(a,b)*bracket(b,c)*bracket(c,a))**2


def matrix_element(left, right):
    return chiral_cubic(*left[:3])*chiral_cubic(*right[3:])


def momenta(left, right):
    return [a*b.T for a,b in zip(left,right)]


def six_gravitons():
    left = list(map(sp.Matrix, ((1,0),(0,1),(1,1),(1,2),(2,1),(1,-1))))
    right = list(map(sp.Matrix, ((0,0),(0,0),(3,-2),(1,0),(0,1),(-1,2))))
    missing = -sum(momenta(left,right)[2:], sp.zeros(2))
    right[0],right[1] = missing[0,:].T,missing[1,:].T
    p = momenta(left,right)
    assert sum(p, sp.zeros(2)) == sp.zeros(2) and all(q.det() == 0 for q in p)
    for size in (2,3):
        assert all(sum(group, sp.zeros(2)).det() != 0 for group in combinations(p,size))
    base = matrix_element(left,right)
    assert base == 4
    # Little-group factors must be independent for all six legs.
    weights = sp.symbols("w:6", nonzero=True)
    scaled_left = [w*a for w,a in zip(weights,left)]
    scaled_right = [b/w for w,b in zip(weights,right)]
    scaling = sp.prod(weights[:3])**4/sp.prod(weights[3:])**4
    assert sp.cancel(matrix_element(scaled_left,scaled_right)-base*scaling) == 0
    for group in (left[:3],right[3:]):
        assert all(chiral_cubic(*perm) == chiral_cubic(*group) for perm in permutations(group))
    # Good Einstein [1,4> shift: the contact has a boundary term at infinity.
    z = sp.symbols("z")
    shifted_left,shifted_right = left.copy(),right.copy()
    shifted_right[0] -= z*right[3]
    shifted_left[3] += z*left[0]
    shifted = momenta(shifted_left,shifted_right)
    assert sum(shifted,sp.zeros(2)).applyfunc(sp.expand) == sp.zeros(2)
    assert matrix_element(shifted_left,shifted_right) == base
    # A positive-kinetic massive scalar exchanged between the two cubic
    # Weyl currents generates this local interaction below its mass.
    channel = sum(shifted[:3],sp.zeros(2)).det().expand()
    mass2, scale = sp.symbols("mass2 scale", positive=True)
    assert sp.degree(channel,z) == 1
    exchange = base/(mass2-channel)
    pole = sp.solve(mass2-channel,z)[0]
    assert sp.limit(exchange,z,sp.oo) == 0
    assert sp.simplify(-sp.residue(exchange/z,z,pole)-exchange.subs(z,0)) == 0
    low_energy = base*scale**12/(mass2-scale**2*channel)
    assert sp.simplify(sp.limit(low_energy/scale**12, scale, 0)-base/mass2) == 0
    print("Massive exchange invariant =", channel, "; local coefficient =",base/mass2)
    # A momentum-conserving soft family: scale both spinors on leg 6, then
    # solve dotted spinors on legs 1 and 2 again to conserve momentum exactly.
    soft_left,soft_right = left.copy(),right.copy()
    soft_left[5] = z*left[5]
    soft_right[5] = z*right[5]
    rem = -sum(momenta(soft_left,soft_right)[2:],sp.zeros(2))
    soft_right[0],soft_right[1] = rem[0,:].T,rem[1,:].T
    assert sum(momenta(soft_left,soft_right),sp.zeros(2)) == sp.zeros(2)
    assert sp.expand(matrix_element(soft_left,soft_right)-base*z**4) == 0
    print("Six on-shell gravitons, all physical channels regular, contact =",
          base,"for every complex shift z; soft momentum z^2 gives",base*z**4)
    # Real 3 -> 3 experiment: unit-energy equilateral beams, outgoing
    # triangle rotated by pi/2. For real momenta |<ij>|^2=|s_ij|.
    root = sp.sqrt(3)/2
    triangle = [(1,0),(-sp.S.Half,root),(-sp.S.Half,-root)]
    real_p = [-sp.Matrix([1,x,y,0]) for x,y in triangle]
    real_p.extend(sp.Matrix([1,-y,x,0]) for x,y in triangle)
    eta = sp.diag(1,-1,-1,-1)
    assert sum(real_p,sp.zeros(4,1)) == sp.zeros(4,1)
    def invariant(group):
        total = sum(group,sp.zeros(4,1))
        return sp.expand(total.dot(eta*total))
    for size in (2,3):
        assert all(invariant(group) != 0 for group in combinations(real_p,size))
    magnitude = sp.prod(abs(invariant(pair)) for tri in (real_p[:3],real_p[3:])
                        for pair in combinations(tri,2))
    assert magnitude == 729
    print("Real equilateral three-to-three contact magnitude at unit energy",magnitude)


def schwarzschild_trace():
    q, omega = sp.symbols("q omega", positive=True)
    chiral_weyl = sp.diag(-2*q,q,q)
    scalar = (chiral_weyl**3).trace()**2
    assert scalar == 36*q**6
    density = omega**4 * scalar.subs(q,q/omega**2)
    correction_trace = -sp.diff(density,omega).subs(omega,1)/2
    assert correction_trace == 144*q**6
    print("Trace of the six-Weyl Euler derivative on Schwarzschild =",correction_trace)
    # Seven of the supplied timelike frames isolate the trace, with arbitrary
    # off-diagonal entries. The sum of the absolute weights propagates error.
    tensor = sp.Matrix(4,4,lambda i,j: sp.Symbol(f"E{min(i,j)}{max(i,j)}"))
    frames = [sp.eye(4)[:,0]]
    for i in (1,2,3):
        for sign in (-1,1):
            frames.append((5*frames[0]+sign*3*sp.eye(4)[:,i])/4)
    eta = sp.diag(-1,1,1,1)
    assert all(frame.dot(eta*frame) == -1 for frame in frames)
    weights = [-sp.Rational(28,3)]+[sp.Rational(8,9)]*6
    estimate = sum(w*frame.dot(tensor*frame) for w,frame in zip(weights,frames))
    assert (estimate-(eta*tensor).trace()).expand() == 0
    error_factor = sum(abs(w) for w in weights)/correction_trace
    assert error_factor == sp.Rational(11,108)/q**6
    print("Seven-diamond trace sensitivity to the isolated coupling", error_factor)


def matter_constraint():
    v, d, xi, jac = sp.symbols("v d alpha J", real=True)
    # d is one component of the spatial scalar gradient in an orthonormal
    # frame; jac=sqrt(q). The Legendre derivatives below keep pi fixed.
    X = (v**2-d**2)/2
    L = jac*(X+xi*X**2)
    momentum = sp.diff(L,v)
    energy = momentum*v-L
    dvdpi = 1/sp.diff(momentum,v)
    dvdd = -sp.diff(momentum,d)*dvdpi
    denergy_dpi = sp.cancel(sp.diff(energy,v)*dvdpi)
    denergy_dd = sp.cancel(sp.diff(energy,d)+sp.diff(energy,v)*dvdd)
    assert denergy_dpi == v and sp.factor(denergy_dpi*denergy_dd-d*momentum) == 0
    speed2 = sp.factor((-sp.diff(L,d,2)/sp.diff(L,v,2)).subs(d,0))
    assert sp.simplify(speed2-(1+xi*v**2)/(1+3*xi*v**2)) == 0
    assert speed2.subs({xi:1,v:1}) == sp.Rational(1,2)
    print("Exact scalar ADM bracket with perturbed-cone speed squared",speed2)


def fixed_volume_ball():
    # Direct geodesic and two Jacobi-field evolutions on the time-symmetric
    # Schwarzschild spatial slice. The meridian and orthogonal directions
    # diagonalize the tidal operator along each geodesic.
    mass, center = 1., 3.
    directions, weights = np.polynomial.legendre.leggauss(32)
    ones, zeros = np.ones_like(directions), np.zeros_like(directions)
    initial = np.r_[center*ones, directions, zeros, ones, zeros, ones, 0.]
    def rhs(_, state):
        r, w, j, dj, k, dk = state[:-1].reshape(6,-1)
        radial_slope = np.sqrt(1-2*mass/r)
        tidal = mass/r**3
        area = 2*np.pi*np.dot(weights,j*k)
        return np.r_[radial_slope*w, radial_slope*(1-w*w)/r,
                     dj, tidal*j, dk, -(2-3*w*w)*tidal*k, area]
    sol = solve_ivp(rhs, (0,.6), initial, method="DOP853", dense_output=True,
                    atol=2e-15, rtol=3e-14, max_step=.025)
    assert sol.success
    fixed_area_coeff = -(mass/center**3)**2/315
    ratios = []
    for ell in (.4,.2,.1):
        euclidean_volume = 4*np.pi*ell**3/3
        radius = brentq(lambda r: sol.sol(r)[-1]-euclidean_volume, .9*ell, 1.1*ell,
                        xtol=5e-16, rtol=1e-15)
        fields = sol.sol(radius)[:-1].reshape(6,-1)
        area_ratio = np.dot(weights, fields[2]*fields[4])/(2*ell**2)
        ratios.append((area_ratio-1)/(fixed_area_coeff*ell**4))
    assert all(abs(b-1)<abs(a-1) for a,b in zip(ratios,ratios[1:])) and abs(ratios[-1]-1)<.002
    print("Geodesic fixed-volume Schwarzschild area deficits / predicted tidal term", ratios)


if __name__ == "__main__":
    six_gravitons()
    schwarzschild_trace()
    matter_constraint()
    fixed_volume_ball()
