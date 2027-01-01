"""Three native one-capacity cells with positive longitudinal rod springs."""
from itertools import permutations

import numpy as np
import scipy.linalg as la
import sympy as sy
from scipy.integrate import solve_ivp
from scipy.optimize import root


def slot(matrix,site):
    factors = [np.eye(3) for _ in range(3)]
    factors[site] = matrix
    return np.kron(np.kron(factors[0],factors[1]),factors[2])


def quadrature(vector):
    matrix = np.zeros((3,3),dtype=vector.dtype)
    matrix[0,1:] = matrix[1:,0] = vector/np.sqrt(2)
    return matrix


def molecule(angles,gain):
    h = sum(slot(np.diag([0.,1.,1.]),i) for i in range(3))
    h = h.astype(np.result_type(*angles,float))
    for i in range(3):
        j = (i+1)%3
        left = np.array([np.cos(angles[i]/2),np.sin(angles[i]/2)])
        right = np.array([np.cos(angles[j]/2),-np.sin(angles[j]/2)])
        bond = slot(quadrature(left),i)+slot(quadrature(right),j)
        h += gain*(bond@bond)/2
    return h


def vacuum(angles,gain):
    return la.eigvalsh(molecule(angles,gain),subset_by_index=[0,0])[0]


def calibration(gain):
    angles = np.full(3,np.pi/3)
    eigen,basis = la.eigh(molecule(angles,gain))
    derivatives = []
    for i in range(3):
        step = angles.astype(complex)
        step[i] += 1e-20j
        derivatives.append(basis[:,0]@(molecule(step,gain).imag/1e-20)@basis[:,0])
    np.testing.assert_allclose(derivatives,derivatives[0],atol=1e-15)
    return eigen[0],eigen[1]-eigen[0],derivatives[0]


def series():
    angles = np.array([.81,1.13,1.42])
    h0 = molecule(angles,0)
    perturbation = molecule(angles,1)-h0
    energy = np.diag(h0)
    vector = np.zeros(27)
    vector[0] = 1
    first = vector@perturbation@vector
    correction = np.zeros_like(vector)
    correction[1:] = -(perturbation@vector)[1:]/energy[1:]
    second = vector@perturbation@correction
    third = correction@(perturbation-first*np.eye(27))@correction
    expected = 3*np.prod(np.cos(angles))/16-np.sum(np.sin(angles)**2)/32
    np.testing.assert_allclose([first,second,third],[1.5,-.375,expected],atol=2e-15)
    for perm in permutations(angles):
        np.testing.assert_allclose(vacuum(perm,.2),vacuum(angles,.2),atol=2e-15)
    for gain in (.05,.2,.5,1.):
        base,gap,slope = calibration(gain)
        print(f"g={gain:g}  blank={base:.10f}  gap={gap:.8f}  angle derivative={slope:.10g}")


def exact_calibration():
    # Local basis is the blank and the two port states with overlap y.
    # Matrices in this oblique basis represent precisely the same operator.
    y,energy = sy.symbols('y E')
    plus = sy.Matrix([[0,1,y],[1,0,0],[0,0,0]])
    minus = sy.Matrix([[0,y,1],[0,0,0],[1,0,0]])
    def embed(matrix,i):
        factors = [sy.eye(3) for _ in range(3)]
        factors[i] = matrix
        return sy.kronecker_product(*factors)
    h = sy.zeros(27)
    for i in range(3):
        bond = embed(plus,i)+embed(minus,(i+1)%3)
        h += embed(sy.diag(0,1,1),i)+bond**2/8
    basis = sy.zeros(27,4)
    def row(labels):
        return 9*labels[0]+3*labels[1]+labels[2]
    reps = [(0,0,0),(1,1,0),(1,2,0),(2,1,0)]
    basis[0,0]=1
    for j,edge in enumerate(reps[1:],1):
        for state in ([edge,(2,2,0)] if j==1 else [edge]):
            for i in range(3):
                basis[row(state[i:]+state[:i]),j]=1
    reduced = (h*basis)[[row(z) for z in reps],:]
    assert (h*basis-basis*reduced).applyfunc(sy.expand)==sy.zeros(27,4)
    polynomial = sy.Poly(reduced.charpoly(energy).as_expr(),energy)
    p = sy.expand(4096*polynomial.as_expr())
    eq = sy.Rational(1,2)
    lo,hi = sy.Rational(652,1000),sy.Rational(654,1000)
    flat = p.subs(y,eq)
    assert flat.subs(energy,lo)>0>flat.subs(energy,hi)
    # Rational interval bounds by Taylor expansion at the lower endpoint.
    def interval(poly):
        coeff = sy.Poly(poly.subs(y,eq).subs(energy,energy+lo),energy)
        widths = [c*(hi-lo)**j[0] for j,c in coeff.terms() if j[0]]
        center = coeff.eval(0)
        return center+sum(min(0,v) for v in widths),center+sum(max(0,v) for v in widths)
    assert interval(p.diff(energy))[1]<0 and interval(p.diff(y))[0]>0
    print("Isolated root in (0.652,0.654), rational derivative sign certificate")
    print("Flat polynomial:",sy.factor(flat),"; cosine derivative:",sy.factor(p.diff(y).subs(y,eq)))


def turning_ring(turns):
    """One real two-component spring on each of the three bonds."""
    letters = [quadrature(n) for n in np.eye(2)]
    h = sum(slot(np.diag([0.,1.,1.]),i) for i in range(3))
    for i,turn in enumerate(turns):
        j = (i+1)%3
        rotation = np.array([[np.cos(turn),-np.sin(turn)],[np.sin(turn),np.cos(turn)]])
        for a,q in enumerate(letters):
            difference = slot(q,i)-slot(sum(rotation[a,b]*p for b,p in enumerate(letters)),j)
            h += difference@difference/8
    return h


def turning_spectrum(theta):
    """Three-state block at gain 1/4 in symmetric gauge."""
    z = np.exp(1j*theta/3)
    mat = np.diag([.75,2.5,2.5]).astype(complex)
    for i,j,t in ((0,1,np.sqrt(3)/8),(1,2,.25),(2,0,np.sqrt(3)/8)):
        mat[i,j],mat[j,i] = -t*z,-t*z.conjugate()
    return la.eigvalsh(mat)


def turning_cost(theta):
    # Evaluate the root shift through the characteristic polynomial to
    # avoid subtracting nearly equal eigenvalues in a Ricci-flat metric.
    blank = 1.5-np.sqrt(42)/8
    _,second,third = turning_spectrum(theta)
    return (3/64)*np.sin(theta/2)**2/((second-blank)*(third-blank))


def turning_calibration():
    return (3/256)/((np.sqrt(42)/4)*(5/4+np.sqrt(42)/8))


def uniform_turn_susceptibility():
    """Retarded response of the full ring to a uniform time-dependent twist."""
    ports = [[slot(quadrature(n), i) for n in np.eye(2)] for i in range(3)]
    derivative = np.zeros((27, 27))
    contact = np.zeros_like(derivative)
    for i, (qx, qy) in enumerate(ports):
        rx, ry = ports[(i+1) % 3]
        derivative += (qx @ ry - qy @ rx)/12
        contact += (qx @ rx + qy @ ry)/36
    energies, vectors = la.eigh(turning_ring(np.zeros(3)))
    ground = vectors[:, 0]
    gaps = energies[1:] - energies[0]
    weights = abs(vectors[:, 1:].T @ derivative @ ground)**2
    gap = 1.25+np.sqrt(42)/8
    in_band = abs(gaps-gap) < 1e-12
    weight = weights[in_band].sum()
    assert weights[~in_band].sum() < 1e-28 and weight > .001
    local = ground @ contact @ ground
    assert abs(local-2*weight/gap-2*turning_calibration()) < 5e-15
    for freq in (.12, -.53, .81):
        z = freq+1e-3j
        full = local + weights @ (1/(z-gaps)-1/(z+gaps))
        pole = local-2*gap*weight/(gap**2-z**2)
        assert abs(full-pole) < 1e-14
    print(f"Uniform-turn transition gap {gap:.9f}, spectral weight {weight:.9f}, "
          f"zero-frequency stiffness {local-2*weight/gap:.9f}")


def path_sum_test():
    blank = 1.5-np.sqrt(42)/8
    for turns in ((.2,.3,-.5),(1.1,.26,.77),(-2.1,1.15,-.86),(np.pi,.24,-.24)):
        full = la.eigvalsh(turning_ring(turns))
        theta = sum(turns)
        block = turning_spectrum(theta)
        np.testing.assert_allclose(full[0],block[0],atol=5e-15)
        np.testing.assert_allclose(full[0]-blank,turning_cost(theta),atol=5e-15)
        assert full[1]>=1-1e-13
    assert turning_cost(.2)+turning_cost(.3)+turning_cost(-.5)>.0001
    np.testing.assert_allclose(turning_cost(1e-5)/1e-10,turning_calibration(),rtol=1e-9)
    print("Positive turning-ring coefficient",turning_calibration(),"; cancelling finite turns give zero")


def collar_angles(rates,h):
    """Shoot spacelike geodesics in -dt² + exp(2 k_i t) dx_i²."""
    rates = np.asarray(rates)
    origin = np.zeros(3)
    def shoot(point,speed):
        def rhs(_,state):
            t = state[0]
            v = state[3:]
            acceleration = np.r_[-(rates*np.exp(2*t*rates))@v[1:]**2,
                                 -2*v[0]*rates*v[1:]]
            return np.r_[v,acceleration]
        solution = solve_ivp(rhs,(0,h),np.r_[point,speed],method="DOP853",rtol=2e-13,atol=2e-15)
        assert solution.success
        return np.split(solution.y[:,-1],2)
    left,vl = shoot(origin,np.array([0.,1.,0.]))
    right,vr = shoot(origin,np.array([0.,.5,np.sqrt(3)/2]))
    fitted = root(lambda velocity: (shoot(left,velocity)[0]-right)/h,(right-left)/h,
                  tol=1e-11)
    assert np.linalg.norm(shoot(left,fitted.x)[0]-right)<2e-13
    _,edge_end = shoot(left,fitted.x)
    def angle(point,v,w):
        metric = np.r_[-1,np.exp(2*point[0]*rates)]
        return np.arccos((v*metric)@w/np.sqrt(((v*metric)@v)*((w*metric)@w)))
    return np.array([np.pi/3,angle(left,-vl,fitted.x),angle(right,-vr,-edge_end)])


def curvature():
    gain = .5
    blank,_,slope = calibration(gain)
    for rates in ((.6,.9),(.6,-.9),(.6,0.)):
        errors = []
        for h in (.24,.12,.06,.03):
            angles = collar_angles(rates,h)
            measure = (vacuum(angles,gain)-blank)/(slope*np.sqrt(3)*h**2/4)
            errors.append(abs(measure-np.prod(rates)))
        if np.prod(rates):
            assert max(np.array(errors[1:])/errors[:-1])<.30
        else:
            assert max(errors)<1e-8
        print(f"Collar {rates}: curvature reading {measure:.8f}, expected {np.prod(rates):.6f}")
    for sectional in (-1.,1.):
        errors = []
        for h in (.32,.16,.08,.04):
            cosine = np.cos(h) if sectional>0 else np.cosh(h)
            angles = np.full(3,np.arccos(cosine/(1+cosine)))
            measured = (vacuum(angles,gain)-blank)/(slope*np.sqrt(3)*h*h/4)
            errors.append(abs(measured-sectional))
        assert max(np.array(errors[1:])/errors[:-1])<.30
        print(f"Static spatial triangle: measured {measured:.8f}, expected {sectional:+g}")


if __name__=='__main__':
    series()
    exact_calibration()
    path_sum_test()
    uniform_turn_susceptibility()
    curvature()
