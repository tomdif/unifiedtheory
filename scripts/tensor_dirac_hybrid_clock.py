"""A causal three-flavor hopping model in which local mass mixing changes matter shear."""

import numpy as np
from numpy.polynomial.legendre import leggauss


PAULI = [np.array([[0, 1], [1, 0]]), np.array([[0, -1j], [1j, 0]]), np.diag([1, -1])]
ALPHA = [np.kron(PAULI[0], p) for p in PAULI]
BETA = np.kron(PAULI[2], np.eye(2))
WILSON = np.kron(np.kron(PAULI[1], np.eye(2)), np.eye(3))
LIGHT, HEAVY, C, D = 1., 2., .8, .6
W = np.ones(3) / np.sqrt(3)
T = np.array([1., -1., 0.]) / np.sqrt(2)
SPEEDS = C + D * np.eye(3)
HOP = np.array([np.kron(a, np.diag(v)) for a, v in zip(ALPHA, SPEEDS)])
MASS_PRIME = (LIGHT-HEAVY) * (np.outer(W,T) + np.outer(T,W))
VERTEX = np.kron(BETA, MASS_PRIME)
FLAVOR_CHARGE = np.diag([1.,-1.,0.])
DENSITY = np.kron(np.eye(4), FLAVOR_CHARGE)


def hamiltonian(p, h=0., a=0., heavy=HEAVY):
    w = W * np.cos(h) + T * np.sin(h)
    mass = heavy * np.eye(3) + (LIGHT-heavy) * np.outer(w,w)
    s = np.sin(a*p) / a if a else p
    result = np.einsum("...i,ijk->...jk", s, HOP) + np.kron(BETA, mass)
    if a:
        wilson = 2 * (np.sin(a*p/2)**2).sum(axis=-1) / a
        result += wilson[...,None,None] * WILSON
    return result


def dispersion_check():
    ratio = 2*LIGHT / (LIGHT+HEAVY)
    def exact_speed(h):
        weights = (W * np.cos(h) + T * np.sin(h))**2
        return (C+D*weights)**2 + ratio*D**2*weights*(1-weights)

    def measured_speed(h):
        # The spin degeneracy of the light doublet does not split at this order.
        def slope(p):
            e = np.linalg.eigvalsh(hamiltonian(p * np.eye(3),h,a=.047))[:,6]
            return (e**2-LIGHT**2)/p**2
        return (4*slope(.008)-slope(.016))/3
    np.testing.assert_allclose(measured_speed(.11), exact_speed(.11), atol=1e-8)
    gain = ((exact_speed(.0001)-exact_speed(-.0001))/(.0004*exact_speed(0)))[0]
    print(f"Light c²={exact_speed(0)[0]:.8f}, plus strain g={gain:.8f}")


def transitions(h, vertex=VERTEX):
    levels, rotations = np.linalg.eigh(h)
    r = np.abs(levels)
    v = rotations.conj().swapaxes(-1,-2) @ vertex @ rotations
    gaps = r[..., :, None] + r[..., None, :]
    total = np.sum(np.abs(v)**2 / (2*r[..., :, None]*r[..., None, :]*gaps), axis=(-2,-1))
    fermion = 4 * np.sum(np.abs(v[...,:6,6:])**2/gaps[...,:6,6:]**3, axis=(-2,-1))
    return total, fermion


def continuum_slope(n):
    components = SPEEDS * n
    speeds = np.linalg.norm(components,axis=1)
    directions = components / speeds[:,None]
    sums = speeds[:,None] + speeds[None,:]
    total = np.sum(2 * MASS_PRIME**2 / (speeds[:,None]*speeds[None,:]*sums))
    fermion = np.sum(4 * MASS_PRIME**2 * (1+directions@directions.T) / sums**3)
    return np.array([total,fermion])


def zone_inertia(a, heavy=HEAVY, density=False):
    # Rays through all six square faces of the full zone. The analytic
    # angular coefficient uses exactly the same cubature to isolate the radial limit.
    nodes, weights = leggauss(8)
    radial_nodes, radial_weights = leggauss(4)
    low, high = -11., np.log(np.pi/a)
    u, du = [], []
    edges = np.linspace(low, high, int(np.ceil(high-low))+1)
    for l,r in zip(edges, edges[1:]):
        u.extend((l+r+(r-l)*radial_nodes)/2)
        du.extend((r-l)*radial_weights/2)
    radius = np.exp(u)
    measure = radius**3*np.array(du)
    result = np.zeros(2)
    slope = np.zeros(2)
    for axis in range(3):
        for sign in (-1,1):
            for y,wy in zip(nodes, weights):
                for z,wz in zip(nodes, weights):
                    ray = np.roll([sign,y,z],axis)
                    n = ray / np.linalg.norm(ray)
                    scale = (heavy-LIGHT) / (HEAVY-LIGHT)
                    vertex = DENSITY if density else scale*VERTEX
                    total, fermion = transitions(hamiltonian(radius[:,None]*ray,a=a,heavy=heavy),
                                                 vertex)
                    weight = wy*wz/(2*np.pi)**3
                    result += weight*np.array([measure@total,measure@fermion])
                    if density:
                        speeds = np.linalg.norm(SPEEDS*n,axis=1)
                        leading = [np.sum(np.diag(FLAVOR_CHARGE)**2/speeds**3),0.]
                    else:
                        leading = scale**2*continuum_slope(n)
                    slope += weight*np.asarray(leading)/np.linalg.norm(ray)**3
    return result, slope


def refined_continuum_slope(degree):
    nodes, weights = leggauss(degree)
    integral = np.zeros(2)
    for axis in range(3):
        for y,wy in zip(nodes,weights):
            for z,wz in zip(nodes,weights):
                ray = np.roll([1,y,z],axis)
                r = np.linalg.norm(ray)
                integral += 2*wy*wz*continuum_slope(ray/r) / (2*np.pi*r)**3
    return integral


def closing_flavor_gap():
    for delta in (.1,.03,.01,.003,.001):
        ratio = 2*LIGHT / (2*LIGHT+delta)
        c2 = (C+D/3)**2 + ratio*D**2*2/9
        leading = 2/np.sqrt(6)*(2*D*(C+D/3)+ratio*D**2/3)/(2*c2)
        def gain(p):
            h = hamiltonian(np.array([p,0.,0.]),heavy=LIGHT+delta)
            e, vectors = np.linalg.eigh(h)
            light = vectors[:,6:8]
            derivative = (np.trace(light.conj().T @ VERTEX @ light).real/2
                          * delta/(HEAVY-LIGHT))
            return abs(e[6]*derivative/(c2*p**2))
        infrared, fixed = gain(delta/4), gain(.55)
        print(f"Flavor splitting {delta:.3f}: g_IR={leading:.6f}, "
              f"g(p=δ/4)={infrared:.6f}, g(p=.55)={fixed:.6f}")
    assert abs(infrared-leading) < .001 and fixed < .005
    limit = None
    for a in (1.e-3,1.e-5,1.e-8):
        log = np.log(1/a)
        inertia, slope = zone_inertia(a, LIGHT+1/np.sqrt(log))
        limit = slope*log
        print(f"δ=1/√log(1/a), a={a:g}: total inertia {inertia[0]:.8f}, "
              f"expected limit on angular mesh {limit[0]:.8f}")
    assert abs(inertia[0]/limit[0]-1) < .12


def causal_flavor_density():
    proj = np.outer(W,W)
    resolvent = proj/(2*LIGHT) + (np.eye(3)-proj)/(HEAVY+LIGHT)
    charge_w = FLAVOR_CHARGE @ W
    delta = HEAVY-LIGHT
    c2 = (C+D/3)**2 + (2*LIGHT/(LIGHT+HEAVY))*D**2*2/9
    predicted = []
    for speeds in SPEEDS:
        cj = np.diag(speeds)
        x = resolvent @ cj @ W
        predicted.append(LIGHT/c2*(-2*charge_w@cj@x/delta + x@FLAVOR_CHARGE@x))
    def particle_hole_gain(p):
        block = hamiltonian(p*np.eye(3),a=.046)
        charge_conjugate = np.kron(np.kron(PAULI[0],np.eye(2)),np.eye(3))
        np.testing.assert_allclose(charge_conjugate@(block+.12*DENSITY)@charge_conjugate,
                                   -(hamiltonian(-p*np.eye(3),a=.046)-.12*DENSITY),atol=1e-13)
        e, u = np.linalg.eigh(block)
        shift = np.diagonal(u.conj().swapaxes(-1,-2) @ DENSITY @ u,
                            axis1=-2,axis2=-1).real
        particle = np.mean(e[:,6:8]*shift[:,6:8],axis=1)/(p**2*c2)
        hole = np.mean(e[:,4:6]*shift[:,4:6],axis=1)/(p**2*c2)
        return particle, hole
    pos, neg = particle_hole_gain(.001)
    np.testing.assert_allclose(pos,predicted,atol=7e-7)
    np.testing.assert_allclose(neg,-pos,atol=1e-8)
    print("Density derivative normalized by 2c², particle / hole:",pos,neg)
    pos, neg = particle_hole_gain(.55)
    print(f"Fixed p=.55 density gain along x: particle {pos[0]:.8f}, hole {neg[0]:.8f}")
    previous = None
    for a in (.04,.01,.0025,.000625):
        value, expected = zone_inertia(a,density=True)
        if previous is not None:
            slope = (value[0]-previous[0])/np.log(4)
            print(f"Density a={a:.6f}, fermion I={value[1]:.8f}, combined log slope={slope:.8f}")
        previous = value
    np.testing.assert_allclose(slope,expected[0],rtol=8e-4)
    assert value[1] > .001


if __name__ == "__main__":
    dispersion_check()
    previous = None
    for spacing in (.04, .01, .0025, .000625):
        inertia, expected = zone_inertia(spacing)
        if previous is not None:
            measured = (inertia-previous)/np.log(4)
            print(f"a={spacing:.6f}, total and fermion log slopes {measured}")
        previous = inertia
    print("Single Wilson cone predicted log slopes on the same angular mesh:", expected)
    np.testing.assert_allclose(measured,expected,rtol=3e-4,atol=1e-5)
    refined = refined_continuum_slope(32)
    np.testing.assert_allclose(refined,refined_continuum_slope(24),atol=1e-8)
    print("Angular-refined continuum slopes:",refined)
    closing_flavor_gap()
    causal_flavor_density()
