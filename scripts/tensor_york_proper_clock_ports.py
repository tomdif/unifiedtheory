"""Recover the metric seen by a canonical probe and compare two proper-clock laws."""

from itertools import product

import numpy as np
from scipy.integrate import quad
from scipy.special import j0, j1, jn_zeros


def sparse_oscillators(count=4, cutoff=5):
    from scipy.sparse import coo_matrix
    states = [s for s in product(range(cutoff+1), repeat=count) if sum(s)<=cutoff]
    index = {s: i for i, s in enumerate(states)}
    xs, ps = [], []
    for j in range(count):
        rows, cols, values = [], [], []
        for i, s in enumerate(states):
            if s[j]:
                neighbor = list(s)
                neighbor[j] -= 1
                rows.append(index[tuple(neighbor)])
                cols.append(i)
                values.append(np.sqrt(s[j]))
        a = coo_matrix((values, (rows, cols)), shape=(len(states),len(states))).tocsr()
        xs.append((a+a.T)/np.sqrt(2))
        ps.append((a-a.T)/(1j*np.sqrt(2)))
    return xs, ps, np.array([sum(s)<=1 for s in states])


def comm(left, right):
    return left @ right - right @ left


def metric_check():
    from scipy.sparse import csr_matrix, diags, eye, kron
    rng = np.random.default_rng(101)
    rates = np.array([.76, 1.1, 1.53])
    shapes = rng.normal(size=(3,3,3))*.4 + np.eye(3)
    matrices = shapes @ shapes.transpose(0,2,1) + .4*np.eye(3)
    volumes = np.sqrt(np.linalg.det(matrices))
    inertia = rates/volumes
    stiffness = rates[:,None,None]*volumes[:,None,None]*np.linalg.inv(matrices)
    shift = rng.normal(size=(3,3))*.09
    blocks = np.zeros((3,4,4))
    blocks[:,0,0] = inertia
    blocks[:,1:,1:] = stiffness
    blocks[:,0,1:] = blocks[:,1:,0] = shift
    x, p, low = sparse_oscillators()
    size = len(low)
    ports = [p[0], *(q-x[0] for q in x[1:])]
    kicks = [-x[0], *p[1:]]
    g = rng.normal(size=(3,3))
    slow = csr_matrix(g+g.T)
    # Include tunneling between different lapse and stiffness eigenvalues.
    H = kron(slow, eye(size), format='csr').astype(complex)
    for i in range(4):
        for j in range(4):
            H += kron(diags(blocks[:,i,j]), ports[i]@ports[j], format='csr')/2
    kick = [kron(eye(3), v, format='csr') for v in kicks]
    keep = np.tile(low,3)
    errors = []
    read = np.empty_like(blocks)
    for i in range(4):
        for j in range(i+1):
            hessian = -comm(kick[i], comm(kick[j], H))
            proper = kron(diags(blocks[:,i,j]), eye(size), format='csr')
            errors.append(np.linalg.norm((hessian-proper)[keep][:,keep].toarray()))
            read[:,i,j] = read[:,j,i] = hessian.diagonal().real[::size]
    a = read[:,0,0]
    k = read[:,1:,1:]
    lapse = (a*np.linalg.det(k))**.25
    inferred_metric = (lapse**2/a)[:,None,None]*np.linalg.inv(k)
    np.testing.assert_allclose(lapse, rates, atol=1e-12)
    np.testing.assert_allclose(inferred_metric, matrices, atol=1e-12)
    np.testing.assert_allclose(read[:,0,1:], shift, atol=1e-12)
    assert max(errors) < 1e-11
    print(f"10 Hessian entries, moving 3-state geometry, max low-sector error {max(errors):.2e}")
    print(f"lapse {lapse}, metric error {np.max(abs(inferred_metric-matrices)):.2e}")
    mixture = np.array([.22,.42,.36])
    early = ((mixture@a)*np.linalg.det(np.tensordot(mixture,k, axes=1)))**.25
    exact = mixture@rates
    print(f"mean measured lapse {exact:.8f}, determinant of averaged probe ports {early:.8f}")
    assert abs(early-exact) > .01


def clock_pair():
    # A Bessel standing wave gives two exact symmetry lines of freely falling clocks.
    start = jn_zeros(0,1)[0]
    end = start + 1.6
    amplitude = 1.1
    coupling = .7
    def shape(t,z):
        return amplitude*j0(t)*np.cos(z)
    def log_rod(t,z):
        def density(s):
            return s*amplitude**2*((j1(s)*np.cos(z))**2 + (j0(s)*np.sin(z))**2)
        return (-np.log(t/start)+quad(density,start,t)[0])/4
    assert abs(shape(start,0)) < 2e-14
    for name,z in [('node',np.pi/2),('antinode',0.)]:
        def lapse(t, lam):
            return np.exp(log_rod(t,z) + lam*shape(t,z)**2)
        times = [quad(lambda t: lapse(t,lam), start, end, epsabs=1e-12)[0]
                 for lam in (0.,coupling)]
        p = shape(end,z)
        # Acceleration of a scalar initially constant down the longitudinal rod.
        raw = np.exp(np.array([-p,p])) / end
        def measured(timing):
            return raw*timing**2
        readings = measured(lapse(end,coupling))
        inferred = np.sqrt(end*np.sqrt(np.prod(readings)))
        np.testing.assert_allclose(inferred,lapse(end,coupling),atol=1e-13)
        np.testing.assert_allclose(np.log(readings[1]/readings[0])/2,p,atol=1e-13)
        print(f"{name}: proper elapsed times {times[0]:.9f}, {times[1]:.9f}, "
              f"fractional change {times[1]/times[0]-1:.6f}")
        if name == 'node':
            np.testing.assert_allclose(*times, atol=1e-12)
        else:
            assert times[1]>1.04*times[0]


if __name__ == "__main__":
    metric_check()
    clock_pair()
