"""Measure a compact Cartan one-form and oriented ring energy in gapped dimers."""

from functools import reduce
from math import factorial, prod

import numpy as np
from scipy.linalg import eigh, expm
from scipy.integrate import solve_ivp
from scipy.sparse import bmat, csr_matrix, eye, kron
from scipy.sparse.linalg import eigsh, expm_multiply


sigma = np.array([[[0, 1], [1, 0]], [[0, -1j], [1j, 0]], [[1, 0], [0, -1]]])
identity = np.eye(2)
singlet = np.array([0., 1., -1., 0.])/np.sqrt(2)


def dimer(b):
    r2 = b @ b
    return ((3+r2)*np.eye(4)/4 + (1-r2)*sum(np.kron(s, s) for s in sigma)/4
            - sum(bi*(np.kron(s, identity) - np.kron(identity, s))/2
                  for bi, s in zip(b, sigma)))


def state(b, g):
    eig, vec = eigh(dimer(b))
    x = vec[:, 0]
    x *= np.exp(-1j*np.angle(singlet @ x))
    np.testing.assert_allclose(eig, [0, 1, 1, 1+b@b], atol=2e-14)
    return np.kron(g, identity) @ x


def rotation(v):
    return expm(-.5j * np.einsum("a,aij->ij", v, sigma))


def moment(b):
    return b/(1+np.dot(b, b))


def berry():
    rng = np.random.default_rng(42)
    eps = 1e-5
    errors = []
    for _ in range(8):
        b, x, y, v, w, start = rng.normal(size=(6, 3))*.43
        b /= max(1., np.linalg.norm(b)/.9)
        g = rotation(start)
        reference = state(b, g)
        def tangent(db, angular):
            return (state(b+eps*db, g @ rotation(eps*angular))
                    - state(b-eps*db, g @ rotation(-eps*angular)))/(2*eps)
        first, second = tangent(x, v), tangent(y, w)
        scale = 1+b@b
        dm = np.eye(3)/scale - 2*np.outer(b, b)/scale**2
        curvature = (dm@x)@w-(dm@y)@v-moment(b)@np.cross(v, w)
        errors.extend([abs(1j*np.vdot(reference, first) - moment(b)@v),
                       abs(-2*np.imag(np.vdot(first, second))-curvature)])
    assert max(errors) < 1e-9
    print(f"Dimer Berry one- and two-form residual: {max(errors):.2e}")


def state_transport_and_collective_test():
    rng = np.random.default_rng(931)
    worst = 0.
    for _ in range(10):
        b = rng.normal(size=3)
        b *= rng.uniform(.1, .6)/np.linalg.norm(b)
        g = rotation(rng.normal(size=3))
        psi = state(b, g)
        corr = np.array([[np.vdot(psi, np.kron(i, j)@psi).real for j in sigma] for i in sigma])
        wanted = np.array([[np.trace(i@g@j@g.conj().T).real/2 for j in sigma] for i in sigma])
        m = -corr
        eigen, vec = eigh(m.T@m)
        observed = m @ (vec/np.sqrt(eigen)) @ vec.T
        worst = max(worst, np.max(abs(wanted-observed)))
    assert worst < 1e-12
    print(f"State-only adjoint link recovery residual: {worst:.2e}")

    # Small local polynomial example of the distinct-copy quantization. The
    # symmetric K-copy space is represented exactly in number coordinates.
    x = np.kron(sigma[0]/2, identity)
    y = np.kron(sigma[1], sigma[2])
    probes = [x, y, np.kron(sigma[2], identity)]
    psi = state(np.array([.36, -.29, .17]), rotation([.3, -.7, .55]))
    def mean_flow(t, v):
        return -1j*(np.vdot(v, y@v).real*x + np.vdot(v, x@v).real*y)@v
    end = .65
    exact = solve_ivp(mean_flow, (0, end), psi, rtol=1e-11, atol=1e-13)
    target = np.array([np.vdot(exact.y[:, -1], op@exact.y[:, -1]).real for op in probes])
    errors = []
    for count in (4, 8, 16):
        occupations = [(i, j, k, count-i-j-k) for i in range(count+1)
                       for j in range(count-i+1) for k in range(count-i-j+1)]
        index = {occ: i for i, occ in enumerate(occupations)}
        def summed(op):
            rows, cols, values = [], [], []
            for j, occ in enumerate(occupations):
                for first, last in zip(*np.nonzero(op)):
                    if not occ[last]:
                        continue
                    moved = list(occ)
                    moved[last] -= 1
                    factor = np.sqrt(occ[last]*(moved[first]+1))
                    moved[first] += 1
                    rows.append(index[tuple(moved)])
                    cols.append(j)
                    values.append(factor*op[first, last])
            return csr_matrix((values, (rows, cols)), shape=(len(index), len(index)))
        observables = [summed(op) for op in probes]
        sx, sy = observables[:2]
        h = (sx@sy + sy@sx - summed(x@y+y@x))/(2*(count-1))
        init = np.array([np.sqrt(factorial(count)/prod(factorial(i) for i in occ))
                         * np.prod(psi**np.array(occ)) for occ in occupations])
        dpsi = mean_flow(0, psi)
        for probe, observable in zip(probes, observables):
            derivative = 1j*np.vdot(init, (h@observable-observable@h)@init)/count
            np.testing.assert_allclose(derivative, 2*np.vdot(dpsi, probe@psi).real, atol=2e-12)
        final = expm_multiply((-1j*end)*h, init)
        values = np.array([np.vdot(final, op@final).real/count for op in observables])
        errors.append(np.max(np.abs(values-target)))
    assert errors[2] < .7*errors[1] < .49*errors[0]
    print(f"Autonomous polynomial, K=4,8,16 fixed-time local errors: {np.array(errors)}")


def exchange(i, j):
    columns = np.arange(64)
    bits = (columns[:, None] >> np.arange(5, -1, -1)) & 1
    bits[:, [i, j]] = bits[:, [j, i]]
    rows = bits @ (1 << np.arange(5, -1, -1))
    return csr_matrix((np.ones(64), (rows, columns)), shape=(64, 64))


def ring():
    ba, bb, bc = np.array([[.4, 0, 0], [0, .36, 0], [0, 0, 0]])
    bare = sum(reduce(np.kron, [dimer(b) if i == j else np.eye(4)
                                for i in range(3)]) for j, b in enumerate((ba, bb, bc)))
    blank = csr_matrix(bare - eigh(bare, eigvals_only=True)[0] * np.eye(64))
    sx, sy = rotation([1.1, 0, 0]), rotation([0, 1.0, 0])
    gates = [sx, sy, sx.conj().T, sy.conj().T]
    loop = reduce(np.matmul, reversed(gates))
    u = np.real([.5j*np.trace(s@loop) for s in sigma])
    target = 4*np.cross(moment(ba), moment(bb))@u
    flat_gates = gates[:3] + [reduce(np.matmul, reversed(gates[:3])).conj().T]
    cycle = exchange(0, 4) @ exchange(2, 4)
    delta = 2.
    initial = np.zeros(7*64, dtype=complex)
    initial[:64] = reduce(np.kron, [state(b, identity) for b in (ba, bb, bc)])

    def energy(t, transport):
        block = [[None]*7 for _ in range(7)]
        block[0][0] = blank
        for i in range(1, 7):
            block[i][i] = delta*eye(64)
        for route, perm, sign in (([0, 1, 2, 3, 0], cycle, 1),
                                  ([0, 4, 5, 6, 0], cycle.T, -1)):
            for step, (i, j) in enumerate(zip(route, route[1:])):
                gate = kron(eye(16), kron(transport[step], identity), format="csr")
                if step == 0:
                    gate = gate @ perm
                if step == 3:
                    gate = sign*gate
                block[j][i] = t*gate
                block[i][j] = t*gate.conj().T
        h = bmat(block, format="csr")
        return eigsh(h, k=1, which="SA", v0=initial, tol=1e-13,
                     return_eigenvectors=False)[0]

    errors = []
    for t in (.15, .075, .0375):
        observed = -delta**3*(energy(t, gates)-energy(t, flat_gates))/t**4
        errors.append(abs(observed-target))
    assert errors[2] < .3*errors[1] < .09*errors[0] and errors[-1] < .01*abs(target)
    print(f"Full 448-state lowest-level response {observed:.8f}, signed prediction {target:.8f}; "
          f"errors at three hopping strengths {np.array(errors)}")


if __name__ == "__main__":
    berry()
    ring()
    state_transport_and_collective_test()
