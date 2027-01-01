"""Exact TT cubic and weak-field source checks for the six tensor coordinates."""

from itertools import combinations, permutations, product

import numpy as np
import scipy.linalg as la
import scipy.sparse as sparse
import scipy.sparse.linalg as sla
import sympy as sp

from compact_tensor_constraint_audit import stencil_symbols
from holomorphic_tensor_phase_audit import finite_operators, symbol_functions


def twice_connection(d):
    # d[k,i,j] is the k derivative of h_ij.
    return d.transpose(1, 0, 2) + d.transpose(1, 2, 0) - d


def contract(a, left, right):
    # For fixed i, (Gamma_i)^k_l = Gamma^k_il.
    pairs = left.transpose(1, 0, 2)[:, None] @ right.transpose(1, 0, 2)[None, :]
    return np.sum(a * np.trace(pairs, axis1=-2, axis2=-1))


def cubic_residuals(h, d):
    eye = np.eye(3, dtype=object)
    g1 = twice_connection(d)
    raised = np.tensordot(h, g1, axes=(1, 0))
    g2 = twice_connection(d @ h + h @ d) - 2*raised
    four_energy = contract(h, g1, g1) - contract(eye, g1, g2)
    i1 = np.trace(h @ d @ d, axis1=-2, axis2=-1).sum()
    i2 = sum(h[a, b] * np.sum(d[a]*d[b]) for a, b in product(range(3), repeat=2))
    i3 = sum(h[a, b] * np.sum(d[a] * d[:, b, :].T) for a, b in product(range(3), repeat=2))
    assert four_energy == 2*i3-i2
    return np.array([i3-2*i1-i2, four_energy-4*i1-i2], dtype=object)


def triad_check(momenta, polarizations):
    # Exact polarization by inclusion-exclusion. The two Fourier derivatives
    # give a common minus sign on all terms, irrelevant to a zero residual.
    derivatives = [k[:, None, None]*h for k, h in zip(momenta, polarizations)]
    residual = np.zeros(2, dtype=object)
    for count in (1, 2, 3):
        for terms in combinations(range(3), count):
            h = sum(polarizations[i] for i in terms)
            d = sum(derivatives[i] for i in terms)
            residual += (-1)**(3-count) * cubic_residuals(h, d)
    assert residual.tolist() == [0, 0], (momenta, polarizations, residual)


def tensor_basis(k):
    vertical = np.array([0, 0, 1], dtype=object)
    t = np.array([-k[1], k[0], 0], dtype=object)
    return (np.outer(t, t) - (k @ k)*np.outer(vertical, vertical),
            np.outer(t, vertical) + np.outer(vertical, t))


def check_cubic():
    # The pointwise curvature equality is linear in a symmetric h and
    # quadratic in its 18 first-jet components. Polarize the latter to
    # certify every coefficient, including jets with nonzero trace.
    symmetric = []
    for i in range(3):
        for j in range(i, 3):
            h = np.zeros((3, 3), dtype=object)
            h[i, j] = h[j, i] = 1
            symmetric.append(h)
    jets = [np.eye(3, dtype=object)[i, :, None, None]*h for i in range(3) for h in symmetric]
    for h in symmetric:
        for jet in jets:
            cubic_residuals(h, jet)
        for left, right in combinations(jets, 2):
            cubic_residuals(h, left+right)
    print("Pointwise cubic identity verified on all 1,026 symmetric-jet coefficients")

    # After a rotation and common rescaling every nonzero triangle has
    # k1=(1,0,0), k2=(b,c,0). Each coefficient has total degree <=6 in b,c.
    # The lower integer simplex is unisolvent by the binomial polynomial basis.
    first = np.array([1, 0, 0], dtype=object)
    for b in range(7):
        for c in range(7-b):
            second = np.array([b, c, 0], dtype=object)
            momenta = [first, second, -first-second]
            for tensors in product(*(tensor_basis(k) for k in momenta)):
                triad_check(momenta, tensors)

    # A zero leg may have any constant trace-free tensor. Handle it
    # separately because tensor_basis(0) vanishes.
    eye = np.eye(3, dtype=object)
    constants = [np.diag([1, -1, 0]), np.diag([0, 1, -1])]
    constants += [np.outer(eye[i], eye[j])+np.outer(eye[j], eye[i])
                  for i, j in combinations(range(3), 2)]
    for tensors in product(constants, tensor_basis(first), tensor_basis(-first)):
        triad_check([0*first, first, -first], tensors)
    print("Both integrated cubic identities verified on the degree-six interpolation simplex,"
          " all eight polarization triples and the five homogeneous strains")


def check_reduction():
    # Transfer along z. Strip the common coupling squared and 1/|k|².
    rho, tau, jx, jy, u = sp.symbols("rho tau jx jy u", real=True)
    jz = u*rho
    tzz = u*jz
    eye2 = sp.diag(1, 1, 0)
    h = rho*eye2/2
    # pi has phase i at positive momentum; its norm uses the real matrix below.
    pi = sp.Matrix([[0, 0, jx], [0, 0, jy], [jx, jy, jz]])
    assert sp.trace(pi*h) == 0
    gradient = (sp.trace(h*h) - sp.trace(h)**2)/2
    kinetic = (sp.trace(pi*pi) - sp.trace(pi)**2/2)/2
    stress = -rho*(tau-tzz)/2
    J2 = jx**2 + jy**2 + jz**2
    target = -rho**2/4 - rho*tau/2 + J2 - jz**2/4
    assert sp.expand(gradient + kinetic + stress - target) == 0
    # Infer the two trace coefficients from dust and a longitudinal current,
    # once the source normalizations and spatial stress coupling are fixed.
    A, B = sp.symbols("A B")
    trial = (sp.trace(h*h) - A*sp.trace(h)**2
             + sp.trace(pi*pi) - B*sp.trace(pi)**2)/2 + stress
    residual = sp.Poly(trial-target, rho, tau, jx, jy, u)
    assert sp.solve(residual.coeffs(), (A, B), dict=True) == [{A: 1, B: sp.Rational(1, 2)}]
    print("Signed scalar energy and longitudinal current fix trace coefficients 1 and 1/2;"
          " conserved-source energy agrees identically")


def check_stencil():
    evaluate = symbol_functions(stencil_symbols()[0])
    rng = np.random.default_rng(637)
    pairs = [(0, 1), (1, 2), (2, 0)]
    for k in ([0, 0, .6], [.2, -.4, .1], [.03, .07, .05], [1.7, -.5, .8]):
        k = np.asarray(k)
        v = 2*np.sin(k/2)
        ell = v @ v
        g, b, c, _ = evaluate(k)
        rho = rng.normal()
        current = rng.normal(size=3)
        # Remove the homogeneous transfer. In the staggered tensor chart
        # G is i(v_i xi_j + v_j xi_i); the vector frame has its own half-shift.
        h_raw = la.pinv(c) @ np.r_[np.zeros(3), -rho]
        p_raw = la.pinv(c) @ np.r_[2*np.exp(.5j*k)*current, 0.]

        def tensor(raw):
            t = np.diag(np.exp(-1j*k)*raw[:3])
            for val, (i, j) in zip(raw[3:], pairs):
                t[i, j] = t[j, i] = np.exp(-.5j*(k[i]+k[j]))*val/np.sqrt(2)
            return t

        h, p = tensor(h_raw), tensor(p_raw)
        plane = np.eye(3) - np.outer(v, v)/ell
        np.testing.assert_allclose(h, rho*plane/(2*ell), atol=1e-11)
        np.testing.assert_allclose(1j*v @ p, -current, atol=1e-11)
        np.testing.assert_allclose(np.trace(plane @ p), 0., atol=1e-11)
        np.testing.assert_allclose(np.vdot(p, h), 0., atol=1e-11)
        np.testing.assert_allclose(b @ g, np.zeros((1, 3)), atol=1e-11)
    print("Density lift, current lift and vanishing normal canonical pairing pass"
          " on the actual staggered constraint rows")


def check_wave_self_source():
    # Use the bilinears of two hard tensor solutions as sources. Retain all
    # differentiated soft legs of the trial cubic in the numerator.
    z = np.array([0., 0., 1.])
    plane = np.diag([1., 1., 0.])
    soft_tt = [np.diag([1., -1., 0.])/np.sqrt(2),
               np.array([[0., 1., 0.], [1., 0., 0.], [0., 0., 0.]])/np.sqrt(2)]

    def beam(angle, q, cross, trace_coefficient):
        n = np.array([np.cos(angle), np.sin(angle), 0.])
        side = np.cross(z, n)
        pin, pout = n-q/2, n+q/2
        energy = la.norm(pin)

        def polarization(p):
            tilt = np.cross(p/la.norm(p), side)
            if cross:
                return (np.outer(side, tilt)+np.outer(tilt, side))/np.sqrt(2)
            return (np.outer(side, side)-np.outer(tilt, tilt))/np.sqrt(2)

        ein, eout = polarization(pin), polarization(pout)
        overlap = np.sum(ein*eout)
        rho = (energy**2 + pin @ pout)*overlap
        j = energy*(pin+pout)*overlap

        def vertex(soft):
            legs = [(q, soft), (pin, ein), (-pout, eout)]
            total = 0.
            for (_, a), (k, b), (l, c) in permutations(legs):
                i2 = -(k @ a @ l)*np.trace(b @ c)
                if trace_coefficient is None:
                    i3 = -(a @ k) @ c @ b @ l
                    total += 2*i3-i2
                else:
                    total -= 4*(k @ l)*np.trace(a @ b @ c)
                    total += i2-trace_coefficient*(k @ l)*np.trace(a)*np.trace(b @ c)
            return total/rho

        return j/rho, np.array([vertex(t) for t in soft_tt]), vertex(plane)

    def residue(angle, transfer, trace_coefficient):
        ja, va, sa = beam(0., transfer*z, True, trace_coefficient)
        jb, vb, sb = beam(angle, -transfer*z, False, trace_coefficient)
        assert ja[2] == jb[2] == 0.
        return va @ vb + 0.5 - 2*(ja @ jb) - (sa+sb)/2

    for angle in (np.pi/4, np.pi/2, 2*np.pi/3):
        target = (1-np.cos(angle))**2
        values = [residue(angle, q, None) for q in (.1, .025, .00625, .0015625)]
        assert abs(values[-1]-target) < 1e-5
        assert abs(values[-1]-target) < abs(values[0]-target)/100
        assert abs(residue(angle, .0015625, -2)-target) < 1e-5
        control = residue(angle, .0015625, 0)
        assert abs(control - (target-4)) < 1e-5
        print(f"{np.degrees(angle):3.0f}-degree crossing, normalized internal-wave residue"
              f" {values[-1]:.7f}, Einstein {target:.7f}, uncorrected integrated vertex {control:.7f}")


def check_helicity_flip():
    # Incoming ++, outgoing --. All four external insertions use e_+(n):
    # an outgoing wave carries the conjugate of its measured polarization.
    # The boost in y avoids a spatially homogeneous exchange in every channel.
    eye = sp.eye(3)
    y = eye[:, 1]
    physical = [v + 3*y/4 for v in (eye[:, 2], -eye[:, 2], eye[:, 0], -eye[:, 0])]
    signs = [1, 1, -1, -1]
    momenta = [sign*k for sign, k in zip(signs, physical)]
    frequencies = [sign*sp.Rational(5, 4) for sign in signs]
    assert sum(momenta, sp.zeros(3, 1)) == sp.zeros(3, 1) and sum(frequencies) == 0
    assert all(w**2 == k.dot(k) for w, k in zip(frequencies, momenta))
    tensors = []
    for k in physical:
        n = 4*k/5
        side = 5*y.cross(n)/4
        polarization = side + sp.I*n.cross(side)
        e = polarization*polarization.T/2
        assert e*n == sp.zeros(3, 1) and sp.trace(e) == 0
        assert sp.trace(e*e.conjugate()) == 1
        tensors.append(e)

    def vertex(legs):
        value = 0
        for (_, a), (k, b), (l, c) in permutations(legs):
            value += (k.T*a*l)[0]*sp.trace(b*c) - 2*(k.T*a*c*b*l)[0]
        return sp.expand(value)

    def strain_factor(a, b, k, l, m):
        km = sp.zeros(3)
        for tensor, other, momentum in ((a, b, l), (b, a, k)):
            v = tensor*momentum
            row = other[:, m]
            km += -v[m]*other + v*row.T + row*v.T
        return km

    def pair(i, j):
        k, l = momenta[i], momenta[j]
        w, u = frequencies[i], frequencies[j]
        a, b = tensors[i], tensors[j]
        overlap = sp.trace(a*b)
        rho = -(w*u + k.dot(l))*overlap
        current = -(w*l+u*k)*overlap
        q = k+l
        assert sp.expand(q.dot(current)-(w+u)*rho) == 0
        source = sp.zeros(3)
        for m in range(3):
            for n in range(m, 3):
                unit = eye[:, m]*eye[:, n].T
                probe = (unit+unit.T)/2
                source[m, n] = source[n, m] = vertex([(-q, probe), (k, a), (l, b)])
        # K_m with its one Fourier derivative i stripped off.
        factors = [strain_factor(a, b, k, l, m) for m in range(3)]
        # Independently obtain the trace insertion from <D,K>. This
        # checks the signs and polarization factors of the trilinear form.
        trace_vertex = 0
        legs = [(-q, eye), (k, a), (l, b)]
        for leg in range(3):
            g, e = legs[leg]
            ka, ea = legs[(leg+1) % 3]
            kb, eb = legs[(leg+2) % 3]
            trace_vertex -= sum(g[m]*sp.trace(e*strain_factor(ea, eb, ka, kb, m))
                                for m in range(3))
        assert sp.expand(trace_vertex-sp.trace(source)) == 0
        return rho, current, source, factors

    contributions = sp.zeros(4, 1)
    for i in (1, 2, 3):
        j, l = [ix for ix in (1, 2, 3) if ix != i]
        ra, ja, va, ka = pair(0, i)
        rb, jb, vb, kb = pair(j, l)
        q = momenta[0]+momenta[i]
        k2 = q.dot(q)
        denominator = k2 - (frequencies[0]+frequencies[i])**2
        assert k2 > 0 and denominator != 0
        plane = eye-q*q.T/k2
        va_tt = plane*va*plane-plane*sp.trace(plane*va)/2
        tensor_exchange = -sp.trace(va_tt*vb)/denominator
        jl_product = ja.dot(q)*jb.dot(q)/k2
        constrained_energy = (-ra*rb/2 + 2*ja.dot(jb)-3*jl_product/2)/k2
        strain_coupling = (ra*sp.trace(plane*vb)+rb*sp.trace(plane*va))/(2*k2)
        contact = -sum(sp.trace(a*b) for a, b in zip(ka, kb))
        contributions += sp.Matrix([tensor_exchange, constrained_energy, strain_coupling, contact])
    answer = sp.simplify(sum(contributions))
    assert answer == sp.Rational(48128, 78125)
    print(f"Helicity ++ to -- at finite angle, tree kernel in unit coupling: {answer};"
          f" terms {list(map(sp.simplify, contributions))}")


def check_spin_response():
    # One block of R four-spin cells. Twist x by a minus sign and
    # keep y,z periodic. k=(pi,0,0) then uses real position-space rows.
    _, _, c, _ = symbol_functions(stencil_symbols()[0])([np.pi, 0, 0])
    c = np.real_if_close(c)
    trace = np.array([-1., 1., 1., 0., 0., 0.])
    stiffness = 2.
    slow_q = 4*(np.eye(6) - np.outer(trace, trace))
    slow_p = np.eye(6) - np.outer(trace, trace)/2
    density = np.array([0., 0., 0., -1.])
    current = np.array([0., 2., 0., 0.])
    expected = []
    for slow, row in ((slow_q, density), (slow_p, current)):
        total = slow + stiffness*c.T @ c
        assert la.eigvalsh(total)[0] > 0
        drive = stiffness*c.T @ row
        expected.append((stiffness*(row @ row) - drive @ la.solve(total, drive))/2)
    assert expected[0] < 0 < expected[1]

    def e0(matrix, seed):
        return sla.eigsh(matrix, 1, which="SA", tol=1e-11, v0=seed,
                         return_eigenvectors=False)[0]

    def combination(weights, ops):
        return sum((w*op for w, op in zip(weights, ops) if w), sparse.csr_matrix(ops[0].shape))

    def square(op):
        return op.conj().T @ op

    errors = []
    for capacity in [3, 6, 9, 12]:
        states, ann = finite_operators(6, 6, capacity, capacity)
        q = [(a+a.T)/np.sqrt(2) for a in ann]
        p = [(a-a.T)/(1j*np.sqrt(2)) for a in ann]
        fast = [combination(row, ann) for row in c]
        h = stiffness * sum(square(op) for op in fast)
        h += 2*(sum(square(op) for op in q) - square(combination(trace, q)))
        h += (sum(square(op) for op in p) - square(combination(trace, p))/2).real/2
        number = np.sum(states, axis=1)
        h += sparse.diags(number**2/capacity)
        # Occupation parity relates the two source signs. The coefficient
        # below uses a finite source; the oscillator prediction is quadratic.
        seed = np.random.default_rng(capacity).normal(size=len(states))
        baseline = e0(h, seed)
        amplitude = 0.2
        energies = []
        for row, ops in ((density, q), (current, p)):
            drive = combination(c.T @ row, ops)
            # The pure momentum drive needs a complex Hermitian solve.
            shifted = h - stiffness*amplitude*drive
            change = (e0(shifted, seed)-baseline)/amplitude**2
            energies.append(change + stiffness*(row @ row)/2)
        assert energies[0] < 0 < energies[1]
        errors.append(np.abs(np.array(energies)-expected))
        print(f"R={capacity:2}, dim={len(states):5}, static energy per source squared"
              f"   density {energies[0]:+.6f}   current {energies[1]:+.6f}", flush=True)
    print(f"Canonical values at the same penalty      density {expected[0]:+.6f}"
          f"   current {expected[1]:+.6f}")
    assert np.all(errors[-1] < errors[0])


if __name__ == "__main__":
    check_cubic()
    check_reduction()
    check_stencil()
    check_wave_self_source()
    check_helicity_flip()
    check_spin_response()
