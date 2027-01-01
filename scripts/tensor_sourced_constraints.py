"""Check the finite-spin scalar constraint and first-order continuum row algebra."""

from math import comb

import numpy as np
import sympy as sp
from scipy.linalg import eigh, null_space

from compact_tensor_constraint_audit import stencil_symbols
from holomorphic_tensor_phase_audit import symbol_functions
from spin_block_wave_parent_audit import collective, occupations


def thin_ring():
    # The two active flavors are (xx+zz)/sqrt(2) and (xx-zz)/sqrt(2).
    # The other four flavors are empty. The ring direction is y.
    length, capacity, window = 3, 3, 3
    states = occupations(2*length, window)
    index = {state: i for i, state in enumerate(states)}
    size = len(states)
    letters = np.zeros((length, 2, size, size))
    for x in range(length):
        for a in range(2):
            for j, state in enumerate(states):
                n = state[2*x+a]
                if n:
                    lower = list(state)
                    lower[2*x+a] -= 1
                    at_site = sum(state[2*x:2*x+2])
                    letters[x, a, index[tuple(lower)], j] = np.sqrt(
                        n*(1-(at_site-1)/capacity))

    r = .2
    forward = np.roll(letters, -1, axis=0)-letters
    lap = forward-np.roll(forward, 1, axis=0)
    scalar = np.sqrt(2)*lap[:, 0]
    source = (r*(letters@letters)+forward@forward+letters@(r*letters-lap)).sum(axis=1)/2
    curvature = (scalar+scalar.transpose(0, 2, 1))/np.sqrt(2)
    energy = source+source.transpose(0, 2, 1)
    weight = np.cos(2*np.pi*np.arange(length)/length)
    curvature_mode = weight @ curvature.reshape(length, -1)
    curvature_mode = curvature_mode.reshape(size, size)
    energy_mode = (weight @ energy.reshape(length, -1)).reshape(size, size)

    # Vacuum and a two-letter tangent state both solve the free rows exactly.
    columns = np.eye(size)[:, [0, index[(0, 2, 0, 0, 0, 0)]]]

    def check(coupling):
        row = scalar+np.sqrt(2)*coupling*source
        rows = (np.roll(row, -1, axis=0)-row).reshape(-1, size)
        kernel = null_space(rows, rcond=1e-11)
        assert kernel.shape == (size, comb(length+1+window, window))
        np.testing.assert_allclose(kernel.T@(curvature_mode+coupling*energy_mode)@kernel,
                                   0, atol=5e-13)
        projected = kernel@(kernel.T@columns)
        values, basis = eigh(projected.T@projected)
        assert values.min() > 0
        frame = projected @ ((basis/np.sqrt(values))@basis.T)
        return (frame.T@curvature_mode@frame)[0, 1]

    for coupling in (0, .125, -.35, 2):
        check(coupling)
    step = 1e-4
    derivative = (check(step)-check(-step))/(2*step)
    expected = -(columns.T@energy_mode@columns)[0, 1]
    assert abs(expected) > .5
    np.testing.assert_allclose(derivative, expected, rtol=2e-8)
    print(f"thin ring: {size} states, 35 exact scalar zero states, "
          f"curvature derivative {derivative:.9f}, expected {expected:.9f}")


def lattice_witness():
    evaluate = symbol_functions(stencil_symbols()[0])
    incoming_tt = np.diag([1, 0, -1])/np.sqrt(2)
    polarization = np.r_[np.diag(incoming_tt), np.zeros(3)]
    for length in (5, 12, 47, 256):
        h = 2*np.pi/length
        ell = 4*np.sin(h/2)**2
        incoming = np.array([0., h, 0.])
        scalar_k = np.array([h, 0., 0.])
        vector_k = incoming-scalar_k
        _, scalar, _, _ = evaluate(scalar_k)
        _, _, rows, _ = evaluate(incoming)
        np.testing.assert_allclose(rows@polarization, 0, atol=1e-13)
        amplitude = np.sin(scalar_k[0]+vector_k[0]/2)*(scalar@polarization).item()
        np.testing.assert_allclose(amplitude, ell*np.sin(h/2)/np.sqrt(2), atol=1e-14)
        r = length**-4
        omega = np.sqrt(r+ell)
        trace_derivative = (1-omega**2)*(omega**2+r)/(8*omega*ell)
    np.testing.assert_allclose(trace_derivative/length, 1/(16*np.pi), rtol=.001)
    print("bare link current fails the exact scalar bracket; "
          f"trace derivative / L at L={length}: {trace_derivative/length:.9f}")


def symmetric_product(x, y):
    return x*y.T+y*x.T


def vector_kernel(out, inp, n, e):
    # Real Fourier symbols, with the phase of the divergence row removed.
    transfer = inp-out
    return ((inp+out).dot(n)*e-symmetric_product(transfer, e*n)
            +symmetric_product(n, e*transfer)-sp.eye(3)*n.dot(e*out)
            -symmetric_product(inp, n)*sp.trace(e)/2)/2


def scalar_kernel(out, inp, e):
    return ((-inp.dot(inp)+3*inp.dot(out)-2*out.dot(out))*e
            +(out.dot(e*out)+out.dot(out)*sp.trace(e))*sp.eye(3)/2)


def linear_scalar(k, e):
    return k.dot(e*k)-k.dot(k)*sp.trace(e)


def symbolic_compatibility():
    axis = list(map(sp.Matrix, ((1, 0, 0), (0, 1, 0), (0, 0, 1))))
    a, b, t = sp.symbols("a b t", real=True)
    l = sp.Matrix(sp.symbols("x y z", real=True))
    # Rotational covariance permits p on the z axis for nonzero p.
    h = sp.symbols("h0:6")
    general = sp.Matrix([[h[0], h[3], h[4]], [h[3], h[1], h[5]], [h[4], h[5], h[2]]])
    data = [(t*axis[2], sp.Matrix([[a, b, 0], [b, -a, 0], [0, 0, 0]])),
            (sp.zeros(3, 1), general)]
    for p, e in data:
        k = p-l
        sl = scalar_kernel(l, p, e)
        sk = scalar_kernel(k, p, e)
        assert sp.expand(linear_scalar(l, sl)-linear_scalar(k, sk)) == 0
        for n in axis:
            vl = vector_kernel(l, p, n, e)
            assert sp.expand(linear_scalar(l, vl)-k.dot(sk*n)) == 0
            for m in axis:
                vk = vector_kernel(k, p, m, e)
                assert sp.expand(l.dot(vl*m)-k.dot(vk*n)) == 0
    # Independent inputs check Hermiticity without any TT assumption.
    p = sp.Matrix(sp.symbols("p0:3"))
    b = sp.symbols("b0:6")
    g = sp.Matrix([[b[0], b[3], b[4]], [b[3], b[1], b[5]], [b[4], b[5], b[2]]])
    f = data[1][1]
    for n in axis:
        assert sp.expand(sp.trace(g*vector_kernel(l, p, n, f))
                         -sp.trace(f*vector_kernel(p, l, n, g))) == 0
    # The spin-dependent current terms change some physical off-diagonal readings.
    p, q = axis[0], axis[1]
    e = symmetric_product(axis[1], axis[2])
    g = symmetric_product(axis[0], axis[2])
    n = axis[0]
    assert sp.trace(g*e) == 0
    assert sp.trace(g*vector_kernel(q, p, n, e)) == -1
    n = axis[2]
    # Use a diagonal outgoing TT tensor to see the spin contribution.
    g = sp.diag(1, 0, -1)
    assert sp.trace(g*e) == 0
    assert sp.trace(g*vector_kernel(q, p, n, e)) == 1
    omega = sp.symbols("omega", positive=True)
    u, v = (1+omega)/(2*sp.sqrt(omega)), (1-omega)/(2*sp.sqrt(omega))
    assert sp.simplify(u**2+v**2-2*u*v-omega) == 0
    print("all first-order continuum compatibility identities hold symbolically; "
          "a polarization-changing elastic current survives")


def second_order_witness():
    x, y, z = map(sp.Matrix, ((1, 0, 0), (0, 1, 0), (0, 0, 1)))
    l, k, p = x, y, z
    combined = l+k
    out = p-combined
    h = sp.symbols("h0:6")
    f = sp.Matrix([[h[0], h[3], h[4]], [h[3], h[1], h[5]], [h[4], h[5], h[2]]])
    bracket = l.dot(vector_kernel(l, combined, y, f)*x)-k.dot(vector_kernel(k, combined, x, f)*y)
    assert sp.expand(bracket-combined.dot(f*(x-y))/2) == 0
    e = symmetric_product(x, y)
    first = vector_kernel(out, out+l, x, vector_kernel(out+l, p, y, e))
    second = vector_kernel(out, out+k, y, vector_kernel(out+k, p, x, e))
    remainder = first-second-vector_kernel(out, p, (x-y)/2, e)
    assert remainder == sp.diag(-1, 1, 0)
    print("second-order vector commutator on the incoming xy polarization:", remainder.diagonal())


def geometric_brackets():
    # In the logarithmic metric chart compare the rotation of its tensor
    # indices with the TT projection of the first-order momentum source.
    p, q, z = map(sp.Matrix, ((1, 0, 0), (0, 1, 0), (0, 0, 1)))
    a, b, c, d = sp.symbols("a b c d")
    e = a*sp.diag(0, 1, -1)+b*symmetric_product(q, z)
    f = c*sp.diag(1, 0, -1)+d*symmetric_product(p, z)
    n = sp.Matrix(sp.symbols("n0:3"))
    transfer = p-q
    rotation = n*transfer.T-transfer*n.T
    projected = sp.trace(f*vector_kernel(q, p, n, e))
    transport = n.dot(p+q)*sp.trace(f*e)/2
    spin_term = sp.trace(e*(f*rotation-rotation*f))/2
    assert sp.expand(projected-transport-spin_term) == 0
    assert sp.expand(spin_term-n.dot((f*e-e*f)*transfer)) == 0

    # g=diag(1,v,v) gives sqrt(det g)=v, Gamma^x_yy=-v'/2.
    s, x = sp.symbols("s x", real=True)
    def transverse_variation(N, M):
        v = 1+s*sp.diff(N, x, 2)
        lap = sp.diff(v*sp.diff(M, x), x)/v
        hess_yy = sp.diff(v, x)*sp.diff(M, x)/2
        return sp.diff(v*lap-hess_yy, s).subs(s, 0)

    N, M = sp.exp(sp.I*x), sp.exp(2*sp.I*x)
    component = transverse_variation(N, M)-transverse_variation(M, N)
    assert sp.simplify(component+3*sp.exp(3*sp.I*x)) == 0
    print("log-metric spatial generator reproduces the TT current; "
          "covariant scalar commutator has transverse coefficient -3")


def spin_vacuum_bracket():
    trace = np.array([1., 1., 1., 0., 0., 0.])
    dewitt = np.eye(6)-np.outer(trace, trace)/2
    rng = np.random.default_rng(3344)
    general = rng.normal(size=(6, 6))
    general += general.T
    for capacity in (1, 2, 3, 5):
        states, coord, imag, number = collective(capacity)
        momenta = [-1j*operator for operator in imag]
        vacuum = np.asarray(number == 0, dtype=complex)
        tuned = 4*capacity/(4*capacity-3)*(dewitt
                   +np.trace(dewitt)/(4*capacity-9)*np.eye(6))
        for kinetic in (general, tuned):
            energy = sum(kinetic[i, j]*(momenta[i]@momenta[j])/2
                         for i in range(6) for j in range(6))
            output = []
            for qb in coord:
                comm = qb@energy-energy@qb
                output.append([vacuum.conj()@((comm@qa-qa@comm)@vacuum) for qa in coord])
            expected = (1-3/(4*capacity))*kinetic-np.trace(kinetic)/(4*capacity)*np.eye(6)
            np.testing.assert_allclose(output, expected, atol=3e-14)
        np.testing.assert_allclose(output, dewitt, atol=3e-14)
        # At x=0 both cosine lapses equal one, with different Hessians.
        second = -4*np.sin(np.pi/17)**2
        fourth = -4*np.sin(2*np.pi/17)**2
        hn = np.array([second, 0., 0., 0., 0., 0.])
        hm = np.array([0., fourth, 0., 0., 0., 0.])
        def local_generator(hess):
            force = hess-trace*(trace@hess)
            return sum(c*q for c, q in zip(force, coord))+2*energy
        n_op, m_op = local_generator(hn), local_generator(hm)
        bracket = n_op@m_op-m_op@n_op
        measured = [vacuum.conj()@((bracket@qa-qa@bracket)@vacuum) for qa in coord]
        np.testing.assert_allclose(measured, 2*(hn-hm), atol=2e-14)
        if capacity == 2:
            one = states.index((0, 0, 0, 0, 1, 0))
            qb = coord[1]+coord[2]
            comm = qb@energy-energy@qb
            excited = (comm@coord[1]-coord[1]@comm)[one, one]
            np.testing.assert_allclose(excited, 2.5)
    print("all 36 vacuum double commutators reproduce trace reversal at R=1,2,3,5")
    s, scalar, tensor = sp.symbols("s scalar tensor", positive=True)
    image0 = ((s-4)*scalar-5*tensor)/s
    imaget = ((s-8)*tensor-scalar)/s
    assert sp.factor(image0+5*imaget/(s-8)) == scalar*(s-9)*(s-3)/(s*(s-8))
    best = {scalar: 0, tensor: 3*s/(2*(s-3))}
    for error in (image0+sp.Rational(1, 2), imaget-1):
        assert sp.simplify(error.subs(best)-(s-18)/(2*(s-3))) == 0
    print("sharp positive-kinetic error bound and its optimizer verified symbolically")


if __name__ == "__main__":
    thin_ring()
    lattice_witness()
    symbolic_compatibility()
    second_order_witness()
    geometric_brackets()
    spin_vacuum_bracket()
