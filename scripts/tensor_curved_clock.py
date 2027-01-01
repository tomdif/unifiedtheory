"""Curved normal constraints, their local coefficients, and fixed-quantum tests."""

from itertools import combinations

import numpy as np
import sympy as sp
from scipy.sparse.linalg import LinearOperator, cg


def cofactor_product(a, b):
    identity = sp.eye(3)
    return (a*b+b*a-sp.trace(a)*b-sp.trace(b)*a
            +(sp.trace(a)*sp.trace(b)-sp.trace(a*b))*identity)


def symmetric_basis():
    return [sp.eye(3)[:, i]*sp.eye(3)[i, :] for i in range(3)]+[
        sp.eye(3)[:, i]*sp.eye(3)[j, :]+sp.eye(3)[:, j]*sp.eye(3)[i, :]
        for i, j in combinations(range(3), 2)]


def local_coefficients():
    basis = symmetric_basis()
    t = sp.Matrix(sp.symbols("t0:3"))
    f = sum((c*b for c, b in zip(sp.symbols("f0:6"), basis)), sp.zeros(3))
    tt = t*t.T
    ric = (tt*f+f*tt-t.dot(t)*f-tt*sp.trace(f))/2
    assert (2*ric-sp.trace(ric)*sp.eye(3)-cofactor_product(tt, f)).applyfunc(sp.expand).is_zero_matrix

    # The differential of the normalized curvature gradient, in momentum
    # coordinates, is a 6 by 6 matrix. Find its allowed subspace over Q.
    coeff = sp.symbols("d0:36")
    images = [sum((coeff[6*i+j]*b for j, b in enumerate(basis)), sp.zeros(3))
              for i in range(6)]
    equations = []
    slots = [(0, 0), (1, 1), (2, 2), (0, 1), (0, 2), (1, 2)]
    for i, j in combinations(range(6), 2):
        diff = cofactor_product(images[i], basis[j])-cofactor_product(images[j], basis[i])
        equations.extend(diff[a, b] for a, b in slots)
    matrix, _ = sp.linear_eq_to_matrix(equations, coeff)
    assert matrix.nullspace() == [sp.Matrix(list(sp.eye(6)))]

    x, y = sp.diag(1, 0, 0), sp.diag(0, 1, 0)
    eps = sp.Rational(1, 10)
    a = 2*sp.eye(3)+2*eps*x*sp.trace(y*y)**2
    speeds = []
    for w in (basis[3], basis[5]):
        assert sp.trace(y*w) == 0
        dp = (2+4*eps*sp.trace(x*x)*sp.trace(y*y))*w
        speeds.append(-sp.trace(w*cofactor_product(a, dp))/(4*sp.trace(w*w)))
    assert speeds == [sp.Rational(6, 5), sp.Rational(33, 25)]
    print("curvature symbol verified; momentum integrability has rank 35/36; "
          "incompatible squared clock coefficients:", speeds)


def sym(a, b):
    return (a@b+b@a)/2


def quantum_clock_error(capacity, hbar):
    # Use only occupied columns needed by these bounded-degree words.
    # Each local basis is the exact one-active-flavor slice of a spin block.
    size = 10
    n = np.arange(1, size)
    lowering = np.sqrt(n) if capacity is None else np.sqrt(n*(1-(n-1)/capacity))
    b = np.diag(lowering, 1)
    q = np.sqrt(hbar/2)*(b+b.T)
    p = np.sqrt(hbar/2)*(b-b.T)/1j
    eye = np.eye(size)
    unit = np.eye(size**2)
    q0, q1 = np.kron(q, eye), np.kron(eye, q)
    p0, p1 = np.kron(p, eye), np.kron(eye, p)
    k0, k1 = unit+q0@q0/5, unit+q1@q1/5
    diff = q1-q0
    f0, f1 = unit+q0/3, unit-q1/4
    u0, u1 = f0@diff@diff/2, f1@diff@diff/2
    h0 = sym(p0, sym(p0, k0))/2+u0
    h1 = sym(p1, sym(p1, k1))/2+u1
    # Classical Poisson bracket quantized as a first-order Weyl operator.
    target = sym(k0@f1@diff, p0)+sym(k1@f0@diff, p1)
    interior = [size*i+j for i in range(3) for j in range(3-i)]
    actual = (h0@h1-h1@h0)/(1j*hbar)
    assert np.linalg.norm(target[:, interior]) > hbar/4
    return np.linalg.norm((actual-target)[:, interior], ord=2)


def finite_quantum():
    for hbar in (.4, 1., 2.):
        assert quantum_clock_error(None, hbar) < 1e-12
        errors = [quantum_clock_error(r, hbar) for r in (16, 32, 64, 128)]
        assert all(b < a for a, b in zip(errors, errors[1:]))
        assert .48 < errors[-1]/errors[-2] < .54
        print(f"hbar={hbar:g}: raw spin commutator error at R=16,32,64,128:",
              " ".join(f"{v:.5g}" for v in errors))


def weak_curved_reading(size, coefficients):
    # Same spatial family on each mesh. The directional derivative is of
    # the integrated curvature potential in three independent log metrics.
    z = 2*np.pi*np.arange(size)/size
    step = 2*np.pi/size
    def first(v):
        return (np.roll(v, -1, axis=-1)-np.roll(v, 1, axis=-1))/(2*step)
    def second(v):
        return (np.roll(v, -1, axis=-1)-2*v+np.roll(v, 1, axis=-1))/step**2
    q = np.array([.12*np.cos(z), .08*np.sin(2*z), .13*np.sin(z)])
    modes = np.array([np.sin(z), np.cos(z), np.sin(2*z), np.cos(2*z)])
    q += coefficients @ modes
    f = np.array([.3+.2*np.sin(z), .4*np.cos(z), .1+.33*np.cos(2*z)])
    lapse, other = 1+.2*np.sin(z), np.cos(z)+.3*np.sin(2*z)
    def potential(logs):
        u, v, w = logs
        du, dv = first(u), first(v)
        return 2*np.exp(u+v-w)*(second(u+v)+du**2+dv**2+du*dv-first(w)*(du+dv))
    direction = (f-f.sum(axis=0)/2)/(2*np.exp(q.sum(axis=0)))
    small = 1e-23j
    bracket = (lapse @ potential(q+small*other*direction).imag
               -other @ potential(q+small*lapse*direction).imag)*step/small.imag
    shift = np.exp(-2*q[2])*(lapse*first(other)-other*first(lapse))
    change = shift*first(q)
    change[2] += first(shift)
    return bracket, step*np.sum(f*change)


def mesh_readings():
    rng = np.random.default_rng(34724)
    samples = rng.normal(scale=.02, size=(12, 3, 4))
    previous = None
    for size in (24, 48, 96, 192):
        pairs = np.array([weak_curved_reading(size, c) for c in samples])
        error = np.abs(pairs[:, 0]-pairs[:, 1]).max()
        if previous is not None:
            assert .20 < error/previous < .30
        previous = error
        # For the constant bra and a linear smeared log-metric ket, the
        # imaginary part of the Weyl reading is -hbar/2 times this pairing.
        signal = -pairs[:, 1].mean()/2
        assert abs(signal) > .02
        print(f"curved slab L={size}: max coefficient error {error:.6g}, "
              f"mean target imaginary part at hbar=1: {signal:.6g}")


def spatial_ward_test():
    # Extract mode mixing by actual quadrature of both Lie derivatives.
    side = 96
    grid = 2*np.pi*np.arange(side)/side
    y, z = np.meshgrid(grid, grid, indexing="ij")
    m = 2
    for n in (3, 8, 19):
        phi, following = m*y+n*z, (m+1)*y+n*z
        k, next_k = np.array([m, n]), np.array([m+1, n])
        forward = np.mean(-2*np.cos(following)*np.sin(y)*np.sin(phi))*k
        reverse = np.mean(-2*np.cos(phi)*np.sin(y)*np.sin(following))*next_k
        np.testing.assert_allclose(forward, k/2, atol=1e-13)
        np.testing.assert_allclose(reverse, -next_k/2, atol=1e-13)
        ratio = np.sqrt(np.linalg.norm(next_k)/np.linalg.norm(k))
        norm2 = np.linalg.norm(k*ratio-next_k/ratio)**2
        exact = 2*n**2/(np.linalg.norm(k)*np.linalg.norm(next_k)+k@next_k)
        np.testing.assert_allclose(norm2, exact)
        assert norm2 >= .5
    print("two independent spatial Ward readings give a covariance-independent norm bound")

    # Harmonic coordinates of the base metric are y,z. The pullback's
    # harmonic coordinate map is the indicated diffeomorphism.
    def scalar(y, z):
        return .5*np.log1p(.3*np.cos(2*y+3*z))
    reference = np.mean(scalar(y, z)*np.cos(3*y+3*z))
    signal = np.mean(scalar(y, z)*np.cos(2*y+3*z))
    assert abs(reference) < 1e-14 and signal > .05
    for stretch, shear in ((.25, 0.), (0., .3), (.25, .3)):
        Y, Z = y+stretch*np.sin(y), z+shear*np.sin(y)
        jac = 1+stretch*np.cos(y)
        raw = np.mean(scalar(Y, Z)*np.cos(3*y+3*z))
        assert abs(raw-reference) > .01
        dressed = np.mean(jac*scalar(Y, Z)*np.cos(3*Y+3*Z))
        preserved = np.mean(jac*scalar(Y, Z)*np.cos(2*Y+3*Z))
        np.testing.assert_allclose([dressed, preserved], [reference, signal], atol=3e-13)
        print(f"coordinate deformation ({stretch:g},{shear:g}): raw leakage {raw:.7f}, "
              f"harmonic leakage {dressed:.1e}, retained mode {preserved:.7f}")


def harmonic_from_metric():
    size = 49
    grid = 2*np.pi*np.arange(size)/size
    y, z = np.meshgrid(grid, grid, indexing="ij")
    freq = np.fft.fftfreq(size)*size
    wave = np.array(np.meshgrid(freq, freq, indexing="ij"))
    lap = (wave**2).sum(axis=0)
    lap[0, 0] = 1

    def derivative(field, axis):
        return np.fft.ifft2(1j*wave[axis]*np.fft.fft2(field)).real

    # Pull back the densitized inverse metric; only its components are
    # given to the elliptic solver below.
    s, t = .25, .3
    base_y, base_z = y+s*np.sin(y), z+t*np.sin(y)
    amplitude = .3*np.cos(2*base_y+3*base_z)/13
    base = np.eye(2)+amplitude[:, :, None, None]*np.array([[9, -6], [-6, 4]])
    jac = np.broadcast_to(np.eye(2), (size, size, 2, 2)).copy()
    jac[:, :, 0, 0] += s*np.cos(y)
    jac[:, :, 1, 0] += t*np.cos(y)
    inverse = np.linalg.inv(jac)
    density = np.linalg.det(jac)[:, :, None, None]*(inverse@base@inverse.swapaxes(2, 3))

    def apply(vector):
        field = vector.reshape(size, size)
        grad = np.stack([derivative(field, axis) for axis in range(2)], axis=-1)
        flux = np.einsum("...ij,...j->...i", density, grad)
        return (-derivative(flux[..., 0], 0)-derivative(flux[..., 1], 1)+field.mean()).ravel()

    dim = size**2
    operator = LinearOperator((dim, dim), matvec=apply, dtype=float)
    def precondition(vector):
        return np.fft.ifft2(np.fft.fft2(vector.reshape(size, size))/lap).real.ravel()
    precond = LinearOperator((dim, dim), matvec=precondition, dtype=float)
    corr = []
    for axis in range(2):
        rhs = derivative(density[..., 0, axis], 0)+derivative(density[..., 1, axis], 1)
        solution, status = cg(operator, rhs.ravel(), M=precond, atol=0, rtol=2e-12)
        assert status == 0
        field = solution.reshape(size, size)
        corr.append(field-field[0, 0])
    found_y, found_z = y+corr[0], z+corr[1]
    err = max(np.max(np.abs(found_y-base_y)), np.max(np.abs(found_z-base_z)))
    assert err < 1e-10
    found_det = ((1+derivative(corr[0], 0))*(1+derivative(corr[1], 1))
                 -derivative(corr[0], 1)*derivative(corr[1], 0))
    # det(A'_perp) is the transverse metric component since x is unchanged.
    readout = .5*np.log(np.linalg.det(density))
    leak = np.mean(found_det*readout*np.cos(3*found_y+3*found_z))
    assert abs(leak) < 1e-10
    print(f"spatial coordinates recovered from metric alone, error {err:.2e}, "
          f"neighboring-mode leakage {leak:.2e}")


if __name__ == "__main__":
    local_coefficients()
    finite_quantum()
    mesh_readings()
    spatial_ward_test()
    harmonic_from_metric()
