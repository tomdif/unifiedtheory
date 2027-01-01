"""Negative Proca and scalar vacuum energies as filled, gapped local fermion bands."""
from itertools import combinations

import numpy as np
from scipy.linalg import block_diag, eigvalsh, solve


def cell(n, curved=True, variable_lapse=True):
    sites = n**3
    pairs = list(combinations(range(3), 2))
    d0 = np.zeros((3*sites, sites))
    d1 = np.zeros((3*sites, 3*sites))
    for j in range(3):
        factors = [np.eye(n) for _ in range(3)]
        factors[j] = (np.roll(np.eye(n), -1, axis=0)-np.eye(n))*n/(2*np.pi)
        derivative = np.kron(np.kron(factors[0], factors[1]), factors[2])
        d0 += np.kron(derivative, np.eye(3)[:, [j]])
        wedge = np.zeros((3, 3))
        for k, (r, s) in enumerate(pairs):
            if j == r:
                wedge[k, s] = 1
            if j == s:
                wedge[k, r] = -1
        d1 += np.kron(derivative, wedge)
    np.testing.assert_allclose(d1@d0, 0, atol=1e-15)
    x, y, z = (2*np.pi*np.indices((n, n, n))/n).reshape(3, -1)
    lapse = np.exp(.3*np.cos(x-z)-.13*np.sin(y)+.09*np.cos(z+y)) if variable_lapse else np.ones(sites)
    zeros = np.zeros(sites)
    e = np.stack([np.exp(.24*np.sin(x+y)), .19*np.cos(y-z), .12*np.sin(z),
                  zeros, np.exp(-.16*np.cos(z+x)), .15*np.cos(y),
                  zeros, zeros, np.exp(.1*np.sin(y-z))], axis=-1).reshape(sites, 3, 3)
    if not curved:
        e = np.broadcast_to(np.eye(3), e.shape)
    q = np.swapaxes(e, -1, -2)@e
    inv = np.linalg.inv(q)
    volume = np.sqrt(np.linalg.det(q))
    g2 = np.stack([inv[:, i, k]*inv[:, j, l]-inv[:, i, l]*inv[:, j, k]
                   for i, j in pairs for k, l in pairs], axis=-1).reshape(sites, 3, 3)
    return d0, d1, lapse, (volume[:, None, None], volume[:, None, None]*inv,
                           volume[:, None, None]*g2)


def local_power(blocks, power):
    if blocks.shape[-1] == 1:
        return np.diag(blocks[:, 0, 0]**power)
    values, vectors = np.linalg.eigh(blocks)
    powered = (vectors*(values[:, None, :]**power))@np.swapaxes(vectors, -1, -2)
    return block_diag(*powered)


def weighted_matrices(cell_data, mass, vector):
    d0, d1, lapse, metrics = cell_data
    g0, g1, g2 = metrics
    n = lapse[:, None, None]
    kn0 = local_power(g0/n, -1)
    if vector:
        kn1 = local_power(g1/n, -1)
        vn1, vn2 = local_power(g1*n, 1), local_power(g2*n, 1)
        kinetic = kn1 + d0@kn0@d0.T/mass**2
        potential = mass**2*vn1 + d1.T@vn2@d1
        a0 = local_power(g1/n, -.5)
        a1 = local_power(g0/n, -.5)@d0.T/mass
        b0 = mass*local_power(g1*n, .5)
        b1 = local_power(g2*n, .5)@d1
        np.testing.assert_allclose(a1@b1.T, 0, atol=2e-15)
        # Independent pointwise Gauss elimination in the physical Hamiltonian.
        rng = np.random.default_rng(91)
        p = rng.normal(size=len(kinetic))
        at = kn0@(d0.T@p)/mass**2
        electric = .5*p@kn1@p + p@d0@at-.5*mass**2*at@local_power(g0/n, 1)@at
        np.testing.assert_allclose(electric, .5*p@kinetic@p, atol=1e-12)
    else:
        kinetic = kn0
        potential = mass**2*local_power(g0*n, 1)+d0.T@local_power(g1*n, 1)@d0
        a0 = local_power(g0/n, -.5)
        a1 = np.empty((0, len(a0)))
        b0 = mass*local_power(g0*n, .5)
        b1 = local_power(g1*n, .5)@d0
    return kinetic, potential, (a0, a1), (b0, b1)


def active_and_guard(blocks):
    base, derivative = blocks
    active = np.vstack(blocks)
    ratio = solve(base.T, derivative.T, assume_a='pos').T
    width = len(derivative)
    guard = np.hstack([-ratio, np.eye(width)])
    np.testing.assert_allclose(guard@active, 0, atol=3e-15)
    return active, guard


def frequencies(cell_data, mass, vector, eta):
    kinetic, potential, a, b = weighted_matrices(cell_data, mass, vector)
    a, wa = active_and_guard(a)
    b, wb = active_and_guard(b)
    np.testing.assert_allclose(a.T@a, kinetic, atol=1e-12)
    np.testing.assert_allclose(b.T@b, potential, atol=1e-12)
    chol = np.linalg.cholesky(kinetic)
    omega = np.sqrt(eigvalsh(chol.T@potential@chol))
    f = a@b.T
    bands = eigvalsh(np.block([[eta*wa.T@wa, f], [f.T, eta*wb.T@wb]]))
    extra = np.concatenate([eigvalsh(w@w.T) for w in (wa, wb) if len(w)])*eta
    np.testing.assert_allclose(bands, np.sort(np.concatenate([-omega, omega, extra])),
                               rtol=1e-12, atol=8e-14)
    assert omega.min() >= mass*cell_data[2].min()-2e-14
    assert abs(bands).min() >= min(eta, mass*cell_data[2].min())-2e-14
    sea = bands[bands < 0]
    assert len(sea) == len(omega)
    return omega, sea.sum(), extra.min()


def counts(weight):
    number_fermions = max(0, (-weight+1)//2)
    return weight+2*number_fermions, number_fermions


def unreduced_frequency_check(cell_data, mass, omega):
    d0, _, lapse, (g0, g1, _) = cell_data
    _, potential, _, _ = weighted_matrices(cell_data, mass, True)
    inverse_lapse = 1/lapse[:, None, None]
    electric = local_power(g1*inverse_lapse, 1)
    gauss = d0.T@electric@d0 + mass**2*local_power(g0*inverse_lapse, 1)
    def time_slice(xi):
        mix = 1j*xi*electric@d0
        return np.block([[potential+xi**2*electric, mix], [mix.conj().T, gauss]])
    def logdet(xi):
        return 2*np.log(np.diag(np.linalg.cholesky(time_slice(xi))).real).sum()
    at_zero = logdet(0.)
    for xi in (.35, 1.4, 3.):
        ratio = logdet(xi)-at_zero
        np.testing.assert_allclose(ratio, np.log1p((xi/omega)**2).sum(), atol=8e-13)
    print("Independent temporal-component determinant ratios passed at three frequencies.")


def main():
    rounded = cell(3)
    weights = [-1, 3, -3, 1]
    realized, reference = 0., 0.
    base, eta = .8, .37
    for j, alpha in enumerate(weights, 1):
        value = 0.
        mass = base*np.sqrt(j)
        for vector, sign in ((True, alpha), (False, -3*alpha)):
            omega, sea, gmin = frequencies(rounded, mass, vector, eta)
            ns, nf = counts(sign)
            value += .5*ns*omega.sum()+nf*sea
            reference += .5*sign*omega.sum()
            if j == 1:
                if vector:
                    unreduced_frequency_check(rounded, mass, omega)
                print(f"{'Proca' if vector else 'Scalar'} active min {omega.min():.7f}, "
                      f"guard min {gmin:.7f}, sea + frequency sum {sea+omega.sum():+.2g}")
        realized += value
        print(f"Signed physical ground at m²={j}M²: {value:+.9f}")
    np.testing.assert_allclose(realized, reference, atol=8e-12)
    assert abs(realized) > 1e-7
    print(f"Curved joint ground {realized:+.9f}, complete direct spectral sum {reference:+.9f}")
    flat = cell(3, curved=False, variable_lapse=False)
    proca = frequencies(flat, base, True, eta)[0]
    scalar = frequencies(flat, base, False, eta)[0]
    np.testing.assert_allclose(proca, np.repeat(scalar, 3), atol=1e-13)
    distorted = cell(3, curved=False, variable_lapse=True)
    proca = frequencies(distorted, base, True, eta)[0]
    scalar = frequencies(distorted, base, False, eta)[0]
    print(f"At flat q and a variable static lapse, m=M half-trace contrast "
          f"{(proca.sum()-3*scalar.sum())/2:+.9f}")


if __name__ == "__main__":
    main()
