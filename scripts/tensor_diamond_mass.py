"""Extract the radial mass response from vacuum correlators and displaced lattice cuts."""
import math

import mpmath as mp
import numpy as np
import sympy as sy
from scipy import linalg as la
from scipy import special
from scipy.integrate import quad, solve_ivp


def ball_correlators():
    s, t, u = sy.symbols("s t u", positive=True)
    for reference, spin in [(0, 1), (0, 2), (1, 4), (2, 5), (sy.Rational(1, 2), sy.Rational(5, 2))]:
        # Derivatives of the original local fields make the translation Grams equal.
        steps = int(spin-reference)
        def vacuum(j):
            return sy.gamma(2*j+2)/(s+t+u*s*t)**(2*j+2)
        ref = vacuum(reference)
        actual = vacuum(spin)
        common = sy.diff(ref.subs(u, 0), s, steps, t, steps)
        assert sy.simplify(common-actual.subs(u, 0)) == 0
        response = sy.diff(ref, u).subs(u, 0)
        compared = sy.diff(response, s, steps, t, steps) - sy.diff(actual, u).subs(u, 0)
        inverse_p = sy.gamma(2*spin+1)/(s+t)**(2*spin+1)
        assert sy.simplify(compared/inverse_p) == spin*(spin+1)-reference*(reference+1)
    # Obtain the same primary dimension directly from the 4D scalar Green function.
    # Keeping its lowest nonzero harmonic coefficient avoids cancellation at tiny radii.
    x = sy.symbols("x", real=True)
    for j in range(7):
        ell = sy.legendre(j, x)
        assert all(sy.integrate(ell*x**k, (x, -1, 1)) == 0 for k in range(j))
        coefficient = sy.integrate(ell*x**j, (x, -1, 1))
        assert coefficient == 2**(j+1)*sy.factorial(j)**2/sy.factorial(2*j+1)
    print('4D scalar vacuum multipoles through j=6; five exact two-channel special-conformal responses')


def rest_correlator():
    tau, eta = .91, .38
    for j in (1, 3, 8):
        mass = np.sqrt(j*(j+1))
        for x in (.15, .7):
            radial = quad(lambda y: np.exp(-mass*tau*np.cosh(y)) *
                          np.cos(mass*x*np.sinh(y)), 0, 6, epsabs=1e-14)[0]/(2*np.pi)
            exact = special.kv(0, mass*np.hypot(tau, x))/(2*np.pi)
            np.testing.assert_allclose(radial, exact, rtol=3e-11)
        w = tau-1j*eta
        def flux(x):
            distance = np.sqrt(w*w+x*x)
            return mass*w*special.kv(1, mass*distance)/(np.pi*distance)
        value = 2*quad(flux, 0, np.inf, complex_func=True, epsabs=1e-14, epsrel=1e-13)[0]
        np.testing.assert_allclose(value, np.exp(-mass*w), rtol=2e-12)
    print('signed proper-time phase via the integrated vacuum flux, j=1,3,8')


def interval_modular(mass, length):
    # Infinite-chain vacuum restricted to a finite interval. The distant second tip
    # recedes as length increases. High precision resolves nearly pure Schmidt modes.
    m = mp.mpf(mass)
    k = (2/(mp.sqrt(m*m+4)+m))**2
    def covariance(exponent):
        row = [k**(r-exponent)*mp.rf(-exponent, r)/mp.factorial(r) *
               mp.hyp2f1(-exponent, r-exponent, r+1, k*k)/2 for r in range(length)]
        return mp.matrix([[row[abs(i-j)] for j in range(length)] for i in range(length)])
    q = covariance(-mp.mpf('.5'))
    p = covariance(mp.mpf('.5'))
    root = mp.cholesky(q)
    eigen, basis = mp.eigsy(root.T*p*root)
    nu = [mp.sqrt(e) for e in eigen]
    assert min(nu) > mp.mpf('.5')
    gaps = [mp.log1p(1/(v-mp.mpf('.5'))) for v in nu]
    l = root*basis
    inv = l**-1
    t = l*mp.diag([e/v for e, v in zip(gaps, nu)])*l.T
    potential = inv.T*mp.diag([e*v for e, v in zip(gaps, nu)])*inv
    return np.array(t.tolist(), float), np.array(potential.tolist(), float)


def displaced_cuts():
    mp.mp.dps = 110
    mass, offset = .8, 2
    k = (2/(math.hypot(mass, 2)+mass))**2
    factor = 2*np.sqrt(k)*special.ellipk(1-k*k)/np.pi
    sites = np.arange(-1, 5)
    def signed(matrix, cut):
        right = sites > cut
        depth = np.where(right, sites-cut-1, cut-sites)
        entries = matrix[np.ix_(depth, depth)]
        sign = np.where(right[:, None] == right[None, :], np.where(right[:, None], 1, -1), 0)
        return entries*sign/(2*np.pi)
    errors = []
    for length in (12, 20, 28):
        t, v = interval_modular(mass, length)
        stiffness = (mass**2+2)*np.eye(len(sites)) - np.eye(len(sites), k=1)-np.eye(len(sites), k=-1)
        error = max(la.norm(signed(raw, 0)-signed(raw, offset)-factor*offset*target, 2)
                    for raw, target in [(t, np.eye(len(sites))), (v, stiffness)])
        errors.append(error)
    assert errors[2] < 5e-5 and errors[2] < errors[1] < errors[0]
    print(f'displaced cuts, energy coefficient {factor:.9f}, errors for 12,20,28 sites {errors}', flush=True)


def tensor_multipoles():
    # Positive-octant Brillouin integral. Central derivatives on the staggered
    # tensor reference and the electric curvature's two time derivatives.
    nodes, weights = special.roots_legendre(112)
    k = (nodes+1)*np.pi/2
    w = weights*np.pi/2
    v = (2*np.sin(k/2))**2
    vk2 = v[:, None, None]+v[None, :, None]+v[None, None, :]
    omega = np.sqrt(vk2)
    nz2 = v[None, None, :]/vk2
    tt = (1+6*nz2+nz2**2)/8
    ek2 = (np.sin(k)[:, None]**2+np.sin(k)[None, :]**2)[:, :, None]/2
    measure = w[:, None, None]*w[None, :, None]*w[None, None, :]
    for j in (2, 3, 4, 5):
        density = measure*tt*omega**3*ek2**(j-2)
        errors = []
        for tau in (24, 48, 96):
            profile = density*np.exp(-tau*omega)
            exponent = tau*np.sum(omega*profile)/np.sum(profile)
            errors.append(abs(exponent-(2*j+2)))
        assert errors[-1] < .025 and errors[-1] < errors[1] < errors[0]
        print(f'electric tensor j={j}: measured spectral exponent error at 24,48,96 = {errors}')


def orbital_center_test():
    # Keep full l=0,1,... basis for the chosen spherical harmonics at fixed radial energy.
    # cos(theta) maps the axially symmetric l mode to l±1 with the displayed coefficients.
    ell = np.arange(11)
    adjacent = (ell[:-1]+1)/np.sqrt((2*ell[:-1]+1)*(2*ell[:-1]+3))
    direction = np.diag(adjacent, 1)+np.diag(adjacent, -1)
    c2 = np.diag(ell*(ell+1))
    comm = c2 @ direction-direction @ c2
    np.testing.assert_allclose(comm[1, 0], 2/np.sqrt(3))
    # A physical change of center is conjugation by the actual spatial translation.
    energy = 1.7
    displacement = .002
    def translated(x):
        unitary = la.expm(-1j*x*energy*direction)
        return unitary @ (c2/energy) @ unitary.conj().T
    for frac in [1., .5]:
        x = frac*displacement
        second = (translated(x)+translated(-x)-2*translated(0))/x**2
        target = 2*energy*(np.eye(len(ell))-direction@direction)
        np.testing.assert_allclose(second[:5, :5], target[:5, :5], atol=1e-8)
    print('translated ball Casimir: double-center difference and nonzero physical momentum commutator')


def physical_shell():
    # Compute the Minkowski positive-frequency response in two independent ways:
    # time evolution of the reduced wave and angular integration of plane waves.
    eta = np.array([.0, .035, .15, .4, .8])
    for j in (0, 1, 2, 3, 7, 12):
        casimir = j*(j+1)
        slope = 2*np.exp(2*(special.gammaln((j+2)/2)-special.gammaln((j+1)/2)))
        def rhs(angle, state):
            return (state[1], -casimir*state[0]/np.cosh(angle)**2)
        solution = solve_ivp(rhs, (0., eta[-1]), [1.+0j, -1j*slope], t_eval=eta,
                             method='DOP853', rtol=2e-13, atol=2e-14)
        assert solution.success
        def plane_response(angle):
            z = np.tanh(angle)
            # Abel boundary value of the positive-energy plane waves.
            pv = quad(lambda v: special.eval_legendre(j, v), -1., 1.,
                      weight='cauchy', wvar=z, epsabs=1e-13)[0]
            return np.pi*special.eval_legendre(j, z) + 1j*pv
        angular = np.array([plane_response(x)/plane_response(0) for x in eta])
        np.testing.assert_allclose(angular, solution.y[0], rtol=3e-12, atol=3e-12)
        wronskian = -(solution.y[0].conj()*solution.y[1]).imag
        np.testing.assert_allclose(wronskian, slope, rtol=3e-12)
        if j == 2:
            assert abs(slope-8/np.pi) < 1e-13
            print(f'physical quadrupole: initial phase slope {slope:.12f}, '
                  f'Casimir root {np.sqrt(casimir):.12f}, '
                  f'finite-angle difference at 0.4 = {abs(angular[3]-np.exp(-.4j*np.sqrt(casimir))):.8f}')
    print('physical shell responses: plane-wave angular integrals agree with Cauchy evolution for six channels')


def microscopic_modular_exchange():
    from fast_penalty_dynamics_audit import finite_parent, thin_carrier_constraint
    from holomorphic_tensor_phase_audit import finite_operators

    capacity = 2
    fast, wave, states = finite_parent(capacity, thin_carrier_constraint())
    hamiltonian = capacity**2*fast + wave
    eigen, low = la.eigh(hamiltonian, subset_by_index=[0, 1])
    assert eigen[1]-eigen[0] > 1e-7
    ground = low[:, 0]
    basis = sorted({s[:6] for s in states})
    index = {s: i for i, s in enumerate(basis)}
    left = [index[s[:6]] for s in states]
    right = [index[s[6:]] for s in states]
    def wave_matrix(vector):
        matrix = np.empty((len(basis), len(basis)), dtype=vector.dtype)
        matrix[left, right] = vector
        return matrix
    vac = wave_matrix(ground)
    parity = np.array([(-1)**sum(s) for s in states])
    np.testing.assert_allclose(parity*ground, ground, atol=7e-13)
    def modular_flow(marginal):
        eig, vec = la.eigh(marginal)
        # Bounded regularization for the finite-precision logarithm.
        phases = np.exp(.23j*np.log(np.maximum(eig, 0.)+1e-6))
        return (vec*phases)@vec.T
    side_a = modular_flow(vac@vac.T)
    side_b = modular_flow(vac.T@vac)
    def signed_flow(vector):
        return (side_a@wave_matrix(vector)@side_b.conj().T)[left, right]
    np.testing.assert_allclose(signed_flow(ground), ground, atol=2e-12)
    other, b = finite_operators(12, 6, capacity, 2*capacity)
    assert states == other
    q = [(op+op.T)/np.sqrt(2) for op in b]
    shear = (q[5]-q[11])/np.sqrt(2)
    plus = (q[0]-q[2]-q[6]+q[8])/2
    single = shear@ground
    flowed = signed_flow(single)
    pair = plus@flowed
    assert la.norm(flowed-single) > 1e-3
    assert la.norm(single) > .1 and la.norm(pair) > .05
    odd_weight = la.norm(pair[parity == -1])**2
    assert odd_weight < 1e-18
    print(f'{len(states)} microscopic states: one-probe norm {la.norm(single):.8f}, '
          f'sewn pair norm {la.norm(pair):.8f}, total odd spectral weight {odd_weight:.3g}')
    crossed_modular_exchange(basis, left, right, ground, single, shear, parity,
                             (q[1]+q[7])/np.sqrt(2), hamiltonian, plus@ground)


def crossed_modular_exchange(basis, left, right, ground, single, shear, parity, uniform, hamiltonian, second_polarization):
    from tensor_vacuum_seam import crossed_block_embedding, crossed_cell_modes

    embedding = crossed_block_embedding(basis, crossed_cell_modes()[-1])
    visible = [0, 2, 4, 6, 8, 10, 12, 14]
    order = visible + [i for i in range(16) if i not in visible]
    inv_order = np.argsort(order)
    def encode(v):
        small = np.empty((len(basis),)*2, dtype=complex)
        small[left, right] = v
        physical = embedding @ small @ embedding.T
        return physical.reshape((2,)*16).transpose(order).reshape(256, 256)
    def decode(m):
        physical = m.reshape((2,)*16).transpose(inv_order).reshape(256, 256)
        return (embedding.conj().T @ physical @ embedding.conj())[left, right]
    coeff = encode(ground)
    np.testing.assert_allclose(coeff.T, coeff, atol=1e-13)
    u, singular, vh = la.svd(coeff)
    np.testing.assert_allclose(decode(coeff), ground, atol=3e-14)
    assert singular[-1] > 1e-10
    logweight = 2*np.log(singular)
    prepared = encode(single)
    reference = u.conj().T @ prepared @ vh.conj().T
    odd_mask = parity == -1
    energy, modes = la.eigh(hamiltonian[np.ix_(odd_mask, odd_mask)])
    energy_bins, idx = np.unique(energy.round(8), return_inverse=True)
    one_probe = modes.conj().T @ single[odd_mask]
    weights = np.bincount(idx, weights=abs(one_probe)**2)
    peak = np.argmax(weights)
    peak_vector = modes[:, idx == peak]@one_probe[idx == peak]/np.sqrt(weights[peak])
    images = {}
    for time in (.0, .23, -.23, .115, -.115):
        phase = np.exp(1j*time*logweight)
        propagated = u @ (phase[:, None]*reference*phase.conj()) @ vh
        active = decode(propagated)
        pair = shear @ active
        images[time] = active
        peak_overlap = np.vdot(peak_vector, (uniform@active)[odd_mask])
        odd = la.norm(pair[parity == -1])**2
        leakage = la.norm(propagated-encode(active))**2
        print(f'crossed all cells at modular time {time:+.3f}: '
              f'minimum Schmidt value {singular[-1]:.4g}, odd pair weight {odd:.9g}, '
              f'out-of-code weight {leakage:.9g}, TT-line amplitude with uniform yy {peak_overlap:.8g}')
        if time == 0:
            np.testing.assert_allclose(active, single, atol=3e-14)
        else:
            assert leakage > 1e-6
            assert odd > 1e-5
            assert abs(peak_overlap) > 1e-4
    for time in (.115, .23):
        np.testing.assert_allclose(images[time], images[-time], atol=3e-13)
    print(f'one-tensor reference line: energy {energy_bins[peak]:.8f}, '
          f'share of single-probe weight {weights[peak]/la.norm(single)**2:.8f}')

    # An unequal cut is nonfaithful on its larger side. Use only pairs of
    # populated Schmidt vectors, so the logarithm never touches a null mode.
    tensor_vac = coeff.reshape((2,)*16).transpose(inv_order)
    tensor_single = prepared.reshape((2,)*16).transpose(inv_order)
    tensor_other = encode(second_polarization).reshape((2,)*16).transpose(inv_order)
    probes = np.column_stack([single, second_polarization])
    total_gram = probes.conj().T @ probes

    for sites in ([0, 2], [0, 2, 8, 10]):
        axes = sites + [i for i in range(16) if i not in sites]
        rows = 2**len(sites)
        w = tensor_vac.transpose(axes).reshape(rows, -1)
        x = tensor_single.transpose(axes).reshape(rows, -1)
        lu, sv, rv = la.svd(w, full_matrices=False)
        assert sv[-1] > 1e-10
        x2 = tensor_other.transpose(axes).reshape(rows, -1)
        coords = np.stack([lu.conj().T @ mat @ rv.conj().T for mat in (x, x2)], axis=-1)
        weight = abs(coords[:, :, 0])**2
        transition = x @ w.conj().T
        marginal = w @ w.conj().T
        inverse_weight = np.trace(transition @ la.solve(marginal, transition.conj().T,
                                                         assume_a='pos')).real
        np.testing.assert_allclose(inverse_weight, weight.sum(), rtol=2e-12)
        support = weight.sum()/la.norm(single)**2
        assert support > 1e-10
        weight /= weight.sum()
        ell = 2*np.log(sv)
        delta = ell[:, None]-ell[None, :]
        mean = np.sum(weight*delta)
        sd = np.sqrt(np.sum(weight*(delta-mean)**2))
        amplitude = np.sum(weight*np.exp(.23j*delta))
        print(f'{rows}-row unequal cut, supported shear fraction {support:.8g}, '
              f'signed frequency mean {mean:.8g}, deviation {sd:.8g}, amplitude {amplitude:.8g}')
        def gram(mask):
            selected = coords[mask]
            return selected.conj().T @ selected
        supported_gram = gram(np.ones(delta.shape, bool))
        support_range = la.eigvalsh(supported_gram, total_gram)
        assert support_range[0] > .001 and support_range[-1] < .1
        if rows == 4:
            assert sd < 1e-10
        if rows == 16:
            near = abs(delta) < 1e-8
            w0 = la.eigvalsh(gram(near), supported_gram)[0]
            assert w0 > .100 and support_range[-1] < .052
            assert .27 < mean < .29 and .75 < sd < .76
            print(f'entire two-polarization space: supported fractions {support_range}, '
                  f'probability floor within 1e-8 of zero frequency {w0:.8g}')




def modular_continuity():
    # Two density matrices with a rotated bulk eigenbasis and a tiny
    # Schmidt value. A second rotation mixes that value with the null space.
    def rotation(i, j, angle):
        r = np.eye(4)
        c, s = np.cos(angle), np.sin(angle)
        r[i, i] = r[j, j] = c
        r[i, j], r[j, i] = -s, s
        return r

    for eps in (1e-3, 1e-6, 1e-9):
        x = np.array([.7-eps, .3, eps, 0.])
        y = np.array([.7-1.7*eps, .3, 1.7*eps, 0.])
        r = rotation(0, 1, eps) @ rotation(2, 3, .63)
        a, b = np.diag(x), (r*y) @ r.T
        delta = la.norm(a-b, 2)
        trace_distance = la.norm(a-b, 'nuc')
        for t in (.23, 1.1):
            def powers(vals, z):
                active = vals > 0
                out = np.full(4, complex(z.real == 0))
                out[active] = np.exp(z*np.log(vals[active]))
                return out
            raw = np.diag(powers(x, 1j*t)) - (r*powers(y, 1j*t)) @ r.T
            assert la.norm(raw @ np.diag(np.sqrt(x)), 'fro') <= 4*max(1, t)*np.sqrt(trace_distance)
            z = .5+1j*t
            euclidean = np.diag(powers(x, z)) - (r*powers(y, z)) @ r.T
            constant = 4*abs(np.sin(np.pi*z))/np.pi
            assert la.norm(euclidean, 2) <= constant*np.sqrt(delta)
    print('noncommuting near-singular marginal powers: Euclidean and vacuum-weighted real-time bounds')


if __name__ == '__main__':
    ball_correlators()
    tensor_multipoles()
    orbital_center_test()
    physical_shell()
    modular_continuity()
    microscopic_modular_exchange()
    displaced_cuts()
    rest_correlator()
