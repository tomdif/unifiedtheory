"""Test a two-cell Heisenberg exchange through the original virtual triplets."""
import numpy as np
from scipy import linalg as la


def pair_spins():
    # Cartesian spin-one representation of the triplets of qubit pairs (12),(34).
    cross = []
    for axis in np.eye(3):
        cross.append(1j*np.cross(axis, np.eye(3)).T)
    diff = [np.kron(j, np.eye(3))-np.kron(np.eye(3), j) for j in cross]
    np.testing.assert_allclose(sum(j@j for j in cross), 2*np.eye(3))
    return diff


def tensor_bond():
    mu, gap = .65, 3.
    blank = np.eye(3).ravel()/np.sqrt(3)
    shear = np.array([[0., 0., 1.], [0., 0., 0.], [1., 0., 0.]]).ravel()/np.sqrt(2)
    axial = np.diag([1., -2., 1.]).ravel()/np.sqrt(6)
    symmetric = (np.eye(9)+np.eye(9).reshape(3, 3, 9).transpose(1, 0, 2).reshape(9, 9))/2
    triplet = np.eye(9)-symmetric
    quintet = symmetric-np.outer(blank, blank)
    cell = mu*quintet+gap*triplet
    onsite = np.kron(cell, np.eye(9))+np.kron(np.eye(9), cell)
    diff = pair_spins()
    bond = sum(np.kron(d, d) for d in diff)
    active = np.kron(symmetric, symmetric)
    high = np.kron(triplet, triplet)
    np.testing.assert_allclose(bond@active, high@bond@active, atol=1e-13)
    hard = np.kron(shear, blank)
    pair = np.kron(shear, axial)
    vertex = np.vdot(bond@hard, bond@pair).real
    np.testing.assert_allclose(vertex, -4*np.sqrt(2)/3)
    # The energy-dependent low block has an exact single virtual denominator.
    # Check the whole 36-dimensional projected resolvent off all real poles.
    vals, vecs = la.eigh(active)
    columns = vecs[:, vals > .5]
    z = .3+.27j
    coupling = .14
    projected = columns.conj().T @ la.solve(z*np.eye(81)-onsite-coupling*bond, columns)
    down = columns.conj().T @ (onsite+(coupling**2/(z-2*gap))*bond@high@bond) @ columns
    np.testing.assert_allclose(projected, la.inv(z*np.eye(36)-down), atol=7e-14)

    def probe(mode):
        return np.outer(mode, blank)+np.outer(blank, mode)
    one = np.kron(probe(shear), np.eye(9))
    two = np.kron(probe(shear), probe(axial))
    coefficient = vertex/(mu*(2*gap-mu))
    errors = []
    for g in (.08, .04, .02, .01):
        energy, vectors = la.eigh(onsite+g*bond)
        ground = vectors[:, 0]
        window = abs(energy-energy[0]-mu)<mu/3
        assert window.sum() == 10 and energy[1]-energy[0] > .5
        chosen = vectors[:, window]
        # Vacuum one-point functions vanish by rotations; the two eigenprojected
        # open amplitudes use the same actual ground state and physical time.
        np.testing.assert_allclose(np.vdot(ground, one@ground), 0., atol=1e-12)
        line = np.vdot(chosen.conj().T@one@ground, chosen.conj().T@two@ground)
        errors.append(abs(line.real/g**2-coefficient))
        assert abs(line.imag)<1e-13
        print(f'exchange {g:.3f}, connected line {line.real:+.10g}, coefficient {line.real/g**2:+.9f}')
    assert errors[-1] < 5e-4 and all(3.5 < a/b < 4.5 for a, b in zip(errors, errors[1:]))
    print(f'independent virtual-triplet coefficient {coefficient:+.9f}')

    # Check the homogeneous strain series in the degenerate symmetric manifold.
    # The Schur term at z=0 is evaluated in exact qubit-derived spin matrices.
    direction = axial.reshape(3, 3)
    a = 2/np.sqrt(3)
    def homogeneous(amplitude):
        local = (blank+amplitude*axial)/np.sqrt(1+amplitude**2)
        product = np.kron(local, local)
        measured = -la.norm(bond@product)**2/(2*gap)
        c = (a*np.eye(3)-amplitude*direction)/np.sqrt(1+amplitude**2)
        np.testing.assert_allclose(measured, -2*np.trace(c@c@c@c)/gap, atol=1e-13)
        return measured
    for amplitude in (.05, .02, .01):
        plus, minus, zero = (homogeneous(t) for t in (amplitude, -amplitude, 0.))
        cubic = (plus-minus)/(2*amplitude**3)
        quadratic = (plus+minus-2*zero)/(2*amplitude**2)
        np.testing.assert_allclose(cubic, 8*a*np.trace(direction@direction@direction)/gap, rtol=.007)
        np.testing.assert_allclose(quadratic, 16/(3*gap), rtol=.01)
    print('homogeneous quadratic and cubic potentials survive on the exchange bond')



def filtered_bond():
    # The resonant intermediate pair is the antisymmetric tensor product
    # of the two local triplets. Build the projection on the actual spin space.
    mu, gap = .65, 3.
    eye = np.eye(3)
    blank = eye.ravel()/np.sqrt(3)
    e = np.diag([1., -1., 0.]).ravel()/np.sqrt(2)
    f = np.diag([-1., -1., 2.]).ravel()/np.sqrt(6)
    swap9 = np.eye(9).reshape(3, 3, 9).transpose(1, 0, 2).reshape(9, 9)
    symmetric = (np.eye(9)+swap9)/2
    triplet = np.eye(9)-symmetric
    cell = mu*(symmetric-np.outer(blank, blank))+gap*triplet
    onsite = np.kron(cell, np.eye(9))+np.kron(np.eye(9), cell)
    dd = pair_spins()
    d = np.array([1., 0., 1.])/np.sqrt(2)
    w = np.outer(d, d)-4*eye/7
    link = sum(w[i, j]*np.kron(dd[i], dd[j]) for i in range(3) for j in range(3))
    swap81 = np.eye(81).reshape(9, 9, 81).transpose(1, 0, 2).reshape(81, 81)
    high = np.kron(triplet, triplet)@(np.eye(81)-swap81)/2
    t = high@link@np.kron(symmetric, symmetric)
    interaction = t+t.conj().T
    vacuum = np.kron(blank, blank)
    a = (np.kron(e, blank)-np.kron(blank, e))/np.sqrt(2)
    b = (np.kron(e, f)-np.kron(f, e))/np.sqrt(2)
    coefficient = np.vdot(t@a, t@b).real
    np.testing.assert_allclose(coefficient, -np.sqrt(2)/3, atol=1e-13)
    for q in [blank, e, f, blank+.43*e-.27j*f]:
        np.testing.assert_allclose(t@np.kron(q, q), 0, atol=2e-14)
    ratios = []
    for g in (.08, .04, .02, .01):
        vals, vec = la.eigh(onsite+g*interaction)
        np.testing.assert_allclose(abs(np.vdot(vec[:, 0], vacuum)), 1, atol=1e-12)
        near = abs(vals-mu)<mu/3
        assert near.sum() == 10
        amp = np.vdot(vec[:, near].conj().T@a, vec[:, near].conj().T@b).real
        ratios.append(amp/g**2)
    predicted = coefficient/(mu*(2*gap-mu))
    assert abs(ratios[-1]-predicted) < 2e-5
    print(f'filtered microscopic exchange, line coefficient at g=.01 {ratios[-1]:.9f}, '
          f'perturbative prediction {predicted:.9f}')


def cubic_identities():
    from itertools import permutations, product
    from fractions import Fraction
    from math import lcm
    axes = np.eye(3, dtype=np.int64)
    directions = [(v, Fraction(2, 21)) for v in axes]
    directions += [(axes[i]+s*axes[j], Fraction(8, 105))
                   for i, j in ((0, 1), (0, 2), (1, 2)) for s in (-1, 1)]
    directions += [(np.array([1, i, j]), Fraction(9, 140))
                   for i, j in product((-1, 1), repeat=2)]
    assert sum(w for _, w in directions) == 1
    # Verify every even-total monomial through order six, using antipodal pairs.
    def double_fac(n):
        return np.prod(list(range(n, 0, -2)), dtype=int).item()
    for order in range(0, 7, 2):
        for x in range(order+1):
            for y in range(order-x+1):
                powers = (x, y, order-x-y)
                expected = 0 if any(p%2 for p in powers) else Fraction(
                    int(np.prod([double_fac(p-1) for p in powers])), double_fac(order+1))
                actual = sum(w*int(np.prod(v**powers))/int(v@v)**(order//2) for v, w in directions)
                assert actual == expected

    # For W = vv^T/(v.v) + u I, the commutator with I vanishes.
    # Store two integer contractions for the constant and linear term in u.
    # All derivative and bond-direction denominators are kept exactly.
    coeffs = [(w/(2*int(v@v)**3), w/(2*int(v@v)**2)) for v, w in directions]
    den = lcm(*(x.denominator for cs in coeffs for x in cs))
    v = np.array([k for k, _ in directions])
    vv = v[:, :, None]*v[:, None, :]
    weights = np.array([[int(x*den) for x in cs] for cs in coeffs], dtype=np.int64)
    def evaluate(ks, hs):
        i1 = i2 = const = slope = 0
        for i, j, k in permutations(range(3)):
            S, H, F = hs[i], hs[j], hs[k]
            i1 += int(np.trace(S@H@F)*(ks[j]@ks[k]))
            i2 += int((ks[j]@S@ks[k])*np.trace(H@F))
            momenta = (v@ks[j])*(v@ks[k])
            linear = H@vv-vv@H
            cross = S@vv@F-F@vv@S
            a0 = (linear*cross).sum(axis=(1, 2))
            a1 = (linear*(S@F-F@S)).sum(axis=(1, 2))
            const += int((weights[:, 0]*momenta)@a0)
            slope += int((weights[:, 1]*momenta)@a1)
        assert 105*const == den*(-8*i1-6*i2), (const, i1, i2)
        assert 105*slope == den*(-28*i1-14*i2), (slope, i1, i2)
        return i1, i2

    seen = []
    z = axes[2]
    for b, c in product(range(-3, 4), repeat=2):
        ks = [axes[0], np.array([b, c, 0]), np.array([-1-b, -c, 0])]
        pols = []
        for k in ks:
            trans = np.cross(z, k)
            pols.append([np.outer(trans, trans)-(k@k)*np.outer(z, z),
                         np.outer(z, trans)+np.outer(trans, z)])
        seen.extend(evaluate(ks, h) for h in product(*pols))
    assert np.linalg.matrix_rank(np.array(seen)) == 2
    # A zero momentum leg has five traceless shapes, beyond the two helicities.
    ks = [np.zeros(3, dtype=int), z, -z]
    hard = [np.diag([1, -1, 0]), np.outer(axes[0], axes[1])+np.outer(axes[1], axes[0])]
    soft = [np.diag([1, -1, 0]), np.diag([1, 1, -2])]
    soft += [np.outer(axes[i], axes[j])+np.outer(axes[j], axes[i])
             for i, j in ((0, 1), (1, 2), (2, 0))]
    for s, h, f in product(soft, hard, hard):
        evaluate(ks, (s, h, f))
    u = Fraction(-4, 7)
    assert (8+28*u, 6+14*u) == (-8, -2)
    # Probe the clamped target metric on the full two-polarization plane
    # at finite background radius, using the same physical bond directions.
    a = 2/np.sqrt(3)
    hp = np.diag([1., -1., 0.])/np.sqrt(2)
    hx = (np.outer(axes[0], axes[1])+np.outer(axes[1], axes[0]))/np.sqrt(2)
    A = a**2/42
    B = 19/735
    def metric(r, vel):
        total = 0.
        for vector, weight in directions:
            d = vector/la.norm(vector)
            w = np.outer(d, d)-4*np.eye(3)/7
            q = r*hp
            link = (a*(vel@w-w@vel)+q@w@vel-vel@w@q)/(2*(1+r*r))
            total += float(weight)*d[2]**2*la.norm(link)**2
        return total
    for r in (0., .18, .7):
        np.testing.assert_allclose(metric(r, hp), A/(1+r*r)**2)
        np.testing.assert_allclose(metric(r, hx), (A+B*r*r)/(1+r*r)**2)
    np.testing.assert_allclose(4-3*(B/A), 109/70)
    print('392 exact TT interpolation entries and 20 homogeneous-leg entries: '
          'the filtered compass ratio -4/7 gives the Einstein spatial cubic')


if __name__ == '__main__':
    tensor_bond()
    filtered_bond()
    cubic_identities()
