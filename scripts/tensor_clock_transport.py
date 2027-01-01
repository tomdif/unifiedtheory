"""Autonomous area transport and coherent clock tests on a recorded Gowdy patch."""
from itertools import product

import numpy as np
import scipy.linalg as la
import scipy.sparse as sp
from scipy.integrate import solve_ivp
from scipy.sparse.linalg import eigsh

from tensor_squeezed_plane import disk_overlap, shear, vacuum
from holomorphic_tensor_phase_audit import finite_operators


def area_registers():
    """Wave permutation with a shape unitary controlled by the area register."""
    sites, modulus = 3, 3
    states = np.array(list(product(range(modulus), repeat=2*sites)))
    density, previous = np.split(states, 2, axis=1)
    neighbors = lambda x: np.roll(x, 1, axis=1)+np.roll(x, -1, axis=1)
    future = (neighbors(density)-previous) % modulus
    images = np.column_stack((future, density))
    order = np.ravel_multi_index(images.T, (modulus,)*(2*sites))
    np.testing.assert_array_equal(np.sort(order), np.arange(len(states)))
    np.testing.assert_array_equal((neighbors(density)-future) % modulus, previous)
    rng = np.random.default_rng(427)
    joint = rng.normal(size=(len(states), 2))+1j*rng.normal(size=(len(states), 2))
    joint /= la.norm(joint)
    angle = .37*density.sum(axis=1)
    rotation = np.array([[np.cos(angle), -np.sin(angle)],
                         [np.sin(angle), np.cos(angle)]]).transpose(2, 0, 1)
    evolved = np.empty_like(joint)
    evolved[order] = np.einsum('nij,nj->ni', rotation, joint)
    np.testing.assert_allclose(np.sum(abs(evolved[order])**2, axis=1),
                               np.sum(abs(joint)**2, axis=1), atol=3e-16)
    # Fourier representation of the modular delta imposes the same update.
    roots = np.exp(2j*np.pi*np.arange(modulus)/modulus)
    np.testing.assert_allclose(np.mean(roots[:, None]**np.arange(modulus), axis=0),
                               [1,0,0], atol=2e-15)
    # Shape momentum eigenstate. Vary its terminal area velocity between
    # interfering histories, keeping the terminal area itself fixed.
    p, start, end = .73, 1., 1.8
    predicted = p*p/2*(end/start-1-np.log(end/start))
    errors = []
    for count in (20, 80, 320, 1280):
        step = (end-start)/count
        t = start+step*np.arange(count)
        epsilon = step/10
        def phase(shift):
            return -step*p**2/2*np.sum(1/(t+shift*(t-end)))
        # Negative derivative equals the backreaction to chi=-p_v.
        measured = -np.angle(np.exp(1j*(phase(epsilon)-phase(-epsilon))))/(2*epsilon)
        errors.append(abs(measured-predicted))
    assert errors[-1] < errors[0]/55 and errors[-1] < 1e-4
    print(f'{len(states)} reversible area states; phase backreaction {predicted:.8f}, errors {errors}')


def native_exchange():
    """The comparison uses fixed SWAPs and actual finite collective-spin vectors."""
    states, _ = finite_operators(2, 2, 4, 4)
    u, v = [vacuum(4, shear(*point), states) for point in ((.25,.11),(-.17,.29))]
    pair = np.outer(u,v)
    expectation = np.vdot(pair, pair.T).real
    np.testing.assert_allclose(expectation, abs(u@v)**2)
    # A full swap of two independent pairs, acting on all four local registers.
    two = np.einsum('ij,kl->ijkl', pair, pair)
    np.testing.assert_allclose(np.vdot(two, two.transpose(1,0,3,2)), expectation**2)
    # For a two-vertex chain the averaged positive square is not the square
    # of the averaged incidence at finite replica count. Check its variance term.
    for replicas in (1, 3, 7):
        from math import comb
        counts = np.arange(replicas+1)
        law = np.array([comb(replicas,k) for k in counts])*(
            (1+expectation)/2)**counts*((1-expectation)/2)**(replicas-counts)
        control = 2*counts/replicas-1
        averaged = sum(prob*np.outer([1,-s], [1,-s]) for prob,s in zip(law,control))
        target = np.outer([1,-expectation], [1,-expectation])
        target[1,1] += (1-expectation**2)/replicas
        np.testing.assert_allclose(averaged, target)
    print(f'finite-spin swap expectation {expectation:.8f}; replica variance and the physical bond square agree')


def gowdy_patch(n, length=.75, k=.8, momentum=.65):
    """Independent two-polarization solution in hyperbolic polar coordinates."""
    h = length/n
    i, j = np.indices((n+1, n+1))
    t, x = 1+h*(i+j), h*(i-j)

    def rhs(time, variables):
        r, velocity, angle, lapse = variables
        sh, ch = np.sinh(r), np.cosh(r)
        angular = momentum/(time*sh**2)
        return [velocity, sh*ch*(angular**2-k*k)-velocity/time, angular,
                time*(velocity**2+sh**2*(angular**2+k*k))]

    sol = solve_ivp(rhs, (1, 1+2*length), [.84,.18,.27,0], dense_output=True,
                    rtol=2e-12, atol=2e-14)
    assert sol.success
    radial, _, phase, lapse = sol.sol(t.ravel())
    z = np.tanh(radial/2)*np.exp(1j*(k*x.ravel()+phase))
    expected_log = (lapse+2*k*momentum*x.ravel())/4
    sites = i*(n+1)+j
    tails = np.r_[sites[:-1,:].ravel(), sites[:,:-1].ravel()]
    heads = np.r_[sites[1:,:].ravel(), sites[:,1:].ravel()]
    powers = np.floor(t.ravel()[tails]/(2*h)+1e-11).astype(int)
    assert powers.min() > 0
    # Stable even as each comparison approaches identity.
    lost = abs(z[tails]-z[heads])**2/((1-abs(z[tails])**2)*(1-abs(z[heads])**2))
    log_alpha = -powers*np.log1p(lost)
    alpha = np.exp(log_alpha)
    np.testing.assert_allclose(alpha, disk_overlap(z[tails], z[heads])**powers, rtol=2e-13)
    rows = np.arange(len(heads))
    incidence = sp.coo_matrix((np.r_[np.ones(len(tails)), -alpha],
                               (np.r_[rows, rows], np.r_[tails, heads])),
                              shape=(len(tails), sites.size)).tocsr()
    ham = (incidence.T@incidence).tocsc()
    vals, vecs = eigsh(ham, k=1, sigma=-1e-6, which='LM',
                       v0=np.ones(sites.size))
    ground = vecs[:, 0]*np.sign(vecs[0, 0])
    assert min(ground) > 0
    probability = ground**2
    defect = np.max(abs(np.log(probability/probability[0])-expected_log))
    # Same areal time on opposite sides; the Kasner prefactor cancels.
    right, left = sites[-1,0], sites[0,-1]
    ratio = probability[right]/probability[left]
    np.testing.assert_allclose(np.exp(expected_log[right]-expected_log[left]),
                               np.exp(k*momentum*length), atol=1e-12)
    return ham, ground, (left, right), ratio, defect, vals[0]


def clock_channel(ham, ground, site, density, energies, elapsed):
    """Exact clock coherences after tracing every exchange carrier, no conditioning."""
    n = len(ground)
    total = n*density
    occupied = []
    for energy in energies:
        one = ham.toarray()
        one[site,site] += energy/density
        spectrum, vectors = la.eigh(one)
        occupied.append(vectors@(np.exp(-1j*elapsed*spectrum)*(vectors.T@ground)))
    overlaps = np.array([[np.vdot(left, right)**total for right in occupied] for left in occupied])
    rate = n*ground[site]**2
    predicted = np.exp(-1j*elapsed*rate*(energies[None,:]-energies[:,None]))
    error = np.max(abs(overlaps-predicted))
    # The Duhamel error for each pure branch is at most this universal bound.
    bound = 2*abs(elapsed)*max(abs(energies))*np.sqrt(rate/density)
    assert error < bound
    gaps = energies[1:]-energies[0]
    inferred = -np.angle(overlaps[0,1:])/(elapsed*gaps)
    return inferred, np.min(abs(overlaps)), error


def coherent_clocks():
    expected = np.exp(.8*.65*.75)
    records = []
    for n in (8, 16, 32, 64):
        ham, ground, sites, ratio, defect, floor = gowdy_patch(n)
        records.append((n,ratio,defect,floor))
    assert records[-1][2] < records[0][2]/5 and abs(records[-1][1]-expected) < .016
    print(f'analytic simultaneous-clock ratio {expected:.9f}; mesh, measured ratio, worst log error, ground energy')
    for row in records:
        print('  %d  %.9f  %.5g  %.5g' % row)

    ham, ground, (left,right), expected_mesh, _, _ = gowdy_patch(8)
    # Spectrum of a three-level exchange clock with unequal gaps; no clock
    # spectrum or area-dependent rate enters the carrier Hamiltonian.
    clock = np.array([[0.,.51,.17],[.51,0.,.92],[.17,.92,0.]])
    energies = la.eigvalsh(clock)
    errors = []
    for density in (2,8,32,128):
        l, lvis, lerr = clock_channel(ham, ground, left, density, energies, .64)
        r, rvis, rerr = clock_channel(ham, ground, right, density, energies, .64)
        errors.append(max(lerr,rerr))
        observed = r/l
        print(f'  carrier density {density}, gap ratios {observed}, visibility >= {min(lvis,rvis):.8f}')
    assert max(abs(observed-expected_mesh)) < 8e-4 and errors[-1] < errors[0]/45


def finite_spin_clock():
    """Trace the full swap-controlled two-site clock, including every spin branch."""
    from scipy.stats import binom

    states, _ = finite_operators(2, 2, 4, 4)
    u, v = [vacuum(4, shear(*point), states) for point in ((.25,.11),(-.17,.29))]
    alpha = np.vdot(np.outer(u,v), np.outer(v,u)).real
    reference = np.array([alpha,1.])/np.sqrt(1+alpha**2)
    energies = np.array([-.7,.18,1.24])
    gaps = energies[1:]-energies[0]
    elapsed = .61
    density = 128

    def phases(replicas,site):
        counts = np.arange(replicas+1)
        swaps = 2*counts/replicas-1
        weights = binom.pmf(counts,replicas,(1+alpha)/2)
        branches = []
        for e in energies:
            aa = 1+(e/density if site==0 else 0)
            bb = swaps**2+(e/density if site==1 else 0)
            center, diag = (aa+bb)/2,(aa-bb)/2
            norm = np.sqrt(diag**2+swaps**2)
            applied = np.stack([diag*reference[0]-swaps*reference[1],
                                -swaps*reference[0]-diag*reference[1]],axis=1)
            branches.append(np.exp(-1j*elapsed*center)[:,None]*(
                np.cos(elapsed*norm)[:,None]*reference
                -1j*elapsed*np.sinc(elapsed*norm/np.pi)[:,None]*applied))
        overlap = np.array([weights@np.sum(branches[0].conj()*b,axis=1)**(2*density)
                            for b in branches[1:]])
        return -np.angle(overlap)/(elapsed*gaps), min(abs(overlap))

    ideal = 1/alpha**2
    for replicas in (1,16,256,4096):
        a, va = phases(replicas,0)
        b, vb = phases(replicas,1)
        ratio = b/a
        print(f'  full native clock, {replicas} swaps, gap ratios {ratio}, visibility >= {min(va,vb):.7f}')
    assert max(abs(ratio-ideal)) < .002 and min(va,vb)>.99


if __name__ == '__main__':
    area_registers()
    native_exchange()
    coherent_clocks()
    finite_spin_clock()
