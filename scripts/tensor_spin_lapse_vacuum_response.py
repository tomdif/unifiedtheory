"""Retarded lapse response in a single finite spin register, in units hbar=1."""
from itertools import product

import numpy as np
import scipy.linalg as la
import scipy.sparse as sp
from scipy.integrate import quad_vec
from scipy.sparse.linalg import expm_multiply


def circle(n):
    shift = np.roll(np.eye(n), 1, axis=1)
    return 6*np.eye(n)+shift+shift.T, np.eye(n)+shift


def local_fiber(capacity, spectator):
    """Exact trace ladder on the symmetric block at fixed other occupations."""
    trace = np.arange(1, capacity-spectator+1)
    return sp.diags(np.sqrt(trace*(1-(spectator+trace-1)/capacity)), 1,
                    shape=(len(trace)+1, len(trace)+1), format="csr")


def site(matrix, i, dims):
    left = int(np.prod(dims[:i]))
    right = int(np.prod(dims[i+1:]))
    return sp.kron(sp.eye(left), sp.kron(matrix, sp.eye(right)), format="csr")


def spin_hamiltonians(capacity, spectators):
    n = len(spectators)
    gram, _ = circle(n)
    ladders = [local_fiber(capacity, m) for m in spectators]
    dims = [b.shape[0] for b in ladders]
    lowers = [site(b, i, dims) for i, b in enumerate(ladders)]
    bending = 2*sum(gram[i,j]*(lowers[i].T@lowers[j])
                    for i,j in zip(*np.nonzero(gram)))
    weak = sp.csr_matrix(bending.shape)
    mass = (2*n)**-4
    for j, b in enumerate(ladders):
        q, pi = (b+b.T)/np.sqrt(2), (b-b.T)/np.sqrt(2)
        count = sp.diags(np.arange(dims[j])+spectators[j])
        on = (pi.T@pi+mass*(q@q))/2 + q@q
        on += mass*(5*count/(2*capacity)+count.power(3)/capacity**2)
        weak += site(on, j, dims)/capacity**2
    return lowers, bending, weak


def qubit_response():
    n = 5
    load = 1/5
    gram, incidence = circle(n)
    lowers, bend, weak = spin_hamiltonians(1, [0]*n)
    h = (bend+weak).toarray()
    x = np.array([.41, -.67, .33, .83, -.21])
    probe = [b.toarray()+b.T.toarray() for b in lowers]
    slope = -9*np.sqrt(load)*np.einsum("i,ijk->jk", incidence@x, probe)
    eps = 2e-5

    def mean_at(s):
        _, vectors = la.eigh(h+s*slope, subset_by_index=(0, 0))
        v = vectors[:,0]
        return np.einsum("j,ijk,k->i", v, probe, v)/(2*np.sqrt(load))

    raw = (mean_at(eps)-mean_at(-eps))/(2*eps)
    delta = (7/2)*(2*n)**-4
    magnon = 2*gram+delta*np.eye(n)
    prediction = 9*la.solve(magnon, incidence@x)
    err = la.norm(raw-prediction)
    assert err < 2e-9
    omega = np.eye(h.shape[0])[0]
    t = .428
    u = la.expm(-1j*t*h)
    evolved = u.conj().T @ lowers[2].toarray() @ u
    comm = evolved@lowers[1].T-lowers[1].T@evolved
    eigenvalue = la.expm(-1j*t*magnon)[2,1]
    np.testing.assert_allclose(comm@omega, eigenvalue*omega, atol=2e-14)
    np.testing.assert_allclose(comm.conj().T@omega, eigenvalue.conj()*omega, atol=2e-14)
    target = 4*la.solve(gram, incidence)
    static_error = la.norm(8*la.solve(magnon, incidence)-target, 2)
    spectral = la.eigh(magnon-delta*np.eye(n))
    vals, vecs = spectral
    finite_errors = []
    for duration in (1, 3, 6, 12):
        transient = np.exp(-.5j*duration*vals)*np.sinc(vals/(2*np.pi))**duration
        measured = 8*(vecs*((1-transient)/vals))@vecs.T@incidence
        defect = la.norm(measured-target, 2)
        assert defect <= 2*4.**-duration+1e-14
        finite_errors.append(defect)
        if duration == 3:
            evals, all_modes = la.eigh(h)
            transitions = all_modes.T @ np.column_stack([b.T@omega for b in lowers])

            def integrand(s):
                v = duration-s
                cdf = sum(c*max(0., v-j)**3 for j,c in enumerate([1,-3,3,-1]))/6
                ph = np.exp(-1j*(evals-evals[0]-delta)*s)
                return 8j*cdf*(transitions.T*ph)@transitions@incidence

            direct, _ = quad_vec(integrand, 0, duration, points=[1,2],
                                 epsabs=2e-13, epsrel=2e-13)
            np.testing.assert_allclose(direct, measured, atol=3e-14)
    print(f"Full qubit ground finite difference {err:.3g}, static mass defect {static_error:.3g}")
    print("Compact switched response errors", " ".join(f"{e:.3g}" for e in finite_errors))


def one_trace_maps(capacity, configurations):
    n = len(configurations[0])
    zero_dim = len(configurations)
    columns = [(k, i) for k, occ in enumerate(configurations)
               for i in range(n) if occ[i] < capacity]
    ladders = np.zeros((n, zero_dim, len(columns)))
    for j, (k, i) in enumerate(columns):
        ladders[i,k,j] = np.sqrt(1-configurations[k][i]/capacity)
    return ladders


def shared_configuration_test():
    n, capacity = 4, 3
    gram, incidence = circle(n)
    target = 4*la.solve(gram, incidence)
    # One physical excitation localized at arbitrary sites; other sectors include
    # a near-full block and a full block. Superpositions lie in the very same space.
    configurations = [row.astype(int) for row in np.eye(n)]
    configurations += [np.array([2,0,1,0]), np.array([3,0,0,0])]
    ladders = one_trace_maps(capacity, configurations)
    hh = 2*sum(gram[i,j]*ladders[i].T@ladders[j] for i,j in zip(*np.nonzero(gram)))
    inverse = la.solve(hh, np.eye(len(hh)), assume_a="pos")
    kernels = np.array([[ladders[i]@inverse@ladders[j].T for j in range(n)] for i in range(n)])
    benchmark = la.inv(2*gram)
    n_good = len(configurations)-1
    np.testing.assert_allclose(kernels[:,:,:n_good,:n_good],
                               benchmark[:,:,None,None]*np.eye(n_good), atol=3e-16)
    sat = kernels[:,:,-1,-1]
    np.testing.assert_allclose(sat[0], 0)
    np.testing.assert_allclose(sat[1:,1:], la.inv(2*gram[1:,1:]), atol=3e-16)
    assert la.norm(sat-benchmark, 2) > .08
    springs = []
    for i in range(n):
        bond = np.zeros((n,n))
        bond[i,(i+1)%n] = bond[(i+1)%n,i] = 1
        springs.append(bond)

    def clocks(x):
        coefficients = 8*np.einsum("ijab,j->iab", kernels[:,:,:n,:n], incidence@x)
        native = sum((c@b+b@c)/2 for c,b in zip(coefficients, springs))
        ideal = np.einsum("i,ijk->jk", target@x, springs)
        return native, ideal

    a, ideal_a = clocks([1., .1, -.6, -.4])
    b, ideal_b = clocks([-.4, .9, .5, -.8])
    mixed = a@b-b@a
    err = la.norm(mixed-(ideal_a@ideal_b-ideal_b@ideal_a), 2)
    assert la.norm(mixed,2) > .05 and err < 4e-15
    print(f"Same-block mixed clock norm {la.norm(mixed,2):.6g}, defect {err:.3g}, "
          f"saturated inverse defect {la.norm(sat-benchmark,2):.6g}")


def weak_term_test():
    t = .359
    errs = []
    for capacity in (3, 6, 12):
        lowers, bend, weak = spin_hamiltonians(capacity, [1,0,0])
        omega = np.zeros(bend.shape[0])
        omega[0] = 1

        def response(h):
            def evolve(time, state):
                return expm_multiply((-1j*time)*h, state)
            first = evolve(-t, lowers[1]@evolve(t, lowers[0].T@omega))
            second = lowers[0].T@evolve(-t, lowers[1]@evolve(t, omega))
            return first-second

        errs.append(la.norm(response(bend+weak)-response(bend)))
    assert errs[-1] < errs[1] < errs[0]
    print("Weak auxiliary versus bending, finite-time response on one spectator:",
          " ".join(f"{e:.6g}" for e in errs))


def autonomous_evolution():
    """Exact evolution on all trace levels with one mobile physical excitation."""
    n, capacity = 3, 2
    gram, incidence = circle(n)
    u = incidence @ [.8, -.45, .2]
    basis = [(p, t) for p in range(n)
             for t in product(*(range(1+capacity-int(i==p)) for i in range(n)))]
    locate = {v: k for k,v in enumerate(basis)}
    dim = len(basis)
    lowers = np.zeros((n,dim,dim))
    bonds = np.zeros_like(lowers)
    for k, (p, t) in enumerate(basis):
        for i in range(n):
            if t[i]:
                new = list(t)
                new[i] -= 1
                val = np.sqrt(t[i]*(1-(t[i]+int(p==i)-1)/capacity))
                lowers[i,locate[p,tuple(new)],k] = val
            j = (i+1)%n
            if p==i and t[j] < capacity:
                dest = locate[j,t]
                val = np.sqrt((1-t[i]/capacity)*(1-t[j]/capacity))
                bonds[i,dest,k] = bonds[i,k,dest] = val
    bend = 2*sum(gram[i,j]*lowers[i].T@lowers[j] for i,j in zip(*np.nonzero(gram)))
    drive = -sum(weight*(b+b.T) for weight,b in zip(u,lowers))
    stress = 4*sum(e@b+b.T@e for e,b in zip(bonds,lowers))
    low = [locate[p,(0,)*n] for p in range(n)]
    high = [k for k in range(dim) if k not in low]
    gap = la.eigvalsh(bend[np.ix_(high,high)])[0]
    assert gap >= 8*(1-1/capacity)-1e-12
    inverse_source = la.solve(2*gram,u)
    scalar = u@inverse_source
    effective = sum(8*f*e[np.ix_(low,low)] for f,e in zip(inverse_source,bonds))
    slow_t = .8
    ideal = la.expm(-1j*slow_t*effective)
    errors = []
    leaks = []
    for lam in (.25, .125, .0625, .03125, .015625):
        values, modes = la.eigh(bend+lam*drive+lam**2*stress)
        # Remove only the independently calculated scalar part of the vacuum energy.
        phase = np.exp(-1j*slow_t*(values+lam**2*scalar)/lam**3)
        evolution = (modes*phase)@modes[low].T
        errors.append(la.norm(evolution[low]-ideal,2))
        leaks.append(la.norm(evolution[high],2))
    assert all(b < a for a,b in zip(errors,errors[1:]))
    assert .35 < errors[-1]/errors[-2] < .65 and leaks[-1] < .005
    # A trace-even physical hopping is allowed in the unmodified comparison.
    even = bend+.37*sum(bonds)
    def evolve_profile(sign):
        unitary = np.eye(dim)
        for duration, source in [(.31,drive), (.45,lowers[0]+lowers[0].T)]:
            unitary = la.expm(-1j*duration*(even+sign*source)) @ unitary
        return unitary[np.ix_(low,low)]
    parity_error = la.norm(evolve_profile(1)-evolve_profile(-1), 2)
    assert parity_error < 1e-13
    odd_signal = la.norm(ideal-ideal.conj().T,2)
    assert odd_signal > .25
    print(f"Full local evolution (dimension {dim}, gap {gap:.6g}) at slow t={slow_t}:")
    print("  projected defects:", " ".join(f"{x:.6g}" for x in errors))
    print("  excitation leakage:", " ".join(f"{x:.6g}" for x in leaks))
    print(f"Unmodified signed-profile compressed evolution difference {parity_error:.3g}; "
          f"desired signed-clock difference {odd_signal:.6g}")


if __name__ == "__main__":
    qubit_response()
    shared_configuration_test()
    weak_term_test()
    autonomous_evolution()
