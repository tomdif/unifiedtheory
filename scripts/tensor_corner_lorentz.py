"""Lorentz boost of a gravitational face and its two modular transition probabilities."""

from functools import lru_cache, partial, reduce

import numpy as np
import mpmath as mp
from scipy.integrate import quad
from scipy.special import betaln, gammaln, loggamma
from scipy.sparse import csr_matrix
from scipy.sparse.linalg import expm_multiply
from sympy import Rational
from sympy.physics.wigner import clebsch_gordan

from tensor_corner_regge import GAMMA


def integral(f, lo, hi):
    return quad(f, lo, hi, epsabs=2e-11, epsrel=2e-11, limit=200)[0]


def complex_integral(f, lo, hi):
    return integral(lambda x: f(x).real, lo, hi) + 1j*integral(lambda x: f(x).imag, lo, hi)


def log_density(k, j, m, rho):
    """Log spectral density of K_z in the lowest rotation multiplet of (j,rho)."""
    a, d = j-m+1, j+m+1
    first = (a+1j*(k-rho))/2
    second = (d-1j*(rho+k))/2
    return (2*(loggamma(first)+loggamma(second)-loggamma(j+1-1j*rho)).real
            - np.log(4*np.pi) - betaln(a, d))


def boost_overlap(eta, j, m, rho):
    """Spinor-sphere integral before taking the Mellin transform."""
    a, d = j-m+1, j+m+1

    def integrand(x):
        norm = np.exp(eta)*x + np.exp(-eta)*(1-x)
        log_weight = (d-1)*np.log(x) + (a-1)*np.log1p(-x) - betaln(d, a)
        return np.exp(log_weight + m*eta + (-j-1+1j*rho)*np.log(norm))

    return complex_integral(integrand, 0, 1)


def check_spectrum():
    for j, m, rho in [(0.5, 0.5, 0.4), (2, -1, 1.7), (3, 0, -1.3), (4.5, 4.5, 2.2)]:
        density = lambda k: np.exp(log_density(k, j, m, rho))
        expected_mean = rho*m/(j+1)
        assert abs(integral(density, -80, 80)-1) < 1e-11
        assert abs(integral(lambda k: k*density(k), -80, 80)-expected_mean) < 1e-11
        if j == m:
            variance = integral(lambda k: (k-expected_mean)**2*density(k), -80, 80)
            assert abs(variance - (1+(rho/(j+1))**2)*(2*j+1)/(2*j+3)) < 2e-11
        for eta in (-0.8, 0.4):
            via_spectrum = complex_integral(lambda k: np.exp(1j*k*eta)*density(k), -80, 80)
            assert abs(via_spectrum-boost_overlap(eta, j, m, rho)) < 4e-11
        for sign in (-1, 1):
            tail = lambda t: log_density(sign*t, j, m, rho)+np.pi*t-2*j*np.log(t)
            assert abs(tail(100000)-tail(200000)) < 0.0002
    print("Mellin spectrum agrees with sphere overlaps, moments and both fixed-spin tails.")


def limiting_density(x, beta):
    y = x-beta
    return np.exp(-y*np.arctan(beta))/(2*np.sqrt(1+beta**2)*np.cosh(np.pi*y/2))


def check_high_spin_limit():
    beta = GAMMA
    for eta in (-0.8, 0.4):
        expected = np.exp(1j*beta*eta)/(np.cosh(eta)+1j*beta*np.sinh(eta))
        observed = complex_integral(lambda x: np.exp(1j*x*eta)*limiting_density(x, beta), -60, 60)
        assert abs(observed-expected) < 1e-12
    for j in (20, 200, 2000):
        xs = np.linspace(-4, 4, 25)
        p = np.exp(log_density(beta*j+xs, j, j, beta*(j+1)))
        error = max(abs(p-limiting_density(xs, beta)))
        assert error < 0.4/j
        print(f"j={j:4d}   max centered density error on grid = {error:.3g}")


def check_exponential_concentration():
    for beta in (-0.7, GAMMA, 2.25*GAMMA):
        for j in (0.5, 5, 50, 200):
            for t in (-0.28, 0.28):
                moment = integral(lambda x: np.exp(t*x+log_density(beta*j+x, j, j, beta*(j+1))), -70, 70)
                # Independent contour computation in the logarithmic radial coordinate.
                def shifted_norm(u):
                    r = u/(2*j+1)
                    z = np.log1p(r*np.exp(1j*t))
                    return np.exp(beta*t-2*(j+1)*(z.real+beta*z.imag))

                via_shift = quad(shifted_norm, 0, np.inf, epsabs=2e-10, epsrel=2e-10)[0]
                bound = ((2*j+1)*np.exp(abs(beta*t)) /
                         (np.cos(t)*(2*(j+1)*(1-abs(beta*np.tan(t)))-1)))
                assert abs(moment-via_shift) < 3e-10 and moment <= bound
    print("Uniform exponential moment bound checked against both spectral and contour integrals.")


def reciprocal_probe(j, beta, half_width=0.7):
    """Exact KMS pair in the cyclic boost spectrum, compared with a face state."""
    b = GAMMA*np.sqrt(j*(j+1))
    rho = beta*(j+1)
    envelope = lambda x: (1-(x/half_width)**2)**2
    norm = integral(lambda x: np.exp(np.pi*x)*envelope(x), -half_width, half_width)

    def amplitude(x, orientation):
        return np.exp(orientation*np.pi*x/2)*(1-(x/half_width)**2)/np.sqrt(norm)

    ratio = integral(lambda x: np.exp(-2*np.pi*x)*amplitude(x, 1)**2, -half_width, half_width)
    assert abs(ratio-1) < 1e-12
    overlaps = []
    for sign in (1, -1):
        overlaps.append(integral(lambda x: amplitude(x, sign)*np.exp(log_density(b+x, j, j, rho)/2),
                                 -half_width, half_width))
    return tuple(overlaps)


def check_reciprocal_probe():
    for j in (10, 50, 200):
        good = reciprocal_probe(j, GAMMA)
        bad = reciprocal_probe(j, 2.25*GAMMA)
        assert min(good) > 0.64
        if j >= 50:
            assert max(bad) < 1e-4
        # A bound valid for *any* pair with the specified population odds.
        mismatch = abs(2.25*GAMMA*j-GAMMA*np.sqrt(j*(j+1)))
        variance = (1+(2.25*GAMMA)**2)*(2*j+1)/(2*j+3)
        universal_bound = 2*np.sqrt(variance)/mismatch + np.exp(-np.pi*mismatch/2)
        assert min(bad) <= universal_bound
        print(f"j={j:3d}   overlaps at matched slope = {good[0]:.5f}, {good[1]:.5f}"
              f"   at 2.25 times the slope = {bad[0]:.2e}, {bad[1]:.2e}"
              f"   universal bound on the smaller overlap = {universal_bound:.3g}")


def check_bosonic_preparation():
    for r in (0.8, 0.3, 0.02, 1e-8):
        # Two-mode Schmidt vacuum. The relevant sectors are the diagonal and its two neighbors.
        n = np.arange(400)
        vacuum = np.sqrt(1-r)*r**(n/2)
        forward = vacuum
        reverse = vacuum[1:]/np.sqrt(r)
        one_particle_forward = np.sqrt((1-r)*(n+1))*vacuum
        one_particle_reverse = np.sqrt((1-r)*n[1:]/r)*vacuum[1:]
        assert abs(vacuum[1:] @ vacuum[1:]-r) < 1e-14
        same_forward = forward @ one_particle_forward
        same_reverse = reverse @ one_particle_reverse
        assert abs(same_forward-same_reverse) < 4e-15
        assert same_forward >= np.sqrt(1-r)-1e-15
    print("Bosonic isometry and its adjoint have exact thermal odds and equal conditional overlaps.")


def check_interference():
    # The two packets have the same thermal odds as the one-packet preparation.
    fraction, ell, width = 0.5, 2.25, 0.7
    t = np.pi/(ell-1)
    norm = integral(lambda x: np.exp(np.pi*x)*(1-(x/width)**2)**2, -width, width)
    for j in (20, 100, 1000):
        b = GAMMA*np.sqrt(j*(j+1))
        relative_high_odds = np.exp(-2*np.pi*(ell-1)*b)
        low_offset = np.log((1-fraction)/(1-fraction*relative_high_odds))/(2*np.pi)
        assert abs((1-fraction)*np.exp(-2*np.pi*low_offset)+fraction*relative_high_odds-1) < 1e-14
        eta = t/b
        line = complex_integral(lambda x: np.exp((np.pi+1j*eta)*x)*(1-(x/width)**2)**2/norm, -width, width)
        single = np.exp(1j*t)*line
        split = ((1-fraction)*np.exp(1j*(b+low_offset)*eta)+fraction*np.exp(1j*ell*t))*line
        assert abs(split) < 0.16/b and abs(single-np.exp(1j*t)) < 1/b
        print(f"j={j:4d}   matched odds, one- and two-packet visibilities = {abs(single):.7f}, {abs(split):.7f}")


def pair_triplet(j):
    """Columns are the coupled spin-one states of j tensor j."""
    twice = int(2*j)
    spin = Rational(twice, 2)
    ms = [-spin+i for i in range(twice+1)]
    cg = partial(clebsch_gordan, spin, spin, 1)
    return np.array([[float(cg(m, n, t)) for t in (-1, 0, 1)] for m in ms for n in ms])


def angular_matrices(j):
    ms = np.arange(-j, j+1)
    up = np.diag(np.sqrt((j-ms[:-1])*(j+ms[:-1]+1)), -1)
    return [(up+up.T)/2, (up-up.T)/(2j), np.diag(ms)]


def check_glued_frame():
    j, k = 0.5, 1
    u, v = pair_triplet(j), pair_triplet(k)
    singlet = sum((-1)**t*np.kron(u[:, t], v[:, 2-t]) for t in range(3))/np.sqrt(3)
    assert abs(np.vdot(singlet, singlet)-1) < 1e-13
    for first, second in [(GAMMA, GAMMA), (GAMMA, 2.25*GAMMA)]:
        leakage = 0.
        for a, b in zip(angular_matrices(j), angular_matrices(k)):
            left = np.kron(a, np.eye(len(a))) + np.kron(np.eye(len(a)), a)
            right = np.kron(b, np.eye(len(b))) + np.kron(np.eye(len(b)), b)
            projected_boost = first*np.kron(left, np.eye(len(right))) + second*np.kron(np.eye(len(left)), right)
            leakage += np.linalg.norm(projected_boost @ singlet)**2
        assert abs(leakage-2*(first-second)**2) < 1e-13
        print(f"four-face projected boost leakage = {leakage:.8f}")


def coupled_highest(first, second, excess):
    """Highest total M=J, indexed by the deficit in the first magnetic spin."""
    s = np.arange(excess)
    ratio = -np.sqrt((excess-s)*(2*second-excess+s+1)/((s+1)*(2*first-s)))
    weights = np.r_[1., np.cumprod(ratio)]
    return weights/np.linalg.norm(weights)


def fusion_casimir(j, depth, beta):
    """C2/J - beta*(J+1) at total J=M=2j; each step changes one child's rotation spin."""
    total, rho = 2*j, beta*(j+1)
    states = [(first, shell-first) for shell in range(depth+1) for first in range(shell+1)
              if abs(2*first-shell) <= total]
    index = {state: i for i, state in enumerate(states)}
    weights = {pair: coupled_highest(j+pair[0], j+pair[1], sum(pair)) for pair in states}
    matrix = np.zeros((len(states), len(states)))
    for row, (a, b) in enumerate(states):
        left, right = j+a, j+b
        coeff = weights[a, b]
        m_left = left-np.arange(a+b+1)
        m_right = total-m_left
        diagonal = j*rho*(m_left/(left*(left+1))+m_right/(right*(right+1)))
        matrix[row, row] = np.dot(coeff**2, diagonal)-beta*total
        if a+b == depth:
            continue
        neighbors = [((a+1,b), left+1, m_left, slice(1,None)),
                     ((a,b+1), right+1, m_right, slice(None,-1))]
        for neighbor, spin, magnetic, portion in neighbors:
            if neighbor not in index:
                continue
            upper_coeff = weights[neighbor][portion]
            alpha = np.sqrt((spin**2-j**2)*(spin**2+rho**2)/(spin**2*(4*spin**2-1)))
            value = alpha*np.dot(upper_coeff*coeff, np.sqrt((spin-magnetic)*(spin+magnetic)))
            col = index[neighbor]
            matrix[row, col] = matrix[col, row] = value
    return csr_matrix((total+1)/total*matrix)


def top_channel_density(w, a, u, b, v, total=None):
    """Density for discrete Lorentz label equal to an observed positive total rotation spin."""
    total = a+b if total is None else total
    semiperimeter = (a+b+total)/2
    radii = [semiperimeter-total, semiperimeter-b, semiperimeter-a, semiperimeter]
    imag = [(u+v-w)/2, (u-v+w)/2, (v-u+w)/2, (u+v+w)/2]
    numerators = [r+0.5+1j*t for r,t in zip(radii,imag)]
    denominators = [a+1+1j*u, b+1+1j*v, total+1+1j*w]
    log_ratio = sum(map(loggamma, numerators))-sum(map(loggamma, denominators))
    log_spin_factor = (gammaln(2*a+1)+gammaln(2*b+1)+gammaln(2*total+2)
                       - sum(gammaln(2*r+1) for r in radii[:3])-gammaln(2*semiperimeter+2))
    factor = (total**2+w**2)*(2*a+1)*(2*b+1)/(4*np.pi*(2*total+1))
    return factor*np.exp(2*log_ratio.real+log_spin_factor)


def check_aligned_fusion_variance():
    for j in (0.5, 1., 3.5, 20.):
        for beta in (0., GAMMA, 0.8):
            first_shell = fusion_casimir(j, 1, beta).toarray()[:, 0]
            expected = (2*j+1)**2*(1+beta**2)/(2*j*(2*j+3))
            assert abs(first_shell[0]) < 1e-13
            assert abs(first_shell @ first_shell - expected) < 1e-13

    def density(w):
        if w == 0:
            return 4/(3*np.pi)
        return 4*w*(1+w*w)/(3*np.sinh(np.pi*w))

    for w in (-3., -0.2, 0., 0.5, 2.):
        assert abs(density(w) - top_channel_density(w, 0.5, 0., 0.5, 0.)) < 1e-13
    for power, target in ((0, 1.), (2, 1.), (4, 3.5)):
        assert abs(integral(lambda w: w**power * density(w), -24, 24)-target) < 2e-12
    for time in (0.7, 1.4, 2.1):
        direct = integral(lambda w: np.cos(time*w)*density(w), -24, 24)
        assert abs(direct - 1/np.cosh(time/2)**4) < 2e-12

    print(f"j=1/2 aligned Casimir variance at beta={GAMMA:.8f}: {1+GAMMA**2:.9f}")
    print("j=1/2, beta=0: continuous top-channel mass 1, variance 1, fourth moment 7/2")


def check_collective_fusion():
    # In the one-child-raised shell with M=J, each basis element lowers
    # one magnetic spin by a single unit. L_- L_+ distinguishes J and J+1.
    for n in (1, 2, 3, 7, 16):
        for j in (0.5, 2.):
            total = n*j
            spins = np.full(n, j)
            spins[0] += 1
            magnetic = np.zeros(n)
            magnetic[0] = 1
            lowering = np.sqrt(2*spins)
            levels, basis = np.linalg.eigh(np.outer(lowering, lowering))
            spin_j = basis[:, np.abs(levels) < 1e-10]
            projected = spin_j @ (spin_j.T @ magnetic)
            casimir = (total+1)/total*projected
            squared_error = np.linalg.norm(casimir-magnetic)**2
            assert abs(projected @ projected - (total-j)/(total+1)) < 2e-13
            assert abs(squared_error - ((j+1)/total-j/total**2)) < 2e-13

    j, beta, time = 0.5, GAMMA, 1.
    variance = (1+beta**2)*(2*j+1)/(2*j+3)
    rho = beta*(j+1)
    mean = beta*j
    third_moment = integral(
        lambda k: abs((k-mean)/np.sqrt(variance))**3*np.exp(log_density(k, j, j, rho)),
        -60, 60)
    for n in (4, 32, 256):
        t = time/np.sqrt(n*variance)
        boost_return = (np.exp(-1j*t*mean)*boost_overlap(t, j, j, rho))**n
        gaussian_error = abs(boost_return - np.exp(-time**2/2))
        assert gaussian_error <= abs(time)**3*third_moment/(6*np.sqrt(n)) + time**4/(8*n)
        casimir_rms = np.sqrt((j+1)/(n*j) - 1/(n*n*j))
        print(f"{n:3d} aligned faces: boost characteristic error {gaussian_error:.6g}, "
              f"Casimir-to-boost RMS {casimir_rms:.6g}")


def check_collective_vacuum():
    # Work in exact orbital blocks. A single C2 insertion couples the
    # lowest-spin ground multiplet only to blocks with one raised child.
    for n, j, gap in ((4, 0.5, 0.7), (3, 1., 1.3)):
        total = n*j
        response_norm = 0.
        for raised in [None, *range(n)]:
            spins = [j + (site == raised) for site in range(n)]
            identities = [np.eye(int(2*s+1)) for s in spins]
            identity = reduce(np.kron, identities)
            axes = []
            for site, spin in enumerate(spins):
                axes.append([reduce(np.kron, identities[:site]+[axis]+identities[site+1:])
                             for axis in angular_matrices(spin)])
            energy = np.zeros_like(identity, dtype=complex)
            for left in range(n):
                right = (left+1) % n
                if raised not in (left, right):
                    energy += j*j*identity - sum(a @ b for a,b in zip(axes[left], axes[right]))
            if raised is None:
                energies = np.linalg.eigvalsh(energy)
                assert energies.min() > -2e-13
                assert np.sum(abs(energies) < 1e-12) == int(2*total+1)
                continue
            energy += gap*identity
            total_axes = [sum(components) for components in zip(*axes)]
            rotation_casimir = sum(component @ component for component in total_axes)
            magnetic_indices = [int(2*spin)-(site == raised) for site,spin in enumerate(spins)]
            state = np.zeros(identity.shape[0])
            state[np.ravel_multi_index(magnetic_indices, [len(i) for i in identities])] = 1
            projected = state - (rotation_casimir @ state - total*(total+1)*state)/(2*(total+1))
            response_norm += np.vdot(projected, projected).real
            assert np.linalg.norm(energy @ projected - gap*projected) < 2e-13
        assert abs(response_norm - n*(total-j)/(total+1)) < 2e-13
        print(f"{n}-site spin-{j:g} vacuum: aligned-multiplet dimension {int(2*total+1)}, "
              f"entire connected Casimir response at energy {gap:g}")


def check_fusion():
    check_aligned_fusion_variance()
    check_collective_fusion()
    check_collective_vacuum()
    eta = 0.7
    target = np.exp(1j*GAMMA*eta)/(np.cosh(eta)+1j*GAMMA*np.sinh(eta))
    for j in (20, 100, 500):
        total = 2*j
        residual = 4*(1+GAMMA**2)/(total+3)
        bad_channel_bound = residual*(2*total+1)/(2*total*(2*total-1))
        observations = []
        for depth in (16, 22):
            op = fusion_casimir(j, depth, GAMMA)
            aligned = np.zeros(op.shape[0])
            aligned[0] = 1.
            variance = np.linalg.norm(op @ aligned)**2
            assert variance <= (total+1)**2/(2*total)*residual
            observations.append(expm_multiply(1j*eta*op, aligned)[0])
        assert abs(observations[0]-observations[1]) < 2e-5
        error = abs(observations[-1]-target)
        assert error < 0.8/j
        center = GAMMA*(total+1)
        density = lambda x: top_channel_density(center+x, j, GAMMA*(j+1), j, GAMMA*(j+1))
        top_mass = integral(density, -65, 65)
        top_return = complex_integral(lambda x: np.exp(1j*eta*x)*density(x), -65, 65)
        assert 0 < 1-top_mass < bad_channel_bound
        assert abs(observations[-1]-top_return) < 1-top_mass+2e-6
        width = 1/total**2
        window_rate = integral(density, -width, width)/(2*width)
        assert abs(window_rate-limiting_density(0, GAMMA)) < 0.1/j
        print(f"j={j:3d}   fused Casimir variance = {variance:.6f}, characteristic error = {error:.3g},"
              f"   upper bound on lower-channel probability = {bad_channel_bound:.3g}")
        print(f"        exact top-channel mass = {top_mass:.9f}, normalized shrinking-window rate = {window_rate:.7f}")
    for a, b, x, y in ((20., 31.5, -.07, .02), (60.5, 48., .05, .1), (150., 120., -.08, -.07)):
        u, v, center = GAMMA*(a+1)+x, GAMMA*(b+1)+y, GAMMA*(a+b+1)
        for z in (-.4, 0., .3):
            measured = top_channel_density(center+z, a, u, b, v)
            assert abs(measured-limiting_density(z-x-y, GAMMA)) < .3/min(a,b)



def check_three_face_tree():
    spins = (30., 32., 36.)
    width = 0.02

    def tree_weight(a, b, c):
        u, v, r = [GAMMA*(j+1) for j in (a,b,c)]
        middle, root = GAMMA*(a+b+1), GAMMA*(a+b+c+1)
        def integrand(x):
            return (top_channel_density(middle+x, a, u, b, v) *
                    integral(lambda y: top_channel_density(root+y, a+b, middle+x, c, r), -width, width))
        return integral(integrand, -width, width)
    left = tree_weight(*spins)
    right = tree_weight(*reversed(spins))
    estimate = (2*width*limiting_density(0, GAMMA))**2
    assert max(abs(left/estimate-1), abs(right/estimate-1)) < 0.02
    print(f"three parallel faces, joint band probability / leading estimate = {left/estimate:.6f}, {right/estimate:.6f}")


def check_bent_fusion():
    # Independent radial Haar integral of three matrix coefficients with two spin-one children.
    a = b = 1
    u, v, w = .64, .39, 1.1
    nodes, weights = np.polynomial.legendre.leggauss(72)
    for total in (1, 2):
        terms = []
        for m in range(-a, a+1):
            for n in range(-b, b+1):
                if abs(m+n) <= total:
                    cg = float(clebsch_gordan(a,b,total,m,n,m+n))
                    if cg:
                        terms.append((m,n,-m-n,cg**2/(2*total+1)))
        radial = 0j
        with mp.workdps(35):
            for node, weight in zip(nodes,weights):
                t = mp.mpf(11*(1+node))

                @lru_cache(None)
                def matrix(spin, magnetic, rho):
                    if magnetic < 0:
                        return matrix(spin,-magnetic,rho).conjugate()
                    prefactor = mp.exp((magnetic-spin-1+1j*rho)*t)
                    hyper = mp.hyp2f1(spin+1-1j*rho,spin-magnetic+1,2*spin+2,-mp.expm1(-2*t))
                    return complex(prefactor*hyper)

                contracted = sum(c*matrix(a,m,u)*matrix(b,n,v)*matrix(total,p,w) for m,n,p,c in terms)
                radial += 11*weight*float(mp.sinh(t)**2)*contracted/(4*np.pi)
        independent = 8*(total**2+w**2)*radial/(2*total+1)
        exact = top_channel_density(w,a,u,b,v,total)
        assert abs(independent-exact) < 2e-10
        print(f"total rotation spin {total}, Haar integral and gamma density differ by {abs(independent-exact):.2g}")
    for n in (5, 40, 250):
        a,b,total = 3*n,4*n,5*n
        s = (a+b+total)/2
        triangle_area = np.sqrt(s*(s-a)*(s-b)*(s-total))
        leading = (total**1.5*np.sqrt(a*b) /
                   (2*np.sqrt(np.pi*(1+GAMMA**2))*s*triangle_area))
        measured = top_channel_density(GAMMA*(total+1)+.2, a,GAMMA*(a+1)+.03,b,GAMMA*(b+1)-.04,total)
        assert abs(measured/leading-1) < .2/n
        print(f"bent 3:4:5 coupling at scale {n}, density / shape prediction = {measured/leading:.7f}")


def check_projected_recoupling():
    # Three half-spins at total spin one-half, with a triplet at either intermediate measurement.
    half = Rational(1,2)
    left, right = [], []
    for m in (-half,half):
        for n in (-half,half):
            for p in (-half,half):
                left.append(clebsch_gordan(half,half,1,m,n,m+n)*clebsch_gordan(1,half,half,m+n,p,half))
                right.append(clebsch_gordan(half,half,1,n,p,n+p)*clebsch_gordan(half,1,half,m,n+p,half))
    assert sum(x*x for x in left) == sum(y*y for y in right) == 1
    overlap = sum(x*y for x,y in zip(left,right))
    assert abs(overlap) == half
    print(f"three-spin recoupling after projections, exact mixed overlap = {overlap}")


def check_lorentz_transport():
    generators = [np.diag([1.,-1.]), np.array([[0,1j],[-1j,0]])]
    angles = (0.8, -1.05)
    g, h = (np.cosh(t/2)*np.eye(2)+np.sinh(t/2)*sigma for t,sigma in zip(angles,generators))
    assert np.linalg.norm(g @ h-h @ g) > 0.1
    rng = np.random.default_rng(381)
    spinors = rng.normal(size=(2,200))+1j*rng.normal(size=(2,200))
    spinors /= np.linalg.norm(spinors, axis=0)
    def transform(matrix, z):
        result = matrix @ z
        norm = np.linalg.norm(result, axis=0)
        return result/norm, 2*np.log(norm)
    after, first = transform(h, spinors)
    _, second = transform(g, after)
    _, joined = transform(g @ h, spinors)
    assert max(abs(joined-first-second)) < 2e-15
    epsilon = .002
    error = np.max(abs(np.exp(1j*epsilon*joined)-1))
    assert error <= epsilon*sum(map(abs,angles))
    print(f"noncommuting transports, compact-picture phase error = {error:.6f}")


if __name__ == "__main__":
    check_spectrum()
    check_high_spin_limit()
    check_exponential_concentration()
    check_reciprocal_probe()
    check_bosonic_preparation()
    check_interference()
    check_glued_frame()
    check_fusion()
    check_three_face_tree()
    check_bent_fusion()
    check_projected_recoupling()
    check_lorentz_transport()
