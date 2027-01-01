"""Measure both signs of energy, the trace identity, and the partner-gap bound."""
import numpy as np

from tensor_dirac_hybrid_clock import ALPHA, BETA, W, WILSON


def parameters(m, heavy, c, d):
    mass = heavy*np.eye(3)+(m-heavy)*np.outer(W, W)
    speeds = c+d*np.eye(3)
    hop = np.array([np.kron(alpha, np.diag(v)) for alpha, v in zip(ALPHA, speeds)])
    return np.kron(BETA, mass), hop


def blocks(p, h, m, heavy, offset, c, d, spacing=0.):
    mass, hop = parameters(m, heavy, c, d)
    split = heavy-m
    r = 1 + h/split*np.array([1., -1., 0.])
    shift = np.kron(np.eye(4), np.diag(offset+split*(1-1/r)))
    sine = p if spacing == 0 else np.sin(spacing*p)/spacing
    base = mass + np.einsum("i,ijk->jk", sine, hop)
    if spacing:
        base += 2*np.sum(np.sin(spacing*p/2)**2)/spacing*WILSON
    return base-shift, base+shift


def energies(p, h, pars, spacing=0.):
    minus, plus = (np.linalg.eigvalsh(b) for b in blocks(p, h, *pars, spacing))
    return np.array([minus[6], -plus[5], plus[6], -minus[5]])


def low_metric(pars):
    m, heavy, offset, c, d = pars
    return (m-offset)*((c+d/3)**2/m + 4*d*d/(9*(m+heavy)))


def riesz_shear(energies, velocity, strain, radius):
    """Extract [h p²] of the squared-energy trace without splitting degeneracies."""
    total = 0j
    steps = 256
    for angle in 2*np.pi*np.arange(steps)/steps:
        z = radius*np.exp(1j*angle)
        resolvent = np.diag(1/(z-energies))
        a, t = velocity @ resolvent, strain @ resolvent
        # Three possible positions of T in the cubic resolvent expansion.
        term = resolvent @ (t @ a @ a + a @ t @ a + a @ a @ t)
        total += z**3 * np.trace(term)/steps
    assert abs(total.imag) < 1e-12
    return total.real


def test_cluster_bound():
    rng = np.random.default_rng(762)
    light = np.array([-1., -1., .5, 1.])
    n = len(light)
    def hermitian():
        sample = rng.normal(size=(8,8)) + 1j*rng.normal(size=(8,8))
        mat = sample + sample.conj().T
        return mat/np.linalg.norm(mat,2)
    velocity, strain = hermitian(), hermitian()
    for upper in (4., 13., 40.):
        e = np.r_[light, upper*np.array([-2., -1., 1., 2.])]
        radius = (upper+1)/2
        exact = riesz_shear(e, velocity, strain, radius)
        def squared_trace(p, h):
            levels = np.linalg.eigvalsh(np.diag(e) + p*velocity + h*strain)
            low = levels[np.abs(levels)<radius]
            assert len(low) == n
            return low @ low
        step = .018
        def differ(h):
            return (squared_trace(step,h)+squared_trace(-step,h)
                    -2*squared_trace(0.,h))/(2*step**2)
        measured = (differ(step)-differ(-step))/(2*step)
        np.testing.assert_allclose(measured,exact,rtol=3e-4,atol=2e-7)
        bound = 13.5*(upper+1)**2/(upper-1)**3
        assert abs(exact)/n < bound
        print(f"Heavy threshold {upper:g}, mean shear trace {exact/n:.8f}, bound {bound:.6f}")
    sx, sz = np.array([[0.,1.],[1.,0.]]), np.diag([1.,-1.])
    c, d, t, mass = .8, .35, .45, 1.
    velocity = np.kron(sx, c*np.eye(2) + d*sx)
    strain = np.kron(sz, t*sx)
    for upper in (4., 16., 64., 256.):
        levels = np.array([mass, upper, -mass, -upper])
        coeff = riesz_shear(levels, velocity, strain, (upper+mass)/2)/2
        predicted = -4*c*d*t/(upper-mass)
        np.testing.assert_allclose(coeff,predicted,rtol=2e-12)
    print(f"Sharp example: gap times common squared-energy shear = {(upper-mass)*coeff:.7f}")


def test_soft_common_shear():
    """A single connected four-flavor system, with UV-soft commuting strain."""
    sx = np.array([[0., 1.], [1., 0.]])
    x1, x2 = np.kron(sx,np.eye(2)), np.kron(np.eye(2),sx)
    yz = np.zeros((4,4))
    yz[1,2] = yz[2,1] = 1.
    m, c, d, t, gamma = 1., .8, .3, 1., .3
    source = t*np.kron(np.eye(4), x2)
    def system(upper):
        y = gamma*upper
        gap = np.diag([m,upper,upper,upper])
        flat = np.kron(BETA, gap) + y*np.kron(np.eye(4),yz)
        # Match the z speed to the unstrained x,y light speeds.
        cz = np.sqrt(c*c + 2*m*d*d*(m+upper)/((m+upper)**2-y*y))
        velocities = [c*np.eye(4)+d*x1, c*np.eye(4)-d*x1, cz*np.eye(4)]
        hop = np.array([np.kron(alpha, v) for alpha,v in zip(ALPHA,velocities)])
        np.testing.assert_allclose(hop@source,source@hop,atol=1e-14)
        return flat, hop
    def predicted(upper):
        y = gamma*upper
        return 4*t*c*d*y*(3*m*m+upper**2-y*y)/(
            ((upper-m)**2-y*y)*((upper+m)**2-y*y))
    for upper in (8., 32., 128., 512.):
        flat, hop = system(upper)
        # Diagonalize the rest Hamiltonian only, keeping spin degeneracy.
        e, u = np.linalg.eigh(flat)
        source_rot = u.conj().T @ source @ u
        radius = (m+upper*(1-gamma))/2
        deriv = [riesz_shear(e, u.conj().T @ a @ u, source_rot, radius)/4 for a in hop]
        np.testing.assert_allclose(deriv,[predicted(upper),-predicted(upper),0.],
                                   atol=2e-12,rtol=2e-11)
        # Directly check conjugate poles at generic (p,h), outside the Taylor limit.
        # The uniform source can create a conjugate light particle-hole pair.
        # The Frobenius norm sums the two final spin channels without a choice
        # of eigenvector gauge; divide by sqrt(2) for the Pauli coefficient.
        k = .001
        ep, eigenspin = np.linalg.eigh(flat + k*hop[0])
        neg = eigenspin[:,6:8]
        pos = eigenspin[:,8:10]
        observed = np.linalg.norm(pos.conj().T @ source @ neg)/(np.sqrt(2)*k)
        y = gamma*upper
        bpair = 2*t*d*y/((m+upper)**2-y*y)
        np.testing.assert_allclose(observed,bpair,rtol=2e-6)
        csq = c*c + 2*m*d*d*(m+upper)/((m+upper)**2-y*y)
        ratio = bpair/(deriv[0]/(2*np.sqrt(csq)))
        print(f"Heavy scale {upper:g}, pair-production amplitude / minimal Dirac prediction {ratio:.7f}")
        perturbed = flat + np.einsum("i,ijk->jk",[.2,.25,-.08],hop) + .15*source
        vals = np.linalg.eigvalsh(perturbed)
        np.testing.assert_allclose(vals,-vals[::-1],atol=2e-11)
        # Sample the physical angular sector in the heavy-scale inertia proof.
        shell_samples = []
        for ray in ([0.,0.,1.],[.06,.03,1.],[.1,-.07,1.]):
            for scale in (12., 18.):
                hamiltonian = flat + upper*scale*np.einsum("i,ijk->jk",ray,hop)
                levels, modes = np.linalg.eigh(hamiltonian)
                gaps = levels[None,8:] - levels[:8,None]
                off = modes[:,:8].conj().T @ source @ modes[:,8:]
                shell_samples.append(upper**3*2*np.sum(abs(off)**2/gaps**3)/t**2)
        assert min(shell_samples)>1e-8
        print(f"Commuting density, heavy scale {upper:g}, common x shear {deriv[0]:.8f}, "
              f"minimum scaled inertia integrand on sampled shell {min(shell_samples):.3g}")
    np.testing.assert_allclose(upper*deriv[0],4*t*c*d*gamma/(1-gamma**2),rtol=2e-4)


def test_clock_rotation_and_angular_bound():
    rng = np.random.default_rng(906)
    def random_hermitian(size):
        a = rng.normal(size=(size,size))+1j*rng.normal(size=(size,size))
        return (a+a.conj().T)/(2*np.sqrt(size))
    b = np.array([-1., 1., -6., 7., -9., 11.])
    diagonal = np.diag(b)
    a, t, g = [random_hermitian(len(b)) for _ in range(3)]
    comm = lambda m,n: m@n - n@m
    rotated = t-1j*comm(diagonal,g)
    w = -1j*comm(a,g)
    # The f' divided-difference for the hp W term. Use the analytic derivative
    # in a same-energy block, including a possible internal degeneracy.
    divided = np.zeros((len(b),len(b)))
    for i, x in enumerate(b):
        for j, y in enumerate(b):
            lx, ly = abs(x)<3, abs(y)<3
            if lx == ly:
                divided[i,j] = int(lx)
            else:
                divided[i,j] = ((x if lx else 0.)-(y if ly else 0.))/(x-y)
    correction = 2*np.sum(w.T*divided*a).real
    np.testing.assert_allclose(riesz_shear(b,a,t,3.),
                               riesz_shear(b,a,rotated,3.)+correction,atol=2e-14)
    # Bessel lower bound from the measured Clifford vector of a general pencil.
    dim = len(ALPHA[0])
    vertices = np.array([random_hermitian(dim) for _ in range(3)])
    vmap = np.trace(np.asarray(ALPHA)[:,None] @ vertices[None,:],axis1=-2,axis2=-1).real/dim
    sym = (vmap+vmap.T)/2
    dev = sym - np.eye(3)*np.trace(sym)/3
    low = np.linalg.norm(dev)**2/5 + np.linalg.norm((vmap-vmap.T)/2)**2/3
    angular_residual = 0.
    vector_residual = 0.
    for z,weight in zip(*np.polynomial.legendre.leggauss(6)):
        for phi in np.arange(12)*np.pi/6:
            n = np.array([np.sqrt(1-z*z)*np.cos(phi),np.sqrt(1-z*z)*np.sin(phi),z])
            alpha_n = np.einsum("i,ijk->jk",n,ALPHA)
            target = np.einsum("i,ijk->jk",n,vertices)
            p = (np.eye(dim)+alpha_n)/2
            off = np.linalg.norm(p @ target @ (np.eye(dim)-p))**2
            proj = vmap@n-n*(n@vmap@n)
            assert 2*off/dim + 1e-14 >= proj@proj
            angular_residual += weight/24*2*off/dim
            vector_residual += weight/24*(proj@proj)
    np.testing.assert_allclose(vector_residual,low,atol=2e-14)
    print(f"Clock rotation leaves shear invariant; mean interband weight {angular_residual:.7f} "
          f"vs Clifford lower bound {low:.7f}")


def main():
    pars = (1., 3., .24, .8, .6)
    m, heavy, offset, c, d = pars
    p0 = np.zeros(3)
    for h in (0., .23, -.14):
        np.testing.assert_allclose(energies(p0, h, pars)[:2], m-offset, atol=3e-14)
        for spacing in (0., .084):
            probe = np.array([.11, -.19, .073])
            e = energies(probe, h, pars, spacing)
            np.testing.assert_allclose(e[::2], e[1::2], atol=8e-14)
    # Hellmann-Feynman removes the nearly common rest energy before dividing by p².
    source = np.kron(np.eye(4), np.diag([1., -1., 0.]))
    k = .0015
    eigs, vecs = np.linalg.eigh(blocks(np.array([k, 0., 0.]), 0., *pars))
    def expectation(vec, v):
        return np.trace(vec.conj().T @ v @ vec).real/vec.shape[1]
    low = expectation(vecs[0, :, 6:8], -source)/k**2
    hole = -expectation(vecs[1, :, 4:6], source)/k**2
    high = expectation(vecs[1, :, 6:8], source)/k**2
    predicted = d*(12*c*(heavy+m)+d*(5*heavy+7*m))/(9*(heavy-m)*(heavy+m)**2)
    np.testing.assert_allclose([low, hole, -high], predicted, rtol=4e-5)
    # No p² is left in the trace even at generic shear and arbitrary momentum.
    def trace_derivative(p, h):
        matrices = blocks(p, h, *pars)
        r = 1+h/(heavy-m)*np.array([1., -1., 0.])
        derivative = np.kron(np.eye(4), np.diag(np.array([1., -1., 0.])/r**2))
        return sum(2*sign*np.trace(mat @ derivative).real
                   for sign,mat in zip((-1,1), matrices))
    x = np.array([.7, -.33, .18])
    diff = trace_derivative(x,.21)+trace_derivative(-x,.21)-2*trace_derivative(p0,.21)
    np.testing.assert_allclose(diff, 0., atol=1e-12)
    # Couple-independent estimate checked over many mass / velocity hierarchies.
    rng = np.random.default_rng(259)
    for _ in range(300):
        mass, split, vel, anisotropy = np.exp(rng.uniform(-2, 2, 4))
        eps = mass*rng.uniform(.02, .98)
        params = (mass,mass+split,eps,vel,anisotropy)
        light, partner = mass-eps, mass+eps
        assert partner <= light*(2*(vel+anisotropy)**2/low_metric(params)-1)*(1+1e-14)
    c2 = low_metric(pars)
    slope = (energies(np.array([k,0.,0.]),0.,pars)[0]**2-(m-offset)**2)/k**2
    np.testing.assert_allclose(slope, c2, rtol=2e-6)
    ceiling = (m-offset)*(2*(c+d)**2/c2-1)
    print(f"Particle / hole rest = {m-offset:.5f}; partner rest = {m+offset:.5f}")
    print(f"Light particle, light hole, upper-particle x shear: {low:.7f} {hole:.7f} {high:.7f}")
    print(f"Light speed squared = {c2:.7f}; upper-pair rest ceiling = {ceiling:.7f}; trace residual = {diff:.2g}")


if __name__ == "__main__":
    test_cluster_bound()
    test_soft_common_shear()
    test_clock_rotation_and_angular_bound()
    main()
