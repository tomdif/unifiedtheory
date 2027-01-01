"""Three-torus clock brackets from exact Gaussian levels and link Berry derivatives."""

from itertools import combinations

import numpy as np

from tensor_lorentz_packet_transport import IDENTITY, PAULI, parity
from tensor_lorentz_plane_clock import group, inv, levels


def transpose(x):
    return np.swapaxes(x, -1, -2)


def adjoint(x):
    return transpose(x.conj())


def fourier(x, axis, multiplier):
    n = x.shape[axis]
    shape = [1]*x.ndim
    shape[axis] = n
    k = np.fft.fftfreq(n, 1/n)
    return np.fft.ifft(np.fft.fft(x, axis=axis)*multiplier(k).reshape(shape), axis=axis)


def derivative(x, axis):
    return fourier(x, axis, lambda k: 1j*k).real


def partials(x):
    return np.stack([derivative(x, i) for i in range(3)], axis=3)


def mean(x):
    return x.mean(axis=(0, 1, 2))


def contraction(x, y):
    return np.sum(x*y, axis=(-1,-2))


def coefficients(v):
    return np.einsum("...a,aij->...ij", v, PAULI)


def connection(boost, rotation):
    return coefficients((boost-1j*rotation)/2)


def axial(rotation):
    return np.stack((rotation[..., 2, 1], rotation[..., 0, 2], rotation[..., 1, 0]), axis=-1)


def fast_levels(u, vdual, g, a):
    """The same 8-real-coordinate Gaussian splits into two complex columns."""
    T = inv(g)
    Td = adjoint(T)
    precision = IDENTITY+Td@T
    det = 2+np.sum(abs(T)**2, axis=(-1,-2))
    inverse = inv(precision)/det[..., None, None]  # adjugate/determinant
    center = inverse@(u+Td@u)
    wave = (Td-IDENTITY)@(1j*vdual)
    def inner(x, y):
        return contraction(x.conj(), y).real
    delta, mapped = center-u, T@center-u
    log_mod = (4*np.log(2)-2*np.log(det)
               -(inner(delta,delta)+inner(mapped,mapped)+inner(wave,inverse@wave))/2)
    inc = np.expm1(log_mod+1j*inner(wave,center))
    diag = a*inc.imag
    off = np.maximum(0., -2*inc.real-a*a*abs(inc)**2)/4
    gap = a**-4-diag
    return diag-2*off/(gap+np.hypot(gap,2*np.sqrt(off)))


def test_data(n):
    grid = np.arange(n)*2*np.pi/n
    x, y, z = np.meshgrid(grid, grid, grid, indexing="ij")
    phases = [x, y, z, x-y, y+z, z-x]
    rng = np.random.default_rng(904)
    def symmetric():
        mat = rng.normal(size=(3,3))
        return (mat+mat.T)/2
    q = np.broadcast_to(np.array([[1.18,.18,-.11],[.18,.93,.14],[-.11,.14,1.09]]),
                        (n,n,n,3,3)).copy()
    pi = np.broadcast_to(.04*symmetric(), q.shape).copy()
    for theta in phases:
        q += .028*(np.sin(theta)[...,None,None]*symmetric()+np.cos(theta)[...,None,None]*symmetric())
        pi += .066*(np.sin(theta)[...,None,None]*symmetric()+np.cos(theta)[...,None,None]*symmetric())
    lapses = [1+.22*np.sin(x)+.13*np.cos(y+z), .92+.19*np.cos(y)+.15*np.sin(z-x),
              .96+.20*np.sin(z)+.11*np.cos(x-y), .97+.17*np.cos(x)+.13*np.sin(y)]
    return q, pi, lapses


def spatial_geometry(q, pi):
    e = np.linalg.cholesky(q)
    ei = np.linalg.inv(e)
    qi = transpose(ei)@ei
    volume = np.prod(np.diagonal(e,axis1=-2,axis2=-1),axis=-1)
    trace = contraction(q,pi)
    K = (trace[...,None,None]*q-2*q@pi@q)/volume[...,None,None]
    dq = partials(q)  # derivative index, then the two lower metric indices
    ch = (dq+dq.swapaxes(-3,-2)-np.moveaxis(dq,-3,-1))@qi[...,None,:,:]/2  # Gamma^k_ij
    return e, ei, qi, volume, K, dq, ch


def canonical_vectors(q, pi, lapses, geometry):
    """Unrestricted continuum Hamiltonian tangents used only to choose test directions."""
    _, _, qi, volume, K, _, ch = geometry
    dch = partials(ch)
    ricci = (np.einsum("...kijk->...ij",dch)-np.einsum("...jikk->...ij",dch)
             +np.einsum("...ijk,...kll->...ij",ch,ch)-np.einsum("...ilk,...jkl->...ij",ch,ch))
    R = contraction(qi,ricci)
    eins = qi@ricci@qi-qi*(R/2)[...,None,None]
    trpi = contraction(q,pi)
    t = pi@q
    kin = trpi**2-2*contraction(t,transpose(t))
    kinetic_grad = (2*trpi[...,None,None]*pi-4*pi@q@pi-qi*(kin/2)[...,None,None])/volume[...,None,None]
    vectors = []
    gr = [partials(l) for l in lapses]
    for l, dl in zip(lapses, gr):
        covh = partials(dl)-np.einsum("...ijk,...k->...ij",ch,dl)
        curv_grad = (qi@covh@qi-qi*contraction(qi,covh)[...,None,None]-l[...,None,None]*eins)*volume[...,None,None]/2
        vectors.append((2*l[...,None,None]*K, -l[...,None,None]*kinetic_grad-curv_grad))
    return vectors, spatial_shifts(q, pi, lapses, qi)


def spatial_shifts(q, pi, lapses, metric_inverse):
    dq = partials(q)
    gr = [partials(l) for l in lapses]
    shifts = []
    for i, j in combinations(range(len(lapses)),2):
        alpha = lapses[i][...,None]*gr[j]-lapses[j][...,None]*gr[i]
        xi = np.einsum("...ij,...j->...i",metric_inverse,alpha)
        dx = partials(xi)
        lie = np.einsum("...k,...kij->...ij",xi,dq)+dx@q+q@transpose(dx)
        shifts.append(mean(contraction(pi,lie)))
    return np.array(shifts)


class Ports:
    def __init__(self, q, pi, cells):
        self.a = 2*np.pi/cells
        self.grid = len(q)
        e, ei, _, _, K, _, ch = spatial_geometry(q, pi)
        self.ei = ei
        gamma = transpose(ei[...,None,:,:]@(ch@e[...,None,:,:]-partials(e)))
        k = K@transpose(ei)
        omega = connection(k, axial(gamma))
        midpoint = [self.a*fourier(omega[...,i,:,:],i,lambda z:np.exp(.5j*self.a*z)) for i in range(3)]
        self.g = [group(log) for log in midpoint]
        self.rods = [coefficients(e[...,i,:]) for i in range(3)]
        # Preserve the chosen triangular section of the coframe along proper time.
        tri = np.tril(2*ei@K@transpose(ei))
        tri[...,np.arange(3),np.arange(3)] *= .5
        self.time_rotation = axial(transpose(ei@(k-e@tri)))
        self.loops = {}
        for i, j in combinations(range(3),2):
            gi, gj = self.g[i], self.g[j]
            self.loops[i,j] = gi@group(self.forward(midpoint[j],i))@inv(group(self.forward(midpoint[i],j)))@inv(gj)

    def forward(self, x, axis):
        if abs(self.a-2*np.pi/self.grid) < 1e-14:
            return np.roll(x,-1,axis=axis)
        return fourier(x,axis,lambda k:np.exp(1j*self.a*k))

    def energies(self, lapse, dl):
        a, rods = self.a, self.rods
        boost = (self.ei@dl[...,None])[...,0]
        time_log = a*connection(boost,lapse[...,None]*self.time_rotation)
        d = group(time_log)
        total = 0.
        for i, j in combinations(range(3),2):
            k = 3-i-j
            sign = parity((0,k+1,i+1,j+1))
            total += mean(fast_levels(sign*lapse[...,None,None]*IDENTITY,-rods[k],self.loops[i,j],a))
        for i, gi in enumerate(self.g):
            j, k = sorted(set(range(3))-{i})
            sign = parity((j+1,k+1,0,i+1))
            side = inv(gi)@d@gi@inv(group(self.forward(time_log,i)))
            total += mean(fast_levels(sign*rods[j],-rods[k],side,a))
        return total/a**3

    def lagrange_berry(self, plus, minus, step):
        """Exterior differentiate the instantaneous ImTr(g^-1 dg e_j tilde e_k)/a."""
        nvec = len(plus)
        F = np.zeros((nvec,nvec))
        for i, gi in enumerate(self.g):
            j,k = sorted(set(range(3))-{i})
            sign = parity((j+1,k+1,0,i+1))
            area = -self.rods[j]@self.rods[k]
            darea, ell = [], []
            for p,m in zip(plus,minus):
                darea.append((-p.rods[j]@p.rods[k]+m.rods[j]@m.rods[k])/(2*step))
                ell.append(inv(gi)@((p.g[i]-m.g[i])/(2*step)))
            for u,v in combinations(range(nvec),2):
                val = ell[v]@darea[u]-ell[u]@darea[v]-(ell[u]@ell[v]-ell[v]@ell[u])@area
                F[u,v] += sign*mean(np.trace(val, axis1=-2, axis2=-1).imag)/self.a
        return F-F.T


def check_size(n, cells):
    q, pi, lapses = test_data(n)
    geometry = spatial_geometry(q,pi)
    vectors, shifts = canonical_vectors(q,pi,lapses,geometry)
    # Independent pair of off-diagonal canonical test directions, in addition
    # to all four full Hamiltonian directions of the benchmark.
    pattern = np.zeros_like(q)
    pattern[...,0,1] = pattern[...,1,0] = np.cos(np.arange(n)*2*np.pi/n)[None,:,None]
    vectors.extend([(pattern, np.zeros_like(q)),(np.zeros_like(q), pattern)])
    symp = np.array([[mean(contraction(b,c)-contraction(d,a)) for c,d in vectors] for a,b in vectors])
    indices = np.triu_indices(4,1)
    np.testing.assert_allclose(-symp[:4,:4][indices], shifts, atol=3e-5)
    assert np.linalg.cond(symp) < 1e5
    ports = Ports(q,pi,cells)
    lgrad = [partials(l) for l in lapses]
    step = 2e-5
    plus, minus, gradients = [], [], []
    for dq, dpi in vectors:
        p, m = Ports(q+step*dq,pi+step*dpi,cells), Ports(q-step*dq,pi-step*dpi,cells)
        gradients.append([(p.energies(l,dl)-m.energies(l,dl))/(2*step) for l,dl in zip(lapses,lgrad)])
        plus.append(p)
        minus.append(m)
    gradients = np.array(gradients).T
    F = ports.lagrange_berry(plus,minus,step)
    actual = (gradients@np.linalg.solve(F,gradients.T))[indices]
    # Report the independent matrix data as well as the final 6 brackets.
    grad_error = np.linalg.norm(gradients+symp[:4])/np.linalg.norm(symp[:4])
    berry_error = np.linalg.norm(F-symp)/np.linalg.norm(symp)
    bracket_error = np.linalg.norm(actual-shifts)/np.linalg.norm(shifts)
    print(f"{cells}^3 lattice, {n}^3 quadrature, relative errors (Berry, gradients, brackets): "
          f"{berry_error:.6f}, {grad_error:.6f}, {bracket_error:.6f}")
    print("  physical", np.round(actual,7), "spatial shifts", np.round(shifts,7), flush=True)
    return actual, shifts, np.array([berry_error,grad_error,bracket_error])


if __name__ == "__main__":
    rng = np.random.default_rng(77)
    z = rng.normal(size=(4,3))+.3j*rng.normal(size=(4,3))
    g = group(.13*coefficients(z))
    u,v = [coefficients(rng.normal(size=(4,3))) for _ in range(2)]
    np.testing.assert_allclose(fast_levels(u,v,g,.23), levels(u,v,g,.23), atol=1e-14)
    results = [check_size(12, cells) for cells in (12,24,48,96,192)]
    fine = check_size(16,192)
    np.testing.assert_allclose(results[-1][0], fine[0], atol=1e-7)
    assert np.all(results[-1][2] < .16*results[0][2])
