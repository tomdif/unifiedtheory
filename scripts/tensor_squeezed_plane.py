"""Finite collective spin vacua and the nonlinear transverse two-metric."""
from math import factorial, sqrt

import numpy as np
import scipy.linalg as la
import scipy.sparse as sp

from holomorphic_tensor_phase_audit import finite_operators


def shear(x, y):
    return np.array([[x, y], [y, -x]])


def vacuum(capacity, z, states):
    # Bargmann polynomial (u0^2 + sum Zab ua ub)^(R/2).
    # Multiplying monomials in the original, normalized three-level basis
    # also fixes relative phases for noncommuting input matrices.
    poly = {(0, 0): 1.}
    terms = [(0, 0, 1.), (2, 0, z[0, 0]), (1, 1, 2*z[0, 1]), (0, 2, z[1, 1])]
    for _ in range(capacity//2):
        updated = {}
        for (a, b), c in poly.items():
            for i, j, value in terms:
                key = (a+i, b+j)
                updated[key] = updated.get(key, 0.)+c*value
        poly = updated
    vector = np.array([poly.get((a, b), 0.)*sqrt(factorial(a)*factorial(b)*
                       factorial(capacity-a-b)/factorial(capacity)) for a, b in states])
    return vector/la.norm(vector)


def k_factor(capacity, r):
    pair = np.arange(capacity//2+1)
    w = np.r_[1., np.cumprod(r**2*(capacity-2*pair[:-1])/(capacity-2*pair[:-1]-1))]
    return np.sum(w*(1-2*pair/capacity)*(1+pair))/w.sum()


def precision(z):
    eye = np.eye(len(z))
    return la.solve(eye+z, eye-z)


def spin_plane():
    z, w = shear(.31, -.24), shear(-.11, .41)
    for capacity in (2, 4, 8, 12):
        states, annih = finite_operators(2, 2, capacity, capacity)
        u, v = (vacuum(capacity, point, states) for point in (z, w))
        for i in range(2):
            np.testing.assert_allclose(annih[i]@u, sum(z[i,j]*(annih[j].T@u)
                                                     for j in range(2)), atol=2e-14)
        current = 1j*sum(sp.kron(b.T, b)-sp.kron(b, b.T) for b in annih)
        np.testing.assert_allclose(current@np.kron(u, u), 0, atol=2e-14)
        measured = la.norm(current@np.kron(u, v))**2
        theory = la.norm(z-w, 'fro')**2*k_factor(capacity, la.norm(z, 2))*k_factor(capacity, la.norm(w, 2))
        np.testing.assert_allclose(measured, theory, rtol=3e-13)
        # Two internal excitations on one site; both real shear polarizations
        # have the same propagation, checked on all three pair states.
        blank = np.eye(len(states))[states.index((0, 0))]
        for state in [(2, 0), (1, 1), (0, 2)]:
            local = np.eye(len(states))[states.index(state)]
            x, y = np.kron(local, blank), np.kron(blank, local)
            np.testing.assert_allclose(current@(current@x), 2*(1-1/capacity)*(x-y), atol=2e-14)
    g, h = precision(z), precision(w)
    assert la.norm(g@h-h@g) > .1
    large = 2*sum((z[0]-w[0])**2)/((1-la.norm(z, 2)**2)*(1-la.norm(w, 2)**2))
    affine = np.trace(la.solve(g, h)+la.solve(h, g)-2*np.eye(2))/4
    np.testing.assert_allclose(large, affine, atol=2e-14)
    errors = [abs(la.norm(z-w,'fro')**2*k_factor(n,la.norm(z,2))*k_factor(n,la.norm(w,2))-large)
              for n in (20, 80, 320, 1280)]
    assert all(3.5 < a/b < 4.5 for a,b in zip(errors, errors[1:]))
    print(f'noncommuting link limit {large:.9f}, finite-capacity errors {errors}')

    # Compare the physical shell energy with -R from a metric jet, computing
    # the latter from the three-dimensional Christoffel symbols and their
    # derivatives rather than using the trace identity as the comparator.
    def metric(x):
        point = shear(.24*np.cos(x), .31*np.sin(1.3*x))
        return la.block_diag(precision(point), 1.)
    at = .47
    for step in (.04, .02, .01):
        x = at
        gm, g0, gp = metric(x-step), metric(x), metric(x+step)
        dg, d2g = (gp-gm)/(2*step), (gp-2*g0+gm)/step**2
        inv = la.inv(g0)
        deriv, jet = np.zeros((3,3,3)), np.zeros((3,3,3,3))
        deriv[2], jet[2,2] = dg, d2g
        def symbols(a, d):
            return .5*np.einsum('hl,ijl->hij',a,d+d.swapaxes(0,1)-d.transpose(1,2,0))
        gamma = symbols(inv,deriv)
        dgamma = np.stack([symbols(-inv@deriv[k]@inv,deriv)+symbols(inv,jet[k]) for k in range(3)])
        ricci = np.einsum('kkij->ij',dgamma)-np.einsum('jkik->ij',dgamma)
        ricci += np.einsum('kkl,lij->ij',gamma,gamma)-np.einsum('kjl,lik->ij',gamma,gamma)
        scalar = np.sum(inv*ricci)
        packet = np.trace(la.solve(gm,gp)+la.solve(gp,gm)-2*np.eye(3))/(4*(2*step)**2)
        assert abs(scalar+packet) < 4*step**2
    print('three-dimensional Ricci jet and nonlinear spin stiffness agree on a varying shear profile')



def disk_overlap(z, w):
    """Born probability between the two normalized real Gaussian vacua."""
    return 1 / (1 + abs(z-w)**2 / ((1-abs(z)**2)*(1-abs(w)**2)))


def overlap_transfer():
    from scipy.special import roots_laguerre

    labels = [.23+.17j, -.33+.21j, .65-.19j, .04+.82j, 0j]
    precisions = [precision(shear(z.real, z.imag)) for z in labels]
    gram = np.array([[disk_overlap(z, w) for w in labels] for z in labels])
    for i, g in enumerate(precisions):
        for j, h in enumerate(precisions):
            # Integral of the product of two normalized Gaussians.
            direct = 4*np.sqrt(la.det(g)*la.det(h))/la.det(g+h)
            np.testing.assert_allclose(gram[i, j], direct, rtol=3e-14)
    for copies in (1, 2, 5, 20):
        assert la.eigvalsh(gram**copies).min() > 0
    errors = []
    for capacity in (8, 16, 32, 64):
        states, _ = finite_operators(2, 2, capacity, capacity)
        left, right = [vacuum(capacity, shear(z.real, z.imag), states) for z in labels[:2]]
        errors.append(abs(abs(left@right)**2-gram[0, 1]))
    assert errors[-1] < errors[0]/6

    u, weights = roots_laguerre(32)
    angle = np.exp(2j*np.pi*np.arange(128)/128)
    z = labels[0]
    # f lies in L2(H^2). Test at an off-center point to resolve the disk metric.
    def observable(w):
        return (w.real + abs(w)**2)*(1-abs(w)**2)**2
    x, r2 = z.real, abs(z)**2
    lap = (1-r2)**2/4 * (4*(1-r2)**2 +
           (x+r2)*(16*r2-8) + 8*(r2-1)*(x+2*r2))
    rates = []
    for copies in (16, 32, 64, 128, 256, 512):
        radial = np.sqrt(-np.expm1(-u/(copies-1)))[:, None]*angle
        points = (z+radial)/(1+z.conjugate()*radial)
        transfer = weights@observable(points).mean(axis=1)
        rates.append(abs((copies-1)*(transfer-observable(z))-lap))
        b = 2.7
        np.testing.assert_allclose(weights@np.exp(-b*u/(copies-1)),
                                   (copies-1)/(copies-1+b), rtol=1e-14)
    assert rates[-1] < rates[0]/20 and rates[-1] < .02
    print(f'finite-spin Born-overlap errors {errors}, disk-generator errors {rates}')


def vacuum_clock_paths():
    """Read the null-direction clock directly from finite products of Born overlaps."""
    from scipy.integrate import quad
    from scipy.special import j0, j1

    def phi(t, x):
        return .47*np.log(t)+.62*j0(t)*np.cos(x+.4)
    def derivatives(t, x):
        return .47/t-.62*j1(t)*np.cos(x+.4), -.62*j0(t)*np.sin(x+.4)
    # A straight timelike path for independent integration of the Einstein constraint.
    exact = quad(lambda t: t*sum(d*d for d in derivatives(t, 0))/4, 1., 1.8)[0]
    errors = []
    for count in (20, 80, 320, 1280):
        h = .4/count
        t = 1+h*np.arange(2*count+1)
        measures = []
        for direction in (1, -1):
            x = direction*h*np.minimum(np.arange(2*count+1), 2*count-np.arange(2*count+1))
            z = np.tanh(phi(t, x)/2)
            loss = np.log1p(np.diff(z)**2/((1-z[:-1]**2)*(1-z[1:]**2)))
            # Fresh copies or sequential postselection with a varying copy count.
            measures.append(np.floor(t[:-1]/h+1e-10)@loss)
        errors.append(max(abs(np.asarray(measures)-exact)))
    assert errors[-1] < errors[0]/48 and errors[-1] < 2e-5
    # A separate coherent clock acts as an independent readout on this protocol.
    # Each success multiplies both levels equally. Keep the full complex coherence.
    phase = np.exp(-1j*2.7*.8)
    free = np.array([1, phase])/np.sqrt(2)
    for cost in measures:
        live = np.exp(-cost/2)*free
        np.testing.assert_allclose(live@live.conj(), np.exp(-cost))
        np.testing.assert_allclose(live[1]/live[0], phase)
    print(f'null-path log success cost {exact:.9f}, two-route discretization errors {errors}')


def spacetime_ricci():
    """Compute all ten spacetime Ricci components from exact metric jets at a point."""
    import sympy as sy

    t, p, q, l = variables = sy.symbols('t p q l')
    conformal = sy.exp(l/2)/sy.sqrt(t)
    shape = sy.Matrix([[sy.exp(p), sy.exp(p)*q],
                       [sy.exp(p)*q, sy.exp(-p)+sy.exp(p)*q**2]])
    metric = sy.diag(-conformal, conformal, t*shape)
    point = {t: 1, p: 0, q: 0, l: 0}
    inv = metric.subs(point).inv()
    first = [metric.diff(v).subs(point) for v in variables]
    second = [[metric.diff(v, w).subs(point) for w in variables] for v in variables]
    zero = sy.zeros(4)
    indices = range(4)

    def from_fields(gradient, hessian):
        dg = [sum((gradient[v][i]*first[v] for v in indices), zero) for i in indices]
        ddg = [[sum((hessian[v][i,j]*first[v] for v in indices), zero) +
                sum((gradient[v][i]*gradient[w][j]*second[v][w]
                     for v in indices for w in indices), zero)
                for j in indices] for i in indices]

        def christoffel(a, d):
            return [[[sum(a[k,v]*(d[i][v,j]+d[j][v,i]-d[v][i,j])
                         for v in indices)/2 for j in indices]
                     for i in indices] for k in indices]
        gamma = christoffel(inv, dg)
        def derivative(k):
            left = christoffel(-inv*dg[k]*inv, dg)
            right = christoffel(inv, ddg[k])
            return [[[left[u][i][j]+right[u][i][j] for j in indices]
                     for i in indices] for u in indices]
        change = [derivative(k) for k in indices]
        return sy.Matrix(4, 4, lambda i,j:
            sum(change[k][k][i][j]-change[j][k][i][k] for k in indices) +
            sum(gamma[k][k][v]*gamma[v][i][j]-gamma[k][j][v]*gamma[v][i][k]
                for k in indices for v in indices))

    def twojet(tt, tz, zz):
        return sy.Matrix([[tt,tz,0,0], [tz,zz,0,0], [0]*4,[0]*4])

    def evaluate(jet, scale):
        a,b,c,d,u,v,s,r = map(sy.Rational, jet)
        ptt, qtt = u-a+c*c-d*d, v-c-2*(a*c-b*d)
        lt, lz = a*a+b*b+c*c+d*d, 2*(a*b+c*d)
        ltt = lt+2*(a*ptt+b*s+a*(c*c+d*d)+c*qtt+d*r)
        ltz = 2*(a*s+b*u+b*(c*c+d*d)+c*r+d*v)
        lzz = 2*(s*b+a*u+2*b*c*d+r*d+c*v)
        g1 = [[1,0,0,0], [a,b,0,0], [c,d,0,0], [scale*lt,scale*lz,0,0]]
        g2 = [zero,twojet(ptt,s,u),twojet(qtt,r,v),scale*twojet(ltt,ltz,lzz)]
        return from_fields(g1, g2)

    generic = (2,-1,3,2,1,3,-2,4)
    assert evaluate(generic, 1) == zero
    assert evaluate(generic, sy.Rational(1,2)) != zero
    # Homogeneous polarized benchmark P=p log(t), t=1.
    pvalue = sy.Rational(2,3)
    for scale in (0,sy.Rational(1,2),1,2):
        ricci = evaluate((pvalue,0,0,0,0,0,0,0),scale)
        einstein_tt = ricci[0,0]+(inv*ricci).trace()/2
        assert einstein_tt == (scale-1)*pvalue**2/4
    print('all ten 4D Ricci components vanish on a nonpolarized jet; clock rescaling gives the predicted nonzero G_tt')


def geometric_area_mode():
    """Release the determinant of the microscopic Gaussian covariance."""
    g = np.array([[1.5, .2], [.2, .8]])
    h = np.array([[.9, -.3], [-.3, 1.7]])
    for scale in (.4, 1., 2.5):
        left, right = scale*g, scale*h
        k = 4*np.sqrt(la.det(left)*la.det(right))/la.det(left+right)
        current_energy = np.trace(la.solve(left,right)+la.solve(right,left)-2*np.eye(2))/4
        np.testing.assert_allclose(k, 4*np.sqrt(la.det(g)*la.det(h))/la.det(g+h))
        np.testing.assert_allclose(current_energy, np.trace(la.solve(g,h)+la.solve(h,g)-2*np.eye(2))/4)
    # On a pure determinant trajectory the target metric is d(log area)^2.
    # Directly form the 4D Ricci trace on the transverse Killing orbits.
    import sympy as sy
    t, rate = sy.symbols('t rate', real=True)
    rho = sy.exp(rate*t)
    scale = sy.sqrt(rho)
    transverse_trace = 2*(scale.diff(t,2)/scale + (scale.diff(t)/scale)**2)
    assert sy.simplify(sy.diff(sy.log(rho),t,2)) == 0
    assert sy.simplify(transverse_trace-rate**2) == 0
    print('free covariance determinant has log-area geodesics; their transverse Ricci trace equals rate squared')


if __name__ == '__main__':
    spin_plane()
    overlap_transfer()
    vacuum_clock_paths()
    spacetime_ricci()
    geometric_area_mode()
