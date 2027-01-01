"""Two-polarization maximal initial data and the three-dimensional gauge symbol."""

import numpy as np
import sympy as sp
from scipy import integrate, interpolate, linalg

from tensor_local_gr_parent import spatial_gram, tracefree_basis


def slab_coefficients(z):
    shape = np.array([np.diag([1.,-1.]), [[0.,1.],[1.,0.]]])
    strain = np.array([0.42*np.sin(np.pi*z), 0.29*np.sin(2*np.pi*z)]).T @ shape.reshape(2,4)
    slope = np.array([0.42*np.pi*np.cos(np.pi*z), 0.58*np.pi*np.cos(2*np.pi*z)]).T @ shape.reshape(2,4)
    momentum = np.array([0.63*np.sin(2*np.pi*z), 0.47*np.cos(np.pi*z)]).T @ shape.reshape(2,4)
    v = integrate.cumulative_trapezoid(np.sum(slope*momentum,axis=1)/2,z,initial=0.)
    metric, derivative, tensor, curvature, stress = [], [], [], [], []
    for h, dh, pi, flux in zip(*(a.reshape(-1,2,2) for a in (strain,slope,momentum)),v):
        eigen, basis = linalg.eigh(h)
        g, dg = linalg.expm_frechet(h,dh)
        diff = eigen[1]-eigen[0]
        offdiag = np.exp(eigen[0])*(np.expm1(diff)/diff if diff else 1.)
        divided = np.array([[np.exp(eigen[0]),offdiag],[offdiag,np.exp(eigen[1])]])
        tt = basis@((basis.T@pi@basis)/divided)@basis.T
        t = tt-flux*linalg.inv(g)/2
        metric.append(linalg.block_diag(g,1.))
        derivative.append(linalg.block_diag(dg,0.))
        tensor.append(linalg.block_diag(t,flux))
        curvature.append(np.trace(np.linalg.matrix_power(linalg.solve(g,dg),2))/4)
        stress.append(np.trace(g@tt@g@tt)+1.5*flux**2)
    return tuple(map(np.array,(metric,derivative,tensor,curvature,stress)))


def direct_adm_defects(z,g,dg,t,A,S):
    # Unreduced 3D Christoffels, Ricci and momentum equations. Only d/dz survives.
    jets = np.zeros((len(z),3,3,3))
    jets[:,2] = dg
    lower = (jets.transpose(0,2,1,3)+jets.transpose(0,2,3,1)-jets)/2
    inv = np.linalg.inv(g)
    connection = np.einsum('nab,nbij->naij',inv,lower)
    trace = np.einsum('naai->ni',connection)
    ricci = np.gradient(connection[:,2],z,axis=0,edge_order=2)
    ricci[:,:,2] -= np.gradient(trace,z,axis=0,edge_order=2)
    ricci += np.einsum('nk,nkij->nij',trace,connection)-np.einsum('nakj,nkia->nij',connection,connection)
    scalar = np.einsum('nij,nij->n',inv,ricci)
    div = np.gradient(t[:,:,2],z,axis=0,edge_order=2)+np.einsum('niaj,naj->ni',connection,t)
    div += np.einsum('nj,nij->ni',trace,t)
    assert np.max(abs(S-np.einsum('nij,njk,nkl,nli->n',g,t,g,t))) < 3e-14
    assert np.max(abs(np.einsum('nij,nij->n',g,t))) < 2e-14
    return max(np.max(abs(scalar[2:-2]+A[2:-2])),np.max(abs(div[2:-2])))


def scalar_solve(z,A,S):
    step = z[1]-z[0]
    off = -8/step**2
    diagonal = -2*off-A[1:-1]
    eigen = linalg.eigvalsh_tridiagonal(diagonal,np.full(len(diagonal)-1,off),select='i',select_range=(0,0))[0]
    if eigen <= 0:
        raise ValueError('No positive Dirichlet solution on this branch')
    boundary = np.zeros_like(diagonal)
    boundary[[0,-1]] -= off
    bands = np.array([np.full_like(diagonal,off),diagonal.copy(),np.full_like(diagonal,off)])
    inside = linalg.solve_banded((1,1),bands,boundary)
    source = S[1:-1]
    for _ in range(30):
        bands[1] = diagonal+7*source*inside**-8
        new = linalg.solve_banded((1,1),bands,boundary+8*source*inside**-7)
        error = max(abs(new-inside))
        inside = new
        if error < 2e-12:
            break
    else:
        raise AssertionError('Dirichlet iteration did not converge')
    bands[1] = diagonal+7*source*inside**-8
    adjoint = linalg.solve_banded((1,1),bands,boundary)
    assert min(inside) >= 1-2e-12 and min(adjoint)>0 and np.max(adjoint/inside)<1+2e-12
    energy = step*np.sum(A[1:-1]*inside+source*inside**-7)
    assert abs(energy-8*(inside[0]+inside[-1]-2)/step) < 2e-9
    return inside,adjoint,energy


def check_slab():
    previous = None
    refined = []
    for n in (48,96,192):
        z = np.linspace(0,1,n+1)
        g,dg,t,A,S = slab_coefficients(z)
        defect = direct_adm_defects(z,g,dg,t,A,S)
        assert previous is None or defect < 0.28*previous
        previous = defect
        psi,w,energy = scalar_solve(z,A,S)
        eps = 0.0001
        finite = (scalar_solve(z,A,(1+eps)**2*S)[2]-scalar_solve(z,A,(1-eps)**2*S)[2])/(2*eps)
        gradient = 2*np.sum(w*psi**-7*S[1:-1])/n
        assert abs(finite-gradient) < 1e-8
        endpoint_energy = (A[0]+A[-1]+S[0]+S[-1])/(2*n)
        refined.append(np.array([energy+endpoint_energy,gradient+(S[0]+S[-1])/n]))
        print(f'Two polarization slab: {n:3d} intervals, ADM defect {defect:.3g}, flux {energy:.7f}, adjoint error {abs(finite-gradient):.2g}.')
    ratios = abs((refined[2]-refined[1])/(refined[1]-refined[0]))
    assert np.all((ratios>0.23)&(ratios<0.27))
    print(f'Trapezoidal continuum flux and derivative: refinement ratios {ratios[0]:.6f}, {ratios[1]:.6f}.')
    slope = 3*np.pi
    psi,_,_ = scalar_solve(z,np.full_like(z,slope**2/2),np.zeros_like(z))
    exact = np.cos(slope*(z[1:-1]-0.5)/4)/np.cos(slope/8)
    assert max(abs(psi-exact)) < 0.0001
    try:
        scalar_solve(z,np.full_like(z,(4.1*np.pi)**2/2),np.zeros_like(z))
    except ValueError:
        pass
    else:
        raise AssertionError('Supercritical data passed the positivity criterion')
    print('Constant-gradient slab: cosine solution and loss of the positive branch at the spectral threshold.')


def check_gauge_symbol():
    log2 = sp.symbols('l')
    powers = (15,0,-15)
    g = [sp.Integer(2)**p for p in powers]
    k = sp.Matrix([1,sp.Rational(1,16),sp.Rational(1,256)])
    weights = sp.Matrix(3,3,lambda i,j: 1/g[i] if i==j else (powers[i]-powers[j])*log2/(g[i]-g[j]))
    raw = sp.diag(*(weights*k.applyfunc(lambda x:x*x)))+weights.multiply_elementwise(k*k.T)
    symbol = raw-sp.Rational(2,3)*k*k.T*sp.diag(*(1/x for x in g))
    center,radius = sp.Rational(6935,10000),sp.Rational(5,10000)
    # log(2)=2 atanh(1/3). Bound the tail by its first denominator and a geometric series.
    x = sp.Rational(1,3)
    lower = 2*sum(x**(2*j+1)/(2*j+1) for j in range(5))
    upper = lower+2*x**11/(11*(1-x*x))
    assert center-radius < lower < upper < center+radius
    poly = sp.Poly(symbol.det().subs(log2,center+log2),log2)
    error = sum(abs(poly.nth(j))*radius**j for j in range(1,poly.degree()+1))
    assert poly.nth(0)+error < -sp.Rational(8,10**7)
    norm = (raw.det()).subs(log2,sp.log(2))
    print(f'Log-transverse gauge: certified negative determinant, ratio to the positive unprojected symbol {float(symbol.det().subs(log2,sp.log(2))/norm):.8f}.')


def check_harmonic_energy():
    strain_basis = tracefree_basis()
    jets = np.array([axis[:,None,None]*e for axis in np.eye(3) for e in strain_basis])
    div_h = np.einsum('n jij->ni',jets)
    rng = np.random.default_rng(951)
    for radius in (0.,np.log(19/18)/5):
        h = sum(rng.normal()*e for e in strain_basis)
        h *= radius/linalg.norm(h,2)
        inverse = linalg.expm(-h)
        inverse_derivatives = np.array([[linalg.expm_frechet(-h,-d,compute_expm=False) for d in j] for j in jets])
        remainder = div_h+np.einsum('n jij->ni',inverse_derivatives)
        harmonic_div = np.vstack([remainder,2*inverse])
        gram = linalg.block_diag(spatial_gram(h,jets),8*inverse)-harmonic_div@harmonic_div.T/2
        assert min(linalg.eigvalsh(gram-np.diag([1/9]*15+[3]*3))) > 0.1
        if not radius:
            assert np.allclose(gram,np.diag([0.25]*15+[6.]*3),atol=1e-15)

    # Solve time-symmetric curved data in the original z coordinate. Pull the
    # physical metric into its harmonic longitudinal coordinate dy=dz/psi^2.
    z = np.linspace(0,1,145)
    amp = 0.002
    h = np.array([amp*(np.sin(np.pi*s)*strain_basis[0]+np.sin(2*np.pi*s)*strain_basis[2]) for s in z])
    dh = np.array([amp*np.pi*(np.cos(np.pi*s)*strain_basis[0]+2*np.cos(2*np.pi*s)*strain_basis[2]) for s in z])
    curvature = []
    for m,d in zip(h,dh):
        g,dg = linalg.expm_frechet(m,d)
        mixed = linalg.solve(g,dg)
        curvature.append(np.trace(mixed@mixed)/4)
    A = interpolate.CubicSpline(z,curvature)
    def ode(s,state):
        return np.array([state[1],-A(s)*state[0]/8])
    solution = integrate.solve_bvp(ode,lambda left,right: np.array([left[0]-1,right[0]-1]),
                                   z,np.array([np.ones_like(z),np.zeros_like(z)]),tol=1e-12)
    assert solution.success
    psi,slope = solution.sol(z)
    total = []
    shape = np.diag([-4/3,-4/3,8/3])
    for p,dp,base,dbase in zip(psi,slope,h,dh):
        local_h = base+np.log(p)*shape
        dy_h = p*p*dbase+p*dp*shape
        ugrad = np.array([0.,0.,4*p*dp/3])
        metric_jet = np.array([np.zeros_like(base),np.zeros_like(base),dy_h])
        inverse,deriv = linalg.expm_frechet(-local_h,-dy_h)
        assert linalg.norm(deriv[:,2]+2*inverse@ugrad) < 2e-14
        E = deriv[:,2]+dy_h[:,2]
        density = spatial_gram(local_h,[metric_jet])[0,0]+8*ugrad@inverse@ugrad
        density -= linalg.norm(2*inverse@ugrad+E)**2/2
        total.append(density/(p*p))
    flux = -8*(slope[-1]-slope[0])
    defect = abs(integrate.simpson(total,x=z)-flux)
    assert defect < 5e-12*max(1.,abs(flux))
    print(f'Harmonic energy: full 18-component Gram, physical gauge and transformed boundary flux {flux:.9g}, discrepancy {defect:.2g}.')


if __name__ == '__main__':
    check_slab()
    check_gauge_symbol()
    check_harmonic_energy()
