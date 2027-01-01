"""Measure a chiral curvature response in a positive four-copy oscillator vacuum."""
from itertools import combinations, combinations_with_replacement, product
from math import sqrt

import numpy as np
import scipy.linalg as la
import scipy.sparse as sp
import sympy as sy
from scipy.sparse.linalg import eigsh


def occupations(modes, cutoff, parity):
    return [state for number in range(parity, cutoff+1, 2)
            for state in combinations_with_replacement(range(modes), number)]


def position_maps(inputs, outputs, modes):
    index = {s:i for i,s in enumerate(outputs)}
    result = []
    for mode in range(modes):
        rows, cols, values = [], [], []
        for c, state in enumerate(inputs):
            n = state.count(mode)
            raised = tuple(sorted((*state,mode)))
            if raised in index:
                rows.append(index[raised])
                cols.append(c)
                values.append(sqrt((n+1)/2))
            if n:
                vector = list(state)
                vector.remove(mode)
                lowered = tuple(vector)
                if lowered in index:
                    rows.append(index[lowered])
                    cols.append(c)
                    values.append(sqrt(n/2))
        result.append(sp.coo_matrix((values,(rows,cols)),shape=(len(outputs),len(inputs))).tocsr())
    return result


def measure_cell(y, cutoff, need_gap=False):
    copies, colors = 4, 3
    modes = copies*colors
    states = occupations(modes,cutoff,0)
    odd = occupations(modes,cutoff+1,1)
    outer = occupations(modes,cutoff+2,0)
    qi, qo = position_maps(states,odd,modes), position_maps(odd,outer,modes)
    index = {s:i for i,s in enumerate(outer)}
    identity = sp.coo_matrix((np.ones(len(states)),([index[s] for s in states],np.arange(len(states)))),
                             shape=(len(outer),len(states))).tocsr()
    perturbation = y-np.eye(colors)
    # All constraints map to cutoff+2. Excitations beyond the trial space
    # still pay their full energy in D*D.
    quadrics, exchange = {}, {}
    for a,b in product(range(copies),repeat=2):
        quadrics[a,b] = sum(perturbation[i,j]*(qo[3*a+i]@qi[3*b+j])
                            for i,j in product(range(colors),repeat=2))
        rows, cols, vals = [],[],[]
        for col,s in enumerate(states):
            for i in range(colors):
                ma, mb = 3*a+i, 3*b+i
                n = s.count(mb)
                if n:
                    mid = list(s)
                    mid.remove(mb)
                    val = sqrt(n*(mid.count(ma)+1))
                    mid.append(ma)
                    rows.append(index[tuple(sorted(mid))])
                    cols.append(col)
                    vals.append(val)
        exchange[a,b] = sp.coo_matrix((vals,(rows,cols)),shape=identity.shape).tocsr()
    number = sum(exchange[a,a] for a in range(copies))
    trace = sum(quadrics[a,a] for a in range(copies))
    h = sp.csr_matrix((len(states),len(states)),dtype=complex)
    for a,b in product(range(copies),repeat=2):
        d = exchange[a,b]+quadrics[a,b]/2
        if a==b:
            d -= (number+trace/2)/copies
        h += d.conjugate().T@d
    rng = np.random.default_rng(212)
    val,vec = eigsh(h,k=(2 if need_gap else 1),which='SA',v0=rng.normal(size=len(states)),tol=2e-12)
    order = np.argsort(val)
    ground = vec[:,order[0]]
    k1_adj = 2*exchange[0,0]+colors*identity+quadrics[0,0].conjugate()
    k2 = 2*exchange[1,1]+colors*identity+quadrics[1,1]
    return val[order], np.vdot(k1_adj@ground,k2@ground)


def singularity_and_reality(y):
    root = np.asarray(la.sqrtm(y),dtype=complex)
    f = lambda x: np.trace(la.sqrtm(x))**2
    weight = np.trace(root)*la.inv(root)
    np.testing.assert_allclose(weight@y@weight.T,f(y)*np.eye(3),atol=2e-13)
    direction = np.array([[.12,.2j,.06],[.2j,-.13,.04j],[.06,.04j,.14]])
    derivative = (f(y+1e-5*direction)-f(y-1e-5*direction))/2e-5
    np.testing.assert_allclose(derivative, np.trace(weight@direction),atol=2e-8)
    # Infinitesimal gauge-independent constitutive response at isotropy.
    tf = direction-np.trace(direction)*np.eye(3)/3
    def constitutive(x):
        z = np.asarray(la.sqrtm(x),dtype=complex)
        return np.trace(z)*la.inv(z)
    measured = (constitutive(np.eye(3)+1e-5*direction)-constitutive(np.eye(3)-1e-5*direction))/2e-5
    np.testing.assert_allclose(measured,-1.5*tf,atol=2e-8)

    # Orientation chosen so the triple of real de Sitter tetrad two-forms
    # has F^i wedge F^j=2 i delta^ij at unit curvature scale.
    for n in (1.,1+.04j):
        electric, magnetic = 1j*n*np.eye(3),np.eye(3)
        xx = electric@magnetic.T+magnetic@electric.T
        mixed = electric@magnetic.conj().T+magnetic@electric.conj().T
        assert min(la.eigvalsh(np.real(la.sqrtm(xx/(2j))))) > .99
        np.testing.assert_allclose(mixed,-2*np.imag(n)*np.eye(3))
    # Same raw X, inequivalent mixed products: complex duality stretch.
    a = np.diag(np.exp(1j*np.array([.06,-.03,.02])))
    e,b = 1j*a,la.inv(a).T
    np.testing.assert_allclose(e@b.T+b@e.T,2j*np.eye(3))
    assert la.norm(e@b.conj().T+b@e.conj().T)>.2

    x1,x2 = np.diag([4.,1.,1.]),np.diag([1.,4.,1.])
    defect = f(x1+x2)-f(x1)-f(x2)
    np.testing.assert_allclose(defect,4*np.sqrt(10)-10)
    print(f'constitutive identity and complex variation passed; additive frozen-phase defect {defect:.8f}')


def coherent_return(y, cutoff=8):
    """Two real, unitary pulses, including the probability of a vacuum return."""
    count = 3
    states = occupations(count, cutoff, 0)
    odd = occupations(count, cutoff+1, 1)
    outer = occupations(count, cutoff+2, 0)
    qi = position_maps(states, odd, count)
    qo = position_maps(odd, outer, count)
    # Exact Gaussian projected into the Fock trial space, independently of
    # the Ritz eigenvector of the full twelve-oscillator Hamiltonian above.
    z = np.asarray(la.sqrtm(y), dtype=complex)
    squeeze = la.solve(np.eye(count)+z, np.eye(count)-z)
    amplitude = {(): 1.0}
    for state in states[1:]:
        i = state[0]
        residual = list(state[1:])
        value = 0j
        for j in set(residual):
            lower = residual.copy()
            lower.remove(j)
            value += squeeze[i,j]*sqrt(residual.count(j))*amplitude[tuple(lower)]
        amplitude[state] = value/sqrt(state.count(i))
    ground = np.array([amplitude[s] for s in states])
    ground /= la.norm(ground)
    initial = np.outer(ground, ground)

    def quadratic(matrix):
        return sum(matrix[i,j]*(qo[i]@qi[j]) for i,j in product(range(count),repeat=2))[:len(states)].toarray()

    kinetic = np.diag([2*len(s)+count for s in states])
    p_vals, p_basis = la.eigh(kinetic+quadratic(y.real-np.eye(count)))
    q_vals, q_basis = la.eigh(quadratic(y.imag))

    def pulse(w, vals, basis, time):
        coefficients = basis.T@w@basis
        return basis@(coefficients*np.exp(1j*time*np.outer(vals,vals)))@basis.T

    limiting = np.exp(1j*(np.trace(z)**2).real)
    distances = []
    for cells in (16,64,256,1024):
        w = pulse(initial, q_vals, q_basis, -1/cells)
        w = pulse(w, p_vals, p_basis, 1/cells)
        single = np.vdot(initial, w)
        total = single**cells
        distances.append(abs(total-limiting))
        if abs(single) > 1+2e-14:
            raise AssertionError("unitary vacuum overlap exceeded one")
    assert distances[-1] < distances[0]/45 and distances[-1] < .001
    print(f'coherent return over 16 to 1024 cells: phase and visibility error {distances[0]:.6g} to {distances[-1]:.6g}')


def chirality_exchange():
    """Vacuum swap and relative clock on a pair of conjugate curvature triples."""
    def measure(e, b):
        x = e@b.T+b@e.T
        r = e@b.conj().T+b@e.conj().T
        y = x/(2j)
        full = np.block([[y, r/2], [r.T/2, y.conjugate()]])
        z = np.asarray(la.sqrtm(full),dtype=complex)
        zz = la.block_diag(z,z)
        perm = [6,7,8,3,4,5,0,1,2,9,10,11]
        swapped = zz[np.ix_(perm,perm)]
        purity = np.sqrt(la.det(zz.real)/la.det((zz.conj()+swapped)/2))
        assert abs(purity.imag)<2e-13
        # Relative diagonal chiral energy applied to the Gaussian yields
        # its constant at the origin plus a quadratic polynomial. On an
        # unentangled state the quadratic part vanishes.
        clock = np.trace(z[:3,:3])-np.trace(z[3:,3:])
        return y, 1-purity.real, abs(clock)

    unit = np.eye(3, dtype=complex)
    # Real vierbein with real Weyl-electric and Weyl-magnetic perturbations.
    # Conjugate-paired real geometry permits even a non-real Weyl spectrum.
    w = np.array([[1.04+.06j,.03-.01j,0],[.03-.01j,.99-.02j,.02j],
                  [0,.02j,.97-.04j]])
    y0,swap0,clock0 = measure(1j*w,w)
    assert abs(swap0)<1e-13 and clock0<1e-12
    a = np.diag(np.exp(1j*np.array([.06,-.03,.02])))
    y1,swap1,clock1 = measure(1j*a, la.inv(a).T)
    np.testing.assert_allclose(y1,unit,atol=1e-14)
    assert swap1 > .0001
    y2,swap2,clock2 = measure(1j*(1+.04j)*unit,(1+.04j)*unit)
    assert abs(swap2)<1e-13 and clock2>.2
    print(f'chiral comparison: real anisotropic ({swap0:.2g}, {clock0:.2g}), '
          f'same-X impostor swap cost {swap1:.7g}, complex volume clock mismatch {clock2:.7g}')


def link_momentum_echo():
    """A real quantum link feels the phase measured by adjacent vacuum cells."""
    count=256
    k=np.fft.fftfreq(count,1/count)
    x=2*np.pi*np.arange(count)/count
    # Two adjacent cells depend on one common periodic register.
    y1,y2=1+.15*np.cos(x),1+.09*np.sin(2*x)
    phase=(2+np.sqrt(y1))**2+(2+np.sqrt(y2))**2
    force=(2+np.sqrt(y1))*(-.15*np.sin(x))/np.sqrt(y1)
    force+=(2+np.sqrt(y2))*(.18*np.cos(2*x))/np.sqrt(y2)
    eps=.25
    kick=np.exp(1j*phase/eps)
    p=lambda state:np.fft.ifft(eps*k*np.fft.fft(state))
    ground=np.exp(1.5*np.cos(x-.7)+.1j*np.sin(3*x))
    ground/=la.norm(ground)
    transferred=kick.conj()*p(kick*ground)-p(ground)
    err=la.norm(transferred-force*ground)
    direct=la.norm(p(ground))**2+la.norm(p(kick*ground))**2
    completed=2*la.norm(p(ground)+force*ground/2)**2+la.norm(force*ground)**2/2
    assert err<2e-12 and abs(direct-completed)<2e-12
    print(f'shared-link momentum transfer error {err:.3g}; positive energy identity error {abs(direct-completed):.3g}')


def shared_links():
    """All six faces use ordinary holonomies of the same varying connection."""
    rng = np.random.default_rng(321)
    a0,a1,b0,b1 = .09*rng.normal(size=(4,4,3))+.05j*rng.normal(size=(4,4,3))
    n1,n2 = np.array([1.,-2,1,3]),np.array([-1.,2,2,1])
    def conn(x,a,b):
        base = np.vstack([np.zeros(3),-1j*np.exp(x[0])*np.eye(3)])
        return base+a*(a0*np.cos(n1@x)+a1*np.sin(n1@x))+b*(b0*np.cos(n2@x)+b1*np.sin(n2@x))
    origin = np.zeros(4)
    def normalize(ff):
        electric = np.array([ff[0,d] for d in (1,2,3)])
        magnetic = np.array([ff[2,3],-ff[1,3],ff[1,2]])
        return (electric.T@magnetic+magnetic.T@electric)/(2j)
    def direct(a,b):
        aa = conn(origin,a,b)
        derivatives = a*n1[:,None,None]*a1+b*n2[:,None,None]*b1
        derivatives[0,1:] -= 1j*np.eye(3)
        return normalize({(m,n): derivatives[m,n]-derivatives[n,m]+np.cross(aa[m],aa[n])
                          for m in range(4) for n in range(m+1,4)})
    def vector_cross(v):
        return np.cross(v,np.eye(3)).T
    def lattice(h,a,b):
        directions = np.eye(4)
        def link(point,axis):
            return la.expm(h*vector_cross(conn(point+h*directions[axis]/2,a,b)[axis]))
        faces = {}
        for m in range(4):
            for n in range(m+1,4):
                hol = link(origin,m)@link(h*directions[m],n)@la.inv(link(h*directions[n],m))@la.inv(link(origin,n))
                # Antisymmetric part is the principal log through O(h^6);
                # it is also a bounded, single-valued stencil on real SU(2).
                skew = (hol-hol.T)/(2*h*h)
                faces[m,n] = np.array([skew[2,1],skew[0,2],skew[1,0]])
        return normalize(faces)
    np.testing.assert_allclose(direct(0,0),np.eye(3))
    a,b = .27,-.31
    target = direct(a,b)
    errors = []
    for h in (.08,.04,.02,.01):
        y = lattice(h,a,b)
        errors.append(la.norm(y-target))
    assert errors[-1]<errors[0]/7
    f = lambda y: np.trace(la.sqrtm(y))**2
    # A trilinear derivative on actual noncommuting connection links rather
    # than on three unconstrained curvature matrices.
    def mixed(fun, step):
        return ((fun(step,step)-2*fun(0,step)+fun(-step,step))
                -(fun(step,-step)-2*fun(0,-step)+fun(-step,-step)))/(2*step**3)
    reference = mixed(lambda u,v:f(direct(u,v)),.008)
    measured = [mixed(lambda u,v:f(lattice(h,u,v)),.008) for h in (.04,.02,.01)]
    assert abs(reference.real)>.003 and abs(measured[-1]-reference)<abs(measured[0]-reference)/3
    # The four canonical velocity constraints follow from the measured derivative.
    mag = np.array([[1.,.03j,.06],[-.04,.91,.015j],[.02,.03j,1.12]])
    z = np.asarray(la.sqrtm(target),dtype=complex)
    triad = mag@(np.trace(z)*la.inv(z))
    ratio = la.solve(triad,mag)
    np.testing.assert_allclose(ratio,ratio.T,atol=3e-14)
    np.testing.assert_allclose(np.trace(ratio),1,atol=2e-14)
    print(f'shared plaquette errors {errors}; mixed cubic {measured[-1]:.7f}, continuum {reference:.7f}')


def anisotropic_history():
    """Solve the homogeneous link-force equations, then compute Ricci independently."""
    t, lam = sy.symbols('t Lambda', positive=True)
    # Distinct positive offsets yield genuine shear and Weyl curvature.
    offsets = sy.symbols('d0:3', positive=True)
    p = [t+b for b in offsets]
    inv = [1/x for x in p]
    vol = 1/sum(inv)
    rate = [vol*x*x for x in inv]
    m = [lam*vol*x for x in inv]
    square_det = sy.prod(m)
    # a_i = c_i m_i / sqrt(prod m), with c_i'/c_i=rate_i.
    vol_rate = vol*sum(x*x for x in inv)
    assert sy.factor(vol.diff(t)/vol-vol_rate)==0
    for i in range(3):
        j,k=(i+1)%3,(i+2)%3
        log_a_rate=rate[i]-vol_rate/2+sum(inv)/2-inv[i]
        assert sy.factor(log_a_rate-vol*inv[j]*inv[k])==0
        # H_i = sqrt(prod m)/m_i.  N = sqrt(prod m)/(Lambda^2 V).
        # Compute (1/N) H_i' + H_i^2 and H_j H_k algebraically.
        electric = lam**2*vol/m[i]*(vol_rate/2-sum(inv)/2+inv[i])+square_det/m[i]**2
        magnetic = square_det/(m[j]*m[k])
        assert sy.factor(electric-m[i])==0
        assert sy.factor(magnetic-m[i])==0
        assert sy.factor(electric+sum(m)-m[i]-lam)==0
    assert sy.factor(sum(m)-lam)==0
    # Direct finite differences in the link action, before using continuum
    # extremality. A compact pulse perturbs just one spatial register.
    from scipy.integrate import cumulative_trapezoid
    def force(n, offshell):
        grid=np.linspace(1.,2.,n+1)
        dt=grid[1]-grid[0]
        p=grid[:,None]+np.array([.1,.35,.8])
        v=1/np.sum(1/p,axis=1)
        u=v[:,None]/p**2
        q=cumulative_trapezoid(u,grid,axis=0,initial=0)+np.log(v[0])/3
        q[:,0]+=offshell*np.sin(4*grid)
        # Cell quadrature in the connection-rate variables, first derivative
        # with respect to the sampled log link exactly by the chain rule.
        speeds=np.diff(q,axis=0)/dt
        roots=np.sqrt(speeds)
        sums=roots.sum(axis=1)
        volume=np.exp(((q[:-1]+q[1:])/2).sum(axis=1))
        l=volume*sums**2
        momentum=volume[:,None]*sums[:,None]/roots
        residual=(l[1:]+l[:-1])[:,None]/2-np.diff(momentum,axis=0)/dt
        return np.max(abs(residual[3:-3]))
    sequence=[force(n,0) for n in (32,64,128)]
    control=force(128,.005)
    assert sequence[-1]<sequence[0]/12 and control>100*sequence[-1]
    print(f'anisotropic link history: Ricci/Lambda exactly diag(-1,1,1,1); '
          f'force residual {sequence[0]:.3g} to {sequence[-1]:.3g}, displaced control {control:.3g}')


def three_state_clock():
    """Evolve the internal amplitudes and integrate their measured shape currents."""
    from scipy.optimize import brentq
    momenta = np.array([.29, -.21, -.08])
    starts, ends, steps = -.4, .65, 1800
    dq = (ends-starts)/steps
    ones = np.ones((3,3))
    def modes(q):
        return la.eigh(np.diag(momenta)-np.exp(q)*ones)
    _, basis=modes(starts)
    speeds=(.16,.04,.01)
    states=np.tile(basis[:,0].astype(complex)[:,None],(1,len(speeds)))
    shifts=np.zeros((2,len(speeds)))
    reference=np.zeros(2)
    for k in range(steps):
        q=starts+(k+.5)*dq
        vol=np.exp(q)
        vals, vec=modes(q)
        root=brentq(lambda x: vol*sum(1/(x+momenta))-1, -min(momenta)+1e-12, 3*vol-min(momenta)+1)
        np.testing.assert_allclose(-vals[0],root,atol=1e-12)
        assert vals[1]-vals[0] >= vol-2e-13
        weights=(root+momenta)**-2
        reference+=dq*(weights[:2]-weights[2])/sum(weights)
        half=np.exp(-.5j*dq*vals[:,None]/speeds)*(vec.T@states)
        probabilities=abs(vec@half)**2
        shifts+=dq*(probabilities[:2]-probabilities[2:])
        states=vec@(np.exp(-.5j*dq*vals[:,None]/speeds)*half)
    errors=la.norm(shifts-reference[:,None],axis=0)
    np.testing.assert_allclose(np.sum(abs(states)**2,axis=0),1,atol=3e-12)
    assert errors[-1]<errors[0]/100 and errors[-1]<1e-5
    print(f'three-state unitary clock: anisotropic shape drift {reference}; errors {errors}')


def spatial_flux_comparator():
    """A scalar and nine ordered-pair states compare triad and plaquette flux."""
    def matrix(e, b, detuning):
        def residual(x):
            scalar, pair = x[0], x[1:].reshape(3,3)
            asym = pair-pair.T
            return np.r_[(e@pair-scalar*b).ravel(), asym[np.triu_indices(3,1)],
                         np.trace(pair)-detuning*scalar]
        return np.array([residual(x) for x in np.eye(10)]).T
    powers=np.array([-2.,3.,6.])/7
    t=1.4
    scale=t**powers
    ed=np.array([-scale[(i+1)%3]*scale[(i+2)%3] for i in range(3)])
    rates=powers/t
    curvature=np.array([rates[(i+1)%3]*rates[(i+2)%3] for i in range(3)])
    transform=np.array([[.88,.25,.02],[-.28,.95,.1],[.08,.02,1.03]])
    e=transform@np.diag(ed)
    b=e@np.diag(curvature)
    # Internal frame covariance is also tested by a non-unitary complex
    # orthogonal transformation, independently of the spatial frame.
    gen=np.array([[0,1,0],[-1,0,0],[0,0,0]])
    frame=la.expm((.15+.21j)*gen)
    e,b=e@frame.T,b@frame.T
    exact=la.svdvals(matrix(e,b,0))
    flat=la.svdvals(matrix(e,np.zeros_like(b),0))
    scalar=la.svdvals(matrix(e,b+.08*e,0))
    vector=la.svdvals(matrix(e,b+.08*e@gen,0))
    assert max(exact[-1],flat[-1])<2e-14 and min(exact[-2],flat[-2])>.5
    assert min(scalar[-1],vector[-1])>.03
    print(f'zero-Lambda spatial flux: Kasner residual {exact[-1]:.3g}, flat {flat[-1]:.3g}, '
          f'trace and antisymmetric insertions {scalar[-1]:.4f}, {vector[-1]:.4f}')


def extended_face_vacuum():
    """Carry the measured flux as an independent face register through zero curvature."""
    unit=np.eye(3)
    wedge=np.block([[0*unit,unit],[unit,0*unit]])
    flux=np.vstack([1j*unit,unit])
    def slack(b,f,lam):
        def op(v):
            s, u=v[0],v[1:].reshape(3,3)
            return np.r_[(b@u-s*f).ravel(),(u-u.T)[np.triu_indices(3,1)],np.trace(u)-lam*s]
        return la.svdvals(np.array([op(x) for x in np.eye(10)]).T)[-1]
    # Arbitrary mixed-sign Weyl tensor, including a non-diagonalizable
    # nilpotent of Petrov type N and a large anti-self-dual perturbation.
    v=np.array([1,1j,0])
    nilpotent=np.outer(v,v)
    generic=np.array([[3,.2j,-.3],[.2j,-1,.1],[-.3,.1,-2]])
    assert la.norm(nilpotent@nilpotent)<1e-14 and la.norm(nilpotent)>1
    defects=[]
    for w in (0*unit,nilpotent,generic):
        for z in (0,.01,1.):
            m=(1-z)*unit+z*w
            f=flux@m
            assert slack(flux,f,np.trace(m))<1e-13
            if z<.1:
                x=f.T@wedge@f/(2j)
                root=np.asarray(la.sqrtm(x),dtype=complex)
                df=np.trace(root)*la.inv(root)
                np.testing.assert_allclose(f@df/np.trace(m),flux,atol=5e-14)
        defects.append(slack(flux,flux@w+.12*flux.conj(),0))
    assert min(defects)>.05
    # Real curved-frame covariant closure on a cube. A local internal
    # rotation induces a pure-gauge link and parallel transports every
    # face back to the same constant flux, independent of mesh spacing.
    j=np.array([[0,-1,0],[1,0,0],[0,0,0]])
    base=np.array([.18,-.26,.03,.4])
    dirs=np.eye(4)
    rot=lambda x:la.expm((x@x+.1*x[0])*j)
    raw=np.array([[0,1,2],[1,-2,.3],[-1,.5,.8]])
    h=.07
    r=rot(base)
    residual=np.zeros(3)
    for k in range(3):
        neighbor=rot(base+h*dirs[k])
        residual+=r@neighbor.T@(neighbor@raw[k])-r@raw[k]
    assert la.norm(residual)<2e-14
    # An internal anisotropy in the exponent has nonzero angular momentum
    # acting on the Gaussian; isotropic volume stretches remain allowed.
    bad=flux@np.diag([1.1,1.,.93])
    z=np.asarray(la.sqrtm(bad.T@wedge@bad/(2j)),dtype=complex)
    assert la.norm(j@z-z@j)>.1
    print(f'six-face vacuum: flat, nilpotent and mixed-sign Einstein curvatures pass; '
          f'anti-self-dual insertion costs {defects}; twisted closure error {la.norm(residual):.3g}')


def radiative_face_history():
    """Solve for the compatible link from the face data of a pp-wave coframe."""
    pairs=list(combinations(range(4),2))
    triples=list(combinations(range(4),3))
    point=np.array([.2,-.13,.32,.41])
    def flux(x, source):
        u,v,x1,x2=x
        profile=(1+.3*u)*(x1*x1-x2*x2)+2*np.cos(u)*x1*x2+source*(x1*x1+x2*x2)
        du,dv,ex,ey=np.eye(4)
        e0=(du+dv-profile*du/2)/np.sqrt(2)
        axes=[ex,ey,(dv-du-profile*du/2)/np.sqrt(2)]
        def wedge(a,b):
            return np.array([a[i]*b[j]-a[j]*b[i] for i,j in pairs])
        return np.column_stack([1j*wedge(e0,axes[i])+wedge(axes[(i+1)%3],axes[(i+2)%3])
                                for i in range(3)])
    def derivative(fun,x,axis,step):
        dx=np.eye(4)[axis]*step
        return (fun(x+dx)-fun(x-dx))/(2*step)
    def compatible(x, source):
        fields=dict(zip(pairs,flux(x,source)))
        db=[dict(zip(pairs,derivative(lambda p:flux(p,source),x,i,2e-5))) for i in range(4)]
        exterior=np.array([db[i][j,k]-db[j][i,k]+db[k][i,j] for i,j,k in triples])
        def action(a):
            a=a.reshape(4,3)
            return np.hstack([np.cross(a[i],fields[j,k])-np.cross(a[j],fields[i,k])+np.cross(a[k],fields[i,j])
                              for i,j,k in triples])
        operator=np.column_stack([action(v) for v in np.eye(12)])
        return la.solve(operator,-exterior.ravel()).reshape(4,3)
    def residual(source):
        b=flux(point,source)
        a=compatible(point,source)
        diff=[derivative(lambda x:compatible(x,source),point,i,2e-4) for i in range(4)]
        f=np.array([diff[i][j]-diff[j][i]+np.cross(a[i],a[j]) for i,j in pairs])
        m=la.lstsq(b,f)[0]
        return la.norm(f),la.norm(b@m-f),la.norm(m@m),abs(np.trace(m)),la.norm(m-m.T)
    magnitude,good,nilpotent,trace,asym=residual(0)
    _,bad,_,_,_=residual(.14)
    assert magnitude>1 and max(good,nilpotent,trace,asym)<1e-6 and bad>.1
    print(f'inhomogeneous pp-wave from face transport: |F|={magnitude:.5g}, '
          f'curvature mismatch {good:.3g}, |M^2|={nilpotent:.3g}, sourced control {bad:.3g}')


def main():
    y = np.array([[1.14+.09j,.08-.03j,-.02+.06j],[.08-.03j,.9+.02j,.07+.04j],
                  [-.02+.06j,.07+.04j,1.04-.11j]])
    assert la.norm(y@y.conj().T-y.conj().T@y)>.01
    expected = np.trace(la.sqrtm(y))**2
    errors = []
    for cutoff in (2,4):
        eig, response = measure_cell(y,cutoff,need_gap=True)
        errors.append(abs(response-expected))
        print(f'12 oscillators, occupation <= {cutoff}: E0={eig[0]:.9g}, '
              f'next even energy={eig[1]:.7g}, response={response:.9f}, error={errors[-1]:.3g}')
    assert errors[-1] < errors[0] and errors[-1] < 5e-5
    coherent_return(y)
    singularity_and_reality(y)
    shared_links()
    chirality_exchange()
    link_momentum_echo()
    anisotropic_history()
    three_state_clock()
    spatial_flux_comparator()
    extended_face_vacuum()
    radiative_face_history()


if __name__=='__main__':
    main()
