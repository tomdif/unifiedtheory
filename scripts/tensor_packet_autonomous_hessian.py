"""Spin-controlled passive port evolution and its radiative covariance."""
import numpy as np
import scipy.linalg as la

from tensor_packet_oblique_spring import phase_average, strain
from tensor_packet_shared_cartan_spring import force_matrix, source


def symmetric_spin(capacity, flavors):
    from itertools import product
    words = [n for n in product(range(capacity+1),repeat=flavors) if sum(n)<=capacity]
    lower = np.zeros((flavors,len(words),len(words)))
    for col,n in enumerate(words):
        for j in range(flavors):
            if n[j]:
                m = list(n)
                m[j] -= 1
                lower[j,words.index(tuple(m)),col] = np.sqrt(n[j]*(capacity+1-sum(n))/capacity)
    return (lower+lower.transpose(0,2,1))/np.sqrt(2), (lower-lower.transpose(0,2,1))/(1j*np.sqrt(2))


def projected_evolution(h, vac, duration, target):
    levels, u = la.eigh(h)
    out = (u*np.exp(-1j*duration*levels))@(u.conj().T@vac)
    projected = vac.conj().T@out
    return la.norm(projected-target,2),la.norm(out-vac@projected,2)


def cartan_ground_motion():
    # Exact flat-pair force matrices and one physical backward strain.
    mat = force_matrix(np.eye(3))
    for u in (-.2,.43):
        s = 1-np.exp(u)
        t = np.exp(-u)-1
        force = np.zeros((3,3))
        force[0,1],force[1,0] = t,s
        actual = -la.solve(mat,force.ravel()).reshape(3,3)
        target = np.zeros((3,3))
        target[0,1],target[1,0] = s,t
        np.testing.assert_allclose(actual,target)
    q,p = (v[0] for v in symmetric_spin(3,1))
    dx,ds = 5,len(q)
    w = np.sqrt(2)
    osc = np.diag(np.sqrt(np.arange(1,dx)),1)
    x = (osc+osc.T)/np.sqrt(2*w)
    num = np.diag(np.arange(dx))
    eye = np.eye(dx)
    xx = (np.kron(x,eye),np.kron(eye,x))
    h0 = w*(np.kron(num,eye)+np.kron(eye,num))
    vac = np.kron(np.eye(ds),np.eye(dx*dx)[:,[0]])
    slow_t = .73
    ideal = la.expm(-1j*slow_t*(q@q+p@p)/2)
    errors,leaks = [],[]
    for eta in (.22,.11,.055,.0275):
        controls = (np.eye(ds)-la.expm(eta*q),la.expm(-eta*q)-np.eye(ds))
        slow = eta**2*(p@p)/2 + sum(b@b for b in controls)/2
        full = np.kron(np.eye(ds),h0)+np.kron(slow,np.eye(dx*dx))
        for b,y in zip(controls,xx):
            full -= np.kron(b,y)
        err,leak = projected_evolution(full,vac,slow_t/eta**2,ideal)
        errors.append(err)
        leaks.append(leak)
    assert errors[-1]<.002 and leaks[-1]<.055
    print("Shared Cartan coframe, projected/orthogonal evolution errors:",
          [(round(x,6),round(y,6)) for x,y in zip(errors,leaks)])


def controlled_path_motion():
    from tensor_lorentz_packet_transport import PAULI
    q,p = symmetric_spin(2,2)
    ds = len(q[0])
    assert la.norm(q[0]@q[1]-q[1]@q[0],2)>.4
    # A Bell ket on the transported and reference spinors vectorizes the
    # operator-valued path exactly, including noncommuting slow coefficients.
    bell = np.kron(np.eye(ds),np.eye(2).reshape(4,1)/np.sqrt(2))
    eye = np.eye(ds)
    paulis = (PAULI[0],PAULI[1],PAULI[2])
    left = [np.kron(q[0],paulis[0]),np.kron(.4*q[1],paulis[1])]
    right = [np.kron(.3*q[1],paulis[0]),np.kron(-.5*q[0],paulis[2])]
    linear = (q[0]-.3*q[1],.4*q[1],.5*q[0])
    inertia = sum(pi@pi for pi in p)/2
    gap,w,t = 4.,.22,.81
    spring = gap*w*sum(x@x for x in linear)/8
    ideal = la.expm(-1j*t*(inertia+spring))
    vac = np.vstack([np.sqrt(1-w)*eye,np.sqrt(w)*bell])
    slow = la.block_diag(inertia,np.kron(inertia,np.eye(4)))
    errors,leaks = [],[]
    for eta in (.3,.15,.075,.0375):
        def tagged(route):
            path = la.expm(-.5j*eta*route[0])@la.expm(-.5j*eta*route[1])
            return np.vstack([np.sqrt(1-w)*eye,np.sqrt(w)*np.kron(path,np.eye(2))@bell])
        a,b = tagged(left),tagged(right)
        np.testing.assert_allclose(a.conj().T@a,eye,atol=1e-14)
        np.testing.assert_allclose(b.conj().T@b,eye,atol=1e-14)
        full = gap*(2*np.eye(5*ds)-a@a.conj().T-b@b.conj().T)+eta**2*slow
        err,leak = projected_evolution(full,vac,t/eta**2,ideal)
        errors.append(err)
        leaks.append(leak)
    assert errors[-1]<.003 and leaks[-1]<.02
    print("Five-state shared paths, projected/orthogonal evolution errors:",
          [(round(x,6),round(y,6)) for x,y in zip(errors,leaks)])


def residue_check():
    # A complex gapped ground susceptibility whose imaginary part matters.
    q,_ = symmetric_spin(2,2)
    ds = len(q[0])
    from tensor_lorentz_packet_transport import PAULI
    square = q[0]@q[0]+q[1]@q[1]
    extra = -1j*(q[0]@q[1]-q[1]@q[0])
    vac = np.kron(np.eye(ds),np.array([[1.],[0.]]))
    t = .73
    eps = .015
    h = np.kron(np.eye(ds),np.diag([0.,1.]))
    h = h+eps*sum(np.kron(v,s) for v,s in zip(q,PAULI[:2]))
    h += 2*eps**2*np.kron(square,np.eye(2))
    err, _ = projected_evolution(h,vac,t/eps**2,la.expm(-1j*t*(square+extra)))
    uncorrected, _ = projected_evolution(h,vac,t/eps**2,la.expm(-1j*t*square))
    assert err<.005 and uncorrected>.15
    print(f"Ordering contact: full effective error {err:.6g}, scalar-Hessian-only {uncorrected:.6g}")


def physical_basis(q):
    d = 2*np.sin(q/2)
    x,y = la.null_space(d[None,:]).T
    phase = np.exp(.5j*(q[:,None]+q[None,:]))
    fields = [(np.outer(x,x)-np.outer(y,y))/np.sqrt(2),
              (np.outer(x,y)+np.outer(y,x))/np.sqrt(2)]
    return [phase*s for s in fields]


def covariance():
    modes = ((1,0,0),(2,1,-1),(0,2,3))
    t,gain = .33,4.
    for length in (64,256,1024,4096):
        a = 1/length
        maxerr = 0
        for m in modes:
            k = 2*np.pi*np.array(m)
            q = a*k
            ell = 4*np.sum(np.sin(q/2)**2)
            s,u = physical_basis(q)
            def energy(v):
                return phase_average(q,v,a,-a**3)+gain*ell*la.norm(source(q,v))**2/2
            s0,s1 = energy(s),energy(u)
            cross = (energy(s+u)-s0-s1)/2-1j*(energy(s+1j*u)-s0-s1)/2
            h = np.array([[s0,cross],[cross.conjugate(),s1]])
            eig,vec = la.eigh(h)
            freq = np.sqrt(eig+a**4)/a
            corr = (vec*(np.exp(-1j*t*freq)/(2*freq)))@vec.conj().T
            reference = np.exp(-1j*t*la.norm(k))*np.eye(2)/(2*la.norm(k))
            maxerr = max(maxerr,la.norm(corr-reference,2))
        print(f"L={length} three physical Fourier covariances max error {maxerr:.8g}")
    assert maxerr<1e-5


def nonlinear_local_readout():
    """Two nearby probes of the native free TT field, with frozen normal vacuum."""
    from scipy.special import roots_hermitenorm
    nodes, weights = roots_hermitenorm(64)
    weights /= np.sqrt(2*np.pi)
    for n in (8, 16, 32):
        grid = 2*np.pi*np.fft.fftfreq(n)
        q = np.stack(np.meshgrid(grid, grid, grid, indexing='ij'), axis=-1)
        d = 2*np.sin(q/2)
        ell = np.sum(d*d, axis=-1)
        safe = np.where(ell > 0, ell, 1.)
        proj = np.eye(3) - d[..., :, None]*d[..., None, :]/safe[..., None, None]
        # Both sites read (Q_yy-Q_zz)/sqrt(2); they are separated along y.
        diagonal = (np.exp(-1j*q)*[0., 1., -1.])/np.sqrt(2)
        block = (proj*diagonal[..., None, :]) @ proj
        block -= np.trace(block, axis1=-2, axis2=-1)[..., None, None]*proj/2
        tt = np.sum(abs(block)**2, axis=(-2, -1))
        frequency = np.sqrt(ell+n**-4)
        coordinate_variance = tt/(2*frequency)+(1-tt)/2
        coordinate_variance[0, 0, 0] = n**2/2
        variance = coordinate_variance.mean()
        cross = np.mean(coordinate_variance*np.cos(q[..., 1]))
        # At axial momentum the probe is exactly one of the two polarizations.
        # The conditional expectation of its one-particle wavefunction is
        # proportional to the normalized sum Z of the two site readings.
        best = 2/(n*n*(variance+cross))
        for observable in (nodes, np.sin(1.8*nodes), nodes**2-1):
            observable = observable - weights @ observable
            fraction = (weights @ (nodes*observable))**2 / (weights @ observable**2)
            assert 0 <= fraction <= 1+2e-14
        sine_fraction = (1.8*np.exp(-1.8**2/2))**2 / ((1-np.exp(-2*1.8**2))/2)
        quadrature = (weights @ (nodes*np.sin(1.8*nodes)))**2 / (weights @ np.sin(1.8*nodes)**2)
        np.testing.assert_allclose(quadrature, sine_fraction, atol=2e-14)
        print(f"L={n} best unit-variance two-site residue {best:.7f}, "
              f"sin readout {best*sine_fraction:.7f}, L^2 times optimum {n*n*best:.5f}")


if __name__=="__main__":
    cartan_ground_motion()
    controlled_path_motion()
    residue_check()
    covariance()
    nonlinear_local_readout()
