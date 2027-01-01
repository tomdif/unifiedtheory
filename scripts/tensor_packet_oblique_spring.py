"""Three-dimensional Fourier Hessian of the signed compact rotation observable."""
import numpy as np
from scipy.linalg import null_space
from itertools import combinations
from tensor_packet_rotation_force import EPS, AXES, quat, read
from compact_tensor_constraint_audit import stencil_symbols
from holomorphic_tensor_phase_audit import symbol_functions


def strain(v):
    s = np.diag(v[:3]).astype(complex)
    for val,(i,j,_) in zip(v[3:],AXES):
        s[i,j]=s[j,i]=val/np.sqrt(2)
    return s


def phase_average(q, s, a, mixing=None, plane_weights=(1.,1.,1.)):
    """Four times a^2 times the phase-averaged quadratic coefficient."""
    z = np.exp(1j*q)
    back = 1-1/z
    source = np.einsum('ijk,j,kl->il',EPS,back,s)
    rot = source.T - np.eye(3)*np.trace(source)/2
    value = 0.
    mixing = a**3 if mixing is None else mixing
    for (i,j,k),weight in zip(AXES,plane_weights):
        path = np.stack((rot[i],z[i]*rot[j],-z[j]*rot[i],-rot[j]))
        first = path.sum(axis=0)
        contribution = 2*np.vdot(s[k], first).real
        for u,v in combinations(path,2):
            contribution += np.cross(u.conj(),v)[k].real
        contribution += mixing*(np.vdot(first,first).real/4+(1-a*a)*abs(first[k])**2/2)
        value += weight*contribution
    return value


def compact_average(q,s,a,h,reader=read):
    phases = np.exp(2j*np.pi*np.arange(12)/12)[:,None,None]
    I = np.eye(3)
    def rods(offset):
        e,v = np.linalg.eigh(h*(s*phases*np.exp(1j*q@offset)).real)
        return (v*np.exp(e)[:,None,:]) @ v.transpose(0,2,1)
    def links(offset):
        e = rods(offset)
        diff = np.stack([e-rods(offset-d) for d in I],axis=1)
        source = np.einsum('ijk,xjkl->xil',EPS,diff).reshape(-1,9)
        mass = np.einsum('ijk,abc,xkc->xiajb',EPS,EPS,e).reshape(-1,9,9)
        rot = -np.linalg.solve(mass, source[...,None])[...,0].reshape(-1,3,3)
        return quat(rot,1.)
    zero = np.zeros(3)
    return reader(rods(zero),1.,a,[links(p) for p in (zero,*I)]).mean()


def radiative_eigenvalues(q,a,basis,mixing=None):
    s,t = (strain(col) for col in basis.T)
    def quadratic(u):
        return phase_average(q,u,a,mixing)
    p,c = quadratic(s), quadratic(t)
    cross = (quadratic(s+t)-p-c)/2
    imag = -(quadratic(s+1j*t)-p-c)/2
    return np.linalg.eigvalsh([[p,cross+1j*imag],[cross-1j*imag,c]])


def check_native():
    rng = np.random.default_rng(701)
    for a in (.7,.24):
        q = rng.uniform(-np.pi,np.pi,3)
        s = strain(rng.normal(size=6)+1j*rng.normal(size=6))
        def estimate(h):
            return 4*a*a*compact_average(q,s,a,h)/h**2
        measured = (4*estimate(.0005)-estimate(.001))/3
        target = phase_average(q,s,a)
        np.testing.assert_allclose(measured,target,rtol=2e-7,atol=1e-7)
    print("True levels and analytic Hessian agree on general complex oblique strains.")


def check_constraint_and_stability():
    evaluate = symbol_functions(stencil_symbols()[0])
    rng = np.random.default_rng(138)
    probes = [np.pi*np.array(q) for q in ((0,0,.5),(.5,.5,0),(1,1,0),(1,1,1),
                                            (.5,.5,.5),(.5,-.5,.5),(.6,-.3,.2))]
    probes.extend(rng.uniform(-np.pi,np.pi,(200,3)))
    original, coupled, curvature = [], [], []
    for i,q in enumerate(probes):
        c = evaluate(q)[2]
        basis = null_space(c)
        h = np.sin(q/2)
        ell = 4*(h@h)
        d = np.exp(1j*q/2)
        for col in basis.T:
            s = strain(col)
            t = s/np.outer(d,d)
            np.testing.assert_allclose(t @ h,0.,atol=2e-14)
            np.testing.assert_allclose(np.trace(t),0.,atol=2e-14)
            proj = np.eye(3)-np.outer(h,h)/(h@h)
            expected = ell**2*np.linalg.norm(t @ np.diag(d*d) @ proj)**2
            observed = 4*(phase_average(q,s,1.,1.)-phase_average(q,s,1.,0.))
            np.testing.assert_allclose(observed,expected,atol=5e-13)
            curvature.append(expected/ell**2)
        ratio = radiative_eigenvalues(q,.01,basis)/ell
        improved = radiative_eigenvalues(q,.01,basis,.01**3+ell)/ell
        original.append(ratio[0])
        coupled.append(improved[0])
    for a in (.06,.25,.75,1.):
        for theta in np.linspace(.15,np.pi,9):
            q = np.array([theta,theta,0])
            z = np.exp(1j*theta)
            v = np.array([1,1,-2/z,-np.sqrt(2),0,0])/np.sqrt(8)
            np.testing.assert_allclose(evaluate(q)[2] @ v,0.,atol=5e-15)
            x = 1-np.cos(theta)
            observed = phase_average(q,strain(v),a)/(4*x)
            predicted = 1-2*x+a**3*(5-3*a*a)*x/2
            np.testing.assert_allclose(observed,predicted,atol=2e-14)
    assert min(original)<-2.99 and min(coupled)>0
    print(f"Minimum TT stiffness / lattice Laplacian over {len(probes)} sampled momenta: "
          f"original {min(original):.7f}, dispersive (lambda=1) {min(coupled):.7f}.")
    print(f"Smallest sampled squared curvature / Laplacian squared on the tested basis: {min(curvature):.7f}")


def check_excited_band():
    # Select one real component of the excursion in a translation-invariant
    # detector. Its four-by-four Bloch matrix follows from local positive squares.
    for a in (.17,.35):
        for q in (np.array([.3,-.4,.6]),np.zeros(3),np.array([np.pi,np.pi,0.])):
            div = np.exp(1j*q)-1.
            ell = np.vdot(div,div).real
            block = np.block([[np.ones((1,1)),-div[None,:]],
                              [np.zeros((3,1)),np.eye(3)]])
            matrix = block.conj().T @ np.diag([a**-4]+[1/a]*3) @ block
            susceptibility = np.linalg.solve(matrix,[1.,0.,0.,0.])[0].real
            np.testing.assert_allclose(susceptibility,a**4+a*ell,atol=2e-12)
            # Direct lowest eigenvalue of the perturbed band with a source on
            # the original vertex level. Its second derivative uses all bands.
            def level(eps):
                full = np.zeros((5,5),dtype=complex)
                full[1:,1:] = matrix
                full[0,1] = full[1,0] = eps
                return -np.linalg.eigvalsh(full)[0]/eps**2
            observed = (4*level(.001)-level(.002))/3
            np.testing.assert_allclose(observed,susceptibility,rtol=2e-8,atol=5e-12)
    print("Curvature response verified against the lowest perturbed level of the dispersive pin.")


def check_passive_orbits():
    weights=(.3,-.71,2.2)
    rotation=np.roll(np.eye(3),1,axis=0)
    axial=np.diag([1.,-1.,0.])/np.sqrt(2)
    checker=strain(np.array([1,1,2,-np.sqrt(2),0,0])/np.sqrt(8))
    for direction,shape,ratio in (([0,0,1.32],axial,1.),([np.pi,np.pi,0],checker,-3.)):
        q=np.array(direction)
        s=shape
        total=0.
        for _ in range(3):
            total+=phase_average(q,s,0.,0.,weights)/(4*np.sum(np.sin(q/2)**2))
            q,s=rotation@q,rotation@s@rotation.T
        np.testing.assert_allclose(total,ratio*sum(weights),atol=1e-13)
    print("Signed axial and checkerboard orbit sums agree for unequal plaquette coefficients.")

def check_moving_flat_pin():
    """Follow an actual tagged moving Gaussian ground around a closed rod excursion."""
    from numpy.polynomial.hermite_e import hermegauss
    from scipy.integrate import solve_ivp
    positions, weights = hermegauss(12)
    weights /= np.sqrt(2*np.pi)
    x = np.r_[0.,positions]
    predicted = .6**2*5*np.pi**2/8
    for count in (16,32,64,128):
        a = 1/count
        ground = np.r_[np.sqrt(1-a*a), a*np.sqrt(weights)]
        gap = 1/a
        def rhs(t,state):
            velocity = 2.4*np.pi*np.sin(np.pi*t)**3*np.cos(np.pi*t)
            return -1j*(gap*(state-ground*(ground@state))+velocity*x*state)
        out = solve_ivp(rhs,(0.,1.),ground.astype(complex),method='DOP853',
                        rtol=1e-12,atol=8e-15)
        assert out.success
        amplitude = ground @ out.y[:,-1]
        phase = np.angle(amplitude)/a**3
        print(f"Uniform moving pin, a=1/{count}, calibrated joint phase {phase:.7f}; "
              f"limiting quantum-metric term {predicted:.7f}")
    np.testing.assert_allclose(phase,predicted,rtol=.006)


def check_joint_evolution():
    """Full hard-core vertex/bond registers, including every particle sector."""
    import scipy.sparse as sp
    from scipy.linalg import eigh
    lower = sp.csr_matrix([[0.,1.],[0.,0.]])
    for n in (2,3,4):
        a = 1/n
        sites = 2*n
        ops = [sp.kron(sp.eye(2**j),sp.kron(lower,sp.eye(2**(sites-j-1))),format='csr')
               for j in range(sites)]
        x,y = ops[:n],ops[n:]
        hard = [x[j]-y[j]+y[(j-1)%n] for j in range(n)]
        h0 = a**-4*sum(v.T @ v for v in hard)+a**-1*sum(v.T @ v for v in y)
        source = a*(1+.3*np.cos(2*np.pi*np.arange(n)/n))
        k = sum(1j*g*(v.T-v) for g,v in zip(source,x))
        vacuum = np.eye(2**sites)[0]
        delta = np.eye(n)-np.roll(np.eye(n),-1,axis=1)
        vertex = a**4*source+a*(delta @ (delta.T @ source))
        edge = a*(delta.T @ source)
        correction = 1j*sum(u*(v.T @ vacuum) for u,v in zip(np.r_[vertex,edge],ops))
        np.testing.assert_allclose(h0 @ correction,k @ vacuum,atol=1e-13)
        evals,basis = eigh((h0+k).toarray())
        t = .7
        evolved = basis @ (np.exp(-1j*t*evals)*(basis.conj().T @ vacuum))
        error = np.linalg.norm(evolved-vacuum)
        upper = 2*np.linalg.norm(correction)+t*np.linalg.norm(k @ correction)
        assert error <= upper+1e-13
        print(f"{2**sites}-state driven register: exact joint error {error:.7f}, "
              f"quasimode bound {upper:.7f}")


def check_joint_ground_hessian():
    """Small fully coupled packet/bond system with a fluctuating rotation."""
    from scipy.linalg import eigh
    a,nu=.45,17.
    n=2
    # The original tagged overlap in this finite active representation is
    # 1-a^2+a^2 exp(-i theta), with the orthogonal port retained explicitly.
    b=np.array([[0.,1.],[0.,0.]])
    lower=[np.kron(np.eye(2**j),np.kron(b,np.eye(2**(3-j)))) for j in range(4)]
    x,y=lower[:n],lower[n:]
    hard=[x[j]-y[j]+y[(j-1)%n] for j in range(n)]
    bare=a**-4*sum(v.T @ v for v in hard)+sum(v.T @ v for v in y)/a
    osc=np.diag(np.sqrt(np.arange(1,8)),1)
    pos,vec=eigh((osc+osc.T)/np.sqrt(2))
    eye=np.eye(len(pos))
    unperturbed=np.kron(bare,eye)+np.kron(np.eye(16),nu*osc.T @ osc)
    def hessian(width):
        matrices=[unperturbed.astype(complex),np.zeros_like(unperturbed,complex),
                  np.zeros_like(unperturbed,complex)]
        for j in range(n):
            sign=(-1)**j
            phase=np.exp(-1j*sign*a*width*pos)
            for order in range(3):
                # Differentiate the mean rotation angle at the two vertices
                # with opposite signs, preserving the mode of interest.
                v=(vec*((-1j*sign)**order*phase)) @ vec.T
                off=np.sqrt(1-a*a)*(v-(eye if order==0 else 0))/(2j)
                contact=np.kron(x[j].T,off)
                matrices[order] += (np.kron(x[j] @ x[j].T, a*v.imag)+contact+
                                    contact.conj().T)
        e,states=eigh(matrices[0])
        whole=states[:,0]
        tangent=states[:,1:].conj().T @ (matrices[1] @ whole)
        return np.vdot(whole,matrices[2] @ whole).real-2*np.sum(abs(tangent)**2/(e[1:]-e[0]))
    base=hessian(0.)
    # First derivative acting on the product vacuum creates one vertex
    # excitation with amplitude sqrt(1-a^2)/2 and alternating sign.
    expected=-n*(1-a*a)*(a**4+4*a)/2
    np.testing.assert_allclose(base,expected,atol=2e-12)
    errors=[abs(hessian(w)-base) for w in (.2,.1,.05)]
    print("Exact joint-ground curvature errors on halving the rotation width:",errors)
    np.testing.assert_allclose(np.array(errors[:-1])/errors[1:],4.,rtol=.025)


if __name__=='__main__':
    check_native()
    check_constraint_and_stability()
    check_excited_band()
    check_passive_orbits()
    check_moving_flat_pin()
    check_joint_evolution()
    check_joint_ground_hessian()
