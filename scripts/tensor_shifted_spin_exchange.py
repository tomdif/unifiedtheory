"""Conserved-source exchange of the six spatial tensor oscillators."""
import numpy as np
import sympy as sp
from scipy.linalg import block_diag


def basis():
    unit = np.eye(3)
    diagonal = [np.outer(row,row) for row in unit]
    off = [(np.outer(unit[i],unit[j])+np.outer(unit[j],unit[i]))/np.sqrt(2)
           for i,j in ((0,1),(1,2),(2,0))]
    return np.array(diagonal+off)


FRAMES = basis()


def finite_kernel(k, w, source, gains, strength):
    """Twice the stationary H−P Qdot response at unit source gain."""
    rho, j, stress = source
    d,c,e,h = gains
    ksq = k@k
    n = k/np.sqrt(ksq)
    screen = np.eye(3)-np.outer(n,n)
    q = c*rho*screen/(2*ksq)
    p = -1j*(d*(np.outer(j,n)+np.outer(n,j)-(j@n)*np.outer(n,n))/np.sqrt(ksq)
             +e*w*rho*screen/(2*ksq))
    section = np.einsum("mij,aij->ma",np.array([q,p]),FRAMES).ravel()
    drive = np.r_[np.einsum("aij,ij->a",FRAMES,stress+h*rho*np.eye(3)),np.zeros(6)]
    div = 1j*np.einsum("aij,j->ia",FRAMES,k)
    curvature = ksq*np.einsum("aij,ij->a",FRAMES,screen)
    rows = np.vstack((2*div,curvature))
    eye = np.eye(6)
    base = np.block([[ksq*eye,-1j*w*eye],[1j*w*eye,eye]])
    linear = base@section+drive
    contact = (np.vdot(section,base@section)+2*np.vdot(drive,section).real).real
    # Split exactly along the SVD to keep the slow modes accurate at large stiffness.
    _, singular, vh = np.linalg.svd(rows,full_matrices=True)
    modes = block_diag(vh,vh)
    inverse_jets = []
    forces = modes@linear
    for index, mu in enumerate(np.r_[singular**2,0,0]):
        stiffness = 0 if mu==0 else strength*mu
        block = np.array([[ksq+stiffness,-1j*w],[1j*w,1+stiffness]])
        if np.isinf(stiffness):
            inverse_jets.append(0.)
        else:
            v = forces[[index,index+6]]
            inverse_jets.append(np.vdot(v,np.linalg.solve(block,v)).real)
    return contact-sum(inverse_jets)


def einstein(k, w, source):
    rho, j, stress = source
    return -(rho*rho-2*j@j+np.sum(stress**2)-.5*(np.trace(stress)-rho)**2)/(k@k-w*w)


def conserved(k, w, rng):
    n = k/np.linalg.norm(k)
    screen = np.eye(3)-np.outer(n,n)
    rho = rng.normal()
    jt = screen@rng.normal(size=3)
    v = w/np.linalg.norm(k)
    t = rng.normal(size=(3,3))
    stress = screen@(t+t.T)@screen/2+v*(np.outer(n,jt)+np.outer(jt,n))+v*v*rho*np.outer(n,n)
    return rho,jt+v*rho*n,stress


def regularity_identity():
    d,c,e,h = sp.symbols("d c e h",real=True)
    longitudinal = d*d-c+e*e/2-e*c
    density = c*c/2+2*c*h
    assert sp.factor((sp.Rational(1,2)+longitudinal-2*d*d).subs({d*d:1,c:-1})) == (e+1)**2/2
    assert sp.solve((sp.Rational(1,2)+density).subs(c,-1),h)==[sp.Rational(1,2)]
    # Analyticity of k²(nᵀSn)² fails already for S=diag(1,0,0).
    # Axes and reflection would force its quadratic Taylor term to k_x².
    # Eliminate the unknown symmetric even quadratic by polynomial coefficient matching.
    x,y,bx,by=sp.symbols("x y bx by")
    equations=sp.Poly(x**4-(x*x+y*y)*(bx*x*x+by*y*y),x,y).coeffs()
    assert sp.solve(equations,(bx,by))==[]


if __name__ == "__main__":
    regularity_identity()
    rng=np.random.default_rng(1729)
    gains=(1.,-1.,-1.,.5)
    error, wrong=0.,0.
    for i in range(80):
        k=rng.normal(size=3)
        k=k/np.linalg.norm(k)*rng.uniform(.3,2.)
        w=(0.,.43,-.71,1.6)[i%4]*np.linalg.norm(k)
        source=conserved(k,w,rng)
        target=einstein(k,w,source)
        measured=finite_kernel(k,w,source,gains,np.inf)
        np.testing.assert_allclose(measured,target,rtol=5e-12,atol=5e-12)
        error=max(error,abs(measured-target)/(1+abs(target)))
        wrong=max(wrong,abs(finite_kernel(k,w,source,(1.,-1.,0.,.5),np.inf)-target))
    k=np.array([.17,-.31,.26])
    w=.53*np.linalg.norm(k)
    source=conserved(k,w,rng)
    target=einstein(k,w,source)
    errors=[abs(finite_kernel(k,w,source,gains,s)-target) for s in (1e2,1e4,1e6)]
    assert .008<errors[2]/errors[1]<.012
    assert wrong>.1
    wave=np.array([0.,0.,.23])
    pressure=(0.,np.zeros(3),np.diag([.5,.5,0.]))
    for stiffness in (0.,3.,100.,10000.):
        out=finite_kernel(wave,0.,pressure,gains,stiffness)
        norm=wave@wave
        np.testing.assert_allclose(out,-1/(2*(norm+2*stiffness*norm**2)),rtol=1e-10)
    print(f"80 conserved sources, largest normalized Einstein-kernel error {error:.3g}")
    print(f"Removing the momentum shift of the scalar row gives error up to {wrong:.6g}")
    print("Normal-oscillator corrections at strengths 10²,10⁴,10⁶:",*[f"{v:.6g}" for v in errors])
    print("Exact angular obstruction, double root, and pure-pressure finite-cutoff pole checked.")
