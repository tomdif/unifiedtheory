"""Real scalar–graviton scattering tests the intrinsic angular momentum of a spin cell."""
import numpy as np


def tensor_polarization(q, p, helicity, a=0.):
    """Incoming and outgoing spin tensors in the native (unshifted) flavor basis."""
    tensors=[]
    for direction in (-1,1):
        physical=np.array([direction*q/2,0.,p])
        staggered=2*np.sin(a*physical/2)/a if a else physical
        sine, _, cosine=staggered/np.linalg.norm(staggered)
        e=np.array([cosine,1j*helicity,-sine])/np.sqrt(2)
        tensor=np.outer(e,e)
        assert np.linalg.norm(tensor@staggered)<1e-12
        assert abs(np.trace(tensor))<1e-12
        phases=np.exp(.5j*a*(physical[:,None]+physical[None,:]))
        tensors.append(tensor*phases)
    return tensors


def spin_current(q,p,helicity,a=0.):
    incoming,outgoing=tensor_polarization(q,p,helicity,a)
    jz=np.array([[0,-1j,0],[1j,0,0],[0,0,0]])
    spin=np.vdot(outgoing,jz@incoming+incoming@jz.T)
    derivative=np.sin(a*q)/a if a else q
    return .5j*derivative*spin


def four_spin_transition(q,p,helicity):
    theta=np.arctan2(q/2,p)
    def spinor(angle):
        c,s=np.cos(angle/2),np.sin(angle/2)
        v=np.array([c,s]) if helicity==1 else np.array([-s,c])
        return np.kron(np.kron(v,v),np.kron(v,v))
    szvals=np.array([2-bin(i).count("1") for i in range(16)])
    return np.vdot(spinor(theta),szvals*spinor(-theta))


def compton(q,p,u,m,helicity):
    """Gauge-invariant Einstein tree, Gonzo–Ilderton (4.3), omitting 16πG."""
    omega=np.hypot(p,q/2)
    energy=np.sqrt(m*m+u*u+q*q/4)
    k1=np.array([omega,-q/2,0.,p])
    k2=np.array([omega, q/2,0.,p])
    p1=np.array([energy,q/2,u,0.])
    p2=np.array([energy,-q/2,u,0.])
    c,s=p/omega,q/(2*omega)
    e1=np.array([0.,c,1j*helicity,s])/np.sqrt(2)
    e2c=np.array([0.,c,-1j*helicity,-s])/np.sqrt(2)
    def dot(a,b):
        return a[0]*b[0]-a[1:]@b[1:]
    pk1,pk2=dot(p1,k1),dot(p1,k2)
    amp=(dot(e1,p1)*dot(e2c,p2)/pk1-dot(e1,p2)*dot(e2c,p1)/pk2-dot(e2c,e1))
    return pk1*pk2/(q*q/2)*amp**2


def run():
    p,u,m=1.4,.63,1.1
    for helicity in (-1,1):
        for q in (.03,.7,1.9):
            analytic=helicity*(p/np.hypot(p,q/2))**3
            np.testing.assert_allclose(spin_current(q,p,helicity),1j*q*analytic,atol=1e-14)
            np.testing.assert_allclose(four_spin_transition(q,p,helicity),2*analytic,atol=1e-14)
    limit=-2*u/(p*np.hypot(m,u))
    err=[]
    for q in (.2,.1,.05,.025,.0125):
        plus=compton(q,p,u,m,1)
        minus=compton(q,p,-u,m,1)
        ratio=(plus-minus)/(plus+minus)
        predicted=2*u*spin_current(q,p,1)/(-np.hypot(p,q/2)*np.sqrt(m*m+u*u+q*q/4))
        print(f"q={q:.4f}, odd/even divided by iq: Einstein {ratio.imag/q:.9f}, "
              f"spin-current pole {predicted.imag/q:.9f}")
        err.append(abs(ratio.imag/q-limit))
        assert abs(ratio.real)<1e-12
        reverse=compton(q,p,u,m,-1)
        np.testing.assert_allclose(reverse,minus,rtol=1e-12)
    assert all(3.9<a/b<4.1 for a,b in zip(err,err[1:]))
    q=.37
    ideal=spin_current(q,p,1)
    diffs=[abs(spin_current(q,p,1,a)-ideal) for a in (.4,.2,.1,.05)]
    print("Native staggered local spin-current errors:",*[f"{v:.6g}" for v in diffs])
    assert all(b<a for a,b in zip(diffs,diffs[1:]))
    assert diffs[-1]<.02*abs(ideal)
    print(f"Four-spin generator and polarization matrices agree. Limiting ratio {limit:.9f}.")


if __name__=="__main__":
    run()
