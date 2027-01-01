"""A passive curvature spring from two cells fitting one connection oscillator."""
import numpy as np
from scipy.linalg import eigh, null_space, solve
from compact_tensor_constraint_audit import stencil_symbols
from holomorphic_tensor_phase_audit import symbol_functions
from tensor_packet_oblique_spring import strain, phase_average
from tensor_packet_band_rotation_bias import force_matrix
from tensor_packet_rotation_force import EPS


def pair_energy(e0,e1,b0,b1):
    """Exact fast ground after cancelling the oscillator zero-point energy."""
    ma,mb=force_matrix(e0),force_matrix(e1)
    a,b=ma.T @ ma,mb.T @ mb
    center=solve(a+b,a@b0+b@b1,assume_a='pos')
    diff=b0-b1
    h=np.linalg.inv(np.linalg.inv(a)+np.linalg.inv(b))
    observed=(np.linalg.norm(ma @ (center-b0))**2+np.linalg.norm(mb @ (center-b1))**2)/2
    np.testing.assert_allclose(observed,diff @ h @ diff/2,rtol=2e-13,atol=2e-15)
    return observed


def real_cartan_network(n,wavevector,s,amplitude):
    # Evaluate the nonlinear coframe and the nine-component force at every cell.
    q=2*np.pi*np.array(wavevector)/n
    coords=np.moveaxis(np.indices((n,n,n)),0,-1)
    generator=amplitude*(np.exp(1j*(coords@q))[...,None,None]*s).real
    vals,vec=np.linalg.eigh(generator)
    e=(vec*np.exp(vals)[...,None,:])@vec.swapaxes(-1,-2)
    diff=np.stack([e-np.roll(e,1,axis=j) for j in range(3)],axis=-3)
    jvec=np.einsum('ijk,...jkl->...il',EPS,diff).reshape(n,n,n,9)
    mass=np.einsum('ijk,abc,...kc->...iajb',EPS,EPS,e).reshape(n,n,n,9,9)
    gram=mass.swapaxes(-1,-2)@mass
    b0=-np.linalg.solve(mass,jvec[...,None])[...,0]
    value=0.
    for j in range(3):
        b1=np.roll(b0,-1,axis=j)
        gram1=np.roll(gram,-1,axis=j)
        rhs=(gram@b0[...,None]+gram1@b1[...,None])
        center=np.linalg.solve(gram+gram1,rhs)[...,0]
        lft=mass@(center-b0)[...,None]
        rgt=np.roll(mass,-1,axis=j)@(center-b1)[...,None]
        value += np.mean(np.sum(lft*lft+rgt*rgt,axis=(-1,-2)))/2
    return value


def source(q,s):
    return np.einsum('ijk,j,kl->il', EPS,1-np.exp(-1j*q),s)


def check_oblique():
    evaluate=symbol_functions(stencil_symbols()[0])
    for n,k in ((9,(2,2,0)),(8,(1,2,-1)),(7,(2,-1,0))):
        q=2*np.pi*np.array(k)/n
        basis=null_space(evaluate(q)[2])
        s=strain((basis[:,0]+1j*basis[:,1])/np.sqrt(2))
        ell=4*np.sum(np.sin(q/2)**2)
        prediction=ell*np.linalg.norm(source(q,s))**2/2
        def probe(h):
            return 2*(real_cartan_network(n,k,s,h)+real_cartan_network(n,k,s,-h))/h**2
        got=(4*probe(.003)-probe(.006))/3
        np.testing.assert_allclose(got,prediction,atol=5e-8,rtol=2e-9)
        print(f"Three-dimensional least-squares ground n={n}, k={k}: "
              f"measured {got:.9f}, exact {prediction:.9f}")
    q=np.array([np.pi,np.pi,0])
    s=strain(np.array([1,1,2,-np.sqrt(2),0,0])/np.sqrt(8))
    ell=8.
    for a in (.05,.2):
        bare=phase_average(q,s,a,-a**3)/ell
        shared=np.linalg.norm(source(q,s))**2/2
        np.testing.assert_allclose(bare,-3-a**3*(5-3*a*a),atol=1e-12)
        np.testing.assert_allclose(shared,4.)
        print(f"Checkerboard ordinary ground at a={a}: pre-existing response {bare:.6f}, "
              f"with common bond at unit gain {bare+shared:.6f}")


def check_quantum_ground():
    # Independent oscillator diagonalizations on unequal, noncommuting coframes.
    rng=np.random.default_rng(108)
    e0=np.eye(3)+.12*rng.normal(size=(3,3))
    e1=np.eye(3)+.09*rng.normal(size=(3,3))
    b0,b1=rng.normal(size=(2,9))*.17
    a=force_matrix(e0); b=force_matrix(e1)
    gram=a.T@a+b.T@b
    ev,u=eigh(gram)
    force=u.T @ (a.T@a@b0+b.T@b@b1)
    raw=(np.linalg.norm(a@b0)**2+np.linalg.norm(b@b1)**2)/2
    target=pair_energy(e0,e1,b0,b1)
    lower=np.diag(np.sqrt(np.arange(1,37)),1)
    x=(lower+lower.T)/np.sqrt(2)
    p=(lower-lower.T)/(1j*np.sqrt(2))
    total=raw
    for d,j in zip(ev,force):
        h=(p@p+d*(x@x))/2-j*x
        # Compress completed squares; the extra level avoids a top-state artefact.
        total += eigh(h[:-1,:-1],eigvals_only=True,subset_by_index=[0,0])[0]-np.sqrt(d)/2
    np.testing.assert_allclose(total,target,atol=3e-12)
    print(f"Ground energy from nine actual oscillator spectra {total:.10f}; "
          f"weighted mismatch {target:.10f}")


if __name__=='__main__':
    check_quantum_ground()
    check_oblique()
