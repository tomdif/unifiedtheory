"""Nonconstant face lapse: off-shell classical bracket and overlapping quantum bands."""
import numpy as np
import scipy.linalg as la


def derivative(f, axis):
    n = f.shape[axis]
    return (np.roll(f,-1,axis)-np.roll(f,1,axis))*n/(4*np.pi)


def gradient(f):
    return np.stack([derivative(f,i) for i in range(3)],axis=-1)


def trans(m):
    return m.swapaxes(-2,-1)


def spatial_fields(b):
    v = np.sqrt(np.linalg.det(b))
    e = v[...,None,None]*trans(np.linalg.inv(b))
    curl = np.stack([derivative(e[...,(i+2)%3,:],(i+1)%3)-
                     derivative(e[...,(i+1)%3,:],(i+2)%3) for i in range(3)],axis=-2)
    # Z_ad in orthonormal coframe, and vV^i=−(b/v)_a^i div(b)^a.
    z = trans(curl)@e/v[...,None,None]
    z = trans(z)
    sym,skew = (z+trans(z))/2,(z-trans(z))/2
    tr = np.trace(z,axis1=-2,axis2=-1)
    tt = sym-tr[...,None,None]*np.eye(3)/3
    torsion = np.sum(tt*tt-skew*skew,axis=(-1,-2))-tr*tr/6
    div = sum(derivative(b[...,i,:],i) for i in range(3))
    current = -np.einsum('...ia,...a->...i',b/v[...,None,None],div)
    return v*torsion/2,current


def bracket_test(n):
    axis = np.arange(n)*2*np.pi/n
    x,y,z = np.meshgrid(axis,axis,axis,indexing="ij")
    b = np.empty((n,n,n,3,3))
    j = np.empty_like(b)
    for i in range(3):
        for a in range(3):
            b[...,i,a] = ((i==a)+.045*np.cos(x+(i+1)*.6)*np.sin(y+.5*a)
                          +.055*np.sin(z+a*.8)*np.cos(y+.4*i))
            j[...,i,a] = .4*np.sin(x+.5*(i+a))+.3*np.cos(z+i*a)-.15*np.sin(y)
    n1,m1 = 1.2+.35*np.sin(x)+.20*np.cos(z+y), 1.6+.50*np.cos(x)+.10*np.sin(y-z)
    v = np.sqrt(np.linalg.det(b))
    e = v[...,None,None]*trans(np.linalg.inv(b))
    qinv = np.linalg.inv(e@trans(e))
    u = b/v[...,None,None]
    pi = v[...,None,None]*trans(np.linalg.inv(b))@j
    tr = np.trace(j,axis1=-2,axis2=-1)
    yy = j - tr[...,None,None]*np.eye(3)
    by = b@yy
    eps = 1e-23
    gn,gm = gradient(n1),gradient(m1)
    wi = n1[...,None]*gm-m1[...,None]*gn
    shift = np.einsum('...ij,...j->...i',qinv,wi)
    lie = sum(shift[...,i,None,None]*derivative(b,i) for i in range(3))
    for i in range(3):
        di = derivative(shift,i)
        lie -= di[..., :,None]*b[...,None,i,:]
        lie += di[...,i,None,None]*b
    momentum = np.mean(np.sum(pi*lie,axis=(-1,-2)))
    dbdiv = sum(derivative(b[...,i,:],i) for i in range(3))
    bydiv = sum(derivative(by[...,i,:],i) for i in range(3))
    trace_y = np.trace(yy,axis1=-2,axis2=-1)
    current_loss = np.einsum('...ia,...a->...i',u@yy-u*trace_y[...,None,None]/2,dbdiv)
    current_loss += np.einsum('...ia,...a->...i',u,bydiv)
    defect = np.mean(np.sum(wi*current_loss,axis=-1))
    pot_m,j_m = spatial_fields(b+1j*eps*m1[...,None,None]*by)
    pot_n,j_n = spatial_fields(b+1j*eps*n1[...,None,None]*by)
    tests = []
    for eta in (0.,.4,1.):
        observed = np.mean(np.imag(n1*pot_m-m1*pot_n+
                                   eta*np.sum(gn*j_m-gm*j_n,axis=-1)))/eps
        target = momentum+(eta-1)*defect
        tests.append((observed,target))
    return np.asarray(tests),momentum,defect


def quantum_test():
    x = np.array([[0.,1.],[1.,0.]])
    z = np.diag([1.,-1.])
    i = np.eye(2)
    es = [np.eye(2)[:,k:k+1] for k in range(2)]
    e = [[es[j]@es[k].T for k in range(2)] for j in range(2)]
    gap = 7.
    def put(slow,local,site):
        return np.kron(slow,np.kron(local,i) if site==0 else np.kron(i,local))
    def block(control,site):
        shape = gap*i-control@control
        return put(shape,e[1][1],site)+np.sqrt(gap)*put(control,x,site)
    def rotation(control,site):
        vals,vec = la.eigh(control)
        angles = np.arctan(vals/np.sqrt(gap))
        c,s = [(vec*fn(angles))@vec.T for fn in [np.cos,np.sin]]
        return put(c,i,site)+put(s,e[0][1]-e[1][0],site)
    def comm(a,b):
        return a@b-b@a
    blank = np.kron(np.eye(2),np.kron(es[0],es[0]))
    pauli_registers = [block(op,k) for k,op in enumerate([x,z])]
    c2,s2 = gap/(gap+1),1/(gap+1)
    k = (1+np.sqrt(1-16*c2**2*s2**2))/2
    for n,m in [(1.,1.),(.2,1.7),(1.4,.6)]:
        energy = la.eigvalsh(n*pauli_registers[0]+m*pauli_registers[1])[0]
        true = -n-m+(gap+1)*(n+m-np.sqrt((n+m)**2-4*n*m*(1-k)))/2
        np.testing.assert_allclose(energy,true,atol=3e-14)
        print(f"Lapses {n}, {m}: undressed ground excess {energy+n+m:.8f}")
    controls = [i+x,i+z]
    roots = [block(op,k) for k,op in enumerate(controls)]
    us = [rotation(op,k) for k,op in enumerate(controls)]
    full = us[0]@us[1]
    w = full@blank
    dressed = [full@u.T@h@u@full.T for u,h in zip(us,roots)]
    target = [-op@op for op in controls]
    # Recover the Hermitian current from the difference of two actual graph bands.
    coframe = np.array([[.2,.4],[.4,-.1]])
    step = .37
    current = (controls[0]@coframe+coframe@controls[0])/2
    def aligned_shift(offset):
        shifted = controls[0]+offset*coframe
        gate = rotation(shifted,0)
        return gate.T@block(shifted,0)@gate
    gradient_readout = -full@(aligned_shift(step)-aligned_shift(-step))@full.T/(4*step)
    current_error = la.norm(gradient_readout@w-w@current)
    assert current_error < 2e-14
    print(f"Polarized register current error {current_error:.2e}")
    def profiles(n,m):
        return (n*dressed[0]+m*dressed[1]+(n-m)*gradient_readout,
                n*target[0]+m*target[1]+(n-m)*current)
    hn,tn = profiles(.5,1.)
    hm,tm = profiles(1.5,.8)
    err = la.norm(comm(hn,hm)@w-w@comm(tn,tm))
    assert err < 3e-13
    assert la.norm(blank.T@comm(*roots)@blank) < 1e-14
    assert la.norm(comm(*target)) > 1
    print(f"Dressed full commutator error {err:.2e}; target norm {la.norm(comm(tn,tm)):.6f}")
    # In the original square-completed detector a moving lapse rotates the ground.
    grad = np.array([1.2,-.7,.3])
    volume = 1.3
    def ground(parameter):
        # Test at a point where f=0 with arbitrary grad f, N=1+parameter*f.
        vector = np.r_[np.sqrt(gap),parameter*np.sqrt(volume)*grad/2]
        return vector/la.norm(vector)
    eps = 1e-5
    tangent = (ground(eps)-ground(-eps))/(2*eps)
    quantum_metric = tangent@tangent-(tangent@ground(0))**2
    np.testing.assert_allclose(quantum_metric,volume*(grad@grad)/(4*gap),rtol=1e-9)
    print(f"Flat lapse-direction ground-state metric {quantum_metric:.9f}")


if __name__ == "__main__":
    quantum_test()
    convergence = []
    for n in (12,24,48):
        pairs,momentum,defect = bracket_test(n)
        errs = abs(pairs[:,0]-pairs[:,1])
        convergence.append(errs)
        print(f"Mesh {n}, shift {momentum:+.7f}, defect {defect:+.7f}, "
              f"bracket errors {errs}")
    assert np.all(convergence[2] < .35*convergence[1])
    assert np.all(convergence[1] < .45*convergence[0])
