"""Cubic and resonant quartic fixed-mode vertices from the six exact packet levels."""

from itertools import permutations, product

import numpy as np

from tensor_lorentz_three_clock import Ports, axial, coefficients, connection, fast_levels, group, inv, transpose


def polarized_derivative(energy, legs, step):
    order = len(legs)
    return sum(np.prod(signs)*energy(step*sum(s*v for s,v in zip(signs,legs)))
               for signs in product((-1.,1.),repeat=order))/(2*step)**order


def phase_resolved_vertex(energy, legs, step, samples):
    # The highest common phase harmonic selects one complex insertion on each
    # external leg, even when opposite momenta coincide between the two species.
    order=len(legs)
    result=0j
    for j in range(samples):
        theta=j*np.pi/samples
        real_legs=(np.exp(1j*theta)*legs).real
        result+=np.exp(-1j*order*theta)*polarized_derivative(energy,real_legs,step)
    return 2**order*result/samples


def read(q, p, cells):
    lapse=np.ones(q.shape[:3])
    return -Ports(q,p,cells).energies(lapse,np.zeros((*lapse.shape,3)))


def triad(crosses, points=9):
    momenta=np.array([[1.,0,0],[0,1.,0],[-1.,-1.,0]])
    lengths=np.linalg.norm(momenta,axis=1)
    z=np.array([0.,0.,1.])
    polarizations=[]
    for k,omega,cross in zip(momenta,lengths,crosses):
        t=np.cross(z,k/omega)
        E=np.outer(t,z)+np.outer(z,t) if cross else np.outer(t,t)-np.outer(z,z)
        polarizations.append(E/np.sqrt(2))
    q=np.sqrt(2/lengths)[:,None,None]*polarizations
    p=1j*np.sqrt(lengths/8)[:,None,None]*polarizations
    grid=np.arange(points)*2*np.pi/points
    x,y,z=np.meshgrid(grid,grid,[0.],indexing="ij")
    phase=np.exp(-1j*np.einsum("aijk,ra->rijk",np.array([x,y,z]),momenta))
    legs=phase[:,None,...,None,None]*np.stack((q,p),axis=1)[:,:,None,None,None,:,:]
    # Independent continuum expansion of -sqrt(q)R/2 after removing the
    # periodic divergence, and of the kinetic energy in linear metric variables.
    A=np.empty((3,3,3,3),complex)
    for r,i,b,j in np.ndindex(3,3,3,3):
        A[r,i,b,j]=-.5j*(momenta[r,i]*q[r,j,b]+momenta[r,j]*q[r,i,b]-momenta[r,b]*q[r,i,j])
    curvature=kinetic=0j
    for r,s,t in permutations(range(3)):
        curvature+=(.5*np.einsum("ij,iab,jba",q[r],A[s],A[t])+
                    np.einsum("ab,ibc,ica",q[r],A[s],A[t]))
        kinetic+=4*np.trace(q[r]@p[s]@p[t])
    return legs,curvature,kinetic


def check_cubic():
    legs,curvature,kinetic=triad((False,True,True))
    expected=curvature+kinetic
    np.testing.assert_allclose(expected,-2**(-.25),atol=1e-13)
    errors=[]
    for cells in (32,64,128,256):
        energy=lambda v:read(np.eye(3)+v[0],v[1],cells)
        # For this triangle the zero spatial harmonic occurs only for
        # all three plus signs or all three minus signs.
        def observe(v,s):
            return 4*(polarized_derivative(energy,v.real,s)
                     +1j*polarized_derivative(energy,np.stack([v[0].imag,v[1].real,v[2].real]),s))
        h=.003
        coarse=observe(legs,h)
        fine=observe(legs,h/2)
        vertex=(4*fine-coarse)/3
        zero_p=legs.copy()
        zero_p[:,1]=0
        pot=observe(zero_p,h/2)
        errors.append(abs(vertex-expected))
        print(f"cubic a=2pi/{cells}, vertex {vertex:.8f}, curvature {pot:.8f}, "
              f"continuum {expected.real:.8f} = {curvature.real:.8f} + {kinetic.real:.8f}")
    assert errors[-1]<.018 and errors[-1]<.30*errors[0]
    forbidden=triad((False,False,True))[0]
    assert abs(observe(forbidden,h/2)) < .08


def shape_fields(v):
    y,p=v
    shape=y.shape[:-1]
    basis=np.array([[[1.,0],[0,-1]],[[0.,1],[1.,0]]])/np.sqrt(2)
    h=np.einsum("...i,ijk->...jk",y,basis)
    r2=np.sum(y*y,axis=-1)
    r=np.sqrt(r2/2)
    c=np.cosh(r)
    s=np.sinc(r/(1j*np.pi)).real
    ds=np.full_like(r,1/6)
    np.divide(c-s,r2,out=ds,where=r2>1e-12)
    G=c[...,None,None]*np.eye(2)+s[...,None,None]*h
    dG=(s[...,None,None,None]*basis+
        y[...,None,None]*(s[...,None,None]*np.eye(2)/2+ds[...,None,None]*h)[...,None,:,:])
    inverse=np.linalg.inv(G)
    tangents=inverse[...,None,:,:]@dG
    metric=np.einsum("...aij,...bji->...ab",tangents,tangents)
    dual=np.linalg.solve(metric,p[...,None])[...,0]
    pi=inverse@np.einsum("...a,...aij->...ij",dual,dG)@inverse
    q=np.broadcast_to(np.eye(3),(*shape,3,3)).copy()
    pq=np.zeros_like(q)
    q[...,:2,:2]=G
    pq[...,:2,:2]=pi
    return q,pq


def pair_legs(points=11,incoming=(0,0),outgoing=(1,1)):
    z=np.arange(points)[None,None,:]*2*np.pi/points
    legs=[]
    for which,frequency,annihilation in zip((*incoming,*outgoing),(1,-1,1,-1),(1,1,-1,-1)):
        phase=np.exp(1j*annihilation*frequency*z)[...,None]*np.eye(2)[which]
        legs.append(np.stack([np.sqrt(2)*phase,-1j*annihilation*phase/np.sqrt(8)]))
    return np.array(legs)


def check_quartic():
    legs=pair_legs()
    zero_p=legs.copy()
    zero_p[:,1]=0
    errors=[]
    for cells in (32,64,128):
        energy=lambda v:read(*shape_fields(v),cells)
        h=.014
        v1=phase_resolved_vertex(energy,legs,h,5)
        v2=phase_resolved_vertex(energy,legs,h/2,5)
        val=(4*v2-v1)/3
        p1=phase_resolved_vertex(energy,zero_p,h,5)
        p2=phase_resolved_vertex(energy,zero_p,h/2,5)
        pot=(4*p2-p1)/3
        errors.append(abs(val-2))
        print(f"quartic a=2pi/{cells}, resonant pair conversion {val:.8f}, curvature {pot:.8f}, "
              f"kinetic {val-pot:.8f}; continuum 2 = 2/3 + 4/3")
    assert abs(pot-2/3)<.01 and errors[-1]<.012 and errors[-1]<.35*errors[0]


def check_shell():
    pairs=list(product(range(2),repeat=2))
    expected=np.array([[0,0,0,2],[0,0,-2,0],[0,-2,0,0],[2,0,0,0]])
    # Polarize the actual port density in each slot. Keeping only its
    # fourth-degree (normal-ordered) contribution isolates the pair interaction.
    for cells in (64,128,256):
        energy=lambda v:read(*shape_fields(v),cells)
        block=np.zeros((4,4),complex)
        for i,bra in enumerate(pairs):
            for j in range(i+1):
                legs=pair_legs(incoming=pairs[j],outgoing=bra)
                val=phase_resolved_vertex(energy,legs,.005,5)
                block[i,j],block[j,i]=val,val.conjugate()
        error=np.linalg.norm(block-expected,ord=2)
        print(f"a=2pi/{cells} first neutral shell eigenvalues {np.linalg.eigvalsh(block)}, "
              f"operator error {error:.5g}")
    assert error<.008


def batched_levels(v, cells):
    """The same six periodic ports, batched over independent z-dependent fields."""
    q,pi=shape_fields(v)
    a=2*np.pi/cells
    freq=np.fft.fftfreq(q.shape[1],1/q.shape[1])
    def fourier(w,mult):
        shape=(1,len(freq))+tuple(1 for _ in w.shape[2:])
        return np.fft.ifft(np.fft.fft(w,axis=1)*mult.reshape(shape),axis=1)
    def spatial_derivative(w):
        dw=fourier(w,1j*freq).real
        return np.stack((np.zeros_like(dw),np.zeros_like(dw),dw),axis=2)
    def shift(w,axis,step):
        return fourier(w,np.exp(1j*step*a*freq)) if axis==2 else w
    e=np.linalg.cholesky(q)
    ei=np.linalg.inv(e)
    qi=transpose(ei)@ei
    dq=spatial_derivative(q)
    christoffel=(dq+dq.swapaxes(-3,-2)-np.moveaxis(dq,-3,-1))@qi[...,None,:,:]/2
    rotation=transpose(ei[...,None,:,:]@(christoffel@e[...,None,:,:]-spatial_derivative(e)))
    # On the specified shape slice det(q)=1, G:pi=0.
    K=-2*q@pi@q
    boosts=K@transpose(ei)
    logs=connection(boosts,axial(rotation))
    log=[a*shift(logs[...,i,:,:],i,.5) for i in range(3)]
    g=[group(w) for w in log]
    tri=np.tril(2*ei@K@transpose(ei))
    tri[...,np.arange(3),np.arange(3)]*=.5
    time=a*connection(np.zeros_like(boosts[...,0,:]),axial(transpose(ei@(boosts-e@tri))))
    d=group(time)
    rods=[coefficients(e[...,i,:]) for i in range(3)]
    total=0
    for i,j,k in ((0,1,2),(1,2,0),(2,0,1)):
        l,r=sorted((i,j))
        sign=1 if i<j else -1
        loop=g[l]@group(shift(log[r],l,1))@inv(group(shift(log[l],r,1)))@inv(g[r])
        total+=fast_levels(sign*np.eye(2),-rods[k],loop,a)
        s,t=sorted((j,k))
        side=inv(g[i])@d@g[i]@inv(group(shift(time,i,1)))
        total+=fast_levels((1 if j<k else -1)*rods[s],-rods[t],side,a)
    return -total.mean(axis=1)/a**3


def continuum_shape_energy(v):
    y,p=v
    freq=np.fft.fftfreq(y.shape[1],1/y.shape[1])
    dy=np.fft.ifft(1j*freq[None,:,None]*np.fft.fft(y,axis=1),axis=1).real
    r2=np.sum(y*y,axis=-1)
    scale=np.sinc(np.sqrt(r2/2)/(1j*np.pi)).real**2
    inv_gain=np.full_like(r2,-1/6)
    gain=np.full_like(r2,1/6)
    np.divide(1/scale-1,r2,out=inv_gain,where=r2>1e-12)
    np.divide(scale-1,r2,out=gain,where=r2>1e-12)
    def wedge(v):
        return y[...,0]*v[...,1]-y[...,1]*v[...,0]
    return (2*(np.sum(p*p,axis=-1)+inv_gain*wedge(p)**2)
            +(np.sum(dy*dy,axis=-1)+gain*wedge(dy)**2)/8).mean(axis=1)


def projected_pair(cells,width,angles,radial_order):
    """Finite-width matrix element of the complete compressed smooth symbol.

    The four independent complex integrals have measure e^(-|w|²) d²w/pi.
    The incoming labels are w, the outgoing labels are conjugate(w);
    the number-state bra and ket therefore insert a factor prod(conj(w)).
    """
    legs=pair_legs()[:,:,0,0]
    radial,radial_w=np.polynomial.laguerre.laggauss(radial_order)
    node=(np.sqrt(radial)[:,None]*np.exp(2j*np.pi*np.arange(angles)/angles)).ravel()
    weights=np.repeat(radial_w/angles,angles)
    ids=np.stack(np.meshgrid(*([np.arange(len(node))]*4),indexing="ij"),axis=-1).reshape(-1,4)
    total=0j
    for start in range(0,len(ids),128):
        ix=ids[start:start+128]
        w=node[ix]
        v=2*width*np.einsum("br,rszi->sbzi",w,legs).real
        energies=continuum_shape_energy(v) if cells is None else batched_levels(v,cells)
        if cells is not None and start==0:
            check=v[:,0,None,None]
            np.testing.assert_allclose(energies[0],read(*shape_fields(check),cells),atol=8e-13)
        total+=np.dot(np.prod(weights[ix]*w.conj(),axis=1),energies)
    return total/width**4


def check_projection():
    for width in (.08,.04):
        rough=projected_pair(128,width,5,2)
        final=projected_pair(128,width,6,2)
        target=projected_pair(None,width,7,3)
        coarse=projected_pair(32,width,6,2)
        radial=projected_pair(None,width,6,2)
        print(f"full coherent integral, width {width:g}, divided by width^4, "
              f"a=2pi/(32,128) {coarse:.8f}, {final:.8f}, continuum {target:.8f}",flush=True)
        assert abs(rough-final)<1e-5 and abs(radial-target)<5e-5 and abs(final-target)<.2*abs(coarse-target)


if __name__=="__main__":
    check_cubic()
    check_quartic()
    check_shell()
    check_projection()
