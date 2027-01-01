"""A low-mode ħ² double-commutator residual of the Fourier-first volume clock."""

import numpy as np


def modes(x,L):
    rows=[np.ones_like(x)]
    for k in range(1,L+1):
        rows.extend((np.sqrt(2)*np.cos(k*x),np.sqrt(2)*np.sin(k*x)))
    return np.stack(rows,axis=-1)


def differential_operator(L, n, hbar, alpha, coefficient):
    """Use Weyl differential operators on exponentials, independently of Moyal.

    For u=f(x), A_u=Op_W[e^(-u.q)(u.p)^2] maps exp(b.q) to
    -hbar² [u.(b-u/2)]² exp[(b-u).q]. Compose at x,y in both orders.
    b=(u+v)/2+i p/hbar recovers the Weyl symbol of the combined expression.
    Its first momentum derivative is the extra metric double commutator.
    """
    x=2*np.pi*np.arange(6*L+9)/(6*L+9)
    F=modes(x,L)
    u,v=F[:,None,:],F[None,:,:]
    spot=2*n-1
    # Differentiate the degree-four polynomials before evaluating at p=0.
    b=(u+v)/2
    def product_derivative(first,second):
        a=((b-second/2)*second).sum(axis=-1)
        d=((b-second-first/2)*first).sum(axis=-1)
        return 2*a*second[...,spot]*d*d+2*d*first[...,spot]*a*a
    residue=hbar**2*(product_derivative(u,v)-product_derivative(v,u))
    return coefficient**2*np.mean(residue*(1+alpha*F[:,spot])[None,:])


def gaussian_test(L,n,hbar,alpha,c):
    # Every retained real coordinate has strictly positive Gaussian variance.
    x=2*np.pi*np.arange(20*L+65)/(20*L+65)
    k=np.arange(1,L+1)[:,None]
    cov=.04+np.sum(.12*.2**(k-1)*np.cos(k*x),axis=0)
    mark=np.exp(cov[0]+cov)
    kernel=1+2*np.cos(k*x).sum(axis=0)
    expectation=c*c*alpha*hbar**2/2*np.mean(kernel**3*(1-np.cos(n*x))*mark)
    return expectation,c*c*alpha*hbar**2*n*n/2*np.exp(2*cov[0])


def check_counterterm():
    z=2*np.pi*np.arange(512)/512
    k=np.fft.fftfreq(len(z),1/len(z))
    def diff(w,order=1):
        return np.fft.ifft((1j*k)**order*np.fft.fft(w)).real
    def projection(w,L):
        return np.fft.ifft((abs(k)<=L)*np.fft.fft(w)).real
    N=1+.23*np.sin(z)+.08*np.cos(3*z)
    M=.89+.28*np.cos(z)-.12*np.sin(2*z)
    tau=.26*np.cos(z)+.11*np.sin(2*z)
    p=.7*np.cos(z)+.31*np.cos(2*z)-.27*np.sin(z)
    hbar,c=.8,-.75
    u=np.exp(-tau)
    target=hbar**2*c*c/2*np.mean(u*u*(N*diff(M)-M*diff(N))*diff(p))
    assert abs(target)>.001
    A=-hbar**2*c*u/4
    # Variation of the proposed local counterterm, including its terms in N.
    def grad(lapse):
        return -A*lapse*diff(tau,2)+diff(A*lapse,2)
    errors=[]
    for L in (3,5,9):
        D=1+2*sum(np.cos(j*z) for j in range(1,L+1))
        multiplier=np.fft.fft(D**3)/len(z)
        def triple(w):
            return np.fft.ifft(multiplier*np.fft.fft(w)).real
        quantum=-hbar**2*c*c/2*np.mean(N*u*(p*triple(M*u)-triple(M*u*p)))
        counter=2*c*np.mean(u*p*(M*projection(grad(N),L)-N*projection(grad(M),L)))
        errors.append(abs(quantum+counter))
        print(f"nonconstant field L={L}, quantum anomaly {quantum:.9f}, counterterm {counter:.9f}, "
              f"sum {quantum+counter:+.3g}")
    assert abs(quantum-target)<1e-8 and errors[-1]<1e-7 and errors[-1]<errors[0]/1e3


def cube_counterterm():
    n=48
    xyz=2*np.pi*np.arange(n)/n
    x,y,z=np.meshgrid(xyz,xyz,xyz,indexing="ij")
    k=np.array(np.meshgrid(*([np.fft.fftfreq(n,1/n)]*3),indexing="ij")).astype(int)
    N=1+.21*np.cos(x+y)+.13*np.sin(y-z)
    M=1+.17*np.sin(x+y)-.21*np.cos(y-z)
    tau=.13*np.cos(x+y)+.16*np.sin(y-z)+.07*np.cos(x+z)
    p=.53*np.cos(x+y)+.19*np.sin(x+z)+.15*np.sin(y-z)
    hbar,c=.8,-.75
    u=np.exp(-tau)
    errors=[]
    def apply(mult,w):
        return np.fft.ifftn(mult*np.fft.fftn(w)).real
    for L in (2,4,6):
        single=np.ones(2*L+1)
        weights=np.convolve(np.convolve(single,single),single)
        mapped=np.where(abs(k)<=3*L,weights[np.clip(k+3*L,0,6*L)],0.)
        A=3*L*L+3*L+1
        triple=np.prod(mapped,axis=0)-A**3
        proj=np.max(abs(k),axis=0)<=L
        quantum=-hbar**2*c*c/2*np.mean(u*p*(N*apply(triple,M*u)-M*apply(triple,N*u)))
        def counter(B):
            common=u*apply(B,tau)
            def grad(lapse):
                return -hbar**2*c/4*(apply(B,lapse*u)-lapse*common)
            return 2*c*np.mean(u*p*(M*apply(proj,grad(N))-N*apply(proj,grad(M))))
        B=np.prod(A-k*k,axis=0)-A**3
        full=quantum+counter(B)
        leading=quantum+counter(-A*A*np.sum(k*k,axis=0))
        errors.append(abs(full))
        print(f"three-dimensional L={L}, volume residual {quantum:.7g}, "
              f"after Laplacian only {leading:.7g}, after full counterterm {full:.7g}")
    assert errors[-1]<1e-5 and errors[-1]<errors[0]/1000


def check():
    c,alpha=-.75,.17
    for L in (2,4,7):
        for n in (1,2):
            for hbar in (.7,1.3):
                result=differential_operator(L,n,hbar,alpha,c)
                target=c*c*alpha*hbar*hbar*n*n/2
                np.testing.assert_allclose(result,target,rtol=2e-10,atol=2e-12)
                # An odd periodic collocation grid turns the projection into
                # delta_xy. Every factor f(x)-f(y) then vanishes on its support.
                grid=2*np.pi*np.arange(2*L+1)/(2*L+1)
                full=modes(grid,L)
                delta=full@full.T
                wave=full[:,2*n-1]
                site=np.mean(delta**3*(wave[:,None]-wave[None,:])**2)
                assert abs(site)<1e-32
        print(f"L={L}, ħ=1.3, n=2, continuum-product Galerkin residual {result:.8f}, "
              f"site-product residual {site:.2g}, 3D cube multiplier {(3*L*L+3*L+1)**2}")
    errors=[]
    for L in (3,6,12):
        signal,target=gaussian_test(L,2,1.,alpha,c)
        errors.append(abs(signal-target))
        print(f"finite-width quantum state, L={L}, double-commutator residual {signal:.9f}, "
              f"asymptote {target:.9f}")
    assert errors[-1]<1e-6 and errors[-1]<.01*errors[0]
    check_counterterm()
    cube_counterterm()


if __name__=="__main__":
    check()
