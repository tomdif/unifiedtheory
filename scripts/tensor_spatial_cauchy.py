"""Evolve non-collinear constrained spatial fluxes with independent local updates."""
import numpy as np


PAIRS = ((1,2),(2,0),(0,1))
IDENTITY = np.eye(3)


def cof(matrix):
    return np.stack([np.cross(matrix[...,i,:],matrix[...,j,:]) for i,j in PAIRS],axis=-2)


def polarization(a,b):
    return np.stack([np.cross(a[...,i,:],b[...,j,:])+np.cross(b[...,i,:],a[...,j,:])
                     for i,j in PAIRS],axis=-2)


def deriv(a,i,h):
    return (8*(np.roll(a,-1,i)-np.roll(a,1,i))-(np.roll(a,-2,i)-np.roll(a,2,i)))/(12*h)


def curl(a,h):
    return np.stack([deriv(a[...,j,:],i,h)-deriv(a[...,i,:],j,h) for i,j in PAIRS],axis=-2)


def transpose(a):
    return a.swapaxes(-1,-2)


def volume(e):
    return np.sum(e[...,0,:]*np.cross(e[...,1,:],e[...,2,:]),axis=-1)


def relative_flux(e,x):
    return transpose(e)@x/volume(e)[...,None,None]


def inverse_area_variation(e,x):
    w=relative_flux(e,x)
    return e@(np.trace(w,axis1=-2,axis2=-1)[...,None,None]*IDENTITY/2-transpose(w))


def update(state,h,physical_extension):
    e,k,gamma=state
    rotation=curl(gamma,h)+cof(gamma)-cof(k)
    rapidity=curl(k,h)+polarization(gamma,k)
    if physical_extension:
        star=e@transpose(e)/volume(e)[...,None,None]
        return np.stack((k,-star@rotation,star@rapidity))
    return np.stack((k,inverse_area_variation(e,rotation),-inverse_area_variation(e,rapidity)))


def step(state,h,dt,extension):
    d1=update(state,h,extension)
    d2=update(state+dt*d1/2,h,extension)
    d3=update(state+dt*d2/2,h,extension)
    d4=update(state+dt*d3,h,extension)
    return state+dt*(d1+2*d2+2*d3+d4)/6


def norm(a):
    return np.sqrt(np.mean(abs(a)**2))


def constraints(state,h):
    e,k,gamma=state
    f=curl(gamma,h)+cof(gamma)-cof(k)+1j*(curl(k,h)+polarization(gamma,k))
    m=relative_flux(e,f)
    residual=norm(m-transpose(m))+norm(np.trace(m,axis1=-2,axis2=-1))
    torsion=norm(curl(e,h)+polarization(e,gamma))
    return residual,torsion,norm(m)


def waves(n,h):
    x,y,z=np.meshgrid(*(np.arange(n)*h for _ in range(3)),indexing='ij')
    s=np.broadcast_to(np.diag([.4,-.1,-.3]),(n,n,n,3,3)).copy()
    s[...,1,2]=s[...,2,1]=.12*np.cos(x)
    s[...,2,0]=s[...,0,2]=.09*np.sin(y)
    s[...,0,1]=s[...,1,0]=.11*np.sin(z)
    tau=np.sqrt(1.5*(.4**2+.1**2+.3**2))
    freqs=np.fft.fftfreq(n,1/n)
    k2=sum(c**2 for c in np.meshgrid(freqs,freqs,freqs,indexing='ij'))
    square=np.sum(s**2,axis=(-1,-2))
    psi=np.ones((n,n,n))
    for _ in range(40):
        rhs=tau**2*psi+square/(8*psi**7)-tau**2*psi**5/12
        new=np.fft.ifftn(np.fft.fftn(rhs)/(k2+tau**2)).real
        if np.max(abs(psi-new))<1e-14:
            break
        psi=new
    psi=psi[...,None,None]
    e=psi**2*IDENTITY
    k=s/psi**4+tau*e/3
    gamma=-inverse_area_variation(e,curl(e,h))
    return np.stack((e,k,gamma))


def flat_bent_slice(n,h,t):
    x,y,z=np.meshgrid(*(np.arange(n)*h for _ in range(3)),indexing='ij')
    waves=[(.13,np.array([1,0,1])),(-.08,np.array([0,1,1])),(.07,np.array([1,1,0]))]
    gradient=np.zeros((*x.shape,3))
    hessian=np.zeros((*x.shape,3,3))
    for a,k in waves:
        phase=k[0]*x+k[1]*y+k[2]*z
        gradient+=a*np.cos(phase)[...,None]*k
        hessian-=a*np.sin(phase)[...,None,None]*np.outer(k,k)
    v=np.sqrt(1-np.sum(gradient**2,axis=-1))[...,None,None]
    e0=IDENTITY-gradient[...,None]*gradient[...,None,:]/(1+v)
    k=(hessian/v)@np.linalg.inv(e0)
    e=e0+t*k
    gamma=-inverse_area_variation(e,curl(e,h))
    state=np.stack((e,k,gamma))
    # Gaussian normal coordinates of a bent slice of Minkowski spacetime:
    # e(t) = e(0)+t k(0), the acceleration vanishes for every point.
    return norm(update(state,h,False)[1]),constraints(state,h)[2]


if __name__=='__main__':
    errors=[]
    for n in (12,20,32):
        h=2*np.pi/n
        flat,flat_f=flat_bent_slice(n,h,.24)
        original=waves(n,h)
        a,b=original.copy(),original.copy()
        for _ in range(6):
            a=step(a,h,.035,False)
            b=step(b,h,.035,True)
        residual,torsion,curvature=constraints(b,h)
        difference=norm(a[:2]-b[:2])
        assert curvature>.03 and norm(b[0]-original[0])>.01
        errors.append(np.array([flat,flat_f,residual,torsion,difference]))
        print(f'3D mesh {n}: flat acceleration {flat:.3g}, flat curvature {flat_f:.3g}, '
              f'wave curvature {curvature:.5f}, constraint {residual:.3g}, torsion {torsion:.3g}, '
              f'two evolution laws differ by {difference:.3g}')
    assert np.all(errors[-1]<errors[0]/19)
