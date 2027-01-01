"""Sharp-time local clocks on the two-TT vacuum of the three-space wave parent."""

import numpy as np
from scipy.linalg import null_space
from compact_tensor_constraint_audit import stencil_symbols
from holomorphic_tensor_phase_audit import symbol_functions


R = np.array([0.,0.,1.])
COMPONENTS = [(0,0),(1,1),(2,2),(0,1),(1,2),(2,0)]


def lattice_frame(theta):
    s = np.sin(theta/2)
    direction = s/np.linalg.norm(s,axis=-1)[...,None]
    seed = np.eye(3)[np.argmin(abs(direction),axis=-1)]
    e1 = np.cross(direction,seed)
    e1 /= np.linalg.norm(e1,axis=-1)[...,None]
    e2 = np.cross(direction,e1)
    frame=[]
    for i,j in COMPONENTS:
        scale=(1 if i==j else np.sqrt(2))*np.exp(.5j*(theta[...,i]+theta[...,j]))/np.sqrt(2)
        frame.append(np.stack((scale*(e1[...,i]*e1[...,j]-e2[...,i]*e2[...,j]),
                               scale*(e1[...,i]*e2[...,j]+e2[...,i]*e1[...,j])),axis=-1))
    return np.stack(frame,axis=-2)


def check_native_frame():
    symbols,_=stencil_symbols()
    evaluate=symbol_functions(symbols)
    rng=np.random.default_rng(581)
    for theta in rng.uniform(-np.pi,np.pi,size=(18,3)):
        _,_,C,_=evaluate(theta)
        basis=null_space(C)
        frame=lattice_frame(theta)
        np.testing.assert_allclose(frame@frame.conj().T,basis@basis.conj().T,atol=3e-13)


def plane_points(x,axis):
    j,k=np.meshgrid(axis,axis,indexing='ij')
    return np.stack((np.full_like(j,x),j,k),axis=-1).reshape(-1,3)


def continuum(cutoff, time_width=.18):
    axis=np.arange(-cutoff,cutoff+1)
    total=np.zeros((2,3))
    resolved=np.zeros(2)
    for x in axis:
        k=plane_points(x,axis)
        p=k-R
        u=np.linalg.norm(k,axis=-1); v=np.linalg.norm(p,axis=-1)
        keep=(u>0)&(v>0)&(u<=cutoff)&(v<=cutoff)
        k,p,u,v=k[keep],p[keep],u[keep],v[keep]
        # R−k is the actual second created momentum. Use the difference of
        # squares identity, avoiding cancellation between two O(k²) terms.
        delta=(np.sum((k+p)*R,axis=-1))/(u+v)
        A=-(1-delta**2)/(2*np.sqrt(u*v))
        B=(u+v)*A
        cosine=np.sum(k*p,axis=-1)/(u*v)
        tt=(1+6*cosine**2+cosine**4)/4
        # A divergence-free shift with polarization ex and transfer ez.
        shift=k[:,0]*(v-u)/np.sqrt(u*v)
        channels=np.stack((A*A,B*B,shift*shift),axis=-1)/8
        total+=np.stack((channels.sum(0),(tt[:,None]*channels).sum(0)))
        resolved_channel=channels[:,1]*np.exp(-time_width**2*(u+v)**2)
        resolved+=np.array([resolved_channel.sum(),(tt*resolved_channel).sum()])
    normalized=total/np.array([cutoff,cutoff**3,cutoff**3])
    print(f'spherical cutoff {cutoff}: scalar and radiative quadratic norm coefficients',
          normalized.tolist(),flush=True)
    return normalized,resolved


def lattice(n, time_width=.18):
    a=2*np.pi/n
    mu=n**-2/a
    axis=np.rint(np.fft.fftfreq(n)*n).astype(int)
    total=np.zeros((2,4))
    geometric=0.
    for x in axis:
        k=plane_points(x,axis)
        keep=(np.sum(k*k,axis=-1)>0)&(np.sum((k-R)**2,axis=-1)>0)
        k=k[keep];theta=a*k
        d=2*np.sin(theta/2)/a; j=2*np.sin((theta-a*R)/2)/a
        u=np.sqrt((d*d).sum(-1)+mu*mu);v=np.sqrt((j*j).sum(-1)+mu*mu)
        diff=d-j
        uv_diff=((d+j)*diff).sum(-1)/(u+v)
        A=-(np.sum(diff*diff,axis=-1)-uv_diff**2)/(2*np.sqrt(u*v))
        B=(u+v)*A
        oriented=B+(u+v)/np.sqrt(u*v)*(d*j*np.expm1(-.5j*a*R)).sum(-1)
        left,right=lattice_frame(theta),lattice_frame(theta-a*R)
        pairing=left.conj().swapaxes(-1,-2)@right
        tt=(abs(pairing)**2).sum((-1,-2))
        channels=np.stack((B**2,abs(oriented)**2,B**2*np.exp(-time_width**2*(u+v)**2),A**2),axis=-1)/8
        total+=np.stack((channels.sum(0),(channels*tt[:,None]).sum(0)))
        s=np.sin(theta/2);p=R*np.cos(theta/2)
        perpendicular=p-s*(np.sum(s*p,axis=-1)/np.sum(s*s,axis=-1))[:,None]
        geometric+=(np.sum(perpendicular*perpendicular,axis=-1)**2).sum()/8
    print(f'{n}^3 actual lattice: scalar, TT squared midpoint bracket/n³, ',
          total[:,0]/n**3, 'source-site a² bracket/n³',total[:,1]*a*a/n**3,
          'temporally resolved bracket norm',np.sqrt(total[:,2]),flush=True)
    return total,geometric/n**3


if __name__=='__main__':
    check_native_frame()
    target=np.array([np.pi/15,4*np.pi/45,np.pi/90])
    for cutoff in (12,24,48,96): result,resolved=continuum(cutoff)
    # Restrict both members to the sphere at finite cutoff. This surface
    # convention gives O(1/cutoff) convergence to the integral.
    np.testing.assert_allclose(result,np.array([target,2*target]),rtol=.04)
    for n in (13,25,45,65):
        value,integral=lattice(n)
    np.testing.assert_allclose(value[:,0]/n**3,[integral,2*integral],rtol=.015)
    np.testing.assert_allclose(value[:,1]*(2*np.pi/n)**2/n**3,[.75,1.5],rtol=.02)
    print('fixed time response, continuum scalar and TT norms',np.sqrt(resolved),flush=True)
    np.testing.assert_allclose(np.sqrt(value[:,2]),np.sqrt(resolved),rtol=.012)
