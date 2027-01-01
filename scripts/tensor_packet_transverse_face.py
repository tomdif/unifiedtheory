"""Finite two-Killing face potential, hyperbolic shape transport and native comparison."""
import numpy as np
import torch
from torch.func import jacrev, jvp

from tensor_packet_position_wavefunction import ForceLine, coords, kinetic_blocks, matrix, data
from tensor_lorentz_three_clock_inverse import sym
from tensor_packet_rotation_force import density


def blocks(q):
    metric=matrix(q)
    G=metric[:,:2,:2]
    shift=torch.linalg.solve(G,metric[:,:2,2])
    length=torch.sqrt(metric[:,2,2]-(metric[:,:2,2]*shift).sum(-1))
    rho=torch.sqrt(G[:,0,0]*G[:,1,1]-G[:,0,1]**2)
    return rho, G/rho[:,None,None], length, shift


def differentiated_blocks(q,tangent):
    rho,S,l,v=blocks(q)
    G=rho[:,None,None]*S
    d=matrix(tangent); dG=d[:,:2,:2]; dg=d[:,:2,2]
    dr=rho*torch.linalg.solve(G,dG).diagonal(dim1=-2,dim2=-1).sum(-1)/2
    dS=(dG-S*dr[:,None,None])/rho[:,None,None]
    dGv=(dG@v[...,None])[...,0]
    dv=torch.linalg.solve(G,dg-dGv)
    dl=(d[:,2,2]-2*(v*dg).sum(-1)+(v*dGv).sum(-1))/(2*l)
    return dr,dS,dl,dv


def pack(values):
    return torch.cat([value.reshape(len(value),-1) for value in values],dim=1)


def opposite(x,amount=1):
    return torch.roll(x,-amount,0)


def directed(x,y):
    rho,S,length,_=x
    r,T,m,_=y
    b,by=1/length,1/m
    c=torch.linalg.solve(S,T).diagonal(dim1=-2,dim2=-1).sum(-1)/2
    # Algebraically identical to r/2-rho/6-r^(3/2)/(3 sqrt(rho)),
    # factored for a finite limit at equal adjacent areas.
    ratio=torch.sqrt(r/rho)
    f=-rho*(ratio-1)**2*(2*ratio+1)/6
    return -(b+by)*(r-rho)/2+b*f+r*by*(c-1)/4


def face_potential(q,lapses,a):
    x=blocks(q); y=tuple(opposite(value) for value in x)
    return (torch.roll(lapses,-1,1)*directed(x,y)+lapses*directed(y,x)).mean(-1)/a**2


def geometric_blocks(q,lapses,a):
    x=blocks(q); rho,S,l,v=x; b=1/l
    N,M=lapses
    A=(N*opposite(M)-M*opposite(N))/a
    area=rho*torch.sqrt(rho)
    darea=torch.zeros_like(rho)
    dS=torch.zeros_like(S)
    dl=torch.zeros_like(l)
    for s,face in [(1,A),(-1,-opposite(A,-1))]:
        r,T,m,_=(opposite(w,s) for w in x)
        c=torch.linalg.solve(S,T).diagonal(dim1=-2,dim2=-1).sum(-1)/2
        darea+=face*b*b*(r*torch.sqrt(r)-area)/(2*a)
        dS+=(face*b*r/(2*a*m*rho))[:,None,None]*(T-c[:,None,None]*S)
        dl+=face*(b+1/m)/(2*a)
    return (darea*(2/3)/torch.sqrt(rho),dS,dl,torch.zeros_like(v))


def clock(n,mode,metric_output=False,translation=False):
    a=2*np.pi/n
    model=ForceLine(n,n); model.single_lapse=True
    z,q,lapses=data(n)
    if translation: lapses=torch.stack((torch.cos(z),torch.sin(z)))
    sign=torch.tensor([-1.,1.,-1.]); parity=coords(sign[:,None]*sym*sign[None,:]); reverse=(-torch.arange(n))%n
    def potential(q):
        if mode=='face': return face_potential(q,lapses,a)
        return (model.potential(q,lapses)+model.potential(q[reverse]@parity,lapses[:,reverse]))/2
    gradient=jacrev(potential)
    def tangent(q):
        cov=gradient(q)
        return n*(kinetic_blocks(q)@(lapses[1,:,None]*cov[0]-lapses[0,:,None]*cov[1])[...,None])[...,0]
    def residual(q):
        delta=geometric_blocks(q,lapses,a)
        if not metric_output:
            return pack(differentiated_blocks(q,tangent(q)))-pack(delta)
        rho,S,l,v=blocks(q); dr,dS,dl,dv=delta
        G=rho[:,None,None]*S; dG=dr[:,None,None]*S+rho[:,None,None]*dS
        dGv=(dG@v[...,None])[...,0]; Gdv=(G@dv[...,None])[...,0]
        g=dGv+Gdv
        zz=2*l*dl+(v*(dGv+2*Gdv)).sum(-1)
        first=torch.cat((dG,g[...,None]),dim=-1)
        last=torch.cat((g,zz[:,None]),dim=1)
        target=coords(torch.cat((first,last[:,None,:]),dim=1))
        return tangent(q)-target
    return q,residual,lapses


def validate(n):
    q,face,lapses=clock(n,'face'); a=2*np.pi/n
    rho,S,l,v=blocks(q)
    noncommuting=torch.linalg.matrix_norm(S@opposite(S)-opposite(S)@S).max().item()
    assert noncommuting>1e-5
    direct=face(q)
    np.testing.assert_allclose(direct,0,atol=8e-12)
    rng=np.random.default_rng(803)
    directions=torch.tensor(rng.normal(size=q.shape))
    _,derivative=jvp(face,(q,),(directions,))
    np.testing.assert_allclose(derivative,0,atol=5e-11)
    measured=geometric_blocks(q,lapses,a)[1]
    shape_speed=[float(torch.linalg.norm(measured[:,i,j])) for i,j in ((0,0),(0,1))]
    print(f'{n} sites, noncommuting transverse shapes {noncommuting:.5g}, '
          f'two shape components {shape_speed}, residual {direct.abs().max():.3g}, '
          f'full directional Jacobian residual {derivative.abs().max():.3g}',flush=True)
    q,native,lapses=clock(n,'native')
    gaps=native(q)
    print(f'{n} sites, native-minus-face RMS in each block (rho,S,l,v)',
          [float(torch.linalg.norm(g)/np.sqrt(n)) for g in (gaps[:,0],gaps[:,1:5],gaps[:,5],gaps[:,6:])], flush=True)


def waves(n):
    q, residual, _=clock(n,'native',metric_output=True)
    j=jacrev(residual,chunk_size=12)(q).reshape(6*n,6*n)
    z=torch.arange(n)*2*np.pi/n
    fourier=torch.linalg.qr(torch.stack((torch.ones_like(z),torch.sin(z),torch.cos(z)),dim=1)).Q
    high=torch.kron(torch.eye(n)-fourier@fourier.T,torch.eye(6))
    pair=(torch.linalg.norm(high@(j+j.T)@high)/(2*np.sqrt(2))).item()
    print('native minus geometric face high-high norm',n,pair,'per sqrt(n)',pair/np.sqrt(n),flush=True)
    return pair


def distance_two(n):
    a=2*np.pi/n
    model=ForceLine(n,n); model.single_lapse=True
    center=coords(torch.eye(3)).repeat(n,1)
    anchor=torch.zeros((1,n));anchor[0,1]=1
    def reading(c):
        mask=torch.zeros_like(center)
        mask[0,0]=c[0];mask[2,0]=c[1]
        return n*a*a*model.potential(center+mask,anchor)[0]
    actual=jacrev(jacrev(reading))(torch.zeros(2))[0,1].item()
    target=a**3*(3/4-a*a/2)/4
    np.testing.assert_allclose(actual,target,atol=3e-12)
    print('distance-two derivative of compact pinned energy',n,actual,'analytic',target,flush=True)


def continuum(n):
    z,q,lapses=data(n);a=2*np.pi/n
    rho,S,l,v=blocks(q);G=rho[:,None,None]*S
    def derivative(x):
        k=torch.fft.fftfreq(n,1/n)
        return torch.fft.ifft(torch.fft.fft(x,dim=0)*(1j*k).reshape(n,*([1]*(x.ndim-1))),dim=0).real
    gp=derivative(G); rp=derivative(rho)
    det=gp[:,0,0]*gp[:,1,1]-gp[:,0,1]**2
    expected=torch.stack([(-N*det/(4*rho*l)-derivative(N)*rp/l).mean() for N in lapses])
    gap=float(torch.linalg.norm(face_potential(q,lapses,a)-expected))
    print(f'{n} sites, face energy versus independent continuum curvature {gap:.8g}',flush=True)
    return gap


def alternating(n):
    _,residual,_=clock(n,'native',translation=True)
    a=2*np.pi/n;z=torch.arange(n)*a; f=torch.exp(.4*torch.sin(z));u=(-1.)**torch.arange(n)
    q=coords(torch.eye(3)).repeat(n,1);q[:,0]=f**2
    tangent=torch.zeros_like(q);tangent[:,0]=2*f*u
    _,derivative=jvp(residual,(q,),(tangent,))
    area=derivative[:,0]
    limit=.4*torch.cos(z)*u
    size=float(torch.linalg.norm(area)/np.sqrt(n))
    error=float(torch.linalg.norm(area-limit)/np.sqrt(n))
    print(f'{n} sites, alternating strain in transverse rod, native-minus-face area rate '
          f'{size:.8g} RMS; error from analytic limit {error:.6g}',flush=True)
    return error


def nonlinear_rod_flux(n):
    _,residual,lapses=clock(n,'native',translation=True)
    a=2*np.pi/n; z=torch.arange(n)*a
    f=torch.exp(.14*torch.sin(7*z)+.1*torch.cos(4*z))
    q=coords(torch.eye(3)).repeat(n,1); q[:,0]=f**2
    actual=geometric_blocks(q,lapses,a)[0]+residual(q)[:,0]
    angle=(opposite(f)+opposite(f,-1)-2*f).numpy()
    def compact_level(t):
        zero=np.zeros_like(t)
        unitary=np.stack((np.cos(t/2),zero,np.sin(t/2),zero),axis=-1)
        return a*a*density(unitary,np.array([0.,1.,0.]),1,a)
    step=1e-5
    slope=torch.from_numpy((compact_level(angle+step)-compact_level(angle-step))/(2*step))
    target=np.sin(a)/(2*a*a)*((f-opposite(f,-1))*opposite(slope,-1)
                              +(opposite(f)-f)*opposite(slope))
    np.testing.assert_allclose(target,actual,atol=2e-9)
    print('nonlinear native rod flux versus independent pin slopes',
          (actual-target).abs().max().item(),flush=True)


if __name__=='__main__':
    for n in (12,24,48,96):validate(n)
    for n in (16,32,64,96):
        distance_two(n)
        waves(n)
    errors=[alternating(n) for n in (32,64,128,256)]
    assert errors[-1]<.001
    errors=[continuum(n) for n in (32,64,128,256)]
    assert errors[-1]<errors[0]/50
    nonlinear_rod_flux(32)
