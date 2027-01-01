"""Evolve initially separated packets by the spatial contact Hamiltonian."""
import numpy as np
from scipy.integrate import quad, solve_ivp

from tensor_spatial_vacuum_response import diagonal_flow
import torch


CENTER, WIDTH = .9, .55


def profile(u):
    w=(np.asarray(u)-CENTER)/WIDTH
    angle=np.pi*np.clip(w,-1,1)/2
    c,s=np.cos(angle),np.sin(angle)
    value=WIDTH*w*c**8
    first=c**8-4*np.pi*w*c**7*s
    return np.where(abs(w)<1,value,0),np.where(abs(w)<1,first,0)


def prepare(z, amplitude):
    def focus(t, y):
        _, speed=profile(t)
        return [y[1],-y[0]*(amplitude*speed)**2/4]
    radius=solve_ivp(focus,(-4,4),(1.,0.),rtol=2e-12,atol=2e-13,max_step=.025,dense_output=True)
    r1,dr1=radius.sol(-z)
    r2,dr2=radius.sol(z)
    f,df=profile(-z)
    g,dg=profile(z)
    left=np.array([1,1,-1,-1])[:,None]*amplitude
    right=np.array([1,-1,1,-1])[:,None]*amplitude
    p=left*f+right*g
    pt=left*df+right*dg
    a,b=r1*r2*np.exp(p/2),r1*r2*np.exp(-p/2)
    expansion=dr1/r1+dr2/r2
    return np.stack((a,b,np.ones_like(a),a*(expansion+pt/2),b*(expansion-pt/2),np.zeros_like(a)),axis=1)


def d(field,h,order):
    if order==2:
        return (np.roll(field,-1,-1)-np.roll(field,1,-1))/(2*h)
    return ((np.roll(field,2,-1)-np.roll(field,-2,-1))/12+
            2*(np.roll(field,-1,-1)-np.roll(field,1,-1))/3)/h


def flow(state,h,order):
    a,b,c,ka,kb,kc=np.moveaxis(state,1,0)
    az,bz=d(a,h,order),d(b,h,order)
    # These are exact derivatives of the sharp-contact lattice Hamiltonian,
    # after skew summation by parts. No spacetime curvature enters this flow.
    la=d(bz/c,h,order)-kb*kc
    lb=d(az/c,h,order)-kc*ka
    lc=az*bz/(c*c)-ka*kb
    half=(a*la+b*lb+c*lc)/2
    return np.stack((ka,kb,kc,(half-a*la)/(b*c),(half-b*lb)/(a*c),(half-c*lc)/(a*b)),axis=1)


def step(state,h,dt,order):
    first=flow(state,h,order)
    second=flow(state+dt*first/2,h,order)
    third=flow(state+dt*second/2,h,order)
    fourth=flow(state+dt*third,h,order)
    return state+dt*(first+2*second+2*third+fourth)/6


def clock_readings(state,h,amplitude):
    a,b,c,ka,kb,kc=np.moveaxis(state,1,0)
    acc_b,acc_c=np.moveaxis(flow(state,h,4),1,0)[4:]
    az,bz=d(a,h,4),d(b,h,4)
    yy=-acc_b/b-az*bz/(a*b*c**2)+ka*kb/(a*b)
    zz=-acc_c/c-d(az/c,h,4)/(a*c)+ka*kc/(a*c)
    weights=np.array([1,-1,-1,1])/(4*amplitude**2)
    mid=a.shape[-1]//2
    return weights@np.stack((yy[:,mid],zz[:,mid],kc[:,mid]),axis=-1)


def crosscheck_flow():
    n=28
    h=2*np.pi/n
    z=np.arange(n)*h
    scale=np.stack((1+.09*np.cos(z),1+.07*np.sin(2*z),1+.11*np.sin(z)),axis=0)
    boost=np.stack((.09*np.sin(z),.1*np.cos(z),.12*np.sin(2*z)),axis=0)
    state=np.concatenate((scale,boost),axis=0)[None]
    reference=flow(state,h,2)[0]
    area=torch.tensor((np.roll(scale,1,0)*np.roll(scale,-1,0)).T.copy(),requires_grad=True)
    bend=torch.tensor(boost.T.copy(),requires_grad=True)
    de,dk=diagonal_flow(area,bend,h,.0002)
    scale_velocity=scale.T*(np.sum(de.detach().numpy()/area.detach().numpy(),axis=1)[:,None]/2-
                            de.detach().numpy()/area.detach().numpy())
    np.testing.assert_allclose(scale_velocity,reference[:3].T,atol=2e-8)
    np.testing.assert_allclose(dk.detach().numpy(),reference[3:].T,atol=2e-8)


def run(n,amplitude):
    z=np.linspace(-4,4,n,endpoint=False)
    h=8/n
    state=prepare(z,amplitude)
    np.testing.assert_allclose(clock_readings(state,h,amplitude),0,atol=1e-11)
    replies=[]
    now=0.
    for end in (CENTER,1.55):
        steps=int(np.ceil((end-now)/(.35*h)))
        dt=(end-now)/steps
        for _ in range(steps):
            state=step(state,h,dt,4)
        replies.append(clock_readings(state,h,amplitude))
        now=end
    return replies


if __name__=='__main__':
    crosscheck_flow()
    reference=-quad(lambda s:profile(s)[1]**2,CENTER-WIDTH,CENTER+WIDTH,epsabs=2e-12)[0]
    errors=[]
    for n in (128,256,512):
        crossing,after=run(n,.025)
        errors.append(np.linalg.norm(crossing[:2]-[-1.5,1.5]))
        print(f'retarded crossing n={n}: {crossing[:2]}, final longitudinal rod velocity {after[2]:.8f}')
    print(f'continuum mixed velocity {reference:.8f}')
    assert max(abs(crossing[:2]-[-1.5,1.5]))<.012 and errors[-1]<errors[0]/40
    assert abs(after[2]-reference)<.0006
