"""Position-first quantum lapse bracket with all local shape and volume coordinates."""

import numpy as np
from scipy.special import ndtri
from scipy.stats import qmc
import torch
from torch.func import jacrev

from tensor_lorentz_three_clock_inverse import Lattice, sym
from tensor_packet_rotation_force import EPS, quat, read


class PositionLine(Lattice):
    """Two spatial Killing directions, shared position links and local node products."""
    def fourier(self,x,i,kind):
        if i!=2:
            return torch.zeros_like(x) if kind=="partial" else x
        forward=torch.roll(x,-1,dims=i)
        if kind=="partial":
            return (forward-torch.roll(x,1,dims=i))/(2*self.a)
        if kind==.5:
            return (forward+x)/2
        assert kind==1
        return forward

    def potential(self,x,lapses):
        phase=torch.stack((x[None,None],torch.zeros_like(x)[None,None]))
        return -self.energies(phase,lapses[:,None,None])


class ForceLine(PositionLine):
    """Outgoing compact rings at the mean of the independently force-selected pin."""
    single_lapse=False
    def links(self,x):
        rods=torch.linalg.cholesky(matrix(x))
        eps=torch.from_numpy(EPS)
        delta=rods-torch.roll(rods,1,0)
        J=torch.einsum("ik,xkb->xib",eps[:,2],delta)
        mass=torch.einsum("ijk,abc,xkc->xiajb",eps,eps,rods).reshape(-1,9,9)
        step=-torch.linalg.solve(mass,J.flatten(1)).reshape(-1,3,3)
        return rods,step

    def potential(self,x,lapses):
        from tensor_lorentz_three_clock_inverse import adjugate, axes, eye, gaussian, group, rod
        rods,step=self.links(x)
        link=group(-.5j*rod(step))
        next_link=torch.roll(link,-1,0)
        total=0
        for i,j,k in axes:
            W=(link[:,i]@(next_link if i==2 else link)[:,j]@
               adjugate((next_link if j==2 else link)[:,i])@adjugate(link[:,j]))
            amplitude=torch.ones_like(lapses) if self.single_lapse else lapses
            weight=lapses if self.single_lapse else 1
            level=gaussian(amplitude[...,None,None]*eye,-rod(rods[:,k]),W,self.a)
            total=total-(weight*level).mean(-1)
        return total/self.a**3

    def verify(self,x,lapses):
        rods,step=(u.detach().numpy() for u in self.links(x))
        g=quat(step,1)
        neighbors=[g,g,g,np.roll(g,-1,axis=0)]
        vals=[(read(rods,1,self.a,neighbors)*l.numpy()).mean() if self.single_lapse
              else read(rods,l.numpy(),self.a,neighbors).mean() for l in lapses]
        np.testing.assert_allclose(self.potential(x,lapses),vals,atol=5e-12)


def matrix(x):
    return torch.einsum("...a,aij->...ij",x,sym)


def coords(q):
    return torch.einsum("...ij,aij->...a",q,sym)


def kinetic_blocks(q):
    Q=matrix(q)
    tr=coords(Q)
    gram=torch.einsum("xij,ajk,xkl,bli->xab",Q,sym,Q,sym)
    return (4*gram-2*tr[:,:,None]*tr[:,None,:])/torch.sqrt(torch.linalg.det(Q))[:,None,None]


def kin_drift(x):
    # sum_A d_A K^(AB) for the Frobenius-orthonormal coordinates on SPD(3).
    return 3*x/torch.sqrt(torch.linalg.det(matrix(x)))[:,None]


def data(n):
    z=torch.arange(n)*2*np.pi/n
    rng=np.random.default_rng(432)
    harmonics=torch.stack((torch.ones_like(z),torch.cos(z),torch.sin(z),torch.cos(2*z),torch.sin(2*z)),dim=-1)
    q=coords(torch.eye(3))+harmonics@torch.tensor(rng.normal(scale=.055,size=(5,6)))
    lapses=torch.stack((1+.19*torch.sin(z)+.11*torch.cos(2*z),.93+.23*torch.cos(z)-.08*torch.sin(2*z)))
    return z,q,lapses


def geometric(x,ls,d):
    # The derivative of a metric under the shift is twice the symmetrized
    # covariant derivative of alpha=N dM-M dN. Use independent geometry.
    Q=matrix(x)
    qi=torch.linalg.inv(Q)
    alpha=torch.stack((torch.zeros(len(x)),torch.zeros(len(x)),ls[0]*d(ls[1])-ls[1]*d(ls[0])),dim=-1)
    xi=(qi@alpha[...,None])[...,0]
    dQ=torch.stack((torch.zeros_like(Q),torch.zeros_like(Q),d(Q)),dim=1)
    da=torch.stack((torch.zeros_like(alpha),torch.zeros_like(alpha),d(alpha)),dim=1)
    grad=da+da.mT-torch.einsum("xijs,xs->xij",dQ+dQ.transpose(1,2)-torch.movedim(dQ,1,3),xi)
    return coords(grad)


def traces(jac):
    n=jac.shape[0]
    return torch.einsum("xaxa->",jac.reshape(n,6,n,6))


def gaussian_transition(x, drift, jacobian, width=.004):
    """Stein matrix element divided by i*hbar. Remove the known linear part."""
    dimensions=x.numel()
    points=qmc.Sobol(dimensions,scramble=True,seed=719).random_base2(4)
    values=[]
    jacobian=jacobian.reshape(dimensions,dimensions)
    for point in ndtri(points):
        v=torch.from_numpy(point.copy()).reshape_as(x)
        diff=(drift(x+width*v)-drift(x-width*v))/(2*width)
        nonlinear=(v.flatten()@(diff.flatten()-jacobian@v.flatten())).item()
        values.append(nonlinear)
    normalizer=np.sqrt(2*dimensions)
    low,high=[(float(torch.trace(jacobian))+np.mean(values[:end]))/normalizer for end in (8,16)]
    print(f"normalized second-Hermite transition / (i*hbar), width={width:g}: "
          f"{low:+.8f} (8 pairs), {high:+.8f} (16), "
          f"{float(torch.trace(jacobian))/normalizer:+.8f} (zero-width limit)")


def check(n,centered=False,flat=False,force=False,single_lapse=False):
    z,x,ls=data(n)
    if flat:
        x=coords(torch.eye(3)).repeat(n,1)
    model=(ForceLine if force else PositionLine)(n,n)
    if force:
        model.single_lapse=single_lapse
        model.verify(x,ls)
    def deriv(w):
        return (torch.roll(w,-1,0)-torch.roll(w,1,0))/(2*model.a)
    reflection=torch.tensor([-1.,1.,-1.])
    parity=coords(reflection[:,None]*sym*reflection[None,:])
    reversed_sites=(-torch.arange(n))%n
    def V(x):
        forward=model.potential(x,ls)
        if not centered:
            return forward
        return (forward+model.potential(x[reversed_sites]@parity,ls[:,reversed_sites]))/2
    dV=jacrev(V)
    def flow(x):
        g=dV(x)
        source=ls[1,:,None]*g[0]-ls[0,:,None]*g[1]
        return n*(kinetic_blocks(x)@source[...,None])[...,0]
    Y=lambda x:geometric(x,ls,deriv)
    def log_amplitude(x):
        return -.24*torch.mean(torch.sum((x-coords(torch.eye(3)))**2,dim=-1))
    def phase(x):
        return torch.mean((torch.cos(z)[:,None]*x*torch.arange(1.,7.)).sum(dim=-1))
    X,y=flow(x),Y(x)
    jx=jacrev(flow,chunk_size=8)(x)
    jy=jacrev(Y)(x)
    div=traces(jx)
    target_div=traces(jy)
    # The high-mode part cancels between both differentiated wavefunctions
    # when compressing to a common real transverse vacuum.
    fourier=torch.stack((torch.ones_like(z),torch.cos(z),torch.sin(z)),dim=1)
    modes=torch.linalg.qr(fourier).Q
    spatial_projection=modes@modes.T
    low_trace=torch.einsum("xy,xaya->",spatial_projection,jx-jy)
    u,v=jacrev(log_amplitude)(x),jacrev(phase)(x)
    real=(X*u).sum()+div/2
    imag=(X*v).sum()
    targ_real=(y*u).sum()+target_div/2
    targ_imag=(y*v).sum()
    label="force-selected" if force else "prescribed"
    if centered:
        label+=" reflection-averaged"
    if single_lapse:
        label+=" weighted unit ports"
    if flat:
        np.testing.assert_allclose(float(target_div),0,atol=1e-12)
    geometry="flat" if flat else "curved"
    print(f"{n} sites, {label}, {geometry}, shape+volume; relative configuration defect "
          f"{float(torch.linalg.norm(X-y)/torch.linalg.norm(y)):.6g}, "
          f"divs {float(div):+.8f}, {float(target_div):+.8f}; "
          f"18 retained coordinates, trace defect {float(low_trace):+.8f}; "
          f"wave coefficient {float(real):+.8f}{float(imag):+.8f}i vs "
          f"{float(targ_real):+.8f}{float(targ_imag):+.8f}i",flush=True)
    # Independently differentiate both product wavefunctions inside the
    # local second-order generators. No full third/fourth derivative is needed
    # since disjoint-site kinetics commute before spatial reduction.
    if n==7:
        hbar=.7
        amp=lambda q:torch.exp(log_amplitude(q))*torch.cos(phase(q))
        phi=amp(x)
        K=kinetic_blocks(x)
        drift=kin_drift(x)
        Kd=jacrev(kinetic_blocks)(x)
        np.testing.assert_allclose(torch.einsum("xabxa->xb",Kd),drift,atol=3e-13)
        def kinetic(lapse,function):
            gradient=jacrev(function)(x)
            hess=jacrev(jacrev(function),chunk_size=8)(x)
            trace=torch.einsum("xab,xaxb->x",K,hess)+(drift*gradient).sum(-1)
            return -hbar*hbar*n*(lapse*trace).sum()/2
        vals=V(x)
        left=(kinetic(ls[0],lambda q:V(q)[1]*amp(q))-vals[1]*kinetic(ls[0],amp)
             -kinetic(ls[1],lambda q:V(q)[0]*amp(q))+vals[0]*kinetic(ls[1],amp))
        right=hbar*hbar*((X*jacrev(amp)(x)).sum()+div*phi/2)
        np.testing.assert_allclose(left,right,atol=3e-11)
        print(f"direct placement of operators at hbar={hbar}, difference {float(left-right):+.3g}")
        gaussian_transition(x,lambda z:flow(z)-Y(z),jx-jy)
    return float(torch.linalg.norm(X-y)/torch.linalg.norm(y)),float(div-target_div),float(low_trace)


if __name__=="__main__":
    curved=[check(n) for n in (7,17,37,81)]
    increasingly_flat=[check(n,flat=True) for n in (13,25,41,65)]
    a_mean=-.19*.23-2*.11*.08
    assert curved[-1][0]<.022 and curved[-1][1]<-145
    assert abs(increasingly_flat[-1][1]/65**2-a_mean/np.pi)<.0011
    centered=[check(n,centered=True) for n in (11,25,55)]
    assert centered[-1][0]<.006 and centered[-1][1]>1.9
    check(25,centered=True,flat=True)
    force_flat=[check(n,flat=True,force=True) for n in (13,25,41,65)]
    force_curved=[check(n,force=True) for n in (13,25,41,65)]
    assert abs(force_flat[-1][1]/65**2-3*a_mean/np.pi)<.0011
    assert force_curved[-1][0]<.025 and force_curved[-1][1]<-300
    balanced=[check(n,centered=True,force=True,flat=flat,single_lapse=True)
              for flat in (True,False) for n in (13,25,41,65)]
    assert max(abs(v[1]) for v in balanced[:4])<2e-10
    assert balanced[-1][1]>4 and abs(balanced[-1][2])<.0007
