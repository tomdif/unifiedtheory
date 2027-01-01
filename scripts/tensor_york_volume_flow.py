"""Unrestricted spatial Fourier test of a Hamiltonian obtained from a volume readout.

The evolution differentiates a positive volume after relaxing one scalar.
Einstein evolution equations are used only for the independent Ricci diagnostic.
Periodic coordinate volume is normalized out of the canonical equations.
"""
import numpy as np
import torch
from scipy.sparse.linalg import LinearOperator, cg


def symbols(inv, dg, einsum):
    first = einsum("...kl,...lji->...kij", inv, dg)
    return (first+first.swapaxes(-1,-2)-einsum("...kl,...ijl->...kij", inv, dg))/2


def curvature(ch, dch, einsum):
    return (einsum("...kijk->...ij", dch)-einsum("...kikj->...ij", dch)
            +einsum("...kkl,...lij->...ij", ch, ch)-einsum("...kil,...lkj->...ij", ch, ch))


class VolumeFlow:
    def __init__(self, n):
        assert n%2 == 1
        self.n = n
        freq = np.fft.fftfreq(n)*n
        self.k = np.stack(np.meshgrid(freq,freq,freq,indexing="ij"),axis=-1)
        self.kt = torch.tensor(self.k)
        self.k2 = np.sum(self.k**2,axis=-1)
        self.axes = (0,1,2)

    def gradient(self, value):
        if isinstance(value,torch.Tensor):
            k = self.kt.reshape((*self.k2.shape, *((1,)*(value.ndim-3)),3))
            return torch.fft.ifftn(torch.fft.fftn(value,dim=self.axes)[...,None]*1j*k,
                                   dim=self.axes).real
        k = self.k.reshape((*self.k2.shape, *((1,)*(value.ndim-3)),3))
        return np.fft.ifftn(np.fft.fftn(value,axes=self.axes)[...,None]*1j*k,axes=self.axes).real

    def divergence(self, vector):
        return np.fft.ifftn(np.sum(1j*self.k*np.fft.fftn(vector,axes=self.axes),axis=-1),
                            axes=self.axes).real

    def seed(self):
        n = self.n
        q = np.broadcast_to(np.eye(3),(n,n,n,3,3)).copy()
        p = np.broadcast_to(np.diag([.41,-.11,-.30]),q.shape).copy()
        xyz = np.meshgrid(*[np.arange(n)*2*np.pi/n]*3,indexing="ij")
        for a,(b,c) in enumerate(((1,2),(2,0),(0,1))):
            # Each wave is independently transverse and traceless on the initial seed.
            field = (.065+.012*a)*np.cos(xyz[a]+.3*a)
            p[...,b,b] += field
            p[...,c,c] -= field
            cross = .043*np.sin(xyz[a]+.71*a)
            p[...,b,c] += cross
            p[...,c,b] += cross
        return q,p

    def relax(self, vol, inv, scalar, shear, time, rate):
        lam = 2*time*time/3
        weight = vol[...,None,None]*inv
        def stiffness(f):
            return -8*self.divergence(np.einsum("...ij,...j->...i",weight,self.gradient(f)))

        def solve(rhs, diagonal):
            shape = vol.shape
            def action(f):
                x = f.reshape(shape)
                return (stiffness(x)+diagonal*x).ravel()
            pre = 8*self.k2+diagonal.mean()
            def precondition(f):
                return np.fft.ifftn(np.fft.fftn(f.reshape(shape))/pre).real.ravel()
            dims = (vol.size,vol.size)
            sol, info = cg(LinearOperator(dims,matvec=action),rhs.ravel(),
                           M=LinearOperator(dims,matvec=precondition),rtol=3e-12,atol=1e-14)
            assert info == 0
            return sol.reshape(shape)

        mean_lam = np.mean(lam)
        scale = max((shear.mean()/mean_lam)**(1/12),(max(-scalar.mean(),0)/mean_lam)**.25)
        phi = np.full(vol.shape,scale)
        for _ in range(12):
            residual = stiffness(phi)+vol*(scalar*phi-shear*phi**-7+lam*phi**5)
            diag = vol*(scalar+7*shear*phi**-8+5*lam*phi**4)
            if np.max(abs(residual))<1e-11:
                break
            phi -= solve(residual,diag)
            assert phi.min()>0
        else:
            raise RuntimeError("Scalar relaxation did not converge")
        adjoint = solve(8*vol*phi**5*rate,diag)
        return phi, adjoint

    def observe(self,time,state,flow=True,rate=1.,variations=False):
        q,p = (torch.tensor(x,requires_grad=flow) for x in state)
        inv = torch.linalg.inv(q)
        vol = torch.linalg.det(q).sqrt()
        ch = symbols(inv,self.gradient(q),torch.einsum)
        ric = curvature(ch,self.gradient(ch),torch.einsum)
        scalar = torch.einsum("...ij,...ij->...",inv,ric)
        product = q@p
        tr = product.diagonal(dim1=-2,dim2=-1).sum(dim=-1)
        shear = (torch.einsum("...ij,...ji->...",product,product)-tr**2/3)/vol**2
        phi, adj = self.relax(*(a.detach().numpy() for a in (vol,inv,scalar,shear)),time,rate)
        lapse = adj/phi
        geom = np.zeros((*phi.shape,4,4))
        geom[...,0,0] = -lapse**2
        geom[...,1:,1:] = state[0]*phi[...,None,None]**4
        if not flow:
            return geom

        # Exact derivative of H=(4/3) sum(vol*phi^6) by implicit differentiation.
        # Hold the relaxed profile and its independently solved adjoint fixed here.
        phi, adj = torch.tensor(phi), torch.tensor(adj)
        dterm = torch.einsum("...i,...ij,...j->...", self.gradient(adj),inv,self.gradient(phi))
        clock, weight = torch.as_tensor(time,dtype=q.dtype),torch.as_tensor(rate,dtype=q.dtype)
        lag = vol*((4/3)*phi**6*weight - 8*dterm
                   - adj*(scalar*phi-shear*phi**-7+(2*clock**2/3)*phi**5))
        d_q, d_p = torch.autograd.grad(lag.sum(), (q,p))
        sym = lambda a: (a+a.swapaxes(-1,-2))/2
        slope = np.stack([sym(d_p.detach().numpy()), -sym(d_q.detach().numpy())])
        if variations:
            clock_derivative = -(4/3)*vol.detach().numpy()*time*phi.numpy()**5*adj.numpy()
            return slope, geom, lapse, clock_derivative
        return slope, geom

    def spacetime_ricci(self, metrics, dt):
        # Independent four-dimensional metric differentiation, with no constraints substituted.
        connections = []
        for k in (1,2,3):
            dg = np.concatenate([((metrics[k+1]-metrics[k-1])/(2*dt))[...,None],
                                 self.gradient(metrics[k])],axis=-1)
            connections.append(symbols(np.linalg.inv(metrics[k]),dg,np.einsum))
        dch = np.concatenate([((connections[2]-connections[0])/(2*dt))[...,None],
                              self.gradient(connections[1])],axis=-1)
        return curvature(connections[1],dch,np.einsum)

    def run(self, steps, gain, seed=None):
        time = -1.25
        dt = .10/steps
        state = np.stack(self.seed() if seed is None else seed)
        initial = state.copy()
        history = []
        for i in range(steps+3):
            slope, geom = self.observe(time,state)
            if i>=steps-2:
                history.append(geom)
            if i==steps:
                motion = np.max(abs(state-initial),axis=(1,2,3,4,5))
            if i==steps+2:
                break
            midpoint = state+gain*dt*slope/2
            slope_mid, _ = self.observe(time+dt/2,midpoint)
            state += gain*dt*slope_mid
            time += dt
        ric = self.spacetime_ricci(history,dt)
        return np.max(abs(ric)), motion

    def curved_rest(self):
        # A rotating anisotropic spatial metric gives a negative scalar-curvature
        # background on the torus. Perturb it in both transverse coordinates.
        x,y,z = np.meshgrid(*[np.arange(self.n)*2*np.pi/self.n]*3,indexing="ij")
        q = np.zeros((*x.shape,3,3))
        r = .59+.017*np.cos(x+2*y)+.012*np.sin(y+z)
        a = z+.014*np.sin(x-y)
        q[...,0,0] = np.cosh(r)+np.sinh(r)*np.cos(2*a)
        q[...,1,1] = np.cosh(r)-np.sinh(r)*np.cos(2*a)
        q[...,0,1] = q[...,1,0] = np.sinh(r)*np.sin(2*a)
        q[...,2,2] = 1.
        state = np.stack([q,np.zeros_like(q)])
        (qdot,pdot), _ = self.observe(-1.25,state)
        ch = symbols(np.linalg.inv(q),self.gradient(q),np.einsum)
        div = (np.einsum("...ijj->...i",self.gradient(pdot))
               + np.einsum("...ijk,...jk->...i",ch,pdot))
        trace = np.einsum("...ij,...ji->...",q,pdot)
        size = np.max(abs(pdot))
        assert np.max(abs(qdot))<1e-12 and size>.1
        return state, size, max(np.max(abs(trace)),np.max(abs(div)))


def main():
    torch.set_num_threads(1)
    errors = []
    for n, steps in ((7,10),(11,16),(15,24)):
        flow = VolumeFlow(n)
        err, motion = flow.run(steps,1.)
        print(f"{n}^3 grid, {steps} steps, max |4D Ricci| {err:.8f}, "
              f"max changes of conformal metric and momentum {motion}",flush=True)
        errors.append(err)
    wrong, _ = VolumeFlow(11).run(16,1.25)
    print(f"Same independent lapse, 25% fast volume clock, max |4D Ricci| {wrong:.8f}")
    assert errors[2]<errors[1]<errors[0]
    assert errors[-1]<wrong/10 and min(motion)>.001
    flow = VolumeFlow(17)
    state, release, violation = flow.curved_rest()
    print(f"Curved rest preparation, max released momentum rate {release:.7f}, "
          f"max trace or divergence of initial rate {violation:.8f}",flush=True)
    assert violation < .001*release
    errors = []
    for steps in (16,32,48):
        err, change = flow.run(steps,1.,seed=state)
        print(f"Curved rest flow at {steps} steps, max |4D Ricci| {err:.7f}, "
              f"metric and momentum motion {change}",flush=True)
        errors.append(err)
    assert errors[-1]<.003 and errors[-1]<errors[0]/5 and min(change)>.001


if __name__=="__main__":
    main()
