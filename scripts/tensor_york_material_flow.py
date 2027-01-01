"""Test matter backreaction and two-clock compatibility from derivatives of the relaxed volume."""
import numpy as np
import torch

from tensor_york_volume_flow import VolumeFlow, symbols, curvature


class ScalarFlow(VolumeFlow):
    def __init__(self, n, kinetic=1., spring=1.):
        super().__init__(n)
        self.kinetic = kinetic
        self.spring = spring

    def initial(self):
        q, p = self.seed()
        x = np.broadcast_to((2*np.pi*np.arange(self.n)/self.n)[:,None,None], self.k2.shape)
        field = .32*np.sin(x)
        momentum = np.full_like(field, .45)
        # In this preparation the gravitational and material translation charges cancel.
        p += (momentum*field)[...,None,None]*np.diag([.5,-.25,-.25])
        return q, p, field, momentum

    def read(self, time, state, rate=1.):
        q, p, field, momentum = (torch.tensor(val,requires_grad=True) for val in state)
        inv = torch.linalg.inv(q)
        vol = torch.linalg.det(q).sqrt()
        ch = symbols(inv,self.gradient(q),torch.einsum)
        ric = curvature(ch,self.gradient(ch),torch.einsum)
        scalar = torch.einsum("...ij,...ij->...",inv,ric)
        qp = q@p
        trace = torch.einsum("...ii->...",qp)
        shear = (torch.einsum("...ij,...ji->...",qp,qp)-trace**2/3)/vol**2
        dx = self.gradient(field)
        spring = self.spring*torch.einsum("...i,...ij,...j->...",dx,inv,dx)/2
        kinetic = self.kinetic*(momentum/vol)**2/2
        # These two replacements are the primitive, in log size, of minus the material energy.
        curvature_input, momentum_input = scalar-spring, shear+kinetic
        phi, adj = self.relax(*(a.detach().numpy() for a in (vol,inv,curvature_input,momentum_input)),time,rate)
        lapse = adj/phi
        metric = np.zeros((*phi.shape,4,4))
        metric[...,0,0] = -lapse**2
        metric[...,1:,1:] = state[0]*phi[...,None,None]**4
        phi, adj = torch.tensor(phi), torch.tensor(adj)
        slope_term = torch.einsum("...i,...ij,...j->...",self.gradient(adj),inv,self.gradient(phi))
        lag = vol*((4/3)*phi**6*torch.as_tensor(rate,dtype=q.dtype)-8*slope_term
                   -adj*(curvature_input*phi-momentum_input*phi**-7+(2*torch.as_tensor(time,dtype=q.dtype)**2/3)*phi**5))
        grad = [arr.detach().numpy() for arr in torch.autograd.grad(lag.sum(),(q,p,field,momentum))]
        def sym(t):
            return (t+t.swapaxes(-2,-1))/2
        return (sym(grad[1]),-sym(grad[0]),grad[3],-grad[2]),metric,lapse

    def clock_test(self):
        state = self.initial()
        x = np.broadcast_to((2*np.pi*np.arange(self.n)/self.n)[:,None,None], self.k2.shape)
        ff,g,nf = self.read(-1.25,state)
        hh,_,nh = self.read(-1.25,state,rate=np.sin(x).copy())
        canonical = (np.sum(ff[0]*hh[1]-ff[1]*hh[0],axis=(-1,-2))+ff[2]*hh[3]-ff[3]*hh[2]).mean()
        xi = np.einsum("...ij,...j->...i",np.linalg.inv(g[...,1:,1:]),
                       nf[...,None]*self.gradient(nh)-nh[...,None]*self.gradient(nf))
        flux = np.mean(state[3]*np.sum(self.gradient(state[2])*xi,axis=-1))
        expected = (self.kinetic*self.spring-1)*flux
        print(f"{self.n}³ two-clock bracket, kinetic {self.kinetic:g}, spring {self.spring:g}, "
              f"measured {canonical:.9f}, predicted {expected:.9f}, scalar flux {flux:.7f}",flush=True)
        return abs(canonical-expected), canonical

    def evolve(self, steps):
        state = self.initial()
        x,y,z = np.meshgrid(*[np.arange(self.n)*2*np.pi/self.n]*3,indexing="ij")
        rate = 1+.22*np.cos(x)+.15*np.sin(y)-.1*np.sin(x+z)
        dt = .10/steps
        history, fields = [], []
        def advance(st, velocity, h):
            return tuple(s+h*v for s,v in zip(st,velocity))
        for i in range(steps+3):
            clock = -1.25+i*dt*rate
            vel, metric, _ = self.read(clock,state,rate)
            if i>=steps-2:
                history.append(metric)
                fields.append(state[2].copy())
            if i<steps+2:
                mid,_,_ = self.read(clock+dt*rate/2,advance(state,vel,dt/2),rate)
                state = advance(state,mid,dt)
        ric = self.spacetime_ricci(history,dt)
        currents = []
        for k in (1,2,3):
            grad = np.concatenate([((fields[k+1]-fields[k-1])/(2*dt))[...,None],
                                   self.gradient(fields[k])],axis=-1)
            v = np.sqrt(-np.linalg.det(history[k]))
            currents.append(v[...,None]*np.einsum("...ij,...j->...i",np.linalg.inv(history[k]),grad))
            if k==2:
                source = grad[...,None,:]*grad[...,:,None]/2
                spacetime_vol = v
        box = ((currents[2][...,0]-currents[0][...,0])/(2*dt)
               +self.divergence(currents[1][...,1:]))/spacetime_vol
        errors = np.array([np.max(abs(ric-source)),np.max(abs(box))])
        print(f"{self.n}³ local-clock evolution, maximum |Ricci−½ dχ⊗dχ| {errors[0]:.7f}, "
              f"|□χ| {errors[1]:.7f}, Ricci source {np.max(abs(source)):.5f}",flush=True)
        return errors


if __name__=="__main__":
    torch.set_num_threads(1)
    for kinetic,spring in ((1.,1.),(2.,.5),(1.,1.25)):
        error, bracket = ScalarFlow(13,kinetic,spring).clock_test()
        assert error<3e-5
        if kinetic*spring!=1:
            assert abs(bracket)>.002
    errors = [ScalarFlow(n).evolve(steps) for n,steps in ((9,12),(13,18),(17,28))]
    assert np.all(errors[-1]<errors[0]/3) and max(errors[-1])<.001
