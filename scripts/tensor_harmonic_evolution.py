"""Evolve the canonical lattice Hamiltonian of the affine-selected action."""

import numpy as np
from scipy.special import jv
import torch


def derivative(x,h):
    def difference(distance):
        return torch.roll(x,-distance,0)-torch.roll(x,distance,0)
    return (45*difference(1)-9*difference(2)+difference(3))/(60*h)


def volume(g):
    return torch.sqrt(-torch.linalg.det(g))


def density(g,v,d):
    # Full ten-component 4D jet; benchmark data depend only on t,z.
    inv = torch.linalg.inv(g)
    zero = torch.zeros_like(v)
    q = torch.stack([v,zero,zero,d],dim=1)
    raised = torch.einsum('nai,nbj,nck,nijk->nabc',inv,inv,inv,q)
    qtrace = torch.einsum('nij,nkij->nk',inv,q)
    ttrace = torch.einsum('nij,nijk->nk',inv,q)
    I1 = (q*raised).sum((1,2,3))
    I2 = (q*raised.transpose(1,2)).sum((1,2,3))
    I3 = torch.einsum('ni,nij,nj->n',qtrace,inv,qtrace)
    I4 = torch.einsum('ni,nij,nj->n',ttrace,inv,ttrace)
    return volume(g)*(-I1/4+I3/8+(I2-I4)/2)


def sym(x):
    return (x+x.transpose(-1,-2))/2


def momentum(g,v,d,create_graph=False):
    return sym(torch.autograd.grad(density(g,v,d).sum(),v,create_graph=create_graph)[0])


def hamiltonian(g,pi,h,corner_weight=0.):
    d = derivative(g,h)
    v0 = torch.zeros_like(g,requires_grad=True)
    shift = momentum(g,v0,d,create_graph=True)
    k = pi-shift
    inv = torch.linalg.inv(g)
    factor = -2/(volume(g)*inv[:,0,0])
    v = factor[:,None,None]*(g@k@g-(k*g).sum((1,2))[:,None,None]*g/2)
    energy = (k*v).sum((1,2))/2-density(g,v0,d)
    if corner_weight:
        fourth = (torch.roll(g,-2,0)-4*torch.roll(g,-1,0)+6*g
                  -4*torch.roll(g,1,0)+torch.roll(g,2,0))/h
        raised = inv@fourth@inv
        trace = (inv*fourth).sum((1,2))
        norm = (raised*fourth).sum((1,2))-trace**2/2
        energy = energy+corner_weight*norm/(2*factor)
    return energy


def rhs(state,h,corner_weight=0.):
    g,pi = (s.detach().requires_grad_() for s in state)
    dg,dp = torch.autograd.grad(hamiltonian(g,pi,h,corner_weight).sum(),(g,pi))
    return torch.stack([sym(dp).detach(),-sym(dg).detach()])


def kasner(t,z):
    # x = X + epsilon*f(t)*cos(Z) is a harmonic spatial coordinate on
    # Kasner when f''+exp(2*(1-p_z)*t)*f=0 in harmonic time t=log(proper time).
    exponents = np.array([-2,3,6])/7
    rate = 1-exponents[2]
    u = np.exp(rate*t)/rate
    f,df = jv(0,u),-jv(1,u)*rate*u
    eps = 0.16
    dx = np.array([-eps*df*np.cos(z),np.ones_like(z),np.zeros_like(z),eps*f*np.sin(z)]).T
    diag = np.diag([-np.exp(2*t),0,np.exp(2*exponents[1]*t),np.exp(2*exponents[2]*t)])
    return diag+np.exp(2*exponents[0]*t)*dx[:,:,None]*dx[:,None,:]


def exact(t,z):
    tiny = 1e-20
    g = torch.tensor(kasner(t,z).real)
    # Bessel evaluation at tiny complex arguments can carry roundoff in its
    # analytic continuation. Use a symmetric high-order real time derivative.
    dt = 0.0002
    v = (kasner(t-2*dt,z)-8*kasner(t-dt,z)+8*kasner(t+dt,z)-kasner(t+2*dt,z))/(12*dt)
    d = torch.tensor(np.imag(kasner(t,z+1j*tiny))/tiny)
    vv = torch.tensor(v,requires_grad=True)
    pi = momentum(g,vv,d).detach()
    return torch.stack([g,pi]),vv.detach()


def evolve(corner_weight):
    final = 0.16
    errors = []
    for n in (12,24,48):
        h = 2*np.pi/n
        z = np.arange(n)*h
        state,_ = exact(0,z)
        target,_ = exact(final,z)
        steps = 24
        dt = final/steps
        for _ in range(steps):
            k1 = rhs(state,h,corner_weight)
            k2 = rhs(state+dt*k1/2,h,corner_weight)
            k3 = rhs(state+dt*k2/2,h,corner_weight)
            k4 = rhs(state+dt*k3,h,corner_weight)
            state += dt*(k1+2*k2+2*k3+k4)/6
        error = float(torch.max(torch.abs(state-target)))
        errors.append(error)
        print(f'Curved harmonic Kasner, corner weight {corner_weight:.5f}, {n:2d} nodes, max metric/momentum error {error:.9g}',flush=True)
    assert errors[1]<errors[0]/20 and errors[2]<errors[1]/16


if __name__=='__main__':
    torch.set_num_threads(1)
    evolve(0.)
    evolve(1/70)
