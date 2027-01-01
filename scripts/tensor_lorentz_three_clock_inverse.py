"""Matrix-free inversion of the full three-torus packet Berry form, using PyTorch."""

from itertools import combinations

import numpy as np
from scipy.sparse.linalg import LinearOperator, gmres
import torch
from torch.func import jvp, vjp

from tensor_lorentz_packet_transport import PAULI
from tensor_lorentz_three_clock import Ports, partials, spatial_shifts, test_data


torch.set_default_dtype(torch.float64)
torch.set_num_threads(1)
pauli = torch.as_tensor(PAULI)
eye = torch.eye(2, dtype=torch.complex128)
sym = []
for i in range(3):
    for j in range(i,3):
        basis = torch.zeros(3,3)
        basis[i,j] = basis[j,i] = 1 if i == j else 2**-.5
        sym.append(basis)
sym = torch.stack(sym)
axes = [(0,1,2),(1,2,0),(2,0,1)]


def tr(x):
    return x.diagonal(dim1=-2,dim2=-1).sum(-1)


def adjugate(x):
    return tr(x)[...,None,None]*eye-x


def rod(v):
    return torch.einsum("...a,aij->...ij",v.to(torch.complex128),pauli)


def group(x):
    r = tr(x@x)[...,None,None]/2
    cos, sinc = torch.ones_like(r), torch.ones_like(r)
    c, s = cos, sinc
    for j in range(1,7):
        c, s = c*r/((2*j)*(2*j-1)), s*r/((2*j)*(2*j+1))
        cos, sinc = cos+c, sinc+s
    return cos*eye+sinc*x


def axial(x):
    return torch.stack([x[...,2,1],x[...,0,2],x[...,1,0]],dim=-1)


def inner(x,y):
    return (x.conj()*y).sum((-1,-2)).real


def gaussian(u,v,g,a):
    t = adjugate(g)
    d = eye+t.mH@t
    det = 2+inner(t,t)
    dinv = adjugate(d)/det[...,None,None]
    center = dinv@(u+t.mH@u)
    wave = (t.mH-eye)@(1j*v)
    h1,h2 = center-u, t@center-u
    logmod = 4*np.log(2)-2*torch.log(det)-(inner(h1,h1)+inner(h2,h2)+inner(wave,dinv@wave))/2
    inc = torch.expm1(logmod+1j*inner(wave,center))
    diag = a*inc.imag
    # Squaring the real and imaginary parts preserves the smooth Hessian at
    # identity return. Autodiff through complex abs uses a zero gradient there.
    off = torch.clamp_min((-2*inc.real-a*a*(inc.real.square()+inc.imag.square()))/4,0)
    gap = a**-4-diag
    # This avoids differentiating sqrt(off) at zero.
    return diag-2*off/(gap+torch.sqrt(gap**2+4*off))


class Lattice:
    def __init__(self, n, cells):
        self.n, self.a = n, 2*np.pi/cells
        self.k = torch.fft.fftfreq(n,1/n)

    def fourier(self, x, i, kind):
        k = self.k
        if kind == "partial":
            factor = (1j*k).clone()
            if self.n%2 == 0:
                factor[self.n//2] = 0
        else:
            factor = torch.exp(1j*kind*self.a*k)
            if self.n%2 == 0:
                factor[self.n//2] = torch.cos(kind*self.a*k[self.n//2])
        shape = [1]*x.ndim
        shape[i] = self.n
        y = torch.fft.ifft(torch.fft.fft(x,dim=i)*factor.reshape(shape),dim=i)
        return y if x.is_complex() else y.real

    def gradient(self,x):
        return torch.stack([self.fourier(x,i,"partial") for i in range(3)],dim=3)

    def fields(self,x):
        q,pi = torch.einsum("s...a,aij->s...ij",x,sym)
        e = torch.linalg.cholesky(q)
        ei = torch.linalg.inv(e)
        qi = ei.mT@ei
        volume = e.diagonal(dim1=-2,dim2=-1).prod(-1)
        K = (tr(q@pi)[...,None,None]*q-2*q@pi@q)/volume[...,None,None]
        dq = self.gradient(q)
        gamma = (dq+dq.transpose(-3,-2)-torch.movedim(dq,-3,-1))@qi[...,None,:,:]/2
        rotation = (ei[...,None,:,:]@(gamma@e[...,None,:,:]-self.gradient(e))).mT
        k = K@ei.mT
        conn = rod((k-1j*axial(rotation))/2)
        log = [self.a*self.fourier(conn[...,i,:,:],i,.5) for i in range(3)]
        tri = torch.tril(2*ei@K@ei.mT)
        tri = tri-torch.diag_embed(tri.diagonal(dim1=-2,dim2=-1))/2
        time_rot = axial((ei@(k-e@tri)).mT)
        return rod(e), ei, log, time_rot

    def berry_channels(self,x):
        rods, _, log, _ = self.fields(x)
        area = torch.stack([-rods[...,j,:,:]@rods[...,k,:,:] for i,j,k in axes])
        return area, torch.stack([group(v) for v in log])

    def energies(self,x,lapses):
        rods, ei, log, time_rot = self.fields(x)
        g = [group(v) for v in log]
        loops = {}
        for i,j in combinations(range(3),2):
            loops[i,j] = (g[i]@group(self.fourier(log[j],i,1))@
                          adjugate(group(self.fourier(log[i],j,1)))@adjugate(g[j]))
        totals = []
        for lapse in lapses:
            boost = (ei@self.gradient(lapse)[...,None])[...,0]
            time = self.a*rod((boost-1j*lapse[...,None]*time_rot)/2)
            d = group(time)
            total = 0
            for i,j,k in axes:
                # Reverse plaquette orientation before exponentiating, using
                # the sorted plaquette convention of the independent readout.
                loop, sign = loops[min(i,j),max(i,j)], 1 if i < j else -1
                total = total+gaussian(sign*lapse[...,None,None]*eye,-rods[...,k,:,:],loop,self.a).mean()
                side = adjugate(g[i])@d@g[i]@adjugate(group(self.fourier(time,i,1)))
                m,n = sorted((j,k))
                sgn = 1 if j < k else -1
                total = total+gaussian(sgn*rods[...,m,:,:],-rods[...,n,:,:],side,self.a).mean()
            totals.append(total/self.a**3)
        return torch.stack(totals)


def solve(n, cells):
    q, pi, ls = test_data(n)
    tensors = torch.as_tensor(np.stack([q,pi]))
    x = torch.einsum("s...ij,aij->s...a",tensors,sym)
    lapse = torch.as_tensor(np.array(ls))
    lattice = Lattice(n,cells)
    energies, back = vjp(lambda z:lattice.energies(z,lapse),x)
    G = torch.stack([back(row)[0] for row in torch.eye(len(ls))]).detach().numpy()*n**3
    # Independent direct 8-real-coordinate Gaussian descendant for the values.
    original = Ports(q,pi,cells)
    np.testing.assert_allclose(energies.detach(), [original.energies(l,partials(l)) for l in ls],
                               atol=1e-6)
    (area, links), pullback = vjp(lattice.berry_channels,x)
    inverse = adjugate(links)
    def apply(v):
        v = torch.from_numpy(v.copy().reshape(x.shape))
        _, (darea, dlink) = jvp(lattice.berry_channels,(x,),(v,))
        ell = inverse@dlink
        # y^T F v = ImTr[ell_v dA_y - ell_y(dA_v + [ell_v,A])]/a.
        cot_area = 1j*ell.mH
        cot_link = -1j*((darea+ell@area-area@ell)@inverse).mH
        return (pullback((cot_area,cot_link))[0]/lattice.a).detach().numpy().ravel()
    def precondition(v):
        vq, vp = v.reshape(x.shape)
        return np.stack((vp,-vq)).ravel()
    dim = x.numel()
    F = LinearOperator((dim,dim),matvec=apply,dtype=float)
    P = LinearOperator((dim,dim),matvec=precondition,dtype=float)
    rng = np.random.default_rng(630)
    u,v = rng.normal(size=(2,dim))
    assert abs(u@apply(v)+v@apply(u)) < 1e-8*np.linalg.norm(u)
    # Separate NumPy group-level readouts under smooth finite changes check
    # both reverse gradients and the full two-form sign, before inversion.
    grid = np.arange(n)*2*np.pi/n
    modes = [np.ones((n,n,n)),np.broadcast_to(np.cos(grid)[:,None,None],(n,n,n)),
             np.broadcast_to(np.sin(grid)[None,:,None],(n,n,n))]
    probes = np.einsum("bsra,rxyz->bsxyza",rng.normal(scale=.17,size=(2,2,3,6)),modes)
    pp,mm = [],[]
    step=1e-5
    for probe in probes:
        dq,dp = np.einsum("s...a,aij->s...ij",probe,sym.numpy())
        pp.append(Ports(q+step*dq,pi+step*dp,cells))
        mm.append(Ports(q-step*dq,pi-step*dp,cells))
        direct=np.array([(pp[-1].energies(l,partials(l))-mm[-1].energies(l,partials(l)))/(2*step)
                         for l in ls])
        np.testing.assert_allclose(direct,G.reshape(len(ls),-1)@probe.ravel()/n**3,atol=8e-6)
    direct_F = original.lagrange_berry(pp,mm,step)[0,1]
    np.testing.assert_allclose(direct_F,probes[0].ravel()@apply(probes[1].ravel())/n**3,atol=1e-6)
    solutions, counts = [], []
    for grad in G:
        hist = []
        sol, flag = gmres(F,grad.ravel(),M=P,rtol=1e-9,restart=22,maxiter=12,
                          callback=hist.append,callback_type="pr_norm")
        assert flag == 0
        solutions.append(sol)
        counts.append(len(hist))
    bracket = G.reshape(len(ls),-1)@np.array(solutions).T/n**3
    np.testing.assert_allclose(bracket,-bracket.T,atol=1e-8)
    inds = np.triu_indices(len(ls),1)
    target = spatial_shifts(q,pi,ls,np.linalg.inv(q))
    err = np.linalg.norm(bracket[inds]-target)/np.linalg.norm(target)
    print(f"{cells} cells per axis, full {dim}-coordinate collocation inverse ({n}^3 quadrature), "
          f"GMRES {counts}, relative shift error {err:.6f}; {bracket[inds]}",flush=True)
    return bracket[inds], target, err


if __name__ == "__main__":
    # Coarse reference with every physical vertex included, including its
    # large finite-spacing error and the increased Krylov iteration cost.
    solve(7,7)
    outputs = [solve(8, cells) for cells in (48,96,192)]
    assert outputs[-1][2] < .4*outputs[0][2]
    refined = [solve(12,cells) for cells in (192,384,768)]
    np.testing.assert_allclose(outputs[-1][0],refined[0][0],atol=5e-6)
    actual, target, err=refined[-1]
    assert err < .006
    extrapolated = 2*actual-refined[-2][0]
    extrap_error=np.linalg.norm(extrapolated-target)/np.linalg.norm(target)
    assert extrap_error < 1e-4
    print(f"two finest mesh sizes, first-order extrapolated relative error {extrap_error:.3g}")
    q,pi,ls=test_data(12)
    qi=np.linalg.inv(q)
    for label, candidate in [("flat",np.eye(3)),("diagonal",qi*np.eye(3))]:
        alternative=spatial_shifts(q,pi,ls,candidate)
        gap=np.linalg.norm(alternative-target)/np.linalg.norm(target)
        assert gap > .14
        print(f"{label} structure function differs from the spatial shift by {100*gap:.2f}%")
