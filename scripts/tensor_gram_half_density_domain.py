"""Full finite-mesh scalar detector, quantum Gram bracket, and a growing-mode domain test."""

import numpy as np
import torch


def finite_mesh():
    tensor = torch.float64
    grid = [(i,j,k) for i in range(2) for j in range(2) for k in range(2)]
    diff = torch.zeros((3,8,8),dtype=tensor)
    for i,site in enumerate(grid):
        for axis in range(3):
            target = list(site)
            target[axis] = 1-target[axis]
            diff[axis,i,grid.index(tuple(target))] = 1
            diff[axis,i,i] = -1
    basis = torch.zeros((6,3,3),dtype=tensor)
    for i in range(3):
        basis[i,i,i] = 1
    for i,(j,k) in enumerate(((1,2),(0,2),(0,1)),3):
        basis[i,j,k] = basis[i,k,j] = 1/np.sqrt(2)
    generator = torch.Generator().manual_seed(576)
    q = .08*torch.randn((8,6),generator=generator,dtype=tensor)
    q[:,:3] += 1
    q.requires_grad_()
    n = 1+.23*torch.randn(8,generator=generator,dtype=tensor)
    m = 1+.19*torch.randn(8,generator=generator,dtype=tensor)
    metric = torch.einsum("xa,aij->xij",q,basis)
    vol = torch.linalg.det(metric).sqrt()
    inv = torch.linalg.inv(metric)
    gram = torch.einsum("xij,ajk,xkl,bli->xab",metric,basis,metric,basis)
    trace = torch.einsum("xij,aji->xa",metric,basis)
    cometric = 2*(gram-trace[:,:,None]*trace[:,None,:]/2)/vol[:,None,None]
    density = 1/vol.prod()
    inverse_root = torch.diag(1/vol.sqrt())
    lap = inverse_root @ torch.einsum("ika,k,kij,jkb->ab",diff,vol,inv,diff) @ inverse_root
    resolvent = torch.linalg.inv(lap+1.4*torch.eye(8,dtype=tensor))
    measured = -(resolvent @ resolvent).diagonal()
    first,second = n @ measured,m @ measured
    psi = torch.exp(-.12*(q-.27).square().sum())

    def gradient(value, differentiate=True):
        return torch.autograd.grad(value,q,create_graph=differentiate,retain_graph=True)[0]

    def apply_metric(lapse,covector):
        return lapse[:,None]*torch.einsum("xab,xb->xa",cometric,covector)

    def divergence(vector):
        weighted = density*vector
        return sum(gradient(weighted[i,a],False)[i,a] for i in range(8) for a in range(6))/density

    def kinetic(lapse,value):
        return -divergence(apply_metric(lapse,gradient(value)))/2

    direct = kinetic(n,second*psi)-second*kinetic(n,psi)-kinetic(m,first*psi)+first*kinetic(m,psi)
    shift = apply_metric(m,gradient(first))-apply_metric(n,gradient(second))
    derivative = (shift*gradient(psi)).sum()
    half_div = divergence(shift)*psi/2
    residual = abs(float((direct-derivative-half_div).detach()))
    assert residual<1e-11 and abs(float(half_div.detach()))>1e-6
    print(f"8-site, 48-metric-coordinate differential bracket error {residual:.3g},"
          f" half-divergence contribution {float(half_div.detach()):.9f}")


def gaussian_domain():
    for cutoff in (64,512,4096,32768):
        n = np.arange(1,cutoff,dtype=float)
        def norm_squared(log_ratio):
            # log_ratio = log sqrt(c_n/c_{n+1}); expm1 preserves the cancellation.
            sym = (n*np.expm1(log_ratio)-(n+1)*np.expm1(-log_ratio)-1)/2
            return np.dot(sym,sym)/4
        ordinary = norm_squared(3*np.log1p(1/n))
        critical = norm_squared(.5*np.log1p(1/n))
        smooth = norm_squared(1/(np.sqrt(n+1)+np.sqrt(n)))
        assert critical<1e-20
        print(f"K={cutoff:5}, power-law norm²/K {ordinary/cutoff:.8f},"
              f" smooth-field norm²/K² {smooth/cutoff**2:.8f}")
    assert abs(ordinary/cutoff-1.5625)<.002
    assert abs(smooth/cutoff**2-1/32)<.001


def moving_basis():
    def flow(time, x):
        return 2*np.arctan2(np.exp(time)*np.sin(x/2),np.cos(x/2))
    def slope(time, x):
        return np.exp(time)/(np.cos(x/2)**2 + np.exp(2*time)*np.sin(x/2)**2)
    grid = np.linspace(0,2*np.pi,137,endpoint=False)
    s,t = .41,-.28
    carried = flow(t,flow(s,grid))
    direct = flow(t+s,grid)
    strain = slope(t,flow(s,grid))*slope(s,grid)
    np.testing.assert_allclose(strain,slope(t+s,grid),rtol=1e-13)
    for cutoff in (16,128,1024):
        modes = np.arange(1,cutoff+1)
        coefficients = np.sin(7*modes)*np.exp(-np.sqrt(modes))
        field = lambda x: np.sin(x[:,None]*modes) @ coefficients
        assert np.max(abs(field(carried)-field(direct)))<1e-12
    print(f"moving proper-distance chart composition error {np.max(abs(carried-direct)):.3g}")


if __name__ == "__main__":
    finite_mesh()
    gaussian_domain()
    moving_basis()
