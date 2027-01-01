"""Recover signed kinetic response from inhomogeneous curvature ports and clock jets."""

import numpy as np
from scipy.linalg import solve_sylvester
import torch
from torch.func import vjp

from tensor_lorentz_three_clock import test_data
from tensor_lorentz_three_clock_inverse import Lattice, sym


basis=sym.numpy()
tracefree=np.array([np.diag([1.,-1,0])/np.sqrt(2),
                    np.diag([1.,1,-2])/np.sqrt(6),
                    basis[1],basis[2],basis[4]])


def columns(x):
    return np.einsum("aij,bij->ab",basis,x)


def square_root(q):
    vals,vectors=np.linalg.eigh(q)
    return (vectors*np.sqrt(vals))@vectors.T


def response(q):
    inverse=np.linalg.inv(q)
    v=np.sqrt(np.linalg.det(q))
    return columns(v/2*(inverse@basis@inverse
                       -np.einsum("ij,rij->r",inverse,basis)[:,None,None]*inverse))


def kin_hessian(q, sign=-1, marks=2, rod=False):
    v=np.sqrt(np.linalg.det(q))
    e=square_root(q)
    shape=np.eye(5)
    if rod:
        triad=e/v**(1/3)
        dtriad=np.array([solve_sylvester(triad,triad,triad@h@triad) for h in tracefree])
        shape=4*np.einsum("aij,bij->ab",dtriad,dtriad)
    def apply(p):
        A=e@p@e
        c=np.linalg.solve(shape,np.einsum("aij,ij->a",tracefree,A))
        updated=np.einsum("a,aij->ij",c,tracefree)+sign*np.trace(A)*np.eye(3)/(3*marks)
        return (4/v)*e@updated@e
    return columns([apply(p) for p in basis])


def lapse_jets(n):
    grid=np.meshgrid(*(3*[2*np.pi*np.arange(n)/n]),indexing="ij")
    return np.array([(1-np.cos(grid[i]) if i==j else np.sin(grid[i])*np.sin(grid[j])/np.sqrt(2))
                     for i in range(3) for j in range(i,3)])


def read_columns(q, cells, jets):
    n=len(q)
    x=torch.zeros((2,n,n,n,6))
    x[0]=torch.from_numpy(np.einsum("...ij,aij->...a",q,basis))
    # Every measured lapse stays positive and equals one at the origin.
    gain=.14
    ls=torch.from_numpy(np.concatenate([np.ones((1,n,n,n)),1+gain*jets]))
    lattice=Lattice(n,cells)
    _,back=vjp(lambda w:lattice.energies(w,ls),x)
    gradients=np.array([back(row)[0].detach().numpy()[0,0,0,0] for row in torch.eye(len(ls))])*n**3
    # The implementation reads +vR/2; this difference is -dV[M] for
    # the convention V=-vR/2 giving positive TT wave energy.
    return (gradients[1:]-gradients[0]).T/gain


def check_tomography():
    n=9
    q,_,_=test_data(n)
    q0=q[0,0,0]
    jets=lapse_jets(n)
    target=response(q0)
    K=kin_hessian(q0)
    np.testing.assert_allclose(K@target,2*np.eye(6),atol=1e-13)
    errors=[]
    for cells in (48,96,192,384):
        w=read_columns(q,cells,jets)
        k=2*np.linalg.inv(w)
        spectrum=np.linalg.eigvalsh((k+k.T)/2)
        error=np.linalg.norm(w-target)/np.linalg.norm(target)
        errors.append(error)
        print(f"curved proper-lapse probe, a=2pi/{cells}: relative port error {error:.7f}, "
              f"inferred kinetic eigenvalue range {spectrum[0]:.5f}..{spectrum[-1]:.5f}")
        assert sum(spectrum<0)==1
    assert errors[-1]<.001 and errors[-1]<errors[0]/7
    for label,k,interval in [("relative",K,(0,.003)),("rod shape",kin_hessian(q0,rod=True),(.12,.18)),
                             ("positive volume",kin_hessian(q0,sign=1),(2,2.4)),
                             ("one negative volume mark",kin_hessian(q0,marks=1),(1,1.2))]:
        err=np.linalg.norm(k@w/2-np.eye(6),ord=2)
        print(f"complete metric-coordinate double commutator, {label}: operator defect {err:.6f}")
        assert interval[0]<err<interval[1]


def check_width():
    # A curved smooth two-parameter family; finite-mode wave packets may
    # localize remaining coordinates conditionally around this family.
    n=7
    q,_,_=test_data(n)
    chol=np.linalg.cholesky(q)
    q0=q[0,0,0]
    S_coords=np.einsum("aij,ij->a",basis,q0)
    jet=np.einsum("a,aijk->ijk",S_coords,lapse_jets(n))[None]
    sig_tau,sig_s=.32,.39
    nodes,weights=np.polynomial.hermite.hermgauss(3)
    expected=np.exp(2*sig_tau**2/9)*(1+2*np.exp(sig_s**2/2))
    previous=None
    for cells in (96,384):
        averages=np.zeros(3)
        for t,wt in zip(nodes,weights):
            for b,wb in zip(nodes,weights):
                tau,s=np.sqrt(2)*np.array([sig_tau*t,sig_s*b])
                Q=np.exp(2*tau/3)*chol@np.diag(np.exp([s,0,-s]))@chol.swapaxes(-1,-2)
                center=Q[0,0,0]
                measured=read_columns(Q,cells,jet)[:,0]
                log_volume_gradient=np.einsum("aij,ij->a",basis,np.linalg.inv(center))/2
                for i,(sign,marks) in enumerate([(-1,2),(1,2),(-1,1)]):
                    averages[i]+=wt*wb/np.pi*(log_volume_gradient@kin_hessian(center,sign,marks)@measured)
        err=abs(averages[0]-expected)
        print(f"finite-width log-volume probe at {cells}: [two signed, two positive, one signed] "
              f"{averages}; continuum {expected:.7f}")
        if previous is not None:
            assert err<previous*.5
        previous=err
    assert err<.004


if __name__=="__main__":
    check_tomography()
    check_width()
