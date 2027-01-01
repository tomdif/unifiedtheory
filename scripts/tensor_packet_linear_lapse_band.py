"""First spatial term of the quantum lapse bracket on the packet tangent band."""

from itertools import combinations

import numpy as np
import torch
from torch.func import vjp

from tensor_lorentz_three_clock import partials, spatial_shifts, test_data
from tensor_lorentz_three_clock_inverse import Lattice, sym


def curvature_directions(lapses, cells):
    n = len(lapses[0])
    x = torch.zeros((2,n,n,n,6))
    x[0] = torch.einsum('ij,aij->a',torch.eye(3),sym)
    model = Lattice(n,cells)
    lapse_tensor = torch.tensor(np.array(lapses))
    _, back = vjp(lambda y:model.energies(y,lapse_tensor),x)
    derivatives = torch.stack([back(v)[0][0] for v in torch.eye(len(lapses))])
    return torch.einsum('l...a,aij->l...ij',n**3*derivatives,sym).numpy()


def value(x):
    return np.sum(x,axis=(-1,-2)).mean()


def kinetic(lapse,p):
    trace = np.trace(p,axis1=-2,axis2=-1)
    return np.mean(lapse*(trace**2-2*np.sum(p*p,axis=(-1,-2))))


def wave(p):
    # A smooth test vector in the finite-dimensional momentum representation.
    return np.exp(-.8*value(p*p)+.43j*np.mean(p[...,0,2]))


def derivative(f,p,direction,step=2e-6):
    return (f(p+step*direction)-f(p-step*direction))/(2*step)


def bracket(lapses,directions,p):
    # q acts by i hbar times a derivative. The test divides by i hbar.
    def left_curvature(i,j):
        return (derivative(lambda v:kinetic(lapses[j],v)*wave(v),p,directions[i])
                -kinetic(lapses[j],p)*derivative(wave,p,directions[i]))
    return np.array([(left_curvature(i,j)-left_curvature(j,i))/wave(p)
                     for i,j in combinations(range(len(lapses)),2)])


def check():
    n = 9
    _,p,lapses = test_data(n)
    flat = np.broadcast_to(np.eye(3),p.shape)
    shift = spatial_shifts(flat,p,lapses,flat)
    hess = np.array([partials(partials(l)) for l in lapses])
    continuum = (hess-np.trace(hess,axis1=-2,axis2=-1)[...,None,None]*np.eye(3))/2
    np.testing.assert_allclose(bracket(lapses,continuum,p),shift,atol=1e-10)
    errors = []
    for cells in [48,96,192,384]:
        measured = curvature_directions(lapses,cells)
        result = bracket(lapses,measured,p)
        error = np.linalg.norm(result-shift)/np.linalg.norm(shift)
        print('Link spacing 2 pi /',cells,'relative six-shift error',error)
        errors.append(error)
    assert errors[-1] < .02 and errors[-1] < .2*errors[0]
    print('Linear spatial shift coefficients',shift)


def check_two_polarizations():
    from tensor_lorentz_three_clock import Ports

    n = 9
    grid = np.arange(n)*2*np.pi/n
    xyz = np.stack(np.meshgrid(grid,grid,grid,indexing='ij'),axis=-1)
    k = np.array([1.,-1.,1.])
    length = np.linalg.norm(k)
    axis = k/length
    right = np.array([1.,1.,0.])/np.sqrt(2)
    up = np.cross(axis,right)
    product = np.outer
    modes = np.array([(product(right,right)-product(up,up))/np.sqrt(2),
                      (product(right,up)+product(up,right))/np.sqrt(2)])
    transverse_trace = (np.eye(3)-product(axis,axis))/np.sqrt(2)
    # Four constraints on six pairs, expressed here in separate q and p slots.
    scalar_row = np.einsum('ij,aij->a',(length**2*np.eye(3)-product(k,k))/2,sym.numpy())
    vector_rows = 2*np.einsum('i,aij->ja',k,sym.numpy())
    np.testing.assert_allclose(vector_rows @ scalar_row,0,atol=1e-14)
    determinant = np.linalg.norm(scalar_row)*np.sqrt(np.linalg.det(vector_rows @ vector_rows.T))
    np.testing.assert_allclose(determinant,2*np.sqrt(2)*length**5)
    np.testing.assert_allclose(transverse_trace.ravel()@modes.reshape(2,-1).T,0,atol=1e-14)
    standing = np.sqrt(2)*np.cos(xyz @ k)
    modes = modes[:,None,None,None,:,:]*standing[None,...,None,None]
    flat = np.broadcast_to(np.eye(3),modes[0].shape)
    lapse = np.ones((n,n,n))
    dl = np.zeros((n,n,n,3))
    J = np.block([[np.zeros((2,2)),np.eye(2)],[-np.eye(2),np.zeros((2,2))]])
    for cells in [48,96,192]:
        def energy(v):
            q = flat+np.einsum('p,p...ij->...ij',v[:2],modes)
            p = np.einsum('p,p...ij->...ij',v[2:],modes)
            return Ports(q,p,cells).energies(lapse,dl)
        step = .0005
        axes = np.eye(4)*step
        H = np.empty((4,4))
        for i,row in enumerate(axes):
            for j,col in enumerate(axes[i:],i):
                H[i,j] = (energy(row+col)-energy(row-col)
                          -energy(-row+col)+energy(-row-col))/(4*step**2)
                H[j,i] = H[i,j]
        target = -np.diag([length**2/4]*2+[4]*2)
        frequencies = np.sort(np.linalg.eigvals(J @ H).imag)[2:]
        print('TT mesh',cells,'two port frequencies',frequencies,'continuum',length)
    np.testing.assert_allclose(H,target,atol=.003)
    np.testing.assert_allclose(frequencies,length,atol=.002)

    # Normalize and compare the vacuum wavefunctions by direct integral.
    from scipy.integrate import quad
    a1,a2 = .1,.1/16
    widths = np.array([a1,a2])*length/4
    measured = quad(lambda u:np.prod(widths/np.pi)**.25*np.exp(-.5*widths.sum()*u*u),
                    -np.inf,np.inf)[0]
    expected = np.sqrt(2*np.sqrt(a1*a2)/(a1+a2))
    np.testing.assert_allclose(measured,expected,atol=1e-12)
    print('One-mode vacuum overlap after sixteenfold refinement',measured)


if __name__ == '__main__':
    check()
    check_two_polarizations()
