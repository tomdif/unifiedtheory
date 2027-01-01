"""Compact extensions and Gaussian block precision on the staggered tensor lattice."""
from itertools import product
from math import factorial

import numpy as np
import scipy.linalg as la
from scipy.special import betainc


def pack(h):
    return np.stack([h[...,0,0],h[...,1,1],h[...,2,2],
                     np.sqrt(2)*h[...,0,1],np.sqrt(2)*h[...,1,2],
                     np.sqrt(2)*h[...,2,0]],axis=-1)


def unpack(v):
    a = np.diag(v[:3]).astype(complex)
    for t,(i,j) in zip(v[3:],[(0,1),(1,2),(2,0)]):
        a[i,j] = a[j,i] = t/np.sqrt(2)
    return a


def frequencies(n):
    k = 2*np.pi*np.fft.fftfreq(n)
    return np.stack(np.meshgrid(k,k,k,indexing="ij"),axis=-1)


def numerator(q,v):
    d = 2*np.sin(q/2)
    ell = np.sum(d*d,axis=-1)
    g = ell[...,None,None]*np.eye(3)-d[...,None]*d[...,None,:]
    phase = np.exp(.5j*(q[...,None]+q[...,None,:]))
    bare = phase.conj()*unpack(v)
    gb = g@bare
    return pack(phase*(gb@g-.5*g*np.trace(gb,axis1=-2,axis2=-1)[...,None,None]))


def mode(q):
    d = 2*np.sin(q/2)
    u,w = la.null_space(d[None,:]).T
    shape = (np.outer(u,u)-np.outer(w,w))/np.sqrt(2)
    return pack(np.exp(.5j*(q[:,None]+q[None,:]))*shape)


def real_stencil(v):
    small = 9
    q = frequencies(small)
    matrix = np.fft.ifftn(numerator(q,v),axes=(0,1,2))
    sparse = []
    for idx in np.ndindex((small,)*3):
        delta = tuple((j+small//2)%small-small//2 for j in idx)
        if la.norm(matrix[idx])>2e-12:
            assert max(map(abs,delta))<=2
            sparse.append((delta,matrix[idx]))
    for degree in product(range(4),repeat=3):
        if sum(degree)<=3:
            moment = sum(np.prod(np.asarray(shift)**degree)*out for shift,out in sparse)
            np.testing.assert_allclose(moment,0,atol=5e-13)
    return sparse


def trial(n,b,q,order):
    v = mode(q)
    sparse = real_stencil(v)
    axis = np.fft.fftfreq(n)*n
    x = np.stack(np.meshgrid(axis,axis,axis,indexing="ij"),axis=-1)
    rad = b+2
    cutoff = np.prod(betainc(6,6,np.clip(2-abs(x)/rad,0,1)),axis=-1)
    z = 1j*(x@q)
    term = z**(order+1)/factorial(order+1)
    sub = term.copy()
    for j in range(order+2,56):
        term = term*z/j
        sub += term
    ell = np.sum(4*np.sin(q/2)**2)
    potential = cutoff*sub/ell**2
    out = np.zeros((n,n,n,6),complex)
    for offset,coefficient in sparse:
        out += np.roll(potential,offset,axis=(0,1,2))[...,None]*coefficient
    if order==4:
        # D on the homogeneous quartic Taylor term is precisely a constant.
        constant = sum(((-1j*(np.asarray(offset)@q))**4/(24*ell**2))*c
                       for offset,c in sparse)
        out += constant
    core = np.max(abs(x),axis=-1)<b+.01
    np.testing.assert_allclose(out[core],(np.exp(z)[...,None]*v)[core],atol=5e-10)
    modes = np.fft.fftn(out,axes=(0,1,2),norm="ortho")
    allq = frequencies(n)
    ell_grid = np.sum(4*np.sin(allq/2)**2,axis=-1)
    # Check exact TT, including phases, independently of the moment calculation.
    for ijk in [(2,1,0),(1,0,3),(-2,1,1)]:
        got = numerator(allq[ijk],modes[ijk])/ell_grid[ijk]**2
        np.testing.assert_allclose(got,modes[ijk],atol=1.5e-9)
    precision = np.sum(2*np.sqrt(ell_grid+n**-4)*np.sum(abs(modes)**2,axis=-1))
    return precision


def restricted_covariance(n,b,q):
    k = frequencies(n)
    ell = np.sum(4*np.sin(k/2)**2,axis=-1)
    w = np.sqrt(n**-4+ell)
    size = np.where(ell==0,1,ell**2)
    blocks = []
    for v in np.eye(6):
        physical = numerator(k,v)/size[...,None]
        physical[0,0,0] = v
        c = v/2+(.5/w[...,None]-.5)*physical
        blocks.append(np.fft.ifftn(c,axes=(0,1,2)).real)
    kernel = np.stack(blocks,axis=-1)
    sites = np.array(list(product(range(-b,b+1),repeat=3)))
    shifts = (sites[:,None,:]-sites[None,:,:])%n
    covariance = kernel[tuple(shifts.transpose(2,0,1))]
    covariance = covariance.transpose(0,2,1,3).reshape(6*len(sites),-1)
    v = (np.exp(1j*(sites@q))[:,None]*mode(q)).ravel()
    return np.vdot(v,la.solve(covariance,v,assume_a="pos")).real


def main():
    for n,b in [(19,1),(23,2),(31,2),(43,3)]:
        q = 2*np.pi*np.array([1,1,0])/n
        precision = restricted_covariance(n,b,q)
        compact = trial(n,b,q,3)
        constant = trial(n,b,q,4)
        assert precision>0 and precision<=min(compact,constant)
        print(f"L={n}, b={b}, direct block precision {precision:.5f}; "
              f"compact trial {compact:.5f}, homogeneous-plus-compact {constant:.5f}")


if __name__=="__main__":
    main()
