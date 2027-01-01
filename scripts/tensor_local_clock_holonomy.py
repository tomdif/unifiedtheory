"""Microscopic local-clock loops, history penalties and exact oscillator transport."""
from math import atan, cos, cosh, pi, sin, sinh, tanh

import numpy as np
from scipy.linalg import eigvalsh, expm, norm


def swap_sites(count, left, right):
    dimension = 1 << count
    target = np.arange(dimension)
    different = ((target >> left) ^ (target >> right)) & 1
    target ^= different*((1 << left) | (1 << right))
    return np.eye(dimension)[:, target]


def exchange_chain(count):
    unit = np.eye(1 << count)
    swaps = [swap_sites(count,j,(j+1)%count) for j in range(count)]
    return unit, swaps, [(unit+s)/2 for s in swaps]


def loop_and_history_test():
    unit, _, ports = exchange_chain(3)
    A,B = ports[:2]
    C = (A@B-B@A)/1j
    for tau in (.7,.1):
        U,V = expm(-1j*tau*A),expm(-1j*tau*B)
        W = U@V@U.conj().T@V.conj().T
        phase = 2*np.arcsin(np.sqrt(3)*sin(tau/2)**2/2)
        result = np.sort(np.angle(np.linalg.eigvals(W)))
        np.testing.assert_allclose(result,[-phase,-phase,0,0,0,0,phase,phase],atol=1e-14)
        clock = np.zeros((4*8,4*8),dtype=complex)
        for j,g in enumerate((unit,unit,unit,W)):
            l,r = slice(8*j,8*(j+1)), slice(8*((j+1)%4),8*((j+1)%4+1))
            clock[l,l] += unit
            clock[r,r] += unit
            clock[r,l] -= g
            clock[l,r] -= g.conj().T
        expected = np.sort(np.ravel(2-2*np.cos((result[:,None]+2*pi*np.arange(4))/4)))
        np.testing.assert_allclose(eigvalsh(clock),expected,atol=2e-14)
    errors = []
    for t in (.1,.05,.025):
        U,V = expm(-1j*t*A),expm(-1j*t*B)
        w = U@V@U.conj().T@V.conj().T
        errors.append(norm(expm(1j*t*t*C)@w-unit,2))
    np.testing.assert_allclose(np.array(errors[:-1])/errors[1:],8,rtol=.01)
    count=4
    unit, _, terms = exchange_chain(count)
    gate = [unit+np.expm1(-.7j)*term for term in terms]
    dimension = len(unit)
    h = np.zeros((dimension*(1<<count),)*2,dtype=complex)
    for mask in range(1<<count):
        for j in range(count):
            if mask & (1<<j):
                continue
            target = mask | (1<<j)
            l,r = slice(dimension*mask, dimension*(mask+1)),slice(dimension*target,dimension*(target+1))
            h[l,l] += unit
            h[r,r] += unit
            h[r,l] -= gate[j]
            h[l,r] -= gate[j].conj().T
    spectrum = eigvalsh(h)
    assert np.count_nonzero(spectrum<1e-12)==count+1
    print(f'four independently controlled ring exchanges, history kernel {count+1}, '
          f'first nonzero eigenvalue {spectrum[count+1]:.10f}; BCH residual ratios '
          f'{np.round(np.array(errors[:-1])/errors[1:],5)}')


def shift_probe():
    count = 7
    unit, swaps, terms = exchange_chain(count)
    curls = [(terms[j]@terms[(j+1)%count]-terms[(j+1)%count]@terms[j])/1j for j in range(count)]
    master = sum(c@c for c in curls)
    exact = (2*sum(unit-s for s in swaps)+sum(unit-swap_sites(count,j,(j+2)%count)
                                               for j in range(count)))/16
    np.testing.assert_allclose(master,exact,atol=1e-14)
    assert np.count_nonzero(eigvalsh(master)<1e-12)==count+1
    q = 2*pi/count
    N,M = np.cos(q*np.arange(count)),np.sin(q*np.arange(count))
    h1,h2 = sum(x*h for x,h in zip(N,terms)),sum(x*h for x,h in zip(M,terms))
    np.testing.assert_allclose((h1@h2-h2@h1)/1j, sin(q)*sum(curls),atol=1e-14)
    for j in range(count):
        k=2*pi*j/count
        wave=np.zeros(len(unit),dtype=complex)
        wave[1<<np.arange(count)] = np.exp(-1j*k*np.arange(count))/np.sqrt(count)
        weight=(4*(1-cos(k))+2*(1-cos(2*k)))/16
        np.testing.assert_allclose(master@wave,weight*wave,atol=1e-14)
        np.testing.assert_allclose(sum(curls)@wave,sin(k)*(1-cos(k))*wave,atol=2e-15)
    print(f'full master-constraint identity dimension {len(unit)}, one-magnon shift gain '
          f'C(k)/sin(k)={1-cos(q):.8f} vs {1-cos(2*q):.8f}')


def oscillator_probe():
    top = 75
    a = np.diag(np.sqrt(np.arange(1,top+1)),1).astype(complex)
    up,down=(a.conj().T@a.conj().T)/2,(a@a)/2
    K0 = np.diag((np.arange(top+1)+.5)/2)
    Ks,Kc=(up+down)/2,(up-down)/(2j)
    np.testing.assert_allclose((K0@Ks-Ks@K0)/1j,Kc,atol=5e-13)
    edge=np.zeros(top+1)
    edge[-2:]=(np.arange(top-1,top+1)+1)*(np.arange(top-1,top+1)+2)/8
    np.testing.assert_allclose((Ks@Kc-Kc@Ks)/1j+K0,np.diag(edge),atol=5e-13)
    u,v=.24,.32
    def matrix(z):
        r=abs(z)
        return np.array([[cosh(r),z/r*sinh(r)],[z.conjugate()/r*sinh(r),cosh(r)]])
    g=matrix(u)@matrix(1j*v)
    angle=np.angle(g[0,0])
    np.testing.assert_allclose(angle,-atan(tanh(u)*tanh(v)))
    coordinate=g[0,1]/g[0,0].conjugate()
    z=np.arctanh(abs(coordinate))*coordinate/abs(coordinate)
    np.testing.assert_allclose(np.linalg.solve(matrix(z),g),np.diag(np.exp(1j*np.array([angle,-angle]))),
                               atol=3e-16)
    squeeze=lambda s:expm(s*up-np.conj(s)*down)
    loop=squeeze(z).conj().T@squeeze(u)@squeeze(1j*v)
    theory=np.diag(np.exp(1j*angle*(np.arange(top+1)+.5)))
    defect=norm((loop-theory)[:,:5],2)
    assert defect<3e-10
    print(f'finite shear-pulse holonomy angle {angle:.10f}, five-level output norm error '
          f'{defect:.3g}; exact spatial bracket defect supported on {np.flatnonzero(edge)}')


if __name__=='__main__':
    loop_and_history_test()
    shift_probe()
    oscillator_probe()
