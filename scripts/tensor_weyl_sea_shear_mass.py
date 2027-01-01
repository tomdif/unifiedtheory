"""Exact shear-mass splitting and a quantum uniform strain coupled to a Weyl sea."""

from functools import lru_cache
from fractions import Fraction
from math import comb, sqrt

import numpy as np
import sympy as sp
from scipy.sparse import diags, eye, kron
from scipy.sparse.linalg import eigsh
from scipy.optimize import brentq


def certified_splitting(order=96):
    # a,b,c are the squared cosines; p is the squared Weyl frequency.
    a, b, c = sp.symbols("a b c")
    x, y, z = 1 - a, 1 - b, 1 - c
    p = x + y + z
    twice_plus = p * (a**2 * x + b**2 * y) - (a*x - b*y)**2
    twice_cross = p * a*b*(x+y) - 4*a*b*x*y
    terms = sp.Poly(twice_plus - twice_cross, a,b,c).terms()
    binomials = [[comb(m,i) for i in range(m+1)] for m in range(order+1)]

    @lru_cache(None)
    def moment_numerator(shifts, m):
        if len(shifts) == 1:
            k = m + shifts[0]
            return comb(2*k,k)
        return sum(binomials[m][i] * comb(2*(i+shifts[0]), i+shifts[0])
                   * moment_numerator(shifts[1:], m-i) for i in range(m+1))

    exact = Fraction()
    for m in range(order+1):
        moment = sum(Fraction(int(coef)*moment_numerator(tuple(sorted(deg)),m),
                              4**(m+sum(deg))) for deg,coef in terms)
        exact += Fraction((2*m+1)*comb(2*m,m), 12**m) * moment
    assert exact > Fraction(27,200)
    # D_M=exact/(6 sqrt(3)), with sqrt(3)<7/4 and tail error <72/(M+1)^2.
    lower = Fraction(27,200)*Fraction(2,21) - Fraction(72,(order+1)**2)
    assert lower > Fraction(1,200)
    return float(exact)/(6*sqrt(3)), float(lower)


def susceptibilities(n):
    grid = np.pi*(2*np.arange(n)+1)/n
    x,y = np.meshgrid(grid,grid,indexing="ij")
    sx,sy = np.sin(x),np.sin(y)
    cx,cy = np.cos(x),np.cos(y)
    chi = np.zeros(3)
    for z in grid:
        p = np.sqrt(sx*sx+sy*sy+np.sin(z)**2)
        vertices = [(cx*cx*sx, -cy*cy*sy), (cx*cy*sy,cx*cy*sx)]
        for j,(vx,vy) in enumerate(vertices):
            chi[j] += np.mean((vx*vx+vy*vy-(vx*sx+vy*sy)**2/p**2)/(2*p))/n
        chi[2] += np.mean((cx*cx*sx*sx+cy*cy*sy*sy)/(2*p))/n
    return chi


def quantum_mode(copies):
    # One valence fermion per copy at k=(pi/4,pi/4,0). In this basis the
    # common off-diagonal hopping is negative, so the unique finite-grid
    # ground state is permutation symmetric and lies in this Dicke block.
    dx = 0.05
    q = np.arange(-4+dx,4,dx)
    hopping = np.ones(len(q)-1)
    kinetic = diags([-hopping,2*np.ones(len(q)),-hopping],[-1,0,1]) / (2*copies*dx**2)
    count = np.arange(copies+1)
    transitions = np.sqrt((copies-count[:-1])*(count[:-1]+1))
    spin_x = diags([-transitions,-transitions],[-1,1])
    spin_z = diags(2*count-copies)
    stiffness = 0.01
    shear_vertex = 1/(2*sqrt(2))
    total = (kron(kinetic+diags(copies*stiffness*q*q/2),eye(copies+1))
             + kron(eye(len(q)),spin_x)
             + kron(diags(shear_vertex*np.tanh(q)), spin_z))
    _,state = eigsh(total,k=1,which="SA",tol=1e-10,
                    v0=np.ones(total.shape[0]))
    probabilities = np.sum(np.abs(state.reshape(len(q),copies+1))**2,axis=1)
    return np.sum(probabilities[np.abs(q)<0.5])


def balanced_ring(size, order):
    sx, sy = np.sin([0.8, -0.51])
    cx, cy = np.cos([0.8, -0.51])
    vx,vy = cx*cx*sx/sqrt(2), -cy*cy*sy/sqrt(2)
    dz = np.sin(np.pi*(2*np.arange(size)+1)/size)
    w = np.sqrt(sx*sx+sy*sy+dz*dz)
    filt = (1-w*w/3)**order
    shape = (np.roll(np.eye(size),1,axis=0)+np.roll(np.eye(size),-1,axis=0))/2
    insertion = shape*(filt[:,None]+filt[None,:])/2
    ident = np.eye(size)

    def energy(amplitude):
        fx = sx*ident+amplitude*vx*insertion
        fy = sy*ident+amplitude*vy*insertion
        fz = np.diag(dz)
        bosons = np.sum(np.sqrt(np.linalg.eigvalsh(fx@fx+fy@fy+fz@fz)))
        weyl = np.block([[fz, fx-1j*fy],[fx+1j*fy, -fz]])
        return bosons - np.sum(np.abs(np.linalg.eigvalsh(weyl)))/2

    analytic = np.sum(insertion**2*(dz[:,None]-dz[None,:])**2
                      / (w[:,None]*w[None,:]*(w[:,None]+w[None,:])))
    analytic *= (vx*vx+vy*vy)/2
    step = 0.002
    observed = (energy(step)+energy(-step)-2*energy(0))/step**2
    assert abs(observed-analytic)<2e-7 and energy(0.7)>0
    frequency = 0.7
    spin_vertex = np.array([[0,vx-1j*vy],[vx+1j*vy,0]])
    spinors = [np.linalg.eigh([[s,sx-1j*sy],[sx+1j*sy,-s]])[1] for s in dz]
    spectral = analytic
    closed = 0.
    for k,l in zip(*np.nonzero(insertion)):
        gap = w[k]+w[l]
        fermion = abs(spinors[l][:,1].conj() @ spin_vertex @ spinors[k][:,0])**2
        bosons = (sx*vx+sy*vy)**2/(w[k]*w[l])
        factor = insertion[k,l]**2 / (gap**2-frequency**2)
        spectral -= factor * (fermion+bosons) * 2*frequency**2/gap
        closed += factor * (vx*vx+vy*vy) * gap/(2*w[k]*w[l]) * ((dz[k]-dz[l])**2-frequency**2)
    assert abs(spectral-closed)<1e-12
    return observed, analytic


def filtered_coefficients(n, orders):
    # Integrands are unchanged by axis reflections and shifting each component by pi.
    grid = np.pi*(np.arange(n)+0.5)/(2*n)
    x,y = np.meshgrid(grid,grid,indexing="ij")
    sx,sy = np.sin(x),np.sin(y)
    cx,cy = np.cos(x),np.cos(y)
    v2 = (cx**4*sx**2 + cy**4*sy**2)/2
    result = np.zeros((len(orders),3))
    for z in grid:
        p = sx*sx+sy*sy+np.sin(z)**2
        bare = v2/(4*p**1.5)
        longitudinal = cx**2*np.cos(z)**2*np.sin(z)**2/(8*p**1.5)
        for row, order in enumerate(orders):
            weight = (1-p/3)**(2*order)
            inertia = np.mean(bare*weight)/n
            flat_shear = np.mean(longitudinal*weight)*np.cos(z)**2/n
            result[row] += (inertia, inertia*np.cos(z)**2,flat_shear)
    return result


def retarded_pole(n, order, transfer):
    grid = np.pi*(np.arange(n)+0.5)/(2*n)
    x,y,z = np.meshgrid(grid,grid,grid,indexing="ij")
    sx,sy = np.sin(x),np.sin(y)
    base = sx*sx+sy*sy
    z1,z2 = np.sin(z-transfer/2),np.sin(z+transfer/2)
    p1,p2 = base+z1*z1, base+z2*z2
    w1,w2 = np.sqrt(p1),np.sqrt(p2)
    total = w1+w2
    filt = ((1-p1/3)**order + (1-p2/3)**order)/2
    v2 = (np.cos(x)**4*sx**2 + np.cos(y)**4*sy**2)/2
    prefactor = filt**2 * v2 * total / (2*w1*w2)

    def inverse(frequency):
        return np.mean(prefactor*((z1-z2)**2-frequency**2)/(total**2-frequency**2))

    return brentq(inverse,0,np.sin(transfer))/transfer


def rotated_flat_shear(size, amplitude):
    # E(z)=I+e_z e_x^T amplitude·cos(2πz/L). This polar representative
    # changes only F_z, which still commutes with both tangential F's.
    x,y = 0.51,-0.73
    z = np.pi*(2*np.arange(size)+1)/size
    sx,sy = np.sin(x),np.sin(y)
    shape = (np.roll(np.eye(size),1,axis=0)+np.roll(np.eye(size),-1,axis=0))/2
    vertex = np.cos(z)*np.sin(x)*np.cos(x)
    fz = np.diag(np.sin(z))+amplitude*shape*(vertex[:,None]+vertex[None,:])/2
    transverse = (sx-1j*sy)*np.eye(size)
    weyl = np.block([[fz,transverse],[transverse.conj().T,-fz]])
    bosons = np.sum(np.sqrt(np.linalg.eigvalsh(fz@fz+(sx*sx+sy*sy)*np.eye(size))))
    return bosons - np.sum(np.abs(np.linalg.eigvalsh(weyl)))/2


if __name__ == "__main__":
    truncated, lower = certified_splitting()
    print(f"Truncated splitting {truncated:.9f}, certified exact lower bound {lower:.9f}")
    for size in (24,48,96):
        plus,cross,seagull = susceptibilities(size)
        print(f"{size:3d}³ shear susceptibilities {plus:.8f}, {cross:.8f}; "
              f"unimodular contribution {seagull:.8f}")
        assert plus-cross > lower and seagull > 0
    central = [quantum_mode(n) for n in (2,8,24)]
    print("Probability of |Q|<1/2 for 2, 8, 24 quantum copies:",
          ", ".join(f"{p:.8f}" for p in central))
    assert central[0] > central[1] > central[2]
    for order in (0,2):
        measured, expected = balanced_ring(28,order)
        print(f"Balanced finite-ring Hessian {measured:.9f}, Laplacian formula {expected:.9f}")
    orders = [0,8,32,128]
    coefficients = filtered_coefficients(128,orders)
    for order,(inertia,stiffness,flat_shear) in zip(orders,coefficients):
        print(f"Order {order:3d}: I={inertia:.8f}, K/I={stiffness/inertia:.8f}, "
              f"4π²m I={4*np.pi**2*order*inertia:.6f}, m(1−K/I)={order*(1-stiffness/inertia):.6f}, "
              f"pure-gauge/TT stiffness={flat_shear/stiffness:.6f}")
    inertia, stiffness,flat_shear = coefficients[-1]
    assert abs(4*np.pi**2*orders[-1]*inertia-1) < 0.03
    assert abs(orders[-1]*(1-stiffness/inertia)-0.3) < 0.01
    assert abs(flat_shear/stiffness - 0.5) < 0.01
    for i,order in enumerate(orders[:2]):
        speed = retarded_pole(56,order,0.04)
        limiting = sqrt(coefficients[i,1]/coefficients[i,0])
        print(f"Order {order}: pole speed at q=.04 {speed:.7f}, Hessian limit {limiting:.7f}")
        assert abs(speed-limiting)<0.002
    flat_energy = rotated_flat_shear(29,0.8)
    print(f"Finite flat shear after orienting the frame: {flat_energy:.2g}")
    assert abs(flat_energy)<1e-12
