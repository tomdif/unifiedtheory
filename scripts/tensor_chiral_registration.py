"""Full finite fermion Fock space coupled to an autonomous compact registration."""

import os

# Tiny dense diagonalizations run faster with a single BLAS worker.
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["VECLIB_MAXIMUM_THREADS"] = "1"

import numpy as np
from scipy.linalg import block_diag, eigh


def lowest(matrix, vector=False):
    result = eigh(matrix, subset_by_index=(0,0), eigvals_only=not vector)
    return (result[0][0],result[1][:,0]) if vector else result[0]


def operators(mass):
    # A helicity mode has four Fock states: empty, A, B, fully occupied.
    # Chirality exchange has already made the second copy mirror the first.
    h = block_diag(0.,np.array([[1.,mass],[mass,-1.]]),0.)
    p = np.diag([0.,1.,-1.,0.])
    unit = np.eye(4)
    # Two signed spatial momenta +1,-1, each with |E k|=1.
    hf = np.kron(h,unit)+np.kron(unit,h)
    pf = np.kron(p,unit)-np.kron(unit,p)
    two = np.eye(16)
    return np.kron(hf,two)+np.kron(two,hf),np.diag(np.kron(pf,two)-np.kron(two,pf))


def matrix_identity():
    rng = np.random.default_rng(43)
    unitary = lambda: np.linalg.qr(rng.normal(size=(5,5))+1j*rng.normal(size=(5,5)))[0]
    u,v = unitary(),unitary()
    p = np.diag([-2,-1,0,1,2])
    n = .73
    for s in (np.arange(1.,6.),np.array([0.,0.,.2,.4,.8])):
        x = (u*s)@v.conj().T
        left,right = (u*s)@u.conj().T,(v*s)@v.conj().T
        comm = lambda b:p@b-b@p
        gap = np.linalg.norm(n*x-comm(x))**2-(np.linalg.norm(comm(left))**2+
                                               np.linalg.norm(comm(right))**2)/2
        diff = u.conj().T@p@u-v.conj().T@p@v
        squares = sum(s**2*abs(n-np.diag(diff))**2)
        squares += sum(2*s[i]*s[j]*abs(diff[i,j])**2 for i in range(5) for j in range(i))
        assert abs(gap-squares) < 1e-12


def main():
    matrix_identity()
    mass = .7
    h,p = operators(mass)
    energy,vacuum = lowest(h,vector=True)
    dispersion = np.hypot(1,mass)
    assert abs(energy+4*dispersion) < 1e-13
    assert abs(vacuum@(p*vacuum)) < 2e-14
    variance = vacuum@(p*p*vacuum)
    assert abs(variance-4*mass**2/dispersion**2) < 2e-13
    increment = 4*mass**2/dispersion**3
    for inertia in (.03,.3,3.,30.,1000.,2000.):
        h0 = h+np.diag(p*p/(2*inertia))
        e0,ground = lowest(h0,vector=True)
        # |n|>=8 exceeds max|p|+sqrt(<p²>), hence its strict gap follows
        # directly from the kinetic lower bound and the fast-vacuum trial.
        gaps = []
        for n in range(1,8):
            def en(q):
                return lowest(h+np.diag((q-p)**2/(2*inertia)))
            gaps.append(en(n)-e0)
            assert abs(en(n)-en(-n)) < 2e-12
        assert min(gaps)>0
        assert abs(ground@(p*ground))/inertia < 5e-13
        rms = np.linalg.norm(p*ground)/inertia
        measured = 1/(2*gaps[0])-inertia
        print(f"I={inertia:7.2f} gap to n=1 {gaps[0]:.9f}, "
              f"rms registration speed {rms:.7f}, measured inertia excess {measured:.7f}")
    assert abs(measured-increment) < .001
    assert abs(2*inertia*(e0-energy)-variance) < .003
    for hopping in (.1,3.,50.):
        energies = [lowest(h+np.diag(hopping*(1-np.cos(2*np.pi*(n-p)/5))))
                    for n in range(5)]
        assert min(energies[1:])>energies[0]+1e-8
    print(f"adiabatic spectral inertia {increment:.7f}; cyclic five-site sectors passed")


if __name__=="__main__":
    main()
