"""Exact compact scalar/vector charge tests and a dressed two-band matter example."""

from itertools import product
from math import comb

import numpy as np
from scipy.sparse import coo_matrix


def shift(u, axis, steps=1):
    return np.roll(u, steps, axis=axis)


def lap(u, axis):
    return shift(u,axis) + shift(u,axis,-1) - 2*u


def scalar_constraint(diagonal):
    result = np.zeros_like(diagonal[0])
    for i, entry in enumerate(diagonal):
        result += shift(sum(lap(entry,j) for j in range(3) if j != i),i,-1)
    return result


def full_stencil_check(prime=5, side=13):
    delta = np.zeros((side,)*3, int)
    delta[0,0,0] = 1
    half = pow(2,-1,prime)
    for axis in range(3):
        seed = delta.copy()
        for _ in range(prime-2):
            seed = shift(seed,axis)-seed
        diagonal = [half*(-1 if j==axis else 1)*shift(shift(seed,axis),j)
                    for j in range(3)]
        target = shift(delta,axis,prime)-delta
        assert not np.any((scalar_constraint(diagonal)-target)%prime)
    for side in (8,12,13,16,23):
        step = pow(side,-1,prime)
        residues = (np.arange(side)*step) % prime
        minimum_support = min(np.count_nonzero((residues+offset)%prime)
                              for offset in range(prime))
        assert minimum_support == side - (side+prime-1)//prime
        print(f"p={prime}, L={side}, minimum occupied planes in projected "
              f"nearest-hop equation {minimum_support}")


def rank_mod(vectors, prime):
    a = np.array(vectors, dtype=int).T % prime
    pivot = 0
    for col in range(a.shape[1]):
        rows = np.flatnonzero(a[pivot:,col])
        if not len(rows):
            continue
        row = pivot+rows[0]
        a[[row,pivot]] = a[[pivot,row]]
        a[pivot] = (a[pivot]*pow(int(a[pivot,col]),-1,prime))%prime
        for j in range(a.shape[0]):
            if j != pivot:
                a[j] = (a[j] - a[j,col]*a[pivot])%prime
        pivot += 1
        if pivot==a.shape[0]:
            break
    return pivot


def vector_moments():
    # Cokernel of the six actual G-adjoint derivative generators through degree two.
    mons = [v for v in product(range(3), repeat=3) if sum(v)<=2]
    basis = [(i,v) for i in range(3) for v in mons]
    shifts = np.eye(3,dtype=int)
    relations = []
    for i in range(3):
        for j in range(i,3):
            for mon in [np.zeros(3,int),*shifts]:
                v = np.zeros(len(basis),int)
                v[basis.index((i,tuple(mon+shifts[j])))] += 1
                v[basis.index((j,tuple(mon+shifts[i])))] += 1
                relations.append(v)
    for prime in (3,5,7):
        assert len(basis)-rank_mod(relations,prime) == 6
    print("Vector charge quotient through degree two has dimension 6 for p=3,5,7")


def dressed_band(prime=3, side=5):
    # One-dimensional scalar reduction with B=(T-1)^2. It differs from the
    # surviving transverse-diagonal Laplacian stencil by a single translation.
    field = np.array(list(product(range(prime),repeat=side)),int)
    nfield = len(field)
    powers = prime**np.arange(side-1,-1,-1)
    sites = np.eye(side,dtype=int)
    bfield = (np.roll(field,2,axis=1)-2*np.roll(field,1,axis=1)+field)%prime
    encoding = np.zeros((side*nfield,side))
    for site in range(side):
        good = np.all(bfield==(sites[site]-sites[0])%prime,axis=1)
        assert good.any()
        encoding[site*nfield:(site+1)*nfield,site] = good/np.sqrt(good.sum())

    def transported(offset, stencil):
        columns = np.arange(side*nfield)
        rows = []
        for x in range(side):
            target = ((field+np.roll(stencil,x))%prime) @ powers
            rows.extend(((x+offset)%side)*nfield+target)
        return coo_matrix((np.ones(len(rows)),(rows,columns)),
                          shape=(len(rows),len(rows))).tocsr()

    seed = sum((-1)**(prime-2-j)*comb(prime-2,j)*sites[j] for j in range(prime-1))
    s = transported(prime,seed)
    matter_shift = np.roll(np.eye(side),prime,axis=0)
    np.testing.assert_allclose(s@encoding,encoding@matter_shift,atol=1e-14)
    # Every dressing supported in a chosen interval of width two fails.
    for x,y in product(range(prime),repeat=2):
        stencil = x*sites[0]+y*sites[1]
        assert not np.any(encoding.T@(transported(1,stencil)@encoding))
    compressed = encoding.T@(s@encoding)
    current = (compressed-compressed.T)/(2j)
    m=.67
    sx=np.array([[0.,1.],[1.,0.]])
    sz=np.diag([1.,-1.])
    h = m*np.kron(np.eye(side),sz)+np.kron(current,sx)
    k=2*np.pi/side
    # Our forward translation has eigenvalue exp(-i p k) on exp(i k x).
    mode = np.exp(1j*k*np.arange(side))/np.sqrt(side)
    proj = np.kron(mode[:,None],np.eye(2))
    energies,u=np.linalg.eigh(proj.conj().T@h@proj)
    v=proj.conj().T@np.kron(-current,sx)@proj
    transition = abs((u.conj().T@v@u)[0,1])**2
    expected = m*m*np.sin(prime*k)**2/(m*m+np.sin(prime*k)**2)
    np.testing.assert_allclose(energies,[-np.hypot(m,np.sin(prime*k)),
                                          np.hypot(m,np.sin(prime*k))],atol=1e-14)
    np.testing.assert_allclose(transition,expected,atol=1e-14)
    print(f"Explicit {side*nfield}-state one-charge/fixed-countercharge carrier, "
          f"light levels ±{energies[1]:.8f}, stress transition squared {transition:.8f}")


if __name__=="__main__":
    full_stencil_check()
    vector_moments()
    dressed_band()
