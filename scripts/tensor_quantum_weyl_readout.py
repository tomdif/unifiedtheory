"""Number-state ordering filter and a clock readout of a mixed Einstein slab symbol."""

from math import comb, factorial

import numpy as np
import sympy as sp
from scipy import linalg


def weights(cutoff):
    return [(-1)**n*sum(comb(j,n)/2**j for j in range(n,cutoff+1)) for n in range(cutoff+1)]


def check_filter():
    s = sp.symbols('s')
    for N in range(10):
        w = [(-1)**n*sum(sp.binomial(j,n)*sp.Rational(1,2)**j for j in range(n,N+1)) for n in range(N+1)]
        assert sum(abs(v) for v in w)==N+1
        assert sp.expand(sum(v*sp.laguerre(n,s) for n,v in enumerate(w))-
                         sum((s/2)**j/factorial(j) for j in range(N+1)))==0
    print('Ordering filter: exact Laguerre identities and absolute weights through N=9.')


def quadrature_character(capacity,k,l,keep,canonical=False):
    n = np.arange(1,capacity+1)
    off = np.sqrt(n/2) if canonical else np.sqrt(n*(1-(n-1)/capacity)/2)
    vals,basis = linalg.eigh_tridiagonal(np.zeros(capacity+1),off)
    phase = np.exp(1j*np.arctan2(l,k)*np.arange(keep))
    rows = phase[:,None]*basis[:keep]
    return (rows*np.exp(1j*np.hypot(k,l)*vals))@rows.conj().T


def beam_vectors(capacity,physical_dim,number):
    # Only the conserved total-number sections reached by these inputs enter.
    size = physical_dim+number
    assert size<=capacity+1
    vectors = np.zeros((size,size,physical_dim))
    for m in range(physical_dim):
        total = m+number
        a = np.arange(total)
        b = total-a
        hops = np.sqrt((a+1)*(1-a/capacity)*b*(1-(b-1)/capacity))
        generator = np.diag(hops,-1)-np.diag(hops,1)
        column = linalg.expm(np.pi*generator/4)[:,m]
        j = np.arange(total+1)
        vectors[j,total-j,m] = column
    return vectors


def check_mixed_spin_readout():
    # Fourier probes include nonparallel covectors and a phase-sensitive readout.
    probes = [(0.9,1.4,0.32),(1.6,-0.8,-0.57)]
    physical_dim = 4
    target = np.zeros((physical_dim,physical_dim),complex)
    for k,l,theta in probes:
        term = np.exp(1j*theta)*quadrature_character(70,k,l,physical_dim,canonical=True)
        target += (term+term.conj().T)/2
    for capacity in (24,96,384):
        N = 4
        actual = np.zeros_like(target)
        for n,weight in enumerate(weights(N)):
            vectors = beam_vectors(capacity,physical_dim,n)
            size = len(vectors)
            for k,l,theta in probes:
                x = quadrature_character(capacity,np.sqrt(2)*k,0,size)
                y = quadrature_character(capacity,0,-np.sqrt(2)*l,size)
                term = np.exp(1j*theta)*np.einsum('ijm,ia,jb,abn->mn',vectors,x,y,vectors,optimize=True)
                actual += weight*(term+term.conj().T)/2
        error = linalg.norm(actual-target,2)
        if capacity==384:
            assert error<0.016
        print(f'Noncommuting mixed Weyl probes: spin cap {capacity:3d}, compressed block norm error {error:.6g}.')


def slab_symbol(x,y):
    # H=q f e, Pi=p f e, tr(e^2)=1 and integral f^2=1. In this branch
    # v(z)=pq f^2/4. Use two interior nodes of the Dirichlet scalar solve.
    z = np.array([1/3,2/3])
    f = np.sqrt(2)*np.sin(np.pi*z)
    df = np.sqrt(2)*np.pi*np.cos(np.pi*z)
    q,p = 0.25*x,0.25*y
    curvature = q*q*df*df/4
    stress = p*p*f*f+1.5*(p*q*f*f/4)**2
    op = 72*np.array([[2.,-1.],[-1.,2.]])-np.diag(curvature)
    w = np.ones(2)
    for _ in range(8):
        residual = op@w-72-stress*w**-7
        w -= linalg.solve(op+np.diag(7*stress*w**-8),residual)
    assert linalg.norm(op@w-72-stress*w**-7)<1e-12
    return np.sum(curvature*w+stress*w**-7)/3


def check_history():
    cap = 2
    dim = cap+1
    eye = np.eye(dim)
    joint = np.eye(dim**2)
    n = np.arange(1,dim)
    ann = np.diag(np.sqrt(n*(1-(n-1)/cap)),1)
    q,p = (ann+ann.T)/np.sqrt(2),(ann-ann.T)/(1j*np.sqrt(2))
    eigq,bq = linalg.eigh(q)
    eigp,bp = linalg.eigh(p)
    measure = np.kron(bq.conj().T,bp.conj().T)
    hop = np.kron(ann.T,ann)
    beam = linalg.expm((np.pi/4)*(hop-hop.T))
    values = np.diag([slab_symbol(np.sqrt(2)*x,-np.sqrt(2)*y) for x in eigq for y in eigp])
    bound = float(np.max(values))
    blank = np.kron(eye,eye[:,:1])
    steps,readouts = [],[]
    ref = np.zeros((dim,dim),complex)
    for i,weight in enumerate(weights(1)):
        prep = eye.copy()
        prep[[0,i]] = prep[[i,0]]
        local = [np.kron(eye,prep),beam,measure]
        steps.extend(local)
        read = abs(weight)*(values if weight>0 else bound*joint-values)
        readouts.append((len(steps),read))
        at_read = measure@beam@local[0]@blank
        ref += at_read.conj().T@read@at_read
        steps.extend([g.conj().T for g in reversed(local)])
    ticks = len(steps)+1
    size = len(joint)
    h0 = np.zeros((ticks*size,ticks*size),complex)
    slow = np.zeros_like(h0)
    h0[:size,:size] += joint-blank@blank.T
    history = [blank]
    for j,gate in enumerate(steps):
        before,after = slice(j*size,(j+1)*size),slice((j+1)*size,(j+2)*size)
        h0[before,before] += joint/2
        h0[after,after] += joint/2
        h0[after,before] -= gate/2
        h0[before,after] -= gate.conj().T/2
        history.append(gate@history[-1])
    W = np.vstack(history)/np.sqrt(ticks)
    for j,read in readouts:
        sl = slice(j*size,(j+1)*size)
        slow[sl,sl] += ticks*read
    gap = linalg.eigvalsh(h0,subset_by_index=[dim,dim])[0]
    assert gap>0.005 and linalg.norm(h0@W)<1e-13
    assert linalg.norm(W.conj().T@slow@W-ref)<1e-13
    initial = np.array([1.,1j,1.])/np.sqrt(3)
    goal = W@linalg.expm(-1j*ref)@initial
    for b in (2000,20000):
        eig,basis = linalg.eigh(b*h0+slow)
        evolved = basis@(np.exp(-1j*eig)*(basis.conj().T@(W@initial)))
        error = linalg.norm(evolved-goal)
        if b==20000:
            assert error<0.001
        print(f'Mixed slab history: {ticks} ticks, clock gap {gap:.6g}, penalty {b}, unitary discrepancy {error:.4g}.')


if __name__ == '__main__':
    check_filter()
    check_mixed_spin_readout()
    check_history()
