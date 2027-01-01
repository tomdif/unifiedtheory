"""Finite diagnostics for WILSON_SHIFT_DISTANCE.md."""
import json
from fractions import Fraction
import numpy as np
from numpy.polynomial import polynomial as poly

if not __debug__:
    raise RuntimeError("Enable assertions")


def le(x,y):
    assert np.all(np.asarray(x) <= np.asarray(y)+1.e-9), (x,y)


def labels(rng):
    tests = 0
    for d in (8,16,64,256,1024,4096):
        for n in range(1,40):
            if (2*n-1)**2>=d:
                break
            for _ in range(10):
                count = int(rng.integers(1,min(d//2,100)+1))
                a = 2*rng.choice(d//2,count,replace=False)+1
                occupied = (a[:,None]*np.arange(1,2*n,2))%d
                image,mults = np.unique(occupied,return_counts=True)
                le(n*np.sqrt(count)/2,len(image))
                le(mults@mults, 2*n*count**1.5)
                tests += 1
    return tests


def powers(rng):
    tests = 0
    for rank in (1,2,3):
        for _ in range(10):
            n=16
            f = np.linalg.qr(rng.normal(size=(n,rank))+1j*rng.normal(size=(n,rank)))[0]
            T = rng.random((n,n))
            Q = T@T.T
            Q /= np.linalg.norm(Q,2)
            energy = np.real(np.vdot(f,Q@f))
            norm = np.linalg.norm(f,axis=1)
            gram = f@f.conj().T
            scale = norm[:,None]*norm[None,:]
            for k in range(1,7):
                lifted = scale*(gram/scale)**k
                e = np.linalg.eigvalsh(lifted)
                le(-e,0.)
                le(e,1.)
                le(rank-k*k*(rank-energy),np.real(np.sum(lifted*Q)))
                tests+=1
    return tests


def filters():
    assert Fraction(972*8,32768)+Fraction(24**2,32768**2)<Fraction(1,4)
    assert Fraction(96,100)**2*Fraction(61,64)**2-Fraction(1,4)>Fraction(1,2)
    for m in (2,3,4,5,6,8,12,20,32):
        T = [[1],[-1,2]]
        for _ in range(2,m):
            T.append(poly.polysub(poly.polymul([-2,4],T[-1]),T[-2]).tolist())
        c = [m]
        for l in range(1,m):
            c = poly.polyadd(c,2*(m-l)*np.array(T[l]))
        le(np.abs(c).sum()/m**2,7**(m-1))
        x = np.linspace(0,1,1001)[:-1]
        p = ((1-np.cos(m*np.arccos(2*x-1)))/(2*m*m*(1-x)))**2
        le(p,np.minimum(1.,(m*m*(1-x))**-2))
        if m<=5:
            le(np.abs(p-poly.polyval(x,c/m**2)**2),0.)
    return 9


def traces(rng):
    n=24
    N=np.arange(n)
    H=np.roll(np.eye(n),n//2,axis=1)
    tested=0
    for speed in (.004,.03,.12,.2):
        Q = (1-2*speed)*np.eye(n)+speed*(np.roll(np.eye(n),1,axis=1)
                                            +np.roll(np.eye(n),-1,axis=1))
        Q = .99999*Q+.00001/n
        def q(t):
            return np.linalg.matrix_power(Q,t)
        def Z(t):
            return np.trace(q(t))
        for t in (8,16,24,32):
            K=Z(t//2)
            Ht = H@q(t)
            F = np.trace(Ht)
            J = np.maximum(q(t//4)-H@q(t//4),0.)
            B = np.trace((np.eye(n)-H)@q(t//2))/2
            le(abs(np.sum(J*J)-2*B),0.)
            A = np.maximum(q(t)-Ht,0.)
            le(np.maximum(q(2*t)-H@q(2*t),0.),A@A)
            a,f = np.linalg.eigh(A)
            f = np.abs(f[:,-1])
            f = f+H@f
            f /= np.linalg.norm(f)
            S = np.diag((f>=np.sqrt(np.diag(q(t//2)))/(8*np.sqrt(K))).astype(float))
            for u in range(3*t//4,t+1,2):
                D = np.trace(H@J@q(u-t//2)@J)
                G = np.trace(H@q(u)@S@q(u)@S)
                le(D,np.sqrt(2*B*F))
                le(G,8*K**1.5*np.sqrt(max(0,1-a[-1])))
                tested+=1
            for L in (2*t,3*t,4*t):
                U = np.maximum(0.,1-Ht/q(t))
                loss = 1-np.sum(q(t)*q(L-t)*U**2)/Z(L)
                ratio = np.trace(H@q(2*t))/Z(2*t)
                exponent = 2*L/t-3
                le((ratio/2)**exponent*(Z(2*t)/K)**(exponent-1),loss)
                tested+=1
    return tested


if __name__=="__main__":
    rng=np.random.default_rng(9847)
    result = {"labels":labels(rng),"powers":powers(rng),"filters":filters(),
              "small_trace_tests":traces(rng),"seed":9847,
              "scope":"Finite diagnostics only","status":"passed"}
    print(json.dumps(result,sort_keys=True,indent=2))
