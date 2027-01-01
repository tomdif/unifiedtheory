"""Independent finite comparisons for WILSON_ONE_SHIFT.md."""
from collections import Counter
from fractions import Fraction as F
import argparse
import json
import os

import numpy as np

if not __debug__:
    raise RuntimeError("Checks require assertions")

counts = Counter()


def near(a, b):
    assert np.allclose(a, b, rtol=3e-10, atol=2e-11), (a, b)


def check_sectors(rng, n, P, D, project):
    # A positive symmetric Markov matrix, covariant under a fixed-point-free
    # half translation and a separate involution representing a center flip.
    N = 4*n
    L = P*D
    I = np.eye(N)
    H = I[np.arange(N) ^ 1]
    J = (I + I[np.arange(N) ^ 2])/2 if project else I
    O = I[np.arange(N) ^ 2]
    x = rng.uniform(0., 1., (N, N))
    A = x@x.T
    A = (A+H@A@H+O@A@O+H@O@A@O@H)/4
    A *= rng.uniform(.018, .1)/np.max(np.sum(A, axis=1))
    Q = I-np.diag(np.sum(A, axis=1))+A
    assert np.min(Q)>0 and np.min(np.linalg.eigvalsh(Q))>.79
    near(J@Q, Q@J)
    near(H@Q, Q@H)
    E, B = J@(I+H)/2, J@(I-H)/2
    s0, s1 = L//4, L//2-D
    power = lambda i: np.linalg.matrix_power(Q, i)
    g, f, K = E@power(s0), B@power(s1), power(D)
    a = np.array([np.trace(E@power(2*s)) for s in range(s0,s1+2*D,D)])
    b = np.array([np.trace(B@power(2*s)) for s in range(s0,s1+2*D,D)])
    assert min(b)>1.e-7 and len(a)==1+P//4
    q = b[-1]/b[-2]*a[0]/a[1]
    assert np.min(np.diff(a[1:]/a[:-1])) > -2.e-10
    assert np.min(np.diff(b[1:]/b[:-1])) > -2.e-10
    assert b[-1]/a[-1] <= q**(P//4)*b[0]/a[0]+1.e-10
    chi = np.trace(J@H@power(L))/np.trace(J@power(L))
    near((1-chi)/(1+chi), b[-1]/a[-1])
    # Reconstruct the three-cut law and condition by summing out the first cut.
    rho = g**2/a[0]
    eta = np.einsum("uy,xu,xy->uxy", g,K,K@g)/a[1]
    near(eta.sum(),1.)
    near(rho.sum(),1.)
    W = f/g
    mean = (eta*W[:,None,:]).sum(axis=0)/eta.sum(axis=0)
    near(mean, (K@f)/(K@g))
    near((mean*eta.sum(axis=0)).sum(),0.)
    near((rho*W).sum(),0.)
    near((eta.sum(axis=0)*mean**2).sum()/(rho*W**2).sum(),q)
    plus, minus = K@np.maximum(f,0.), K@np.maximum(-f,0.)
    near(H@plus,minus)
    omega = (plus*minus).sum()/(plus**2).sum()
    assert 0 < omega < 1
    R = (1-omega)/(1+omega)
    near(R*((plus+minus)**2).sum()/b[-2],b[-1]/b[-2])
    assert 1-chi <= 2*a[0]/a[-1]*R**(P//4)+1.e-10
    c0 = np.linalg.norm(K@(plus+minus))/np.linalg.norm(f)
    C = (b[-1]/b[-2])/c0
    assert 0 < C <= R+1.e-10
    for v in [f,abs(f)]:
        defect = np.linalg.norm(K@(K@v)-c0*v)**2/(c0*c0*b[-2])
        assert defect <= 2*(1-C)+1.e-9
    for k in range(1,P//2):
        before = np.trace(E@power(L-2*k*D))
        after = np.trace(E@power(L+2*k*D))
        assert b[-1]**2 <= before*after*C**(k+1)+1.e-10
        counts["curvature_windows"] += 1
    # Disintegrate the two squared output laws over D+D bridges.
    T = K@K
    def lifted(sign):
        z = np.maximum(sign*f,0.)
        mass = np.einsum('uy,uv,vy->uvy',z,T,z)
        return mass/mass.sum()
    xp,xm = lifted(1.),lifted(-1.)
    bridge = np.einsum('ux,xv->uvx',K,K)/T[:,:,None]
    near(xp.sum(axis=(0,1)),xm.sum(axis=(0,1)))
    near(np.einsum('uvy,uvx->xy',xp,bridge),plus**2/(plus**2).sum())
    near(np.einsum('uvy,uvx->xy',xm,bridge),minus**2/(minus**2).sum())
    near(xp[np.arange(N)^1][:,np.arange(N)^1],xm)
    translated = bridge[np.arange(N)^1][:,np.arange(N)^1]
    assert (xp.sum(axis=2)*np.sqrt(bridge*translated).sum(axis=2)).sum() <= omega+1.e-9
    counts["paired_bridges"] += 1
    counts["three_cut_laws"] += 1
    counts["odd_even_steps"] += P//4
    counts["nontrivial_projections"] += int(project)


def check_complex(rng, n, P, D):
    L = P*D
    E = np.sort(rng.uniform(0., 1.3, n))
    E[0] = 0.
    rng.shuffle(E[1:])
    u = np.exp(2j*np.pi*rng.integers(0,L,n)/L)
    u[0] = 1.
    U = np.diag(u)
    A = rng.normal(size=(n,n))+1j*rng.normal(size=(n,n))
    A *= np.exp(-.4*(E[:,None]+E[None,:]))
    Q = lambda t: np.diag(np.exp(-t*E))
    Z = Q(P).trace()
    p = np.diag(Q(P))/Z
    w = 1
    d = P-2*w
    W = abs(1-u)**2/2
    B = A.conj().T@A
    C = A@A.conj().T
    mult = np.exp(2*w*E)
    X, Y = mult*np.diag(B).real, mult*np.diag(C).real
    for M,x in [(B,X),(C,Y)]:
        for ell in range(2,5):
            assert (2*w+1)*ell <= P
            M1 = np.linalg.matrix_power(Q(.5)@M@Q(.5),ell)
            m = p@(x**ell)
            assert m <= (Q(P-ell*(2*w+1))@M1).trace().real/Z+1.e-7*max(m,1.)
            R = 13.
            assert p@(x*W) <= R*(p@W)+2*m/R**(ell-1)
            counts["column_tests"] += 1
    # Independent recomputation from the trace, with both signs of energy.
    G = np.abs(A)**2/Z
    for t in [0., 1./D, 2., d/2, d-1./D, float(d)]:
        z = Q(d-t)@A.conj().T@Q(t)
        loss = (z@(A-U@A@U.conj().T)).trace().real/Z
        wt = np.exp(-t*E[:,None]-(d-t)*E[None,:])
        near(loss,(G*wt*abs(u[:,None]-u[None,:])**2).sum()/2)
        for r in [.035, .33, .82]:
            bound = 2*(np.exp(-r*t)*(p@X)+np.exp(-r*(d-t))*(p@Y)
                       + np.exp(r*(d-t))*(p@(W*Y))+np.exp(r*t)*(p@(W*X)))
            assert -1.e-10 <= loss <= bound+1.e-10
            counts["signed_delay_tests"] += 1
    # Check each orientation in the transverse estimate on unrelated marks.
    A1 = rng.normal(size=(n,n))+1j*rng.normal(size=(n,n))
    X2 = np.abs(A)**2+np.abs(A1.T)**2
    def weight(t):
        return np.exp(-t*E[:,None]-(d-t)*E[None,:])
    rhs = (X2*(weight(2.)+weight(d-2))).sum()/2
    for t in np.linspace(2,d-2,9):
        lhs = abs((Q(d-t)@A1@Q(t)@A).trace())
        assert lhs <= rhs+1.e-10
        counts["both_orientations"] += 1
    for k in range(1,L//4+2):
        assert p@(abs(u**k-1)**2)/2 <= k*k*(p@W)+1.e-9
        counts["powered_phases"] += 1


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--lean", action="store_true")
    args = parser.parse_args()
    rng = np.random.default_rng(82411)
    for P in [12,16,20,24]:
        for D in [1,2,3,4,5]:
            L = P*D
            for a in range(1,L//2+1):
                k = (L+4*a-1)//(4*a)
                assert L <= 4*k*a <= 2*L
                assert k*min(1,F(a,D)) <= F(P,2)
                counts["integer_displacements"] += 1
            for n in [2,3,4,5]:
                check_complex(rng,n+2,P,D)
                for project in [False,True]:
                    check_sectors(rng,n,P,D,project)
    u, v = F(999,1000), F(4,5)
    q = u**2*(1+v**16)/(1+v**14)*(1+v**8)/(1+v**10)
    assert q > F(1036,1000)
    for p in [0.15,0.05,0.003,0.00001]:
        v0 = np.sqrt([(1-2*p)/2]*2+[p]*2)
        A = np.eye(4)
        A[:2,:2] = .5
        H = np.eye(4)[np.arange(4)^1]
        B = (np.eye(4)-H)/2
        for D in [1,3,8]:
            m = .27
            u0 = np.exp(-m/D)
            Q = u0*A+(1-u0)*np.outer(v0,v0)
            K = np.linalg.matrix_power(Q,D)
            f = B@np.linalg.matrix_power(Q,7*D)
            x,y = K@np.maximum(f,0.), K@np.maximum(-f,0.)
            tau = np.exp(-2*m)
            near((x*y).sum()/(x**2).sum(), (1-tau)*p/(tau+(1-tau)*p))
            near(np.linalg.eigvalsh(Q),[0.,u0,u0,1.])
            counts["rare_state_comparisons"] += 1
    print(json.dumps({"scope":"Finite matrix tests. The Wilson contraction remains open.",
                      "counterexample_ratio":str(q), "counts":dict(counts)},
                     indent=2,sort_keys=True))
    if args.lean:
        import check_wilson_invariant_return as replay
        replay.AUDITS = ("OneShift",)
        replay.verify_lean(os.environ.copy())


if __name__ == "__main__":
    main()
