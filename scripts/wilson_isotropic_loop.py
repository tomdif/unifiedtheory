"""Finite-volume checks of a normalized radial determinant and Ward identity.

Reuses the charged Bloch cell stencil from wilson_sym27_beta. Builds the
neutral variation separately. This does not extract a continuum beta function.
"""
import argparse
import json
from math import pi
from itertools import combinations
from pathlib import Path
import numpy as np
from scipy.linalg import lu_factor
from wilson_sym27_beta import pair, Cell, all_paths, sq, star, optim


def ld(A):
    lu,_=lu_factor(A)
    diag=abs(lu.diagonal())
    assert np.isfinite(diag).all() and diag.min()>1.e-13
    return np.log(diag).sum()


if not __debug__:
    raise RuntimeError("Enable assertions")
OUT = Path(__file__).resolve().parents[1] / "data/wilson_isotropic_loop.json"


def neutral(K, k, B, free):
    f = Cell([2*K,2,2,2],0.,k)
    c = Cell([K,1,1,1],0.,k)
    Q = np.zeros((4*f.N,4*f.N),complex)
    for x in f.pts:
        for i,j in combinations(range(4),2):
            seq = ((i,1),(j,1),(i,-1),(j,-1))
            inds,vals,_ = f.walk(x,seq)
            angle = B/4 if (i,j)==(0,1) else 0.
            Q[np.ix_(inds,inds)] += np.cos(angle)*np.outer(np.conj(vals),vals)
    P = np.zeros((4*c.N,4*f.N),complex)
    norms = np.zeros(4*c.N)
    for x,a in c.index.items():
        for i in range(4):
            j=4*a+i
            for weight,seq in all_paths(i):
                # Displacement in the other flux direction before the straight pair.
                p = sum(s for u,s in seq[:len(seq)//2-1] if u==1-i)
                inds,v,_=f.walk(2*np.array(x),seq)
                y = weight*np.cos(p*B/2)
                norms[j] += y
                np.add.at(P[j],inds,y*v)
            P[j] /= norms[j]
    root = np.eye(f.N)[[f.index[tuple(2*np.array(x))] for x in c.pts]]
    E = np.zeros((f.N,K),complex)
    for y,a in f.index.items():
        E[a,c.index[tuple(np.array(y)//2)]] = 1.
    J = np.eye(f.N)[:,~root.sum(axis=0).astype(bool)]
    assert free.sum()==49*K
    return f,c,root,P,E,J,Q,norms


def test(K,k,B,m,real,cvar):
    f,c,R,P,E,J,free = pair(K,k,B)
    norms = np.tile([np.cos(B/4)**2]*2+[1.]*2,K)
    if real:
        f,c,R,P,E,J,Q,actual = neutral(K,k,B,free)
        assert np.max(abs(actual-norms))<1e-13
    else:
        Q=f.hessian()
    D,Dc=f.D,c.D
    G,Gc=sq(D),sq(Dc)
    X=np.column_stack((J,E))
    Y=np.vstack((star(J),star(E)/4))
    C=sq(Y)
    I=np.eye(4*K)
    A0=np.eye(4*f.N)
    If=np.eye(f.N)
    pin=np.column_stack((P,-I))
    r = norms/np.sqrt(cvar+(1-cvar)*norms**2)
    a=12*r
    QQ=star(pin)@(a[:,None]*pin)
    QQ[:len(A0),:len(A0)]+=Q
    gauge=np.vstack((D@X,Dc@R@X))
    p=P[:,free]
    q=Q[np.ix_(free,free)]
    pivot=q+star(p)@(a[:,None]*p)
    polar=q+12*sq(p)
    Qc=np.diag(a)-(a[:,None]*p)@optim(pivot,star(a[:,None]*p))
    K0=12*I-144*p@optim(polar,star(p))
    endpoint = ld(I+K0@np.diag((1/r-1)/12))
    normal = np.log(r).sum()
    diff = ld(pivot)-ld(polar)
    H=Q+D@star(D)
    Hc=Qc+Dc@star(Dc)
    gc=J.shape[1]
    n=len(A0)
    L0=np.zeros((f.N,n+len(I)),complex)
    L1=L0.copy()
    L0[:,:n]=Y@star(D)
    L1[:gc]=L0[:gc]
    L1[gc:,n:]=star(Dc)
    M0=np.zeros_like(QQ)
    M1=M0.copy()
    M0[:n,:n]=A0/4
    M1[n:,n:]=I
    Z0=Y@X/4
    Z1=If.copy()
    Z1[:gc,:gc]=0
    mu=m*m

    def value(t):
        L=(1-t)*L0+t*L1
        M=(1-t)*M0+t*M1
        Z=(1-t)*Z0+t*Z1
        A=QQ+sq(L)+mu*M
        T=L@gauge+mu*Z
        x=.5*ld(A)-ld(T)-normal/2
        ia,it=np.linalg.inv(A),np.linalg.inv(T)
        dL,dM,dZ=L1-L0,M1-M0,Z1-Z0
        raw=np.trace(dL@ia@star(L))+.5*mu*np.trace(dM@ia)-np.trace((dL@gauge+mu*dZ)@it)
        reduced=mu*(np.trace(dL@ia@(star(L)@Z-M@gauge)@it)+.5*np.trace(dM@ia)-np.trace(dZ@it))
        return x,abs(raw.real-reduced.real),np.linalg.eigvalsh(A)[0]

    fine=(.5*ld(H+mu*A0/4)-ld(G+mu*If/4)
          +.5*(ld(G+mu*np.linalg.inv(C)/4)-ld(G+mu*If/4))
          +2*K*np.log(12.))
    coarse=.5*(ld(pivot)-normal)+.5*ld(Hc+mu*I)-ld(Gc+mu*np.eye(K))
    rows=[value(t) for t in (0.,.27,.66,.94,1.)]
    errs = dict(gauge=float(np.max(abs(QQ@gauge))),schur=float(np.max(abs(Qc@Dc))),
                radial=float(abs(diff-normal-endpoint)),fine=float(abs(fine-rows[0][0])),
                coarse=float(abs(coarse-rows[-1][0])),ward=float(max(r[1] for r in rows)))
    if m==0:
        errs.update(massless=float(abs(fine-coarse)))
    minimum=float(min(r[2] for r in rows))
    assert minimum>0 and max(errs.values()) < 1e-9, (K,k,m,real,cvar,minimum,errs)
    return dict(magnetic_cells=K, neutral=real, m=m, c=cvar,
                raw_log_ratio=round(float(diff)/2,8), normalization=round(float(-normal)/2,8),
                residual=round(float(endpoint)/2,8), min_eigenvalue=round(minimum,8)), errs


def main():
    cases=[]
    checks=0
    for K,k in [(3,[.32,.71,2.21,-2.4]),(4,[-1.29,.43,-2.19,2.31]),(6,[.74,1.23,1.27,2.04])]:
        for real in (False,True):
            for m in (0.,.35):
                for c in (1./401.,1.):
                    row,errs=test(K,k,2*pi/K,m,real,c)
                    cases.append(row)
                    checks+=len(errs)
    return dict(absolute_tolerance=1e-9, checks=checks, rows=cases)


if __name__ == "__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    result=main()
    output=json.dumps(result,indent=2,sort_keys=True)+"\n"
    if args.write:
        OUT.write_text(output)
    assert OUT.read_text()==output
    print(result['checks'], "checks on",len(result['rows']),"Bloch sectors and parameters.")
    print(result['rows'][0])
