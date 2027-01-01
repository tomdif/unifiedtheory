#!/usr/bin/env python3
"""Finite charged-block controls for WILSON_SYM27_BETA.md.

Construct the Wilson Hessian and the differential of every polar path in
Landau gauge on a rational-flux Bloch cell. No weak-coupling fit is used.
One complex charge suffices for these algebraic tests. The tests are separate
from the limit argument and the leading singular-integral calculation.
"""
import os
for key in ('VECLIB_MAXIMUM_THREADS','OMP_NUM_THREADS','OPENBLAS_NUM_THREADS'):
    os.environ[key]='1'
from itertools import product, permutations, combinations
from pathlib import Path
from math import factorial, pi
from argparse import ArgumentParser
import json
import numpy as np
ROOT=Path(__file__).resolve().parents[1]

def star(A):
    return A.conj().T

def sq(A):
    return star(A)@A

def ld(A):
    return np.linalg.slogdet(A)[1]

def optim(A,B):
    return np.linalg.solve(A,B)

def all_paths(i):
    other=[j for j in range(4) if i!=j]
    for dirs in product((-1,0,1),repeat=3):
        seq=tuple((j,z) for j,z in zip(other,dirs) if z)
        weight=2.**(-3-len(seq))/factorial(len(seq))
        for path in permutations(seq):
            yield weight, path+((i,1),(i,1))+tuple((j,-z) for j,z in path[::-1])

class Cell:
    """Adjoint charge +2, Bloch phases across every full period."""
    def __init__(self,shape,flux,k):
        self.shape=np.array(shape)
        self.pts=list(product(*[range(n) for n in shape]))
        self.N=len(self.pts)
        self.index={x:i for i,x in enumerate(self.pts)}
        self.flux,self.k=flux,np.array(k)
        self.D=np.zeros((4*self.N,self.N),complex)
        for x,j in self.index.items():
            for i in range(4):
                y=list(x)
                y[i]+=1
                iy,z=self.lookup(y)
                self.D[4*j+i,j]-=1
                self.D[4*j+i,iy]+=z*np.exp(2j*self.theta(x,i))

    def theta(self,x,i):
        return self.flux*x[0] if i==1 else 0.

    def lookup(self,x):
        periods,x=np.divmod(x,self.shape)
        return self.index[tuple(x)],np.exp(1j*(periods@self.k))

    def walk(self,x0,seq):
        # In the left frame, vary a path by signed insertions transported
        # through its prefix. A backwards link uses its ending prefix.
        x=list(x0)
        inds,vals=[],[]
        phase=0.
        for i,s in seq:
            if s<0:
                x[i]-=1
                phase-=self.theta(x,i)
            ix,t=self.lookup(x)
            inds.append(4*ix+i)
            vals.append(s*t*np.exp(2j*phase))
            if s>0:
                phase+=self.theta(x,i)
                x[i]+=1
        return inds,np.array(vals),phase

    def hessian(self):
        Q=np.zeros((4*self.N,4*self.N),complex)
        for x in self.pts:
            for i,j in combinations(range(4),2):
                inds,vals,angle=self.walk(x,((i,1),(j,1),(i,-1),(j,-1)))
                T=np.exp(-1j*angle*np.sign(np.arange(4)[None,:]-np.arange(4)[:,None]))
                np.fill_diagonal(T,np.cos(angle))
                assert len(set(inds))==4
                Q[np.ix_(inds,inds)]+=vals.conj()[:,None]*vals[None,:]*T
        return Q

def pair(K,k,B):
    f=Cell([2*K,2,2,2],B/4,k)
    c=Cell([K,1,1,1],B,k)
    roots=[f.index[tuple(2*np.array(x))] for x in c.pts]
    R=np.eye(f.N)[roots]
    P=np.zeros((4*K,4*f.N),complex)
    E=np.zeros((f.N,K),complex)
    free=np.ones(4*f.N,dtype=bool)
    for x,ix in c.index.items():
        y0=2*np.array(x)
        for bits in product((0,1),repeat=4):
            y=y0+bits
            path=tuple((i,1) for i,z in enumerate(bits) if z)
            if path:
                inds,_,ang=f.walk(y0,path)
                free[inds[-1]]=False
            else:
                ang=0.
            E[f.index[tuple(y)],ix]=np.exp(-2j*ang)
        for i in range(4):
            norm=0j
            for w,path in all_paths(i):
                inds,vals,angle=f.walk(y0,path)
                diff=angle-c.theta(x,i)
                norm+=w*np.exp(1j*diff)
                # A charged quaternion multiplied on the right by a phase
                # acquires its negative angle in this complex convention.
                np.add.at(P[4*ix+i],inds,w*vals*np.exp(-1j*diff))
            assert abs(norm.imag)<1.e-13 and norm.real>.2
            P[4*ix+i]/=norm.real
    J=np.delete(np.eye(f.N),roots,axis=1)
    assert free.sum()==49*K
    return f,c,R,P,E,J,free

def test(K,k,B,alpha,m):
    f,c,R,P,E,J,free=pair(K,k,B)
    D,Dc=f.D,c.D
    G,Gc=sq(D),sq(Dc)
    Q=f.hessian()
    X=np.column_stack((J,E))
    Y=np.vstack((star(J),star(E)/4))
    C=star(Y)@Y
    Idc=np.eye(4*K)
    Af=np.eye(4*f.N)
    If=np.eye(f.N)
    pin=np.column_stack((P,-Idc))
    QQ=alpha*sq(pin)
    QQ[:len(Af),:len(Af)]+=Q
    gauge=np.vstack((D@X,Dc@R@X))
    pivot=(Q+alpha*sq(P))[np.ix_(free,free)]
    Qc=alpha*Idc-alpha**2*P[:,free]@optim(pivot,star(P[:,free]))
    H=Q+D@star(D)
    Hc=Qc+Dc@star(Dc)
    gc=J.shape[1]
    n=len(Af)
    L0=np.zeros((f.N,n+len(Idc)),complex)
    L1=L0.copy()
    L0[:,:n]=Y@star(D)
    L1[:gc]=L0[:gc]
    L1[gc:,n:]=star(Dc)
    M0=np.zeros_like(QQ)
    M1=M0.copy()
    M0[:n,:n]=Af/4
    M1[n:,n:]=Idc
    Z0=Y@X/4
    Z1=If.copy()
    Z1[:gc,:gc]=0
    mu=m*m
    def value(t,details=False):
        L=(1-t)*L0+t*L1
        M=(1-t)*M0+t*M1
        Z=(1-t)*Z0+t*Z1
        A=QQ+sq(L)+mu*M
        T=L@gauge+mu*Z
        x=.5*ld(A)-ld(T)
        if not details:
            return x
        ia,it=np.linalg.inv(A),np.linalg.inv(T)
        dL,dM,dZ=L1-L0,M1-M0,Z1-Z0
        raw=np.trace(dL@ia@star(L))+.5*mu*np.trace(dM@ia)-np.trace((dL@gauge+mu*dZ)@it)
        reduced=mu*(np.trace(dL@ia@(star(L)@Z-M@gauge)@it)+.5*np.trace(dM@ia)-np.trace(dZ@it))
        return x,abs(raw.real-reduced.real),np.linalg.eigvalsh(A)[0]
    # The two constant determinants of Y and C cancel. Eliminating v
    # leaves one half log(alpha) for each component of v.
    fine=(.5*ld(H+mu*Af/4)-ld(G+mu*If/4)
          +.5*(ld(G+mu*np.linalg.inv(C)/4)-ld(G+mu*If/4))
          +2*K*np.log(alpha))
    coarse=.5*ld(pivot)+.5*ld(Hc+mu*Idc)-ld(Gc+mu*np.eye(K))
    rows=[value(t,True) for t in (0.,.23,.56,.93,1.)]
    return dict(cells=K,phase=k,flux=B,alpha=alpha,mass=m,
        gauge_free_Hessian=float(np.max(abs(Q@D))),
        covariant_polar=float(np.max(abs(P@D-Dc@R))),
        joint_gauge_kernel=float(np.max(abs(QQ@gauge))),
        schur_gauge_kernel=float(np.max(abs(Qc@Dc))),
        fine_endpoint=float(abs(fine-rows[0][0])),
        coarse_endpoint=float(abs(coarse-rows[-1][0])),
        ward_trace=float(max(r[1] for r in rows)),
        min_link_eigenvalue=float(min(r[2] for r in rows)),
        endpoint_difference=float(fine-coarse))

def main():
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('--write',action='store_true')
    args=parser.parse_args()
    records=[]
    for K,alpha,k in [(1,4.,[.23,.47,.41,-.65]),(3,4.,[.32,.71,2.21,-2.4]),
                      (4,18.,[-1.29,.43,-2.19,2.31]),(6,18.,[.74,1.23,1.27,2.04])]:
        for m in (0.,.2,.65):
            rec=test(K,k,0. if K==1 else 2*pi/K,alpha,m)
            records.append(rec)
            print('%d %4.2f  min %.5g, endpoints %.4g %.4g, Ward %.4g, difference %+.5g' %
               (K,m,rec['min_link_eigenvalue'],rec['fine_endpoint'],rec['coarse_endpoint'],
                rec['ward_trace'],rec['endpoint_difference']))
    keys=['gauge_free_Hessian','covariant_polar','joint_gauge_kernel','schur_gauge_kernel',
          'fine_endpoint','coarse_endpoint','ward_trace']
    maxima={key:max(r[key] for r in records) for key in keys}
    maxima['massless_difference']=max(abs(r['endpoint_difference']) for r in records if r['mass']==0)
    print(maxima)
    if min(r['min_link_eigenvalue'] for r in records)<=0 or max(maxima.values())>5e-10:
        raise ArithmeticError('failed finite control')
    if args.write:
        out=ROOT/'data'/'wilson_sym27_beta.json'
        out.write_text(json.dumps(dict(maxima=maxima,records=records),indent=2)+'\n')

if __name__=='__main__':
    main()
