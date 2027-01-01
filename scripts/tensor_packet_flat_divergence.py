"""Exact local quadratic certificate for the oriented position-lattice divergence."""

from fractions import Fraction as F
from itertools import combinations

import numpy as np


I=np.eye(3,dtype=object)
half=F(1,2)
n=11
origin=n//2
cyclic=[(0,1,2),(1,2,0),(2,0,1)]


def low(A):
    L=np.tril(A).copy()
    for i in range(3):
        L[i,i]*=half
    return L


def cross(a,b):
    return np.array([a[j]*b[k]-a[k]*b[j] for i,j,k in cyclic],dtype=object)


def shifted(x,i):
    return np.roll(x,-1,axis=0) if i==2 else x


def central(x):
    return (np.roll(x,-1,axis=0)-np.roll(x,1,axis=0))*half


def susceptibility(E):
    # Taylor coefficients in a strain tE at one site; E may include trace.
    e=np.zeros((3,n,3,3),dtype=object)
    e[0]=I
    L=low(E)
    e[1,origin]=L
    e[2,origin]=low(-L@L.T)
    ei=np.zeros_like(e)
    ei[0]=I
    ei[1,origin]=-L
    ei[2,origin]=L@L-e[2,origin]
    dq=np.zeros((n,3,3),dtype=object)
    dq[origin]=E
    dq=central(dq)
    # The centered derivative of the single-site strain lives on the two
    # neighbors, where both the spatial metric and the coframe are identity.
    rot=np.zeros((3,n,3,3),dtype=object)
    for site in range(n):
        for i in range(3):
            gamma=np.array([[half*((i==2)*dq[site,j,k]+(j==2)*dq[site,i,k]-(k==2)*dq[site,i,j])
                             for k in range(3)] for j in range(3)],dtype=object)
            for r in (1,2):
                W=((gamma if r==1 else 0)-(central(e[r])[site] if i==2 else np.zeros_like(I))).T
                rot[r,site,i]=[W[2,1],W[0,2],W[1,0]]
    for r in (1,2):
        rot[r,:,2]=(rot[r,:,2]+shifted(rot[r,:,2],2))*half
    spatial=np.zeros(3,dtype=object)
    side=np.zeros(3,dtype=object)
    for i,j in combinations(range(3),2):
        k=3-i-j
        sign=1 if (i,j,k) in cyclic else -1
        legs=[rot[:,:,i],np.stack([shifted(f,i) for f in rot[:,:,j]]),
              -np.stack([shifted(f,j) for f in rot[:,:,i]]),-rot[:,:,j]]
        for x in range(n):
            y1=sum((leg[1,x] for leg in legs),np.zeros(3,dtype=object))
            y2=sum((leg[2,x] for leg in legs),np.zeros(3,dtype=object))
            y2+=half*sum((cross(l[1,x],r[1,x]) for l,r in combinations(legs,2)),np.zeros(3,dtype=object))
            # d lapse / d epsilon is the integer coordinate at the base end.
            spatial[1]+=sign*(x-origin)*(y1@e[0,x,k])
            spatial[2]+=sign*(x-origin)*(y2@e[0,x,k]+y1@e[1,x,k])
    B=ei[:,:,:,2]
    for i,j,k in cyclic:
        advance=np.stack([shifted(f,i) for f in B])
        for x in range(n):
            r1,r2=rot[1,x,i],rot[2,x,i]
            b1=B[1,x]-advance[1,x]+cross(B[0,x],r1)
            b2=(B[2,x]-advance[2,x]+cross(B[1,x],r1)+cross(B[0,x],r2)
                +half*cross(cross(B[0,x],r1),r1))
            area=cross(e[0,x,j],e[0,x,k])
            da=cross(e[1,x,j],e[0,x,k])+cross(e[0,x,j],e[1,x,k])
            side[1]-=b1@area
            side[2]-=b2@area+b1@da
    return spatial,side


def force_susceptibility(E):
    """Three outgoing rings evaluated at the unit-lapse selected rotation."""
    e=np.zeros((3,n,3,3),dtype=object)
    e[0]=I
    e[1,origin]=low(E)
    e[2,origin]=low(-e[1,origin]@e[1,origin].T)
    rot=np.zeros_like(e)
    for order in (1,2):
        backward=e[order]-np.roll(e[order],1,axis=0)
        for x in range(n):
            force=np.zeros_like(I)
            for i,j,k in cyclic:
                force[i]=(j==2)*backward[x,k]-(k==2)*backward[x,j]
                if order==2:
                    force[i]+=cross(rot[1,x,j],e[1,x,k])-cross(rot[1,x,k],e[1,x,j])
            rot[order,x]=force.T-half*np.trace(force)*I
    P=np.zeros(3,dtype=object)
    for i,j,k in cyclic:
        legs=[rot[:,:,i],np.stack([shifted(f,i) for f in rot[:,:,j]]),
              -np.stack([shifted(f,j) for f in rot[:,:,i]]),-rot[:,:,j]]
        for x in range(n):
            y1=sum((leg[1,x] for leg in legs),np.zeros(3,dtype=object))
            y2=sum((leg[2,x] for leg in legs),np.zeros(3,dtype=object))
            y2+=half*sum((cross(l[1,x],r[1,x]) for l,r in combinations(legs,2)),np.zeros(3,dtype=object))
            P[1]+=(x-origin)*(y1@e[0,x,k])
            P[2]+=(x-origin)*(y2@e[0,x,k]+y1@e[1,x,k])
    return P


def check():
    def variants(E):
        return (*susceptibility(E),force_susceptibility(E))
    trace=variants(I)
    parts=np.array([3*t[1]-4*t[2] for t in trace],dtype=object)
    basis=[]
    for i in range(3):
        for j in range(i,3):
            E=np.zeros_like(I)
            E[i,j]=E[j,i]=1
            basis.append(E)
            value=variants(E)
            # 2 times Taylor coefficient gives a second derivative; the
            # off-diagonal unit basis is (Eij+Eji)/sqrt(2).
            parts += np.array([(8 if i==j else 4)*t[2] for t in value],dtype=object)
    print("Exact coefficients of gradient-lapse response: spatial",parts[0],
          "side",parts[1],"force-selected spatial",parts[2])
    assert tuple(parts)==(0,-2,-6)
    # A quadratic form is fixed by its basis diagonals and mixed coefficients.
    for E in basis+[left+right for left,right in combinations(basis,2)]:
        ports=variants(E)
        old=F(1,4)*E[2,2]*(E[0,0]+E[1,1])
        new=F(1,4)*(E[0,0]*E[1,1]+E[0,0]*E[2,2]+E[1,1]*E[2,2]-3*E[0,1]**2)
        assert [p[1] for p in ports]==[0,0,0]
        assert [p[2] for p in ports]==[0,old,new]


if __name__=="__main__":
    check()
