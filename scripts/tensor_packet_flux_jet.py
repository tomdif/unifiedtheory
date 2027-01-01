"""Exact flat shape/scale jet of the reflected three-port unit-lapse force pin."""
from fractions import Fraction as F
from itertools import combinations

import numpy as np

from tensor_packet_flat_divergence import I, half, low, cross, cyclic


pairs=[(0,0),(0,1),(0,2),(1,1),(1,2),(2,2)]
basis=[]
for i,j in pairs:
    E=np.zeros_like(I)
    E[i,j]=E[j,i]=1
    basis.append(E)
w=np.array([1 if i==j else 2 for i,j in pairs],dtype=object)
dual=np.array([m*F(1,int(weight)) for m,weight in zip(basis,w)])
parity=np.array([1,-1,1,1,-1,1],dtype=object)


def density(E):
    # Outgoing loops based at site 0 touch only fields at -1,0,1.
    first=np.array([low(m) for m in E]); second=np.array([low(-m@m.T) for m in first])
    rotation=np.zeros((2,2,3,3),dtype=object)
    for x in (0,1):
        for degree,rods in enumerate((first,second)):
            de=rods[x+1]-rods[x]
            force=np.zeros_like(I)
            for i,j,k in cyclic:
                force[i]=(j==2)*de[k]-(k==2)*de[j]
                if degree:
                    force[i]+=cross(rotation[0,x,j],first[x+1,k])-cross(rotation[0,x,k],first[x+1,j])
            rotation[degree,x]=force.T-half*np.trace(force)*I
    value=[0,0]
    for i,j,k in cyclic:
        legs=[rotation[:,0,i],rotation[:,int(i==2),j],-rotation[:,int(j==2),i],-rotation[:,0,j]]
        linear=sum(v[0] for v in legs)
        quadratic=sum(v[1] for v in legs)+half*sum(cross(l[0],r[0]) for l,r in combinations(legs,2))
        value[0]+=linear[k]
        value[1]+=quadratic[k]+linear@first[1,k]
    return value


def derivatives():
    strains=[]
    for site in range(3):
        for E in basis:
            strain=np.zeros((3,3,3),dtype=object);strain[site]=E
            strains.append(strain)
    first=np.array([density(x) for x in strains],dtype=object)
    grad=first[:,0].reshape(3,6)
    hess=np.empty((18,18),dtype=object)
    for i in range(18):
        hess[i,i]=2*first[i,1]
        for j in range(i):
            v=density(strains[i]+strains[j])[1]-first[i,1]-first[j,1]
            hess[i,j]=hess[j,i]=v
    hess=hess.reshape(3,6,3,6)
    grad=(grad+grad[::-1]*parity)*half
    hess=(hess+hess[::-1,:,::-1,:]*parity[None,:,None,None]*parity[None,None,None,:])*half
    return grad,hess


def kinetics():
    K=np.empty((6,6),dtype=object);dK=np.empty((6,6,6),dtype=object)
    for a,A in enumerate(dual):
        for c,C in enumerate(dual):
            value=4*C-2*np.trace(C)*I
            K[a,c]=np.trace(A@value)
            for b,B in enumerate(basis):
                derivative=(4*(B@C+C@B)-2*np.trace(B@C)*I-2*np.trace(C)*B-half*np.trace(B)*value)
                dK[a,b,c]=np.trace(A@derivative)
    return K,dK


def check():
    grad,hess=derivatives();K,dK=kinetics()
    types=np.array([1,1,0,1,0,-1],dtype=object)
    def block(x,y,N,M,split):
        raw=np.zeros((6,6),dtype=object)
        for l in range(x-1,x+2):
            ix=x-l+1;iy=y-l+1
            if 0<=iy<=2:
                tmp=K@hess[ix,:,iy,:]
                if x==y:
                    tmp+=np.sum(dK*grad[ix][None,None,:],axis=-1)
                raw+=(M(x)*N(l)-N(x)*M(l))*tmp
        def alpha(site):return half*(N(site)*(M(site+1)-M(site-1))-M(site)*(N(site+1)-N(site-1)))
        deriv=half*(int(y==x+1)-int(y==x-1))
        geometric=alpha(x)*deriv
        if split:
            geometric=half*((alpha(x)+alpha(y))*deriv-int(x==y)*half*(alpha(x+1)-alpha(x-1)))
        return raw-np.diag(types*geometric)
    for e in range(2):
        for f in range(e, 4-e):
            def N(i):return i**e
            def M(i):return i**f
            A=np.array([block(0,y,N,M,True) for y in range(-2,3)])
            H=np.array([half*(a0*w[:,None]+block(y,0,N,M,True).T*w[None,:])
                        for a0,y in zip(A,range(-2,3))])
            print('lapse powers',e,f,'largest residual entry',max(abs(A.ravel())),
                  'largest symmetric entry in Frobenius metric',max(abs(H.ravel())))
            if e+f<=2:assert not A.any()
            assert not H.any()
    transverse=np.array([1,0,0,1,0,0],dtype=object)
    assert np.array_equal(grad,np.outer([half,-1,half],transverse))
    print('Linear gradient on h11+h22:',[half,-1,half])
    return block


if __name__=='__main__':
    check()
