"""Exact spot checks of the extra Gram identities in wilson_corner_angular.py."""
from itertools import product
from math import prod
import random
import json
import wilson_corner_angular as a
import wilson_corner_cubature as w


def mul(p,q):
    x,y,z,t=p
    i,j,k,l=q
    return (x*i-y*j-z*k-t*l,x*j+y*i+z*l-t*k,x*k-y*l+z*i+t*j,x*l+y*k-z*j+t*i)


def rev(q):return (q[0],-q[1],-q[2],-q[3])


def dot(x,y):return sum(i*j for i,j in zip(x,y))


def outer(x,y):return [[i*j for j in y] for i in x]


def quad(M,x):return sum(c*dot(row,x) for c,row in zip(x,M))


def tensor(q):
    V={p:mul(q[p[0]],rev(q[p[1]]))[1:] for p in w.SPINS}
    ans=[]
    for values in w.matrix():
        y=[sum(c*V[p][j] for c,p in zip(values,w.SPINS)) for j in range(3)]
        ans.append(outer(y,y))
    # Contract direct derivatives on each of the three imaginary directions.
    M=[[0]*3 for _ in range(3)]
    for e in ((0,1,0,0),(0,0,1,0),(0,0,0,1)):
        jac=[[0]*3 for _ in range(8)]
        for (i,j),c in zip(w.SPINS,w.F):
            for k,r in enumerate(mul(mul(q[i],e),rev(q[j]))[1:]):
                jac[i][k]+=c*r
                jac[j][k]-=c*r
        for i in range(8):
            for k in range(3):
                for l in range(3):
                    M[k][l]+=jac[i][k]*(7*jac[i][l]-jac[i^1][l])
    ans.append(M)
    out=[]
    for mat in ans:
        t=sum(mat[j][j] for j in range(3))
        out.append([t,t*t]+[quad(mat,V[v]) for v in w.INNER])
    return out


def main():
    rng=random.Random(982571)
    sys=list(a.pieces())
    n=11
    grid=[x for x in product(range(-n,n+1),repeat=4) if dot(x,x)==n*n]
    count=0
    for k in range(12):
        q=rng.sample(grid,8)
        G={p:dot(q[p[0]],q[p[1]]) for p in w.SPINS}
        direct=tensor(q); reflected=tensor([rev(p) for p in q])
        for t,(tr,sq,proj) in enumerate(sys):
            for j,table in enumerate([tr,sq]+proj):
                d=2 if j==0 else 4
                assert all(len(word)<=d for word in table)
                val=sum(c*n**(2*(d-len(word)))*prod(G[p] for p in word) for word,c in table.items())
                assert 2*val==direct[t][j]+reflected[t][j],(k,t,j)
                count+=1
    print(json.dumps(dict(integer_checks=count,points=len(grid),radius=n)))


if __name__=='__main__':main()

