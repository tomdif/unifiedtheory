"""Compact change-of-density check and a finite propagation test for local updates."""
import argparse
from collections import Counter
from itertools import product
from pathlib import Path
from fractions import Fraction as F
import json
import numpy as np

if not __debug__:
    raise RuntimeError("Use assertions")
OUT = Path(__file__).resolve().parents[1]/"data/wilson_weak_block_checks.json"


def product_table():
    def mul(x,y):
        i,j=x%4,y%4
        sign=(x//4+y//4+int(i==j and i>0))%2
        if i>0 and j>0 and i!=j:
            sign ^= int((i,j) in ((2,1),(3,2),(1,3)))
        return i^j^(sign<<2)
    table=[[mul(i,j) for j in range(8)] for i in range(8)]
    for i,j,k in product(range(8),repeat=3):
        assert table[table[i][j]][k]==table[i][table[j][k]]
    return lambda x,y: table[x][y]


def density(c):
    # Noncommuting Q8. Earlier coordinate is swapped, current pair is right
    # translated by a power of the relative group element. It must commute.
    mul=product_table()
    inv=[next(j for j in range(8) if mul(i,j)==0) for i in range(8)]
    worlds=list(product(range(8),repeat=2))
    weight={x:(1+mul(*x))*(1+(x[0]+x[1])%4) for x in worlds}
    for stage in (0,1):
        for shift in range(5):
            seen=set()
            projected=Counter()
            rhs=F(0)
            for x,y in product(worlds,repeat=2):
                g,h=x[stage],y[stage]
                rel=mul(inv[g],h)
                u,v=list(x),list(y)
                if stage:
                    u[0],v[0]=v[0],u[0]
                trial=(rel*(shift+2)+shift)%8
                if mul(rel,trial)!=mul(trial,rel):
                    assert mul(inv[mul(g,trial)],mul(h,trial))!=rel
                    c['noncommuting_controls']+=1
                rot=0
                for _ in range(shift):
                    rot=mul(rot,rel)
                u[stage],v[stage]=mul(g,rot),mul(h,rot)
                assert mul(inv[u[stage]],v[stage])==rel
                u,v=tuple(u),tuple(v)
                seen.add((u,v))
                m=weight[x]*weight[y]
                mprime=weight[u]*weight[v]
                observable=F((mul(x[0],y[1])+rel)%6,5)*(rel+1)
                projected[u]+=m*observable
                rhs+=m*observable**2*F(m,mprime)
                c["Haar_pair_images"]+=1
            assert len(seen)==len(worlds)**2
            lhs=sum(projected[u]**2/(weight[u]*sum(weight.values())) for u in worlds)
            assert F(0)<lhs<rhs
            c["projected_Jensen_checks"]+=1


def thermal_transfer(n, perturbed):
    X=np.array(list(product([-1,1],repeat=n)))
    w=np.exp(.24*(X[:,1:]*X[:,:-1]).sum(axis=1)+X@(np.arange(n)/20-.1)
               +perturbed*.72*X[:,-1])
    w/=sum(w)
    updates=[]
    ids=np.arange(len(X))
    for color in (0,1):
        free=[i for i in range(n) if i%2==color]
        cols=[]
        for bits in product((0,1),repeat=len(free)):
            mask=sum(int(b)<<(n-1-i) for i,b in zip(free,bits))
            cols.append(ids^mask)
        col=np.stack(cols,axis=-1)
        W=np.zeros((len(ids),len(ids)))
        W[ids[:,None],col]=w[col]/w[col].sum(axis=1,keepdims=True)
        assert np.max(abs(W@W-W))<1e-13
        updates.append(W)
    K=(updates[0]+updates[1])/2
    assert np.max(abs(w@K-w))<1e-13
    return X,w,K

def blocks(rng,c):
    for n in [4,5,6,7,8]:
        X,w,K=thermal_transfer(n,False)
        _,wp,Kp=thermal_transfer(n,True)
        spec=np.linalg.eigvalsh(K*np.sqrt(w[:,None]/w[None,:]))
        assert spec[0]>-3e-13 and spec[-2]<.99
        left,right=X[:,0].copy(),X[:,0].copy()
        for i in range(n):
            assert np.max(abs(left-right))<1e-12
            c["equal_light_cones"]+=1
            left=K@left
            right=Kp@right
        assert np.max(abs(left-right))>1e-9
        for trial in range(10):
            f=rng.normal(size=len(w))
            S=X[:,0]+X[:,1]*X[:,2]/4
            f-=w@f
            S-=w@S
            a=rng.uniform(.2,.95)
            E=w@(f*(f-K@f))
            z=f
            g=S
            target=w@(f*S)
            total=0.
            t=8
            history=[]
            for j in range(t):
                history.append(w@(g*g))
                nxt=K@g
                total+=w@(f*(g-nxt))
                z=K@z
                g=nxt
            assert abs(target-total-w@(f*g))<1e-13
            tail=w@(g*g)
            for j,vi in enumerate(history):
                assert vi<=history[0]**(1-j/t)*tail**(j/t)+1e-13
                c["log_convexity"]+=1
            assert w@(f*f)<=E/(1-a)+a**(-2*t)*(w@(z*z))+1e-13
            c["spectral_splits"]+=1


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--write",action="store_true")
    args=ap.parse_args()
    counts=Counter()
    density(counts)
    blocks(np.random.default_rng(272116),counts)
    body=json.dumps(counts,sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(body)
    assert OUT.read_text()==body
    print(body)


if __name__=="__main__":
    main()
