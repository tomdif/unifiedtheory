#!/usr/bin/env python3
"""Check principal-block algebra, two-way maps and projection comparisons."""
from flint import fmpq as Q, fmpq_mat as Mat
from itertools import product
from random import Random
from collections import defaultdict
from math import comb, prod
from pathlib import Path
import argparse
import json

if not __debug__:
    raise RuntimeError("assertions required")
OUT=Path(__file__).resolve().parents[1]/'data/wilson_raw_pin_checks.json'


def col(a):
    return Mat([[Q(y)] for y in a])


def dot(a,b):
    return (a.transpose()*b)[0,0]


def eye(n):
    return Mat([[int(i==j) for j in range(n)] for i in range(n)])


def form(rng,n,mask,k,cnt):
    # D has a diagonal block 2I, so 4I<=D^*D<=8I. Use Lambda=16.
    D0=[[2*int(i==j) for j in range(n)] for i in range(n)]
    D0+=[[int(i==j)-int(i==j+1) for j in range(n)] for i in range(n)]
    free=[j for j in range(n) if not (mask>>j)&1]
    r=len(free)
    f=col([0 if i in free else rng.randint(-8,8) for i in range(n)])
    bar=col([min(2,max(-2,f[i,0])) for i in range(n)])
    D=Mat([[a[j] for j in free] for a in D0])
    q=col([rng.randint(-3,3) for _ in range(2*n)])
    h=D.transpose()*D
    p=D.transpose()*(q+Mat(D0)*bar)
    M=eye(r)-h/16
    S=eye(r)/4
    T=eye(r)
    a=eye(r)
    for i in range(1,k+1):
        a=a*M
        S+=a*Q(comb(2*i,i),4**(i+1))
        T+=a
    u=-(T*p)/16
    v=col([rng.randint(-6,6) for _ in free])
    z=u+S*v
    delta=Mat(D0)*(f-bar)
    def exact(y):
        t=q+Mat(D0)*f+D*y
        return dot(t,t)/2
    res=dot(v,v)/2+dot(v,(S.transpose()*h*S-eye(r))*v)/2
    res+=dot(v,S.transpose()*(h*u+p))
    corr=dot(delta,D*(z-u))
    assert exact(z)-exact(u)==res+corr
    cnt['forms']+=1
    cnt['nonzero_correction']+=int(bool(corr))
    assert h*T==16*(eye(r)-a*M)
    assert S.det()>0


def reverse(rng,count):
    # A local sampler on three sites, each with a private uniform on 4 atoms.
    U=range(4)
    p=defaultdict(Q)
    base=defaultdict(Q)
    T=[[[rng.randrange(2) for _ in U] for _ in range(2)] for _ in range(3)]
    for seed in product(U,repeat=3):
        tag=0
        ys=[]
        for i,j in enumerate(seed):
            tag=T[i][tag][j]
            ys.append(tag)
        p[tuple(ys),seed]+=Q(1,64)
        base[tuple(ys)]+=Q(1,64)
    q=defaultdict(Q)
    for y,m in base.items():
        lists=[[j for j in U if T[i][y[i-1] if i else 0][j]==y[i]] for i in range(3)]
        for seed in product(*lists):
            q[y,seed]+=m/prod(map(len,lists))
    assert p==q
    count['reverse']+=1
    count['seed_atoms']+=len(p)


def project(p,F):
    keys=[tuple(z[i] for i in F) for z in p]
    mass=defaultdict(Q)
    for k,t in zip(keys,p.values()):
        mass[k]+=t
    return Mat([[t/mass[k] if k==u else 0 for u,t in zip(keys,p.values())] for k in keys])


def nested(rng,cnt):
    # Nested residuals in a non-product law on 16 atoms.
    xs=list(product((0,1),repeat=4))
    a=[rng.randint(1,24) for _ in xs]
    p={z:Q(v,sum(a)) for z,v in zip(xs,a)}
    w=Mat([[p[z] if i==j else 0 for j in range(16)] for i,z in enumerate(xs)])
    f=col([Q(rng.randint(-11,11),11) for _ in xs])
    norm=lambda y:dot(y,w*y)
    R=[]
    for mask in range(16):
        seen=[i for i in range(4) if not (mask>>i)&1]
        R.append(eye(16)-project(p,seen))
    for i in range(16):
        for j in range(16):
            if i&j!=i:
                continue
            assert R[i]*R[j]==R[i]==R[j]*R[i]
            assert norm(R[j]*f)-norm(R[i]*f)==norm((R[j]-R[i])*f)
            cnt['nested']+=1
    # Auxiliary independent signs. Simultaneous updates diagonalize into
    # mean and contrast. For each of the nonempty masks, the contrast
    # generator has a term I. Check the decomposition and the lower bound.
    boxes=[3,6,12]
    for s in range(1,8):
        r=[int((s>>i)&1) for i in range(3)]
        u=col([Q(rng.randint(-9,9),9) for _ in xs])
        v=col([Q(rng.randint(-9,9),9) for _ in xs])
        y=(u+v)/2
        z=(u-v)/2
        E=eye(16)-eye(16)
        K=E
        A=E
        for i,b in enumerate(boxes):
            K=K+R[b]
            A=A+(eye(16) if r[i] else R[b])
        assert norm(A*z)>=dot(z,w*A*z)>=norm(z)
        def at(x,y):
            return [x-(eye(16)-R[b])*((x+y)/2 if r[i] else x) for i,b in enumerate(boxes)]
        a=at(u,v)
        b=at(v,u)
        x0=a[0]+a[1]+a[2]
        x1=b[0]+b[1]+b[2]
        assert x0==K*y+A*z and x1==K*y-A*z
        assert norm(x0)+norm(x1)==2*(norm(K*y)+norm(A*z))
        cnt['augmentation']+=1


def paired(rng,cnt):
    # A two-way radius-one map from a correlated bit record + independent
    # uniforms to the fine variables. Leave the first bit of each pair visible
    # and add its value to the second. Both maps have radius one.
    xs=list(product((0,1),repeat=6))
    a=[rng.randint(1,50) for _ in range(8)]
    p={z:Q(a[4*z[0]+2*z[2]+z[4]],8*sum(a)) for z in xs}
    f={z:Q(rng.randint(-7,7),7) for z in xs}
    phi=lambda z:tuple(x if not i%2 else x^z[i-1] for i,x in enumerate(z))
    q={phi(z):p[z] for z in xs}
    def loss(p,reading,B):
        hold=lambda z:tuple(x for i,x in enumerate(z) if i not in B)
        mass=defaultdict(Q)
        y=defaultdict(Q)
        for z,m in p.items():
            mass[hold(z)]+=m
            y[hold(z)]+=m*reading[z]
        err={z:reading[z]-y[hold(z)]/mass[hold(z)] for z in p}
        return err,sum(m*err[z]**2 for z,m in p.items())
    for l in range(6):
        for r in range(l,6):
            B=set(range(l,r+1))
            inner={j for j in B if {j,j^1}<=B}
            outer=B|{j^1 for j in B}
            _,e0=loss(q,f,inner)
            d,e=loss(p,{z:f[phi(z)] for z in xs},B)
            db,e1=loss(q,f,outer)
            assert e0<=e<=e1
            delta=sum(m*(d[z]-db[phi(z)])**2 for z,m in p.items())
            assert delta==e1-e<=e1-e0
            cnt['two_way']+=1


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write',action='store_true')
    args=parser.parse_args()
    rng=Random(271855)
    count=dict.fromkeys(('forms','nonzero_correction','reverse','seed_atoms','nested',
                          'augmentation','two_way','radii'),0)
    for n in range(2,9):
        for mask in range((1<<n)-1):
            for k in (1,3,6):
                form(rng,n,mask,k,count)
    assert count['nonzero_correction']>0
    for _ in range(320):
        reverse(rng,count)
    for _ in range(12):
        nested(rng,count)
        paired(rng,count)
    last=Q(2,3)
    for h in range(1,5001):
        r=Q(3,4)-Q(1,16*(h+1))
        pad=Q(2,1000*(h+1)**2)
        assert last<r-pad<r+pad<Q(3,4)
        last=r+pad
        count['radii']+=1
    body=json.dumps(count,sort_keys=True,indent=2)+'\n'
    if args.write:
        OUT.write_text(body)
    assert OUT.read_text()==body
    print(count)


if __name__=='__main__':
    main()
