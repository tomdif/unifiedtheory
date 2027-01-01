"""Audit periodic coefficients and pinned conditional risks on finite examples."""
import argparse
from collections import Counter
import json
from pathlib import Path
import numpy as np
from fractions import Fraction as Q
from itertools import product, combinations_with_replacement, permutations
from math import prod
from functools import lru_cache
from collections import defaultdict

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_slab_patch_checks.json"


@lru_cache(None)
def cosine_polynomial(y, d):
    if d<=1:
        return Q(y,6) if d else Q(1)
    return 2*Q(y,6)*cosine_polynomial(y,d-1)-cosine_polynomial(y,d-2)


def constants(cnt):
    data=json.loads((OUT.parent/"wilson_cube_threshold_checks.json").read_text())
    for n,g,micro,milli in [(24,6,144445,5),(32,10,79545,5),
                             (48,24,34573,1),(64,40,19225,1)]:
        d=data[str(n)]
        a,b=Q(d["alpha"]),Q(d["beta"])
        c=list(map(Q,d["coefficients"]))
        assert min(c)>0 and 1+sum(c)==a+b
        w=d["rates"]
        ss=sum(i*i for i in w)
        auto=[Q(sum(i*j for i,j in zip(w,w[k:])),ss) for k in range(n+1)]
        assert all(i>j for i,j in zip(auto,auto[1:])) and auto[6]<1-b
        for z in combinations_with_replacement(range(6),4):
            R=sum(ci*sum(prod(cosine_polynomial(y,l) for y,l in zip(perm,z))
                         for perm in permutations(ks))/24
                  for ci,ks in zip(c,d["cosines"]))
            val=prod(auto[k] for k in z)+R
            assert (val==a+b if max(z)==0 else
                    val==a if max(z)==1 else val<=a)
            cnt["rational Fourier tests"]+=1
        B=Q(sum(w)**2,ss*(n+2))**4
        assert b/B==Q(d["critical"])*Q(n+2,n)**4
        assert Q(micro-1,10**6)<b/B<Q(micro,10**6)
        assert Q(milli,1000)<(B/g-b)/(2*a)
        cnt["buffered rows"]+=1

    # Integer circumference and randomly translated representatives.
    for q in [147,156,200,512]:
        for d in range(-5,6):
            cuts=sum((i+d)%q-i!=d for i in range(q))
            assert cuts==abs(d)
            cnt["axis cuts"]+=q
        for delta in combinations_with_replacement(range(6),4):
            fail=1-prod(Q(q-d,q) for d in delta)
            assert 2*fail<=Q(40,q)
            cnt["four-axis probabilities"]+=1
    for k in [4,6,12,14,18,100]:
        q=k*64
        J={i for i in range(q) if min(i%k,k-i%k)<=3}
        assert len(J)<=64*7
        # Test both endpoints of each nearest center interval.
        for i in range(q):
            if i in J:
                continue
            for v in [Q(i)-Q(1,2),Q(i)+Q(1,2)]:
                assert abs(v%k-k//2)<=k//2-1-Q(2,1000)
                cnt["unmarked endpoints"]+=1


def norm(w):
    s=sum(w.values())
    return {x:Q(i,s) for x,i in w.items()}


def risk(p,f,ob):
    s=defaultdict(Q)
    a=defaultdict(Q)
    b=defaultdict(Q)
    for x,v in p.items():
        z=ob(x)
        s[z]+=v
        a[z]+=v*f[x]
        b[z]+=v*f[x]**2
    return sum(b[z]-a[z]**2/v for z,v in s.items() if v>0)


def test_labels(cnt):
    rng=np.random.default_rng(1091228)
    bits=list(product(range(2),repeat=3))
    blocks=[{0,1},{1,2}]
    A={0,1,2}
    for m in range(32):
        p=norm({x:int(rng.integers(0,6))+1+int(x[0]==x[2]) for x in bits})
        pp=norm({(x,y):w*prod(1+i for i in y) for x,w in p.items() for y in bits})
        r=norm({xy:w*int(rng.integers(7,10)) for xy,w in pp.items()})
        tv=sum(abs(r[u]-pp[u]) for u in r)/2
        f={u:Q(int(rng.integers(-8,9)),8) for u in r}
        J={j for j in range(3) if m&(1<<j)}
        def obs(B,coarse=False):
            ls=sorted(A-(B-J))
            return (lambda v:tuple(v[0][i] for i in ls)) if coarse else (
                lambda v:tuple((v[0][i],v[1][i]) for i in ls))
        def average(x,y):
            return sum(f[x,yp]*prod(Q(1+yp[j],3) for j in A-J)
                       for yp in bits if all(yp[j]==y[j] for j in J))
        h={u:average(*u) for u in r}
        z={u:f[u]-h[u] for u in r}
        for B in blocks+[A]:
            o=obs(B)
            assert risk(pp,f,o)==risk(pp,h,o)+risk(pp,z,o)
            assert abs(risk(pp,f,o)-risk(r,f,o))<=4*tv
            assert risk(pp,h,o)==risk(pp,h,lambda v:(obs(B,True)(v),v[1]))
            cnt["orthogonal pinned lifts"]+=1
        assert sum(risk(pp,z,obs(B)) for B in blocks)>=risk(pp,z,obs(A))
        cnt["cover inequalities"]+=1


def test_slab(cnt):
    rng=np.random.default_rng(418765)
    words=list(product(range(2),repeat=5))
    for rep in range(36):
        latent=list(product(range(2),repeat=3))
        w=norm({x:int(rng.integers(1,20)) for x in latent})
        def p(x,i,v):
            return (Q(6,7) if x[i%3]==v else Q(1,7))
        P={(x,y):w[x]*prod(p(x,i,y[i]) for i in range(5))
           for x in latent for y in words}
        assert sum(P.values())==1
        j=rep%3
        def J(y):
            return y[:j]
        def JC(y):
            return (J(y),y[3:])
        for v in [0,1]:
            def predict(obs):
                a=defaultdict(Q)
                b=defaultdict(Q)
                c=defaultdict(Q)
                for (x,y),wx in P.items():
                    b[obs(y)]+=wx
                    a[obs(y)]+=p(x,j,v)*wx
                    c[obs(y)]+=(v==y[j])*wx
                assert a==c
                return {y:a[obs(y)]/b[obs(y)] for y in words}
            f=predict(J)
            h=predict(JC)
            var=sum(z*(h[y]-f[y])**2 for (x,y),z in P.items())
            inner=sum(z*p(x,j,v)*(h[y]-f[y]) for (x,y),z in P.items())
            assert var==inner
            cnt["one-link predictor identities"]+=1
        R={(x,y):w[x]*Q(1,2**j)*prod(p(x,i,y[i]) for i in range(j,5))
           for x in latent for y in words}
        assert sum(R.values())==1
        assert all(P[t]==u*prod(2*p(t[0],i,t[1][i]) for i in range(j))
                   for t,u in R.items())
        test={t:Q(int(rng.integers(-4,5)),4) for t in P}
        a=risk(P,test,lambda t:J(t[1]))
        b=risk(R,test,lambda t:J(t[1]))
        assert (Q(2,7)**j)*b<=a<=(Q(12,7)**j)*b
        cnt["pinned changes of law"]+=len(P)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    constants(cnt)
    test_labels(cnt)
    test_slab(cnt)
    s=json.dumps({"counts":cnt, "scope":"exact finite geometry, multipliers and binary probability tests only"},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

