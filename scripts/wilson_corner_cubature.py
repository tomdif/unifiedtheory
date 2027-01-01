"""Certified isolated-star integrals at b=6/5. See WILSON_CORNER_CERTIFICATE.md.

The integer code handles the six outer angular integrals. Inner tilted Haar
moments are eliminated by symbolic polynomial contraction in this file.
"""
import argparse
from collections import defaultdict
from functools import lru_cache
from itertools import combinations
from math import factorial
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile
from flint import arb,ctx

SCALE=2**50
OUT=(0,3,5,6)
IN=(1,2,4,7)
SPINS=list(combinations(range(8),2))
OUTER=list(combinations(OUT,2))
INNER=list(combinations(IN,2))
CUT=[(i,j) for i,j in SPINS if i//2!=j//2 and (i in OUT or j in OUT)]
NEG={(0,2),(0,5),(0,7),(2,6),(5,6)}
Z=(-1,-5,-2,-4,-2,-4,1,-4,4,3,2,3,-5,4,-4,1,5,1)
F=(-17,-10,-54,-22,-47,-18,-41,-22,10,14,-45,41,-16,18,13,28,23,15,28,-62,46,-44,-18,10,-22,54,10,-17)
LABELS=("plus","minus","energy","one")


def pair(i,j):
    return (i,j) if i<j else (j,i)


def sign(i,j):
    return -1 if pair(i,j) in NEG else 1


def mono(*pairs):
    return tuple(sorted(pair(i,j) for i,j in pairs if i!=j))


def matrix():
    z=dict(zip(CUT,Z))
    assert len(z)==18 and sum(v*v for v in Z)==205
    assert all(len([u for u in OUT if u//2!=i//2])==3 for i in IN)
    plus=[f+14*z.get(p,0) for f,p in zip(F,SPINS)]
    minus=[f-14*z.get(p,0) for f,p in zip(F,SPINS)]
    return plus,minus


def forms():
    plus,minus=matrix()
    def k(i,j):
        return 7*int(i==j)-int(i==(j^1))
    result=[]
    for ii,coeffs in enumerate((plus,minus,F)):
        d=defaultdict(int)
        for (a,b),u in zip(SPINS,coeffs):
            for (c,e),v in zip(SPINS,coeffs):
                if ii==2:
                    m=(k(a,c)-k(a,e)-k(b,c)+k(b,e))*u*v
                    d[mono((a,c),(b,e))]+=2*m
                    d[mono((a,e),(b,c))]+=2*m
                    d[mono((a,b),(c,e))]-=m
                else:
                    d[mono((a,c),(b,e))]+=u*v
                    d[mono((a,e),(b,c))]-=u*v
        result.append({k:v for k,v in d.items() if v})
    return result+[{():1}]


@lru_cache(None)
def match(others):
    """All partial matchings of labeled slots, including repeated vector values."""
    if not others:
        return (((),()),)
    a=others[0]
    remaining=others[1:]
    ans=[(p,(a,)+s) for p,s in match(remaining)]
    for i,b in enumerate(remaining):
        for p,s in match(remaining[:i]+remaining[i+1:]):
            ans.append((((a,b),)+p,s))
    return tuple(ans)


@lru_cache(None)
def eliminate(k,word):
    """Output (outer word, derivative orders, count of unpaired factors beta)."""
    if k==4:
        return { (tuple(sorted(OUTER.index(p) for p in word)),(),0):1 }
    a=IN[k]
    outside=tuple(p for p in word if a not in p)
    others=tuple(i+j-a for i,j in word if a in (i,j))
    partial=defaultdict(int)
    for contractions,singles in match(others):
        order=len(others)-len(contractions)
        assert order<=4
        terms={mono(*outside,*contractions):1}
        for u in singles:
            nxt=defaultdict(int)
            for w,t in terms.items():
                for v in OUT:
                    if v//2!=a//2:
                        nxt[mono(*w,(u,v))]+=t*sign(a,v)
            terms=nxt
        for w,t in terms.items():
            partial[w,order,len(singles)]+=t
    ret=defaultdict(int)
    for (w,r,s),c in partial.items():
        if c:
            for (words,rr,ss),d in eliminate(k+1,w).items():
                ret[words,(r,)+rr,s+ss]+=d*c
    return {i:v for i,v in ret.items() if v}


def expand(form,extra):
    d=defaultdict(int)
    for word,c in form.items():
        for (m,h,r),b in eliminate(0,mono(*word,*extra)).items():
            assert r<=8 and len(m)<=4
            d[m,h]+=c*b*(6**r)*(5**(8-r))
    return {k:v for k,v in d.items() if v}


def system():
    return [expand(f,() if p is None else (p,p))
            for f in forms() for p in [None]+INNER]


def endpoints(x):
    return (int((SCALE*x).lower().floor().unique_fmpz()),
            int((SCALE*x).upper().ceil().unique_fmpz()))


def nodes(n):
    for kind in range(3):
        for i in range(n):
            if kind==0:
                a=arb.pi()*(i+1)/(n+1)
                x,y=a.cos(),a.sin()
                w=2*y*y/(n+1)
            elif kind==1:
                x,w=arb.legendre_p_root(n,i,weight=True)
                y=(1-x*x).sqrt()
                w=w/2
            else:
                a=arb.pi()*(2*i+1)/(2*n)
                x,y=a.cos(),a.sin()
                w=arb(1)/n
            # Intersect with the known unit interval, including the middle sine.
            yield [min(SCALE,max(-SCALE,v)) for f in (x,y,w) for v in endpoints(f)]


def prepare(n,systems):
    indices=sorted(set().union(*(set(s) for s in systems)))
    monomials=sorted(set(m for m,h in indices))
    orders=sorted(set(h for m,h in indices))
    mi={m:t for t,m in enumerate(monomials)}
    hi={h:t for t,h in enumerate(orders)}
    lines=[[n,len(monomials),len(orders),len(indices)]]
    lines.extend(nodes(n))
    lines.append([sign(i,j) for i,j in OUTER])
    lines.extend([[sign(i,j) if i//2!=j//2 else 0 for j in OUT] for i in IN])
    lines.extend([[len(m)]+list(m) for m in monomials])
    lines.extend(orders)
    lines.extend([[mi[m],hi[h]] for m,h in indices])
    return ''.join(' '.join(map(str,row))+'\n' for row in lines),indices


def hull(a,b,den):
    assert a<=b
    return (arb(a)/den).union(arb(b)/den)


def calculate(systems,indices,stdout):
    values=[list(map(int,x.split())) for x in stdout.splitlines()]
    assert len(values)==len(indices)
    vals=dict(zip(indices,values))
    m= (arb(63)/20500).sqrt()/(arb(28)/100)
    scales=[m/30000,m/30000,arb(1)/1440000,arb(1)]
    results=[]
    for row,sys in enumerate(systems):
        lo=sum(c*vals[k][int(c<0)] for k,c in sys.items())
        hi=sum(c*vals[k][int(c>0)] for k,c in sys.items())
        results.append(hull(lo,hi,5**8*SCALE**2)*scales[row//7])
    return [results[i:i+7] for i in range(0,28,7)]


def bound_rule(n):
    j=2*n-2
    assert j>=12
    r=arb(18)/5
    low=sum(r**(2*k)/(factorial(k)*factorial(k+1)) for k in range(7))
    tail=4*r**j/factorial(j)*(r*r/(j+1)).exp()/(1-r/(j+1))/low
    assert tail < 1
    eps=(1+tail)**3-1
    assert eps < 1
    return 2*eps/(1-eps)


def enclosure(x,scale=10**9):
    lo=int((x*scale).lower().floor().unique_fmpz())
    hi=int((x*scale).upper().ceil().unique_fmpz())
    return [lo,hi]


def record(results,n,inp,output):
    eps=bound_rule(n)
    assert results[3][0]>0
    bounds=[50,3,20,1]
    assert sum(abs(x) for x in F)<=765
    assert all(sum(abs(x) for x in v)<=bound for v,bound in zip(matrix(),[1535,349]))
    normalized=[[f/results[3][0]+arb(0,r*eps) for f in row]
                 for row,r in zip(results,bounds)]
    mu=normalized[0][0]-normalized[1][0]-normalized[2][0]-1
    assert mu>0
    return dict(n=n,angular_points=n**6,inner=INNER,outer=OUTER,cut=CUT,z=Z,f=F,
                input_sha256=hashlib.sha256(inp.encode()).hexdigest(),
                moment_sha256=hashlib.sha256(output.encode()).hexdigest(),
                raw_nano={k:[enclosure(q) for q in row] for k,row in zip(LABELS,results)},
                quadrature_error_per_unit_supremum_pico=enclosure(eps,10**12),
                normalized_nano={k:[enclosure(q) for q in row] for k,row in zip(LABELS,normalized)},
                isolated_margin_nano=enclosure(mu))


if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("--size",type=int,default=10)
    parser.add_argument("--bits",type=int,default=160)
    parser.add_argument("--describe",action="store_true")
    parser.add_argument("--sanitize",action="store_true")
    args=parser.parse_args()
    ctx.prec=args.bits
    systems=system()
    inp,indices=prepare(args.size,systems)
    if args.describe:
        print(inp.splitlines()[0],sum(len(c) for c in systems),eliminate.cache_info())
        print([sum(abs(c) for c in s.values())/(5**8) for s in systems])
        print([sum(abs(x) for x in s)/100 for s in [F]+list(matrix())])
    else:
        with tempfile.TemporaryDirectory() as dest:
            exe=Path(dest)/'product'
            p=Path(__file__).with_suffix(".cpp")
            subprocess.run(["c++","-std=c++17","-O3","-Wall","-Wextra","-Werror",
                            str(p),"-o",str(exe)]+(["-fsanitize=undefined","-fno-sanitize-recover=all"] if args.sanitize else []),check=True)
            out=subprocess.run([str(exe)],input=inp,text=True,stdout=subprocess.PIPE,check=True)
        results=calculate(systems,indices,out.stdout)
        print(json.dumps(record(results,args.size,inp,out.stdout),indent=2))

