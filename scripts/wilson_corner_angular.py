"""Sharper isolated SU(2) corner moments for tensor and variance bounds.

See WILSON_CORNER_ANGULAR.md. Coefficients in all intermediate polynomials
are integers. Store even and odd orientation terms separately.
"""
import argparse
from collections import defaultdict
from fractions import Fraction
from functools import lru_cache
import hashlib
from itertools import permutations
import json
from math import factorial
from pathlib import Path
import subprocess
import tempfile
from flint import arb,ctx
import wilson_corner_cubature as w


def parity(seq):
    return (-1)**sum(a>b for k,a in enumerate(seq) for b in seq[k+1:])


PERM=[(s,parity(s)) for s in permutations(range(4))]


@lru_cache(None)
def dot(p,q):
    """V_p dot V_q is a Gram minor plus an oriented four-volume."""
    a,b=p
    c,d=q
    seq=(a,b,c,d)
    if a==b or c==d:return (),(),0
    even=((w.mono((a,c),(b,d)),1),(w.mono((a,d),(b,c)),-1))
    if len(set(seq))<4:return even,(),0
    return even,tuple(sorted(seq)),parity(seq)


@lru_cache(None)
def volume(s,t):
    """Two orientation factors multiply to a mixed Gram determinant."""
    return [(w.mono(*[(s[i],t[perm[i]]) for i in range(4)]),sgn) for perm,sgn in PERM]


def clean(d):
    return {k:v for k,v in d.items() if v}


def product(d,e):
    ret=defaultdict(int)
    for u,m in d.items():
        for v,n in e.items():
            ret[tuple(sorted(u+v))]+=m*n
    return ret


def vdot(d,p,q,k):
    even,vol,sign=dot(p,q)
    for word,t in even:d[0][word]+=t*k
    if sign:d[1][vol]+=sign*k


def scalar_square(g,v):
    d=product(g,g)
    for s,u in v.items():
        for t,m in v.items():
            for word,sgn in volume(s,t):d[word]+=u*m*sgn
    return clean(d)


def projection(s,R,v):
    """Reflection average of V_v^t (s I+sum R_pq V_p V_q^t) V_v."""
    z=product(s[0],{():1,(v,v):-1})
    for (p,q),u in R.items():
        e1,a1,j1=dot(p,v)
        e2,a2,j2=dot(q,v)
        for x,h in e1:
            for y,k in e2:z[tuple(sorted(x+y))]+=u*h*k
        if j1*j2:
            for word,t in volume(a1,a2):z[word]+=u*j1*j2*t
    return clean(z)


def pieces():
    """For Q+, Q-, D return trace, reflection-even trace square, projections."""
    forms=w.forms()
    for j,c in enumerate(tuple(w.matrix())+(w.F,)):
        R=defaultdict(int)
        s=defaultdict(int),defaultdict(int)
        def k(a,b):return 7*int(a==b)-int(a==(b^1))
        for (a,b),u in zip(w.SPINS,c):
            for (x,y),v in zip(w.SPINS,c):
                m=u*v
                if j!=2:
                    R[(a,b),(x,y)]+=m
                else:
                    m*=k(a,x)-k(a,y)-k(b,x)+k(b,y)
                    s[0][w.mono((a,x),(b,y))]+=m
                    vdot(s,(a,x),(b,y),-m)
                    R[(a,x),(b,y)]+=m
                    R[(b,y),(a,x)]+=m
                    R[(a,b),(x,y)]-=m
        R=clean(R)
        trace=tuple(defaultdict(int,{key:3*v for key,v in table.items()}) for table in s)
        for (p,q),u in R.items():vdot(trace,p,q,u)
        g,o=map(clean,trace)
        assert g==forms[j]
        if j==2:assert not o
        yield g,scalar_square(g,o),[projection(s,R,v) for v in w.INNER]


@lru_cache(maxsize=4096)
def substituted(a,incident):
    result=defaultdict(int)
    for contractions,singles in w.match(incident):
        r=len(incident)-len(contractions)
        assert r<=4
        terms={w.mono(*contractions):1}
        for i in singles:
            new=defaultdict(int)
            for t in w.OUT:
                if t//2==a//2:continue
                s=w.sign(t,a)
                for word,b in terms.items():new[w.mono(*word,(i,t))]+=s*b
            terms=new
        for word,b in terms.items():result[(word,r,len(singles))]+=b
    return [(word,r,l,b) for (word,r,l),b in result.items() if b]


def eliminate(form,beta):
    """Collect like terms after every inward integration."""
    terms={(word,(),0):v for word,v in form.items()}
    for a in w.IN:
        new=defaultdict(int)
        for (word,orders,l),v in terms.items():
            inc=tuple(i+j-a for i,j in word if i==a or j==a)
            if not inc:
                new[word,orders+(0,),l]+=v
                continue
            rest=tuple(pair for pair in word if a not in pair)
            for y,r,k,u in substituted(a,inc):
                new[tuple(sorted(rest+y)),orders+(r,),l+k]+=u*v
        terms=clean(new)
    values=defaultdict(int)
    multipliers=[beta.numerator**j * beta.denominator**(8-j) for j in range(9)]
    for (word,orders,l),v in terms.items():
        assert 0<=l<=8 and len(word)<=4
        idx=tuple(w.OUTER.index(p) for p in word)
        values[idx,orders]+=v*multipliers[l]
    return clean(values)


def setup(beta):
    tables={}
    for tag,(g,sq,projs) in zip(w.LABELS[:3],pieces()):
        tables[tag]=eliminate(g,beta)
        tables[tag+'2']=eliminate(sq,beta)
        for j,v in enumerate(w.INNER):
            tables[tag+'g'+str(j)]=eliminate(product(g,{(v,v):1}),beta)
            tables[tag+'p'+str(j)]=eliminate(projs[j],beta)
    tables['one']=eliminate({():1},beta)
    for j,v in enumerate(w.INNER):
        tables['one'+'g'+str(j)]=eliminate({(v,v):1},beta)
        tables['one'+'d'+str(j)]=eliminate({(v,v,v,v):1},beta)
    return tables


def unit_error(n,beta,degree):
    j=2*n-degree
    assert j>=12
    u=arb(3*beta.numerator)/beta.denominator
    low=sum(u**(2*k)/(factorial(k)*factorial(k+1)) for k in range(7))
    eps=4*u**j/factorial(j)*(u*u/(j+1)).exp()/(1-u/(j+1))/low
    a=(1+eps)**3-1
    assert a<1
    return 2*a/(1-a)


def moments(tables,indices,stdout,n,beta,L):
    vals=[tuple(map(int,x.split())) for x in stdout.splitlines()]
    assert len(vals)==len(indices)
    v=dict(zip(indices,vals))
    # The scale for Q(T) is before any averaging over directions.
    lam=(arb(2*L-1)/205).sqrt()*beta.numerator/(L*beta.denominator)
    scales=[lam/2800,lam/2800,arb(1)/480000]
    # operator trace bounds before angular averaging
    bounds=[scales[j]*sum(abs(x) for x in coeffs)**2 for j,coeffs in enumerate(w.matrix())]
    bounds.append(arb(3)*sum(map(abs,w.F))**2/30000)
    assert bounds[2]<60
    scale=beta.denominator**8*w.SCALE**2
    def raw(tag):
        tab=tables[tag]
        lo=sum(c*v[k][int(c<0)] for k,c in tab.items())
        hi=sum(c*v[k][int(c>0)] for k,c in tab.items())
        return w.hull(lo,hi,scale)
    norm=raw('one')
    assert norm>0
    e2=unit_error(n,beta,2)
    e4=unit_error(n,beta,4)
    ans={}
    for tag in tables:
        if tag.startswith('one'):
            a,s,e=arb(1),arb(1),e2
        else:
            i=next(i for i,t in enumerate(w.LABELS[:3]) if tag.startswith(t))
            k=2 if tag==w.LABELS[i]+'2' else 1
            a,s,e=scales[i]**k,bounds[i]**k,e4 if k==2 else e2
        ans[tag]=w.enclosure(raw(tag)*a/norm+arb(0,e*s))
    return ans,[w.enclosure(e,10**12) for e in [e2,e4]]


if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('--size',type=int,default=11)
    ap.add_argument('--bits',type=int,default=192)
    ap.add_argument('--L',type=int,required=True,choices=(4,6))
    ap.add_argument('--beta',type=Fraction,required=True)
    ap.add_argument('--describe',action='store_true')
    ap.add_argument('--sanitize',action='store_true')
    args=ap.parse_args()
    ctx.prec=args.bits
    beta=args.beta
    assert 0<beta<Fraction(4,3) and beta.denominator<=1000
    tables=setup(beta)
    inp,indices=w.prepare(args.size,list(tables.values()))
    if args.describe:
        print(inp.splitlines()[0],sum(len(t) for t in tables.values()))
        print([(key,len(d)) for key,d in tables.items()])
        if beta==Fraction(6,5):
            base=w.system()
            for i,t in enumerate(w.LABELS):
                for j in range(7):
                    k=t+('g'+str(j-1) if j else '')
                    assert base[7*i+j]==tables[k]
    else:
        with tempfile.TemporaryDirectory() as dest:
            exe=Path(dest)/'product'
            p=Path(w.__file__).with_suffix('.cpp')
            subprocess.run(['c++','-std=c++17','-O3','-Wall','-Wextra','-Werror',str(p),'-o',str(exe)]
                         +(['-fsanitize=undefined','-fno-sanitize-recover=all'] if args.sanitize else []),check=True)
            out=subprocess.run([str(exe),str(beta.numerator),str(beta.denominator)],
                               input=inp,text=True,stdout=subprocess.PIPE,check=True)
        values,eps=moments(tables,indices,out.stdout,args.size,beta,args.L)
        print(json.dumps(dict(n=args.size,beta=str(beta),L=args.L,angular_points=args.size**6,
                cut=w.CUT,inner=w.INNER,f=w.F,z=w.Z,system=inp.splitlines()[0],
                input_sha256=hashlib.sha256(inp.encode()).hexdigest(),
                moment_sha256=hashlib.sha256(out.stdout.encode()).hexdigest(),
                degree_2_4_errors_pico=eps,normalized_nano=values),indent=2))

