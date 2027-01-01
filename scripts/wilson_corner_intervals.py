"""Check transport obstructions from angular moments and exact integer walks.

See WILSON_CORNER_ANGULAR.md. Inputs come from wilson_corner_angular.py.
"""
import argparse
from fractions import Fraction as F
from functools import lru_cache
import hashlib
import json
from pathlib import Path
from flint import arb,ctx
import wilson_corner_cubature as w
from wilson_corner_certificate import graph

ROOT=Path(__file__).resolve().parents[1]
PARAMS={
    # b in hundredths, followed by t in 10^-4, gamma in 10^-4, s and R in 10^-3
    114:(502,20,72,1101),
    115:(511,20,76,1106),
    118:(535,22,86,1119),
    120:(552,23,93,1129),
    128:(622,30,140,1193),
    129:(631,31,148,1204),
    130:(640,31,165,1225),
    132:(657,32,186,1252),
    133:(667,34,200,1273),
}


def ball(x):
    return arb(x.numerator)/x.denominator


@lru_cache(None)
def counts(L,N=80):
    B,C,pts=graph(L,coordinates=True)
    assert N%2==0
    assert max(sum(len(B[j]) for j in row) for row in B)<=72
    # Permute coordinates about the marked corner. Verify the group generators
    # on every edge before retaining a single representative of each orbit.
    q=[(L-1-a,b,c,L-1-d) for a,b,c,d in pts]
    index={v:i for i,v in enumerate(q)}
    for k in (0,1,2):
        def swap(v):
            a=list(v)
            a[k],a[k+1]=a[k+1],a[k]
            return tuple(a)
        perm=[index[swap(v)] for v in q]
        assert all(sorted(perm[j] for j in row)==sorted(B[perm[i]]) for i,row in enumerate(B))
    reps=sorted({tuple(sorted(x)):i for i,x in enumerate(q)}.values())
    width=(12**N).bit_length()
    mask=(1<<width)-1
    vec=[0]*len(B)
    for i,p in enumerate(reps):vec[p]=1<<(width*i)
    for i,row in enumerate(C):
        for p in row:vec[p]+=1<<(width*(len(reps)+i))
    def entry(p,i):return (vec[p]>>(width*i))&mask
    loops=[]
    walks=[]
    for k in range(N):
        if k:vec=[sum(vec[j] for j in row) for row in B]
        loops.append([entry(p,i) for i,p in enumerate(reps)])
        mat=[[sum(entry(p,len(reps)+j) for p in row) for j in range(4)] for row in C]
        assert all(mat[i][j]==mat[int(i!=j)][0] for i in range(4) for j in range(4))
        walks.append(mat[0][:2])
    return (len(B),sum(map(len,B))//2+36,len(reps)),loops,walks


@lru_cache(None)
def geometry(L,cent):
    n,g,u,r=PARAMS[cent]
    t=F(n,10000); R=F(r,1000)
    x=t*R
    gamma=arb(g)/10000; s=arb(u)/1000
    assert (12*gamma+s).exp()<ball(R)
    phi=arb(cent)/100/arb(2).sqrt()
    a1=phi*phi.bessel_i(1)/2/phi.bessel_i(0)
    assert a1<3*ball(t)
    z=arb(cent)**2/80000
    assert z*z/4<(3*ball(t))**2/2 and z/3<3*ball(t)
    m=2048
    loglo=sum(((phi*(arb(2)*i/m).sqrt()).bessel_i(0)/phi.bessel_i(0)).log() for i in range(m))/m
    assert loglo>-gamma
    shape,loops,walks=counts(L)
    N=len(loops)
    a,b=x.numerator,x.denominator
    den=b**(N-1)
    weights=[a**i*b**(N-1-i) for i in range(N)]
    def lines(array):
        return [F(sum(q*y for q,y in zip(weights,col)),den) for col in zip(*array)]
    y=72*x*x
    assert y<1
    tail=(1+12*x)*y**(N//2)/(1-y)
    ret=ball((max(lines(loops))+tail-1)*F(3,2))
    assert ret<s
    diag,off=lines(walks)
    W=ball(54*t*t*R)
    J=ball(3*t*t*R*(off+9*tail))
    D=ball(6*t*t*R*(diag+9*tail-9))
    assert D>0
    rec=dict(L=L,cent=cent,counts=shape,N=N,params=PARAMS[cent],
             upper_loop=w.enclosure(ret),tail=w.enclosure(ball(tail)),
             W=w.enclosure(W),J=w.enclosure(J),self=w.enclosure(D),
             a1=w.enclosure(a1),loglo=w.enclosure(loglo))
    return gamma,W,J,D,rec


def load(file):
    raw=file.read_bytes()
    d=json.loads(raw)
    beta=F(d["beta"])
    cent=int(beta*100)
    assert F(cent,100)==beta and cent in PARAMS
    assert all(d[k]==json.loads(json.dumps(v)) for k,v in
               [('cut',w.CUT),('inner',w.INNER),('f',w.F),('z',w.Z)])
    table={tag:w.hull(lo,hi,10**9) for tag,(lo,hi) in d['normalized_nano'].items()}
    assert len(table)==55 and table['one'].contains(1)
    assert all(x>0 for x in table.values())
    # Strip beta from the two score matrices, and beta squared from trace squares.
    for tag in table:
        if tag.startswith('plus') or tag.startswith('minus'):
            table[tag]/=ball(beta)**(2 if tag in ('plus2','minus2') else 1)
    return d['L'],cent,table,dict(beta=d['beta'],n=d['n'],L=d['L'],file=file.name,sha256=hashlib.sha256(raw).hexdigest())


def signed_energy_bound():
    """Sylvester test using exact LDL on the signed 8 by 8 interaction."""
    for sign,bound in [(1,F(19,5)),(-1,F(49,20))]:
        a=[[bound*int(i==j) for j in range(8)] for i in range(8)]
        for i,j in w.CUT:a[i][j]=a[j][i]=F(-sign*w.sign(i,j))
        for k in range(8):
            assert a[k][k]>0
            for i in range(k+1,8):
                for j in range(k+1,8):
                    a[i][j]-=a[i][k]*a[k][j]/a[k][k]


def interpolate(lo,hi,t):
    """All folded quantities are expectations of nonnegative polynomials."""
    a,v=lo
    b,z=hi
    delta=arb(b-a)/100
    m=delta*25/2
    # The shifted isolated interaction has absolute value at most 25/2.
    # t is an interval in [0,1]. H is the fraction of the upper endpoint
    # after normalization of the convex combination of the two raw measures.
    def weight(u,e):return u*e/(1-u+u*e)
    H=weight(t.lower(),(-m).exp()).union(weight(t.upper(),m.exp()))
    # e^y <= 1+y + y^2 (e^m-1-m)/m^2 on [-m,m].
    wgt=1+t*(1-t)*(m.exp()-1-m)
    factor=wgt.union(1/wgt)
    beta=(a+t*(b-a))/100
    table={}
    for tag in v:
        x=(v[tag]+H*(z[tag]-v[tag]))*factor
        if tag.startswith('plus') or tag.startswith('minus'):
            x*=beta**(2 if tag in ('plus2','minus2') else 1)
        table[tag]=x
    return table


def estimate(table,graph_bounds):
    gamma,W,J,D,_=graph_bounds
    tr=[table[tag] for tag in w.LABELS[:3]]
    q,r,d=[t/3 for t in tr]
    mu=q-r-d-1
    centered=[]
    second=[]
    for j in range(6):
        i=str(j)
        g=table['oneg'+i]
        m=(4*g-1)/3
        moments=[(6*table[tag+'g'+i]-table[tag]-2*table[tag+'p'+i])/15 for tag in w.LABELS[:3]]
        centered.append(abs(moments[0]-moments[1]-moments[2]-(1+mu)*m))
        x=(32*table['oned'+i]-24*g+7)/15
        second.append(x.max((1-x)/2))
    std=sum((2*table[tag+'2']/15-(table[tag]/3)**2).upper().sqrt() for tag in w.LABELS[:3])
    eta=max(t.upper() for t in second).sqrt()
    assert eta<1
    Jtot=6*J
    S=D+Jtot
    factor=(W+36*gamma).exp()
    single=factor*J*sum(centered)
    multiple=factor*std*(D.exp()-1-D+eta*(S.exp()-D.exp()-Jtot))
    score=(1+mu-single-multiple).sqrt()
    return dict(isolated=mu,std=std,pair_mean=sum(centered)/6,eta=eta,penalty_one=single,
                penalty_many=multiple,score=score)


def interval(L,lo,hi,n):
    i,j=lo[0],hi[0]
    g=geometry(L,j)
    k=1 if i==j else n
    vals=[]
    for l in range(k):
        t=w.hull(l,l+1,k) if i!=j else arb(0)
        vals.append(estimate(interpolate(lo,hi,t),g))
    bounds={tag:[min(w.enclosure(v[tag])[0] for v in vals),max(w.enclosure(v[tag])[1] for v in vals)] for tag in vals[0]}
    return dict(L=L,cent=[i,j],pieces=k,nano=bounds)


if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('files',nargs='*',type=Path)
    ap.add_argument('--bits',type=int,default=192)
    ap.add_argument('--parts',type=int,default=128)
    args=ap.parse_args()
    ctx.prec=args.bits
    signed_energy_bound()
    files=args.files or sorted((ROOT/'data').glob('wilson_corner_angular_L*.json'))
    data=sorted([load(f) for f in files],key=lambda row:row[:2])
    assert len(data)>0 and len(set((l,b) for l,b,_,_ in data))==len(data)
    checks=[]
    for k,(L,b,v,ref) in enumerate(data):
        checks.append(interval(L,(b,v),(b,v),args.parts))
        if k and data[k-1][0]==L:
            checks.append(interval(L,data[k-1][1:3],(b,v),args.parts))
    print(json.dumps(dict(inputs=[s[3] for s in data],graphs=[geometry(l,b)[-1] for l,b,_,_ in data],
                          tests=checks),indent=2))
    assert all(s['nano']['score'][0]>10**9 for s in checks)

