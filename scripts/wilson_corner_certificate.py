"""Graph and moment checks for the L=4 overlap obstruction, b=6/5.

Use with data/wilson_corner_cubature*.json. Regenerate those files first to
repeat the integer cubatures as well. See WILSON_CORNER_CERTIFICATE.md.
"""
from itertools import combinations, product
from pathlib import Path
from fractions import Fraction
import argparse
import json
import hashlib
from flint import arb,ctx
from wilson_corner_cubature import IN,INNER,CUT,F,Z,LABELS,hull,enclosure,prepare,system

ROOT=Path(__file__).resolve().parents[1]


def step(p,i):
    q=list(p)
    q[i//2]+=1-2*(i%2)
    return tuple(q)


def graph(L,coordinates=False):
    v=(L-1,0,0,L-1)
    def inside(w):return min(w)>=0 and max(w)<L
    marked=[step(v,i) for i in IN]
    assert all(map(inside,marked))
    edges=[]
    outside={}
    center=[]
    for p in product(range(L),repeat=4):
        if sum(p)%2:continue
        for i,j in combinations(range(8),2):
            if i//2==j//2:continue
            a,b=step(p,i),step(p,j)
            q=step(a,j)
            if inside(q):continue
            outside.setdefault(q,[]).append((a,b))
            if p==v:
                center.append((i,j))
            else:
                edges.append((a,b))
    assert center==CUT
    for q,pairs in outside.items():
        # All exterior products can be set independently.
        assert set.intersection(*(set(p) for p in pairs))
        assert len(set(sum(pairs,())))==len(pairs)+1
    pts=marked+sorted(set(sum(edges,()))-set(marked))
    index={p:i for i,p in enumerate(pts)}
    adj=[[] for p in pts]
    for a,b in edges:
        i,j=index[a],index[b]
        assert i!=j and max(i,j)>=4
        adj[i].append(j)
        adj[j].append(i)
    assert max(map(len,adj))<=12
    assert all(len(r)==9 and len(set(r))==9 for r in adj[:4])
    B=[[j-4 for j in r if j>=4] for r in adj[4:]]
    C=[[j-4 for j in r] for r in adj[:4]]
    return (B,C,pts[4:]) if coordinates else (B,C)


def paths(B,C,x,N):
    """Exact powers in disjoint binary lanes. No floating-point matrix arithmetic."""
    assert 12*x<1
    n=len(B)
    p,q=x.numerator,x.denominator
    den=q**N
    weights=[p**i*q**(N-i) for i in range(N+1)]
    # For each column the initial vector is a singleton or a 0/1 row of C.
    # Applying B k times gives at most 12^k per entry in any lane.
    width=(12**N).bit_length()
    mask=(1<<width)-1
    v=[1<<(i*width) for i in range(n)]
    for a,row in enumerate(C):
        for i in row:v[i]+=1<<((n+a)*width)
    diag=[0]*n
    mat=[[0]*4 for _ in range(4)]
    for k,w in enumerate(weights):
        if k:v=[sum(v[j] for j in row) for row in B]
        for i,y in enumerate(v):
            diag[i]+=w*((y>>(width*i))&mask)
        for a,row in enumerate(C):
            for b in range(4):
                mat[a][b]+=w*sum((v[i]>>((n+b)*width))&mask for i in row)
    assert all(mat[i][j]==mat[j][i] for i in range(4) for j in range(4))
    rem=(12*x)**(N+1)/(1-12*x)
    def ball(num):return arb(num.numerator)/num.denominator
    root=(ball(Fraction(max(diag),den)+rem)-1)*3/2
    upper=[[ball(Fraction(y,den)+9*rem) for y in row] for row in mat]
    return root,upper,ball(rem)


def geometry():
    t=Fraction(69,1250)
    R=Fraction(573,500)
    gamma=arb(3)/1000
    s=arb(1)/10
    r=(arb(18)/25).sqrt()
    a1=r*r.bessel_i(1)/2/r.bessel_i(0)
    tt=arb(t.numerator)/t.denominator
    rr=arb(R.numerator)/R.denominator
    assert a1<3*tt
    assert (arb(18)/100)**2/4<(3*tt)**2/2
    assert arb(18)/100/3<3*tt
    m=1024
    loglow=sum(((arb(18)/25*(arb(2)*i/m)).sqrt().bessel_i(0)/r.bessel_i(0)).log() for i in range(m))/m
    assert loglow>-gamma and (12*gamma+s).exp()<rr
    B,C=graph(4)
    N=90
    root,H,rem=paths(B,C,t*R,N)
    assert root<s
    f=3*tt**2*rr
    W=f*36/2
    J=[f*H[i][j] for i,j in combinations(range(4),2)]
    T=sum(J)+f*sum(H[i][i]-9 for i in range(4))/2
    assert T>0
    audit=dict(vertices=len(B)+4, edges=sum(map(len,B))//2+36, degree=max(len(row)+sum(i in u for u in C) for i,row in enumerate(B)),
               max_walk_power=N,tail_nano=enclosure(rem),a1_nano=enclosure(a1),
               lower_log_mean_nano=enclosure(loglow),loop_upper_nano=enclosure(root),
               immediate_nano=enclosure(W),pair_nano=list(map(enclosure,J)),remaining_nano=enclosure(T))
    return gamma,W,J,T,audit


def check(cub,g):
    raw=cub.read_bytes()
    data=json.loads(raw)
    n=data['n']
    for tag,table in [('f',F),('z',Z),('inner',INNER),('cut',CUT)]:
        assert data[tag]==json.loads(json.dumps(table))
    inp,_=prepare(n,system())
    assert hashlib.sha256(inp.encode()).hexdigest()==data["input_sha256"]
    rows=[[hull(*entry,10**9) for entry in data['normalized_nano'][tag]] for tag in LABELS]
    assert rows[3][0].contains(1)
    q,m,d=[row[0] for row in rows[:3]]
    mu=q-m-d-1
    assert mu>0
    def lower(row,i):return (8*row[i]-3*row[0])/5
    def upper(row,i):return (6*row[i]-row[0])/5
    gamma,W,J,T,_=g
    M=[]
    for i in range(1,7):
        one=(4*rows[3][i]-1)/3
        lo=lower(rows[0],i)-upper(rows[1],i)-upper(rows[2],i)-(1+mu)*one
        hi=upper(rows[0],i)-lower(rows[1],i)-lower(rows[2],i)-(1+mu)*one
        assert lo<hi
        M.append(abs(lo).max(abs(hi)))
    fixed=mu*(-36*gamma).exp()
    first=W.exp()*sum(a*b for a,b in zip(M,J))
    later=W.exp()*(T.exp()-1-T)*2*q
    margin=fixed-first-later
    upper_Z=(W+T).exp()
    score=(1+mu-(first+later)*(36*gamma).exp()).sqrt()
    assert margin>0 and score>arb(103)/100
    rec=dict(file=cub.name,sha256=hashlib.sha256(raw).hexdigest(),
             isolated_nano=enclosure(mu),centered_nano=list(map(enclosure,M)),
             positive_nano=enclosure(fixed),single_nano=enclosure(first),multiple_nano=enclosure(later),
             margin_nano=enclosure(margin),upper_Z_nano=enclosure(upper_Z),lower_score_nano=enclosure(score))
    return rec,rows


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument("--bits",type=int,default=192)
    parser.add_argument("--files",nargs="+",type=Path,default=[ROOT/'data'/('wilson_corner_cubature'+s+'.json') for s in ('','11')])
    args=parser.parse_args()
    ctx.prec=args.bits
    result=geometry()
    checked=[check(cub,result) for cub in args.files]
    for (_,rows),(_,other) in combinations(checked,2):
        assert all(x.overlaps(y) for r,a in zip(rows,other) for x,y in zip(r,a))
    print(json.dumps(dict(graph=result[-1],tests=[rec for rec,_ in checked]),indent=2))

