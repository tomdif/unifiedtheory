"""Two marked links in a positive path bound. See WILSON_MARKED_PAIRS.md."""
import argparse
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
import json
from pathlib import Path
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
if not __debug__:
    raise RuntimeError('Assertions must be enabled')
from flint import fmpz_poly
from wilson_visit_bound import (A, arb, ctx, RO, ROOT, ODD, FLUX, MULT, D, MAX_N,
                                DEN, up, ZERO, short_words, path_parameters)
import wilson_visit_bound as visit
import wilson_820_replay as replay
import wilson_mk_strong as strong
import wilson_swarm_820 as local
sys.path.insert(0,str(local.PHYSICAL/'memory'))
import lattice as lat

ORIGIN = (ZERO,0)
CORNER = (ZERO,1)
OPPOSITE = ((0,0,1),0)
EDGES = [(x,d) for x in lat.coords for d in range(3)]
SHIFTS = [tuple(5*((f>>i)&1) for i in range(3)) for f in FLUX]
SWAP = [f&1 | (f&2)<<1 | (f&4)>>1 for f in FLUX]
B = F(41,50)
Q = F(112980,100000)


def conv(a,b):
    return [sum(a[f^g]*b[g] for g in FLUX) for f in FLUX]


def group_exp(x):
    def transform(a):
        return [sum((1-2*(ODD[f&g]%2))*a[g] for g in FLUX) for f in FLUX]
    return [z/8 for z in transform([h.exp() for h in transform(x)])]


def orbit(e,swap):
    # Signed axis reflections fixing the unoriented root (without swapping y,z).
    x,i=e
    if swap:
        x,i=(x[0],x[2],x[1]),(0,2,1)[i]
    return min((tuple((a if p[j]==1 else (j==0)-a-(j==i))%5
                      for j,a in enumerate(x)),i) for p in product((1,-1),repeat=3))


SMALL = {e:orbit(e,False) for e in EDGES}
LARGE = {e:min(SMALL[e],orbit(e,True)) for e in EDGES}
SIZES = Counter(SMALL.values())
ORBITS = sorted(set(LARGE.values())-{ORIGIN})
assert len(ORBITS)==44 and CORNER in ORBITS and OPPOSITE in ORBITS


class Mark:
    def __init__(self):
        self.count = Counter()
        self.check = Counter()
        self.reps = {e:(SMALL[e],orbit(e,True)) for e in EDGES}

    def __call__(self,path,axes,f,r,k):
        mult = path.count(ORIGIN)
        # Signed permutations fixing the positive root have orbit sizes
        # 1, 4, 8. Split equally between the original and swapped frames.
        numerator = 6*(1,4,8)[axes-1]
        weight = numerator//mult
        assert weight*mult == numerator
        n = len(path)
        for e,k2 in Counter(path).items():
            a,b=self.reps[e]
            self.count[n,f,r,k,a]+=weight
            self.count[n,SWAP[f],r,k,b]+=weight
            self.check[a,f,n,r]+=weight*mult*k2
            self.check[b,SWAP[f],n,r]+=weight*mult*k2

    def eval(self,loops,u,co):
        rho=arb(RO)
        small = {e:[A(0) for _ in FLUX] for e in ORBITS+[ORIGIN]}
        mass = [A(0) for _ in FLUX]
        def weight(n,r,k):
            return u**n*(arb(Q) if n==4 else co[k]*rho**r)
        for (n,f,r,k,e),v in self.count.items():
            if e in small:
                small[e][f]+=weight(n,r,k)*v/(12*SIZES[e])
        for (n,r,k,a),v in loops.items():
            for f in FLUX:
                if ODD[f]==a:
                    mass[f]+=weight(n,r,k)*v/(2*n*MULT[a])
        assert (sum(small[ORIGIN])-sum(n*weight(n,r,k)*v/375
              for (n,r,k,_),v in loops.items()))<0
        return small,mass


def vector(i):
    return tuple((1-2*(i>=3))*(i%3==k) for k in range(3))


def add(x,y):
    return tuple(i+j for i,j in zip(x,y))


def idx(x,d):
    return 6*(100*(x[0]%10)+10*(x[1]%10)+x[2]%10)+d


def relative(x,d,y,e):
    # Move the terminal arc to head zero, direction +x.
    delta = [a-b for a,b in zip(x,y)]
    p=[0,1,2]
    k=e%3
    p[0],p[k]=p[k],p[0]
    dr=p.index(d%3)
    z=[delta[i] for i in p]
    if e>=3:
        z[0]*=-1
    direction=dr+3*((d>=3)^((e>=3) and dr==0))
    return idx(z,direction)


def tables(lines):
    # Plain transition count q steps to terminal arc, in the same frame as C++.
    sites=list(product(range(10),repeat=3))
    nxt=[[idx(add(x,vector(j)),j) for j in range(6)] for x in sites]
    raw=[[1]+[0]*5999]
    for n in range(1,MAX_N+1):
        w=raw[-1]
        block=[]
        for indices in nxt:
            s=sum(w[i] for i in indices)
            block.extend(s-w[indices[(d+3)%6]] for d in range(6))
        raw.append(block)
    tab=[[i*(D//5**n) for i in raw[n]] for n in range(3)]
    for n in range(3,MAX_N+1):
        row=list(map(int,next(lines).split()))
        assert len(row)==6000 and 0<=min(row)<=max(row)<=D
        assert all(q==0 or r>0 for q,r in zip(row,raw[n]))
        tab.append(row)
    return raw,tab


def edge_bounds(raw,tab,u,co,check):
    rho=arb(RO)
    ds=[A(0)]*13
    for n in range(13,MAX_N+1):
        def ratio(k,a):
            t=rho**((n-a+1)//2)
            return ((co[k]-co[3])*t/(1-t)).upper()
        ds.append(max(ratio(k,a) for k,a in [(0,0),(1,4),(-2,2),(2,8)]))
    U=[x*u**n for n,x in enumerate(ds)]
    W=[(co[3]-x)*(5*u)**n for n,x in enumerate(ds)]
    def evaluate(q,p,den=1):
        return sum(U[n]*q[n]+W[n]*p[n]/den for n in range(13,MAX_N+1))
    single=[evaluate([r[idx(x,0)] for r in raw],[t[idx(x,0)] for t in tab],D)
            for x in SHIFTS]
    @lru_cache(None)
    def poly(i):
        x=[0]+[r[i] for r in raw[1:]]
        z=[0]+[17*t[i] for t in tab[1:]]
        # If consecutive marked arcs share a visit, the endpoints account
        # for one fewer occurrence in the two marked pieces of the path.
        z[1]=25*tab[1][i]
        return fmpz_poly(x),fmpz_poly(z)

    def double(link):
        Y,E=link
        hits=int(bool({Y,lat.step(Y,2*E)} & {ZERO,vector(0)}))
        out=[A(0) for f in FLUX]
        qa=[fmpz_poly() for _ in FLUX]
        pa=[fmpz_poly() for _ in FLUX]
        for e in (E,E+3):
            start=vector(0)
            end=add(Y,vector(E)) if e==E else Y
            a=[poly(relative(start,0,add(end,g),e)) for g in SHIFTS]
            b=[poly(relative(add(end,g),e,start,0)) for g in SHIFTS]
            for f in FLUX:
                q=sum(a[g][0]*b[g^f][0] for g in FLUX)
                p=sum(a[g][1]*b[g^f][1] for g in FLUX)
                assert not any(q[n] for n in range(13,MAX_N+1) if n%2 != ODD[f]%2)
                qa[f]+=q
                pa[f]+=p
                out[f]+=evaluate(q,p,arb((17*D)**2)/rho**hits)
        for f in FLUX:
            for n in range(4,13):
                coeff=[check[link,f,n,r] for r in range(n+1)]
                assert qa[f][n]*12*SIZES[link]==sum(coeff),(link,f,n,qa[f][n],SIZES[link],coeff)
                exact=sum(z*RO**r for r,z in enumerate(coeff))/(12*SIZES[link])
                major=F(int(pa[f][n])*5**n,(17*D)**2)*RO**hits
                assert exact<=major
                if n<=7:
                    assert exact==major
        return out
    return single,{e:double(e) for e in ORBITS}



def rotate(x,d):
    def rot(f):
        return f^((1<<d)|1) if (f&1)!=((f>>d)&1) else f
    return [x[rot(f)] for f in FLUX]


def bound(lines):
    mark=Mark()
    loops,audit=short_words(mark)
    raw,tab=tables(lines)
    raw0,plain=visit.raw_counts(loops)
    inputs=loops,visit.cyclic_caps(visit.load_counts(audit),plain),raw0
    u,co=path_parameters(arb(B))
    X,(Z0,exc),_=visit.sectors(*inputs,u,co,arb(Q))
    Z=[Z0[r] for r in ODD]
    sm,mass=mark.eval(loops,u,co)
    long,second=edge_bounds(raw,tab,u,co,mark.check)
    tail=1500*(5*u*arb(RO))**181/(1-5*u*arb(RO))/arb(RO)**125
    root=sm[ORIGIN]
    single=[a+b+tail/375 for a,b in zip(root,long)]
    y0=conv(Z,single)
    y0[0]-=16*u**6
    y=[max(y0[f].upper() for f in FLUX if ODD[f]==r) for r in range(4)]
    for r in [0,3]:
        y[r]=min(y[r],(exc[0][r]/375-(16*u**6 if r==0 else 0)).upper())
    lo,hi={},{}
    for e,other in second.items():
        d=e[1]
        prod=conv(single,rotate(single,d))
        joint=[a+b+c+tail/375 for a,b,c in zip(sm[e],other,prod)]
        upper=conv(Z,joint)
        if e in (CORNER,OPPOSITE):
            lower=[A(0)]*8
            for s,t in product(range(2),repeat=2):
                q=[m-s*a-t*b+s*t*c for m,a,b,c in zip(mass,root,rotate(root,d),sm[e])]
                lower=[z+(1-2*((s+t)%2))*w for z,w in zip(lower,group_exp(q))]
            lower[0]-=4*u**6
            upper[0]-=4*u**6
            assert all(0<x<z for x,z in zip(lower,upper))
            hi[e]=[(1-min(lower[f].lower() for f in FLUX if ODD[f]==r)/y[r]).upper()
                   for r in range(4)]
        lo[e]=[(1-max(upper[f].upper() for f in FLUX if ODD[f]==r)/y[r]).lower()
               for r in range(4)]
    return X,y,lo,hi,inputs


C, MU, ALPHA, GAMMA = F(2008,10000), F(723,1000), F(535,1000), F(63,100)
MILLION=10**6


def tree_data(witness):
    """Exact gauge-cut tests. All lambda and weight rescalings preserve these matrices."""
    sizes=Counter(LARGE.values())
    result=[]
    for packet in witness['tree_cuts']:
        for row in packet:
            U={tuple(x) for x in row['vertices']}
            assert len(U)==len(row['vertices']) and U<=set(lat.coords)
            assert ZERO in U and vector(0) not in U
            assert sum(lat.step(x,d) in U for x in U for d in range(0,6,2))==len(U)-1
            reached={ZERO}
            for _ in range(len(U)):
                reached|={lat.step(x,d) for x in reached for d in range(6)} & U
            assert reached==U
            ends=lat.boundary(U)
            lam=F(row['lambda_millionths'],MILLION)
            w=[F(v,MILLION) for v in row['weights_millionths']]
            assert lam>0 and len(ends)==len(w) and min(w)>0
            c=[C*int(e in lat.faces[ORIGIN]) for e in ends]
            a=[[(1-lam/w[i])*(1-c[i]**2) if i==j else
                -C*int(y in lat.faces[x])-c[i]*c[j] for j,y in enumerate(ends)]
                for i,x in enumerate(ends)]
            for k,z in enumerate(a):
                assert z[k]>0
                for i in range(k+1,len(a)):
                    scale=a[i][k]/z[k]
                    if scale:
                        for j in range(k+1,i+1):
                            a[i][j]-=scale*a[j][k]
            # Entries below the diagonal suffice by symmetry.
            v=Counter()
            for e,q in zip(ends,w):
                v[LARGE[e]]+=q/sizes[LARGE[e]]
            result.append((lam,v))
    return result


def credit(trees,coeff,budget):
    cost=Counter()
    saving=F(0)
    for k,z in coeff.items():
        a,w=trees[int(k)]
        assert type(z)==int and z>=0
        saving+=a*F(z,MILLION)
        for e,v in w.items():
            cost[e]+=v*F(z,MILLION)
    assert all(0<=cost[e]<=budget[e] for e in ORBITS)
    assert set(cost)<=set(ORBITS)
    return saving


def prices(r,low,high,t):
    # Each oriented edge of a face has two identical corner coefficients.
    # Its one opposite coefficient can differ from that of the transverse pair.
    a,b=low[CORNER],low[OPPOSITE]
    v,w=high[CORNER],high[OPPOSITE]
    costs=[]
    cap=dict(low)
    cap[CORNER]=cap[OPPOSITE]=F(1)
    for c in (a,v,b,w,t):
        for o in (b,w,c,t):
            if not (a<=c<=v and b<=o<=w):
                continue
            h=min(c,o) if r in (0,3) else min(c,t)
            costs.append(4*((1-MU)*h+C*(2*(c-h)+abs(o-h))))
            for e,z in ((CORNER,c),(OPPOSITE,o)):
                cap[e]=min(cap[e],ALPHA*h+(z-h)+C*abs(z-h))
    s=min(low.values())
    assert 0<s<=min(a,b,t) and min(cap.values())>0
    # After the common shift by s all joint terms can be dropped.
    assert min(cap[CORNER],cap[OPPOSITE]) >= ALPHA*s
    assert all(z>=s for e,z in cap.items() if e not in (CORNER,OPPOSITE))
    # Every occupied link continues at each endpoint along an occupied
    # distinct edge. Any slack in the diagonal Y_i <= y covers the
    # Lipschitz loss of decreasing c_1+c_2 to the following cap.
    limit=2-low[((1,0,0),0)]/2
    assert 2*a<limit and C<1 and 1-MU+C<1
    def price(c):
        z=[]
        for o in (b,w,c):
            if b<=o<=w:
                h=min(c,o) if r in (0,3) else min(c,t)
                z.append(2*((1-MU)*h+C*(2*(c-h)+abs(o-h))))
        return max(z)
    grid={a,v,b,w,t,limit/2}
    grid.update(limit-x for x in list(grid))
    if r in (0,3):
        best=max(2*price(c) for c in grid if a<=c<=v and 2*c<=limit)
    else:
        best=max(price(c)+price(d) for c,d in product(grid,repeat=2)
                 if a<=c<=v and a<=d<=v and c+d<=limit)
    assert best<=max(costs)
    return best,cap,s


def operators(witness,trees,y,lo,hi):
    coeff=json.loads((ROOT/'data/wilson_marked_cut_weights.json').read_text())
    first={i:MILLION for i in range(len(witness['tree_cuts'][0]))}
    heat=credit(trees,first,{e:ALPHA if e in hi else F(1) for e in ORBITS})
    assert 4*MU-3+heat>=GAMMA==replay.G
    rows=[]
    for r,(z,w) in enumerate(coeff):
        low={e:F(-up(-q[r]),DEN) for e,q in lo.items()}
        high={e:F(up(q[r]),DEN) for e,q in hi.items()}
        cost,cap,s=prices(r,low,high,F(z,1000))
        gain=credit(trees,w,cap)
        j=cost-gain
        j1=cost-(3-4*MU)*s
        a,b,n=replay.tangents(j,s,j1)
        op=up(arb(F(up(y[r]),DEN)*(1+j/GAMMA)))
        rows.append(dict(odd=r,c0=str(a),c1=str(b),tangents=n,
                         y=up(y[r]),operator_upper=op,upper_cost=str(cost),
                         gain=str(gain),j=str(j),j1=str(j1),s=str(s),
                         corner=[str(low[CORNER]),str(high[CORNER])],
                         opposite=[str(low[OPPOSITE]),str(high[OPPOSITE])]))
    return rows


def estimate(rows,X,star,limit=F(53773,100000)):
    u=visit.character(1,arb(B))
    L=A(109551078)/DEN
    assert L<1+1500*u**6+246000*u**12
    assert 4-8*u**2/(arb(Q)-4*u**2)-9000*u**6-12*246000*u**12>0
    total=F(0)
    effective=[]
    for i,row in enumerate(rows):
        a,b=arb(F(row['c0'])),arb(F(row['c1']))
        rem=X[i]-(375*u**4*(arb(Q)-4*u**2) if i==0 else 0)
        assert rem>0
        residual=arb(limit)*rem+(375*u**4*A(star)/DEN if i==0 else 0)
        v=up(a*X[i]+b*residual)
        effective.append(v)
        total+=F(MULT[i]*v*row['operator_upper']**3,109551078**4)
    return dict(upper=up(arb(total)),effective=effective,star=star,limit=str(limit))



def verify_local(w,bits):
    # Replay only finite local inequalities. No transfer determinants or
    # floating point proposals enter these checks.
    from itertools import combinations_with_replacement
    for part in ('memory','star','fourlink','sharp'):
        sys.path.insert(0,str(local.PHYSICAL/part))
    import gram,cert,matrices
    import wilson_entropy_extension as ent
    import wilson_window_thermal as thermal
    import wilson_swarm_sectors as sectors
    ctx.prec=bits
    c=cert.c
    c.B=arb(B)
    end=c.ceiling(4*c.B*c.D)
    grid=[*range(0,512,32),*range(512,end,64),end]
    cells=list(zip(grid,grid[1:]))
    maxcorr=max(gram.pair(820,a,b) for a,b in combinations_with_replacement(cells,2))
    assert maxcorr<arb(C)
    for z in w['local_duals']:
        assert matrices.exact(z,723,535)<0
    size=c.ceiling(3*c.B*c.D)
    spans=[(x,min(x+170,size)) for x in range(0,size,170)]
    boxes=0
    for box in combinations_with_replacement(spans,4):
        v=cert.cell(box,MILLION)
        v[0]=min(v[0],200800)
        v[5]=min(v[5],v[4]+(v[0]**2*(MILLION-v[4])+MILLION**2-1)//MILLION**2)
        assert any(matrices.covers(z[0],v) for z in w['local_duals'])
        boxes+=1
    assert boxes==3060
    ctx.prec=bits
    b=arb(B)
    q,d2,mom=ent.characters(b,'1.12980',126)
    assert q.overlaps(arb(Q)) and d2<A(12549976)/DEN
    assert mom['full_normalizer_lower']>=94913291
    geo=sectors.geometry()
    replay.verify_modes(b,w)
    choices=strong.staple_geometry()
    cases=strong.free_sides()
    limit,m,sat=strong.geometry()
    assert limit<F(53773,100000)
    assert ((1-GAMMA/4)/(1-GAMMA/5))**2*(GAMMA/5+4*GAMMA**2/5)<limit
    # Full interval: diagonal cost at most .673 times centered mass.
    # At B use the sharper pointwise bound.
    cells1=thermal.sharpened_single(b)
    r=visit.elementary_residual(b)
    u=visit.character(1,b)
    diag=(arb(Q)-4*u**2)*673/1000
    star=up(((1+3*arb(C))*diag+3*(1-arb(C))*A(r['two'])/DEN)/4)
    return dict(pair_upper=up(maxcorr),pair_cells=len(cells),four_link_boxes=boxes,
                four_link_duals=len(w['local_duals']),geometry=geo,
                support_bound=str(limit),support_size=m,saturated=sat,
                staple_choices=choices,partial_staple_cases=cases,
                single_cells=cells1,residual=r,star=star,character=mom)


def solve(bits,lines):
    ctx.prec=bits
    X,y,low,high,inputs=bound(lines)
    w=json.loads((replay.SOURCE/'wilson_b0820_witnesses.json').read_text())
    trees=tree_data(w)
    rows=operators(w,trees,y,low,high)
    checks=verify_local(w,bits)
    ctx.prec=bits
    fixed=estimate(rows,X,checks['residual']['endpoint'])
    interval=estimate(rows,X,checks['star'])
    assert fixed['upper']<=208739 and interval['upper']<240000
    running=fixed['upper']
    stages=[]
    clocks=[]
    targets=(820000,820500,821000,821500,821650)
    for start in range(820000,targets[-1]+1,25):
        if start in targets:
            full=max(running,interval['upper'])
            clock=replay.clock(full,155,110)
            rate=clock['rate_lower_1e8']
            assert rate*clock['terminal']>15*DEN
            clocks.append(dict(endpoint_millionths=start,upper=full,gap_lower=rate,clock=clock))
        if start<targets[-1]:
            row=visit.continuation(inputs,start+25,running,132,start,rows)
            assert row['fourth']>running
            running=row['fourth']
            stages.append(row)
    assert running<=307274
    return dict(denominator=DEN,local=checks,trees=len(trees),
                max_length=MAX_N,marked_positions=len(ORBITS),sectors=rows,
                lower_d=[dict(link=e,d=[-up(-v) for v in low[e]]) for e in ORBITS],
                trace=list(map(up,X)),at_endpoint=fixed,below_endpoint=interval,
                continuation=stages,clocks=clocks)


def main(bits):
    with tempfile.TemporaryDirectory() as folder:
        exe=Path(folder)/'counter'
        program=ROOT/'scripts/wilson_visit_bound.cpp'
        subprocess.run(['c++','-std=c++17','-Wall','-Wextra','-O3',
                        '-fsanitize=signed-integer-overflow','-fno-sanitize-recover=all',
                        str(program),'-o',str(exe)],check=True)
        plain=subprocess.check_output([str(exe),str(MAX_N)])
        assert plain==(ROOT/'data/wilson_visit_counts.txt').read_bytes()
        data=subprocess.check_output([str(exe),str(MAX_N),'--pairs'])
        lines=data.splitlines()
        assert len(lines)==MAX_N-2
        return solve(bits,iter(lines))


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--bits',type=int,choices=(160,256),default=160)
    parser.add_argument('--write',action='store_true')
    args=parser.parse_args()
    record=json.dumps(main(args.bits),sort_keys=True,indent=2,allow_nan=False)+'\n'
    if args.write:
        (ROOT/'data/wilson_marked_pairs.json').write_text(record)
    print(record,end='')

