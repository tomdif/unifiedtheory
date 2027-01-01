"""Visit-weighted Wilson loop trace and conditional transfer calculation.

See WILSON_VISIT_BOUND.md. The integer recurrence is in wilson_visit_bound.cpp.
The older operator, feature and pressure assumptions still enter the gap.
"""
import argparse
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import factorial
import json
import sys
sys.dont_write_bytecode = True
from wilson_swarm_sectors import A, ROOT, DEN, ctx, up, arb, character
import wilson_mk_strong as strong
import wilson_820_replay as replay

if not __debug__:
    raise RuntimeError("Assertions must be enabled.")

D = 10**15
RO = F(17, 25)
MAX_N = 180
ZERO = (0, 0, 0)
FLUX = range(8)
REP = [0, 1, 3, 7]
MULT = [1, 3, 3, 1]
ODD = [bin(i).count("1") for i in FLUX]
DIRS = range(6)


def step(x, d):
    return tuple((a+(1-2*(d % 2))*(d//2 == i)) % 5 for i, a in enumerate(x))


def edge(x, d):
    return x if d % 2 == 0 else step(x, d), d//2


def short_words(mark=None):
    """Direct enumeration without the determinant or the old count files."""
    sites = list(product(range(5), repeat=3))
    dist = {x:sum(min(s, 5-s) for s in x) for x in sites}
    moves = {x:[(step(x,d), edge(x,d)) for d in DIRS] for x in sites}
    conflicts = {(x, j):set() for x in sites for j in range(3)}
    for x in sites:
        for i, j in combinations(range(3), 2):
            square = [(x,i), (x,j), (step(x,2*i),j), (step(x,2*j),i)]
            for a,b in permutations(square,2):
                conflicts[a].add(b)
    assert all(len(v) == 12 for v in conflicts.values())

    # Verify that nine different links always contain an independent
    # triple. In a counterexample at most four links can miss the root,
    # since those must be a clique. The other links form T.
    root = (ZERO,0)
    near = conflicts[root]
    def clique(es):
        return all(y in conflicts[x] for x,y in combinations(es,2))
    def triple(es):
        return any(all(y not in conflicts[x] for x,y in combinations(trio,2))
                   for trio in combinations(es,3))
    assert not any(clique(t) for t in combinations(near,4))
    for size in range(4,9):
        for t in combinations(near,size):
            if triple(t):
                continue
            assert size<8 and not clique(t)
            pool=set.union(*(conflicts[x] for x in t))-near-{root}
            pool={y for y in pool if not triple(t+(y,))}
            assert not any(clique(tail) for tail in combinations(pool,8-size))

    def private(es):
        singles = [i for i,k in Counter(es).items() if k == 1]
        for trio in combinations(singles,3):
            if all(j not in conflicts[i] for i,j in combinations(trio,2)):
                return 3
        if any(j not in conflicts[i] for i,j in combinations(singles,2)):
            return -2 if len(singles) == 2 else 2
        return int(bool(singles))

    loops, audit = Counter(), Counter()
    path = []
    heads = []
    def visit(x, last, used, mask):
        n = len(path)+1
        for d in range(min(6,2*used+1)):
            if d == (last ^ 1):
                continue
            y,e = moves[x][d]
            if dist[y] > 12-n:
                continue
            path.append(e)
            heads.append(y)
            axes, f = max(used,d//2+1), mask ^ (1 << (d//2))
            if y == ZERO and d != 1:
                repeats = n-len(set(heads))
                k = private(path)
                loops[n,repeats,k,ODD[f]] += 125*[0,6,24,48][axes]
                if mark is not None:
                    mark(path,axes,f,repeats,k)
                # Take the first step as the marked incoming arc. The allowed
                # signed permutations fixing that step only permute axes 1,2.
                for swap in range(2):
                    ff = f if not swap else (f&1) | ((f&2)<<1) | ((f&4)>>1)
                    audit[n,ff,repeats] += [0,1,4,8][axes]
            if n < 12:
                visit(y,d,axes,f)
            heads.pop()
            path.pop()
    visit(ZERO,-4,0,0)
    assert sum(loops.values()) == 321295500
    return loops,audit


def load_counts(audit):
    rows = (ROOT/"data/wilson_visit_counts.txt").read_text().splitlines()
    prefix = {2:[D]*15}
    raw = [D,D,D]
    costs = {}
    for n,line in enumerate(rows,3):
        j,*op,p,q0,q1,q2,q3,q4,q5,q6,q7 = map(int,line.split())
        column=[q0,q1,q2,q3,q4,q5,q6,q7]
        assert len(op)==15
        assert j == n and len(column) == 8
        assert all(0 <= a <= D for a in (*op,p,*column))
        prefix[n]=op
        raw.append(p)
        assert all(column[f] == 0 for f in FLUX if (n-ODD[f])%2)
        if n <= 12:
            for f in FLUX:
                exact = sum(audit[n,f,k]*RO**k for k in range(n+1))/(2*5**n)
                assert exact <= F(column[f], D)
                if n <= 7:
                    assert exact == F(column[f],D)
        costs[n]=column
    assert len(rows) == MAX_N-2
    return costs,prefix,raw


def cyclic_caps(data,plain):
    columns,prefix,raw=data
    caps={}
    for n in range(13,MAX_N+1):
        one=all_flux=D*D
        for j in range(2,n+1):
            size=n-j+2
            # The exponent is fixed by Jensen over cyclic shifts.
            p=min(i for i in range(3,18) if i**size*25**(n-size)>=17**n)
            h=prefix[size][17-p]
            one=min(one,h*raw[j])
            all_flux=min(all_flux,h*plain[j])
        caps[n]=[]
        for r in range(4):
            group=sum(columns[n][f] for f in FLUX if ODD[f]==r)
            caps[n].append(min(F(group,D),F(one*MULT[r],D**2),F(all_flux,D**2)))
    return caps


def path_parameters(b,mag=None):
    u=character(1,b)
    c=character(2,4*(b if mag is None else mag))
    rho=arb(RO)
    q=A(1009)/1000
    assert 2*q*q/3 < rho and 5*u < 1
    def radial(i,y):
        if y.is_zero():
            return A(1)
        return (2 if i==1 else 6 if i==2 else 1)*y.bessel_i(i+1)/(y/2)**(i+1)
    for n in range(256):
        a,z=n*b/256,(n+1)*b/256
        assert radial(0,z)*radial(2,z) < q*q*radial(1,a)**2
    assert b/(4*u) < q*102/100
    assert F(102,100)**3*F(3,4)<1 and F(102,100)*3/5<1
    f,R,P=1+3*c,1+3*c*c,1+3*c**3
    assert rho**2*f<R
    assert all(x < 1 for x in (rho**2*R,rho**3*f,4*rho**4))
    coeff={0:A(4),1:max(f,4*rho**2),-2:max(R,4*rho**3),2:R,3:P}
    assert coeff[1]*rho**2<A(11)/10 and 4*rho**4<A(11)/10
    return u,coeff


def sectors(loops,costs,returns,u,coef,Q):
    rho=arb(RO)
    values=[A(0) for i in range(4)]
    degree=[A(0) for i in range(4)]
    small=[[A(0)]*4 for _ in range(13)]
    for (n,m,k,r),count in loops.items():
        amount=u**n*(Q if n==4 else coef[k]*rho**m)*count/(2*n*MULT[r])
        values[r]+=amount
        degree[r]+=n*amount
        small[n][r]+=amount
    assert Q>A(11)/10
    short=[up(y) for y in values]
    for n in range(13,MAX_N+1):
        # Compute the unweighted return probability in each winding class
        # from exact nonbacktracking vertex counts below.
        unweighted=returns[n]
        # For a class containing at most a single-use links,
        # the number of repeat visits is at least ceil((n-a)/2).
        ratios=[]
        for k,a in [(0,0),(1,4),(-2,2),(2,8)]:
            t=rho**((n-a+1)//2)
            ratios.append(((coef[k]-coef[3])*t/(1-t)).upper())
        penalty=max(ratios)
        assert 0<penalty<coef[3]
        for r in range(n%2,4,2):
            w=costs[n][r]
            amount=((coef[3]-penalty)*(5*u)**n*750*arb(w)/MULT[r]
                    +penalty*u**n*unweighted[r])/(2*n)
            values[r]+=amount
            degree[r]+=n*amount
    # At n > MAX_N at least n-125 steps are repeats. Use 4 for every
    # squared trace and bound the total number of words by 750*5^n.
    t=5*u*rho
    assert 0<t<1
    total=1500*t**(MAX_N+1)/((1-t)*rho**125)
    for r in range(4):
        values[r]+=total/(MAX_N+1)
        # Include the reserve for at most 13 subtracted degrees.
        degree[r]+=total*(MAX_N+14)/(MAX_N+1)
    def sign(x,y):
        return 1-2*(ODD[x&y]%2)
    def transform(xs):
        return [sum(sign(f,h)*xs[f] for f in FLUX) for h in FLUX]
    L=transform([values[r] for r in ODD])
    J=transform([degree[r] for r in ODD])
    x=transform([t.exp() for t in L])
    length=transform([t.exp()*v for t,v in zip(L,J)])
    Z=[x[f]/8 for f in REP]
    # Convolve all loop collections of total degree strictly below 13.
    tiny=[[A(0) for f in FLUX] for k in range(13)]
    tiny[0][0]=A(1)
    for k in range(4,13):
        for f in FLUX:
            tiny[k][f]=sum(n*small[n][ODD[g]]*tiny[k-n][f^g]
                           for n in range(4,k+1) for g in FLUX)/k
    def excess(h):
        return [length[f]/8-h*Z[i]+sum((h-k)*tiny[k][f] for k in range(h))
                for i,f in enumerate(REP)]
    raw=(Z,[excess(h) for h in range(14)])
    X=list(Z)
    X[0]-=1+1500*u**6
    return X,raw,dict(short=short,log_activity=[up(y) for y in values],
                  trace=[up(y) for y in X],total_degree=[up(length[i]/8) for i in REP],
                  degree_tail_1e12=up(total,10**12))


def raw_counts(loops):
    # Integer endpoint counts on the lifted 10^3 torus, fixing the first
    # arc in direction zero and forbidding reversal across the closing seam.
    def move(x,d):
        return tuple((a+(1-2*(d%2))*(d//2==i))%10 for i,a in enumerate(x))
    sites=list(product(range(10),repeat=3))
    keys={x:i for i,x in enumerate(sites)}
    prev=[keys[move(x,d^1)] for x in sites for d in DIRS]
    state=[0]*6000
    state[0]=1
    answer={}
    plain={}
    folded=[[6*keys[tuple(x[k]+5*((f>>k)&1) for k in range(3))]+d
             for f in FLUX] for x in product(range(5),repeat=3) for d in DIRS]
    for n in range(1,MAX_N+1):
        totals=[sum(state[i:i+6]) for i in range(0,6000,6)]
        state=[totals[j]-state[6*j+((i%6)^1)] for i,j in enumerate(prev)]
        ma=max(sum(state[i] for i in ids) for ids in folded)
        plain[n]=(ma*D+5**n-1)//(5**n)
        by_class=[0]*4
        for f in FLUX:
            y=tuple(5*((f>>i)&1) for i in range(3))
            by_class[ODD[f]]+=750*state[6*keys[y]]
        if n<=12:
            for r in range(4):
                assert by_class[r]==sum(c for (l,_,_,q),c in loops.items()
                                         if l==n and r==q)
        assert all(t%u==0 for t,u in zip(by_class,MULT))
        answer[n]=[t//u for t,u in zip(by_class,MULT)]
    return answer,plain


def weighted_trace(X,u,c,Q,star):
    src=json.loads((replay.SOURCE/"wilson_b0820_certified_result.json").read_text())
    witness=json.loads((replay.SOURCE/"wilson_b0820_witnesses.json").read_text())
    old=json.loads((ROOT/"data/wilson_820_replay.json").read_text())
    assert src["beta_upper"]=="820/1000" and src["endpoint_vacuum_lower"]==109551078
    assert A(witness["q_target_str"]).overlaps(Q)
    groups,_=replay.feature_data(u,c[3],c[2],Q,A(star)/DEN,witness["loops8_classes"])
    cap=A(53773)/100000
    total=F(0)
    rows=[]
    for i,(q,w) in enumerate(zip(old["sectors"],src["fluxes"])):
        assert q["odd"]==w["odd"]==i and q["sectors"]==MULT[i]
        assert X[i]<A(w["trace_upper"])/DEN
        t0,t1=arb(F(q["c0"])),arb(F(q["c1"]))
        R=cap*X[i]
        assert X[i]>sum(t for t,g in groups[i])
        for t,g in groups[i]:
            if g<cap:
                R-=t*(cap-g)
        eff=up(t0*X[i]+t1*R)
        assert 0<eff<q["trace_upper"]
        total+=F(MULT[i]*eff*q["operator_upper"]**3,src["endpoint_vacuum_lower"]**4)
        rows.append(eff)
    return dict(weighted=rows,fourth=up(arb(total)))



def elementary(mag):
    # Formula (6) of fourlink/path.md. The background contains three staples.
    c=[A(1)]+[character(j,mag) for j in range(1,14)]
    a=[A(1)]+[character(j,3*mag) for j in range(1,12)]
    rem=2*13**2*((3*mag/2)**12/factorial(13))**4
    assert (A(14)/13)**2*(3*mag/28)**4<A(1)/2
    z=1-sum((j+1)**2*a[j]**4*c[j] for j in range(1,12))-rem
    assert z>0
    v=3*c[2]+3*rem
    for j in range(1,12):
        v+=(j+1)*a[j]**4*sum((k+1)*c[k] for k in range(abs(j-2),j+3,2))
    return (1+v/z).upper()


def mean_square(b):
    # Let k bound every mean squared single-link conditional mean.
    # Cross terms in each field are bounded by k, since the opposite
    # parallel links are conditionally independent. Jensen closes it.
    k = character(1,4*b)**2
    gamma = 8/(6+2*b*b)
    for _ in range(20):
        x = b*b*(4+12*k)
        k = min(k.upper(), (x/(16+gamma*x)).upper())
    return k


def pressure(lo, hi, cells=128):
    total = A(0)
    step = (hi-lo)/cells
    for i in range(cells):
        a, b = lo+i*step, lo+(i+1)*step
        u, v = character(1,a), character(1,b)
        r = [A(1)] + [character(j,b) for j in range(1,13)]
        y = [A(1)] + [character(j,3*b) for j in range(1,12)]
        # c_j' = (j/t - c_1)c_j + c_{j+1}, for t <= 1.65.
        assert 1/b > v and 3*b < 5
        n = sum((j+1)**2*((j/a-u)*r[j]+r[j+1])*y[j]**4 for j in range(1,12))
        n += 2*13**2*((3*b/2)**12/factorial(13))**4
        # The fields in the three residual staples have a uniform second moment.
        w = (3*b)**2 if (3*b)**2 < 16 else A(16)
        assert (3*b)**2 < 48
        H = w/(4+w/(6+w/8))**4
        k = mean_square(b)
        scale = H*b*b*(3+6*k)/y[1]**4
        extra = scale*n/(1+4*u*scale*y[1]**4)
        assert extra < 1/b-v
        total += (v+extra)*step
    return total.upper()


def continuation(inputs,end,threshold,shift_milli,start=820000,operator_rows=None):
    lo,hi=arb(strong.B),arb(F(end,10**6))
    shift=A(shift_milli)/1000
    def raw(mag):
        u,c=path_parameters(hi,mag)
        return sectors(*inputs,u,c,elementary(mag))[1]
    ys,_=raw(hi+shift)
    _,excess=raw(hi)
    ly2=strong.flat(hi,2*hi,F(258,100),F(183,100))
    ps=pressure(hi,hi+shift)
    pt=pressure(hi,2*hi)
    u=character(1,lo)
    temporal=375*(pt-(2*lo.bessel_i(1)/lo).log())
    denom=-lo*character(1,hi).log()
    if operator_rows is None:
        operator_rows=json.loads((ROOT/"data/wilson_820_replay.json").read_text())["sectors"]
    vac=A(109551078)/DEN
    assert 1+1500*u**6+16*15375*u**12>=vac
    ratios=[]
    initial=[]
    for i,y in enumerate(ys):
        a=A(operator_rows[i]["operator_upper"])/DEN/vac
        rate=((y/(vac*a)).log()+375*ps)/shift-375*u
        rate+=(ly2+temporal-2*(vac*a).log())/denom
        assert rate>0
        initial.append(rate)
        ratios.append(a*(rate*(hi-lo)).exp())
    c=A(threshold)/DEN
    g=[m*q**3/(c*vac) for m,q in zip(MULT,ratios)]
    spatial=(375*ps+sum(y*z for y,z in zip(ys,g)).log())/shift-375*u
    by_degree=[(k+sum(y*z for y,z in zip(row,g)))/lo for k,row in enumerate(excess)]
    h=min(range(len(by_degree)),key=lambda k:up(by_degree[k]))
    temp=by_degree[h]
    slope=4*(spatial+temp)
    assert slope>0
    return dict(end_millionths=end,shift=shift_milli,logY2=up(ly2),pressures=[up(ps),up(pt)],
                spatial_trace=list(map(up,ys)),eigen_slope=list(map(up,initial)),
                ratios=list(map(up,ratios)),spatial=up(spatial),temporal=up(temp),
                h=h,excess=list(map(up,excess[h])),slope=up(slope),
                start_millionths=start,threshold=threshold,
                fourth=up(c*(slope*arb(F(end-start,10**6))).exp()))


def elementary_residual(b):
    # WILSON_MK_STRONG sections 3-4 and WILSON_WINDOW_THERMAL section 6.
    # The unoccupied field is averaged in the full magnetic measure.
    prob = mean_square(b)
    x = b*b*(3+6*prob)
    a = 3*b
    tilt = character(2,a)
    normalizer = A(94913291)/DEN
    def one(h,v):
        return (A(1)/1000+x/(1+x/h)*(A(8)/1000+v*(1+3*tilt**3)/4))/normalizer
    scale = a*a/(4+a*a/(6+a*a/8))**4/character(1,a)**4
    assert a*a < 16
    two = A(12549976)/DEN*scale*x
    C = A(2008)/10000
    def star(d):
        return ((1+3*C)*d+3*(1-C)*two)/4
    endpoint=one(16,A(218)/1000)
    interval=one(14,A(1)/4)
    assert star(endpoint)<star(interval)<A(11977653)/DEN
    return dict(mean_square=up(prob),x=up(x),two=up(two),endpoint_one=up(endpoint),
                interval_one=up(interval),endpoint=up(star(endpoint)),interval=up(star(interval)))


def main(bits):
    ctx.prec = bits
    loops,audit = short_words()
    raw,plain = raw_counts(loops)
    cap = cyclic_caps(load_counts(audit),plain)
    inputs = loops,cap,raw
    b = arb(strong.B)
    u,c = path_parameters(b)
    Q = A(112980)/100000
    assert 4-8*u**2/(Q-4*u**2)-9000*u**6-12*246000*u**12>0
    X,_,s = sectors(*inputs,u,c,Q)
    d = elementary_residual(b)
    fixed = weighted_trace(X,u,c,Q,d['endpoint'])
    interval = weighted_trace(X,u,c,Q,d['interval'])
    assert fixed['fourth']<=241515 and interval['fourth']<=242358
    running = fixed["fourth"]
    stages = []
    clocks = []
    targets = (820000,820500,820900,821000,821050)
    for start in range(820000,821051,25):
        if start in targets:
            full = max(running,interval['fourth'],225415)
            clock = replay.clock(full,155,110)
            rate = clock["rate_lower_1e8"]
            assert rate*clock["terminal"] > 15*DEN
            clocks.append(dict(endpoint_millionths=start,upper=full,gap_lower=rate,clock=clock))
        if start < targets[-1]:
            row = continuation(inputs,start+25,running,132,start)
            assert row['fourth'] > running
            running=row['fourth']
            stages.append(row)
    assert stages[-1]["fourth"]<=307457
    return dict(denominator=DEN,operator_inputs_recomputed=False,
                short_rooted_oriented=sum(loops.values()),max_length=MAX_N,
                counts_scale=D,base=s,base_residual=d,at_endpoint=fixed,
                below_endpoint=interval,continuation=stages,clocks=clocks)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--bits', default=160, type=int, choices=(160,256))
    parser.add_argument('--write', action='store_true')
    args = parser.parse_args()
    record = json.dumps(main(args.bits), indent=2, sort_keys=True, allow_nan=False)+'\n'
    if args.write:
        (ROOT/'data/wilson_visit_bound.json').write_text(record)
    print(record, end='')

