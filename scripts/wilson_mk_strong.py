#!/usr/bin/env python3
"""A direct finite Wilson continuation from the conditional 0.820 sector data."""
import argparse
from fractions import Fraction as F
import json
from itertools import combinations, product
from math import factorial
import sys
sys.dont_write_bytecode = True
if not __debug__:
    raise RuntimeError("Run without -O to retain all exact and interval checks.")
from wilson_swarm_sectors import A, DEN, ROOT, arb, character, ctx, up

B = F(41, 50)


def single(b):
    # Normalizer Z and twice the degree-one multiplier divided by argument.
    # The two power series use y = argument squared.
    z = [A(1)/(4**j*factorial(j)*factorial(j+1)) for j in range(21)]
    p = [q/(i+2) for i, q in enumerate(z)]
    tail = A(2)*11**21/(4**21*factorial(21)*factorial(22))
    def eval_poly(coeff, y):
        v = A(0)
        for a in reversed(coeff):
            v = v*y+a
        return v+A(0, tail.upper())
    def pair(y):
        w = eval_poly(z, y)
        return w, eval_poly(p, y)/w
    zb, pb = pair(b*b)
    count = 0
    def check(r0, r1, t0, t1, depth):
        nonlocal count
        r, t = r0.union(r1), t0.union(t1)
        y = b*b+r*r+2*r*b*t
        y = max(A(0), y.lower()).union(y.upper())
        assert y.upper() < 11 or depth < 5
        if y.upper() < 11:
            zs, ps = pair(y)
            zr = eval_poly(z, r*r)
            lhs = zs/(zr*zb)*(ps*r*t+b*(ps-pb))**2
            # Positive lower endpoint for the comparison on the whole box.
            v = max(A(0), t0.lower(), -t1.upper())
            rhs = A(1)/1000 + r0*r0/(1+r0*r0/14)*(A(8)/1000+v*v/4)
            if lhs < rhs:
                count += 1
                return
        assert depth < 50
        if (r1-r0).upper() > (t1-t0).upper():
            mid = (r0+r1)/2
            check(r0,mid,t0,t1,depth+1)
            check(mid,r1,t0,t1,depth+1)
        else:
            mid = (t0+t1)/2
            check(r0,r1,t0,mid,depth+1)
            check(r0,r1,mid,t1,depth+1)
    check(A(0), 3*b, A(-1), A(1), 0)
    return count


def plaquette():
    b, a = arb(B), 3*arb(B)
    m = character(1, 4*b)
    x = b*b*(3+6*m*m)
    L = A(94913291)/DEN
    ca = [character(j,a) for j in range(1,12)]
    cb = [character(j,b) for j in range(1,12)]
    def tail(p):
        assert (A(14)/13)**2*(a/28)**p < A(1)/2
        return 2*13**2*((a/2)**12/factorial(13))**p
    def low(p):
        return 1-sum((j+2)**2*v**p*cb[j] for j,v in enumerate(ca))-tail(p)
    J = ca[0]**2*((1+3*ca[1]**2)/4).sqrt()+tail(2)
    J += sum((j+1)**2*ca[j-1]**2*j*(b/2)**(j-1)/(2*factorial(j+1)) for j in range(2,12))
    assert low(4)>L and low(2)>0 and 4*J**2/(low(2)*low(4)) < A(12549976)/DEN
    one = (A(1)/1000+x/(1+x/14)*(A(8)/1000+(1+3*character(2, a)**3)/16))/L
    scale = a*a/(4+a*a/(6+a*a/8))**4/character(1, a)**4
    assert a*a < 8
    two = A(12549976)/DEN*scale*x
    C = A(2008)/10000
    star = ((1+3*C)*one+3*(1-C)*two)/4
    return dict(cells=single(b), one=up(one), two=up(two), star=up(star))


def flat(b, limit, Q, R):
    u = character(1, b)
    assert 5*u < 1 and (b/(4*u))**2 < A(3)/2
    cs = [1, (A(5).sqrt()-1)/4, -(A(5).sqrt()+1)/4]
    logdet = 250*(1-u*u).log()
    for i,j,k in product(range(3), repeat=3):
        v = 1+5*u*u-2*u*(cs[i]+cs[j]+cs[k])
        assert v > 0
        logdet += 2**(int(i>0)+int(j>0)+int(k>0))*v.log()
    cq, cr = arb(Q), arb(R)
    v = character(2,4*limit)
    assert 1+3*v < cq and 1+3*v*v < cr < cq
    q = b/(4*u)
    a2 = A(2)/3*q*q
    assert 1 < q and a2 < 1 and 4*a2**4 < cr
    assert cq*a2**2 < cr and cq*4*q*q/9 < cr
    return (-cr*logdet/2+(cq-cr)*375*u**4).upper()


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
        scale = H*b*b*(3+6*character(1,4*b)**2)/y[1]**4
        extra = scale*n/(1+4*u*scale*y[1]**4)
        assert extra < 1/b-v
        total += (v+extra)*step
    return total.upper()


def continued(end, dt=F(1,4), floor=F(27,10000)):
    lo, hi = arb(B), arb(end)
    logY1 = flat(hi,hi+arb(dt),F(225,100),F(155,100))
    logY2 = flat(hi,2*hi,F(258,100),F(183,100))
    shift = arb(dt)
    u = character(1,lo)
    p_sp = pressure(lo, hi+shift)
    p_tm = pressure(lo, 2*hi)
    def rates(ls, lt):
        sp = (logY1+ls+375*p_sp)/shift-375*u
        tm = (logY2+lt+375*(p_tm-(2*lo.bessel_i(1)/lo).log()))/(-lo*character(1,hi).log())
        return sp, tm
    a, q = A(12)/100, A(1)/8
    e1, e2 = rates(-a.log(),-2*a.log())
    assert a*((e1+e2)*(hi-lo)).exp()<q
    sp, tm = rates((q**3/arb(floor)).log(), (q**2/arb(floor)).log())
    assert e1+e2 < 128 and a*(128*(hi-lo)).exp() < q
    assert 4*(sp+tm) < 463
    return dict(logY_sp=up(logY1), logY_tm=up(logY2), pressure_sp=up(p_sp),
                pressure_tm=up(p_tm), single_sp=up(e1), single_tm=up(e2),
                thermal_sp=up(sp), thermal_tm=up(tm))


# Maximum numbers of full plaquettes for support sizes below twelve.
FULL = {6: 0, 7: 2, 8: 2, 9: 3, 10: 3, 11: 4}


def staple_geometry():
    # Build the incidence structure without assuming the conflict graph.
    def step(x, axis):
        return tuple((n+(axis == j)) % 5 for j,n in enumerate(x))
    links = {}
    for x in product(range(5), repeat=3):
        for i,j in combinations(range(3),2):
            p = frozenset(((x,i),(step(x,i),j),(step(x,j),i),(x,j)))
            for e in p:
                links.setdefault(e,set()).add(p)
    assert len(links) == 375
    selections = 0
    for e,faces in links.items():
        assert len(faces) == 4
        for choice in product(*(p-{e} for p in faces)):
            assert len(set(choice)) == 4
            conflicts = [(u,v) for u,v in combinations(choice,2) if links[u] & links[v]]
            assert all(len({e[1],u[1],v[1]}) == 3 for u,v in conflicts)
            # Thus the conflicts are bipartite on the two transverse axes.
            # The induced graph on j side links has at most floor(j^2/4) edges.
            assert len(conflicts) <= 4
            selections += 1
    assert selections == 375*3**4
    for m,limit in FULL.items():
        v = next(j for j in range(4,m+1) if j**j >= 4**m)
        if m == 6:
            assert v == 6 and limit == 0
            continue
        def components(j):
            # A disconnected support on eight vertices has just eight edges.
            return 1 if j == 8 and m > 8 else j//4
        assert max(m-j+components(j) for j in range(v,m+1)) == limit
    return selections


def free_sides():
    # A partial staple with occupied opposite has a missing side link.
    # Conflicts between two such choices require perpendicular directions.
    from wilson_820_replay import SOURCE
    w = json.loads((SOURCE/'wilson_b0820_witnesses.json').read_text())
    lines = list(zip(w['mode_constants'], w['mode_slopes']))
    assert lines == [(356,49),(423,38),(466,32),(542,23),(786,0)]
    b = arb(B)
    mu = character(1, 4*b)
    trials = 0
    for h in range(5):
        for k in range(h+1):
            # Ordered pairs from h-k vertices of the four-direction square.
            conflicts = 2*((h-k)**2//4)
            moment = b*b*(4+k*(k-1)+2*k*(4-k)*mu+(4-k)*(3-k)*mu**2
                          +conflicts*mu*(1-mu))
            assert any(a+d*moment < 630+43*arb(F(h+2*k, 3)) for a,d in lines)
            trials += 1
    return trials


def geometry():
    # For each transverse torus cardinality, bound the number of ordered
    # parallel neighboring pairs by decomposing into five rows.
    edge = [0]*26
    for w in product(range(6),repeat=5):
        e = sum((5 if a == 5 else max(0,a-1))+min(a,b) for a,b in zip(w,w[1:]+w[:1]))
        edge[sum(w)] = max(edge[sum(w)], 2*e)
    b, d, c = F(630,1000), F(43,1000), F(786,1000)
    gamma = F(63,100)
    worst = []
    for m in range(6,376):
        # Minimum possible number of incident vertices by entropy.
        v = next(v for v in range(4,min(m,125)+1) if v**v >= 4**m)
        for saturated in (False, True):
            if saturated and (m%4 or m > 50):
                continue
            maximum = min(25, m//2 if saturated else (m-1)//2)
            H = max(F(edge[j],j) for j in range(1,maximum+1))
            extra = 0 if saturated else 2*(m-v)
            slope = F(4) if extra <= 2 else F(11,2)
            corners = min(8*m, 2*m+slope*extra)
            co = min(F(3,4)*m*m, corners+m*H)
            non = m*m-m-co
            assert non >= 0
            effective = H
            if m in FULL:
                effective = min(H, (H+F(8*FULL[m],m))/3)
            R = min(c,b+d*effective)-(1-c)*b*non/(m*m)
            K = ((1-gamma/4)/(1-gamma/m))**2
            if m in (7,9):
                # One high degree costs a fixed discount. A fundamental-only
                # support is a cycle, or a disjoint-edge square and five-cycle.
                fcorner = 2*m+(8 if m == 9 else 0)
                fco = min(co,fcorner+m*H)
                faces = 0 if m == 7 else 1
                eff = min(effective, (H+F(8*faces,m))/3)
                full = min(c,b+d*eff)-(1-c)*b*(m*m-m-fco)/(m*m)
                R = max(full, R-c*(b-F(369,1000))/m)
            worst.append((K*R,m,saturated))
    return max(worst)


def starting(star, cap):
    from wilson_820_replay import SOURCE, G, feature_data
    src = json.loads((SOURCE/'wilson_b0820_certified_result.json').read_text())
    w = json.loads((SOURCE/'wilson_b0820_witnesses.json').read_text())
    prev = json.loads((ROOT/'data/wilson_820_replay.json').read_text())
    assert src['denominator'] == prev['denominator'] == DEN
    assert src['heat']['heat_gap_lower'] >= G*DEN
    assert src['endpoint_vacuum_lower'] == 109551078
    b = arb(B)
    u, c = character(1,b), character(2,4*b)
    groups, gen = feature_data(u, 1+3*c**3, 1+3*c**2, A(112980)/100000,
                               A(star)/DEN, w['loops8_classes'])
    assert F(369,1000) < cap < gen
    assert max(row['operator_upper'] for row in prev['sectors'])*100 < 12*src['endpoint_vacuum_lower']
    rows = []
    total = F(0)
    assert len(prev['sectors']) == len(src['fluxes']) == 4
    for i, (row, ref) in enumerate(zip(src['fluxes'], prev['sectors'])):
        assert row['odd'] == ref['odd'] == i
        assert row['sectors'] == ref['sectors'] == (1,3,3,1)[i]
        c0, c1 = F(ref['c0']), F(ref['c1'])
        X = A(row['trace_upper'])/DEN
        # Reconstruct the earlier effective trace before the new discounts.
        orig = arb(gen)*X+sum(t*(g-arb(gen)) for t,g in groups[i])
        if i == 0:
            orig += 375*u**4*(src['two_link_residual_upper']-star)/DEN
        assert up(arb(c0)*X+arb(c1)*orig) == ref['trace_upper']
        residual = arb(cap)*X
        for t, g in groups[i]:
            if g < arb(cap):
                residual -= t*(arb(cap)-g)
        trace = up(arb(c0)*X+arb(c1)*residual)
        assert 0 < trace < ref['trace_upper']
        op = ref['operator_upper']
        total += F(row['sectors']*trace*op**3, src['endpoint_vacuum_lower']**4)
        rows.append(trace)
    return up(arb(total)), rows


def main(bits):
    ctx.prec = bits
    p = plaquette()
    assert p['star'] <= 12742323
    from wilson_820_replay import clock
    selections = staple_geometry()
    trials = free_sides()
    cap, size, saturated = geometry()
    assert cap < F(53773, 100000)
    seed, rows = starting(p['star'], F(53773, 100000))
    assert 270000 < seed <= 272716
    rates = continued(F(820263,10**6))
    propagated = []
    for label, limit in [('0.820',14460107), ('0.8202',6518294),
                         ('0.82025',3142249), ('0.82026',1877699), ('0.820263',1303046)]:
        delta = F(label)-B
        units = seed if delta == 0 else up(A(seed)/DEN*(463*arb(delta)).exp())
        result = clock(units, 155, 110, extended=(delta == 0))
        assert result['rate_lower_1e8'] >= limit
        assert result['terminal']*limit > 15*DEN
        if delta == 0:
            assert result['min_direct_rate_1e8'] >= limit
        propagated.append(dict(beta=label, fourth_upper_1e8=units, gap_lower_1e8=limit,
                               clock=result))
    return dict(denominator=DEN, endpoint='41/50', path_recomputed=False,
                plaquette=p, geometry_cap=str(cap), extremal_size=size,
                staple_selections=selections, free_side_cases=trials,
                face_bounds={str(m):f for m,f in FULL.items()},
                extremal_saturated=saturated, sector_trace_upper=rows,
                fourth_upper_1e8=seed, continued=rates, log_derivative_upper=463,
                rows=propagated)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--bits', default=160, type=int, choices=(160,256))
    parser.add_argument('--write', action='store_true')
    args = parser.parse_args()
    data = json.dumps(main(args.bits), indent=2, sort_keys=True, allow_nan=False)+'\n'
    if args.write:
        (ROOT/'data/wilson_mk_strong.json').write_text(data)
    print(data, end='')
