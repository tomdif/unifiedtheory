#!/usr/bin/env python3
"""Small Wilson thermal window replay using the recorded five-cube inputs."""
import argparse
from fractions import Fraction as F
from math import factorial
import json
import sys
sys.dont_write_bytecode = True
if not __debug__:
    raise RuntimeError("Run without -O to retain the scalar and interval checks.")
from wilson_swarm_sectors import A, DEN, ROOT, arb, ctx, up
import wilson_swarm_bridge as bridge
import wilson_820_replay as replay
import wilson_mk_strong as strong

N, T = 81920, 40960


def early(units, times, legacy=False):
    # Fixed time branches off the same earlier sides as the starting record.
    seed = A(units)/DEN
    first = 8 if legacy else 7
    t, s = (5 if legacy else 4), first
    hist = {n:(4,bridge.initial(seed,n)) for n in range(6, first+1)}
    z = (hist[s][1]*t/4).lower()
    prefix = (8,9,11,12,14,16,17,19)
    ratio, offset, stop = (146,28,72) if legacy else (155,110,140)
    out = {}
    change = bridge.change if legacy else replay.change
    while t <= max(times):
        k = max(s+1,min(bridge.round_ratio(ratio*(t+1)),t+1+offset))
        if not legacy and t < 12:
            k = prefix[t-4]
        if t in times:
            bound = bridge.plain(t, s, z, [2*t]*3)
            assert bound > 0
            out[t] = bridge.lower(bound)
        if t == max(times):
            break
        assert t+1 <= s < k
        if 6 <= t < stop:
            cur = z
            for sides in ((s,s),(k,s),(k,k)):
                if legacy:
                    cur = change(t,s,k,cur,sides,hist)
                else:
                    cur = change(t,s,k,cur,sides,hist,False)
            assert bridge.plain(t,s,z,[k]*2)>cur
            if k > s+1:
                for i in range(3):
                    assert bridge.plain(t,s,z,[k-int(i==j) for j in range(3)])>cur
        else:
            cur = bridge.plain(t,s,z,[k]*3)
        if s < stop:
            for m in range(s+1,k+1):
                hist[m] = (t, cur if m==k else bridge.plain(t,s,z,[m]*3))
        t,s,z = t+1,k,(cur*(t+1)/t).lower()
    assert set(out) == set(times)
    return out


def sharpened_single(b):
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
            rhs = A(1)/1000 + r0*r0/(1+r0*r0/16)*(A(8)/1000+218*v*v/1000)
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


def read(name):
    return json.loads((ROOT/'data'/('wilson_'+name+'.json')).read_text())


def improve():
    src = read('mk_strong')
    assert src['denominator'] == DEN and src['fourth_upper_1e8'] == 272716
    assert src['plaquette']['two'] <= 7204255
    assert F(src['geometry_cap']) < F(53773,100000)
    assert read('swarm_bridge')['rows']['bound_813']['seed_upper_1e8'] == 225415
    cells = [strong.single((A(l)/1000).union(A(h)/1000))
             for l,h in [(813,815),(815,817),(817,820)]]
    b = arb(strong.B)
    count = sharpened_single(b)
    x = b*b*(3+6*strong.character(1,4*b)**2)
    one = (A(1)/1000+x/(1+x/16)*(A(8)/1000+A(218)/1000*
                (1+3*strong.character(2,3*b)**3)/4))/(A(94913291)/DEN)
    c = A(2008)/10000
    star = ((1+3*c)*one+3*(1-c)*A(7204255)/DEN)/4
    seed, rows = strong.starting(up(star), F(53773,100000))
    assert 270000 < seed <= 271769
    derivative = strong.continued(F(82027,100000))
    assert derivative['thermal_sp']+derivative['thermal_tm'] < 463*DEN//4
    return dict(cells=cells, new_cells=count, one=up(one), star=up(star),
                trace_upper=rows, seed=seed, derivative=derivative)


def small_times(w, k, terminal):
    times = set()
    for t in [k,2*k,2*w]:
        while t<terminal:
            times.add(t)
            t *= 2
    return sorted(times)


def large(t, g, terminal, direct):
    # H(t) + 2*(H(2t) + H(4t)/16 + ...) in units of (N/(2t))^3.
    assert N >= 2*t
    h = lambda a: (-A(direct[a])/DEN).exp() if a < terminal else (-g*a).exp()
    acc = h(t)
    weight = A(2)
    a = 2*t
    while a < terminal:
        acc += weight*h(a)
        a *= 2
        weight /= 16
    acc += weight*h(a)*16/15
    return ((A(N)/(2*t))**3*acc).upper()


def logcosh(x):
    return x+(-2*x).exp().log1p()-A(2).log()


def adaptive(w, ks, beta, gap, terminal, direct, padding):
    assert w==2**(w.bit_length()-1) and T%w==0 and w<T//2
    assert T>=terminal and all(2<=k<w and k%2==0 for k in ks)
    g, b = A(gap)/DEN, arb(F(beta))
    loss = 12*N**3*b
    root = (2*g.exp()-1).acosh()
    other = (2*g.exp()+1).acosh()
    h = large(2*w,g,terminal,direct)
    rows = []
    trunc = (-A(padding)/4).exp()
    prev = loss
    deep = A(0)
    for k in sorted(ks):
        d = w-k
        norm = logcosh(d*root)
        logsum = logcosh(d*other)-norm
        a, b2 = (large(t,g,terminal,direct) for t in [k,2*k])
        L = (4*logsum+2*a+padding).upper()
        assert 1<L<prev
        R2 = b2.expm1()*(-2*norm).exp()
        piece = (prev-L)*R2+8*R2.sqrt()*trunc+2*trunc**2
        deep += piece
        rows.append(dict(k=k, log_z_k_upper=up(a), log_z_twice_k_upper=up(b2),
                         threshold_upper=up(L), loss_upper=up(piece)))
        prev = L
    moderate = prev/(1-(-prev).exp())*h.expm1()
    ret = (-g*T).exp()
    arc = loss*((h.exp()*ret).sqrt()+5*ret)
    mean = 2*(moderate+deep+arc)
    return dict(width=w, beta=beta, padding=padding, gap_lower_1e8=gap, bands=rows, log_z_twice_w_upper=up(h),
                moderate_upper=up(moderate), deep_upper=up(deep), return_upper=up(arc),
                abs_log_mean_upper=up(mean), changes_upper=up(mean+A(12)/1000))


def earlier_derivative():
    B, D = A(813)/1000, A(81315)/100000
    w, floor = A(1)/4, A(225415)/DEN
    X = strong.flat(D,D+w,F(225,100),F(155,100))
    Y = strong.flat(D,2*D,F(258,100),F(183,100))
    p = strong.pressure(B,D+w)
    q = strong.pressure(B,2*D)
    sp = (X-floor.log()/4+375*p)/w-375*strong.character(1,B)
    tm = (Y-floor.log()/2+375*(q-(2*B.bessel_i(1)/B).log()))/(-B*strong.character(1,D).log())
    return up(4*(sp+tm),1)


def main(bits=160):
    ctx.prec = bits
    checked = improve()
    small = earlier_derivative()
    assert small <= 467
    table = [
        # Width, terminal clock after which a rate suffices, b, gap,
        # padding, Chebyshev degrees, upper target in thousandths.
        (64,256,'0.81315',20000000,24,[24,20,14,10,6,2],600),
        (128,384,'0.82017',6266975,24,[46,36,26,14,8,4],540),
        (256,1800,'0.820255',3142249,24,[62,46,30,16,8,4],500),
        (512,1800,'0.82027',1303046,32,[92,64,36,20,12,6],450),
        (1024,1800,'0.82027',1303046,56,[98,48,20,10],398),
        (2048,1800,'0.82027',1303046,64,[88],345)]
    rows, schedules = [], {}
    priors = read('mk_strong')['rows']
    # Use each existing clock at every coupling covered by its trace cap.
    # The division by 463 only proposes a candidate. Recheck the forward
    # bound with outward rounding at that exact rational endpoint.
    uniform = []
    for row in priors:
        cap, clock = row['fourth_upper_1e8'], row['clock']
        assert clock['units_1e8'] == cap and cap >= 272716
        edge = arb(strong.B) + (A(cap)/checked['seed']).log()/463
        micros = min(820270, int((edge*10**6).lower().floor().unique_fmpz()))
        bound = up(A(checked['seed'])/DEN*(463*arb(F(micros,10**6)-strong.B)).exp())
        assert 820000 < micros <= 820270 and bound <= cap
        assert row['gap_lower_1e8'] <= clock['rate_lower_1e8']
        uniform.append(dict(beta_upper_1e6=micros, seed_upper_1e8=max(272716,bound),
                            clock_cap_1e8=cap, gap_lower_1e8=row['gap_lower_1e8']))
    for i, (w,terminal,beta,g,pad,ds,goal) in enumerate(table):
        assert N == 2*T and 0 < w <= T//2 and F(beta)<=F('0.82027')
        if w==64:
            units = up(A(225415)/DEN*(467*arb(F(beta)-F('0.813'))).exp())
        else:
            units = up(A(checked['seed'])/DEN*(463*arb(F(beta)-strong.B)).exp())
            assert units >= 272716
            if w==128:
                ref = read('820_replay')['extended_clock']
                assert ref['direct_from'] == 4 and ref['min_direct_rate_1e8'] >= g
                assert ref['units_1e8'] >= units and ref['rate_lower_1e8'] >= g
            else:
                ref = priors[2 if w==256 else 4]['clock']
                assert ref['terminal'] <= terminal and ref['rate_lower_1e8'] >= g
                assert ref['units_1e8'] >= units
        ks = [w-d for d in ds]
        probe = {n for k in ks for n in small_times(w,k,terminal)}
        if w==64:
            probe.add(terminal)
        if beta not in schedules:
            # Share the trajectory on the last three rows.
            for v,term,b,_,_,degrees,_ in table[i+1:]:
                if b == beta:
                    probe.update(n for d in degrees for n in small_times(v,v-d,term))
            direct = early(units, probe, w==64)
            schedules[beta] = dict(seed=units, parameters={str(t):z for t,z in direct.items()})
        else:
            assert schedules[beta]['seed']==units
            direct = {int(t):z for t,z in schedules[beta]['parameters'].items()}
        if w == 64:
            eps, reserve = F(1,10**6), F(3003,1000)
            assert (15-arb(reserve)/terminal).exp()>10**6
            assert reserve/3*(1-eps)>(1+15*eps)*(1+eps)*(1+eps**2)
            assert F(direct[terminal],terminal*DEN)-reserve/(terminal-1)>F(g,DEN)
            assert g*terminal>15*DEN
        row = adaptive(w,ks,beta,g,terminal,direct,pad)
        assert row['changes_upper'] < goal*10**5, (w,row)
        rows.append(row)
    return dict(denominator=DEN, spatial_side=N, period=T, earlier_log_derivative=small,
                improved=checked, clocks=schedules, windows=rows, path_recomputed=False,
                uniform_gaps=uniform)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--bits', type=int, default=160, choices=(160,256))
    parser.add_argument('--write', action='store_true')
    args = parser.parse_args()
    data = json.dumps(main(args.bits), indent=2, sort_keys=True, allow_nan=False)+'\n'
    if args.write:
        (ROOT/'data/wilson_window_thermal.json').write_text(data)
    print(data, end='')
