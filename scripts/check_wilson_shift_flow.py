"""Checks for WILSON_SHIFT_FLOW.md. No continuum or uniform Wilson bound."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
import argparse
import json
import math
import os
import numpy as np
from scipy.integrate import quad

if not __debug__:
    raise RuntimeError("Assertions are required.")

counts = Counter()


def signal(r):
    return max(F(0), 1-r)


def model(size, t, n, order):
    # One spectator row of the periodic Z/2 Wilson law on size x 1 x time.
    # The longitudinal holonomy sector is independent and translation invariant.
    states = list(product((-1, 1), repeat=size))
    idx = {x: i for i, x in enumerate(states)}
    shift = [idx[x[1:] + x[:1]] for x in states]
    m = len(states)
    h = [t**sum(a*b for a,b in zip(x,x[1:]+x[:1])) for x in states]
    k = {(a,b):t**(2*a*b) for a,b in product((-1,1), repeat=2)}
    q = np.array([[h[i]*h[j]*math.prod(k[x[e],y[e]] for e in order)
                   for j,y in enumerate(states)] for i,x in enumerate(states)], dtype=object)
    powers = [np.eye(m,dtype=int).astype(object)*F(1)]
    for _ in range(2*n):
        powers.append(powers[-1] @ q)
    z = sum(powers[-1].diagonal())
    deficit = 1 - sum(powers[-1][j,l] for j,l in enumerate(shift))/z
    assert 0 < deficit < 1
    costs = []
    triples = []
    previous = None
    for i in range(1,n):
        before, after = [F(0)]*size, [F(0)]*size
        hidden, redraw, swap = [F(0)]*size, [F(0)]*size, [F(0)]*size
        means, missing = [F(0)]*size,[F(0)]*size
        tilted = [F(0)]*size
        for anchor in range(m):
            past = [powers[i][anchor,j]*h[j] for j in range(m)]
            shifted = [powers[i][shift[anchor],j]*h[j] for j in range(m)]
            future = [powers[2*n-i-1][j,anchor]*h[j] for j in range(m)]
            pairs = [(j,l,powers[i][anchor,j]*q[j,l]*powers[2*n-i-1][l,anchor])
                     for j,l in product(range(m),repeat=2)]
            for stage,e in enumerate(order):
                cache = {}
                prev = order[:stage]
                later = order[stage+1:]
                for j,l,wt in pairs:
                    x,y = states[j],states[l]
                    cut = (tuple(x[a] for a in later), tuple(y[a] for a in prev))
                    if cut not in cache:
                        def incoming(base, f):
                            return sum(base[r]*math.prod(k[w[a],y[a]] for a in prev)
                                       for r,w in enumerate(states)
                                       if w[e]==f and all(w[a]==x[a] for a in later))
                        def outgoing(f):
                            return sum(future[r]*math.prod(k[x[a],w[a]] for a in later)
                                       for r,w in enumerate(states)
                                       if w[e]==f and all(w[a]==y[a] for a in prev))
                        signs = (-1,1)
                        aa = {v:incoming(past,v) for v in signs}
                        bb = {v:incoming(shifted,v) for v in signs}
                        cc = {v:outgoing(v) for v in signs}
                        jnt = {(u,v):aa[u]*k[u,v]*cc[v] for u,v in product(signs,repeat=2)}
                        norm = sum(jnt.values())
                        r0 = {u:bb[u]/aa[u] for u in signs}
                        r1 = {v:sum(bb[u]*k[u,v] for u in signs)/
                              sum(aa[u]*k[u,v] for u in signs) for v in signs}
                        u0 = {u:signal(r0[u]) for u in signs}
                        u1 = {v:signal(r1[v]) for v in signs}
                        for v in signs:
                            col = sum(jnt[u,v] for u in signs)
                            pred = sum(jnt[u,v]*u0[u] for u in signs)/col
                            assert sum(jnt[u,v]*r0[u] for u in signs) == col*r1[v]
                            assert pred >= u1[v]
                            hidden[stage] += sum(jnt[u,v]*(u0[u]-pred)**2 for u in signs)
                            counts["conditional_columns"] += 1
                        for (u,v),a in jnt.items():
                            for (uu,vv),b in jnt.items():
                                p = a*b/(a*b+jnt[u,vv]*jnt[uu,v])
                                swap[stage] += a*b*2*p*(1-p)*(u0[u]-u0[uu])**2/norm
                                counts["conditional_swaps"] += 1
                        cache[cut] = u0,u1,r0
                    u0,u1,r0 = cache[cut]
                    val = u0[x[e]]
                    before[stage] += wt*val**2
                    after[stage] += wt*u1[y[e]]**2
                    means[stage] += wt*r0[x[e]]
                    missing[stage] += wt*val
                    # Expose the actual previous slice, so the redraw uses the full
                    # ordinary link conditional, not just the advancing cut.
                    xx = list(x)
                    xx[e] *= -1
                    flip = idx[tuple(xx)]
                    a = sum(powers[i-1][anchor,r] * q[r,j] * q[j,l] *
                            powers[2*n-i-1][l,anchor] * (q[r,flip]*q[flip,l]) /
                            (q[r,flip]*q[flip,l]+q[r,j]*q[j,l]) for r in range(m))
                    redraw[stage] += a*(val-u0[-x[e]])**2/2
                    if val>0:
                        tilted[stage] += a*val**2*signal(u0[-x[e]]/val)**2
                    counts["actual_link_redraws"] += 1
        for j in range(size):
            if previous is not None:
                assert previous == before[j]
            assert z >= before[j] >= after[j] >= z*deficit
            assert tilted[j] == redraw[j]
            assert 0 <= redraw[j] <= hidden[j] <= before[j]-after[j]
            assert 0 <= swap[j] <= hidden[j]
            assert means[j] == z*(1-deficit)
            assert 0 <= missing[j] <= z
            previous = after[j]
            costs.append(redraw[j]/before[j])
            triples.append((before[j]/z, after[j]/z, redraw[j]/z))
            counts["advancing_cuts"] += 1
    assert previous == z*deficit
    assert math.prod(1-c for c in costs) >= deficit
    for weight in (F(101,100),F(5,4),F(2)):
        # Check the signed terminal contribution separately from the redraw bound.
        mass = sum(weight**i*x for i,(x,_,_) in enumerate(triples))
        loss = sum(weight**i*d for i,(_,_,d) in enumerate(triples))
        exact = sum(weight**i*(x-y) for i,(x,y,_) in enumerate(triples))
        end = weight**len(triples)*deficit-triples[0][0]
        assert end == (weight-1)*mass-weight*exact
        assert end <= (weight-1)*mass-weight*loss
        counts["weighted_sums"] += 1
    counts["spectator_rings"] += 1
    return {"side":size, "ticks":2*n, "t":str(t), "order":list(order),
            "deficit":str(deficit), "redraw_sum_floor_1e9":int(10**9*sum(costs))}


def bridge(a,b,c,beta):
    """Insert a real Gaussian between two binary spins. Use independent
    adaptive quadratures for boundary values and interior derivatives."""
    signs = (-1,1)
    law = [(x,y,a[j]*math.exp(beta*x*y)*c[k])
           for j,x in enumerate(signs) for k,y in enumerate(signs)]
    norm = sum(t[2] for t in law)
    assert min(a)>0 and min(b)>0 and min(c)>0
    for width in (1., .36):
        def terms(s, energy):
            std = math.sqrt(s*(1-s)/beta)
            factor = 2*beta/s
            cuts = [-12.,12.]
            cuts.extend((1-s)*x+s*y for x,y,_ in law)
            # Split at both active boundaries.
            for r in (1.,1.-width):
                p,q = b[0]-r*a[0],b[1]-r*a[1]
                if p*q<0:
                    cuts.append(math.log(-p/q)/factor)
            cuts = sorted(set(cuts))
            def integrand(z):
                h = math.exp(-abs(factor*z))
                w0,w1 = (1.,h) if z<=0 else (h,1.)
                den = a[0]*w0+a[1]*w1
                r = (b[0]*w0+b[1]*w1)/den
                if energy:
                    if not 1.-width<r<1.:
                        return 0.
                    dr = factor*h*(a[0]*b[1]-a[1]*b[0])/den**2
                    value = dr**2/beta
                else:
                    value = max(1.-r,0.)**2-max(1.-r-width,0.)**2
                density = sum(w*math.exp(-.5*((z-((1-s)*x+s*y))/std)**2)
                              for x,y,w in law)/(std*math.sqrt(2*math.pi)*norm)
                return value*density
            return sum(quad(integrand,l,r,epsabs=2e-12,epsrel=2e-11)[0]
                       for l,r in zip(cuts,cuts[1:]))
        for left,right in ((.15,.42),(.42,.87)):
            v0 = terms(left,False)
            v1 = terms(right,False)
            val = quad(lambda s:terms(s,True),left,right,epsabs=3e-10,epsrel=2e-9)[0]
            assert abs(v0-v1-val)<1e-8, (a,b,c,beta,width,v0,v1,val)
            counts["gaussian_integrals"] += 1
            if v1>1e-6:
                rate = quad(lambda s:terms(s,True)/terms(s,False),left,right,
                            epsabs=3e-10,epsrel=2e-9)[0]
                assert abs(math.log(v0/v1)-rate)<1e-8
                counts["gaussian_log_rates"] += 1


def rare_refresh():
    """Cross-check a two-state involution by summing the anchor, two
    neighbors, and central spin without using the conditional closed form."""
    spins=(-1,1)
    for r in (F(2,5),F(11,13),F(19,20)):
        def transition(t,x,y):
            return (1+x*y*r**t)/2
        for n in (4,6,9):
            l=2*n
            z=1+r**l
            wall=(1-r**2)*(1-r**(l-2))/(2*z)
            variance=(wall+(1-wall)*((1-r**2)/(1+r**2))**2)/4
            total=F(0)
            for i in range(1,n):
                same=(1+r**i)*(1+r**(l-i))/(2*z)
                v=F(0)
                drop=F(0)
                for y,a,x,b in product(spins,repeat=4):
                    wt=(transition(i-1,y,a)*transition(1,a,x)*transition(1,x,b)*
                        transition(l-i-1,b,y)/z)
                    val=signal(transition(i,-y,x)/transition(i,y,x))
                    new=signal(transition(i,-y,-x)/transition(i,y,-x))
                    prob=transition(1,a,-x)*transition(1,-x,b)/transition(2,a,b)
                    v+=wt*val**2
                    drop+=wt*prob*max(val-new,0)**2
                assert v==same*(2*r**i/(1+r**i))**2
                assert drop/v==variance/same
                total+=drop/v
                counts["two_state_trials"]+=1
            v_end=2*r**l/z
            assert float(total)<=-math.log(float(v_end))
            counts["two_state_rings"]+=1


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--lean",action="store_true")
    args=ap.parse_args()
    rare_refresh()
    rec = [model(size,t,n,order)
           for size,n in [(2,5),(3,3)]
           for t in (F(9,8),F(3,2))
           for order in (tuple(range(size)),tuple(reversed(range(size))))]
    for a,b,c,beta in [([2,1],[1,2],[2,3],1.),([1,4],[3,1],[2,1],2.),
                       ([3,2],[1,4],[1,2],.5)]:
        bridge(a,b,c,beta)
    print(json.dumps({"scope":"Exact degenerate Z/2 Wilson spectator rings, two-state controls and numerical scalar bridges only.",
                      "counts":dict(counts),"rings":rec},sort_keys=True,indent=2))
    if args.lean:
        import check_wilson_invariant_return as replay
        replay.AUDITS=("ShiftFlow",)
        replay.verify_lean(os.environ.copy())


if __name__=="__main__":
    main()
