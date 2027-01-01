"""Finite checks for WILSON_BALANCED_PATCH, WILSON_RARE_PROBES and WILSON_DENSE_PROBE_TAILS.

Integers and rational arithmetic throughout except for certified real-ball
inequalities.  The grid and sign models exercise finite arguments only.
"""
import argparse
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product
import json
from math import comb, factorial, prod
import os

from flint import arb, ctx


def constants():
    ctx.prec = 150
    q = F(128000, 3 * 65536)
    assert q == F(125, 192) and F(6, 20)*2/(1-q) < 2
    assert (arb(192)/125).log()*512 > 219
    assert F(25, 24)**8 < 2
    assert F(96, 91)**8 < 2 and (arb(3)/10).exp() < 2
    charge = F(122880, 524288)*F(96, 91)**24
    assert 0 < charge < F(17, 20) and 2+4*charge/(1-charge) < 32
    assert 1-F(128, 3)*(F(1, 1024)+F(1, 4096)) == F(91, 96)
    assert 17*arb(2).log() > 11
    power = 4*F(2, 5)-F(9, 5)+F(64, 200000)
    assert power < -F(19, 100)
    return {"path_ratio": str(q), "cluster_ratio_upper": "17/20",
            "new_stopping_multiplier": 65536, "variance_threshold": 6,
            "power_before_rounding": str(power), "sampled_lower_exceeds": 11}


def patch_geometry():
    """Check boundary is a forest and all comparison links lie off it."""
    def shift(x, i, sign=1):
        return tuple(z+(sign if i == a else 0) for a,z in enumerate(x))

    counts = []
    for L in (2, 3, 4, 5, 9, 23):
        square = {(i,j,0,0) for i,j in product(range(L), repeat=2)}
        stars = [(x,shift(x,i,s)) for x in square for i in range(4) for s in (-1,1)
                 if shift(x,i,s) not in square]
        boundary = {frozenset(pair) for pair in stars}
        assert len(boundary) == len({v for _,v in stars}) == 4*L*L+4*L
        off = set()
        for x in square:
            for i in range(2):
                y = shift(x,i)
                if y not in square:
                    continue
                for z in (x,y):
                    assert frozenset((z,shift(z,2))) in boundary
                for edge in ((x,y), (shift(x,2),shift(y,2))):
                    assert frozenset(edge) not in boundary | off
                    off.add(frozenset(edge))
        assert len(off) == 4*L*(L-1)
        counts.append([L,len(stars),len(off)])
    # The segment uses all exits and a connected tree of comparisons.
    lengths = []
    for L in (2,3,8,57,100):
        line = {(i,0,0,0) for i in range(L)}
        exits = [(x,i,s) for x in line for i in range(4) for s in (-1,1)
                 if shift(x,i,s) not in line]
        assert len(exits) == len({shift(*e) for e in exits}) == 6*L+2
        adj = defaultdict(set)
        for x in line:
            local = [e for e in exits if e[0]==x]
            for u,w in combinations(local,2):
                if u[1]==w[1]:
                    continue
                corner = shift(shift(*u),*w[1:])
                assert corner == shift(shift(*w),*u[1:]) and corner not in line
                adj[u].add(w)
                adj[w].add(u)
            y = shift(x,0)
            if y in line:
                assert shift(x,2) not in line and shift(y,2) not in line
                adj[x,2,1].add((y,2,1))
                adj[y,2,1].add((x,2,1))
        seen = {exits[0]}
        todo = [exits[0]]
        while todo:
            children = adj[todo.pop()]-seen
            seen.update(children)
            todo.extend(children)
        assert seen == set(exits)
        lengths.append([L,len(seen)])
    return {"side_boundary_comparisons": counts, "segment_sites_exits": lengths}


def decoder():
    """All errors and all optimal fits on the 3 by 3 grid modulo global sign."""
    L = 3
    S = L*L
    edges = [(i,i+step) for i in range(S) for step in (1,L)
             if (step == 1 and i%L != L-1) or (step == L and i+L < S)]
    assert len(edges) == 12
    pc = [bin(i).count("1") for i in range(1 << len(edges))]
    cuts = {}
    for mask in range(1 << (S-1)):
        cut = sum((1 << j)*(((mask >> x) ^ (mask >> y)) & 1)
                  for j,(x,y) in enumerate(edges))
        minor = min(pc[mask], S-pc[mask])
        assert minor <= pc[cut]**2 and cut not in cuts
        cuts[cut] = minor
    # Nonempty minimal cuts correspond to simple dual cycles, including
    # two parallel edges. Decompose every cut into disjoint such cycles.
    cycles = [c for c in cuts if c and not any(0 < d < c and d & c == d for d in cuts)]
    assert min(pc[c] for c in cycles) == 2
    parts = {}
    for c in cuts:
        left = c
        parts[c] = []
        while left:
            d = next(d for d in cycles if d & left == d)
            left ^= d
            parts[c].append(d)
            assert left in cuts
        assert cuts[c] <= sum(cuts[d] for d in parts[c])
    ties = cases = 0
    for bad in range(1 << len(edges)):
        best = min(pc[(bad ^ c)] for c in cuts)
        opts = [c for c in cuts if pc[(bad ^ c)] == best]
        ties += int(len(opts)>1)
        for c in opts:
            assert all(2*pc[(bad & d)] >= pc[d] for d in parts[c])
            assert cuts[c] <= sum(pc[d]**2 for d in parts[c])
            cases += 1
    return {"error_sets": 1 << len(edges), "optimal_configurations": cases,
            "tied_error_sets": ties, "minimal_cuts": len(cycles), "cuts": len(cuts)}


def moment(n):
    """E product of the three balanced-sign factors on a Haar quaternion."""
    k = n//2
    def rising(z,r):
        return prod(z+i for i in range(r))
    # Squares of Haar S^3 coordinates have Dirichlet parameters 1/2.
    return sum(prod(F((-1)**i*comb(k,i),4**i)*rising(F(1,2),i) for i in ijl)
               / F(rising(2,sum(ijl))) for ijl in product(range(k+1),repeat=3))


def event_count():
    """Compare the fixed-design formula with sequential binomial allocations."""
    checked = 0
    records = {}
    for n in (2,4,6,8):
        H = moment(n)
        assert 0 < H < 1
        records[n] = str(H)
        for m in (1,2,4,24):
            d = 256
            j = n*d
            k = 3*m*n
            pm = (F(prod(range(j-k+1,j+1)),d**k*factorial(n)**(3*m))
                  * F(d-4*m,d)**(j-k)*(F(comb(n,n//2),2**n)**3*H)**m)
            alt = F(1)
            remaining = j
            for slot in range(4*m):
                count = 0 if slot%4 == 0 else n
                q = F(1,d-slot)
                alt *= comb(remaining,count)*q**count*(1-q)**(remaining-count)
                alt *= F(comb(count,count//2),2**count)
                remaining -= count
            assert pm == alt*H**m
            checked += 1
    return {"one_link_integrals": records, "design_cases": checked}


def sparse_patterns():
    """Multisets and correlated occupancies in the with-replacement design."""
    total = repeated = 0
    for n in (5,8):
        for k in (3,4):
            for j in (k, 2*k, 2*k+1):
                multiplicities = []
                for selected in combinations_with_replacement(range(n),j):
                    c = Counter(selected)
                    ways = factorial(j)//prod(factorial(v) for v in c.values())
                    multiplicities.append((c,ways))
                assert sum(w for _,w in multiplicities)==n**j
                # Include a class with disjoint supports and unequal multiplicities.
                patterns = [Counter({0:k}),Counter({1:1,2:k-1}),Counter({3:k-1,4:1})]
                for indices in ((0,), (1,), (2,), (0,1), (0,2), (0,1,2)):
                    cover = sum((patterns[i] for i in indices), Counter())
                    count = sum(w for c,w in multiplicities if all(c[x]>=v for x,v in cover.items()))
                    assert F(count,n**j) <= F(j,n)**(k*len(indices))
                    total += 1
                    repeated += int(count>0)
    return {"probability_bounds": total, "nonempty_events": repeated}

def balanced_model():
    """Sign analogue on two square layers with four transverse links."""
    adj = [(0,1),(1,2),(2,3),(3,0)]
    groups = defaultdict(lambda: [0]*4)
    z = second = 0
    for state in product((-1,1),repeat=12):
        q,u,v = state[:4],state[4:8],state[8:]
        marks = tuple(q[x]*q[y]*u[i]*v[i] for i,(x,y) in enumerate(adj))
        loops = (prod(u),prod(v))+marks
        mass = prod(4+3*x for x in marks)*prod(5+4*x for x in u+v)
        z += mass
        second += mass*sum(q)**2
        for i in range(4):
            groups[loops][i] += mass*q[i]
    assert all(not any(vec) for vec in groups.values())
    rayleigh = F(second, 4*z)
    assert 1 < rayleigh < 4
    return {"states": 4096, "loop_classes": len(groups), "raw_rayleigh": str(rayleigh),
            "orbit_rayleigh": 0}


def component_identity():
    """Exact cancellation after revealing a two-face graph."""
    faces = ((0,1,2,3),(3,4,5,6))
    states = list(product((-1,1),repeat=7))
    def local(z):
        return prod(3+(-1)**i*z[i] for i in range(7))
    def parity(z):
        return [prod(z[i] for i in f) for f in faces]
    weights = {z: local(z)*prod(2+x for x in parity(z)) for z in states}
    z0 = sum(weights.values())
    pieces = total = maxsum = 0
    matrix = [[0]*7 for _ in range(7)]
    for z,w in product(states,repeat=2):
        diff = [z[i]-w[i] for i in range(7)]
        base = local(z)*local(w)
        p = parity(z)
        h = [(2+x)*(2+y) for x,y in zip(p,parity(w))]
        # Among swaps the two parities have invariant product.
        low = [min(cur,(2-x)*(2-y)) if any(diff[i] for i in f) else cur
               for f,cur,x,y in zip(faces,h,p,parity(w))]
        for mask in product((0,1), repeat=2):
            mass = base*prod((a-b if bit else b) for a,b,bit in zip(h,low,mask))
            if not mass:
                continue
            pieces += 1
            total += mass
            comps = [{i} for i in range(7)]
            for bit,f in zip(mask,faces):
                if bit:
                    touched = [q for q in comps if not q.isdisjoint(f)]
                    comps = [q for q in comps if q.isdisjoint(f)] + [set.union(*touched)]
            maxsum += mass*max(sum(diff[i]**2 for i in q) for q in comps)
            for component in comps:
                for i,c in product(component,repeat=2):
                    matrix[i][c] += mass*diff[i]*diff[c]
    assert total == z0**2
    first = [sum(w*z[i] for z,w in weights.items()) for i in range(7)]
    for i,c in product(range(7),repeat=2):
        both = sum(w*z[i]*z[c] for z,w in weights.items())
        assert matrix[i][c] == 2*(z0*both-first[i]*first[c])
    for x in product((-1,0,1),repeat=7):
        assert sum(x[i]*x[c]*matrix[i][c] for i,c in product(range(7),repeat=2)) <= maxsum*sum(t*t for t in x)
    return {"nonzero_pieces": pieces, "covariance_identities": 49,
            "direction_tests": 3**7, "mean_max_squared_chord": str(F(maxsum,total))}


def quaternion_charge():
    """Integer quaternions with squared norm den**2, and unequal chord sizes."""
    from check_wilson_noisy_bands import qmul, conjugate
    count = 0
    for j in range(1,301):
        pair,scale = [],1
        error = F(0)
        for i in range(4):
            v = (j%(4+i), (j+i+3)%7, (2*j+i*i)%5)
            key = 1+((j+7*i)%11)
            s = sum(x*x for x in v)
            den = key**2+s
            unit = tuple((-1)**i if a == (j+i)%4 else 0 for a in range(4))
            a = tuple(den*x for x in unit)
            b = qmul(unit, (key**2-s, *(2*key*x for x in v)))
            assert sum(x*x for x in a) == sum(x*x for x in b) == den**2
            pair.append((a,b) if i<2 else (conjugate(a),conjugate(b)))
            error += F(sum((x-y)**2 for x,y in zip(a,b)),den**2)
            scale *= den
        values = []
        for mask in product((0,1), repeat=4):
            h = 0
            for side in range(2):
                v = (1,0,0,0)
                for p,m in zip(pair,mask):
                    v = qmul(v,p[m^side])
                h += v[0]
            values.append(h)
        assert max(values)-min(values) <= error*scale
        count += len(values)
    return {"quaternion_pairs": count//16, "masks": count}


def remote_split():
    """Two binary bands embedded in two unit quaternions. Full prefix recursion."""
    states = list(product((-1,1),repeat=2))
    f = [F(a+a*b-b,3) for a,b in states]
    d = 8
    def stats(mass):
        z = sum(mass)
        def avg(x):
            return sum(m*u for m,u in zip(mass,x))/F(z)
        ef = avg(f)
        v = avg([u*u for u in f])-ef**2
        r, gain, h, remote, local = [F(0)]*5
        mixed = False
        for axis in (0,1):
            y = [p[axis] for p in states]
            m = avg(y)
            den = 4-m*m
            cov = avg([u*x for u,x in zip(f,y)])-m*ef
            gain += cov*cov/den/d
            c = a = s = F(0)
            for b in (-1,1):
                idx = [i for i,p in enumerate(states) if p[1-axis]==b]
                w = sum(mass[i] for i in idx)
                q = F(w,z)
                def sub(x):
                    return sum(mass[i]*x[i] for i in idx)/F(w)
                mean = sub(y)
                cross = sub([u*x for u,x in zip(f,y)])-sub(f)*mean
                r += q*(sub([u*u for u in f])-sub(f)**2)
                c += q*cross
                a += q*mean*(sub(f)-ef)
                s += q*cross**2/(4-mean**2)
            assert cov == a+c and c*c/den <= s
            local += c*c/den/d
            remote += a*a/den/d
            h += s/d  # the other axis is already known given the far record
            mixed |= a*c != 0
        assert local <= h and (gain-remote-local)**2 <= 4*remote*local
        return (v,r,gain,h,mixed)

    data = {(4,1,1,4):1}
    counts = mixed = 0
    rhs = F(0)
    for j in range(7):
        nxt = Counter()
        v = r = gain = h = F(0)
        for mass,multi in data.items():
            pr = F(multi*sum(mass),10*(4*d)**j)
            var,rad,step,conditional,has_cross = stats(mass)
            v += pr*var
            r += pr*rad
            gain += pr*step
            h += pr*conditional
            mixed += int(has_cross)
            counts += 1
            for axis,s in product((0,1),(-1,1)):
                new = tuple(v0*(2+s*p[axis]) for p,v0 in zip(states,mass))
                nxt[new] += multi
            nxt[tuple(2*w for w in mass)] += (2*d-4)*multi
        if j == 0:
            start = r
        else:
            assert (v,r)==expect
        assert r+rhs==start
        rhs += h
        expect = (v-gain, r-h)
        data = nxt
    assert mixed > 0 and expect[1]+rhs==start
    return {"prefix_laws": counts,"nonzero_mixed_prefixes": mixed,
            "initial_parity_sum": str(start),"charged_local_total": str(rhs)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true")
    args = parser.parse_args()
    result = {f.__name__: f() for f in (constants, patch_geometry, decoder, event_count,
              sparse_patterns, balanced_model, component_identity, quaternion_charge, remote_split)}
    print(json.dumps(result, indent=2, sort_keys=True), flush=True)
    if args.lean:
        import check_wilson_invariant_return as replay
        replay.AUDITS = ("ProbeTails",)
        replay.verify_lean(os.environ.copy())


if __name__ == "__main__":
    main()
