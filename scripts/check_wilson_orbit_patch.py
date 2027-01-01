"""Finite controls for WILSON_ORBIT_PATCH.md, with optional Lean replay."""
import argparse
from fractions import Fraction as F
from itertools import combinations, permutations, product
import json
from math import comb, factorial, prod
import os

from flint import arb, ctx

from check_wilson_noisy_bands import qmul, conjugate


def axes():
    return tuple(tuple(sign*int(i == j) for j in range(4)) for i in range(4) for sign in (1,-1))


def determinant(rows):
    return sum((-1)**sum(p[i] > p[j] for i,j in combinations(range(4),2))
               *prod(rows[i][p[i]] for i in range(4)) for p in permutations(range(4)))


def product_word(*word):
    v = (1,0,0,0)
    for q in word:
        v = qmul(v,q)
    return v


def loop_recovery():
    # The real part of each trace is linear in the selected exit. Use
    # common integer denominators, including nonorthogonal reference loops.
    unit = axes()[::2]
    assert len(unit)==4
    cases = 0
    for s in (2,3,7,22,101):
        den = s*s+1
        loops = [(den,0,0,0)]
        for i in (1,2,3):
            loops.append((s*s-1,*(2*s*x for x in unit[i][1:])))
        gs = determinant(loops)
        assert gs == den*(2*s)**3
        words = [qmul(u,q) for u in axes() for q in loops[1:]]
        for i in range(96):
            a,b,q,w = (words[(i*z+i//3+z)%len(words)] for z in (1,3,5,7))
            # Columns evaluated at unit basis, while w is integer scaled.
            m = [[product_word(g,a,x,b,conjugate(q))[0] for x in unit] for g in loops]
            det = determinant(m)
            assert abs(det)==abs(gs)*den**12
            for k,l in product(range(4),repeat=2):
                assert sum(x*y for x,y in zip(m[k],m[l])) == (
                    den**6*sum(x*y for x,y in zip(loops[k],loops[l])))
            rhs = [product_word(g,a,w,b,conjugate(q))[0] for g in loops]
            for c in range(4):
                v = [row[:c]+[x]+row[c+1:] for row,x in zip(m,rhs)]
                assert determinant(v)==w[c]*det
            cases += 1
    return {"integer_systems":cases,"coordinates_recovered":4*cases}


def conditional_sign():
    # Symmetric partial law with orientation q in Q8 and collective sign z.
    # Every physical reading in this toy is a function of z * conjugate(q).
    # Compare one axial observation with a perpendicular completion.
    Q = axes()
    def posterior(axis,h,bias):
        mass = mu = 0
        classes = {}
        for z,q in product((1,-1),Q):
            base = bias if q[0]==z else 1
            weight = base*(2+q[axis])**(3*h//4)*(2-q[axis])**(h//4)
            for i in range(4):
                if i!=axis:
                    weight *= (4-q[i]*q[i])**(h//2)
            key = tuple(z*t for t in conjugate(q))
            a,b = classes.get(key,(0,0))
            classes[key] = (a+weight,b+weight*z)
            mass += weight
            mu += z*weight
        mean = F(mu,mass)
        score = sum(F(b*b,a) for a,b in classes.values())/mass-mean**2
        assert 0 <= score <= 1-mean**2
        return mean,score
    finals = []
    for bias in (2,16,256):
        for h in (4,12,32,128):
            mean,score = posterior(0,h,bias)
            zero,perp = posterior(1,h,bias)
            assert mean > 0 and zero == 0
            assert (perp < score if h==4 else perp > score)
            for i in (2,3):
                assert posterior(i,h,bias)==(zero,perp)
        assert perp > F(999,1000)
        finals.append([bias, int(1000*perp), int(1000*score)])
    return {"orientations_and_counts":48, "smaller_perp_at_4":3, "bias_and_floor_thousandths_perp_axial": finals}


def square_lift():
    # Exhaust all errors on a 2 by 2 by 2 block and check the vertical
    # majority implication for every tied layer optimum.
    e = [(0,1),(0,2),(1,3),(2,3)]
    signs = list(product((1,-1),repeat=4))
    def opt(err):
        scores = [(sum(s[x]*s[y]!=v for v,(x,y) in zip(err,e)),s)
                  for s in signs if s[0]==1]
        return [s for a,s in scores if a==min(b for b,_ in scores)]
    fits = {u:opt(u) for u in signs}
    tested = good = 0
    for a,b,v in product(signs,repeat=3):
        for x,y in product(fits[a],fits[b]):
            tested += 1
            loss = (4-abs(sum(x)))//2+(4-abs(sum(y)))//2+v.count(-1)
            vote = sum(i*j*k for i,j,k in zip(x,y,v))
            if loss < 2:
                assert vote*sum(x)*sum(y)>0
                good += 1
    assert good>0
    return {"error_patterns":4096,"layer_optima":tested,"strict_majorities_certified":good}


def geometry():
    rows = []
    for L in (3,4,9,15):
        grid = set(product(range(L),range(L),range(L),[0]))
        def move(x,i,k=1):
            return tuple(a+(k if j==i else 0) for j,a in enumerate(x))
        edges = {(x,move(x,i,s)) for x in grid for i,s in product(range(4),(-1,1))
                 if move(x,i,s) not in grid}
        assert len(edges)==2*L**3+6*L**2==len({y for x,y in edges})
        root=(0,0,0,0)
        w=move(root,0,-1)
        assert (root,w) in edges
        faces = []
        for i,j in combinations(range(3),2):
            a,b=move(root,i),move(root,j)
            c=move(a,j)
            faces.append({frozenset(p) for p in [(root,a),(a,c),(c,b),(b,root)]})
        for i in range(3):
            assert len(faces[i]-set.union(*(f for j,f in enumerate(faces) if i!=j)))==2
        for x in grid:
            path = [root]
            for i in range(3):
                for _ in range(x[i]):
                    path.append(move(path[-1],i))
            out = [move(z,3) for z in path[::-1]]+[move(w,3),w]
            assert path[-1]==x and out[0]==move(x,3)
            assert set(path)<=grid and not set(out)&grid
            for p in (path,out):
                assert len(set(p))==len(p)
                assert all(sum(abs(a-b) for a,b in zip(z,y))==1 for z,y in zip(p,p[1:]))
        rows.append([L,len(edges),len(grid)])
    return {"side_exits_paths":rows}

def design_probability():
    """Fixed counts in an independent batch. Check against a second allocation."""
    tests = 0
    for d,m,l,h in ((256,4,3,4),(512,6,6,5),(1024,14,4,12),(2048,24,17,13)):
        H = 4*h*(l+1)
        exclude = 4*(m+l)
        pat = F(prod(range(d-H+1,d+1)),d**H*factorial(h)**(4*(l+1))) * F(d-exclude,d)**(d-H)
        ways = 1
        left = d
        for _ in range(4*(l+1)):
            ways *= comb(left,h)
            left -= h
        assert pat == F(ways*(d-exclude)**left, d**d)
        tests += 1
    return {"multinomial_cases":tests}


def scales():
    ctx.prec = 140
    assert 33*arb(2).log()>22
    assert 512*(arb(192)/125).log()>219
    assert F(5,2)<3 and F(1,16)<F(1,8)
    # For the interpolated likelihood the log second derivative, divided
    # by -h, is a convex combination of two positive reciprocals.
    n = 0
    for u,v in product(range(-16,17), repeat=2):
        x,y = F(u,16),F(v,16)
        p = (1+y/2)/2
        assert p/(2+y) == (1-p)/(2-y)
        c = p/(2+x)**2+(1-p)/(2-x)**2
        assert F(1,9) <= c <= 1
        n += 1
    return {"curvature_grid":n,"orbit_log_lower_exceeds":22,"far_power":-83}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean",action="store_true")
    args = parser.parse_args()
    result = {f.__name__: f() for f in (scales,design_probability,geometry,square_lift,
                                         loop_recovery,conditional_sign)}
    print(json.dumps(result,indent=2,sort_keys=True),flush=True)
    if args.lean:
        import check_wilson_invariant_return as replay
        replay.AUDITS = ("OrbitPatch",)
        replay.verify_lean(os.environ.copy())


if __name__=="__main__":
    main()
