"""Exact finite tests for WILSON_PROBE_PATHS.md."""
import argparse
from fractions import Fraction as F
from itertools import product
import json
import os

STATES = list(product((-1,1),repeat=2))
FIELDS = [[x[e] for x in STATES] for e in range(2)]
BRANCHES = list(product(range(2),(-1,1)))


def posterior(w,f):
    total = sum(w)
    def mean(a):
        return F(sum(z*t for z,t in zip(w,a)),total)
    def cov(a,b):
        return mean([x*y for x,y in zip(a,b)])-mean(a)*mean(b)
    def predict(a,H):
        m = {}
        for z in (-1,1):
            num = sum(u*v for u,v,h in zip(w,a,H) if h==z)
            den = sum(u for u,h in zip(w,H) if h==z)
            m[z] = F(num,den)
        return [m[h] for h in H]
    def norm_bound(Y):
        a,b = Y
        # Rational largest absolute row sum for this symmetric matrix.
        # The variance inequality allows any predictable upper bound.
        return max(cov(a,a),cov(b,b))+abs(cov(a,b))
    V = cov(f,f)
    R = 2*V
    for H in FIELDS:
        g = predict(f,H)
        R -= cov(g,g)
    raw = norm_bound(FIELDS)
    far = norm_bound([predict(FIELDS[e],FIELDS[1-e]) for e in range(2)])
    z = [cov(a,f)**2/(V*(4-mean(a)**2)) for a in FIELDS]
    assert all(0<=u<=F(1,4) for u in z) and R>=0
    assert sum(1/(1-u) for u in z)/2 <= 1+raw/6
    return V,R,(raw,far),z


def paths():
    n = 5
    prefixes = local = stops = partial = levels = 0
    max_drift = F(0)
    early = F(0)
    # Each design is fixed before any answers.
    designs = list(product(range(2),repeat=n))
    rules = (lambda e: True, lambda e: set(e[:3])=={0,1},
             lambda e: e[0]==0 and e.count(1)==2, lambda e: e[0]!=e[-1])
    for weights,reading in [([6,1,2,5],FIELDS[0]),([2,8,9,1],[1,1,1,-1]),
                            ([9,2,1,7],[-1,0,0,1])]:
        # Store the full tree before applying any selection.
        tree = {}
        def build(path,w,mass,qs):
            nonlocal prefixes
            V,R,rates,z = posterior(w,reading)
            tree[path] = (V,R,rates,z,mass,qs)
            prefixes += 1
            if len(path)==n:
                return
            child_q = tuple(q*(1+r/6) for q,r in zip(qs,rates))
            for e,s in BRANCHES:
                new = [x*(2+s*y[e]) for x,y in zip(w,STATES)]
                build(path+((e,s),),new,mass*F(sum(new),8*sum(w)),child_q)
        build((),weights,F(1),(F(1),F(1)))
        assert sum(x[4] for k,x in tree.items() if len(k)==n)==1
        for rule in rules:
            ps = {}
            for j in range(n+1):
                for pref in product(range(2),repeat=j):
                    ps[pref] = F(sum(rule(e) for e in designs if e[:j]==pref),2**(n-j))
            def prob(path):
                return ps[tuple(e for e,s in path)]
            def W(path):
                return prob(path)**2*tree[path][0]
            for path,(V,R,rates,z,mass,qs) in tree.items():
                if len(path)==n:
                    continue
                EW = ER = F(0)
                for e in range(2):
                    ev = 0
                    for s in (-1,1):
                        child = path+((e,s),)
                        v,r,_,_,u,_ = tree[child]
                        ev += 2*u*v/mass
                        EW += u*W(child)/mass
                        ER += u*r/mass
                    assert ev==V*(1-z[e])
                h = R-ER
                x = W(path)
                assert h>=0
                assert x <= EW*sum(1/(1-y) for y in z)/2 <= EW*(1+rates[0]/6)
                extra = x-(1+rates[1]/6)*EW-4*h/3
                assert extra<=0 or extra**2<=4*(rates[1]/6)*x*(4*h/3)
                local += 1
            for mode,Q in product(range(2),(F(21,20),F(7,5),F(2),F(5))):
                # Sum at the stopping line and maximize the expected
                # stopped value independently by backward induction.
                crossing = beta = end = total = H = end_R = F(0)
                def visit(path):
                    nonlocal crossing,beta,end,total,H,end_R,partial,max_drift
                    V,R,rates,z,mass,qs = tree[path]
                    q = qs[mode]
                    qnew = q*(1+rates[mode]/6)
                    y = q*W(path)
                    assert q<=Q
                    if len(path)==n or qnew>Q:
                        total += mass
                        end_R += mass*R
                        if len(path)<n:
                            beta += mass*prob(path)
                            partial += 1
                        else:
                            end += mass*V
                        return mass*y
                    crossing += mass*(qnew-q)*y
                    kids = [path+(pair,) for pair in BRANCHES]
                    H += mass*R-sum(tree[k][4]*tree[k][1] for k in kids)
                    return max(mass*y,sum(visit(k) for k in kids))
                best = visit(())
                assert total==1 and H==tree[()][1]-end_R
                assert crossing <= (Q-1)*best
                assert W(())<=best
                if mode==0:
                    assert best <= Q*(beta+end)
                else:
                    X = Q*(beta+end+F(4,3)*H)
                    assert best<=X or (best-X)**2<=4*best*X
                    assert best<=6*X
                # Compute failure on whole paths instead of at the stopping line.
                direct = sum(node[4] for path,node in tree.items() if len(path)==n
                             and prob(path) and node[5][mode]>Q)
                assert beta==direct
                if 0<beta<ps[()]:
                    levels += 1
                    early = max(early,beta)
                stops += 1
                if best:
                    max_drift = max(max_drift,crossing/((Q-1)*best))
    assert levels>0 and max_drift>0 and early>0
    return {"tree_nodes":prefixes,"weighted_steps":local,"stopping_tests":stops,
            "mixed_stopping_tests":levels,"early_nodes":partial,
            "max_crossing_ratio_floor_thousandths":int(max_drift*1000)}

def answer_selection():
    # d=1. If G selects the answer instead of the index, (3) can fail.
    p = F(99,100)
    v = 4*p*(1-p)
    plus = (1+2*p)/4
    post = 3*p/(4*plus)
    new_v = 4*post*(1-post)
    lhs = plus**2*v
    rhs = (1+v/3)*plus*new_v
    assert lhs>rhs
    return {"selected_answer":"plus","fails_orbit_weighted_step":[str(lhs),str(rhs)]}


def first_hit():
    # Check first qualifying time for every list in a toy cube of indices.
    d,n = 4,7
    family = [({0},4),({1,2},3),({0,1,3},2),({0,1,2,3},1)]
    hits = [0]*len(family)
    fail = 0
    for seq in product(range(d),repeat=n):
        missed = False
        for i,(s,j) in enumerate(family):
            nohit = s.isdisjoint(seq[:j])
            assert nohit==any(s.isdisjoint(seq[:k]) for k in range(j,n+1))
            missed |= nohit
            hits[i] += int(nohit)
        fail += int(missed)
    for h,(s,j) in zip(hits,family):
        assert F(h,d**n)==(1-F(len(s),d))**j
    assert fail<=sum(hits)
    return {"designs":d**n,"missed":fail,"union_bound":sum(hits)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true")
    args = parser.parse_args()
    result = {f.__name__: f() for f in (first_hit,answer_selection,paths)}
    print(json.dumps(result,indent=2,sort_keys=True),flush=True)
    if args.lean:
        import check_wilson_invariant_return as replay
        replay.AUDITS = ("OrbitPatch","StapleSign","ProbePaths")
        replay.verify_lean(os.environ.copy())


if __name__ == "__main__":
    main()
