"""Exact finite checks for WILSON_TYPICAL_ORBIT.md."""
import argparse
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
import json
from math import comb, factorial, prod
import os

# A shared latent sign Z.  Conditional on Z, the local signs F_i are
# independent and agree with it with probability 3/4. One possible letter
# w in {-1,0,1} has probability (1 + 2*w*F_i/5)/3. The decoder flips F_i
# independently with probability 1/64.  None of the latent signs is data.
ABSENT = 2
ALPHABET = (-1,0,1)
ETA = F(3,10)
NU = F(1,5)


@lru_cache(None)
def mass(s):
    return sum(prod((F(1)+F(z*w,5))/3 for w in s if w!=ABSENT)
               for z in (-1,1))*F(1,2)


@lru_cache(None)
def prior(s):
    pos,neg = (prod(5+z*w for w in s if w!=ABSENT) for z in (1,-1))
    return F(pos-neg,2*(pos+neg))


def delete(s,i):
    return s[:i]+s[i+1:]


def phi(t):
    return max(F(0),min(F(1),2*(t-1+ETA)/ETA))


@lru_cache(None)
def score(s,w):
    m = prior(s)
    mean = (m+F(2*w,5))/(1+F(2*w,5)*m)
    return 1-mean**2-F(1,16)


@lru_cache(None)
def probabilities(s):
    m = prior(s)
    pr = tuple((1+F(2*w,5)*m)/3 for w in ALPHABET)
    assert min(pr)>=NU and sum(pr)==1
    assert all(mass(s+(w,))==mass(s)*u for w,u in zip(ALPHABET,pr))
    return pr


@lru_cache(None)
def x(s,w):
    a = [phi(score(s,u)) for u in ALPHABET]
    assert max(a)==1
    d = sum(y*z for y,z in zip(probabilities(s),a))
    assert d>=NU
    return phi(score(s,w))/max(d,NU)


def smooth():
    # h(S) is the conditional mean of Z.  Check both sides of the exact
    # increment formula, the maximum atom bound, and monotonicity.
    checks = exact = 0
    for n in range(3,9):
        moments = []
        for k in range(n+1):
            total = delta = F(0)
            for s in product(ALPHABET,repeat=k):
                h = 2*prior(s)
                total += mass(s)*h*h
                if k<n:
                    for w in ALPHABET:
                        full = s+(w,)
                        delta += mass(full)*(2*prior(full)-h)**2
            moments.append((total,delta))
        for k in range(n):
            assert moments[k+1][0]-moments[k][0]==moments[k][1]>=0
            exact += 1
        for p in (F(1,11),F(1,3),F(1,2),F(3,4),F(10,11)):
            probs = [comb(n-1,k)*p**k*(1-p)**(n-1-k) for k in range(n)]
            assert sum(probs)==1
            assert sum(q*t[1] for q,t in zip(probs,moments))<=max(probs)
            checks += 1
    return {"orthogonal_increments":exact,"atom_bounds":checks}


def activate():
    runs = []
    count = changed = comparisons = 0
    for M in (4,5):
        for p in (F(1,5),F(1,2),F(4,5)):
            prob = mean = second = success = diag = cross = F(0)
            removed = replacement_cost = F(0)
            for s in product((*ALPHABET,ABSENT),repeat=M):
                indices = [i for i,w in enumerate(s) if w!=ABSENT]
                k = len(indices)
                mu = p**k*(1-p)**(M-k)*mass(s)
                prob += mu
                xs = {i:x(delete(s,i),s[i]) for i in indices}
                z = sum(xs.values(),F(0))/(M*p)
                mean += mu*z
                second += mu*z*z
                success += mu*int(z>0)
                diag += mu*sum(t*t for t in xs.values())
                for i in indices:
                    for j in indices:
                        if i==j:
                            continue
                        wo = tuple(w for k,w in enumerate(s) if k not in (i,j))
                        t = x(wo,s[i])
                        cross += mu*xs[i]*xs[j]
                        removed += mu*t*xs[j]
                        replacement_cost += mu*abs(xs[i]-t)/NU
                        changed += int(xs[i]!=t)
                        comparisons += 1
                count += 1
            assert prob==mean==1 and 0<success<1
            assert diag<=M*p/NU and removed==M*(M-1)*p*p
            assert cross<=removed+replacement_cost
            assert (M*p)**2*second==cross+diag
            assert 1-success<=second-1 and 1<=second*success
            runs.append([M,str(p),int(success*1000),int(second*1000)])
    assert changed>0
    return {"configurations":count,"ordered_pairs":comparisons,
            "changed_normalized_scores":changed,
            "sites_p_success_second_floored_thousandths":runs}


def adversarial():
    # If each designates an arbitrary 'successful' sign after seeing
    # all others, all success events can coincide despite independent data.
    counts = []
    for n in (2,4,8,12):
        good = [sum(v==prod(s[:i]+s[i+1:]) for i,v in enumerate(s))
                for s in product((-1,1),repeat=n)]
        assert set(good)=={0,n} and good.count(0)==2**(n-1)
        counts.append([n,len(good),good.count(0)])
    return {"sites_configurations_all_failed":counts}


def clocks():
    # Independent Poisson counts at a time t conditional on the two allowed
    # patterns. The common exponential cancels. Compare with splitting a
    # Poisson total count by a uniform multinomial.
    design = 0
    for t,h,m,d in product((F(3,2),F(5),F(19,2)),(1,2,8,31), (4,6), (12,16)):
        w = (t**h/factorial(h))**m
        n = m*h
        via_total = (t*d)**n/factorial(n)*F(factorial(n),factorial(h)**m*d**n)
        assert w==via_total
        assert 1-w/(1+w)==1/(1+via_total)
        design += 1
    # The first two moments of independent exponential holding times
    # coincide with independent equally likely 0 and 2.  Use that law to
    # enumerate the centered clock replacement, with random prefix weights.
    tests = 0
    for n in range(1,8):
        prefix = tuple(F((3*j+1)%7,5) for j in range(n))
        d = 4*n
        changes = [sum(w*a/d for w,a in zip(prefix,e))
                   for e in product((-1,1),repeat=n)]
        assert sum(changes)==0
        assert sum(x*x for x in changes)==len(changes)*sum(y*y for y in prefix)/d**2
        tests += 1
    return {"poisson_ratios":design,"clock_variance_tests":tests}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean",action="store_true")
    args = parser.parse_args()
    result = {f.__name__:f() for f in (smooth,activate,adversarial,clocks)}
    print(json.dumps(result,indent=2,sort_keys=True),flush=True)
    if args.lean:
        import check_wilson_invariant_return as replay
        replay.AUDITS = ("TypicalOrbit",)
        replay.verify_lean(os.environ.copy())


if __name__=="__main__":
    main()
