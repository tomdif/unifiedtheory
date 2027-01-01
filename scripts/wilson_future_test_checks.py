"""Polynomial identity for a quartic tilt of a Gaussian with two fixed later tests."""
import argparse
from collections import Counter
import json
from pathlib import Path
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product

if not __debug__:
    raise RuntimeError("Use assertions")

OUT=Path(__file__).resolve().parents[1]/"data/wilson_future_test_checks.json"


# Polynomials in u=M_s=1-s. Joint reference covariance of X,Y_s,Y_t,Y_v
# at indices 0,1,2,3 is the minimum of the two retained fractions.
def add(*ps):
    q=[Q(0)]*max([len(p) for p in ps]+[1])
    for p in ps:
        for i,a in enumerate(p):
            q[i]+=a
    while len(q)>1 and not q[-1]:
        q.pop()
    return tuple(q)


def times(c,p):
    return add(tuple(c*x for x in p))


def prime(p):
    return add(tuple(i*p[i] for i in range(1,len(p))))


def mul(a,b):
    return add(*(times(x,(0,)*i+b) for i,x in enumerate(a)))


def evaluate(p,t):
    return sum(x*t**i for i,x in enumerate(p))


def integral(p,t):
    return sum(Q(x,i+1)*(1-t**(i+1)) for i,x in enumerate(p))


def run(late,cnt):
    coeff=((1,),(0,1),(late[0],),(late[1],))
    @lru_cache(None)
    def gram(ns):
        if not any(ns):
            return (1,)
        i=next(i for i,n in enumerate(ns) if n)
        a=list(ns)
        a[i]-=1
        out=[]
        for j,k in enumerate(a):
            if k:
                b=a.copy()
                b[j]-=1
                out.append(times(k,mul(coeff[max(i,j)],gram(tuple(b)))))
        return add(*out)
    # W(x)=1+x^2/5+x^4/9. F_ex=-W'/W, W times F_ex is polynomial.
    W=(1,0,Q(1,5),0,Q(1,9))
    def test(xpol,b,c,d):
        if min(b,c,d)<0:
            return (0,)
        return add(*(times(x,gram((a,b,c,d))) for a,x in enumerate(xpol) if x))
    bad=0
    for b,c,d in product(range(1,9),range(5),range(4)):
        mean=lambda j:test(W,j,c,d)
        force=lambda j:test(times(-1,prime(W)),j,c,d)
        lhs=times(-1,prime(mean(b)))
        rhs=add(times(-Q(b*(b-1),2),mean(b-2)),times(b,force(b-1)))
        assert lhs==rhs
        cnt["exact_later_test_identities"]+=1
        uncancelled=add(times(b*c*late[0],test(W,b-1,c-1,d)),
                        times(b*d*late[1],test(W,b-1,c,d-1)))
        if uncancelled!=(0,):
            assert add(rhs,uncancelled)!=lhs
            bad+=1
        # Use a deliberately inexact running force G(u)*Y_s^b.
        G=(Q(1,3),Q(2,7),-Q(1,6))
        error=add(force(0),times(-1,mul(G,mean(b))))
        rv=add(times(-1,mul(prime(G),mean(b))),
               times(-Q(b*(b-1),2),mul(G,mean(b-2))),
               times(b,mul(mul(G,G),mean(2*b-1))))
        ke=times(b,mul(G,add(force(b-1),times(-1,mul(G,mean(2*b-1))))))
        assert prime(error)==add(rv,ke)
        t=late[0]
        # The integration stops at the time of the first later test.
        assert evaluate(error,t)==evaluate(error,1)-integral(add(rv,ke),t)
        cnt["exact_integrated_error_checks"]+=1
    assert bad==(76 if late[1] else 16)
    cnt["missing_cross_block_controls"]+=bad


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    args=p.parse_args()
    cnt=Counter()
    for later in ((Q(3,5),Q(1,3)),(Q(2,3),Q(2,3)),(Q(4,7),Q(0))):
        run(later,cnt)
    s=json.dumps({"counts":cnt, "scope":"Rational polynomial expectations in a scalar non-Gaussian law."},sort_keys=True,indent=2)+"\n"
    if args.write:
        OUT.write_text(s)
    assert OUT.read_text()==s
    print(s)


if __name__=="__main__":
    main()

