"""Exact pinned quadratic tests for all depths of soft or hard sym27.

The four-variable check bounds leakage from transverse fine modes into
the coarse gradient. The two univariate checks close the energy estimates.
"""
from fractions import Fraction as F
from itertools import product
from math import comb, prod
import json
from pathlib import Path
import sys
sys.dont_write_bytecode = True
from wilson_sym27_stiffness import I, y, R, even, perm, scalar, check


def leakage():
    u, w = [1-x for x in y], [1+x for x in y]
    v = [u[i]*w[i] for i in I]
    h = [prod(w[j] for j in I if j != i) for i in I]

    def b(i, j):
        if i == j:
            return R.zero
        a, d = [u[k] for k in I if k not in (i,j)]
        return 12-3*(a+d)+a*d

    def z(i, j):
        return sum(u[k]*b(k,i)*b(k,j) for k in I)

    diagonal = even(9*w[0]*h[0]**2+v[0]*z(0,0))
    cross = even(3*(h[0]+h[1])*b(0,1)+z(0,1))
    other = prod(4-sum(a*x for a,x in zip(signs,y))
                 for signs in product((1,-1),repeat=4) if signs != (1,)*4)
    e, d = even(other), even(other*sum(u))
    p = [1-x for x in y]
    s = sum(p)
    a = sum(p[i]*perm(diagonal,i) for i in I)
    a += 2*sum(p[i]*p[j]*perm(cross,i,j) for i in I for j in I if i < j)
    numerator = a*d-576*s*s*e
    denominator = 288*s*d
    cert = 283*denominator-1680*numerator
    check(cert(1,1,1,0) == 0 and denominator(1,1,1,0)>0, "saturated Fourier bound")
    return scalar(cert,11)


def positive_on_unit(poly,degree):
    terms = {a[0]:int(v) for a,v in poly.items()}
    check(poly.degrees()[0] <= degree and not any(poly.degrees()[1:]), "degree")
    result = [sum(c*comb(degree-k,i-k) for k,c in terms.items() if k<=i)
              for i in range(degree+1)]
    check(min(result)>0, "positive Bernstein coefficients")
    return result


def short_tests():
    x = y[0]
    # Substitute t=x/2. Scale the difference by 640000*(1-t)^2.
    one = (2-x)
    # (17/100)*(1/(4w)+17/100+7w/800)*640000*w^2
    # = 17*(1600*w+1088*w^2+56*w^3), w=(2-x)/2
    leak = 20000*one**2 - 17*(800*one+272*one**2+7*one**3) - 20000*x*(1-x)
    check(leak == 119*x**3+34662*x*x-66476*x+33352, "weighted leakage")
    # Substitute t=x/3 in 10*(7-5*(1-t)^3) times the difference.
    gap = (16*x-15)*(189-5*(3-x)**3)+60*(3-x)**3
    check(gap == 80*x**4-855*x**3+3375*x*x-2781*x+810, "transverse bound")
    inv = lambda t: 1/(4*t)+F(17,100)+F(7,800)*t
    check(F(283,1680)<F(17,100), "leakage relaxation")
    check(F(17,100)*inv(F(1,2))<F(1,8), "high T")
    check(inv(F(1,3))<1 and inv(F(2,3))<F(5,9), "transverse high aliases")
    check(1+F(17,25*3)+F(7,200*9)<F(5,4), "low alias")
    check(F(7,800)<F(1,4*4*4), "monotone inverse")
    fn = lambda t: sum(F(comb(4,j),1)/(4*j-t) for j in range(5))
    low, high = F(43044114,10**8), F(43044115,10**8)
    check(fn(low)<0<fn(high), "Dirichlet root")
    return dict(weighted=positive_on_unit(leak,4),transverse=positive_on_unit(gap,5),
                root_bracket=list(map(str,[low,high])),
                root_checks=list(map(str,[fn(low),fn(high)])))


if __name__ == "__main__":
    rec = dict(leakage=leakage(),low_frequency=short_tests())
    s = json.dumps(rec,sort_keys=True,indent=2)+"\n"
    if sys.argv[1:] == ["--write"]:
        (Path(__file__).resolve().parents[1]/"data/wilson_sym27_pinned.json").write_text(s)
    elif sys.argv[1:]:
        raise SystemExit("optional argument --write")
    print(s,end="")
