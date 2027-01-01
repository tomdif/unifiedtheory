"""Exact finite transfer checks for WILSON_CONTINUUM_AUDIT.md."""
import argparse
from fractions import Fraction as F
from itertools import product
import json
import os


def validate_case(q, a, length, width):
    """Check a signed spatial translate at all times up to half the free period."""
    n = len(q)
    ix = range(n)
    d = length-2*width
    z = sum(x**length for x in q)
    p = [x**length/z for x in q]
    e = 1-p[0]
    defect = 1-sum(x*x for x in p)
    assert e <= defect <= 2*e <= 2*(z-1)
    assert q[1]**length <= z-1
    if defect <= F(1, 2):
        assert z-1 <= 2*defect
    vacuum = a[0][0]**2/z
    mean = sum(a[j][j]*q[j]**(length-width)/z for j in ix)
    forward = sum(q[j]**d*a[i][j]**2/z for i, j in product(ix, repeat=2))
    reverse = sum(q[i]**d*a[i][j]**2/z for i, j in product(ix, repeat=2))
    y0 = forward-vacuum-sum(a[i][0]**2/z for i in range(1, n))
    assert (mean-p[0]*a[0][0])**2 <= e*y0
    assert max(0, abs(vacuum-mean**2)-e*forward)**2 <= 4*forward*e*y0
    b = [[sum(a[i][j]*a[i][k] for i in ix) for k in ix] for j in ix]
    checks = 0
    for u in (1, length//2-2*width):
        rem = length-4*width-u
        assert rem >= 1
        quad = sum(b[i][j]**2*q[i]**u*q[j]**rem/z for i, j in product(ix, repeat=2))
        assert y0**2 <= e*quad and forward**2 <= quad
        checks += 1
    ntime = 0
    nhalf = 0
    for t in range(d//2+1):
        y = sum(a[i][j]**2*q[i]**t*q[j]**(d-t)/z for i in ix for j in range(1, n))
        assert y*y <= y0*(y0+reverse)
        ntime += 1
        for tail in product((-1, 1), repeat=n-1):
            unit = (1,)+tail
            pair = sum(unit[i]*unit[j]*a[i][j]**2*q[i]**t*q[j]**(d-t)/z
                       for i, j in product(ix, repeat=2))
            assert abs(pair-vacuum) <= q[1]**t*forward+y
            nhalf += 1
    return checks, ntime, nhalf


def rare_excited():
    # Squared amplitude of the only nonzero matrix entry, at (2,1).
    rho, xi, width = F(2, 5), F(4, 5), 1
    count = 0
    for length in (12, 20, 32, 64, 128):
        z = 1+rho**length+(rho*xi)**length
        p1 = rho**length/z
        amp2 = rho**(2*width)/p1
        quad = amp2**2*rho**(length-4*width)/z
        assert (1-1/z)*quad == 1+xi**length
        assert amp2*(rho*xi)**(length-2*width)/z <= 1
        for t in range((length-2*width)//2+1):
            pair = amp2*(rho*xi)**t*rho**(length-2*width-t)/z
            assert pair == xi**t
            count += 1
    return count


def main():
    if not __debug__:
        raise RuntimeError("Use assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true")
    args = parser.parse_args()
    cases = []
    for q0, length, width, seed in product(((3, 1), (4, 3, 2), (5, 3, 3, 1)),
                                            (12, 16), (1, 2), range(4)):
        q = [F(x, q0[0]) for x in q0]
        a = [[(5*i+2*j+i*j+seed) % 7-3 for j in range(len(q))] for i in range(len(q))]
        cases.append(validate_case(q, a, length, width))
    print(json.dumps(dict(settings=len(cases), four_copy_checks=sum(x[0] for x in cases),
                          late_column_checks=sum(x[1] for x in cases),
                          translated_pairs=sum(x[2] for x in cases),
                          rare_transition_delays=rare_excited(),
                          scope="exact rational finite comparisons, no Wilson values"),
                     sort_keys=True, indent=2))
    if args.lean:
        import check_wilson_invariant_return as replay
        replay.AUDITS = ("ContinuumAudit",)
        replay.verify_lean(os.environ.copy())


if __name__ == "__main__":
    main()
