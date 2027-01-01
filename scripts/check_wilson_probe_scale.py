"""Exact finite checks for the comparison in WILSON_PROBE_SCALE.md."""
import argparse
from fractions import Fraction as F
from itertools import product
import json
import os


def transfer_signs():
    # Rational orthonormal bases on a two-point space. Compute the
    # covariance under the periodic law directly from the two kernels.
    cases = 0
    branches = [0, 0]
    for i in range(2, 12):
        x, y = F(i*i-1, i*i+1), F(2*i, i*i+1)
        for j, h, side in product(range(1, 12), range(1, 6), range(2)):
            a = (y, x) if side else (x, y)
            b = (-a[1], a[0])
            assert x*x + y*y == 1
            lam = F(j, 12)
            r = 4*h
            z = 1+lam**r
            joint = [[(a[m]*a[n]+b[m]*b[n]*lam**(r//2))**2/z
                      for n in (0, 1)] for m in (0, 1)]
            assert sum(map(sum, joint)) == 1

            def sign(v):
                return 1 if v >= 0 else -1

            def cov(f):
                mean = sum(f[m]*sum(joint[m]) for m in (0, 1))
                return sum(f[m]*f[n]*joint[m][n] for m in (0, 1) for n in (0, 1))-mean**2

            A = sum(abs(u*u-v*v) for u, v in zip(a, b))
            B = sum(abs(u*v) for u, v in zip(a, b))
            c1 = cov([sign(u*u-v*v) for u, v in zip(a, b)])
            c2 = cov([sign(u*v) for u, v in zip(a, b)])
            assert c1 >= lam**r * A**2 / z**2
            assert c2 >= 2 * lam**(r//2) * B**2 / z
            assert A+2*B >= 2
            assert 2*max(c1, c2)*z >= lam**r
            branches[int(A >= 1)] += 1
            cases += 1
    assert min(branches) > 0
    return {"periodic_transfer_cases": cases, "branches": branches}


def axis_change():
    # In four independent sets of chains aligned along the four axes,
    # normalized traces at fixed spatial shape equal (1+q^time)^volume.
    # All clock ratios used here are integers. Work before logarithms.
    count = 0
    for q, r, ratio in product((F(1, 4), F(1, 2), F(3, 4)), (4, 8), (2, 3, 4)):
        ell = ratio*r
        t = r//2
        m = ell//t

        def z(s):
            return 1+q**s

        def h(v):
            return z(t)**v / z(v*t)

        # Cancel common powers of spectator lengths before checking.
        assert h(2)**ratio <= h(m)
        assert h(m) <= h(2)**(m-1)
        assert z(r)**((m-1)*ratio**3) <= h(m)**(ratio**3)
        assert h(m)**(ratio**3) <= z(t)**((m-1)**3*m)
        assert z(r)**(ratio**3) <= z(t)**(m*(m-1)**2)
        if ratio == 2:
            assert (z(r)**2/z(ell))**8 <= z(t)**108
        count += 1
    return {"axis_symmetric_examples": count}


def parity_chain():
    count = 0
    for k, q in product((4, 6, 8, 10), (F(1, 4), F(3, 5), F(7, 8), F(15, 16))):
        rho = 2*q/(1+q*q)
        z = second = opposite = 0
        tables = ({}, {})
        for s in product((-1, 1), repeat=k):
            m = sum(s[i] != s[i-1] for i in range(k))
            mass = (1-q)**m*(1+q)**(k-m)/2**k
            z += mass
            second += mass*sum(s)**2
            opposite += mass*s[0]*s[k//2]
            for j in (0, 1):
                key = s[j::2]
                total, mean, square = tables[j].get(key, (0, 0, 0))
                tables[j][key] = total+mass, mean+mass*sum(s), square+mass*sum(s)**2
            count += 1
        assert z == 1+q**k
        assert opposite == 2*q**(k//2)
        residual = 0
        for table in tables:
            for key, (mass, mean, square) in table.items():
                assert mean == (1+rho)*sum(key)*mass
                residual += square-mean**2/mass
        assert residual == (1-rho)*second
        assert 1-rho == (1-q)**2/(1+q*q)
    return {"rings": 16, "spin_configurations": count}


def constants():
    assert 256 == F(1, 2)**2 * 8192 / 8
    assert 22 < 3**4
    assert F(108*3, 2**16) < F(6, 100)
    assert 1-F(6, 100) > F(9369, 10000)
    return {"purity_loss_upper": str(F(108*3, 2**16)), "critical_rate": 256}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true")
    args = parser.parse_args()
    checks = (transfer_signs, axis_change, parity_chain, constants)
    print(json.dumps({f.__name__: f() for f in checks}, indent=2, sort_keys=True), flush=True)
    if args.lean:
        import check_wilson_invariant_return as replay
        replay.AUDITS = ("ProbePaths", "PairedProbeDecay", "GaugeProbeDecay", "ProbeScale")
        replay.verify_lean(os.environ.copy())


if __name__ == "__main__":
    main()
