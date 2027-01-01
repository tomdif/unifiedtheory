#!/usr/bin/env python3
"""Exact finite controls for WILSON_LOCAL_SUPPRESSION.md."""
import argparse
from fractions import Fraction as Q
import json
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run without -O to retain all certificate checks.")


def matmul(a, b):
    return tuple(tuple(sum(a[i][k]*b[k][j] for k in range(2)) for j in range(2))
                 for i in range(2))


def tr(a):
    return a[0][0] + a[1][1]


def transfers():
    # Positive two-state transfer with a noncommuting derivative insertion.
    checks = active = strict = improved = 0
    cap = Q(101, 100)  # exp(M)
    D = ((1, 0), (0, 2))
    for x in map(Q, (0, '1/16', '1/4', 1, 3, 10, 32)):
        K = ((1+x, 1), (1, 1+2*x))
        assert matmul(K, D) != matmul(D, K)
        A = ((0, 1), (-1, 0))
        ak, ka = matmul(A, K), matmul(K, A)
        control = tuple(tuple(ak[i][j]-ka[i][j] for j in range(2)) for i in range(2))
        powers = [((1, 0), (0, 1))]
        for _ in range(36):
            powers.append(matmul(powers[-1], K))
        z = list(map(tr, powers))

        def exp_h(q):
            return Q(z[q]**(q//2+1), z[q+2]**(q//2))

        def mean(q):
            return Q(tr(matmul(D, powers[q-1])), z[q])

        for q in range(4, 34, 2):
            r = q//2-1
            pair = matmul(D, powers[r])
            cov = Q(tr(matmul(pair, pair)), z[q]) - mean(q)**2
            ratio = Q(z[q]*z[q+4], z[q+2]**2)
            derivative = (q*(q+2)//2)*(mean(q)-mean(q+2))
            rhs = (q*(q+2)//2)**2 * cov * (ratio-1)
            assert exp_h(q) >= exp_h(q+2) >= 1
            assert exp_h(q)/exp_h(q+2) == ratio**(q//2+1)
            assert ratio >= 1 and cov >= 0
            assert derivative**2 <= rhs
            strict += int(derivative**2 < rhs)
            # A skew change of basis gives a commutator of zero mean.
            # With only two levels, eliminating the off-diagonal part
            # saturates the entropy gradient Cauchy inequality.
            for t in (q, q+2):
                assert tr(matmul(control, powers[t-1])) == 0
            ctr = matmul(control, powers[r])
            ctl = Q(tr(matmul(ctr, ctr)), z[q])
            cross = Q(tr(matmul(pair, ctr)), z[q])
            assert 0 <= cross**2 <= cov*ctl
            reduced = cov - (cross**2/ctl if ctl else 0)
            assert 0 <= reduced <= cov
            assert derivative**2 == (q*(q+2)//2)**2 * reduced * (ratio-1)
            improved += int(reduced < cov)
            if exp_h(q) < cap:
                # log(ratio) >= 1-1/ratio. Verify (3) even with that smaller drop.
                clock_weight = Q(2*q**3, q+2)
                drop = (q//2+1)*(1-1/ratio)
                assert ratio <= cap
                assert derivative**2 <= cap*q**5*cov*drop/clock_weight
                active += 1
            checks += 1
    assert 0 < strict == improved < checks and 0 < active < checks
    return dict(comparisons=checks, strict=strict, unsaturated=active,
                strict_commutator_improvements=improved,
                exponential_of_cap=str(cap))


def clock():
    s = 4096
    v_over_m = 8*s**3
    delta = Q(1, 8)
    assert delta**4*s == 1
    weights = [Q(2*q**3, q+2) for q in range(s//2, s, 2)]
    total = sum(weights)
    survival = 1-sum(x*x for x in weights)/(delta*total)**2
    coefficient = v_over_m/(4*(1-delta)*total*survival)
    assert survival > Q(9, 10) and coefficient < 9
    for a in (Q(1, 5), Q(1, 2), Q(3, 4), Q(19, 20)):
        assert (6/(1-a**3))*(6*(1-a**3)/53) == Q(36, 53)
        assert (24/(1-a**3))*(3*(1-a**3)/106) == Q(36, 53)
    assert 4/(1-Q(1, 16)) == Q(64, 15)
    return dict(s=s, first=s//2, last=s-2, delta=str(delta),
                survival_lower="9/10", coefficient_before_cap_upper=9,
                limiting_energy_threshold="36/53", cube_tail_constant="64/15")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    record = dict(scope="Exact finite transfer and clock checks only. No Wilson samples.",
                  transfers=transfers(), clock=clock())
    result = json.dumps(record, sort_keys=True, indent=2, allow_nan=False) + "\n"
    if args.write:
        (Path(__file__).resolve().parents[1]/"data"/"wilson_local_suppression.json").write_text(result)
    print(result, end="")


if __name__ == "__main__":
    main()
