#!/usr/bin/env python3
"""Interval bounds for the two weak-tube action integrals.

See WILSON_TUBE_ACTIONS.md. This tests the explicit one-loop potential
and the monotonicity assertion in the Ising example. No spectral fit.
"""
from argparse import ArgumentParser
from pathlib import Path
import json
from flint import acb, arb, ctx

if not __debug__:
    raise RuntimeError("Assertions required")

ROOT = Path(__file__).resolve().parents[1]
ctx.prec = 192
PI = arb.pi()
N, M, T = 65, 28, 68


def interval(x):
    d = 10**24
    lo = int((d*x).lower().floor().unique_fmpz())
    hi = int((d*x).upper().ceil().unique_fmpz())
    assert d*x >= arb(lo) and d*x <= arb(hi) and hi-lo <= 2
    return [f"{i//d}.{i%d:024d}" for i in (lo, hi)]


def ising():
    # For log Z at equal sides F(1) >= pi/12 + log(1+exp(-pi/4)).
    c = PI/12
    slope = (1 + (-PI/4).exp()).log() - c
    assert slope > arb(1)/10
    return interval(slope)


def action(k):
    assert k in (1, 2)
    series = [4*arb(2*m).zeta()/(m*(2*m+1)*(2*m+2)) for m in range(1, N+1)]
    correction = []
    for n in range(1, M+1):
        r = (-1)**((k-1)*n)*(-2*PI*n/k).exp()
        correction.append(8*k*r/(PI*n*(1-r)) + 16*r/(1-r)**2)
    const = 3 - 2*PI.log()

    def f(t, analytic):
        y = (-t).exp()/2
        x = PI*y
        y2 = y*y
        p = acb(0)
        for c in reversed(series):
            p = y2*(c+p)
        v = (2*k/PI)*(const+2*t+p)
        for n, b in enumerate(correction, 1):
            v += b*(n*x).sinc()**2
        return x*x*v.sqrt(analytic=analytic)

    prefactor = 2*arb(2*k).sqrt()
    tol = arb(1)/(1 << 119)
    total = acb(0)
    for a, b in zip((0, 1, 4, 16), (1, 4, 16, T)):
        total += acb.integral(f, a, b, rel_tol=tol, abs_tol=tol,
                              eval_limit=300000, depth_limit=1000)
    assert total.is_finite() and total.imag.contains(0)
    trunc = 8*arb(4)**(-N) + 27*(-PI*(M+1)).exp()
    assert trunc < arb("1e-36")
    # V(x)/x^2 >= 32/pi^4 and sqrt(V)/x > 1/2.
    assert 32/PI**4 > arb(1)/4
    remainder = 2*prefactor*trunc*(PI**2/8) + 10*PI/2*(-arb(T)).exp()
    return prefactor*total.real + arb(0, remainder)


def run():
    single, double = action(1), action(2)
    flat = arb(2).sqrt()*PI**2/(3*arb(3).sqrt())
    assert flat < single and single < arb("6.23186")
    assert arb(2).sqrt()*single < double < 2*single
    return dict(precision=ctx.prec, N=N, M=M, T=T, S11=interval(flat),
                S21=interval(single), S22=interval(double),
                excess_2S21_minus_S22=interval(2*single-double),
                lower_bound_for_ising_slope=ising())


if __name__ == "__main__":
    ap = ArgumentParser()
    ap.add_argument("--write", action="store_true")
    args = ap.parse_args()
    s = json.dumps(run(), indent=2, sort_keys=True) + "\n"
    if args.write:
        (ROOT / "data" / "wilson_tube_actions.json").write_text(s)
    print(s, end="")
