#!/usr/bin/env python3
"""Two-precision Gaussian controls for alternating time cuts. No Wilson data."""
import argparse
import json
from collections import Counter
from itertools import combinations_with_replacement
from math import factorial
from pathlib import Path

from flint import arb, ctx

ROOT = Path(__file__).resolve().parents[1]
PATH = ROOT / 'data' / 'wilson_gaussian_cut_count.json'
if not __debug__:
    raise RuntimeError('This verifier needs assertions')


def integer(x):
    i = int(x.floor().unique_fmpz())
    assert i <= x < i + 1
    return i


def fixed(x, n=10**8):
    return integer(x*n)


def cyclic(P):
    # Frequencies up to sign. Spatial generator uses (1-cos) per axis.
    return [(1-(arb(2*j)/P).cos_pi(), 1 if j in (0, P//2) else 2)
            for j in range(P//2 + 1)]


def spectrum(P):
    freq = cyclic(P)
    assert sum(f for a, f in freq) == P
    # Absolute temporal multiplier. Omit the exact zero at P/4.
    time = [(1-a, n) for a, n in freq[:P//4]]
    assert all(x > 0 for x, n in time)
    assert sum(n for x, n in time) == P//2 - 1
    space = []
    for i, j, l in combinations_with_replacement(range(len(freq)), 3):
        n = 6
        for c in Counter((i,j,l)).values():
            n //= factorial(c)
        n *= freq[i][1]*freq[j][1]*freq[l][1]
        space.append((1+freq[i][0]+freq[j][0]+freq[l][0], n))
    assert sum(n for a, n in space) == P**3
    return time, space


def log_traces(P, pset, mass, time, space):
    # Z_p = Tr R^p on the full L^2 space, R=C*C. Terms with
    # tiny singular values are bounded together before taking logs.
    m2 = mass**2
    pset = sorted(set(pset))
    assert min(pset) > 0
    z = {p: arb(0) for p in pset}
    nn = {p: 0 for p in pset}
    cutoff = arb(2)**(-87)
    # Sum a short Taylor polynomial using temporal power sums whenever
    # the entire time column is small. Bound its nonnegative tail.
    columns = {p: [(y**(2*p),k) for y,k in time] for p in pset}
    moments = {p: [sum(k*y**j for y,k in columns[p])/j
                   for j in range(1,9)] for p in pset}
    limit = arb(2)**(-11)
    assert 2*limit**9 < cutoff
    for a, n in space:
        w = 1/(a+m2/2)
        assert 0 < w < 1
        for p in pset:
            r = w**(2*p)
            if r < cutoff:
                break
            if r < limit:
                h = arb(0)
                for wj in reversed(moments[p]):
                    h = wj+r*h
                z[p] += n*r*h
                # Include all these entries in the omission error below.
                continue
            for b, k in columns[p]:
                x = r*b
                if x < cutoff:
                    break
                z[p] -= n*k*(-x).log1p()
                nn[p] += n*k
    for p in pset:
        rest = (P**3*(P//2-1) - nn[p])*2*cutoff
        assert rest >= 0 and -(-cutoff).log1p() < 2*cutoff
        z[p] += arb(0,rest)
        assert z[p] > 0
    return z


def row(P, A):
    assert P%4 == 0
    time, space = spectrum(P)
    pc = (P-1).bit_length()
    B = arb(2).log()
    power = arb(P**4).root(3)
    # Find the best upper and lower bounds on a deterministic grid
    # of points in inverse temperature. Group includes sign, translations
    # by two in time, full spatial translations, time reversal and Oh.
    group = 96*P**4
    star = integer((A/(4*B)).root(3)*power + arb(1)/2)
    pset = {max(1, (star*i+5)//10) for i in range(8, 24)}
    pset.add(pc)
    gapless = log_traces(P, pset, 1/arb(P), time, space)
    massive = log_traces(P, [pc], arb(1), time, space)
    assert gapless[pc] > massive[pc]
    ub = min(integer(gapless[p]+2*p*B)+1 for p in pset)
    lb = 0
    witness = None
    # Invariant trace positivity at integer p. Keep energy in [B0,B).
    for p in sorted(pset):
        left = [r for r in pset if r<p]
        right = [r for r in pset if r>p]
        if not left or not right:
            continue
        r = min(left, key=lambda r: float(gapless[r]-2*(p-r)*B))
        for j in range(20):
            B0 = B*j/20
            t = min(right, key=lambda t: float(gapless[t]+2*(t-p)*B0))
            before = gapless[p]-arb(group).log()
            high = gapless[r]-2*(p-r)*B
            kept = 1-(high-before).exp()
            if j:
                low = gapless[t]+2*(t-p)*B0
                kept -= (low-before).exp()
            if kept > 0:
                floor = integer(before+kept.log()+2*p*B0)
                if floor > lb:
                    lb = floor
                    witness = [r,p,t,j]
    assert 0 <= lb <= ub and (P < 128 or lb > 0)
    return dict(P=P, p_log=pc, log_trace_regulated_e8=fixed(gapless[pc]),
                log_trace_mass1_e8=fixed(massive[pc]),
                regulated_ratio_to_leading_e8=fixed(4*pc**2*gapless[pc]/(A*P**4)),
                log_N_invariant_lower=lb, log_N_full_upper=ub,
                lower_witness_r_p_t_j=witness,
                log_N_leading_e8=fixed(3*(A*B*B/4).root(3)*power))


def report(bits):
    ctx.prec = bits
    A = arb(3).zeta()/(4*arb.pi()**2)
    return dict(A_e12=fixed(A,10**12), rows=[row(P,A) for P in (8,16,32,64,128,256)])


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--write',action='store_true')
    args = parser.parse_args()
    out = report(160)
    assert out == report(256)
    data = dict(model='Gaussian controls, not Wilson', bits=[160,256],
                singular_threshold='1/2', regulator='m=1/P', **out)
    txt = json.dumps(data,indent=2,sort_keys=True)+'\n'
    if args.write:
        PATH.write_text(txt)
    assert PATH.read_text()==txt
    for y in out['rows']:
        print(y['P'],y['log_N_invariant_lower'],y['log_N_full_upper'],
              y['regulated_ratio_to_leading_e8'])
    print('verified')


if __name__ == '__main__':
    main()

