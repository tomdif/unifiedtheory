"""All-alias Wilson transfer checks, independent path build and growing stacks."""
import argparse
from collections import Counter, defaultdict
from itertools import permutations, product
from math import factorial, pi
from pathlib import Path
import json
import numpy as np

if not __debug__:
    raise RuntimeError("Use assertions")

OUT = Path(__file__).resolve().parents[1] / "data/wilson_velocity_symbol_tests.json"
DIRECTIONS = range(4)
BITS = np.array(list(product(range(2), repeat=4)))


def star(x):
    return x.conj().swapaxes(-2, -1)


def stencil(i):
    """Count every directed step independently before transforming."""
    d = defaultdict(float)
    total = 0
    for off in product((-1, 0, 1), repeat=3):
        delta = list(off)
        delta.insert(i, 0)
        used = [j for j in DIRECTIONS if delta[j]]
        for path in permutations(used):
            total += 1
            wt = 1/(4*2**(3+len(path))*factorial(len(path)))
            steps = ([(j, delta[j]) for j in path]+[(i, 1)]*2+
                     [(j, -delta[j]) for j in reversed(path)])
            x = [0]*4
            for j, s in steps:
                x[j] += min(s, 0)
                d[j, tuple(x)] += s*wt
                x[j] += max(s, 0)
            assert x[i] == 2 and sum(abs(y) for y in x) == 2
    assert total == 79
    return d


STENCILS = [stencil(i) for i in DIRECTIONS]


def direct(k):
    mat = np.zeros((len(k), 4, 4), dtype=complex)
    for i in DIRECTIONS:
        for (j, loc), wt in STENCILS[i].items():
            mat[:, i, j] += wt*np.exp(1j*(k@loc))
    return mat


def one_step(k):
    z = np.exp(1j*k)
    x = np.sin(k/2)**2
    m = np.zeros((len(k), 4, 4), dtype=complex)
    for i in DIRECTIONS:
        ids = [j for j in DIRECTIONS if j != i]
        m[:, i, i] = (1+z[:, i])*np.prod(1-x[:, ids], axis=1)/4
        for j in ids:
            p, r = (x[:, a] for a in ids if a != j)
            m[:, i, j] = ((1-z[:, i]**2)*(1-z[:, j].conj())*
                          (1-(p+r)/2+p*r/3)/16)
    return m


def omega(k):
    return np.sum(4*np.sin(k/2)**2, axis=-1)


def check(q, depth, alpha, counts, maxima):
    g = np.expm1(1j*q)
    basis, _ = np.linalg.qr(g[:, None], mode="complete")
    y = basis[None, :, 1:]
    p = q[None, :]
    noise = np.zeros((3, 3), dtype=complex)
    gram = lambda a: star(a.reshape(-1, 3))@a.reshape(-1, 3)
    for i in range(1, depth+1):
        noise += gram(y)/alpha
        k = (p[:, None, :]/2 + pi*BITS[None, :, :]).reshape(-1, 4)
        m = one_step(k)
        if i == 1:
            raw = direct(k)
            assert np.max(np.abs(raw-m)) < 3e-14
            m = raw
            counts["independent_path_matrices"] += len(k)
        pp = np.repeat(y, 16, axis=0)
        y = star(m)@pp
        counts["alias_matrices"] += len(y)
        div = np.einsum("ni,nij->nj", np.expm1(-1j*k), y)
        assert np.max(np.abs(div)) < 2e-13
        assert np.linalg.eigvalsh(gram(y))[-1] <= 4.**(-i)*(1+3e-12)
        if omega(k[0]) <= .8:
            # Matrix inequality on all polarizations of the previous principal path.
            u = omega(k[0])/4
            floor = 1-19*u/15-u*u/2
            test = 4*gram(y[:1])-floor**2*gram(pp[:1])
            assert np.linalg.eigvalsh(test)[0] >= -3e-13
            counts["principal_bounds"] += 1
        p = k
    winv = 1/omega(p)[:, None, None]
    C = gram(y*np.sqrt(winv))+noise
    N = 2**depth
    t = N*N*float(omega(p)[0])
    gramLift = gram((winv*y)@np.linalg.inv(C))
    upper = np.linalg.eigvalsh(gramLift)[-1]**.5/N
    assert upper*(1+t/300) <= 1+4e-12
    assert t >= omega(q)-1e-12
    # Check the normal equations on the full input list including pin normals.
    U = winv*y@np.linalg.inv(C)
    assert np.max(np.abs(U/winv@C-y)) < 5e-12
    realized = star(y.reshape(-1, 3))@U.reshape(-1, 3)+noise@np.linalg.inv(C)
    assert np.max(np.abs(realized-np.eye(3))) < 5e-12
    counts[f"stacks_{depth}"] += 1
    if t > .1:
        maxima[depth] = max(maxima[depth], upper*(1+t/300))

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    rng = np.random.default_rng(272110)
    counts, maxima = Counter(), defaultdict(float)
    for depth, nr in enumerate([150, 64, 36, 4], 1):
        for mag in [1e-6, .14, .8, pi/2, pi]:
            for m in (1, 2, 3, 4):
                q = np.array([mag]*m+[0.]*(4-m))
                check(q, depth, 12.1, counts, maxima)
        for i in range(nr):
            q = rng.uniform(-pi, pi, 4)
            if i % 4 == 0:
                q *= 10**rng.uniform(-4, -.25)
            alpha = (12., 12.015/np.sqrt(1.0025), 12.1)[i % 3]
            check(q, depth, alpha, counts, maxima)
    assert min(maxima.values()) > .8
    result = dict(counts=counts,
                  max_scaled_ratio_for_t_gt_01={i:round(v, 7) for i, v in maxima.items()})
    body = json.dumps(result, sort_keys=True, indent=2)+"\n"
    if args.write:
        OUT.write_text(body)
    assert OUT.read_text() == body
    print(body)


if __name__ == "__main__":
    main()
