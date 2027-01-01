"""Finite checks for WILSON_DIRECT_SLICE_DECAY.md and the spatial comparison."""
import argparse
import json
import math
from functools import lru_cache
from pathlib import Path

import numpy as np

if not __debug__:
    raise RuntimeError("Checks require assertions.")
OUT = Path(__file__).resolve().parents[1] / "data/wilson_spatial_entropy.json"


def law(p):
    """Conditional information of axes in a finite probability array, in nats."""
    assert abs(p.sum()-1) < 1e-11 and p.min() >= 0

    @lru_cache(None)
    def entropy(keep):
        q = p.sum(axis=tuple(j for j in range(p.ndim) if j not in keep))
        q = q[q > 0]
        return -float(q @ np.log(q))

    def information(x, y, given=()):
        x, y, c = map(frozenset, (x, y, given))
        return entropy(x | c) + entropy(y | c) - entropy(c) - entropy(x | y | c)
    return information


def close(x, y):
    assert abs(x-y) < 3e-11, (x, y)


def le(x, y):
    assert x <= y+3e-11, (x, y)


def time_checks(rng):
    tested = positive = 0
    for size in (2, 3, 4):
        for spacing in (1, 2, 3):
            for n in (6, 9, 13, 20):
                s = spacing*n
                g = rng.uniform(.01, .41, (size, size))
                q = g.T @ g + 1.4*np.eye(size)
                q /= np.linalg.eigvalsh(q)[-1]
                p = [np.linalg.matrix_power(q, i) for i in range(s+1)]
                z = np.trace(p[s])

                def f(r):
                    weights = p[r]*p[s-r].T/z
                    return float((weights*np.log(p[r])).sum())

                def inc(r, t):
                    return f(r)-f(r+t)-f(s-t)+f(s)

                h = spacing
                base = inc(h, h)
                le(base, math.log(np.trace(p[h])/z))
                correction = inc(s-2*h, h)
                le(0, correction)
                positive += int(correction > 1e-10)
                losses = []
                for j in range(2, n-1):
                    # Ordered axes L,A,B, later cut. All four arcs are present.
                    w = np.einsum("la,ab,bv,vl->labv", p[h], p[h], p[(j-1)*h],
                                  p[s-(j+1)*h])/z
                    info = law(w)
                    x = info((3,), (1,), (0,))
                    y = info((3,), (2,), (0,))
                    close(info((3,), (1,), (0, 2)), 0)
                    close(x, inc(j*h, h))
                    close(y, inc((j-1)*h, h)+x-correction)
                    le(inc(j*h, 1), x)
                    losses.append((x, y))
                for l in (.15, 1/3, .49):
                    e = max([0]+[x-l*y for x, y in losses])
                    r = l/(1-l)
                    prev = base
                    for j, (x, y) in enumerate(losses, 2):
                        le((1-l)*x, l*prev+e)
                        le(x, r**(j-1)*base+e/(1-2*l))
                        prev = x
                        tested += 1
    assert positive > 0
    return {"directional_steps": tested, "rings_with_visible_wrap_correction": positive}


def gaussian_checks():
    tested = 0
    for a in (1, 2, 4):
        for mu in (.02, .11, .3, 1.0):
            t = math.exp(-a*mu)
            w = t*t/(1+t*t)
            close(math.log((1-w)/w)/(2*a), mu)
            for n in (4, 8, 16, 32):
                # Direct inverse of pinned tridiagonal precision.
                shift = np.eye(n-1, k=1)
                cov = np.linalg.inv((1+t*t)*np.eye(n-1)-t*(shift+shift.T))
                corr2 = cov[0, 1]**2 / (cov[0, 0]*cov[1, 1])
                close(corr2, w*(1-t**(2*(n-2)))/(1-t**(2*(n-1))))
                le(corr2, w)
                tested += 1
    return tested


def history_checks(rng):
    tested = caps = 0
    for _ in range(60):
        # Coarse indicators l,a,b and an additional remote observation o.
        # Two layers of fine indicators. The second reads the whole first layer.
        init = rng.exponential(size=(2,)*4)
        init /= init.sum()
        p = init
        budget = 0.
        for low, high in [((0, 1, 2, 3), (4, 5, 6)), ((4, 5, 6), (7, 8, 9))]:
            k = rng.exponential(size=(2,)*(len(low)+3))
            k /= k.sum(axis=(-3, -2, -1), keepdims=True)
            p = p[..., None, None, None]*k
            info = law(p)
            # KL to the product of the three true local one-step conditionals.
            charge = sum(info((x,), low+high[:j], (low[j],)) for j, x in enumerate(high))
            budget += charge
            for j in range(3):
                x, y = (high[j],), high[:j]+high[j+1:]
                u, v = (low[j],), low[:j]+low[j+1:]
                m = info(x+u, y+v)
                le(m-info(u, v), charge)
                le(info(x, y+v, u), charge)
                tested += 1
        for j in range(3):
            x, y = (7+j,), tuple(t for t in (7, 8, 9) if t != 7+j)
            u, v = (j,), tuple(t for t in (0, 1, 2, 3) if t != j)
            m = info(x+u, y+v)
            le(m-info(u, v), budget)
            le(info(x, y+v, u), budget)
            le(info(u, y+v, x), budget+info(u, v)-info(x, y))
        le(info((1, 2), (3,), (0,)), budget+info((0, 1, 2), (3,), (7,)))
        caps += 1
    return {"layer_splits": tested, "two_level_cap_estimates": caps}


def product_checks(rng):
    count = 0
    for n in (2, 3):
        z = tuple((1+3*j, 2+3*j, 3+3*j) for j in range(n))
        s = (0,)
        la, aa, bb = tuple(zip(*z))
        joint = tuple(q for t in z for q in t)
        for trial in range(30):
            base = rng.exponential(size=(2,)*(1+3*n))
            if trial % 3 == 0:
                base = rng.exponential(size=(2,)+(1,)*(3*n))
                for j in range(n):
                    k = rng.exponential(size=(2, 2, 2, 2))
                    base = base*k.reshape((2,)+(1,)*(3*j)+(2,)*3+(1,)*(3*(n-j-1)))
            base /= base.sum()
            info = law(base)

            def tc(blocks):
                return sum(info(row, sum(blocks[:j], ()), s) for j, row in enumerate(blocks))

            t = tc(z)
            t0 = tc(tuple((x,) for x in la))
            le(t0, t)
            if trial % 3 == 0:
                close(t, 0.)
            # A global stochastic encoder, then the enlarged local encoders.
            k = rng.exponential(size=base.shape+(3,))
            g = law(base[..., None]*k/k.sum(axis=-1, keepdims=True))
            v = (base.ndim,)
            c = g(v, joint, s+la)
            for cols in (aa, bb, aa+bb):
                total = 0.
                for j, (l, a, b) in enumerate(z):
                    vi = v+la[:j]+la[j+1:]+aa[:j]+bb[:j]
                    total += g(vi, tuple(x for x in (a, b) if x in cols), (l,)+s)
                if len(cols) == n:
                    le(g(v, cols, s+la), total)
                else:
                    close(total, c+t-t0)
            # Independent random encoders conditional on each local triple and S.
            p = base
            for j in range(n):
                k = rng.exponential(size=(2,)*5)
                k /= k.sum(axis=-1, keepdims=True)
                p = p[..., None]*k.reshape((2,)+(1,)*(3*j)+(2,)*3+
                                             (1,)*(3*(n-j-1)+j)+(2,))
            g = law(p)
            vs = tuple(range(base.ndim, p.ndim))
            for cols in (aa, bb, aa+bb):
                local = sum(g((vs[j],), tuple(x for x in (a, b) if x in cols), (l,)+s)
                            for j, (l, a, b) in enumerate(z))
                global_info = g(vs, cols, s+la)
                if len(cols) == n:
                    le(local, global_info+t)
                else:
                    le(global_info, local)
            count += 1
    return count


def tail_checks():
    count = 0
    for k in (2, 4, 8, 16, 32, 64, 128, 256):
        for mix in (.01, .25, .9):
            eps = 2.**(-k)
            # Rows represent possible earlier observations, including a zero tag.
            conditional = np.array([[1.-eps, eps, 0.], [0., 1.-eps, eps]])
            weights = np.array([1-mix, mix])
            q = weights @ conditional
            log_ratio = np.log(np.where(conditional > 0, conditional, 1.)/q)
            true = weights[:, None]*conditional
            tv = float((weights @ np.abs(conditional-q)).sum()/2)
            second = float((true*log_ratio**2).sum())
            le(float(true[log_ratio >= 1].sum()), 2*tv)
            le(float((true*log_ratio).sum()), 2*tv+math.sqrt(2*tv*second))
            count += 1
    return count


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    rng = np.random.default_rng(1203026)
    result = {
        "scope": "Finite algebra and probability checks only. No Wilson contraction inferred.",
        **time_checks(rng),
        "pinned_free_modes": gaussian_checks(),
        **history_checks(rng),
        "product_bounds_both_directions": product_checks(rng),
        "rare_tag_checks": tail_checks(),
    }
    record = json.dumps(result, indent=2, sort_keys=True)+"\n"
    if args.write:
        OUT.write_text(record)
        assert OUT.read_text() == record
    print(record, end="")


if __name__ == "__main__":
    main()
