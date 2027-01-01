"""Regression checks for WILSON_PIN_TRANSMISSION.

Use explicit four-component quaternion products on a two-cell torus, including
all eliminated links in the path words. Independently enumerate a finite
Bayesian exchange calculation in integers. Neither check estimates b_*.
"""

import os

for key in ("OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[key] = "1"

from fractions import Fraction
from itertools import product, permutations, combinations
from math import prod
from pathlib import Path
import json

import numpy as np

TARGET = Path(__file__).resolve().parents[1] / "data" / "wilson_pin_transmission.json"
E = np.eye(4)
one = E[0]
star = np.array([1.0, -1.0, -1.0, -1.0])
dim = (4, 2, 2, 2)
sites = list(product(*(range(d) for d in dim)))
anchors = [s for s in sites if not any(x % 2 for x in s)]
axes = range(4)


def mul(x, y):
    a, b, c, d = np.moveaxis(x, -1, 0)
    p, q, r, s = np.moveaxis(y, -1, 0)
    return np.stack(
        [
            a * p - b * q - c * r - d * s,
            a * q + b * p + c * s - d * r,
            a * r - b * s + c * p + d * q,
            a * s + b * r - c * q + d * p,
        ],
        axis=-1,
    )


def norm(x):
    return np.linalg.norm(x, axis=-1, keepdims=True)


def exp(x):
    a = norm(x)
    return np.concatenate((np.cos(a), np.sinc(a / np.pi) * x), axis=-1)


def step(x, i, sign=1):
    return tuple((a + sign * (j == i)) % dim[j] for j, a in enumerate(x))


def root(x):
    return tuple(s - s % 2 for s in x)


def words(method):
    for s in sites:
        for i, j in combinations(axes, 2):
            yield s, None, [(1.0, ((i, 1), (j, 1), (i, -1), (j, -1)))]
    for s, i in product(anchors, axes):
        ls = []
        for width, w in enumerate(
            {"straight": [1.0], "ape2": [0.4, 0.1], "sym19": [5 / 17, 1 / 34, 3 / 136]}[method]
        ):
            for order in permutations([j for j in axes if j != i], width):
                for signs in product((-1, 1), repeat=width):
                    branch = tuple(zip(order, signs))
                    ls.append(
                        (w, branch + ((i, 1), (i, 1)) + tuple((j, -d) for j, d in reversed(branch)))
                    )
        assert abs(sum(w for w, _ in ls) - 1) < 1.0e-14
        yield s, i, ls


class Grid:
    def __init__(self, method, alpha):
        # In each cell choose the parent by removing the HIGHEST odd bit.
        self.tree = set()
        for x in sites:
            if root(x) != x:
                i = max(j for j in axes if x[j] % 2)
                self.tree.add((step(x, i, -1), i))
        self.links = [(x, i) for x, i in product(sites, axes) if (x, i) not in self.tree]
        self.at = {e: j for j, e in enumerate(self.links)}
        assert len(self.links) == 98
        self.ends = []
        self.terms = []
        self.w = []
        self.c = []
        self.gauge = []
        self.groups = []
        for k, (s, i, ls) in enumerate(words(method)):
            self.gauge.append(sites.index(s))
            self.c.append(1.0 if i is None else alpha)
            self.ends.append((s, i))
            for w, path in ls:
                t = s
                word = []
                for j, d in path:
                    if d < 0:
                        t = step(t, j, -1)
                    word.append(((t, j), d))
                    if d > 0:
                        t = step(t, j, 1)
                assert t == (s if i is None else step(s, i, 2))
                self.w.append(w)
                self.groups.append(k)
                self.terms.append(word)
        self.c = np.array(self.c)
        self.gauge = np.array(self.gauge)
        self.groups = np.array(self.groups)
        self.w = np.array(self.w)
        self.ones = np.tile(one, (len(self.terms), 1))
        self.maxlen = max(map(len, self.terms))
        self.flat = {}
        for j in range(self.maxlen):
            self.flat[j] = [(k, p[j][0], p[j][1]) for k, p in enumerate(self.terms) if j < len(p)]

    def refs(self, pins):
        r = np.array([one if x[i] % 2 == 0 else pins[root(x), i] for x, i in self.links])
        target = np.array([one if i is None else pins[s, i] for s, i in self.ends])
        return r, target

    def values(self, red, full=None, grad=False):
        # Assemble before tree elimination if full is supplied.
        links = full if full is not None else {e: red[i] for e, i in self.at.items()}
        factors = []
        prefix = [self.ones.copy()]
        for j in range(self.maxlen):
            a = self.ones.copy()
            for k, e, d in self.flat[j]:
                v = links.get(e, one)
                a[k] = v if d > 0 else v * star
            factors.append(a)
            prefix.append(mul(prefix[-1], a))
        value = np.zeros((len(self.c), 4))
        np.add.at(value, self.groups, prefix[-1] * self.w[:, None])
        if not grad:
            return value
        # Forward edge derivative e_a U. Reversed derivative -U^{-1} e_a.
        suffix = self.ones.copy()
        jac = np.zeros((len(self.c), 4, len(red), 3))
        for j in reversed(range(self.maxlen)):
            normal = mul(mul(prefix[j][:, None], E[1:]), mul(factors[j], suffix)[:, None])
            reverse = -mul(mul(prefix[j + 1][:, None], E[1:]), suffix[:, None])
            for k, e, d in self.flat[j]:
                if e in self.at:
                    m = normal[k] if d > 0 else reverse[k]
                    jac[self.groups[k], :, self.at[e], :] += self.w[k] * m.T
            suffix = mul(factors[j], suffix)
        return value, jac.reshape(len(self.c), 4, -1)

    def prices(self, red, target):
        x = self.values(red)
        # Use squared chords to avoid subtracting nearly equal real parts.
        y = x / norm(x)
        return self.c * np.sum((y - target) ** 2, axis=1) / 2

    def verify_gauge(self, red, frames):
        links = {}
        for x, i in product(sites, axes):
            e = (x, i)
            links[e] = mul(
                mul(star * frames[sites.index(x)], one if e in self.tree else red[self.at[e]]),
                frames[sites.index(step(x, i))],
            )
        raw = self.values(None, full=links)
        f = frames[self.gauge]
        errors = np.abs(mul(mul(f, raw), f * star) - self.values(red))
        assert errors.max() < 1.0e-13
        return errors.max()


def sphere_check(method):
    rng = np.random.default_rng(3526)
    grid = Grid(method, 4.0)
    frames = exp(rng.normal(size=(len(sites), 3)))
    for a in anchors:
        frames[sites.index(a)] = one
    u, z = rng.normal(size=(2, len(grid.links), 3))
    rotations = {a: exp(rng.normal(size=3)) for a in anchors}
    perturb = {(a, i): rng.normal(size=3) for a, i in product(anchors, axes)}

    def at(b):
        pins = {
            (a, i): mul(
                mul(rotations[a], exp(perturb[a, i] / np.sqrt(b))), rotations[step(a, i, 2)] * star
            )
            for a, i in product(anchors, axes)
        }
        return grid.refs(pins)

    ref, t = at(32.0)
    val, jac = grid.values(ref, grad=True)
    gauge = grid.verify_gauge(mul(exp(z), ref), frames)
    h = 1.0e-6
    fd = (grid.values(mul(exp(z * h), ref)) - grid.values(mul(exp(-z * h), ref))) / (2 * h)
    derr = np.max(np.abs(jac @ z.ravel() - fd))
    assert derr < 3.0e-9
    r, t = at(1.0e35)
    val, jac = grid.values(r, grad=True)
    assert np.max(np.abs(val - t)) < 1.0e-14
    dof = u.size
    I = np.eye(dof)
    # Add two projections to check the exceptional terms in the identity.
    P = np.diag(np.r_[np.ones(6), np.zeros(dof - 6)])

    def gram(jac):
        a = (jac * np.sqrt(grid.c[:, None, None])).reshape(-1, dof)
        return a.T @ a

    low, high = np.linalg.eigvalsh(gram(jac))[[0, -1]]
    assert low > 0
    errors = []
    identities = []
    for ell in (6, 9, 12, 15):
        b = 4.0**ell
        r, t = at(b)
        _, jac = grid.values(r, grad=True)
        H = gram(jac) + P
        ev, B = np.linalg.eigh(H)
        assert ev[0] > 0
        cap = 1.02 * ev[-1]
        q = 1.0 - ev / cap

        def trunc(k):
            y = np.ones_like(q)
            a = y.copy()
            for j in range(1, k + 1):
                a = a * q * (2 * j - 1) / (2 * j)
                y += a
            return y / np.sqrt(cap)

        s = trunc(30)
        assert np.max(np.abs(s * s * ev - 1)) > np.max(np.abs(trunc(60) ** 2 * ev - 1))
        S = (B * s) @ B.T
        J = S @ H @ S - I
        x = (S @ u.ravel()).reshape(u.shape)
        assert np.max(np.abs(np.linalg.solve(S, x.ravel()) - u.ravel())) < 1.0e-12
        sign, logdet = np.linalg.slogdet(S)
        assert sign == 1 and abs(logdet - np.log(s).sum()) < 1.0e-10
        center = grid.prices(mul(exp(z / np.sqrt(2 * b)), r), t)

        def full(y):
            v = (z + y) / np.sqrt(2 * b)
            return grid.prices(mul(exp(v), r), t), 2 * np.log(np.sinc(norm(v) / np.pi)).sum()

        plus, hp = full(x)
        minus, hm = full(-x)
        delta = b * (plus + minus - 2 * center)
        square = grid.c * np.sum((jac @ x.ravel()) ** 2, axis=1) / 2
        residual = square - delta
        errors.append(float(np.max(np.abs(residual))))
        original = logdet + hp + hm - delta.sum()
        split = (
            logdet
            + hp
            + hm
            + residual.sum()
            + (x.ravel() @ P @ x.ravel() - u.ravel() @ J @ u.ravel() - u.ravel() @ u.ravel()) / 2
        )
        identities.append(float(abs(original - split)))
        assert identities[-1] < 1.0e-10
    ratios = [x / y for x, y in zip(errors, errors[1:])]
    assert 7.9 < ratios[-1] < 8.1
    return dict(
        flat_spectral_range=[low, high],
        max_gauge_error=gauge,
        max_differential_error=derr,
        max_log_density_error=max(identities),
        max_local_taylor_errors=errors,
        successive_ratios=ratios,
    )


def exchange():
    # Five Ising spins. Conditional on each adjacent pair a record t has
    # probability (7+t*(2*a+b+a*b))/14. Spin edge weights are 5+a*b.
    edge = list(range(4))
    spins = list(product((-1, 1), repeat=5))
    masks = list(product((False, True), repeat=4))

    def f(a, b, t):
        return (5 + a * b) * (7 + t * (2 * a + b + a * b))

    tv = Fraction(0)
    fail = Fraction(0)
    total = 0
    cells = 0
    for c in product((-1, 1), repeat=4):
        single = {x: prod(f(x[i], x[i + 1], c[i]) for i in edge) for x in spins}
        z = sum(single.values())
        total += z
        counts = {
            (a, b): sum(v for x, v in single.items() if (x[0], x[-1]) == (a, b))
            for a, b in product((-1, 1), repeat=2)
        }
        # Marginal endpoint product in integer units of z^2.
        target = {
            (a, b): sum(counts[a, d] for d in (-1, 1)) * sum(counts[e, b] for e in (-1, 1))
            for a, b in counts
        }
        dist = sum(abs(z * counts[key] - target[key]) for key in counts)
        tv += Fraction(dist, 2 * z)
        mass = 0
        bad = 0
        observed = dict.fromkeys(counts, 0)
        table = {}
        for x, y in product(spins, repeat=2):
            cuts = []
            for i in edge:
                a, b = x[i : i + 2]
                d, e = y[i : i + 2]
                whole = f(a, b, c[i]) * f(d, e, c[i])
                # The bad event a=d=1 is unchanged by every sign flip.
                base = 0 if a == d == 1 else min(whole, f(d, b, c[i]) * f(a, e, c[i]))
                cuts.append((base, whole - base))
            table[x, y] = cuts

        def weight(x, y, m):
            return prod(pair[act] for pair, act in zip(table[x, y], m))

        for (x, y), cuts in table.items():
            subtotal = 0
            for m in masks:
                w = weight(x, y, m)
                if not w:
                    continue
                subtotal += w
                cells += 1
                if all(m):
                    bad += w
                    xx, yy = x, y
                else:
                    # The active component attached to the right endpoint.
                    cut = max(i + 1 for i in edge if not m[i])
                    xx, yy = x[:cut] + y[cut:], y[:cut] + x[cut:]
                    assert xx[0] == x[0] and yy[-1] == x[-1]
                    assert weight(xx, yy, m) == w
                observed[xx[0], yy[-1]] += w
            assert subtotal == single[x] * single[y]
            mass += subtotal
        assert mass == z * z and observed == target and dist <= 2 * bad
        fail += Fraction(bad, z)
    assert total == 2 * 10**4 * 14**4
    assert 0 < tv < fail < total
    return dict(
        positive_states=cells,
        checked_masks=len(spins) ** 2 * len(masks) ** 2,
        mean_variation=str(tv / total),
        mean_connection=str(fail / total),
        decimal=[float(tv / total), float(fail / total)],
    )


def run():
    out = {
        "warning": "Finite regression checks only. No uniform onset is computed.",
        "toy_exact": exchange(),
        "two_cell": {
            "b": [4**i for i in (6, 9, 12, 15)],
            "kernels": {name: sphere_check(name) for name in ("ape2", "sym19", "straight")},
        },
    }
    record = json.dumps(out, indent=2) + "\n"
    TARGET.write_text(record)
    print(record, end="")


if __name__ == "__main__":
    run()
