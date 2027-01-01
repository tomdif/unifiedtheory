"""Finite tests of the three-slice bound and the scalar Gaussian threshold."""
import argparse
from collections import Counter
from functools import lru_cache
from itertools import product
import json
from math import cosh, log
from pathlib import Path

import numpy as np

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

OUT = Path(__file__).resolve().parents[1]/"data/wilson_three_slice_entropy.json"
TOL = 2.e-10


def near(x, y):
    assert np.allclose(x, y, atol=TOL, rtol=TOL), (x, y)


def rounded(x):
    return round(float(x), 9)


def law(joint, words):
    # Interpret each row as a full configuration. The columns encode a
    # possibly randomized earlier message, denoted by index -1.
    def indices(s):
        return frozenset(s) if not isinstance(s, int) else frozenset([s])

    @lru_cache(None)
    def entropy(s):
        coords = sorted(s-{-1})
        code = words[:, coords]@2**np.arange(len(coords))
        table = np.zeros((2**len(coords), joint.shape[1]))
        np.add.at(table, code.astype(int), joint)
        masses = table.ravel() if -1 in s else table.sum(axis=1)
        positive = masses[masses > 0]
        return -float(positive@np.log(positive))

    def information(x, y, z=()):
        a, b, c = indices(x), indices(y), indices(z)
        return entropy(a | c)+entropy(b | c)-entropy(c)-entropy(a | b | c)
    return information


def parameters(n, rho, bias, words):
    kernel = np.array([[1+rho+bias, 1-rho], [1-rho, 1+rho-bias]])/2
    spectrum = np.linalg.eigvalsh(kernel)
    assert spectrum[0] > 0 and kernel.min() > 0
    kernel = kernel/spectrum[-1]
    z = np.trace(np.linalg.matrix_power(kernel, n))
    p = kernel[words, np.roll(words, -1, axis=1)].prod(axis=1)/z
    near(p.sum(), 1)
    total = n*log(np.trace(kernel))-log(z)
    return p, total


def bridge_test(p, words):
    # Sufficient L^2 -> L^6 bound for the standardized first binary variable.
    triple = np.zeros((2, 2, 2))
    np.add.at(triple, tuple(words[:, i] for i in range(3)), p)
    value = 0.
    for pair in triple:
        pair = pair/pair.sum()
        m = pair[1].sum()
        prediction = pair[1]/pair.sum(axis=0)
        value = max(value, float(np.max(np.abs(prediction-m))/np.sqrt(m*(1-m))))
    return value


def periodic(n, rho, bias, counts):
    words = np.array(list(product((0, 1), repeat=n)))
    p, cost = parameters(n, rho, bias, words)
    codes = 2**np.arange(n//2)
    even_code, odd_code = words[:, ::2]@codes, words[:, 1::2]@codes
    cross = np.zeros((2**(n//2),)*2)
    cross[even_code, odd_code] = p
    forward = cross/cross.sum(axis=1)[:, None]
    reverse = cross.T/cross.sum(axis=0)[:, None]
    even = set(range(0, n, 2))
    odd = set(range(1, n, 2))
    info = law(p[:, None], words)
    boundary = info(0, odd)
    near(boundary, info(0, range(1, n)))
    assert boundary*n/2 <= cost+TOL
    near(info(odd, even), info(even, odd))
    assert info(odd, even) <= cost+TOL
    contraction = bridge_test(p, words)
    # The universal upper bound applies when the sharper sufficient test fails.
    ell, k = 1/3, 5/3
    err = 0 if contraction <= 1/3 else (1-ell)*info(1, 2, 0)
    if not err:
        counts["zero_defect_rings"] += 1
    gap = 1-2*ell
    q = 1-gap/k
    initial = info(even, odd)
    previous = initial
    predictions = []
    for j in range(1, 6):
        # Relative to the current input parity, integrate past draws backwards.
        prior = np.linalg.matrix_power(forward@reverse, j//2)
        if j % 2:
            prior = prior@forward
        joint = p[:, None]*prior[even_code]
        cmi = law(joint, words)
        x, y = cmi(-1, even), cmi(-1, odd)
        near(x, previous)
        near(cmi(-1, range(n)), x)
        previous = y
        assert cmi(-1, 0) <= boundary+TOL
        a = [0.]
        loss, total = [0.], [0.]
        for i in range(1, n):
            aux = set(range(i-1)) | {-1}
            a.append(cmi(aux, i, i-1))
        for i in range(1, n-1):
            aux = set(range(i-1)) | {-1}
            d = cmi(aux, {i, i+1}, i-1)
            r = cmi(aux, i, {i-1, i+1})
            bypass = cmi(i-1, i+1, i)
            near(d+bypass, a[i]+a[i+1])
            near(r, cmi(-1, i, set(range(i)) | {i+1}))
            if i % 2:
                near(r, 0.)
            else:
                assert r <= cmi(-1, i, set(range(i)) | odd)+TOL
            defect = a[i]-ell*d-k*r
            assert defect <= err+TOL
            loss.append(r)
            total.append(defect-ell*bypass)
            counts["triple_identities"] += 1
        assert a[-1] <= boundary+TOL
        assert x <= cmi(-1, 0)+sum(a)+TOL
        assert sum(loss) <= x-y+TOL
        # Check the unrelaxed cancellation with the actual signed scores.
        near(gap*sum(a[1:-1]), ell*(a[-1]-a[1])+k*sum(loss)+sum(total))
        assert gap*x <= k*(x-y)+2*boundary+(n-2)*err+TOL
        assert y <= q**j*initial+(2*boundary+(n-2)*err)/gap+TOL
        predictions.append(rounded(y))
        counts["half_steps"] += 1
    counts["rings"] += 1
    return dict(length=n, rho=rho, bias=bias, bridge_size=rounded(contraction),
                defect_upper=rounded(err), boundary=rounded(boundary),
                first_information=rounded(initial), later_information=predictions)


def gaussian(counts):
    out = []
    for n, t in product((4, 10, 32, 96), (.15, .6, .94, .999)):
        eye = np.eye(n)
        shift = np.roll(eye, 1, axis=1)
        precision = (1+t*t)*eye-t*(shift+shift.T)
        cov = np.linalg.inv(precision[1:, 1:])[:2, :2]
        w = cov[0, 1]**2/(cov[0, 0]*cov[1, 1])
        s = t*t/(1+t*t)
        near(w, s*(1-t**(2*(n-2)))/(1-t**(2*(n-1))))
        assert w <= s+TOL
        ke = .5/(1-2*s)
        lo = (s+.5)/2
        ko = lo*(1-lo)/(lo-s)
        for l, k in ((lo, ko), (.5, ke)):
            c = np.array([[1, np.sqrt(w)], [np.sqrt(w), 1.]])
            mat = (l+k)*np.linalg.inv(c)-np.diag([1., k])
            assert np.linalg.eigvalsh(mat)[0] >= -TOL
            near(l*(l+k-1), k*s)
            counts["positive_forms"] += 1
        q = 1-(.5-s)/ke
        near(q, 4*s*(1-s))
        near(q, 1/cosh(-log(t))**2)
        out.append(dict(length=n, one_step=t, conditional_square=rounded(w),
                        sharp_half_step=rounded(q), energy=rounded(-log(t))))
        counts["pinned_chains"] += 1
    return out


def replacement_checks(counts):
    # Joint law of L,A,B,R,S,T. The last three are deliberately imperfect
    # observations. V is drawn using only the first triple.
    rng = np.random.default_rng(4771)
    words = np.array(list(product((0, 1), repeat=6)))
    for _ in range(24):
        mass = rng.exponential(size=len(words))
        mass /= mass.sum()
        channel = rng.exponential(size=(8, 3))
        channel /= channel.sum(axis=1)[:, None]
        info = law(mass[:, None]*channel[words[:, :3]@np.array([1, 2, 4])], words)
        for ell, k in ((.5, .6), (1/3, 5/3), (.44, 8.)):
            def score(v, a, b, l):
                return (info(v, a, l)+k*info(v, b, l)-(k+ell)*info(v, a | b, l))
            raw = score({-1}, {1}, {2}, {0})
            fixed = score({-1}, {1}, {2}, {0, 3})
            witness = {-1, 0}
            enlarged = score(witness, {1, 4}, {2, 5}, {3})
            final = score(witness, {4}, {5}, {3})
            price = (1+k)*info(3, {1, 2}, 0)
            center = (k+ell)*info(0, {1, 2, 4, 5}, 3)
            a = info(1, {2, 5}, {3, 4})
            b = k*info(2, 4, {3, 5})
            assert raw <= fixed+price+TOL
            assert fixed <= enlarged+center+TOL
            assert enlarged <= final+a+b+TOL
            assert raw <= final+price+center+a+b+TOL
            counts["replacement_inequalities"] += 1


def strip_checks(counts):
    for n, rho in product((10, 12, 14), (.1, .65, .94)):
        words = np.array(list(product((0, 1), repeat=n)))
        p, _ = parameters(n, rho, .08, words)
        info = law(p[:, None], words)
        kernel = np.array([[1+rho+.08, 1-rho], [1-rho, 1+rho-.08]])/2
        f = {}
        for i in range(1, n+1):
            k = np.linalg.matrix_power(kernel, i)
            f[i] = float(p@np.log(k[words[:, 0], words[:, i % n]]))
        for i in range(2, n):
            assert f[i-1]+f[i+1]+TOL >= 2*f[i]
        for h in range(3, n//2):
            outside = set(range(h, n-h+1))
            base = info(0, outside)
            for r in range(1, h//2+1):
                left = set(range(n-r, n))
                right = set(range(1, r+1))
                new = info({0} | left | right, outside)
                near(new-base, 2*(f[h-r]-f[h])+f[n]-f[n-2*r])
                assert new-base <= 2*(f[h-r]-f[h]+f[n]-f[n-r])+TOL
                counts["strip_increments"] += 1


def main():
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("--write", action="store_true")
    options = args.parse_args()
    counts = Counter()
    replacement_checks(counts)
    strip_checks(counts)
    examples = [periodic(n, rho, bias, counts) for n, rho, bias in
                product((4, 6, 8, 10), (.1, .2, .65, .94), (0., .08))]
    assert 0 < counts["zero_defect_rings"] < len(examples)
    result = {"scope": "Finite binary rings and free Gaussian chains only.",
              "counts": counts, "rings": examples, "gaussian": gaussian(counts)}
    record = json.dumps(result, indent=2, sort_keys=True)+"\n"
    if options.write:
        OUT.write_text(record)
    assert OUT.read_text() == record
    print(record, end="")


if __name__ == "__main__":
    main()
