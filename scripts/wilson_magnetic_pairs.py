"""Magnetic columns of degree two. Check the insertion estimates and every weighted row."""

from pathlib import Path
from tempfile import TemporaryDirectory
from collections import Counter
from math import factorial
import argparse, json, subprocess

from flint import ctx, arb
import wilson_two_slice_square as z
from wilson_square_products import a, down
import wilson_magnetic_rows as previous

ROOT = Path(__file__).resolve().parents[1]
RECORD = ROOT / "data" / "wilson_magnetic_pairs.json"
CXX = ROOT / "scripts" / "wilson_magnetic_contacts.cpp"
F = [3810, 2433, 2036, 1881, 1817]
D = [5800, 1650, 1056, 929, 898]
SCALE = 10**10
Q = [100, 195, 441, 1462]


def constants():
    b = z.B
    u = z.char(1)
    aa = 2 * u
    r = 2 * aa * u**4
    B = b + 2 * r
    R, P, N, err = previous.local(r)
    assert u**4 < a(".003581")
    assert a(".0119") * B**2 * (3 + 6 * R) < a(".0486")
    U = z.char(1, 3 * B)
    assert U < a(".577")

    # Exact character coefficients of the three insertions.
    def v(i):
        return (i + 1) * z.char(i) if i >= 0 else arb(0)

    def v1(i):
        return v(i - 1) + v(i + 1)

    def v2(i):
        return v1(i + 1) + (v1(i - 1) if i else 0)

    def f(i):
        return (1 - aa * r / 2) * v1(i) - aa * v(i) + r / 2 * v2(i)

    def h(i):
        return v2(i) - 2 * aa * v1(i) + aa * aa * v(i)

    def rest(i):
        return v(i) + r * v1(i) + (r / 2) ** 2 * v2(i)

    # For all tails use the sum of absolute dimension-weighted character
    # coefficients. At most two shifts can move labels >=11 past 12.
    j = 11
    more = 2 * (j + 1) ** 2 * (b / 2) ** j / factorial(j + 1)
    assert (arb(j + 2) / (j + 1)) ** 2 * (b / 2) / (j + 2) < a(".5")
    assert (2 + aa) ** 2 < 7 and (1 + r) ** 2 < 7 and (1 + r) * (2 + aa) < 7
    tail = 7 * more

    def val(g, k, relative):
        offset = 0 if relative else 1
        return tail + sum(
            (i + 1) * abs(g(i)) * (z.char(i, 3 * B) / (U if relative else arb(1))) ** k
            for i in range(1 - offset, 13)
        )

    normF = val(f, 0, False)
    normD = val(h, 0, False)
    normR = val(rest, 0, False)
    assert normF * 1000 < F[0] and normD * 1000 < D[0]
    assert abs(f(0)) + normF * err(12) < a(".002")
    fp = []
    dp = []
    for k in range(1, 5):
        x = val(f, k, True)
        y = val(h, k, False) + err(3 * k) * normD
        assert x * 1000 < F[k] and y * 1000 < D[k]
        fp.append(z.up(x))
        dp.append(z.up(y))
    # For one deletion apply even with other deletions. A missing
    # interaction removes the corresponding staple from the magnetic field.
    low = rest(0) - val(rest, 4, True) * a(".0486") - normR * err(12)
    assert low > a(".94") and rest(0) > 1
    return dict(
        norm=[z.up(x) for x in (normF, normD, normR)],
        F=fp,
        D=dp,
        restore_low=down(low),
        tail=z.up(tail),
    )


def charge(n, code):
    q = [code // 5**i % 5 for i in range(n)]
    t = 1 / a(".94") ** (n - 2)
    for k in range(4 - n):
        t *= arb(D[q.pop(0)]) / 1000

    def cost(count):
        items = q[:]
        for _ in range(count):
            items.remove(4)
        # Expand means as a polynomial with positive coefficients in
        # the number of selected sides. Each monomial uses distinct links.
        p = [arb(1)]
        for k in items:
            if not k:
                p = [v * F[0] / 1000 for v in p]
                continue
            old = p
            p = [arb(0)] * (len(old) + k)
            for i, v in enumerate(old):
                p[i] += v / 500
                p[i + k] += v * F[k] / 1000

        def moment(j):
            return a(".0486") ** (arb(j) / 4) if j <= 4 else a(".0486") * a(".577") ** (j - 4)

        def mult(j):
            if count == 0:
                return moment(j)
            if count == 1:
                return moment(2 * j).sqrt()
            return a(".577") ** j

        return a(".005913") ** (arb(count) / 2) * sum(mult(i) * x for i, x in enumerate(p))

    return z.up(t * min(cost(j) for j in range(1 + min(2, q.count(4)))))


def compute_rows():
    with TemporaryDirectory() as tmp:
        exe = Path(tmp) / "contacts"
        subprocess.run(
            ["c++", "-std=c++17", "-O3", "-Wall", "-Wextra", "-Werror", str(CXX), "-o", str(exe)],
            check=True,
        )
        out = subprocess.check_output([str(exe)], text=True)
    lines = []
    for line in out.splitlines():
        b, r, g, n, iso, c, num = map(int, line.split())
        assert 1 <= b < 648 and 0 <= r < 4 and 0 <= g < 4 and 2 <= n <= 4 and 0 <= iso <= 4
        assert 0 <= c < 5**n and num > 0
        lines.append((b, r, g, n, iso, c, num))
    return lines


def run(bits, lines):
    ctx.prec = bits
    z.B = arb(102) / 100
    z.Fields.coeffs.cache_clear()
    const = constants()
    values = {(n, c): charge(n, c) for n, c in sorted({(x[3], x[5]) for x in lines})}
    rows = [[0] * 4 for _ in range(648)]
    tally = [Counter() for _ in rows]
    kind = {}
    for b, r, g, n, i, c, num in lines:
        assert kind.setdefault(b, r) == r
        rows[b][g] += num * values[n, c]
        tally[b][n] += num
        tally[b][10 + g] += num
    freq = [585, 28, 24, 10]
    for b in range(1, 648):
        assert tally[b][2] == 1 and tally[b][3] == 2 * 646 and tally[b][4] == 646 * 645 // 2
        assert all(tally[b][10 + g] == 324 * freq[g] for g in range(4))
    assert Counter(kind.values()) == Counter(dict(enumerate(freq)))
    top = []
    scores = []
    for r in range(4):
        raw = [max(rows[b][g] for b in range(1, 648) if kind[b] == r) for g in range(4)]
        top.append([z.up(x * z.char(1) ** 8 / SCALE) for x in raw])
        scores.append((sum(x * q for x, q in zip(top[-1], Q)) + Q[r] - 1) // Q[r])
    assert max(scores) < 96000000
    return dict(
        constants=const,
        table=top,
        weights=Q,
        rows=scores,
        counts=len(lines),
        cases=len(values),
        prices={str(k): v for k, v in values.items()},
    )


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--write", action="store_true")
    args = p.parse_args()
    lines = compute_rows()
    result = run(160, lines)
    assert result == run(256, lines)
    data = json.dumps(result, indent=2, sort_keys=True) + "\n"
    if args.write:
        RECORD.write_text(data)
    assert data == RECORD.read_text()
    print(data, end="")


if __name__ == "__main__":
    main()
