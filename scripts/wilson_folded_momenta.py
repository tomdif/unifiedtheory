"""Symbolic edge-word and length checks for WILSON_FOLDED_MOMENTA.md."""

from argparse import ArgumentParser
from collections import Counter
from itertools import combinations, product
import json
from pathlib import Path

if not __debug__:
    raise RuntimeError("Checks need Python assertions")

OUT = Path(__file__).resolve().parents[1] / "data" / "wilson_folded_momenta.json"


def canonical(word):
    # A trace of an SU(2) word is invariant under cycling and reversal with inverses.
    inv = tuple(-v for v in reversed(word))
    return min(w[j:] + w[:j] for w in (word, inv) for j in range(4))


def verify_fold(t, h, u, v, du, dv):
    """Compare every oriented plaquette up to the two exact trace symmetries.

    Bits 1,2,4 encode the reflected seam and the two transverse seams.
    Integer coefficients count half plaquettes. No group quadrature is used.
    """
    assert h >= 2 and t >= 2
    ny = 2 * h

    def label(point, k):
        x, y, a, b = point
        assert 0 <= x < t and 0 <= y < ny and 0 <= a < u and 0 <= b < v
        return 1 + k + 4 * (b + v * (a + u * (y + ny * x)))

    def step(p, k, folded):
        x, y, a, b = p
        if k == 0:
            if x % t == t - 1:
                return (
                    (x + 1) % (2 * t if folded else t),
                    y if folded else (-y) % ny,
                    (a + du) % u,
                    (b + dv) % v,
                )
            return (x + 1, y, a, b)
        if k == 1:
            assert not folded or y < h
            return (x, (y + 1) % ny, a, b)
        if k == 2:
            return (x, y, (a + 1) % u, b)
        return (x, y, a, (b + 1) % v)

    def edge(p, k, folded):
        x, y, a, b = p
        if not folded or x < t:
            return label(p, k), 0
        old_y = (-y - int(k == 1)) % ny
        sign = int(k == 0 and x == 2 * t - 1 and y == 0)
        return (-1 if k == 1 else 1) * label((x - t, old_y, a, b), k), sign

    def square(p, i, j, folded):
        q = step(p, i, folded)
        r = step(p, j, folded)
        reverse_j = not folded and i == 0 and p[0] == t - 1 and j == 1
        if reverse_j:
            q1 = (q[0], (q[1] - 1) % ny, q[2], q[3])
            assert step(q1, j, folded) == q and step(r, i, folded) == q1
        else:
            q1 = q
            assert step(r, i, folded) == step(q, j, folded)
        e0, b0 = edge(p, i, folded)
        e1, b1 = edge(q1, j, folded)
        e2, b2 = edge(r, i, folded)
        e3, b3 = edge(p, j, folded)
        mask = b0 ^ b1 ^ b2 ^ b3
        if i == 0 and p[0] % t == t - 1:
            if j == 1 and not folded and p[1] == ny - 1:
                mask ^= 1
            if j == 2 and p[2] == u - 1:
                mask ^= 2
            if j == 3 and p[3] == v - 1:
                mask ^= 4
        return (canonical((e0, -e1 if reverse_j else e1, -e2, -e3)), mask)

    def tally(folded):
        terms = Counter()
        choices = Counter()
        for p in product(
            range(2 * t if folded else t), range(h + 1 if folded else ny), range(u), range(v)
        ):
            boundary = folded and p[1] in (0, h)
            for k in range(4):
                if not (folded and k == 1 and p[1] == h):
                    weight = 1 if boundary and k != 1 else 2
                    choices[abs(edge(p, k, folded)[0])] += weight
            for i, j in combinations(range(4), 2):
                if folded and p[1] == h and 1 in (i, j):
                    continue
                key = square(p, i, j, folded)
                terms[key] += 1 if boundary and 1 not in (i, j) else 2
        assert sum(terms.values()) == 2 * 6 * t * ny * u * v
        assert len(choices) == 4 * t * ny * u * v and set(choices.values()) == {2}
        return terms

    original = tally(False)
    folded = tally(True)
    assert original == folded, (original - folded, folded - original)
    return 6 * t * ny * u * v


def check_chain(q):
    # Lengths themselves can have more than 10^100 bits. Keep their binary logs.
    assert q >= 16
    Q = 2**q
    start = 40 * q
    n = start
    steps = 0
    while n < Q**11:
        nxt = 8 * ((3 * n + 15) // 16)
        assert 3 * n <= 2 * nxt < 3 * n + 16
        t = 7 * n // 8
        # P<=Q^4, log2(S)=n. Budget the two terms of D(s,t/2) separately.
        assert 4 * q + nxt - 1 - t <= q + t - 8
        assert 4 * q + 2 + n.bit_length() <= q + t - 8
        assert 4 * q + t - n <= -q
        assert 12 * t <= 7 * nxt and 7 * nxt // 8 >= t + 2
        steps += 1
        n = nxt
    assert n < 2 * Q**11
    assert (13 * n) // 60 > 12
    # At the short end D(S0,t0) <= 2^(9q+4), while log count grows like n.
    assert n // 20 > (1 << (9 * q + 4))
    assert 2 ** (4 * q) * (1 + n + q) <= 2 ** (15 * q + 2)
    # Q B >= 10^60 P R.
    assert q + n > 200 + 4 * q + 15 * q + 2
    return dict(log2_Q=q, step_count=steps, log2_short_side=start, log2_long_side=str(n))


def main():
    p = ArgumentParser()
    p.add_argument("--write", action="store_true")
    args = p.parse_args()
    count = 0
    size = 0
    for t, h, u, v in [(2, 2, 3, 3), (3, 2, 4, 3), (3, 3, 5, 3), (4, 3, 4, 5)]:
        for a, b in product(range(u), range(v)):
            count += 1
            size += verify_fold(t, h, u, v, a, b)
    answer = dict(
        geometries=count,
        original_plaquettes=size,
        seam_choices_per_geometry=8,
        chain_checks=[check_chain(q) for q in (16, 32, 64, 128, 256, 512)],
    )
    text = json.dumps(answer, indent=2, sort_keys=True) + "\n"
    if args.write:
        OUT.write_text(text)
    elif OUT.exists():
        assert OUT.read_text() == text
    print(count, size, [e["step_count"] for e in answer["chain_checks"]])


if __name__ == "__main__":
    main()
