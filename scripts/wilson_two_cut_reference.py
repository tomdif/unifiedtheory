"""Checks of WILSON_TWO_CUT_REFERENCE. The period checks allow arbitrary stride."""

from fractions import Fraction as Q
from pathlib import Path
import argparse
import json
from flint import arb, ctx
from wilson_swarm_bridge import inverse, plain, change, round_ratio, lower

if not __debug__:
    raise RuntimeError("Run without -O")
OUT = Path(__file__).resolve().parents[1] / "data/wilson_two_cut_reference.json"


def history(seed, terminal, stop):
    # On a torus with fine stride n, the units here are n.
    prefix = (8, 9, 11, 13, 14, 16, 18, 19)
    cost = (arb(seed) / 10**8).log1p()

    def start(k):
        z = inverse(arb(6) / 4, arb(k) / 4 * cost)
        return plain(4, 6, z, [k, k])

    old = {m: (4, start(m)) for m in (7, 8)}
    old[6] = (4, inverse(arb(6) / 4, arb(6) / 4 * cost))
    t, s, z = 5, 8, (old[8][1] * 5 / 4).lower()
    direct = arb(1)
    deferred = None
    least = arb(1)
    while t < terminal:
        k = prefix[t - 4] if t - 4 < len(prefix) else max(s + 1, round_ratio(165 * (t + 1)))
        if t + 1 == terminal:
            k = 2 * terminal
        assert t + 1 <= s < k
        if 200 <= t + 1 < terminal:
            direct = min(direct, (plain(t, s, z, [2 * (t + 1)] * 3) / t).lower())
        if 6 <= t < stop:
            target = z
            for sides in ((s, s), (k, s), (k, k)):
                target = change(t, s, k, target, sides, old)
        else:
            target = plain(t, s, z, [k] * 3)
        if deferred is not None:
            # One step after a partial clip, at least one side is frozen.
            delta = (plain(t, s, deferred, [k, k]) - target).lower()
            assert delta > 0
            least = min(least, delta)
        deferred = None
        if 6 <= t < stop:
            # A side already frozen also saves the step without delay.
            delta = (plain(t, s, z, [k, k]) - target).lower()
            assert delta > 0
            least = min(least, delta)
            # For a new partial clip take three plain steps at the
            # full lengths. This costs more than every intermediate length.
            deferred = (plain(t, s, z, [k] * 3) * (t + 1) / t).lower()
        if s < stop:
            for m in range(s + 1, k + 1):
                old[m] = t, target if m == k else plain(t, s, z, [m] * 3)
        t, s, z = t + 1, k, (target * (t + 1) / t).lower()
    assert s == 2 * t and t >= 120 and deferred is None
    rate = (z / t - arb("3.003") / (t - 1)).lower()
    assert t * rate > 15 and z > 15 and least > 0
    return [seed, terminal, stop, lower(least), lower(direct), lower(rate)]


def binary_example():
    # Both terminal outputs agree with the reference, even when the
    # discarded binary pair still contains order-one mutual information.
    def compare(a, b):
        z = 2 * (a * a + b * b)
        s2 = Q((a + b) ** 2, z)
        q = [Q(v * v, z) for v in (a, b, b, a)]
        w = [Q(z, 2 * (a + b) * v) for v in (a, b, b, a)]
        assert sum(q) == sum(x * y for x, y in zip(q, w)) == 1
        assert sum(x * (y - 1) ** 2 for x, y in zip(q, w)) == 1 / s2 - 1
        return s2

    target = compare(11, 10)
    missing = compare(3, 1)
    joint = target * missing
    assert 1 / target < Q(10102, 10000) and 1 / joint > Q(10103, 10000)
    # The lift by the uniform product on the missing pair has affinity
    # sqrt(missing) on every fiber, saturating the first line of (5).
    assert missing == Q(4, 5) and joint == Q(882, 1105)
    return [str(1 / z - 1) for z in (target, joint)]


def verify(prec):
    ctx.prec = prec
    a = history(1020000, 1000, 78)
    b = history(1030000, 1700, 120)
    assert min(a[-2:]) > 2670000 and min(b[-2:]) > 1020000
    eps = arb(10103) / 10102
    assert eps.log() > arb(989) / 10**7
    assert Q(102, 10000) < Q(101, 1000) ** 2
    assert Q(10102, 10103) < (1 - Q(494, 10**7)) ** 2
    # Oscillation criterion for a change of Wilson coefficient.
    S = 6 * 4 * 6**3
    x = S * Q(187, 10**9)
    assert x * Q(101, 1000) + x * x / 2 < Q(989, 10**7)
    return dict(
        clocks_e8=[a, b],
        binary_u=binary_example(),
        room_e12=int((eps.log() * 10**12).lower().floor().unique_fmpz()),
        oscillation=str(x * Q(101, 1000) + x * x / 2),
    )


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    a = verify(160)
    assert a == verify(256)
    body = json.dumps(a, indent=2) + "\n"
    if args.write:
        OUT.write_text(body)
    assert OUT.read_text() == body
    print(body, end="")


if __name__ == "__main__":
    main()
