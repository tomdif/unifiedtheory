"""Six-cube propagation with the terminal side required by the infinite induction."""

from pathlib import Path
import json
import argparse
from wilson_swarm_bridge import A, ctx, lower, plain, inverse, change, round_ratio

RECORD = Path(__file__).resolve().parents[1] / "data/wilson_six_clock.json"


def trace(units, ratio=165, off=10000, terminal=1000, stop=78, prefix=(8, 9, 11, 13, 14, 16, 18, 19)):
    seed = A(units) / 10**8

    def start(k):
        z1 = inverse(A(6) / 4, A(k) / 4 * seed.log1p())
        return plain(4, 6, z1, [k, k])

    first = prefix[0]
    history = {m: (4, start(m)) for m in range(7, first + 1)}
    # At s=t=6 the old clock is 4, and the initial order 6/4 is bounded directly.
    history[6] = (4, inverse(A(6) / 4, A(6) / 4 * seed.log1p()))
    t, s, z = 5, first, (history[first][1] * 5 / 4).lower()
    direct = A(1)
    while t < terminal:
        k = (
            prefix[t - 4]
            if t - 4 < len(prefix)
            else min(max(s + 1, round_ratio(ratio * (t + 1))), t + 1 + off)
        )
        if t + 1 == terminal:
            k = 2 * terminal
        if 200 <= t + 1 < terminal:
            direct = min(direct, (plain(t, s, z, [2 * (t + 1)] * 3) / t).lower())
        assert t + 1 <= s < k
        if 6 <= t < stop:
            current = z
            for sides in ((s, s), (k, s), (k, k)):
                current = change(t, s, k, current, sides, history)
            assert plain(t, s, z, [k, k]) > current
            if k > s + 1:
                for i in range(3):
                    sides = [k] * 3
                    sides[i] -= 1
                    assert plain(t, s, z, sides) > current
        else:
            current = plain(t, s, z, [k] * 3)
        if s < stop:
            for m in range(s + 1, k + 1):
                history[m] = (t, current if m == k else plain(t, s, z, [m] * 3))
        t, s, z = t + 1, k, (current * (t + 1) / t).lower()
    assert s == 2 * t and t >= 120
    reserve = A(3003) / 1000
    rate = (z / t - reserve / (t - 1)).lower()
    assert t * rate > 15 and z > 15 and t >= 120
    return dict(
        seed_e8=units,
        terminal=t,
        side=s,
        stop=stop,
        ratio=ratio,
        offset=off,
        prefix=list(prefix),
        z_e8=lower(z),
        rate_e8=lower(rate),
        direct_e8=lower(direct),
    )


def run(prec):
    ctx.prec = prec
    r = [trace(1020000), trace(1030000, terminal=1700, stop=120)]
    for q, g in zip(r, [2670000, 1020000]):
        assert min(q["direct_e8"], q["rate_e8"]) > g
    assert 1014889**2 < 103 * 10**10
    return r


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--write", action="store_true")
    a = ap.parse_args()
    results = run(160)
    assert results == run(256)
    data = json.dumps(results, indent=2, sort_keys=True) + "\n"
    if a.write:
        RECORD.write_text(data)
    assert data == RECORD.read_text()
    print(data, end="")


if __name__ == "__main__":
    main()
