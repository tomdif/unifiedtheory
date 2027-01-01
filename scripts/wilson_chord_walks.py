"""Certified return sums for simple cycles. C++17 and python-flint are required."""

import argparse
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from pathlib import Path
import json
import os
import subprocess
from tempfile import TemporaryDirectory
from flint import arb
from wilson_eigenvalue_budget import record
from wilson_loop_orbits import up
import wilson_marked_faces as marks
import wilson_six_pairs as pairs

if not __debug__:
    raise RuntimeError("Use assertions.")
CPP = Path(__file__).with_suffix(".cpp")
DATA = CPP.resolve().parents[1] / "data/wilson_chord_walks.json"


def execute():
    with TemporaryDirectory() as d:
        exe = str(Path(d) / "chords")
        flags = [
            "-O3",
            "-std=c++17",
            "-Wall",
            "-Wextra",
            "-Werror",
            "-fsanitize=undefined",
            "-fno-sanitize-recover=all",
        ]
        subprocess.run([os.environ.get("CXX", "c++"), *flags, str(CPP), "-o", exe], check=True)
        return subprocess.check_output([exe, "18", "216"], text=True)


def parse(geo):
    census = {}
    ret = {}
    for line in geo.splitlines():
        tag, *v = line.split()
        *k, m = map(int, v)
        if tag == "C":
            n, f, j, *d = k
            assert 6 <= n <= 18 and n % 2 == 0 and 0 <= f <= n // 6
            assert len(d) == 5 and sum(d) == n and sum(i * x for i, x in enumerate(d)) % 2 == 0
            assert 0 <= j <= n // 2 and 216 * m % (2 * n) == 0
            assert tuple(k) not in census
            census[tuple(k)] = 216 * m // (2 * n)
        else:
            assert tag == "R" and tuple(k) not in ret
            ret[tuple(k)] = m
    assert set(ret) == {(L, b, n) for L in [6, 12] for b in [0, 2] for n in range(6, 217, 2)}
    return census, ret


def evaluate(bits, geo):
    pairs.setup(bits)
    hist, ret = geo
    rows = record("link_dilation")["rows"]
    coeff = rows["30"]
    A = arb(129457) / 10**6
    B = arb(121614) / 10**6
    F = arb(1122) / 1000
    U = arb(1154) / 1000
    # Check using integers, with a shared multiplier in both angular terms.
    for i, (a, b) in enumerate(coeff["simple_e9"]):
        assert a**2 * 1000**i < 129457000**2 * 1122**i
        assert b**2 * 1000**i < 121614000**2 * 1122**i
    assert coeff["majorant_e6"][2] ** 2 * 1000**7 < 10**12 * 1122**5 * 1154**2
    assert (2**39) * 5 * 1154 * 1122 < 2**64
    q = Fraction(129457, 10**6)
    f = Fraction(1122, 1000)
    z = Fraction(1154, 1000)
    assert q * f**6 * z**3 < Fraction(1, 2)
    assert 5 * q * f**5 * z < 2

    @lru_cache(None)
    def price(j, D):
        return min(up(pairs.cost(((D,), j, 0), n), 10**36) for n in pairs.ROWS)

    nums = Counter()
    charges = Counter()
    for key, count in hist.items():
        n, j, t, *d = key
        nums[n, j] += count
        charges[n, j] += count * price(t, tuple(d))
    for n, e in zip(
        range(6, 20, 2), [4860, 51192, 767232, 13199328, 244551312, 4701755808, 91842519600]
    ):
        assert sum(nums[n, j] for j in range(4)) == e, (n, sum(nums[n, j] for j in range(4)))
    weights = {k: up(v * marks.rho / 10**36, 10**12) for k, v in charges.items()}
    rates = {}
    for n in range(6, 217, 2):
        for L in (6, 12):
            t = (ret[L, 0, n] + 4 * F * ret[L, 2, n]) / 2**39
            val = marks.rho * 648 / n * A**2 * (1 + 3 * (B / A) ** n) * t
            total = up(val, 10**12)
            if n <= 18:
                assert total >= sum(weights.get((n, j), 0) for j in range(4 if L == 6 else 1))
            rates[L, n] = total
    early = sum(weights[k] for k in weights if k[0] >= 10 and not k[1])
    wind = sum(weights[k] for k in weights if k[0] <= 10 and k[1])
    middle = sum(weights[k] for k in weights if k[0] >= 12 and k[1])
    tail = {L: sum(rates[L, n] for n in range(20, 217, 2)) for L in (6, 12)}
    assert early < 7249000000 and wind < 3045000000 and middle < 1250000000
    assert tail[12] < 365000000 and tail[6] < 916000000
    p, q, r, t, m = map(arb, (".011025", ".000507", ".02348", ".04410", ".16888"))
    x = arb(".003045") / 3
    y = arb(".001250") + arb(".000916") + arb(".000144")
    assert 2 * (x + y) + arb(".000454") + arb(".017") / arb("1.67219") < m
    cost = p * arb(".191773") + q * arb(".043084") + (m - q) * arb(".009815")
    cost += (
        r * arb(".04667") + (m - r) * arb(".005960") + t * arb(".012044") + (m - t) * arb(".002065")
    )
    cost += m * (arb(".00146") + arb(".003352") + arb(".007614")) + 3 * x * x + 2 * x * y + y * y
    left = (arb(".01030") - cost) * arb("1.67219") / m - arb(".000876")
    assert left > arb(".01544")
    return dict(
        early_e12=early,
        wind_e12=wind,
        middle_e12=middle,
        counts={str(k): v for k, v in nums.items()},
        weights_e12={str(k): v for k, v in weights.items()},
        tail_e12={str(k): v for k, v in tail.items()},
        rates_e12={str(k): v for k, v in rates.items()},
        remaining_e10=-up(-left, 10**10),
    )


def replay(geo):
    data = parse(geo)
    v = evaluate(160, data)
    assert evaluate(256, data) == v
    return v


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("--write", action="store_true")
    opt = p.parse_args()
    result = replay(execute())
    if opt.write:
        DATA.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    assert result == json.loads(DATA.read_text())
    print("160/256 agree", result["tail_e12"], result["remaining_e10"])
