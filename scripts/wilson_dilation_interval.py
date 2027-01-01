"""Dilation and detour comparisons in WILSON_DILATION_INTERVAL.md."""

from fractions import Fraction as Q
import argparse
import json
from pathlib import Path

from flint import arb as A
import wilson_link_dilation as dilation
import wilson_loop_orbits as orbits

if not __debug__:
    raise RuntimeError("Use python without -O")
OUT = Path(__file__).resolve().parents[1] / "data/wilson_dilation_interval.json"


def rational():
    slopes = []
    for d in range(5):
        a = Q(21 * d, 40)
        p = [Q(1), a / 8, a * a / 192, a**3 / 9216]
        slope = sum(2 * j * y for j, y in enumerate(p))
        assert slope < Q(5, 8)
        slopes.append(str(slope))
    B = Q(51, 50)
    assert B**2 / 6 < 1
    # j>=2, (j+4)/(j-1) decreases from 6.
    assert 6 * B**2 / Q("3.6") < 3 - Q(".28")
    assert 4 * Q(".239") * Q(".90") > Q(".86")
    assert 2 * Q(".4") * 2 * B < (3 - Q(".28")) * Q(".86")
    assert 4 * Q(".90") - Q(".0053") > 3
    assert 4 * Q(".90") - 2 * Q(".0053") - Q(".56") > 3
    assert 4 * (Q(".90") - Q(".84")) > Q(".2") + Q(".0053")
    assert 6 * (Q(".90") - Q(".84")) > 32 * Q(".0053")
    assert Q(".9") - 4 * Q(".0053") > Q(".84")
    assert 6 * (Q(".90") - Q(".70")) > Q("1.12") + 4 * Q(".0053")
    return slopes


def up12(y):
    return int((y * 10**12 + A("1e-24")).upper().ceil().unique_fmpz())


def check(bits):
    orbits.setup(bits)
    b = orbits.b
    delta = orbits.beta
    u = orbits.u
    assert dilation.c(1, delta) > 4 * u**5
    r0 = b - 2 * delta
    assert r0 < A(1) and b - dilation.e > A(1)
    var = r0**2 * (1 - dilation.c(1, A("4.35")) ** 2)
    assert var > A(".525")
    pressure = (
        ((A(".0119") * (3 * A("1.5") + A("1.16") + 3 * dilation.e) ** 2).sqrt().sqrt())
        + 3 * dilation.L
    ) ** 4
    assert pressure < A(".4")
    nset = [n for n, *_ in dilation.ENVELOPES]
    assert nset == [20, 25, 30, 35, 40, 45, 50, 60]
    rows = []
    for mode, start in [("two", b), ("orbit", b + delta), ("detour", b + 2 * delta)]:
        floor = start if mode != "orbit" else b - delta
        for n in [15] + nset if mode == "two" else nset:
            ell = 1 + A(n) / 1000
            dilation.b = start
            try:
                pairs = [dilation.face(ell, i, n) for i in range(1, 5)]
            finally:
                dilation.b = b
            v = [start] + [x for x, y in pairs]
            assert all(x < y for x, y in zip(v, v[1:]))
            assert all(y >= 0 for x, y in pairs)
            assert mode != "orbit" or start > floor
            assert v[4] < A("1.5" if mode == "two" else "1.45")
            if mode == "two":
                assert v[2] < A("1.16")
                assert 4 * max(v[4], b + dilation.e) + v[2] < 8 and 6 * v[2] < 8
            else:
                assert 3 * v[4] < 6 and 4 * v[4] < 8
            rows.append([mode, n, *[up12(z) for z in v[1:]]])
    return dict(
        variance_floor_e12=int((var * 10**12).floor().unique_fmpz()),
        first_moment_ceiling_e12=up12(pressure),
        dilated_e12=rows,
    )


def replay(bits):
    # Optional full endpoint pressure replay, independent of the interval multipliers.
    orbits.setup(bits)
    carried = []
    for n in [15] + [n for n, *_ in dilation.ENVELOPES]:
        ell = 1 + A(n) / 1000
        q, table = dilation.costs(ell, n)
        assert len(q) == 5 and all(y > 0 for y in q)
        if n != 15:
            base = json.loads(dilation.RECORD.read_text())["rows"][str(n)]
            assert table == base["face_e9"]
        carried.append([n, *[up12(y) for y in q]])
    for mode, s in [("orbit", orbits.b + orbits.beta), ("detour", orbits.b + 2 * orbits.beta)]:
        for n, *_ in dilation.ENVELOPES:
            ell = 1 + A(n) / 1000
            dilation.b = s
            try:
                pairs = [dilation.face(ell, i, n) for i in range(1, 5)]
            finally:
                dilation.b = orbits.b
            prev = s
            total = A(0)
            row = [mode, n]
            for end, constant in pairs:
                step = (end - prev) / 32
                for i in range(1, 33):
                    top = prev + i * step
                    if mode == "orbit":
                        top = dilation.vmax(orbits.b + 2 * orbits.beta, top)
                    p = orbits.sp_pressure(top)
                    total += step * p
                row.append(up12(total + constant))
                prev = end
            carried.append(row)
    return carried


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--pressure", action="store_true")
    args = parser.parse_args()
    record = dict(history_slopes=rational(), rows=check(160))
    assert record["rows"] == check(256)
    blob = json.dumps(record, indent=2) + "\n"
    if args.write:
        OUT.write_text(blob)
    assert OUT.read_text() == blob
    print(
        "Verified",
        len(record["rows"]["dilated_e12"]),
        "dilation rows at 160 and 256 bits",
        flush=True,
    )
    if args.pressure:
        first = replay(160)
        assert first == replay(256)
        print("Pressure agreement on", len(first), "rows")


if __name__ == "__main__":
    main()
