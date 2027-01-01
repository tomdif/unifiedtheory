"""Exponential moment, degree bounds and the weighted trace test on the six-cube."""

from pathlib import Path
from math import factorial
from argparse import ArgumentParser
import json

from flint import ctx, arb
import wilson_two_slice_square as z
from wilson_square_products import a, down

DATA = Path(__file__).resolve().parents[1] / "data" / "wilson_magnetic_degrees.json"


def exp_bound(theta, n):
    b = z.B
    u = z.char(1)
    w = u**4
    aa = 2 * u
    kap = 2 * aa * w
    B = b + 2 * kap
    c = 1 + 2 * w * aa**2 + (w * aa) ** 2 * (1 + 3 * z.char(2))
    top = w * (2 + aa) ** 2 / (1 - kap) ** 2
    last = (theta * top).expm1() / top

    def d(i):
        return (i + 1) * z.char(i) if i >= 0 else arb(0)

    def d1(i):
        return d(i + 1) + d(i - 1)

    def h(i):
        return d1(i + 1) + (d1(i - 1) if i else arb(0)) - 2 * aa * d1(i) + aa * aa * d(i)

    # For i>=2, d(i-2)>=2*aa*d(i-1) and d(i)>=2*aa*d(i+1).
    assert 2 * aa < 1 and b / 2 < 1 and h(0) > 0 and h(1) > 0
    j = 11
    tail = 2 * (j + 1) ** 2 * (b / 2) ** j / factorial(j + 1) * (2 + aa) ** 2
    coeff = [((i + 1) * abs(h(i)), z.char(i, 3 * B)) for i in range(1, 13)]
    total = arb(0)
    for i in range(n):
        lo = last * i / n
        hi = last * (i + 1) / n
        eps = (3 * ((hi * top).log1p() + kap**2 / (1 - kap)) / 2).sinh()
        num = h(0) + tail + sum(d * min(1, x + eps) ** 4 for d, x in coeff)
        total += num / (c + lo * w * h(0))
    return top, last, total * 648 * w * last / n


def read(name):
    return json.loads((DATA.parent / ("wilson_" + name + ".json")).read_text())


def run(bits):
    ctx.prec = bits
    z.B = arb(102) / 100
    theta = 9
    n = 512
    top, last, M = exp_bound(theta, n)
    R = a("3.08")
    pair = read("magnetic_pairs")
    assert max(pair["rows"]) <= 96000000
    previous = read("magnetic_rows")
    co = previous["coherence"]
    loss = arb(co["edge"] + co["dup"]) / 10**10
    assert loss < a(".02204")
    assert co["feedback"] <= 338860000
    q = a(".31858")
    fac = q / (1 - loss) ** 2
    sq = read("square_operator")
    box = read("square_products")["boxes"]["6"]
    g = arb(box["denom_low"]) / 10**10
    D = arb(box["vacuum_low"]) / 10**10
    d = arb(sq["wtd"]) / 10**10 / g
    assert d < a(".093702") and g * D > a("1.67219")
    d = a(".093702")
    K = 15
    cap = [arb(0), q * a(".033886"), fac * a(".0096")]
    beta = [a(".0096")]
    for k in range(3, K):
        denom = theta - (k - 1) / R
        assert denom > 0
        L = (k - 2) * R ** (k - 1) * (M - theta * R - 1).exp() / denom
        b = (2 * a(".0096") * R ** (k - 2) + L) / factorial(k)
        cap.append(fac * b)
        beta.append(b)
    ints = [z.up(x) for x in cap]
    cap = [arb(i) / 10**10 for i in ints]
    x = arb(0)
    v = arb(0)
    eta = a(".0114")
    endpoints = []
    for j in range(1, K):
        x += cap[j]
        v += j * cap[j]
        assert x * x < eta * v
        endpoints.append(z.up(x * x / v))
    assert v < d
    C = x + (d - v) / K
    assert C * C < eta * d
    rem = a(".07558")
    assert eta * K < 2 * rem + C and C + rem < a(".1014889")
    dr = read("dressed_rectangles")
    rr = read("rectangle_paths")["combined_e10"]
    simple = arb(rr["rectangles"]) / 10**10 + arb(box["wind_upper"]) / 10**10 / g / D
    dressed = arb(dr["rect"] + dr["wind"]) / 10**10
    assert simple < a(".009337") and dressed < a(".019336")
    assert (rem - a(".009337")) * a("1.67219") > a(".11076")
    assert (rem - a(".019336")) * a("1.67219") > a(".09404")
    return dict(
        theta=theta,
        n=n,
        K=K,
        top=z.up(top),
        end=z.up(last),
        log_mgf=z.up(M),
        magnetic=[z.up(x) for x in beta],
        caps=ints[1:],
        endpoints=endpoints,
        x=z.up(x),
        v=z.up(v),
        C=z.up(C),
        margin=down(a(".1014889") - C - rem),
        simple_low=down((rem - simple) * D * g),
        dressed_low=down((rem - dressed) * D * g),
    )


def main():
    p = ArgumentParser()
    p.add_argument("--write", action="store_true")
    args = p.parse_args()
    result = run(160)
    assert result == run(256)
    data = json.dumps(result, indent=2, sort_keys=True) + "\n"
    if args.write:
        DATA.write_text(data)
    assert DATA.read_text() == data
    print(data, end="")


if __name__ == "__main__":
    main()
