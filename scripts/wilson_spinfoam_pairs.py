#!/usr/bin/env python3
"""Pair continuation test for closed SU(2) plaquette supports.

See WILSON_SPINFOAM_PAIRS.md and WILSON_WAVE26C_AUDIT.md. Uses Route C's
coefficient functions and integer DAG but builds independent local rows.
No files in the swarm directory are written. Run with python3 -B.
"""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import subprocess
import sys

from flint import arb, ctx

if not __debug__:
    raise RuntimeError("Assertions required")
ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT / "mass_gap_swarm_20261221" / "route_c_crossover"
sys.dont_write_bytecode = True
sys.path.insert(0, str(SRC))
import verify_wave26_spinfoam_0642_and_1axis as c26

ctx.prec = 192
C = SRC / "dag_qkraft_int128.c"
DEN = 1 << 50
A, B = (1, 0, 0, 1, 0), (2, 0, 0, 0, 0)
F = (2, 0, 0, 0, 1)
D100 = (-10, -2, 1, 16, 38, 61)


def up(x, den=DEN):
    z = x * den
    n = int(z.upper().ceil().unique_fmpz())
    assert z >= 0 and z <= arb(n) and n <= (1 << 62)
    return n


def down(x, den=10**12):
    z = x * den
    n = int(z.lower().floor().unique_fmpz())
    assert z >= arb(n)
    return n


def bound(xs):
    return arb(max(up(x) for x in xs)) / DEN


def audit():
    # Cube facets identified by their vertex sets in Q4.
    def cube(axes):
        vertices = [x for x in product(range(2), repeat=4)
                    if all(i in axes or v == 0 for i, v in enumerate(x))]
        return {tuple(v for v in vertices if v[i] == j)
                for i in axes for j in range(2)}

    faces = cube([0, 1, 2]) ^ cube([0, 1, 3])
    edges = Counter((x, y) for f in faces for x in f for y in f
                    if x < y and sum(i != j for i, j in zip(x, y)) == 1)
    component = {next(iter(faces))}
    for _ in range(len(faces)):
        component |= {p for p in faces if any(len(set(p) & set(q)) >= 2
                                              for q in component)}
    spans = [sum(x[i] != y[i] for x, y in edges) for i in range(4)]
    assert len(component) == len(faces) == 10
    assert len(edges) == 20 and set(edges.values()) == {2}
    assert spans == [6, 6, 4, 4]
    info = {"faces": len(faces), "edges": len(edges), "by_axis": spans}
    raw = json.loads((SRC / "wave26_spinfoam_0642_and_1axis_result.json").read_text())
    rows = raw["block2_spinfoam_tilted_fp_certificates"]
    bounds = {}
    for sect in rows.values():
        if not isinstance(sect, list):
            continue
        for d in sect:
            if "N_F_int128" not in d:
                continue
            mu = arb(d["N_F_int128"]) / DEN
            L = Fraction(d["witnesses"]["lambda"])
            lam = arb(L.numerator) / L.denominator
            rate = 8 * (lam / (1 + mu)).log()
            assert mu < lam - 1 and rate > 0
            bounds[d["label"]] = {"N_F": d["N_F_int128"], "lambda": str(L),
                                  "F_upper_e12": up(mu, 10**12),
                                  "rate_lower_e12": down(rate),
                                  "rate_upper_e12": up(rate, 10**12)}
    assert len(bounds) == 14
    assert bounds["HK_0.649"]["rate_upper_e12"] < 2273000000
    return {"geometry": info, "wave26_integers": bounds}


def states():
    for u in range(1, 7):
        for f in range(7 - u):
            for h in range(u + 1):
                for p in ([0, 1] if h else [u % 2]):
                    for flat in ([0, 1] if u == 2 and not h else [0]):
                        yield u, f, h, p, flat


class Rows:
    def __init__(self, kind, milli, a, z, ell, lam):
        b, self.a, self.z, self.ell, self.lam = (
            arb(x) / 1000 for x in (milli, a, z, ell, lam))
        assert 1 < lam / arb(1000) and lam < ell
        fn = {"HK": c26.arb_hk_weights_cb, "W": c26.arb_wilson_weights_cb}[kind]
        c1, cE, cO, self.cube = fn(b, arb(1) / 100)
        self.w = [arb(1), c1, cE, cO]
        self.g = {(2, 1): arb(1), (2, 0): arb(2)**(arb(1)/6),
                  (4, 0): 2*(arb(73)/324)**(arb(1)/6),
                  (6, 0): arb(2)**(arb(3)/2)*(arb(581761)/746496)**(arb(1)/8)}
        self.hi = {(d, h): (arb(D100[d-1]+h-1)/50).exp()
                   for d in range(2, 7) for h in range(1, d+1)}
        self.terms = {s: list(self.actions(s)) for s in states()}
        self.raw = {s: sum((v for code, v in t), arb(0)) for s, t in self.terms.items()}
        self.R = {s: v*self.ell for s, v in self.raw.items()}

    def actions(self, state):
        u, f, h, odd, flat = state
        # If u=1 and h=0 the first four available slots are bends,
        # or as many as fit. For fewer than five this gives an upper bound.
        for code in product(range(4), repeat=6-u-f):
            i, j, l = (code.count(r) for r in (1, 2, 3))
            d, h2 = u+i+j+l, h+j+l
            if d < 2 or (odd+i+l) % 2:
                continue
            if d == 2 and h2:
                if not h or (u == 1 and code.count(2+odd) != 1):
                    continue
            if h2:
                factor = self.hi[d, h2]
            elif d == 2 and u == 1:
                factor = self.g[2, int(code.index(1) == 4)]
            else:
                factor = self.g[d, flat if d == 2 else 0]
            v = factor * self.a**(3*i-u+h) * self.z**(3*(j+l)-h)
            yield code, v * self.w[1]**i * self.w[2]**j * self.w[3]**l

    def pair(self, s, t):
        # The first pop fixes one slot on the other edge. Max over all
        # orientations of that slot. A high mark has known parity.
        u, _, _, p, _ = t
        costs = [self.R[u, 1, 0, p, 0],
                 bound([self.R[B], self.R[F]]) if t == A else self.R[3, 0, 0, 1, 0],
                 self.R[u+1, 0, 1, p, 0], self.R[u+1, 0, 1, 1-p, 0]]
        return bound(sum(v * self.ell * costs[code[j]] for code, v in self.terms[s])
                     for j in range(6-s[0]))

    def verify(self, verbose=False):
        R = self.R
        low = bound(v for q, v in R.items() if q not in (A, B))
        af = bound(v for (u, f, h, _, _), v in R.items() if u == 1 and f and not h)
        ah = bound(v for (u, _, h, _, _), v in R.items() if u == h == 1)
        aa = self.pair(A, A)
        ab = min(self.pair(A, B), self.pair(B, A))
        bb = self.pair(B, B)

        def isolated(s):
            pair = max(af, aa if s == A else ab)
            total = arb(0)
            for code, weight in self.terms[s]:
                if 2 in code or 3 in code:
                    c = ah
                elif 1 in code[:4]:
                    c = pair
                else:
                    c = arb(1)
                total += weight * self.ell * c
            return total

        tests = dict(low=low, Af=af, Ah=ah, AA=aa, AB=ab, BB=bb,
                     isolated_A=isolated(A), isolated_B=isolated(B))
        if verbose:
            for q, v in sorted(R.items(), key=lambda item: -up(item[1]))[:12]:
                print(q, v.str(12))
            print({k: up(v, 10**9) for k, v in tests.items()})
        assert all(up(v) < DEN for v in tests.values()), tests
        return {k: up(v, 10**12) for k, v in dict(A=R[A], B=R[B], **tests).items()}

    def stdin(self, depth, keep, link_cap=1):
        def line(xs):
            return " ".join(str(up(v)) for v in xs)
        beta = self.lam / self.ell
        assert 0 < link_cap <= 1
        queue_ceiling = up(beta * link_cap)
        assert 1 <= depth <= 14 and 10 <= keep <= 1000000
        ls = [f"0 {depth} {keep} {DEN//10**10} 0",
              line(self.w[1:] + [self.cube*self.lam**12, self.lam]),
              line(self.g[x] for x in [(2, 1), (2, 0), (4, 0), (6, 0)])]
        ls += [line(self.hi[d, h] for h in range(1, d+1)) for d in range(2, 7)]
        ls += [line(v**i for i in range(-10, 22)) for v in (self.a, self.z)]
        ls += [line(beta**n for n in range(21)), str(len(self.raw))]
        costs = {s: up(v*self.lam) for s, v in self.raw.items()}
        for s in self.raw:
            u, f, h, p, r = s
            future = max(v for (i, j, k, m, t), v in costs.items()
                         if i >= u and j >= f and h <= k <= h+i-u
                         and (i > u or (k, m, t) == (h, p, r)))
            ls.append(" ".join(map(str, (*s, min(queue_ceiling, future)))))
        return "\n".join(ls) + "\n"


JOBS = [
    ("HK", 665, 1242, 1255, 1028, 1027, 13, 160000),
    ("W",  380, 1266, 1256, 1023, 1022, 13, 160000),
]


def certify(binary, job, cls=Rows):
    rows = cls(*job[:6])
    local = rows.verify()
    raw = rows.stdin(*job[6:])
    result = {"parameters_milli": list(job[:6]), "depth": job[6], "keep": job[7],
              "rows_upper_e12": local, "stdin_sha256": sha256(raw.encode()).hexdigest()}
    if binary is None:
        return result
    out = json.loads(subprocess.run([binary], input=raw, text=True,
                                    stdout=subprocess.PIPE, check=True).stdout)
    assert out["mode"] == 0 and out["scale_bits"] == 50 and out["last_D"] == job[6]
    assert 1 <= out["best_D"] <= job[6]
    assert out["N_F"] == (out["N_act"] + out["N_cl"] + out["N_pru"]
                          + up(rows.cube*rows.lam**12))
    mu = arb(out["N_F"]) / DEN
    assert mu < rows.lam - 1, (job, out, mu)
    rate = 8*(rows.lam / (1+mu)).log()
    assert down(rate) > 0
    result.update(dag=out, F_upper_e12=up(mu, 10**12), rate_lower_e12=down(rate))
    return result


def compile_c(binary):
    subprocess.run(["cc", "-std=c11", "-O3", "-Wall", "-Wextra", "-Werror",
                    "-fno-fast-math", str(C), "-o", str(binary)], check=True)


def main():
    ap = ArgumentParser()
    ap.add_argument("--local", action="store_true", help="Check local rows only")
    ap.add_argument("--write", action="store_true", help="Save the complete result")
    args = ap.parse_args()
    assert not (args.write and args.local)
    result = {"audit": audit(), "precision_bits": ctx.prec, "cases": [],
              "C_sha256": sha256(C.read_bytes()).hexdigest(),
              "python_sha256": sha256(Path(c26.__file__).read_bytes()).hexdigest()}
    with TemporaryDirectory() as td:
        binary = None
        if not args.local:
            binary = Path(td) / "dag"
            compile_c(binary)
        for job in JOBS:
            r = certify(binary, job)
            print(job, r.get("rate_lower_e12"), file=sys.stderr, flush=True)
            result["cases"].append(r)
    text = json.dumps(result, indent=2, sort_keys=True) + "\n"
    if args.write:
        (ROOT / "data" / "wilson_spinfoam_pairs.json").write_text(text)
    print(text, end="")


if __name__ == "__main__":
    main()
