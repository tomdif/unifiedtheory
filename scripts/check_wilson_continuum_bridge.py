"""Check finite identities and recorded dependencies of WILSON_CONTINUUM_BRIDGE.md."""
import argparse
from fractions import Fraction as F
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[1]
REV = "55ba9fc36293b3f4d52c6b1f813169a0be76ee98"
UPSTREAM = """ConcreteSU2.lean WilsonBridge.lean YM/Next/FOUNDATIONS/SU2.lean
YM/Gauge/MatrixGroup.lean YM/Gauge/Colors.lean YM/Lattice/Scale.lean
YM/Wilson/Law.lean YM/RG/History.lean YM/Source/Construction.lean
YM/Extraction/LatticeFamily.lean YM/Extraction/Limits.lean YM/Extraction/Orders.lean
YM/Euclid/Words.lean YM/Euclid/Test.lean YM/Space/Configurations.lean
YM/Spec/Closed.lean YM/Hilbert/Kolmogorov.lean YM/OS/Schwinger.lean
YM/OS/Dynamics.lean YM/Phase/Mixture.lean YM/Fields/Spectrum.lean
YM/Next/BOUNDARY/Core.lean YM/EveryPhase/Pack.lean YM/EveryPhase/Projection.lean""".split()


def check_sources(upstream):
    record = json.loads((ROOT / "data/yang_mills_external_excitation_verification.json").read_text())
    assert record["status"] == "passed" and record["upstream_revision"] == REV
    assert not record["mass_gap_proved"]
    files = {}
    for name in ("EnergyWindow", "HeatGap", "Excitation", "Constructed", "Adapter"):
        path = "external/yang_mills/" + name + ".lean"
        files[name] = sha256((ROOT / path).read_bytes()).hexdigest()
        assert files[name] == record["source_sha256"][path]
    audited = {r["name"].split(".")[-1]: sorted(r["axioms"]) for r in record["axioms"]}
    for endpoint in ("constructed_packet", "no_low_energy_of_heat_bound"):
        assert audited[endpoint] == ["Classical.choice", "Quot.sound", "propext"]
    if upstream:
        def git(*args):
            return subprocess.check_output(["git", "-C", str(upstream), *args])
        assert git("rev-parse", "HEAD").decode().strip() == REV
        for name in UPSTREAM:
            path = "submissions/openai-20261028/submission/" + name
            assert (upstream / path).read_bytes() == git("show", REV + ":" + path)
    return files


def adjoint_trace():
    # In an orthonormal basis -i sigma_a the adjoint actions are 2 e_a cross.
    axes = range(3)
    def entry(a, j, i):
        if len({a, j, i}) != 3:
            return 0
        return 2 if (i - a) % 3 == 1 else -2
    tr = [sum(entry(a, j, i) * entry(a, i, j) for i, j in product(axes, repeat=2))
          for a in axes]
    assert tr == [-8, -8, -8]
    return {"trace_ad_squared": tr, "slope_times_pi_squared": str(-F(11 * sum(tr), 24 * 3))}


def thermal_checks():
    """Arbitrary real insertions with nonzero off-diagonal entries and a null state."""
    cases = 0
    for q, D, b, h in product((F(1, 4), F(2, 3), F(9, 10)), (1, 2, 3), (1, 2), range(15)):
        eig = (F(1), q, q*q, F(0))
        idx = range(len(eig))
        L, w = 24*D, b*D
        z = sum(x**L for x in eig)
        p = [x**L/z for x in eig]
        eps = 1-p[0]
        raw = [[F(((1+i)*(2+j)*(7+h)+i*h-3*j) % 13 - 6, 4) for j in idx] for i in idx]
        # Force an all-scalar case too.
        if h == 0:
            raw = [[eig[i]**w if i == j else F(0) for j in idx] for i in idx]
        a = sum(eig[i]**(L-w)*raw[i][i] for i in idx) / z
        f = [[raw[i][j] - (a*eig[i]**w if i == j else 0) for j in idx] for i in idx]
        assert sum(eig[i]**(L-w)*f[i][i] for i in idx) == 0
        def block(t):
            return [[sum(f[k][i]*eig[k]**t*f[k][j] for k in idx)
                     for j in idx] for i in idx]
        def corr(t):
            A = block(t)
            return sum(A[i][i]*eig[i]**(L-2*w-t) for i in idx)/z
        d = 2*w+D
        A = block(D)
        M = sum(A[i][j]**2*eig[j]**D*eig[i]**(L-2*d-D)
                for i, j in product(idx, repeat=2))/z
        diag = sum(A[i][i]**2*eig[i]**(L-2*d) for i in idx)/z
        Y = sum(A[i][i]*eig[i]**(L-d) for i in idx if i)/z
        X = p[0]*f[0][0]**2
        c0, c1 = corr(0), corr(D)
        assert 0 <= diag <= M and Y*Y <= eps*M and p[0]*X <= eps*Y
        assert 0 <= c1-X-Y <= q**D*c0
        assert max(0, c1-q**D*c0)**2 <= (z-1)*z*M
        cases += 1
    return cases


def quantifier_check():
    # Each row is recurrent. No two distinct rows succeed at a common mesh.
    n = 12
    periods = [set() for _ in range(n)]
    for i in range(1, 2**n + 1):
        p = (i & -i).bit_length() - 1
        if p < n:
            periods[p].add(i)
    for p in range(n):
        assert len(periods[p]) == 2**(n-1-p)
        assert all(periods[p].isdisjoint(periods[q]) for q in range(p))
    return [len(row) for row in periods]


def main():
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("--upstream", type=Path, help="also compare upstream source files with the pinned git objects")
    options = args.parse_args()
    checked = check_sources(options.upstream)
    rows = json.loads((ROOT / "data/wilson_coupled_corners.json").read_text())
    first = rows["rows"][0]
    assert (first["input"], first["rate"], first["B"], rows["pressure_threshold"]) == (
        ".14315", ".017", 3962, ".24729")
    print(json.dumps({
        "scope": "Recorded dependencies and exact finite checks. No Lean replay, Wilson trace or continuum existence check.",
        "upstream_revision": REV,
        "optional_git_comparisons": len(UPSTREAM),
        "recorded_source_sha256": checked,
        "SU2": adjoint_trace(),
        "thermal_cases": thermal_checks(),
        "disjoint_mesh_counts_through_4096": quantifier_check(),
        "finite_first_row": [first["input"], first["rate"], first["B"]],
    }, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
