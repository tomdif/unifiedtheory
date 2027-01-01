"""Replay the uncentered three-reading criterion in Lean and test a gapless control."""
from fractions import Fraction as F
import os
from pathlib import Path
import re
import tempfile

from check_wilson_invariant_return import ALLOWED, ROOT, run
from check_wilson_thermal_os_gap import read_module


def control():
    # The second part is the uniform moment integral from 0 to 1.
    # Its spectral support reaches 1 for every strictly positive coefficient.
    for N in (1, 10, 100, 500):
        delta = F(1, 4) ** (N + 2)
        def c(n):
            return F(1, 4) ** n + delta / (n + 1)

        def defect(n):
            return c(n + 1) - c(n + 2) - (c(n) - c(n + 1)) / 2

        if not all(defect(n) < 0 for n in range(N + 1)):
            raise SystemExit("Gapless control failed to pass the prescribed early triples")
        first = next(n for n in range(N + 1, N + 200) if defect(n) > 0)
        print(f"Gapless control through n={N} first fails at n={first}.", flush=True)


def main():
    control()
    imports, body, expected = read_module("WilsonThreeReadings")
    search = [ROOT / ".lake/build/lib/lean"]
    search.extend(sorted((ROOT / ".lake/packages").glob("*/.lake/build/lib/lean")))
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, search)), LEAN_NUM_THREADS="2")
    print(run(["lean", "--version"], env).strip(), flush=True)
    with tempfile.TemporaryDirectory() as temp:
        path = Path(temp) / "ThreeReadingsReplay.lean"
        path.write_text("".join("import " + name + "\n" for name in imports) + body +
                        "\n" + "".join("#print axioms " + name + "\n" for name in expected))
        out = run(["lean", "-j2", "-DwarningAsError=true", str(path)], env)
    found = re.findall(
        r"'([^']+)' (?:depends on axioms:\s*\[([^]]*)\]|does not depend on any axioms)", out
    )
    if [name for name, _ in found] != expected or "warning:" in out:
        raise SystemExit("Review proof output\n" + out)
    used = {s.strip() for _, axioms in found for s in axioms.split(",") if s.strip()}
    if used - ALLOWED:
        raise SystemExit(f"Unexpected axioms {used - ALLOWED}")
    print(f"Checked {len(found)} three-reading theorems. Axioms used {sorted(used)}.")
    print("The regulator inequality and physical realization for Yang–Mills are open.")


if __name__ == "__main__":
    main()
