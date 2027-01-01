"""Replay the Wilson thermal, cube and reflected-source arguments and audit all named theorems.

Requires the project's pinned Lean, mathlib and OS build dependencies.
On a clean checkout build UnifiedTheory.Clay.YangMills.OSPhysicalDecay and
UnifiedTheory.Clay.YangMills.TunedRenormalizedDynamics first. None of the
six target modules needs to have been built.
"""
import os
from pathlib import Path
import re
import tempfile

from check_wilson_invariant_return import ALLOWED, ROOT, run

MODULES = (
    "WilsonCubePressureDoubling",
    "WilsonThermalOSGap",
    "WilsonThermalCubeGap",
    "WilsonImprovedCube",
    "WilsonThermalMarks",
    "WilsonReflectedExtension",
)
PREFIX = "UnifiedTheory.Clay.YangMills."


def read_module(name):
    module = PREFIX + name
    src = (ROOT / (module.replace(".", "/") + ".lean")).read_text()
    if re.search(r"\b(?:axiom|sorry|admit|native_decide|unsafe|sorryAx)\b", src):
        raise SystemExit("Unexpected proof shortcut in " + name)
    expected, ns = [], []
    for line in src.splitlines():
        if line.startswith("namespace "):
            ns.append(line.split()[1])
        elif line.startswith("end ") and ns and line.split()[1] == ns[-1]:
            ns.pop()
        elif line.startswith("theorem "):
            expected.append(".".join(ns + [line.split()[1]]))
    if not expected or ns or not all(t.startswith(module + ".") for t in expected):
        raise SystemExit("Review module boundaries in " + name)
    if name != "WilsonCubePressureDoubling":
        check = (ROOT / "scripts" / ("Check" + name + ".lean")).read_text()
        if check.splitlines()[0] != "import " + module or expected != re.findall(
            r"^#print axioms (\S+)", check, re.M
        ):
            raise SystemExit("The list of theorems to audit is out of sync in " + name)
    imports = re.findall(r"^import (\S+)", src, re.M)
    body = re.sub(r"^import .*$", "", src, flags=re.M)
    return imports, body, expected


def main():
    search = [ROOT / ".lake/build/lib/lean"]
    search.extend(sorted((ROOT / ".lake/packages").glob("*/.lake/build/lib/lean")))
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, search)), LEAN_NUM_THREADS="2")
    print(run(["lean", "--version"], env).strip(), flush=True)
    imports, bodies, expected, counts = [], [], [], {}
    for name in MODULES:
        dependencies, src, names = read_module(name)
        for dep in dependencies:
            if dep not in imports and dep not in {PREFIX + m for m in MODULES}:
                imports.append(dep)
        bodies.append(src)
        expected.extend(names)
        counts[name] = len(names)
    whole = "".join("import " + dep + "\n" for dep in imports)
    whole += "\n".join(bodies) + "\n"
    whole += "".join("#print axioms " + name + "\n" for name in expected)
    with tempfile.TemporaryDirectory() as temp:
        path = Path(temp) / "ThermalReplay.lean"
        path.write_text(whole)
        out = run(["lean", "-j2", str(path)], env)
    found = re.findall(
        r"'([^']+)' (?:depends on axioms:\s*\[([^]]*)\]|does not depend on any axioms)", out
    )
    if [name for name, _ in found] != expected or "warning:" in out:
        raise SystemExit("Review proof output\n" + out)
    used = {s.strip() for _, axioms in found for s in axioms.split(",") if s.strip()}
    if used - ALLOWED:
        raise SystemExit(f"Unexpected axioms {used - ALLOWED}")
    print(f"Checked {len(found)} theorems including {expected[-1]}.")
    print(counts)
    print("Axioms used", sorted(used))
    print("Conditional on the Wilson estimates, compatibility and a surviving centered signal.")


if __name__ == "__main__":
    main()
