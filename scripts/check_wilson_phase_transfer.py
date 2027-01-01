"""Compile the lattice-to-Wightman reduction and audit every named theorem.

Use the prebuilt upstream checkout under tmp/ym-20261028-upstream or pass
--checkout /path/to/YM. See WILSON_PHASE_TRANSFER.md for build targets.
Only dependency objects are reused. The local sources compile from scratch.
"""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
EXT = ROOT / "external/yang_mills"
PINS = json.loads((EXT / "pins.json").read_text())
SOURCE = EXT / "ThreeReadings"
MODULES = ("WilsonThreeReadings", "CharacterTransfer", "WilsonPhaseTransfer",
           "WilsonBand", "WilsonPhaseSpectrum", "WilsonOrderedReadings",
           "WilsonLatticeSpectrum", "WilsonMassExclusion", "WilsonOnePhase",
           "WilsonFinalCore", "WilsonClock", "WilsonFourth", "WilsonPartitions",
           "WilsonFive", "WilsonReselect", "WilsonInitial", "WilsonSignal",
           "WilsonFinalGap", "WilsonBoxScale", "WilsonBoxStep", "WilsonBoxMark",
           "WilsonBoxPass", "WilsonBoxGap", "WilsonBoxRescale", "WilsonBoxFloor",
           "WilsonNontrivial", "WilsonBoxSignal", "WilsonQuadrature",
           "WilsonBoxApprox", "WilsonBoxWindows", "WilsonAtomicGlue",
           "WilsonAtomicSum", "WilsonDiagonal", "WilsonMarkedTrace",
           "WilsonTraceCells", "WilsonCircuit", "WilsonSlabs",
           "WilsonTick", "WilsonSmearSum", "WilsonGrid",
           "WilsonRectangle", "WilsonSlices", "WilsonTorus",
           "WilsonSliceReading", "WilsonCut", "WilsonDyadic",
           "WilsonHaarRect", "WilsonRectPressure", "WilsonRectGap",
           "WilsonLocalBump", "WilsonProductWindow", "WilsonPlant",
           "WilsonPlantPatterns", "WilsonWordSupport", "WilsonWordSymmetry",
           "WilsonPathAlgebra", "WilsonPathTrace", "WilsonPathJoin",
           "WilsonPathBlock", "WilsonNativePaths", "WilsonPathField",
           "WilsonPathLocal", "WilsonObserved", "WilsonExactSlab",
           "WilsonAutomaticCut", "WilsonMomentWindow", "WilsonFlexibleClock",
           "WilsonFlexibleGap", "WilsonFlexibleFloor", "WilsonCylinderVariance",
           "WilsonCylinderEdge", "WilsonCylinderHaar", "WilsonCylinderGap",
           "WilsonCylinderFloor", "WilsonCylinderOffsets",
           "WilsonCrossRatio", "WilsonCrossPrice", "WilsonCrossTrace", "WilsonCrossTick",
           "WilsonCrossBox", "WilsonCrossDecay", "WilsonCrossFloor", "WilsonCylinderDirect",
           "WilsonPacePoint", "WilsonPaceSum", "WilsonPaceFace", "WilsonPaceStep",
           "WilsonPaceTable", "WilsonPaceHaar", "WilsonPaceGap", "WilsonPaceCylinder",
           "WilsonPaceSampling")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def run(cmd, cwd, env=None):
    p = subprocess.run(cmd, cwd=cwd, env=env, text=True,
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if p.returncode:
        raise SystemExit(p.stdout or f"Failed running {cmd}")
    return p.stdout


def source(name):
    if name != "WilsonThreeReadings":
        return (SOURCE / (name + ".lean")).read_text()
    src = (ROOT / "UnifiedTheory/Clay/YangMills/WilsonThreeReadings.lean").read_text()
    # Changes in simp and the continuous operator aliases in Lean/mathlib 4.32.
    for old, new, count in [
        ("intro n\n  dsimp\n  linarith [hc n]", "intro n\n  linarith [hc n]", 1),
        ("ContinuousLinearMap.mul_apply", "mul_apply_eq_comp", 3),
        ("ContinuousLinearMap.one_apply", "one_apply_eq_self", 3),
    ]:
        if src.count(old) != count:
            raise SystemExit(f"Review 4.32 adaptation for {old!r}")
        src = src.replace(old, new)
    return src


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--checkout", type=Path, default=ROOT / "tmp/ym-20261028-upstream")
    args = parser.parse_args()
    upstream = args.checkout.resolve() / PINS["submission"] / "submission"
    ml = upstream / ".lake/packages/mathlib"
    for folder, revision in ((upstream, "revision"), (ml, "mathlib_revision")):
        if not folder.is_dir() or run(["git", "rev-parse", "HEAD"], folder).strip() != PINS[revision]:
            raise SystemExit(f"Expected {PINS[revision]} in {folder}")
    if (upstream / "lean-toolchain").read_text().strip() != PINS["lean_toolchain"]:
        raise SystemExit("Unexpected upstream toolchain")
    lean = Path(run(["lean", "--print-prefix"], upstream).strip()) / "bin/lean"
    version = run([lean, "--version"], upstream).strip()
    if "version 4.32.0," not in version:
        raise SystemExit(f"Unexpected Lean version {version}")
    print(version, flush=True)
    print("YM", PINS["revision"], "mathlib", PINS["mathlib_revision"], flush=True)
    builds = [upstream / ".lake/build/lib/lean",
              *sorted((upstream / ".lake/packages").glob("*/.lake/build/lib/lean"))]
    expected = []
    with tempfile.TemporaryDirectory(prefix="WilsonPhaseAudit.") as tmp:
        here = Path(tmp)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [here, *builds])),
                   LEAN_NUM_THREADS="2")
        flags = [lean, "-j2", "-DwarningAsError=true"]
        for name in MODULES:
            src = source(name)
            ns, = re.findall(r"^namespace ([\w.]+)", src, re.M)
            names = re.findall(r"^(?:theorem|lemma) (\w+)", src, re.M)
            if not names or re.search(r"\b(?:axiom|sorry|admit|unsafe)\b", src):
                raise SystemExit(f"Review declarations in {name}")
            expected += [ns + "." + n for n in names]
            (here / (name + ".lean")).write_text(src)
            out = run([*flags, "-o", name + ".olean", name + ".lean"], here, env)
            if out.strip():
                raise SystemExit(out)
            print(f"Compiled {name} ({len(names)} theorems)", flush=True)
        checks = "".join(f"import {m}\n" for m in MODULES) + "".join(
            "#print axioms " + item + "\n" for item in expected)
        (here / "Audit.lean").write_text(checks)
        out = run([*flags, "Audit.lean"], here, env)
    found = re.findall(
        r"'([^']+)' (?:depends on axioms:\s*\[([^]]*)\]|does not depend on any axioms)", out
    )
    if [name for name, _ in found] != expected or "warning:" in out:
        raise SystemExit("Review proof output\n" + out)
    used = {s.strip() for _, axioms in found for s in axioms.split(",") if s.strip()}
    if used - ALLOWED:
        raise SystemExit(f"Unexpected axioms {used - ALLOWED}\n{out}")
    print(f"Checked {len(found)} theorems. Axioms used {sorted(used)}.")
    print("The gap theorems assume a final theory and a refining Wilson pressure or cylinder estimate.")


if __name__ == "__main__":
    main()
