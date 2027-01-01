#!/usr/bin/env python3
"""Replay the Wilson one-link proofs against the pinned gln checkout.

Use an existing trusted Lean/Mathlib installation. No lakefile is run. The default
build is clean, writes only to a temporary tree, and removes that tree on exit.
"""
from __future__ import annotations

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

GLN = "9924a353b78b2920c20fdf585ae0e302d6206451"
TOOLCHAIN = "leanprover/lean4:v4.34.1"
MATHLIB = "d13f23b723b8a846827a245b89c10fc7d3f11612"
ROOT = "GaussianModel.QuaternionForms.Position.UnitQuaternions.Casimir"
HERE = Path(__file__).resolve().parent
BRIDGE = ("WilsonSpinRecurrence", "WilsonPowerMoments",
          "WilsonQuaternionTransfer", "WilsonSingleLinkGap", "WilsonKineticLimit",
          "WilsonConditionalPath")
KEYS = ("normalizedEigen", "coeffAtZero", "coeffGeometric", "coeffRatio",
        "factorialStep", "fundamentalGap", "allSpins", "linkUpper",
        "quadraticGap", "attained", "scaledAll", "scaledLimit", "pathIdentity", "pathBound")


def git(source: Path, *args: str) -> bytes:
    return subprocess.check_output(["git", "-C", str(source), *args])


def pinned(source: Path, path: Path) -> bytes:
    data = (source / path).read_bytes()
    if data != git(source, "show", f"{GLN}:{path.as_posix()}"):
        raise ValueError(f"Source differs from {GLN} in {path}")
    return data


def collect(source: Path) -> dict[Path, bytes]:
    result = {}

    def visit(module: str) -> None:
        if module == "Mathlib":
            return
        if not re.fullmatch(r"GaussianModel(?:\.\w+)+", module):
            raise ValueError(f"Unexpected module {module}")
        path = Path(*module.split(".")).with_suffix(".lean")
        if path in result:
            return
        data = pinned(source, path)
        for dep in re.findall(r"^(?:public )?import\s+(\S+)", data.decode(), re.M):
            visit(dep)
        result[path] = data

    visit(ROOT)
    if len(result) != 33:
        raise ValueError("Unexpected number of local gln dependencies")
    return result


def libraries(source: Path, packages: Path) -> list[str]:
    if pinned(source, Path("lean-toolchain")).decode().strip() != TOOLCHAIN:
        raise ValueError("Lean toolchain mismatch")
    entries = json.loads(pinned(source, Path("lake-manifest.json")))["packages"]
    if not any(x["name"] == "mathlib" and x["rev"] == MATHLIB for x in entries):
        raise ValueError("Mathlib manifest mismatch")
    libs = []
    for e in entries:
        p = packages / e["name"]
        if git(p, "rev-parse", "HEAD").decode().strip() != e["rev"]:
            raise ValueError(f"Dependency revision mismatch at {p}")
        lib = p / ".lake/build/lib/lean"
        if lib.is_dir():
            libs.append(str(lib))
        elif e["name"] != "Cli":
            raise FileNotFoundError(lib)
    if not (packages / "mathlib/.lake/build/lib/lean/Mathlib.olean").is_file():
        raise FileNotFoundError("Prepare Mathlib artifacts for the pinned toolchain first")
    return libs


def check_axioms(out: str) -> None:
    for name in KEYS:
        m = re.search(rf"'WilsonGln\.{name}' depends on axioms:\s*\[([^]]*)\]", out)
        if not m or set(map(str.strip, m.group(1).split(","))) != {
            "propext", "Classical.choice", "Quot.sound"
        }:
            raise ValueError(f"Missing or unexpected axiom report for {name}")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, required=True,
                        help="Local Git checkout of constantterm/gln at the pinned revision")
    parser.add_argument("--packages", type=Path,
                        help="Matching prebuilt Lake packages, defaults to SOURCE/.lake/packages")
    parser.add_argument("--inspect", action="store_true",
                        help="Check inputs only, without running Lean")
    args = parser.parse_args()
    source = args.source.resolve()
    packages = (args.packages or (source / ".lake/packages")).resolve()
    gln = collect(source)
    libs = libraries(source, packages)
    bridge = {Path(p + ".lean"): (HERE / (p + ".lean")).read_bytes() for p in BRIDGE}
    digest = sha256()
    for p, data in gln.items():
        digest.update(p.as_posix().encode() + b"\0" + data + b"\0")
    print(f"gln {GLN}  |  {len(gln)} imports  |  {sum(map(len, gln.values()))} bytes")
    print("input digest", digest.hexdigest())
    print(f"Mathlib {MATHLIB}  |  {TOOLCHAIN}")
    if args.inspect:
        print("Inputs checked. Lean was not run.")
        return
    with tempfile.TemporaryDirectory(prefix="wilson-gln-") as temp:
        base = Path(temp)
        lib = base / "lib"
        lib.mkdir()
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(lib), *libs]),
                   LEAN_NUM_THREADS="1")
        output = []
        for i, (p, data) in enumerate({**gln, **bridge}.items(), 1):
            print(f"[{i}/{len(gln)+len(bridge)}] {p}", flush=True)
            (base / p).parent.mkdir(exist_ok=True, parents=True)
            (base / p).write_bytes(data)
            dst = lib / p.with_suffix(".olean")
            dst.parent.mkdir(exist_ok=True, parents=True)
            cmd = ["lean", "+" + TOOLCHAIN, "-j1", "-DautoImplicit=false"]
            if p in gln:
                cmd += ["-Dlinter.all=false"]
            cmd += ["-o", str(dst), str(p)]
            run = subprocess.run(cmd, cwd=base, env=env, text=True,
                                 stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            print(run.stdout, end="", flush=True)
            run.check_returncode()
            if "declaration uses 'sorry'" in run.stdout:
                raise ValueError(f"Admission warning in {p}")
            if p in bridge:
                output.append(run.stdout)
        check_axioms("\n".join(output))
        print(f"PASS   {len(bridge)} Wilson files   {len(KEYS)} checked axiom reports")


if __name__ == "__main__":
    main()

