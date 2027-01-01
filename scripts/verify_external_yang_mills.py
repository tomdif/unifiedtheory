#!/usr/bin/env python3
"""Verify the pinned October Yang--Mills adapters in their own Lean environment.

Each invocation keeps a dated record. A successful `adapter` run checks an
implication from the upstream Wightman specification, not the construction.
`constructed` also rebuilds the construction and checks the instantiated bridge.
`full` additionally replays upstream Comparator. No main-project dependency is
changed. Requires Git, Python 3.9+, Elan/Lake, and the pinned Lean toolchain.
"""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import signal
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
INTEGRATION = ROOT / "external/yang_mills"
PINS = json.loads((INTEGRATION / "pins.json").read_text())
PREFIX = "UnifiedTheory.Clay.YangMills.ExternalOctober."
PERMITTED = {"propext", "Classical.choice", "Quot.sound"}


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def now():
    return datetime.now(timezone.utc).isoformat()


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def capture(command, cwd, env=None):
    return subprocess.check_output(command, cwd=cwd, env=env, text=True).strip()


def check_axioms(log, expected):
    reports = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", log, re.S)
    require(len(reports) == len(expected) and {n for n, _ in reports} == set(expected),
            "Axiom report did not cover exactly the requested endpoints")
    result = []
    for name, raw in reports:
        axioms = re.findall(r"[\w.]+", raw)
        require(set(axioms) <= PERMITTED, "Unapproved axiom dependency: " + name)
        result.append(dict(name=name, axioms=axioms))
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stage", choices=["integrity", "adapter", "constructed", "full"])
    parser.add_argument("--checkout", type=Path, default=ROOT / "tmp/ym-20261028-upstream")
    parser.add_argument("--output-root", type=Path, default=ROOT / "tmp/ym-integration-runs")
    parser.add_argument("--threads", type=int, default=4)
    parser.add_argument("--reserve-gib", type=float, default=5)
    args = parser.parse_args()
    require(args.threads > 0 and args.reserve_gib >= 1, "Invalid resource limits")
    checkout = args.checkout.resolve()
    out = args.output_root.resolve() / datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%S.%fZ")
    out.mkdir(parents=True, exist_ok=False)
    source = checkout / PINS["submission"] / "submission"
    package = source.parent
    env = dict(os.environ, LEAN_NUM_THREADS=str(args.threads))
    for key in ["LEAN_PATH", "LEAN_SRC_PATH", "ELAN_TOOLCHAIN", "COMPARATOR_LANDRUN",
                "COMPARATOR_LEAN4EXPORT", "COMPARATOR_NANODA"]:
        env.pop(key, None)
    env["MATHLIB_CACHE_DIR"] = str(package / "runs/cache/mathlib")
    inputs = [INTEGRATION / n for n in ["pins.json", "lean-toolchain", "Adapter.lean", "Constructed.lean"]]
    inputs += [ROOT / n for n in PINS["local_interfaces"]] + [Path(__file__).resolve()]
    record = dict(schema_version=1, stage=args.stage, status="running", started_utc=now(),
                  upstream_revision=PINS["revision"], checkout=str(checkout), commands=[],
                  local_input_sha256={str(p.relative_to(ROOT)): digest(p) for p in inputs},
                  reserve_gib=args.reserve_gib, lean_threads=args.threads,
                  existing_upstream_build=(source / ".lake/build").exists(),
                  construction_checked=False, comparator_replayed=False,
                  mass_gap_proved=False, toe_proved=False)

    def save():
        (out / "result.json").write_text(json.dumps(record, indent=2) + "\n")

    def run(name, command, cwd, overrides=None):
        require(shutil.disk_usage(cwd).free >= args.reserve_gib * 1024**3,
                "Disk reserve reached before " + name)
        entry = dict(name=name, command=[str(c) for c in command], cwd=str(cwd), started_utc=now())
        record["commands"].append(entry)
        save()
        print(name + ": started", flush=True)
        with (out / (name + ".log")).open("w") as log:
            proc = subprocess.Popen(command, cwd=cwd, env=dict(env, **(overrides or {})),
                                    stdout=log, stderr=subprocess.STDOUT, start_new_session=True)
            try:
                while proc.poll() is None:
                    if min(shutil.disk_usage(cwd).free, shutil.disk_usage(out).free) < args.reserve_gib * 1024**3:
                        raise RuntimeError("Disk reserve reached during " + name)
                    time.sleep(1)
            except BaseException:
                os.killpg(proc.pid, signal.SIGTERM)
                try:
                    proc.wait(timeout=10)
                except subprocess.TimeoutExpired:
                    os.killpg(proc.pid, signal.SIGKILL)
                    proc.wait()
                entry.update(exit_code=proc.returncode, stopped=True, finished_utc=now())
                save()
                raise
        entry.update(exit_code=proc.returncode, finished_utc=now(), log=name + ".log")
        save()
        require(proc.returncode == 0, name + " failed; see " + str(out / (name + ".log")))
        print(name + ": passed", flush=True)
        return (out / (name + ".log")).read_text()

    def input_integrity():
        require(capture(["git", "rev-parse", "HEAD"], checkout) == PINS["revision"], "Wrong upstream commit")
        require(not capture(["git", "status", "--porcelain", "--untracked-files=no"], checkout),
                "Tracked upstream files have changed")
        for rel, expected in PINS["sha256"].items():
            require(digest(checkout / rel) == expected, "Pinned input changed: " + rel)
        require((source / "lean-toolchain").read_text() == (INTEGRATION / "lean-toolchain").read_text(),
                "Integration and upstream toolchains differ")
        for p in inputs:
            require(digest(p) == record["local_input_sha256"][str(p.relative_to(ROOT))],
                    "Local input changed during verification: " + str(p))

    try:
        save()
        if not checkout.exists():
            checkout.parent.mkdir(parents=True, exist_ok=True)
            run("git-init", ["git", "init", str(checkout)], checkout.parent)
            run("git-origin", ["git", "remote", "add", "origin", PINS["repository"]], checkout)
            run("git-fetch", ["git", "fetch", "--depth", "1", "origin", PINS["revision"]], checkout)
            run("git-checkout", ["git", "checkout", "--detach", PINS["revision"]], checkout)
        input_integrity()
        run("upstream-integrity", [sys.executable, "scripts/verify.py", "integrity",
            "--run-dir", str(out / "upstream-integrity")], package)
        record["upstream_integrity"] = json.loads((out / "upstream-integrity/result.json").read_text())
        require(record["upstream_integrity"]["status"] == "passed", "Upstream integrity failed")
        if args.stage != "integrity":
            run("dependency-cache", ["lake", "exe", "cache", "get"], source)
            version = capture(["lake", "env", "lean", "--version"], source, env)
            require("version 4.32.0," in version, "Wrong Lean version: " + version)
            record["lean_version"] = version
            record["dependencies"] = []
            for dep in json.loads((source / "lake-manifest.json").read_text())["packages"]:
                path = source / ".lake/packages" / dep["name"]
                require(capture(["git", "rev-parse", "HEAD"], path) == dep["rev"], "Dependency pin mismatch")
                require(not capture(["git", "status", "--porcelain", "--untracked-files=no"], path),
                        "Modified dependency: " + dep["name"])
                record["dependencies"].append(dict(name=dep["name"], revision=dep["rev"]))
            run("public-specification", ["lake", "build", "+PublicTheory:olean"], source)
            base = capture(["lake", "env", "printenv", "LEAN_PATH"], source, env)
            lean = capture(["lake", "env", "which", "lean"], source, env)
            objects = out / "objects"
            objects.mkdir()
            lean_env = {"LEAN_PATH": str(objects) + os.pathsep + base}
            for rel in PINS["local_interfaces"]:
                target = (objects / rel).with_suffix(".olean")
                target.parent.mkdir(parents=True, exist_ok=True)
                run(Path(rel).stem, [lean, "--root=" + str(ROOT), "-o", str(target), str(ROOT / rel)], source, lean_env)
            log = run("Adapter", [lean, "--root=" + str(INTEGRATION), "-o", str(objects / "Adapter.olean"),
                                  str(INTEGRATION / "Adapter.lean")], source, lean_env)
            require(not re.search(r"\b(?:error|warning):", log), "Adapter emitted diagnostics")
            expected = [PREFIX + n for n in PINS["axiom_endpoints"]]
            audit = out / "AuditAdapter.lean"
            audit.write_text("import Adapter\n" + "\n".join("#print axioms " + n for n in expected) + "\n")
            record["adapter_axioms"] = check_axioms(run("adapter-axioms", [lean, str(audit)], source, lean_env), expected)
            if args.stage in {"constructed", "full"}:
                stage = "all" if args.stage == "full" else "build"
                run("upstream-" + stage, [sys.executable, "scripts/verify.py", stage,
                    "--run-dir", str(out / ("upstream-" + stage))], package)
                if args.stage == "constructed":
                    run("upstream-review", [sys.executable, "scripts/verify.py", "review",
                        "--run-dir", str(out / "upstream-review")], package)
                    review = out / "upstream-review"
                else:
                    review = out / "upstream-all"
                    record["comparator_replayed"] = True
                require(json.loads((review / "result.json").read_text())["status"] == "passed", "Review failed")
                lean_env["LEAN_PATH"] = str(objects) + os.pathsep + str(review / "review-objects") + os.pathsep + base
                log = run("Constructed", [lean, "--root=" + str(INTEGRATION), "-o", str(objects / "Constructed.olean"),
                                          str(INTEGRATION / "Constructed.lean")], source, lean_env)
                require(not re.search(r"\b(?:error|warning):", log), "Constructed adapter emitted diagnostics")
                names = [PREFIX + n for n in ["adapt_accepted", "constructed"]]
                audit.write_text("import Constructed\n" + "\n".join("#print axioms " + n for n in names) + "\n")
                record["constructed_axioms"] = check_axioms(run("constructed-axioms", [lean, str(audit)], source, lean_env), names)
                record["construction_checked"] = True
        input_integrity()
        record["status"] = "passed"
    except Exception as exc:
        record["status"] = "blocked_disk_space" if "Disk reserve" in str(exc) else "failed"
        record["error"] = str(exc)
        print(str(exc), file=sys.stderr)
    finally:
        record["finished_utc"] = now()
        save()
        print("Record: " + str(out / "result.json"), flush=True)
    return 0 if record["status"] == "passed" else 1


if __name__ == "__main__":
    raise SystemExit(main())
