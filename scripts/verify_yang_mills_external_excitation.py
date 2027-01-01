#!/usr/bin/env python3
"""Check non-vacuum field words using a successful pinned construction replay.

First run verify_external_yang_mills.py constructed on adequate scratch space.
This checker verifies that record's inputs and binds its review/adapter objects
by hash; it freshly compiles Excitation, EnergyWindow and HeatGap and audits
twenty exact endpoints, including bounded packets and the exact uniform
heat-contraction criterion. The criterion does not prove its analytic input.
It does not infer a positive mass gap or a finite physical excitation scale.
"""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
import json
import os
from pathlib import Path
import re
import subprocess

from verify_external_yang_mills import check_axioms, digest, require, PINS

ROOT = Path(__file__).resolve().parents[1]
NAMES = ["UnifiedTheory.Clay.YangMills.ExternalExcitation." + n for n in [
    "selected_nonvacuum", "positive_band_of_nonvacuum", "selected_positive_band",
    "fields_nontrivial", "selected_local_nontrivial",
    "accepted_nontrivial", "constructed_nontrivial",
]]
NAMES += ["UnifiedTheory.Clay.YangMills.ExternalEnergyWindow." + n for n in [
    "measurable_band", "separated_band", "band_supported", "heat_pair_bounds",
    "selected_packet", "accepted_packet", "constructed_packet",
]]
NAMES += ["UnifiedTheory.Clay.YangMills.ExternalHeatGap." + n for n in [
    "low_packet", "cutoff_exp", "no_low_energy_of_heat_bound",
    "heat_bound_of_no_low_energy", "gap_iff_one_time", "slow_packet_of_no_gap",
]]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--construction-record", type=Path, required=True)
    parser.add_argument("--output-root", type=Path, default=ROOT / "tmp/ym-excitation-runs")
    args = parser.parse_args()
    evidence = args.construction_record.resolve()
    prior = json.loads(evidence.read_text())
    out = args.output_root.resolve() / datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%S.%fZ")
    out.mkdir(parents=True, exist_ok=False)
    env = dict(os.environ, LEAN_NUM_THREADS="2")
    for key in ["LEAN_PATH", "LEAN_SRC_PATH", "ELAN_TOOLCHAIN"]:
        env.pop(key, None)
    record = dict(status="running", commands=[], mass_gap_proved=False,
                  finite_physical_excitation_proved=False, nontriviality_checked=False,
                  bounded_energy_packet_checked=False, actual_pvm_heat_criterion_checked=False,
                  construction_record=str(evidence), upstream_revision=PINS["revision"])

    def save():
        temporary = out / "result.tmp"
        temporary.write_text(json.dumps(record, indent=2) + "\n")
        temporary.replace(out / "result.json")

    def capture(command, cwd):
        return subprocess.check_output(command, cwd=cwd, env=env, text=True).strip()

    def run(name, command, cwd, lean_env):
        item = dict(name=name, command=command, cwd=str(cwd))
        record["commands"].append(item)
        save()
        result = subprocess.run(command, cwd=cwd, env=lean_env, capture_output=True, text=True)
        log = out / (name + ".log")
        log.write_text(result.stdout + result.stderr)
        item.update(exit_code=result.returncode, log=log.name, sha256=digest(log))
        save()
        require(result.returncode == 0, name + " failed; see " + str(log))
        require(not re.search(r"\b(?:error|warning):", log.read_text()), name + " emitted diagnostics")
        return log.read_text()

    try:
        save()
        require(prior["status"] == "passed" and prior["construction_checked"],
                "A successful constructed/full replay is required")
        require(prior["stage"] in {"constructed", "full"}, "Wrong construction stage")
        require(prior["upstream_revision"] == PINS["revision"], "Wrong recorded pin")
        for rel, expected in prior["local_input_sha256"].items():
            require(digest(ROOT / rel) == expected, "Construction input changed: " + rel)
        checkout = Path(prior["checkout"])
        source = checkout / PINS["submission"] / "submission"
        require(capture(["git", "rev-parse", "HEAD"], checkout) == PINS["revision"], "Wrong checkout")
        require(not capture(["git", "status", "--porcelain", "--untracked-files=no"], checkout),
                "Modified upstream sources")
        for rel, expected in PINS["sha256"].items():
            require(digest(checkout / rel) == expected, "Pinned input changed: " + rel)
        for dep in prior["dependencies"]:
            package = source / ".lake/packages" / dep["name"]
            require(capture(["git", "rev-parse", "HEAD"], package) == dep["revision"], "Dependency changed")
            require(not capture(["git", "status", "--porcelain", "--untracked-files=no"], package),
                    "Modified dependency: " + dep["name"])
        review = evidence.parent / ("upstream-review" if prior["stage"] == "constructed" else "upstream-all")
        review_record = json.loads((review / "result.json").read_text())
        require(review_record["status"] == "passed" and review_record["review"]["modules"] == 43,
                "The construction record must contain the completed 43-module review")
        objects = evidence.parent / "objects"
        inputs = [Path(__file__).resolve(), ROOT / "external/yang_mills/Excitation.lean",
                  ROOT / "external/yang_mills/EnergyWindow.lean", ROOT / "external/yang_mills/HeatGap.lean",
                  ROOT / "external/yang_mills/LICENSE.upstream", ROOT / "external/yang_mills/NOTICE.upstream"]
        inputs += [ROOT / rel for rel in prior["local_input_sha256"]]
        before = {str(p.relative_to(ROOT)): digest(p) for p in inputs}
        artifacts = [evidence, review / "result.json"]
        artifacts += sorted(objects.rglob("*.olean")) + sorted((review / "review-objects").rglob("*.olean"))
        imported = {str(p): digest(p) for p in artifacts}
        record.update(source_sha256=before, imported_evidence_sha256=imported)
        version = capture(["lake", "env", "lean", "--version"], source)
        require("version 4.32.0," in version, "Wrong Lean version")
        record["lean_version"] = version
        base = capture(["lake", "env", "printenv", "LEAN_PATH"], source)
        lean = capture(["lake", "env", "which", "lean"], source)
        lean_env = dict(env, LEAN_PATH=os.pathsep.join([str(out), str(objects), str(review / "review-objects"), base]))
        integration = ROOT / "external/yang_mills"
        run("Excitation", [lean, "--root=" + str(integration), "-o", str(out / "Excitation.olean"),
                           str(integration / "Excitation.lean")], source, lean_env)
        run("EnergyWindow", [lean, "--root=" + str(integration), "-o", str(out / "EnergyWindow.olean"),
                             str(integration / "EnergyWindow.lean")], source, lean_env)
        run("HeatGap", [lean, "--root=" + str(integration), "-o", str(out / "HeatGap.olean"),
                        str(integration / "HeatGap.lean")], source, lean_env)
        audit = out / "Audit.lean"
        audit.write_text("import HeatGap\n" + "\n".join("#print axioms " + n for n in NAMES) + "\n")
        record["axioms"] = check_axioms(run("axioms", [lean, str(audit)], source, lean_env), NAMES)
        require(before == {str(p.relative_to(ROOT)): digest(p) for p in inputs}, "Source inputs changed")
        require(imported == {str(p): digest(p) for p in artifacts}, "Imported evidence changed")
        require(not capture(["git", "status", "--porcelain", "--untracked-files=no"], checkout),
                "Upstream sources changed during the check")
        record.update(status="passed", nontriviality_checked=True, bounded_energy_packet_checked=True,
                      actual_pvm_heat_criterion_checked=True)
    except Exception as exc:
        record.update(status="failed", error=str(exc))
    finally:
        record["finished_utc"] = datetime.now(timezone.utc).isoformat()
        save()
    print(json.dumps(dict(status=record["status"], record=str(out / "result.json"),
                         audited_endpoints=len(record.get("axioms", [])), mass_gap_proved=False)))
    return 0 if record["status"] == "passed" else 1


if __name__ == "__main__":
    raise SystemExit(main())
