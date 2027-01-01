#!/usr/bin/env python3
"""Check actual transfer estimates and conditional reductions; never report a Yang--Mills gap.

The local stage uses the main Lean 4.28 project. The external stage needs the
pinned Lean 4.32 checkout with YM.EveryPhase.Light and its dependencies built.
It checks the additional shell/localization lemmas, not the construction replay.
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
LOCAL = {
    "OSOneTimeGap": [
        "tangent_le_secant", "norm_sq_midpoint", "centered_bound", "orthogonal_bound",
        "vacuumFormGap_of_oneTimeContraction", "intervalGap_of_oneTimeContraction",
        "full_intervalGap_of_oneTimeContraction", "oneTimeContraction_of_uniformInverseSquare",
        "intervalGap_of_uniformInverseSquare",
    ],
    "LowEnergyProjection": [
        "eq_zero_of_strict_quadratic_bound", "eq_zero_of_dense_strict_quadratic_bound",
        "eq_zero_of_uniform_low_energy_bound", "eq_zero_of_localized_approximants",
        "modeMass_quadratic", "modeMass_no_empty_band",
    ],
    "WilsonSlabRateObstruction": [
        "iterated_defect_le", "clock_budget_needed", "physical_slab_cap_tendsto_one",
        "no_uniform_physical_slab_cap",
    ],
    "WilsonSlowModeEnergy": [
        "density_continuous", "density_bounds", "moment_nonneg", "moment_le_cutoff",
        "moment_le_loss", "slow_mode_moment", "errorEnvelope_tendsto",
    ],
    "WilsonLowFieldCompression": [
        "step_sub", "mass_add_le", "cutoff_input_rate", "cutoff_output_rate",
        "lowfield_compression", "energy_compression", "rate_shrinking_power",
        "shrinking_compression",
    ],
    "WilsonLowFieldIteration": [
        "modeNorm_sq", "step_norm_le", "compressed_norm_le", "one_step_norm_error",
        "compressed_iter_norm_le", "iterate_norm_error", "iterate_mass_error",
        "shrinking_iterate_mass_error", "physical_error_tendsto_zero",
        "physical_dynamics_approximated", "volume_uniform_physical_dynamics_approximated",
    ],
    "WilsonVacuumCompression": [
        "center_mean", "center_of_mean_zero", "center_sub", "center_mass",
        "center_norm_le", "vacuum_pairing", "center_orthogonal", "center_physical",
        "step_iter_mean", "excited_mean", "excited_norm_le", "excited_norm_error",
        "excited_mass_error", "physical_iterate_embedding", "physical_excited_error",
        "connected_error_bound", "excited_mass_error_le_raw",
        "volume_uniform_excited_approximation", "transfer_of_excited_bound",
    ],
    "WilsonClusterCompression": [
        "input_of_output", "compression_of_output", "cutoff_range", "cutoff_one",
        "cutoff_gauge", "all_activity_bound", "cutoff_output",
        "weak_coupling_compression", "weak_coupling_excited_compression",
    ],
}
EXTERNAL = {
    "Infrared": ["spectral_total", "localized_light_bound", "fixed_phase_light_bound",
                 "low_projection_norm_le", "localization_cost_lower",
                 "no_low_energy_of_localization"],
    "CommutatorShell": ["averaged_integrable_of_localized", "annulus_of_l1", "low_energy_of_l1",
                        "finite_commutator_integrable", "commutator_light_bound",
                        "finite_commutator_light_bound",
                        "no_low_energy_of_commutator_localization"],
}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stage", choices=["local", "external"])
    parser.add_argument("--checkout", type=Path, default=ROOT / "tmp/ym-20261028-upstream")
    parser.add_argument("--output-root", type=Path, default=ROOT / "tmp/ym-mass-gap-runs")
    args = parser.parse_args()
    out = args.output_root.resolve() / datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%S.%fZ")
    out.mkdir(parents=True)
    env = dict(os.environ, LEAN_NUM_THREADS="2")
    for key in ["LEAN_PATH", "LEAN_SRC_PATH", "ELAN_TOOLCHAIN"]:
        env.pop(key, None)
    record = dict(stage=args.stage, status="running", commands=[], mass_gap_proved=False,
                  analytic_localization_proved=False, construction_checked=False)
    record_path = out / "result.json"

    def save():
        temporary = out / "result.tmp"
        temporary.write_text(json.dumps(record, indent=2) + "\n")
        temporary.replace(record_path)

    def run(name, command, cwd, environment=None):
        entry = dict(name=name, command=command, cwd=str(cwd))
        record["commands"].append(entry)
        save()
        result = subprocess.run(command, cwd=cwd, env=environment or env,
                                capture_output=True, text=True)
        log = out / (name + ".log")
        log.write_text(result.stdout + result.stderr)
        entry.update(exit_code=result.returncode, log=log.name, sha256=digest(log))
        save()
        require(result.returncode == 0, name + " failed; see " + str(log))
        return result.stdout + result.stderr

    def capture(command, cwd):
        return subprocess.check_output(command, cwd=cwd, env=env, text=True).strip()

    try:
        inputs = [Path(__file__).resolve(), ROOT / "scripts/verify_external_yang_mills.py",
                  ROOT / "external/yang_mills/pins.json"]
        if args.stage == "local":
            modules = ["UnifiedTheory.Clay.YangMills." + m for m in LOCAL]
            names = ["UnifiedTheory.Clay.YangMills." + m + "." + n
                     for m, declarations in LOCAL.items() for n in declarations]
            inputs += [ROOT / (m.replace(".", "/") + ".lean") for m in modules]
            inputs += [ROOT / p for p in ["lean-toolchain", "lakefile.toml", "lake-manifest.json"]]
            cwd = ROOT
            version = capture(["lake", "env", "lean", "--version"], cwd)
            require("version 4.28.0," in version, "Unexpected main toolchain")
        else:
            checkout = args.checkout.resolve()
            require(capture(["git", "rev-parse", "HEAD"], checkout) == PINS["revision"],
                    "Wrong upstream revision")
            require(not capture(["git", "status", "--porcelain", "--untracked-files=no"], checkout),
                    "Modified upstream sources")
            cwd = checkout / PINS["submission"] / "submission"
            modules = list(EXTERNAL)
            names = ["UnifiedTheory.Clay.YangMills.ExternalInfrared." + n
                     for declarations in EXTERNAL.values() for n in declarations]
            inputs += [ROOT / "external/yang_mills" / (m + ".lean") for m in modules]
            inputs += [ROOT / "external/yang_mills" / p
                       for p in ["lean-toolchain", "LICENSE.upstream", "NOTICE.upstream"]]
            version = capture(["lake", "env", "lean", "--version"], cwd)
            require("version 4.32.0," in version, "Unexpected external toolchain")
            record["upstream_revision"] = PINS["revision"]
        record["lean_version"] = version
        before = {str(p.relative_to(ROOT)): digest(p) for p in inputs}
        record["source_sha256"] = before
        if args.stage == "local":
            log = run("build", ["lake", "build", *modules], cwd)
            module_pattern = "|".join(re.escape(module) for module in LOCAL)
            require(not re.search(r"(?:error|warning): UnifiedTheory/Clay/YangMills/"
                                  rf"(?:{module_pattern})\.lean", log),
                    "New mass-gap modules emitted diagnostics")
        base = capture(["lake", "env", "printenv", "LEAN_PATH"], cwd)
        lean = capture(["lake", "env", "which", "lean"], cwd)
        lean_env = dict(env, LEAN_PATH=str(out) + os.pathsep + base)
        if args.stage == "external":
            for module in modules:
                source = ROOT / "external/yang_mills" / (module + ".lean")
                log = run(module, [lean, "--root=" + str(source.parent), "-o",
                                  str(out / (module + ".olean")), str(source)], cwd, lean_env)
                require(not re.search(r"\b(?:error|warning):", log), module + " emitted diagnostics")
        audit = out / "Audit.lean"
        audit.write_text("\n".join("import " + m for m in modules) + "\n" +
                         "\n".join("#print axioms " + n for n in names) + "\n")
        record["axioms"] = check_axioms(run("axioms", [lean, str(audit)], cwd, lean_env), names)
        require(before == {str(p.relative_to(ROOT)): digest(p) for p in inputs},
                "Inputs changed during verification")
        record["status"] = "passed"
    except Exception as exc:
        record.update(status="failed", error=str(exc))
    finally:
        record["finished_utc"] = datetime.now(timezone.utc).isoformat()
        save()
    print(json.dumps(dict(status=record["status"], record=str(record_path),
                         audited_endpoints=len(record.get("axioms", [])),
                         mass_gap_proved=False)))
    return 0 if record["status"] == "passed" else 1


if __name__ == "__main__":
    raise SystemExit(main())
