"""Replay the invariant-return finite diagnostics and Lean audits."""
import argparse
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
MODELS = (
    "stationary_reflection_checks",
    "signed_vacuum_determinant",
    "bridge_sign_tests",
    "bridge_sample_size",
    "rare_bridge_cuts",
    "local_message_checks",
    "midpoint_checks",
    "disclosure_checks",
    "wave_cone_checks",
    "link_resolvent_checks",
    "ball_response_checks",
    "shell_resampling_checks",
    "critical_wilson_checks",
    "growing_charge_checks",
    "boundary_cooling_checks",
    "rotation_current_checks",
    "path_rigidity_checks",
    "transported_score_checks",
    "endpoint_response_checks",
    "winding_band_checks",
    "ninth_level_checks",
    "twist_pair_checks",
    "twist_cube_checks",
    "quotient_overlap_checks",
    "band_information_checks",
    "planar_gauge_checks",
    "gauge_moment_checks",
    "flux_area_checks",
    "thermal_edge_checks",
    "half_shift_models",
    "spatial_interpolation_checks",
    "magnetic_shift_checks",
    "neutral_product_models",
    "shifted_neutral_checks",
    "bulk_mirror_checks",
    "short_rotation_checks",
    "second_price_checks",
    "price_diagrams",
    "charged_force_checks",
    "affine_arm_checks",
    "paired_gauge_checks",
    "symmetric_color_checks",
    "selected_screw_checks",
    "cylinder_rank_checks",
    "thermal_rate_checks",
    "static_orbit_checks",
    "pair_response_checks",
    "rooted_frame_checks",
    "middle_cut_checks",
    "kinetic_spin_checks",
    "clock_flow_checks",
    "periodic_clock_checks",
    "three_quarter_checks",
    "cell_response_checks",
    "link_row_checks",
    "two_heat_checks",
    "midpoint_transfer_checks",
    "radial_walk_checks",
    "returning_source_checks",
    "exchange_direction_checks",
    "sum_chain_checks",
    "interior_second_checks",
    "neutral_window_checks",
    "bulk_neutral_checks",
    "clock_cone_checks",
    "clock_shell_checks",
    "clock_mass_checks",
    "mellin_clock_checks",
    "scalar_clock_checks",
    "chart_row_checks",
    "wide_force_checks",
    "window_power_checks",
    "patch_iteration_checks",
    "path_insertion_checks",
    "comparable_force_checks",
    "log_square_checks",
    "sublinear_power_checks",
    "primitive_gauge_checks",
    "coarse_frame_checks",
    "chart_assembly_checks",
    "chart_scale_checks",
    "shared_path_checks",
    "suffix_expansion_checks",
    "superlinear_power_checks",
    "long_log_checks",
    "smooth_shell_checks",
    "transverse_score_checks",
    "future_test_checks",
    "flat_shift_checks",
    "running_power_checks",
    "polynomial_flow_checks",
    "color_gram_checks",
    "free_slot_checks",
    "flow_order_checks",
    "oscillation_checks",
    "primitive_recovery_checks",
    "longer_energy_checks",
    "regulated_gauge_checks",
    "joint_flow_checks",
    "power_induction_checks",
    "low_ghost_checks",
    "joint_future_checks",
    "polynomial_window_checks",
    "order_tree_checks",
    "stretched_tail_checks",
    "stretched_window_checks",
    "past_transport_checks",
    "shell_column_checks",
    "rotation_transport_checks",
    "mirror_pressure_checks",
    "penalized_gram_checks",
    "chart_entropy_checks",
    "critical_stress_checks",
    "screened_riesz_checks",
    "selected_shell_checks",
    "tiled_force_checks",
    "shrinking_ball_checks",
    "parallel_link_checks",
    "chain_bridge_checks",
    "gauge_network_test",
    "tapered_heat_checks",
    "invariant_product_checks",
    "cut_memory_density",
    "gaussian_cut_memory",
    "three_slice_entropy",
    "loop_event_lists",
    "spatial_entropy",
)
AUDITS = (
    "AdaptiveFoldedClocks",
    "FiniteMultiplicityReturn",
    "SparseInvariantReturn",
    "InvariantPersistence",
    "BridgeSampleSize",
    "FiniteBandEstimates",
    "SpatialDeletionBounds",
    "DisclosureEstimates",
    "LinkResolventBounds",
    "BallResponseBounds",
    "ShellResamplingBounds",
    "CriticalWilsonBounds",
    "GrowingChargeBounds",
    "BoundaryCoolingBounds",
    "RotationCurrentBounds",
    "PathRigidityBounds",
    "TransportedScoreBounds",
    "EndpointResponseBounds",
    "WindingBandBounds",
    "TwistCubeBounds",
    "QuotientOverlapBounds",
    "TransverseOverlapBounds",
    "BandInformationBounds",
    "PlanarGaugeBounds",
    "GaugeMomentBounds",
    "FluxAreaBounds",
    "ThermalEdgeBounds",
    "HalfShiftBounds",
    "AlternatingFluxBounds",
    "MagneticShiftBounds",
    "NeutralProductBounds",
    "ShiftedNeutralBounds",
    "BulkMirror",
    "ShortRotation",
    "AffineArmBounds",
    "PairedGaugeBounds",
    "SymmetricColorBounds",
    "SelectedScrewBounds",
    "CylinderRankBounds",
    "ThermalRateBounds",
    "StaticOrbitBounds",
    "PairResponseBounds",
    "RootedFrameBounds",
    "MiddleCutBounds",
    "KineticSpinBounds",
    "ClockFlowBounds",
    "PeriodicClockBounds",
    "ThreeQuarterBounds",
    "CellResponseBounds",
    "LinkRowBounds",
    "TwoHeatBounds",
    "MidpointTransferBounds",
    "RadialWalkBounds",
    "ReturningSourceBounds",
    "ExchangeDirectionBounds",
    "SumChainBounds",
    "InteriorSecondBounds",
    "NeutralWindowBounds",
    "BulkNeutralBounds",
    "ClockConeBounds",
    "ClockShellBounds",
    "ClockMassBounds",
    "MellinClockBounds",
    "ScalarClockBounds",
    "ChartRowBounds",
    "WideForceBounds",
    "WindowPowerBounds",
    "PatchIterationBounds",
    "PathInsertionBounds",
    "ComparableForceBounds",
    "LogSquareBounds",
    "SublinearPowerBounds",
    "PrimitiveGaugeBounds",
    "CoarseFrameBounds",
    "ChartAssemblyBounds",
    "ChartScaleBounds",
    "SharedPathBounds",
    "SuffixExpansionBounds",
    "SuperlinearPowerBounds",
    "LongLogBounds",
    "SmoothShellBounds",
    "TransverseScoreBounds",
    "FutureTestBounds",
    "FlatShiftBounds",
    "RunningPowerBounds",
    "PolynomialFlowBounds",
    "ColorGramBounds",
    "FreeSlotBounds",
    "FlowOrderBounds",
    "OscillationBounds",
    "PrimitiveRecoveryBounds",
    "LongerEnergyBounds",
    "RegulatedGaugeBounds",
    "JointFlowBounds",
    "PowerInductionBounds",
    "LowGhostBounds",
    "JointFutureBounds",
    "PolynomialWindowBounds",
    "OrderTreeBounds",
    "StretchedTailBounds",
    "StretchedWindowBounds",
    "PastTransportBounds",
    "ShellColumnBounds",
    "RotationTransportBounds",
    "MirrorPressureBounds",
    "PenalizedGramBounds",
    "ChartEntropyBounds",
    "CriticalStressBounds",
    "ScreenedRieszBounds",
    "SelectedShellBounds",
    "TiledForceBounds",
    "ShrinkingBallBounds",
    "ParallelLinkBounds",
    "ChainBridgeBounds",
    "GaugeNetworkTest",
    "TaperedHeatBounds",
    "InvariantProductBounds",
    "ThreeSliceEntropy",
    "SpatialEntropyBounds",
)
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def run(args, env):
    proc = subprocess.run(args, cwd=ROOT, capture_output=True, text=True, env=env)
    if proc.returncode:
        raise SystemExit(f"{args} failed\n{proc.stdout}\n{proc.stderr}")
    return proc.stdout + proc.stderr


def verify_lean(env):
    search = [ROOT / ".lake/build/lib/lean"]
    search.extend(sorted((ROOT / ".lake/packages").glob("*/.lake/build/lib/lean")))
    env["LEAN_PATH"] = os.pathsep.join(map(str, search))
    env["LEAN_NUM_THREADS"] = "2"
    print(run(["lean", "--version"], env).strip(), flush=True)
    # Replay the complete proof bodies together with one common import list.
    # No previously compiled project audit module is imported.
    bodies, imports, expected = [], [], []
    for suffix in AUDITS:
        name = "Wilson" + suffix
        ns = "UnifiedTheory.Audit." + name
        src = (ROOT / "UnifiedTheory/Audit" / (name + ".lean")).read_text()
        check = (ROOT / "scripts" / ("Check" + name + ".lean")).read_text()
        names = [ns + "." + x for x in re.findall(r"^theorem (\w+)", src, re.M)]
        if not names or names != re.findall(r"^#print axioms (\S+)", check, re.M):
            raise SystemExit("Audit names out of sync in " + name)
        if re.search(r"\b(?:axiom|sorry|admit|native_decide|unsafe)\b", src):
            raise SystemExit("Unexpected proof shortcut in " + name)
        inc = re.findall(r"^import (\S+)", src, re.M)
        if not inc or any(not i.startswith("Mathlib.") for i in inc):
            raise SystemExit("Unexpected import in " + name)
        for item in inc:
            if item not in imports:
                imports.append(item)
        if src.count("noncomputable section") != 1:
            raise SystemExit("Review section boundaries in " + name)
        bodies.append(re.sub(r"^import .*$", "", src, flags=re.M) + "\nend\n")
        expected.extend(names)
    whole = "".join(f"import {x}\n" for x in imports) + "\n".join(bodies)
    whole += "".join(f"#print axioms {x}\n" for x in expected)
    with tempfile.TemporaryDirectory() as temp:
        replay = Path(temp) / "InvariantReturn.lean"
        replay.write_text(whole)
        out = run(["lean", "-j1", str(replay)], env)
    found = re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^]]*)\]|does not depend on any axioms)", out)
    if [name for name, _ in found] != expected or "warning:" in out:
        raise SystemExit("Review combined audit\n" + out)
    for name, uses in found:
        unexpected = ({x.strip() for x in uses.split(",")} if uses else set()) - ALLOWED
        if unexpected:
            raise SystemExit(f"{name} used {unexpected}")
    print(f"Checked {len(found)} named deductions in {len(AUDITS)} files.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--python-only", action="store_true")
    args = parser.parse_args()
    env = os.environ.copy()
    for key in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "VECLIB_MAXIMUM_THREADS"):
        env[key] = "1"
    for suffix in MODELS:
        name = "wilson_" + suffix
        got = run([sys.executable, "-B", f"scripts/{name}.py"], env)
        if got.strip() != (ROOT / f"data/{name}.json").read_text().strip():
            raise SystemExit("Record mismatch in " + name)
        print("Matched", name, flush=True)
    if not args.python_only:
        verify_lean(env)
    print("Scope is finite models and selected inequalities. No Wilson gap certified.")


if __name__ == "__main__":
    main()
