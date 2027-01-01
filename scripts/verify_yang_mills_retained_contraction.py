#!/usr/bin/env python3
"""Replay finite-cutoff retained-response estimates; never certify a mass gap."""
from __future__ import annotations

from datetime import datetime, timezone
import json
from pathlib import Path
import re
import subprocess

from verify_external_yang_mills import check_axioms, digest, require

ROOT = Path(__file__).resolve().parents[1]
PREFIX = "UnifiedTheory.Clay.YangMills."
ENDPOINTS = {
    "GibbsResponseContraction": [
        "total_variance", "fiber_center_comparison", "variance_le_removed",
        "retained_variance_contraction", "contraction_factor_range",
    ],
    "WilsonRetainedBlockContraction": [
        "blockAction_continuous", "blockAction_oscillation", "block_coordinates_preserving",
        "block_marginal_eq_map", "block_source_variance", "retained_variance_contraction",
        "supported_response_contraction", "su2_retained_variance_contraction",
        "fixed_block_factor_tendsto_one",
    ],
    "SU2PlaquetteResponseContraction": [
        "basis_staple_norm", "fiber_variance_lower", "removed_variance_lower",
        "plaquette_variance_upper", "retained_plaquette_contraction", "contraction_factor_range",
    ],
    "WilsonSecondResponseContraction": [
        "first_continuous", "first_supported", "secondLaw_eq_map",
        "second_variance_contraction", "second_variance_eighteen",
        "first_variance_le_original", "two_step_variance_bound",
    ],
    "WilsonSingletonResponseBridge": [
        "singleton_integral", "singleton_assemble", "first_singleton_eq",
        "first_singleton_variance", "covariance_self_eq_variance",
        "first_singleton_contraction", "two_step_compounded_contraction",
    ],
    "ResponseLossIteration": [
        "envelope_succ", "envelope_nonneg", "envelope_lower_sum", "loss_sum_bound",
        "envelope_positive_floor", "envelope_not_tendsto_zero", "strict_step",
        "exponential_cost_step", "wilson_cost_envelope_not_vanishing",
    ],
    "WilsonRetainedSmallRotation": [
        "action_chord", "splitAction_chord", "integratedWeight_chord", "evolvedAction_chord",
        "linkAction_chord", "linkDensity_chord", "rotation_chord", "linkDensity_small_rotation",
        "linkLaw_integral", "rotated_integral_le", "rotation_energy_le_variance",
        "small_rotation_energy",
    ],
    "SU2NonlinearResponseRotation": [
        "radial_mean_monotone", "path_coordinates", "path_norm_square", "path_norm_bounds",
        "path_inner", "sine_lower", "projection_deficit", "mean_six_lower", "response_at_zero",
        "response_even", "response_deriv_zero", "response_hasDerivAt_zero",
        "aligned_response_lower", "coupling_scale_lower",
        "balanced_target_flat",
    ],
    "SU2ResponseAlignment": [
        "slope_nonneg", "radial_increment_lower", "mean_alignment_lower",
        "response_alignment_lower", "basis_source_constant", "conditional_plaquette_alignment",
        "alignment_energy_identity", "conditional_energy_lower", "conditional_minimum",
        "minimum_forces_alignment",
    ],
    "SU2MeanTaylor": [
        "probe_bound", "mean_bound", "mean_difference", "covariance_difference",
        "mean_taylor", "gradient_inner", "gradient_norm_lower", "gradient_taylor",
    ],
    "QuaternionPairedRotation": [
        "common_tangent", "projection_square", "projection_orthogonal", "unit_gradient_tangent",
        "three_projections_pair", "gradient_dichotomy", "move_norm", "move_distance",
        "deficit_upper", "paired_displacement", "paired_distance",
    ],
    "QuaternionResponseWitness": [
        "linear_detection", "single_direction", "paired_direction", "exists_witness",
    ],
    "SU2PairedResponseWitness": [
        "constants_positive", "scale_coupling_bound", "scale_conditions", "amplitude_identity",
        "amplitude_polynomial", "response_taylor", "response_gradient_lower",
        "mean_response_witness", "unit_realization", "unit_response_witness",
        "selectable_ne_target", "selectable_injective", "six_staple_witness",
        "response_lipschitz", "patch_radius_positive", "patch_radius_polynomial", "centered_patch",
    ],
    "WilsonStapleSpokes": [
        "transverse_ne", "transverse_injective", "forward_change_forward",
        "backward_change_forward", "backward_change_backward", "forward_change_backward",
        "active_change", "passive_change", "stapleSum_active",
        "stapleSum_change", "change_other", "change_central",
        "chord_mul_right", "chord_mul_left", "replacement_chord",
        "change_chord", "change_action_cost",
    ],
    "WilsonLatticeResponseWitness": [
        "target_mem", "target_staple", "response_change",
        "lattice_witness", "step_local", "short_path_local",
        "step_action_cost", "short_path_action_cost", "response_eq_conditional",
        "exteriorConfig_exteriorOf", "conditional_witness", "incident_target",
        "conditional_witness_incident",
    ],
    "WilsonWitnessMarginalCost": [
        "spokeSet_card", "central_not_spokeSet", "step_outside_spokeSet",
        "short_path_outside_spokeSet", "singleton_spokes_retained", "step_evolved_cost",
        "short_path_evolved_cost", "evolved_witness", "weight_ratio",
        "singleton_weight_witness", "conditional_weight_witness",
    ],
    "SU2HaarChordBall": [
        "representation_continuous", "chord_square", "nearIdentity_chord",
        "ball_measurable", "identity_ball_mass", "ball_mass",
        "box_measurable", "box_mass",
    ],
    "GibbsPeakPatch": [
        "peak_partition", "patch_numerator", "centered_lower",
        "variance_lower",
    ],
    "WilsonSpokeContinuity": [
        "replacement_adjusted", "replace_eq_change", "adjusted_chord",
        "response_replace_chord", "response_coordinate_chord",
    ],
    "SU2ProductPatch": [
        "global_bound", "continuous_of_coordinate", "box_measurable",
        "box_mass", "box_variation",
    ],
    "WilsonSpokeFiber": [
        "block_card", "retained_full", "fiberAction_eq",
        "fullConfig_inside", "fullConfig_coordinate", "fiberAction_continuous",
        "fiberAction_coordinate", "fiberResponse_coordinate", "fiberResponse_continuous",
        "fullConfig_reconstruct", "fiber_witness",
    ],
    "SU2PeakVariance": [
        "gridFloor_pos", "far_endpoint", "centered_lower",
        "variance_lower",
    ],
    "WilsonSpokeVariance": [
        "signalConstant_pos", "polynomialConstant_pos", "varianceFloor_pos",
        "amplitude_le_one", "amplitude_lower", "gridSize_properties",
        "gridFloor_polynomial", "fiber_centered_lower", "fiber_variance_lower",
        "singleton_response_eq", "singleton_first_variance_lower",
    ],
    "QuaternionTwoRotation": [
        "common_tangent_three", "sum_or_difference", "gradient_trichotomy",
        "rotate_orthogonal", "null_pair_rotation",
    ],
    "QuaternionTwoResponseWitness": [
        "single_linear_direction", "single_absolute", "exists_witness",
    ],
    "SU2TwoResponseWitness": [
        "amplitude_pos", "amplitude_identity", "amplitude_polynomial",
        "mean_response_witness", "unit_response_witness", "six_staple_witness",
    ],
    "SU2TiltMixtureVariance": [
        "action_continuous", "probe_continuous", "fiber_law", "tilt_variance_eq",
        "tilt_centered_lower", "centered_lower", "variance_lower",
        "mean_direction_hasDerivAt", "mean_direction_lower",
    ],
    "SU2CoupledMeanTaylor": [
        "law_probability", "mean_bound", "expectation_difference", "mean_difference",
        "covariance_difference", "mean_direction_hasDerivAt", "mean_taylor",
        "gradient_inner", "gradient_taylor", "gradient_norm_lower",
    ],
    "SU2MovingProbeObstruction": [
        "action_continuous", "bond_continuous", "coupled_action_eq", "fiber_law",
        "fiber_mean", "mean_constant", "mean_direction_zero", "bond_centered_lower",
        "bond_variance_pos", "no_variance_sensitivity", "coupling_separation",
    ],
    "SU2CoupledResponseWitness": [
        "response_taylor", "response_gradient_lower",
        "mean_response_witness", "unit_response_witness",
    ],
    "WilsonMiddleBoundary": [
        "level_backward", "level_step", "two_ne_zero", "backward_ne_step", "double_backward_ne",
        "double_backward_ne_backward", "backward_injective", "plane_same_transverse",
        "central_only", "middle_star_excludes", "forward_change", "backward_change",
        "stapleSum_change", "replacement_chord",
    ],
    "WilsonOutgoingStarModel": [
        "outgoing_selected", "outgoing_other", "full_central", "full_neighbor", "full_continuous",
        "neighbors_continuous", "full_eq_replace", "backward_full", "stapleSum_split", "action_eq",
        "field_bound", "neighborField_continuous", "outerAction_eq", "outerAction_continuous",
        "target_eq",
    ],
    "WilsonStarBoundaryTransport": [
        "replacement_outgoing", "outgoing_change", "neighbors_change", "neighborField_change",
        "field_change", "neighbors_same_on_middle_star", "action_increment_neighbors",
        "outerAction_change",
    ],
    "WilsonStarResponse": [
        "jointAction_continuous", "response_eq_model", "model_law_change", "modelResponse_change",
        "response_change", "response_two_changes", "two_link_witness",
    ],
    "WilsonStarConditionalBridge": [
        "mem_outgoingLinks", "outgoingLinks_card", "insideEquiv_apply", "jointEquiv_preserving",
        "assemble_joint", "retainedSource_eq",
    ],
    "WilsonStarWitnessCost": [
        "change_other", "change_chord", "middle_survives", "controlling_planes",
        "change_evolved_cost", "two_changes_evolved_cost", "two_changes_outside",
        "retained_witness",
    ],
    "WilsonStarResponseContinuity": [
        "replacement_adjusted", "adjusted_chord", "model_lipschitz", "response_replace_chord",
        "response_coordinate_chord", "response_continuous",
    ],
    "SU2TwoPeakVariance": [
        "gridFloor_pos", "far_endpoint", "centered_lower",
        "variance_lower",
    ],
    "WilsonStarFiber": [
        "controllerSet_card", "controllers_retained", "block_card",
        "retained_full", "fiberAction_eq", "fullConfig_inside",
        "fullConfig_coordinate", "fiberAction_continuous", "fiberAction_coordinate",
        "fiberResponse_coordinate", "fiberResponse_continuous", "fullConfig_reconstruct",
        "fiber_witness", "retained_response_eq",
    ],
    "WilsonStarVariance": [
        "signalConstant_pos", "polynomialConstant_pos", "varianceFloor_pos",
        "amplitude_le_one", "amplitude_lower", "gridSize_properties",
        "gridFloor_polynomial", "fiber_centered_lower", "fiber_variance_lower",
        "retained_variance_lower",
    ],
    "WilsonStarContraction": [
        "action_continuous", "input_continuous", "nextLaw_eq_map",
        "removed_lower", "additive_contraction", "retained_variance_upper",
        "fractional_contraction", "factor_range", "source_contraction",
    ],
    "FiniteBlockFlattening": [
        "insideEquiv_left", "insideEquiv_right", "insideEquiv_preserving",
        "assemble_flatten", "outside_projection", "response_flatten",
    ],
    "WilsonStarNestedBridge": [
        "spokeSet_forward", "central_subset", "block_eq_remaining",
        "block_response_flatten", "nested_response_eq", "nested_variance_eq",
        "star_two_step", "three_step_polynomial",
    ],
    "WilsonSixLinkResponse": [
        "outgoing_subset", "block_eq_remaining", "next_response_eq",
        "next_variance_eq", "backward_controller_integrated", "no_retained_backward_controller",
        "forward_leg_integrated", "completedBlock_card", "three_step_polynomial",
    ],
    "WilsonGaugeProbeObstruction": [
        "probe_continuous", "probe_centerFlip", "mixed_moment_zero", "probe_mean_zero",
        "covariance_zero", "source_gaugeInvariant", "no_bare_probe_coercivity",
        "retained_test_pairing", "retainedProbe_continuous", "retained_probe_mean_zero",
        "retained_covariance_zero", "star_variance_pos", "star_no_bare_probe_frame",
    ],
    "WilsonPolynomialResponseContraction": [
        "action_continuous", "input_continuous", "nextLaw_eq_map",
        "removed_lower", "additive_contraction", "first_variance_upper",
        "fractional_contraction", "factor_range", "two_step_polynomial",
    ],
}


def snapshot():
    pending = [ROOT / ((PREFIX + m).replace(".", "/") + ".lean") for m in ENDPOINTS]
    paths = set()
    while pending:
        path = pending.pop()
        if path in paths:
            continue
        paths.add(path)
        for module in re.findall(r"^import\s+(\S+)", path.read_text(), re.M):
            dependency = ROOT / (module.replace(".", "/") + ".lean")
            if dependency.exists():
                pending.append(dependency)
    paths.update([
        Path(__file__).resolve(), ROOT / "scripts/verify_external_yang_mills.py",
        ROOT / "lean-toolchain", ROOT / "lake-manifest.json",
    ])
    for name in ["lakefile.lean", "lakefile.toml"]:
        if (ROOT / name).exists():
            paths.add(ROOT / name)
    return {str(p.relative_to(ROOT)): digest(p) for p in sorted(paths)}


def save(path, value):
    tmp = path.with_suffix(path.suffix + ".tmp")
    tmp.write_text(json.dumps(value, indent=2) + "\n")
    tmp.replace(path)


def main():
    stamp = datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%S.%fZ")
    run = ROOT / "tmp/ym-retained-contraction-runs" / stamp
    run.mkdir(parents=True)
    before = snapshot()
    record = {
        "schema_version": 1, "started_at": stamp, "status": "running",
        "mass_gap_proved": False, "spatial_decay_proved": False,
        "continuum_uniform_contraction_proved": False,
        "scope": "Finite compact Gibbs and actual periodic Wilson retained-response variance estimates",
        "block_rate": "1-exp(-24*abs(beta)*card(T))",
        "incident_plaquette_rate": "1-exp(-100)/(4*(1+12*beta)^2), beta>=0",
        "second_response_block_rate": "1-exp(-432*abs(beta)); integrates the proved support of at most 18 links",
        "second_response_rate": "1-c/(4*beta^206); singleton first elimination then three controlling spokes, beta>=1",
        "two_step_block_rate": "(1-exp(-432*beta))*(1-exp(-100)/(4*(1+12*beta)^2)), beta>=0",
        "two_step_rate": "(1-c/(4*beta^206))*(1-exp(-100)/(4*(1+12*beta)^2)), beta>=1",
        "small_rotation": {
            "effective_action_chord_cost": "12*abs(beta)*chord, after arbitrary elimination, n>1",
            "conditional_rotation_energy": "at most 2*(exp(24)+1)*conditional_variance when abs(beta*t)<=1",
            "scope": "True evolved conditional law; no nonlinear frame lower bound is assumed or concluded",
        },
        "nonlinear_response_shape": {
            "aligned_path": "R_beta(t)-R_beta(0)>=t^2/48, beta>=1 and 0<=t<=1",
            "aligned_path_scale": "t=1/(beta+1) gives at least 1/(48*(beta+1)^2)",
            "global_penalty": "R-Rmin >= beta*exp(-100)/(2*(1+12*beta)^2)*sum_a(norm(staple_a-target)^2)",
            "global_scope": "Actual first one-link incident-plaquette response, every exterior, beta>=0",
            "rigidity": "At beta>0, equality with Rmin=2-2*axisMean(12*beta) forces all six staples to align",
            "remaining_obligation": "Control the further nonlinear response class for repeated integration",
        },
        "uniform_local_response_witness": {
            "scope": "Exact six-staple Haar response, every unit-staple configuration, beta>=1",
            "constant": "k=exp(-100)/4",
            "rotation_scale": "t=k/(384*beta*(1+12*beta)^2); beta*t<=1",
            "moves": "One or two of three selectable non-target unit staples; each chord at most 2*t",
            "signal": "delta=k^3/(384^2*beta*(1+12*beta)^6)",
            "polynomial_signal": "delta>=k^3/(384^2*13^6*beta^7)",
            "patch_radius": "delta/(16*beta)>=k^3/(16*384^2*13^6*beta^8)",
            "patch_statement": "For any scalar center, one endpoint has response distance at least delta/4 throughout its field-space patch",
            "selection": "May depend on the configuration; no Haar-preserving adaptive map is claimed",
            "remaining_obligation": "Extend the proved second-step fractional loss to later nonlinear responses",
        },
        "lattice_link_witness": {
            "scope": "All directions, all six incident target plaquettes, every exterior, n>1 and beta>=1",
            "realization": "One or two actual transverse links among three available spokes; each step has exactly the staple chord",
            "locality": "At most two changed links; central link and all opposite staples unchanged; all other spokes may remain fixed",
            "source_bridge": "Exact equality to the normalized Wilson conditional plaquette source",
            "action_cost": "At most 48*abs(beta)*t<=48 along the witness",
            "evolved_cost": "The same bound after arbitrary finite elimination if all three controlling spokes survive",
            "singleton_case": "All three spokes automatically survive the first central-link elimination",
            "true_marginal_weight_ratio": "Integrated Wilson weight at the witness is at least exp(-48) times its starting value",
            "scope_warning": "For additional eliminations the cost theorem does not assert preservation of the original response",
        },
        "haar_chord_neighborhoods": {
            "one_link": "Every SU(2) chord ball of radius 8/K has normalized Haar mass at least (2*K+1)^(-8), K positive integer",
            "three_links": "Every three-coordinate product of these balls has product Haar mass at least (2*K+1)^(-24)",
            "method": "Constructed quaternion matrix representation, finite partition, and fixed Haar translations",
            "application": "Combined with local action and response bounds using a conditional density maximum",
            "normalized_wilson_patch_integral_proved": True,
        },
        "polynomial_second_step": {
            "scope": "Periodic finite SU(2), n>1, beta>=1, singleton first link incident to the target plaquette; second block is three opposite transverse spokes",
            "constant": "c0=(exp(-100)/4)^3/(384^2*13^6); c=exp(-49)*c0^26/(16*1536^24)>0",
            "grid": "K=ceil(384*beta/delta), delta=amplitude(beta)",
            "normalized_patch_bound": "exp(-49)*delta^2/(16*(2*K+1)^24), centered at any scalar",
            "conditional_variance_floor": "v(beta)=c/beta^206, uniform in every exterior and lattice volume",
            "law": "Existing blockAction after actual first-link integration; Haar is used only as the reference measure",
            "averaged_variance_removed": "At least v(beta) under the true retained law",
            "additive_contraction": "Var(R2)<=Var(R1)-v(beta)",
            "fractional_contraction": "Var(R2)<=(1-v(beta)/4)*Var(R1), factor in [0,1)",
            "two_step_contraction": "Var(R2)<=(1-v(beta)/4)*(1-exp(-100)/(4*(1+12*beta)^2))*Var(Fp)",
            "measure_identification": "The second law is the explicit pushforward of the original interacting Wilson probability",
            "method": "Choose the action minimum in each three-link fiber, use the pointwise witness, preserve separation on a Haar box, and bound the partition by its peak",
            "arbitrary_depth_proved": False,
            "remaining_obligations": "Control the further nonlinear response class, repeated spatial decay, physical-time identification, and continuum limit",
        },
        "coupled_two_staple_witness": {
            "scope": "Central unit quaternion jointly integrated with arbitrary compact neighbors; normalized Gibbs density proportional to exp(-C(y)+2*beta*inner(q,S(y)+H))",
            "assumptions": "Continuous C,S; probability reference for neighbors; unit target B; norm(S(y)+H)<=6 for every y at the initial H; beta>=1",
            "neighbor_coupling": "No independence, oscillation bound, or smallness assumption on C",
            "covariance_floor": "Var(inner(q,B))>=k*norm(B)^2/(1+12*beta)^2, k=exp(-100)/4",
            "taylor_bound": "Mean remainder at H in direction D is at most 12*beta^2*norm(B)*norm(D)^2",
            "response_gradient_floor": "norm(grad_H(2-2*mean(inner(q,B))))>=4*beta*k/(1+12*beta)^2 for unit B",
            "rotation_scale": "t=k/(384*beta*(1+12*beta)^2)",
            "moves": "Two selectable unit staples, each replacement chord<=4*t; their changes add to H",
            "signal": "delta2=k^4/(384^3*beta^2*(1+12*beta)^8)",
            "polynomial_signal": "delta2>=k^4/(384^3*13^8*beta^10)",
            "mechanism": "If radial projections oppose, rotate the pair preserving its sum, then use a new tangent with a smaller final move",
            "analytic_bounds_assumed": False,
            "four_link_wilson_response_identified": True,
            "two_boundary_link_realization_proved": True,
            "post_star_variance_loss_proved": True,
            "prior_three_step_compounded_rate_proved": True,
            "remaining_obligations": "Establish repeatable relative control of later normalized responses; the current center has no remaining external non-target backward controller after the third step",
        },
        "four_link_wilson_boundary_witness": {
            "scope": "Actual periodic finite SU(2) Wilson action, n>2, beta>=1, all directions and every backward target incident to the central link",
            "integrated_block": "All four outgoing links at x; exact product Haar coordinates split into three neighbors and the central quaternion",
            "model_identification": "Literal Wilson action equals C(y)-2*beta*inner(q,S(y)+H); actual target equals 2-2*inner(q,B); norm(S(y)+H)<=6 is proved",
            "source_identification": "Haar-preserving coordinate equivalence identifies the normalized joint integral with the standard retainedSource for outgoingLinks(x), whose cardinality is four",
            "boundary_geometry": "Each non-target backward middle parallel link (x-e_nu,mu) shares no plaquette with the other three outgoing links",
            "field_transport": "A middle-link replacement realizes any chosen unit staple; its link chord equals the staple chord; the neighbor field is unchanged",
            "outer_action_transport": "The entire outer action changes by a scalar independent of the integrated neighbors; it cancels from the normalized model law at every external H",
            "signal": "delta2>=k^4/(384^3*13^8*beta^10), k=exp(-100)/4",
            "locality": "At most two non-target middle parallel links change; both survive the four-link integration",
            "evolved_action_cost": "At most 96 under the exact four-link marginal; the single-update bound also holds after arbitrary prior elimination retaining that link",
            "response_chord_bound": "At most 4*beta times the chord of either non-target controlling link, for arbitrary replacement values",
            "post_star_variance_loss_proved": True,
            "prior_three_step_compounded_rate_proved": True,
            "scope_warning": "The post-star contraction is now compounded with the earlier two-step rate through an exact normalized tower identity. Arbitrary-depth closure and heat-time decay remain open",
        },
        "polynomial_post_star_step": {
            "scope": "Actual periodic SU(2) Wilson law, n>2, beta>=1, every backward target incident to the central link",
            "initial_block": "All four outgoing links at x",
            "next_block": "Exactly the two non-target backward middle parallel links; both remain after the initial integration",
            "constant": "d=(exp(-100)/4)^4/(384^3*13^8); c_star=exp(-97)*d^18/(16*1024^16)>0",
            "grid": "K=ceil(256*beta/delta2), with delta2 the proved two-link response amplitude",
            "normalized_patch_bound": "exp(-97)*delta2^2/(16*(2*K+1)^16), centered at any scalar",
            "conditional_variance_floor": "v_star(beta)=c_star/beta^196, uniform in every exterior and lattice volume",
            "law": "Normalized two-link conditional of the actual four-link evolved Wilson action, including all generated interactions",
            "averaged_variance_removed": "At least v_star(beta) under the true exterior marginal",
            "additive_contraction": "Var(R_next)<=Var(R_star)-v_star(beta)",
            "fractional_contraction": "Var(R_next)<=(1-v_star(beta)/4)*Var(R_star), factor in [0,1)",
            "source_contraction": "Var(R_next)<=(1-v_star(beta)/4)*Var(Fp)",
            "measure_identification": "The resulting law is explicitly the original Wilson law pushed forward through both retained-coordinate maps",
            "normalized_patch_integral_proved": True,
            "averaged_variance_loss_proved": True,
            "prior_three_step_compounded_rate_proved": True,
            "arbitrary_depth_proved": False,
            "remaining_obligations": "Control later responses relative to their variance after the available central boundary controllers have been integrated; establish spatial, physical-time, and continuum bridges",
        },
        "three_step_compounded": {
            "scope": "Actual periodic SU(2) Wilson law, n>2, beta>=1, every backward target at the selected central link",
            "blocks": "Central singleton, three other outgoing links, then two non-target backward middle parallel links",
            "total_integrated_links": 6,
            "coordinate_identity": "Measure-preserving sum/product equivalence proves normalized successive block integration equals integration over the union",
            "source_identity": "The prior nested R2 source equals the four-link retained source; the post-star source equals the standard retainedSource for the six-link union",
            "variance_identity": "Each equality is transported under the corresponding actual pushforward of the original Wilson law",
            "rate": "(1-v_star(beta)/4)*(1-v_second(beta)/4)*(1-exp(-100)/(4*(1+12*beta)^2))",
            "v_second": "exp(-49)*d_second^26/(16*1536^24*beta^206), d_second=(exp(-100)/4)^3/(384^2*13^6)",
            "v_star": "exp(-97)*d_star^18/(16*1024^16*beta^196), d_star=(exp(-100)/4)^4/(384^3*13^8)",
            "statement": "Variance of the six-link retained source is at most the product rate times the original plaquette variance",
            "fourth_step_geometry": "Every non-target backward middle controller is in the integrated six-link union; every forward staple contains an integrated outgoing leg",
            "fixed_center_controller_exhaustion_proved": True,
            "scope_warning": "This excludes direct reuse of the same external two-staple witness at this center; it is not an obstruction to every possible mass-gap proof",
            "arbitrary_depth_proved": False,
        },
        "moving_probe_obstruction": {
            "scope": "Exact normalized two-quaternion compact Gibbs model, not asserted to be a Wilson marginal",
            "action": "A(q,y)=-2*beta*inner(q,a*y+H), product Haar reference; observable F(q,y)=inner(q,y)",
            "normalized_mean": "E[F]=axisMean(2*beta*a), independent of every external field H",
            "positive_variance": "At a=1 and beta>=0, Var(F)>=k/(1+12*beta)^2>0, k=exp(-100)/4",
            "nonconstant_family": "For beta>=1, E_at_a=1[F]-E_at_a=0[F]>=1/4",
            "excluded_inference": "Positive variance of an arbitrary neighbor-dependent probe does not force a nonzero response gradient in H",
            "scope_warning": "Does not refute a relative contraction estimate for the retained response, Wilson-specific mixed-covariance bounds, or a mass gap",
        },
        "wilson_bare_probe_obstruction": {
            "scope": "Actual periodic SU(2) Wilson law; every non-self edge, every coupling, and every eliminated finite link set",
            "symmetry": "A local center gauge transformation preserves the normalized Wilson law and gauge-invariant source while reversing a bare link linear probe",
            "identity": "Cov(R_S,inner(U_e,D))=0 under the true retained marginal for every retained edge e with distinct endpoints and fixed quaternion D",
            "source_class": "R_S is the normalized retained response of any real linear combination of plaquette sources",
            "tower": "Pairing R_S with any continuous retained test equals pairing the original source with its pullback under the original Wilson law",
            "nonvacuous_example": "For n>2 and beta>=1 the four-outgoing-link retained backward plaquette has strictly positive variance",
            "excluded_frame": "No positive constant times this retained variance is bounded by the sum over retained edges of squared averaged covariances with fixed bare link probes",
            "scope_warning": "Averaged bare-link covariance is different from conditional rotation energy or a gauge-invariant or configuration-dependent boundary probe. Those alternatives and the mass gap remain open",
        },
        "scalar_iteration_barrier": {
            "envelope": "product_{j=0}^{k-1}(1-r^(j+1))",
            "proved_floor": "2/3 for every k when 0<=r<=1/4",
            "scope": "Counterexample to decay from summably small step losses, not a Yang-Mills law",
        },
        "limitations": [
            "The generic oscillation-only block comparison assumes its source is supported in T; the new three-spoke proof uses a conditional fluctuation floor instead.",
            "The block estimate permits arbitrary prior elimination; its rate depends on beta and card(T).",
            "The polynomial second-step estimate starts with a singleton elimination incident to one plaquette, beta>=1.",
            "The first nonlinear response has proved support of at most 18 links after an independent block.",
            "The second integration need not be independent and is tied to the original Wilson probability.",
            "No polynomial or uniform fractional loss at arbitrary depth is proved.",
            "The three finite contractions are compounded under the exact Wilson law. Arbitrary-depth iteration remains open, and the current central non-target backward controllers have all been integrated.",
            "The fixed-target gradient floor cannot be extended to arbitrary neighbor-dependent probes; an exact compact Gibbs counterexample is checked.",
            "Under actual Wilson marginals, fixed bare single-link probes have zero averaged covariance with retained plaquette responses, including a response with proved positive variance. This does not exclude conditional or gauge-invariant response controls.",
            "The global alignment penalty measures response above its aligned value, not variance around its mean.",
            "The aligned-path finite difference is not a uniform all-exterior rotation frame bound.",
            "The uniform pointwise witness is realized by actual link changes; the selection is adaptive and not an averaged frame.",
            "The normalized patch estimates prove finite-block variance losses, not decay at arbitrary separation. A fixed positive additive loss cannot persist indefinitely as the variance decreases.",
            "The scalar growing-block counterexample concerns the comparison envelope, not YM correlations.",
            "These conditional integrations are not identified with physical heat-time evolution.",
        ],
        "run_directory": str(run.relative_to(ROOT)), "source_sha256": before,
        "commands": [],
    }
    save(run / "result.json", record)

    def command(label, argv):
        with (run / (label + ".log")).open("w") as log:
            proc = subprocess.run(argv, cwd=ROOT, stdout=log, stderr=subprocess.STDOUT)
        output = (run / (label + ".log")).read_text()
        record["commands"].append({"label": label, "argv": argv, "exit_code": proc.returncode})
        require(proc.returncode == 0, label + " failed; inspect " + str(run))
        require(not re.search(r"^.*\berror:", output, re.M), label + " reported an error")
        return output

    try:
        record["lean_version"] = command("version", ["lake", "env", "lean", "--version"]).strip()
        require("version 4.28.0" in record["lean_version"], "Unexpected Lean toolchain")
        build = command("build", ["lake", "build"] + [PREFIX + m for m in ENDPOINTS])
        for module in ENDPOINTS:
            require(not re.search(r"warning:.*[/\\]" + module + r"\.lean:", build),
                    "New module emitted a warning: " + module)
        names = [PREFIX + m + "." + n for m, ns in ENDPOINTS.items() for n in ns]
        audit = run / "Audit.lean"
        audit.write_text("\n".join("import " + PREFIX + m for m in ENDPOINTS) + "\n" +
                         "\n".join("#print axioms " + n for n in names) + "\n")
        axioms = command("axioms", ["lake", "env", "lean", str(audit)])
        require("warning:" not in axioms, "Axiom replay emitted a warning")
        record["axiom_endpoints"] = check_axioms(axioms, names)
        require(snapshot() == before, "An input changed during verification")
        record["endpoint_count"] = len(names)
        record["evidence_sha256"] = {
            str(p.relative_to(ROOT)): digest(p)
            for p in sorted(run.iterdir()) if p.name != "result.json"
        }
        record["status"] = "passed"
    except Exception as exc:
        record["status"] = "failed"
        record["error"] = str(exc)
        raise
    finally:
        record["finished_at"] = datetime.now(timezone.utc).isoformat()
        save(run / "result.json", record)
    save(ROOT / "data/yang_mills_retained_contraction_verification.json", record)
    print(json.dumps({k: record[k] for k in [
        "status", "endpoint_count", "run_directory", "mass_gap_proved", "spatial_decay_proved",
    ]}, indent=2))


if __name__ == "__main__":
    main()
