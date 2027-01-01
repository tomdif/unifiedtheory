#!/usr/bin/env python3
"""Replay geometric, pushed-law, and separated covariance bounds against pinned YM code.

Rebuilds the complete upstream YM import closure of RG.Block, Wilson.Symmetry, Branch.Pick, and UV_STRESS.Insides
in an isolated object directory, then the seventy-six proof modules. Mathlib and Lean
use their pinned installed builds. Audits exactly 1016 endpoints and records source/object
hashes. This is not a construction replay or a mass-gap certificate.
"""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
import json
import os
from pathlib import Path
import re
import subprocess

from verify_external_yang_mills import PINS, check_axioms, digest, require

ROOT = Path(__file__).resolve().parents[1]
PREFIX = "UnifiedTheory.Clay.YangMills."
ENDPOINTS = {
    "FiniteFrameAlignment": ["diameter_bound"],
    "ExternalFrameAlignment": [
        "distance_nonneg", "distance_symm", "distance_triangle", "distance_sq_triangle",
        "transport_compare", "average_const", "average_mono", "average_add", "average_mul",
        "pairEnergy_nonneg", "pairEnergy_diag", "pair_compare", "array_row_change",
        "local_comparison", "minimizing_diameter", "score_left", "minimizing_global",
        "energy_score", "minimizing_axial_bound", "selected_axial_bound", "frame_axial_bound",
    ],
    "ExternalPredictorAlignment": [
        "distance_right", "distance_left", "distance_inverse", "connector_perturbation",
        "squared_bond_energy", "best_squared_bound", "best_bound", "predict_weighted_squared_bound",
        "predict_bound", "connector_axial_bound",
        "prediction_axial_bound", "prediction_weighted_squared_bound",
    ],
    "ExternalFrameTransportControl": [
        "minimizing_reference_bound", "fallback_relative", "frame_reference_bound",
        "axial_via_gauge", "routeEnergy_gauge", "routeEnergy_nonneg", "routeEnergy_continuous",
        "transport_sq_le_energy", "transport_le_radius", "frame_transport_bound",
        "frame_transport_squared", "connector_transport_squared", "prediction_transport_weighted",
        "outer_tail_of_square_control", "wilson_frame_tail", "wilson_uniform_frame_tail",
    ],
    "ExternalRoutePlaquetteControl": [
        "projection_add", "projection_vec", "projection_nonneg", "stop_projection", "opposite_mem",
        "stop_shift", "stop_cancel_across", "faceCost_nonneg", "swap_distance", "swap_tail_distance",
        "oriented_self", "swap_fill", "move_fill", "travel_cancel", "closed_fill",
        "squaredFaceCost_nonneg", "squaredFaceCost_continuous", "faceCost_squared_le",
        "closed_squared_fill", "squaredFaceCost_torus_integrable", "squaredFaceCost_moment",
        "wilson_closed_loop_moment", "routeLoop_closed", "routeLoop_value", "axisRoute_length_le",
        "patch_route_length", "routeLoop_length", "routeGeometry_nonneg", "routeGeometry_le",
        "wilson_route_energy_moment", "wilson_frame_tail_of_plaquettes",
    ],
    "ExternalWilsonPlaquetteMoments": [
        "chordBall_open", "ballMass_pos", "ballMass_le_one", "volume_pos", "edge_card",
        "face_card", "tube_measurable", "tube_mass", "travel_chord_le_length", "tube_energy",
        "tube_partition_lower", "real_integral_formula", "reciprocal_partition", "expected_action_le",
        "expected_action_bound", "read_translate", "travel_translate", "face_translate",
        "integral_translate", "face_mean_translation", "face_mean_le_total", "plaquette_moment_bound",
        "ballMass_log_nonpos", "plaquetteEnvelope_nonneg", "plaquetteEnvelope_uniform_small",
        "scaledEnvelope_uniform_small", "plaquette_moment_uniform_small", "closed_loop_moment_bound",
        "closed_loop_moment_uniform_small", "route_energy_moment_bound", "route_energy_moment_uniform_small",
        "frame_tail_bound", "frame_tail_uniform_small",
    ],
    "ExternalWilsonConnectorMoments": [
        "blockWalk_stop", "connectorLoop_closed", "blockLength_le_radius", "connectorLoop_length",
        "embed_blockDisplacement", "travel_neighbor", "axialConnector_loop", "axialEnergy_nonneg",
        "axialEnergy_continuous", "connectorGeometry_nonneg", "axialEnergy_moment_bound",
        "predictionCost_nonneg", "predictionCost_continuous", "predict_squared_bound",
        "prediction_squared_le_cost", "predictionGeometry_nonneg", "predictionCost_moment_bound",
        "prediction_tail_bound", "prediction_tail_uniform_small",
    ],
    "ExternalWilsonKernelNoise": [
        "penaltyDensity_pos", "penaltyDensity_continuous", "penaltyDensity_mass", "penaltyLaw_probability",
        "penalty_integral_formula", "penalty_continuous_integrable", "penaltyMoment_nonneg",
        "penalty_partition_lower", "penalty_reciprocal", "penalty_expected_action", "penaltyMoment_bound",
        "shiftedDensity_mass", "shiftedDensity_moment", "noise_single_integral", "noise_nonneg",
        "noise_weighted_integrable", "noise_error_moment", "noise_reference_moment_le",
        "density_error_integrable", "outputError_nonneg", "outputError_le_four",
        "outputError_stronglyMeasurable", "outputError_integrable", "outputError_bound",
        "outputError_mean_bound", "outputError_mean_envelope", "penaltyMoment_le_plaquetteEnvelope",
        "penaltyMoment_uniform_small", "kernel_mean_error_uniform_small", "viable_kernel_mean_error",
    ],
    "ExternalPushedLaw": [
        "pushedDensity_nonneg", "density_joint_integrable", "pushedDensity_stronglyMeasurable",
        "pushedDensity_integrable", "pushedDensity_mass", "pushedLaw_probability",
        "joint_observable_integrable", "density_observable_integrable", "pushedLaw_integral",
        "pushedLaw_continuous_integrable", "pushedDensity_of_density",
    ],
    "ExternalCoarsePlaquetteGeometry": [
        "face_product", "distance_mul_squared", "face_distance_squared", "chord_face_control",
        "rectangle_closed", "rectangle_length", "center_face_value",
    ],
    "ExternalPushedPlaquetteMoments": [
        "measure_continuous_integrable", "faceCost_integrable", "faceCost_moment", "closed_loop_moment",
        "route_energy_moment", "axial_energy_moment", "prediction_cost_moment",
        "output_error_integrable", "output_error_moment", "reference_face_moment", "faceError_integral",
        "outputFace_bound", "outputFace_integrable", "errorSum_integrable", "errorSum_moment",
        "amplification_gt_one", "pushed_plaquette_moment",
    ],
    "ExternalPushedIteration.BlockingChain": [
        "output_probability", "budget_nonneg", "budget_ge_initial", "output_plaquette_moment",
        "wilson_output_plaquette_moment", "valid_of_common_kernel", "viable_chain_bound",
    ],
    "ExternalLocalKernelNoise": [
        "productPrior_probability", "productNoise_nonneg", "productNoise_continuous", "productNoise_mass",
        "noise_eq_productNoise", "productNoise_restrict", "price_range", "retention_pos",
        "retention_le_one", "retention_antitone", "contraction_range", "penaltyDensity_compare",
        "productNoise_compare", "localDensity_nonneg", "localDensity_continuous", "localDensity_mass",
        "density_restrict", "localDensity_compare",
    ],
    "ExternalKernelVarianceContraction": [
        "centered_integral", "mean_minimizes_square", "centered_product_integral", "kernelMean_centered",
        "kernelMean_stronglyMeasurable", "kernelMean_bound", "kernelMean_memLp", "kernelMean_integrable",
        "localMean_compare", "local_centered_comparison", "local_variance_contraction",
        "covariance_decomposition", "faceSupport_card", "faceFunction_lift", "plaquette_variance_contraction",
    ],
    "ExternalFiniteProductSeparation": [
        "productMean_mass", "productMean_split", "productMean_restrict", "productMean_independent",
        "productMean_local_weights",
    ],
    "ExternalProductNoiseSeparation": [
        "noiseMean_one", "noiseMean_split", "noiseMean_independent", "noiseMean_local",
    ],
    "ExternalKernelConditionalSeparation": [
        "source_mem_endpoints", "target_mem_endpoints", "edges_disjoint_of_endpoints",
        "siteWeight_mass", "bondWeight_mass", "connector_site_local", "bondWeight_site_local",
        "prediction_local", "tagged_noise_bond_local", "bondMean_site_local", "bondMean_product",
        "kernelMean_tag_expansion", "kernelMean_separated_product", "separated_covariance_transport",
    ],
    "ExternalSeparatedPlaquetteContraction": [
        "real_inner_toLp", "covariance_cauchy_square", "plaquette_depends", "separated_plaquette_covariance",
    ],
    "ExternalBoundedKernelTransfer": [
        "envelope_comp", "envelope_square", "envelope_center", "envelope_memLp",
        "envelope_ofReal", "back_ofReal", "kernelMean_envelope", "density_observable_integrable",
        "kernelMean_centered", "kernelMean_memLp", "kernelMean_integrable", "joint_observable_integrable",
        "pushedLaw_integral", "density_restrict", "localDensity_observable_integrable", "localMean_compare",
        "local_centered_comparison", "local_variance_contraction", "covariance_decomposition", "kernelMean_interior",
        "kernelMean_separated_product",
    ],
    "ExternalBoundedLocalCovariance": [
        "variance_nonneg", "covariance_square_le", "mem_readEdges", "extension_measurable",
        "interior_envelope", "local_extension", "interior_variance_contraction", "separated_covariance_transport",
        "separated_covariance_bound",
    ],
    "ExternalLocalCovarianceIteration.BlockingChain": [
        "loss_nonneg", "loss_le_one", "pull_interior", "pull_variance",
        "pull_covariance", "covariance_bound",
    ],
    "ExternalLocalCovarianceIteration": [
        "one_sub_sum_le_product", "product_lower_of_sum", "geometric_retention_sum",
        "geometric_loss_floor", "retention_le_geometric", "support_loss_floor",
    ],

    "ExternalQuadraticNoiseComparison": [
        "unitary_trace_square_le", "price_second_difference", "penalty_density_square_compare", "penalty_density_chi_bound",
        "shiftEnergy_nonneg", "productNoise_pos", "product_density_square_compare", "productNoise_right_continuous",
        "product_ratio_integrable", "product_density_chi_bound", "chiSquare_nonneg", "chiSquare_identity",
        "chiSquare_bound", "weighted_square", "local_ratio_integrable", "localChiSquare_identity",
        "local_ratio_bound", "localChiSquare_bound", "prediction_shift_energy_bound", "localChiSquare_geometric_bound",
        "localChiSquare_center_bound",
    ],
    "ExternalNoiseObservableComparison": [
        "continuous_envelope", "density_expectation_comparison", "noiseMean_difference_bound", "localMean_difference_bound",
    ],
    "ExternalPairwiseVarianceTransfer": [
        "envelope_sub", "envelope_sqrt", "envelope_inverse", "envelope_integral_right", "mean_envelope", "pairIntegrand_envelope", "pairCost_envelope", "pairBudget_nonneg", "pairCost_iterated", "mean_difference_integral", "variance_pairwise",
    ],
    "ExternalLocalPairwiseContraction": [
        "penaltyDensity_lower", "productNoise_lower", "localDensity_lower", "localDensity_joint_envelope", "weighted_reciprocal", "local_pair_ratio_integrable", "localPairChi_identity", "local_pair_ratio_pointwise", "localPairChi_bound", "localPairChi_nonneg", "pairExpCost_nonneg", "likelihood_envelope", "localPairChi_envelope", "pairExpCost_envelope", "local_variance_pairwise", "local_variance_quadratic",
    ],
    "ExternalAlignedPairwiseVariance": [
        "representative_envelope", "alignedIntegrand_envelope", "alignedCost_envelope", "alignedCost_iterated", "variance_aligned",
    ],
    "ExternalGaugeAlignedContraction": [
        "kernelMean_gauge", "gaugeRepresentative_measurable", "local_variance_gauge", "local_variance_gauge_quadratic",
    ],
    "ExternalConditionalPairwiseVariance": [
        "mean_centered_formula", "variance_decomposition", "alignedBudget_nonneg", "variance_aligned_loss", "variance_aligned_normalized",
    ],
    "ExternalNormalizedGaugeContraction": [
        "contractionRatio_range", "contractionRatio_mono", "local_variance_gauge_normalized", "local_variance_gauge_quadratic_normalized",
    ],
    "ExternalTransportGaugeAlignment": [
        "contractionRatio_square", "relativeGauge_continuous", "likelihood_gauge", "prediction_gauge", "center_flat_distance", "flat_alignment", "prediction_flat_bound", "aligned_prediction_flat", "alignmentEnergy_nonneg", "loopResidual_continuous", "alignmentEnergy_continuous", "aligned_shift_bound", "aligned_pairExpCost_bound", "alignment_exp_envelope", "alignmentMoment_ge_one", "aligned_cost_moment_bound", "local_variance_alignment_moment",
    ],
    "ExternalPathFrameCurvature": [
        "pathFrame_continuous", "pathFrame_gauge", "centerTransport_gauge", "path_residual_gauge", "blockDisplacement_range", "compatibleLift_of_box", "compatible_target_bound", "pathLoop_closed", "pathLoop_value", "pathLoop_length", "axialEnergy_gauge", "predictionCost_gauge", "path_alignment_gauge", "path_residual_fill", "path_residual_moment", "path_alignment_moment", "pathGeometry_bound", "pathGeometry_of_box", "path_alignment_wilson_moment", "path_variance_moment",
    ],
    "ExternalWilsonExponentialObstruction": [
        "partition_le_one", "costMoment_formula", "costMoment_integral_lower", "costMoment_set_lower", "positive_excess_growth", "positive_excess_unbounded", "uniform_costMoment_requires_domination", "path_moment_excess_growth",
    ],
    "ExternalSU2ConstantField": [
        "matA_unitary", "matB_unitary", "mat_a", "mat_b", "mat_z", "z_square", "a_four", "b_conjugates_a", "price_z", "chord_z_square", "read_constant", "travel_constant_replicate", "travel_constant_straight", "expand_field", "travel_cover_route", "z_inv", "b_conjugates_zpow", "via_selected",
    ],
    "ExternalSU2RouteCostGrowth": [
        "radius_pos", "selected_pair_injective", "selected_route_cost", "routeEnergy_lower", "predictionCost_lower", "alignmentEnergy_lower", "energy_upper", "majorant_excess",
    ],
    "ExternalSU2MajorantObstruction": [
        "cost_exceeds_action", "family_radius", "family_fine", "family_fits_patch", "family_period_four", "family_fine_le", "exists_large_patch", "fixed_kernel_path_obstruction", "viable_path_obstruction",
    ],
    "ExternalCappedTransportAlignment": [
        "distance_square_le_four", "cappedEdgeEnergy_nonneg", "prediction_flat_capped", "cappedAlignmentEnergy_nonneg", "cappedAlignmentEnergy_le_uncapped", "cappedAlignmentEnergy_le_card", "cappedAlignmentEnergy_continuous", "capped_aligned_shift_bound", "capped_aligned_pairExpCost_bound", "capped_alignment_exp_envelope", "cappedAlignmentMoment_ge_one", "cappedAlignmentMoment_le_uncapped", "cappedAlignmentMoment_le_card", "capped_aligned_cost_moment_bound", "local_variance_capped_alignment_moment", "local_variance_capped_ratio",
    ],
    "ExternalMaxRoutePrediction": [
        "le_finiteMaximum", "finiteMaximum_le", "finiteMaximum_nonneg", "finiteMaximum_le_sum", "finiteMaximum_continuous", "routeMaximum_nonneg", "routeMaximum_le_sum", "routeMaximum_le_four", "routeMaximum_continuous", "routeMaximum_gauge", "transport_sq_le_maximum", "transport_le_max_radius", "frame_max_transport_bound", "frame_max_transport_squared", "connector_max_transport_squared", "axialMaximum_nonneg", "axialMaximum_le_sum", "axialMaximum_le_four", "axialMaximum_continuous", "maxPredictionCost_nonneg", "maxPredictionCost_continuous", "maxPredictionCost_le_sum", "maxPredictionCost_le_constant", "prediction_squared_le_max_cost", "max_prediction_flat_bound",
    ],
    "ExternalMaxCappedAlignment": [
        "maxCappedEdgeEnergy_nonneg", "prediction_flat_max_capped", "maxCappedAlignmentEnergy_nonneg", "maxCappedAlignmentEnergy_le_capped", "maxCappedAlignmentEnergy_le_card", "maxCappedAlignmentEnergy_continuous", "max_capped_aligned_shift_bound", "max_capped_aligned_pairExpCost_bound", "max_capped_alignment_exp_envelope", "maxCappedAlignmentMoment_ge_one", "maxCappedAlignmentMoment_le_capped", "maxCappedAlignmentMoment_le_card", "max_capped_aligned_cost_moment_bound", "local_variance_max_capped_alignment_moment", "local_variance_max_capped_ratio",
    ],
    "ExternalSU2Circle": [
        "rotationMatrix_unitary", "rotation_zero", "rotation_add", "rotation_pow", "rotation_pi", "rotation_root", "rotation_price", "rotation_chord_bound",
    ],
    "ExternalSparseWilsonEnergy": [
        "link_le_siteBudget", "face_price_le_links", "face_price_le_sites", "siteBudget_sum_shift", "face_axis_sum_le", "energy_le_linkBudget",
    ],
    "ExternalAxisLineTransport": [
        "horizontal_step", "read_horizontal", "read_other", "travel_horizontal_replicate", "travel_other_replicate", "travel_horizontal_straight", "travel_other_straight", "travel_route", "lineEdges_mem", "lineEdges_card", "line_linkBudget", "line_energy_bound",
    ],
    "ExternalAxisLinePatch": [
        "line_via", "line_routeMaximum", "witness_energy", "witness_prediction", "witness_edge_cap", "witness_cost",
    ],
    "ExternalMaxMomentObstruction": [
        "small_action_arithmetic", "witness_excess", "fixed_kernel_growth", "fixed_kernel_obstruction", "viable_max_obstruction",
    ],
    "ExternalCoupledTagComparison": [
        "weighted_ratio", "coupling_left", "coupling_right", "coupling_mass", "coupling_le_one", "independent_couples", "diagonal_couples", "couples_gauge_right", "coupled_cost_independent", "coupled_cost_diagonal", "coupled_ratio_pointwise", "localPairChi_coupled_bound", "coupled_cost_nonneg",
    ],
    "ExternalCoupledTagVariance": [
        "coupled_cost_envelope", "local_variance_gauge_coupled",
    ],
    "ExternalCommonTagCoupling": [
        "residual_nonneg", "residual_sum", "residualMass_symm", "residualMass_nonneg", "residual_le_mass", "matched_nonneg", "matched_row", "matched_symm", "matched_col", "matched_self", "shared_couples", "shared_self", "shared_measurable", "shared_cost_self", "local_variance_shared",
    ],
    "ExternalEligibleFrameEnergy": [
        "frameCost_nonneg", "frameSquare_le_twice", "frameCost_left", "frameCost_fallback", "frameMass_nonneg", "fallback_supported", "supported_frameSquare", "fallback_weighted_square", "likelihood_frame_supported", "likelihood_fallback_square",
    ],
    "ExternalTagGaugeKernel": [
        "noise_observable_integrable", "productNoise_gauge", "noiseMean_gauge", "tagPrediction_measurable", "tagDensity_continuous", "tagDensity_nonneg", "tagDensity_mass", "tagDensity_lower", "tagDensity_envelope", "tagDensity_mean", "anchorGauge_measurable", "anchoredConnector_eq", "anchored_prediction", "anchored_predictorMass",
    ],
    "ExternalTagGaugeComparison": [
        "tagPairChi_nonneg", "tag_ratio_integrable", "tagPairChi_identity", "tag_ratio_pointwise", "tagPairChi_coupled_bound", "tagExpCost_nonneg", "tagPairChi_envelope", "tagExpCost_envelope",
    ],
    "ExternalTagGaugeVariance": [
        "local_variance_tag_gauge", "local_variance_tag_coupled", "local_variance_anchor_shared",
    ],
    "ExternalPlaquetteTagGauge": [
        "square_sites_distinct", "treeGauge_values", "treeGauge_continuous", "gauged_edges", "tree_shiftEnergy", "predictionGauge_measurable", "tagExpCost_loop", "local_variance_loop",
    ],
    "ExternalConnectorLoopGeometry": [
        "connectorField_gauge", "connector_face_value", "connector_face_chord", "rawBlockField_translate", "raw_face_rectangle", "rectangleEnergy_nonneg", "rectangleEnergy_le_four", "rectangleEnergy_continuous",
    ],
    "ExternalPredictorDispersion": [
        "bondCost_nonneg", "bondCost_le_two", "dispersion_nonneg", "dispersion_le_two", "dispersion_continuous", "bestCost_le_dispersion", "good_predictor_mismatch", "fallback_dispersion",
    ],
    "ExternalPredictionLoopBound": [
        "faceSum_nonneg", "faceSum_mono", "faceSum_single_le", "faceDispersion_nonneg", "faceDispersion_le_eight", "faceError_weighted", "prediction_loop_mismatch", "good_faceMismatch", "good_prediction_loop", "dispersionFactor_ge_sixteen", "loopControl_nonneg", "loopControl_le_constant", "prediction_loop_control", "loopControl_measurable", "pair_loop_control",
    ],
    "ExternalWeightedLoopMoment": [
        "loopWeight_siteExpansion", "loopWeight_ge_one", "loopWeight_bound", "loopWeight_envelope", "independent_loop_bound", "independent_loop_envelope", "loopMoment_ge_one", "independent_loop_moment_bound", "local_variance_loop_moment",
    ],
    "ExternalSmoothedRectangleAction": [
        "weight_le_small_inverse", "small_card", "weight_le_block_inverse", "face_translate_action",
        "filling_translate_action", "loop_translate_action", "patch_wrap_injective", "rectangle_action_bound",
        "loopControl_ge_rectangle", "loopWeight_rectangle_lower", "loopMoment_rectangle_lower",
    ],
    "ExternalSU2QuaternionBridge": [
        "toMatrix_zero", "toMatrix_one", "toMatrix_add", "toMatrix_mul", "toMatrix_star", "toMatrix_real", "trace_toMatrix", "det_toMatrix", "realTrace_toMatrix", "trace_im_toMatrix", "realTrace_toMatrix_mul_star", "fromMatrix_toMatrix", "toMatrix_injective", "adjugate_eq_star", "entry11", "entry10", "toMatrix_encode", "encode_norm", "encode_decode", "encode_one", "encode_mul", "encode_inv", "price_encode", "pair_price", "chord_encode",
    ],
    "ExternalQuaternionWeightedMean": [
        "mean_inner_left", "mean_inner_right", "mean_centered", "mean_norm_le_one", "variance_nonneg", "variance_identity", "unit_variance", "pair_dispersion_identity", "unit_maximizer", "bondCost_mean", "dispersion_mean", "connector_variance", "best_mean", "best_defect", "best_defect_le_dispersion",
    ],
    "ExternalQuaternionLoopCancellation": [
        "mean_add", "mean_sub", "mean_const", "mean_mul_const", "mean_const_mul", "mean_star", "variance_star", "norm_mean_le", "norm_mul_le_one", "mean_pair_sandwich", "mean_four_difference", "norm_add_six", "mean_four_bound", "product_distance", "four_product_distance", "normalized_loop_bound",
    ],
    "ExternalAveragedPredictionLoop": [
        "mean_error_identity", "best_loop_bound", "averagedError_nonneg", "averagedError_cancellation", "averagedError_le_four", "squaredDispersion_nonneg", "squaredDispersion_le_sixteen", "good_prediction_averaged_loop", "squaredFactor_ge_fifty", "averagedControl_nonneg", "prediction_averaged_control", "averagedControl_le_constant", "loopSamples_measurable", "averagedControl_measurable", "pair_averaged_control",
    ],
    "ExternalAveragedLoopMoment": [
        "loopWeight_siteExpansion", "loopWeight_ge_one", "loopWeight_bound", "loopWeight_envelope", "independent_loop_bound", "independent_loop_envelope", "loopMoment_ge_one", "independent_loop_moment_bound", "local_variance_loop_moment",
    ],
    "ExternalDirectionalPredictionLoop": [
        "best_distance", "four_mean_defect", "best_four_mean_defect", "best_loop_direction_bound", "mean_radius", "zero_mean_iff", "directionalChord_eq", "best_chord_le_directionalChord", "directionalChord_nonneg", "directionalChord_le_four", "radial_direction_zero", "directionalError_nonneg", "directionalError_le_four", "good_prediction_directional_loop", "directionalFactor_ge_two_hundred", "directionalControl_nonneg", "prediction_directional_control", "directionalControl_le_constant", "directionalError_measurable", "directionalControl_measurable", "refinedControl_nonneg", "prediction_refined_control", "refinedControl_le_averaged", "refinedControl_le_directional", "refinedControl_le_constant", "refinedControl_measurable", "pair_refined_control",
    ],
    "ExternalRefinedLoopMoment": [
        "loopWeight_siteExpansion", "loopWeight_le_averaged", "loopWeight_ge_one", "loopWeight_bound", "loopWeight_envelope", "independent_loop_bound", "independent_loop_envelope", "loopMoment_ge_one", "loopMoment_le_averaged", "independent_loop_moment_bound", "local_variance_loop_moment",
    ],
    "ExternalConnectorGradient": [
        "segment_zero", "segment_succ", "tile_self", "tile_swap", "tile_face", "strip_zero", "strip_succ", "strip_chord", "strip_chord_squared", "framed_pair_exact", "two_sided_change", "framed_pair_bound", "neighbor_link", "connector_difference_exact", "connector_difference_bound", "connector_difference_squared",
    ],
    "ExternalWeightedConnectorGradient": [
        "weight_square_bound_of_max", "weight_square_bound", "weighted_square_fourth_bound_of_max", "weighted_square_fourth_bound", "tile_translate_action", "tile_shift_at", "weighted_tile_action_of_max", "weighted_tile_action", "weighted_strip_energy_of_max", "weighted_strip_energy", "weighted_strip_chord", "frameGradient_nonneg", "frameGradient_fourth_bound", "connectorGradient_bound", "frameFourth_le_square", "likelihood_fallback_fourth",
    ],
    "ExternalExceptionalConnectorSamples": [
        "sampleMass_nonneg", "sampleMass_le_one", "encode_distance", "mean_reference_bound", "mean_exceptional_bound", "bondCost_exceptional_bound", "dispersion_reference_bound", "dispersion_exceptional_bound", "usesBest_exceptional", "best_exceptional_bound", "predict_exceptional_bound", "dispersion_sparse_bound", "good_prediction_exceptional_loop", "prediction_exceptional_loop", "prediction_sparse_loop",
    ],
    "ExternalAutomaticExceptionalControl": [
        "finiteMinimum_le", "le_finiteMinimum", "finiteMinimum_measurable", "flatReference_gauge", "flatReference_face", "flatReference_continuous", "flatReference_matches", "sampleReference_face", "sampleReference_measurable", "sampleReference_matches", "outside_exceptionalSet", "exceptionalMass_nonneg", "exceptionalMass_le_one", "exceptionalMass_sum", "exceptionalMass_measurable", "exceptionalMass_le_sparse", "sampleControl_nonneg", "prediction_sampleControl", "sampleControl_measurable", "sampleControl_zero", "sampleControl_sparse_le", "automaticControl_nonneg", "automaticControl_le_sample", "prediction_automaticControl", "automaticControl_measurable", "automaticControl_sparse_le", "combinedControl_nonneg", "combinedControl_le_refined", "combinedControl_le_sample", "combinedControl_sparse_le", "combinedControl_le_constant", "prediction_combinedControl", "combinedControl_measurable", "pair_combinedControl",
    ],
    "ExternalAutomaticLoopMoment": [
        "loopWeight_siteExpansion", "loopWeight_le_refined", "loopWeight_ge_one", "loopWeight_bound", "loopWeight_envelope", "independent_loop_bound", "independent_loop_envelope", "loopMoment_ge_one", "loopMoment_le_refined", "independent_loop_moment_bound", "local_variance_loop_moment",
    ],
    "ExternalConnectorFirstMoment": [
        "firstMoment_nonneg", "bondCost_le_firstMoment", "usesBest_of_firstMoment", "best_firstMoment", "dispersion_le_firstMoment", "good_prediction_firstMoment", "prediction_firstMoment", "prediction_firstMoment_energy",
    ],
    "ExternalMinimizingFrameRows": [
        "uniform_nonneg", "uniform_sum", "vectorAverage_inner", "vectorAverage_const", "vectorAverage_add", "vectorAverage_sub", "vectorAverage_norm", "pairCost_diag", "rowCost_current", "rowCost_update", "rowCost_min", "pair_row_inner", "rowCost_inner", "offTarget_aligned", "fullMean_average", "fullMean_error_identity", "target_sub_bound", "fullMean_error_bound", "fullMean_split", "fullMean_positive_multiple", "radial_alignment_bound", "minimizing_row_bound", "minimizing_weighted_row_bound", "normalizedCost_total", "flat_cost_variance", "cost_triangle", "frameMean_norm_lower", "frameMean_nonzero", "minimizing_weighted_small_score", "minimizing_weighted_chord", "energy_twice_cost", "relative_cost", "relative_minimizer", "reference_score", "minimizing_relative_weighted", "selected_relative_weighted", "axial_score_bound", "actual_min_branch_weighted", "viable_small_frame_cut",
    ],
    "ExternalCoupledFrameTransport": ["transported_connector", "ribbon_distance", "via_change_bound", "connector_as_relative", "coupled_via_exact", "coupled_ribbon_exact", "connector_minimizer", "target_constant_minimizer", "selected_via_small", "actual_via_small", "actual_coupled_minimizers", "actual_connector_frame", "actual_connector_minimizer", "viable_coupled_cut", "re_mul_cyclic", "abs_re_le_norm", "centered_price_perturbation", "target_difference_bound", "fullMean_difference_bound", "centered_target_exact", "centered_target_bound", "centered_row_exact", "centered_row_bound", "coupled_row_error_bound", "minimizing_coupled_row", "coercivity_variance_bound", "weighted_stability_closure", "small_energy_pointwise_closure", "weighted_dispersion_reference", "weighted_dispersion_of_pointwise"],
    "ExternalCappedDispersionMoment": ["exp_sub_one_le", "square_le_exp", "capped_square_linear", "capped_excess_pointwise", "event_excess_pointwise", "moment_budget", "capped_exp_integrable", "capped_excess_integral", "capped_moment_bound", "guarded_moment_bound", "wilson_energy_tilt", "wilson_local_energy_tilt", "su2_dispersion_cap", "connector_guarded_moment", "likelihood_guarded_moment", "su2_imaginary_trace_zero"],
    "ExternalBlockingEnergyMoment": ['noiseTilt_pos', 'noiseTilt_zero', 'noise_chord_tilt', 'shifted_noise_tilt', 'product_noise_tilt', 'noise_tilt', 'noise_exp_envelope', 'density_exp_envelope', 'edgeLoad_nonneg', 'edgeLoad_sum', 'localEnergy_continuous', 'localEnergy_comparison', 'density_energy_moment', 'pushed_energy_moment'],
    "ExternalPredictorRadialResponse": ['radial_difference_identity', 'mean_difference_squared', 'best_bond_radius', 'best_branch_radius', 'best_radial_identity', 'best_radial_weighted', 'best_radius_lower_comparison', 'best_branch_weighted'],
    "ExternalPredictionLoopRemainder": ['fallback_dispersion_sharp', 'conjugation_remainder', 'connector_mean_norm', 'good_prediction_mean_defect', 'prediction_mean_defect', 'prediction_remainder_transfer'],
    "ExternalPredictionQuadraticJet": ['mul_assoc', 'inv_mul', 'conjugation_linear', 'conjugation_quadratic', 'connector_loop', 'loop_quadratic_add', 'loop_quadratic_curl', 'covariance_pair', 'covariance_add_constants', 'averaged_quadratic_product', 'normalized_quadratic_product'],
}


def ym_closure(source):
    """Topological source order; compiler --deps also checks completeness."""
    seen, ordered = set(), []

    def visit(module):
        if module in seen:
            return
        seen.add(module)
        path = source / (module.replace(".", "/") + ".lean")
        for dep in re.findall(r"^import\s+(YM\.[\w.]+)\s*$", path.read_text(), re.M):
            visit(dep)
        ordered.append((module, path))

    visit("YM.RG.Block")
    visit("YM.Wilson.Symmetry")
    visit("YM.Branch.Pick")
    visit("YM.Next.UV_STRESS.Insides")
    return ordered


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--checkout", type=Path, required=True)
    parser.add_argument("--output-root", type=Path, default=ROOT / "tmp/ym-frame-runs")
    args = parser.parse_args()
    checkout = args.checkout.resolve()
    source = checkout / PINS["submission"] / "submission"
    out = args.output_root.resolve() / datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%S.%fZ")
    out.mkdir(parents=True, exist_ok=False)
    upstream_objects = out / "upstream-objects"
    upstream_objects.mkdir()
    env = dict(os.environ, LEAN_NUM_THREADS="2")
    for key in ["LEAN_PATH", "LEAN_SRC_PATH", "ELAN_TOOLCHAIN"]:
        env.pop(key, None)
    record = dict(
        schema_version=1, status="running", commands=[], upstream_revision=PINS["revision"],
        checkout=str(checkout), mass_gap_proved=False, covariance_decay_proved=False,
        unconditional_frame_uniqueness_proved=False, small_branch_probability_proved=False,
        construction_replayed=False, deterministic_frame_alignment_checked=False,
        deterministic_predictor_alignment_checked=False,
        all_frame_branches_checked=False, wilson_outer_tail_reduction_checked=False,
        loop_moment_decay_proved=False,
        geometric_plaquette_reduction_checked=False, plaquette_moment_decay_proved=False,
        uniform_fixed_patch_frame_tail_decay_proved=False,
        axial_connector_moment_bound_checked=False, fixed_patch_prediction_tail_decay_proved=False,
        noise_moment_bound_checked=False, kernel_mean_error_decay_checked=False,
        arbitrary_kernel_branch_contract_discharged=False, pushed_law_wilson_form_closure_proved=False,
        pushed_probability_finite_iteration_checked=False, pushed_plaquette_recurrence_checked=False,
        viable_kernel_finite_chain_checked=False, uniform_iterated_normalized_covariance_contraction_proved=False,
        uniform_depth_moment_decay_proved=False,
        local_kernel_variance_contraction_checked=False, plaquette_kernel_variance_contraction_checked=False,
        covariance_decomposition_checked=False, uniform_weak_coupling_contraction_proved=False,
        endpoint_separated_conditional_factorization_checked=False, separated_covariance_transport_checked=False,
        separated_plaquette_correlation_bound_checked=False,
        bounded_measurable_transfer_checked=False, actual_kernel_locality_checked=False,
        finite_chain_covariance_bound_checked=False, support_growth_loss_floor_checked=False,
        quadratic_noise_chi_square_checked=False, tag_mixture_chi_square_checked=False,
        bounded_observable_noise_comparison_checked=False,
        actual_output_pairwise_variance_checked=False, two_input_quadratic_variance_checked=False,
        adaptive_gauge_aligned_variance_checked=False, conditional_variance_ratio_checked=False,
        explicit_path_alignment_checked=False, single_input_exponential_reduction_checked=False,
        cover_closed_path_curvature_checked=False, path_alignment_first_moment_checked=False,
        wilson_exponential_prediction_moment_proved=False, law_sensitive_uniform_covariance_contraction_proved=False,
        wilson_positive_excess_obstruction_checked=False,
        actual_su2_constant_field_checked=False,
        unnormalized_route_cost_growth_checked=False,
        uniform_uncapped_path_majorant_refuted_for_general_steps=False,
        capped_alignment_variance_checked=False,
        fixed_calendar_majorant_obstruction_proved=False, actual_chi_square_divergence_proved=False,
        max_route_prediction_checked=False,
        max_capped_alignment_variance_checked=False,
        exact_small_su2_rotations_checked=False,
        actual_periodic_line_witness_checked=False,
        uniform_max_capped_majorant_refuted_for_general_steps=False,
        tag_coupling_chi_square_checked=False,
        tag_coupling_normalized_variance_checked=False,
        explicit_common_tag_coupling_checked=False,
        fallback_support_energy_checked=False,
        tag_dependent_output_gauge_checked=False,
        tag_gauge_coupled_variance_checked=False,
        plaquette_loop_comparison_checked=False,
        shared_connector_frame_cancellation_checked=False,
        weighted_connector_dispersion_checked=False,
        all_predictor_branches_loop_control_checked=False,
        weighted_loop_moment_variance_checked=False,
        smoothed_rectangle_action_checked=False,
        actual_su2_quaternion_predictor_checked=False,
        noncommutative_loop_average_cancellation_checked=False,
        all_branch_squared_dispersion_control_checked=False,
        averaged_loop_moment_variance_checked=False,
        directional_loop_control_checked=False,
        refined_loop_moment_variance_checked=False,
        actual_connector_gradient_checked=False,
        weighted_strip_curvature_checked=False,
        fallback_frame_fourth_bound_checked=False,
        exceptional_sample_predictor_checked=False,
        all_branch_exceptional_loop_checked=False,
        automatic_exceptional_control_checked=False,
        automatic_loop_moment_variance_checked=False,
        connector_first_moment_loop_checked=False,
        minimizing_frame_row_optimality_checked=False,
        coupled_frame_transport_checked=False, capped_dispersion_moment_reduction_checked=False, blocking_energy_moment_transfer_checked=False, full_coupled_frame_stability_lean_verified=False,
        predictor_radial_comparison_checked=False, predictor_derivative_frame_hessian_lean_verified=False,
        all_branch_loop_mean_remainder_checked=False, finite_geometry_taylor_bound_lean_verified=False,
        quadratic_frame_jet_cancellation_checked=False, actual_quadratic_taylor_application_lean_verified=False,


        predicted_loop_uniform_exponential_moment_proved=False,
        universal_viable_kernel_exists_checked=False,
        scope={
            "gauge_group": "Every upstream Gauge, with its actual normalized chord distance",
            "frame": "Every actual center-pinned global minimizing frame on Patch.usesMin",
            "frame_error": "10*frame_cut, independent of patch cardinality and route count",
            "connector": "Actual StepData.connector differs from the specified axial reference by at most 20*frame_cut when both endpoint patches use minimizing frames",
            "predictor": "Actual Patch.predict lies within 2*eta of u if every connector lies within eta of u; both branches covered",
            "prediction": "Actual StepData.prediction lies within 40*frame_cut+2*eta of u when both endpoint patches use minimizing frames and all axial reference connectors lie within eta of u",
            "weighted_predictor": "Mean squared error under the actual predictorMass is at most 4 times the connector weighted second moment, for either predictor branch",
            "weighted_prediction": "Actual bond-tag mean squared prediction error is at most 3200*frame_cut^2+8*weighted_axial_error when both endpoint patches use minimizing frames",
            "frame_and_prediction_branch_uniqueness_assumed": False,
            "all_branch_frame": "For any normalized reference a, if every via(a,U,x,y,k) has chord at most delta, the actual frame differs from a by at most 10*delta on either branch, for every tag",
            "route_cost": "R(U,l)=sum over all x,y,k of squared axial route-loop chords; continuous, nonnegative, gauge invariant, and unnormalized",
            "all_branch_squared_frame": "Actual frame error squared is at most 100*R(U,l), uniformly over all tags and patch points, with no cutoff term",
            "all_branch_weighted_prediction": "Actual bond-tag mean squared prediction error is at most 1600*(R_source+R_target)+8*weighted_axial_error; no frame-branch hypothesis",
            "wilson_tail": "Under actual Wilson law, outer probability that any frame tag and point has error at least r is at most 100/r^2 times E[R], for r>0",
            "measurability": "Tail reduction uses outer measure; no measurability of the classically selected frame or Branches contract is assumed",
            "size_warning": "The coefficient 10 is independent of patch size, but the unnormalized route cost R sums over the patch and can grow with it",
            "closed_loop_filling": "Every walk of length L closed on the cover admits a list of at most L^2 positive-axis plaquettes bounding its chord by their chord sum, with multiplicities; the list is chosen before the configuration",
            "loop_moment": "Under any input probability measure, a common plaquette squared-chord moment bound M>=0 gives loop squared-chord moment at most L^4*M for each cover-closed walk of length L",
            "route_moment": "E[R(U,l)]<=K(P,l)*M, where K is the sum of fourth powers of actual route-loop lengths",
            "patch_growth": "Each route loop has length <=24*rho and K<=24*N^2*(24*rho)^4, rho=patch.radius and N=card(patch.Points); these geometric constants do not depend on the fine torus period or coupling",
            "frame_tail_from_plaquettes": "Actual Wilson outer probability of any frame-tag/point error >=r is at most (100/r^2)*K(P,l)*M",
            "topology_scope": "Loops must close on the integer cover; no claim for arbitrary winding loops closed only on the torus",
            "plaquette_envelope": "For beta>0 and r>0, every actual Wilson plaquette squared-chord moment is <=96*r^2-8*log(q_G(r))/beta, where q_G(r)>0 is normalized Haar mass of chord<r; uniform in the fine torus and plaquette",
            "analytic_input": "The Haar tube partition lower bound, Jensen inequality, and translation invariance are proved directly for the actual upstream law; no external plaquette-moment hypothesis or SU(2) representation bridge remains",
            "weak_coupling_scope": "For every epsilon>0 there is B>0 such that beta>=B gives plaquette moment<epsilon on every fine torus; each fixed cover-closed loop and fixed patch route cost also converges to zero",
            "frame_tail_decay": "For each fixed patch, reference route order, s>0, epsilon>0, some B>0 gives outer probability of any frame-tag/point error>=s below epsilon for all beta>=B, fine tori, basepoints, and kernel choices",
            "decay_limitations": "These are qualitative weak-coupling limits for fixed geometric objects, not spatial correlation decay, growing-patch uniformity, a quantitative running-coupling rate, or a mass gap",
            "connector_reference": "The actual center-to-center straight transport, with the same endpoints as the connector; it is not assumed close to identity",
            "connector_loop": "The relative axial connector is exactly a cover-closed loop of length <=18*rho, including torus seam crossings",
            "axial_energy": "A=sum over patch points of squared distances from axial connectors to center transport; continuous and nonnegative, E[A]<=N*(18*rho)^4*M_G(beta,r)",
            "prediction_cost": "For every actual site/bond tag choice, prediction error squared <=1600*(R_source+R_target)+8*A; no branch, uniqueness, or measurability hypothesis",
            "prediction_tail": "For one fixed coarse bond, the outer probability of any tag choice having error>=s is <=[3200*K(P,l)+8*N*(18*rho)^4]*M_G(beta,r)/s^2",
            "prediction_limit": "For fixed patch, s>0 and epsilon>0, some B>0 makes that tail <epsilon for all beta>=B, compatible coarse/fine tori, bonds, and kernel choices; all frame and predictor branches are covered",
            "prediction_limitations": "The weak-coupling decay input is proved for the original Wilson law. The later arbitrary-input moment recurrence applies to actual evolved probabilities, without identifying them as Wilson; its geometric constants amplify",
            "noise_law": "The actual normalized one-bond penalty law with density exp(-beta*kappa*price)/penaltyZ has squared-chord moment <=r^2-2*log(q_G(r))/(beta*kappa), beta,kappa,r>0",
            "noise_marginal": "Exact product factorization identifies the single-bond marginal of StepData.noise, including all normalizing factors and unused bonds, with the shifted penalty law",
            "arbitrary_kernel_branch_contract_assumed": True,
            "kernel_contract": "Mixture normalization and input measurability use S.patch.Branches S.kernel G (frame uniqueness, predictor uniqueness, and nonempty eligible axial frames). Arbitrary-kernel versions retain it explicitly; the final existential theorem discharges it using the upstream viable-kernel theorem",
            "viable_kernel": "For every fixed Gauge and prescribed kappa>0, the freshly rebuilt and axiom-audited YM.Axial.viable supplies one KernelChoices with penalty=kappa satisfying Branches for every patch. The new viable_kernel_mean_error applies the mean-square limit to those actual choices, uniformly in compatible volumes and bonds for each fixed patch",
            "kernel_error": "outputError(U,e)=integral density(beta,U,V)*distance(V_e,centerTransport(U,e))^2 against the actual coarse Haar prior; the inner integral is integrable for every U and the outer integral under any input probability is integrable under Branches",
            "kernel_error_bound": "E_Wilson[outputError]<=2*noiseEnvelope_G(beta,kappa,r)+2*D(P,l)*M_G(beta,r), with the actual kernel penalty kappa and the previously displayed prediction geometry D",
            "kernel_error_limit": "For fixed patch, positive penalty floor kappa0, and epsilon>0, some B>0 gives actual kernel-averaged mean squared error<epsilon for every beta>=B, compatible volumes, bond, and kernel satisfying Branches and penalty>=kappa0",
            "kernel_error_limitations": "The noisy-output weak-coupling limit is relative to a random center-path transport. The finite-chain extension below supplies an amplifying bound, not spatial mixing or normalized covariance contraction",
            "pushed_density": "pushedDensity(V)=integral density(beta,U,V) dmu(U); pushedLaw=coarse_prior.withDensity(ofReal pushedDensity). For every input probability and IsKernel it is a probability; on density inputs pushedDensity equals the original upstream StepData.push exactly",
            "pushed_expectations": "The exact continuous-observable expectation identity follows from proved joint integrability and Fubini, retaining the original density and normalization",
            "reference_plaquette": "A plaquette of centerTransport is exactly a cover-closed fine rectangle of length 4*L, including torus seam crossings. Its moment is <=(4*L)^4*M, and four coarse link errors are counted with multiplicity",
            "pushed_moment": "For any input probability with all plaquette squared-chord moments <=M>=0, the actual pushed probability has each such moment <=A(P,l)*M+64*penaltyMoment, A=512*L^4+64*D(P,l)>1. Kernel normalization uses Branches",
            "finite_chain": "A dependent finite BlockingChain carries compatible side lengths, actual StepData, couplings, and route orders. Every valid chain gives a probability and moments bounded by B_0=M, B_(j+1)=A_j*B_j+64*penaltyMoment_j; no intermediate Wilson-form assumption",
            "finite_chain_viability": "viable_chain_bound uses YM.Axial.viable to supply one kernel at any prescribed positive penalty for every finite chain using it. The initial Wilson moment input is discharged by the proved plaquetteEnvelope bound",
            "budget_limitation": "The recursively propagated upper-bound budget is nonnegative and at least its initial value. This is a statement about the bound, not growth of actual moments; no uniform-depth smallness or covariance decay is proved",
            "local_noise_marginal": "For every finite support A, productNoise_restrict and density_restrict integrate out unused links exactly. The resulting localDensity is normalized and retains the actual tag likelihoods and predictions",
            "local_density_comparison": "For beta>=0 and k=card(A), eta*localDensity(W,v)<=localDensity(U,v) for every U,W,v, eta=exp(-2*beta*kernel.penalty*k)>0. The bound survives both actual mixtures over tags and is independent of ambient volume",
            "local_variance_contraction": "Let nu be the actual pushed law, TF(U)=integral density(beta,U,V)*F(V) dprior(V), and F any continuous observable depending on k links. Then Var_mu(TF)<=(1-exp(-2*beta*kernel.penalty*k))*Var_nu(F). All means, integrability, and centering are proved under arbitrary input probability and Branches",
            "plaquette_variance_contraction": "For the gauge-invariant price(faceValue(V,p)), the same contraction holds with k=4 uniformly in volumes and plaquettes. Repeated torus edges reduce support cardinality and are handled explicitly",
            "variance_coefficient": "The coefficient belongs to [0,1) for every finite beta>=0, positive penalty, and finite support. It approaches 1 as beta*penalty*k grows; no uniform weak-coupling or growing-support contraction is claimed",
            "covariance_decomposition": "Cov_nu(F,H)=Cov_mu(TF,TH)+E_mu[T(FH)-TF*TH] for continuous F,H. The residual conditional covariance is retained exactly; it is not assumed zero even for distinct observables",
            "variance_limitations": "This is variance loss across one blocking channel, not exponential decay with spatial separation or physical imaginary time. The new factorization below controls the residual for endpoint-separated supports; the bounded measurable extension below closes the observable class, while iteration still requires fine-support/coupling control",
            "tag_product_identities": "FiniteProductSeparation proves weighted-product normalization, restriction, disjoint-coordinate independence, and invariance under changes of unused normalized weights. These are applied first to actual bond-tag weights conditional on the site tags, then to actual site-tag weights",
            "endpoint_separation": "endpoints(A) contains source and target of every coarse edge in A, using the actual periodic sites. Disjoint endpoints(A),endpoints(B) implies disjoint edge supports and removes shared frame tags. Mere disjointness of links is not assumed sufficient",
            "conditional_factorization": "For continuous F,H depending respectively on A,B with disjoint endpoint sets, T(FH)(U)=TF(U)*TH(U) for every fine input U. The proof uses exact product-noise factorization and both actual levels of tag probabilities, with Branches supplying site-tag normalization",
            "separated_covariance_transport": "For any input probability mu and its actual output nu, Cov_nu(F,H)=Cov_mu(TF,TH) for those endpoint-separated observables. No independence, stationarity, or Wilson-form assumption on mu is made",
            "separated_plaquette_bound": "For F_p(V)=G.price(faceValue(V,p)) and F_q with disjoint endpoint supports, Cov_nu(F_p,F_q)^2 <= (1-exp(-8*beta*kernel.penalty))^2 * Var_nu(F_p)*Var_nu(F_q), beta>=0. This also covers zero variances and repeated-edge tori; for positive variances it bounds absolute correlation by the displayed coefficient",
            "separated_bound_limitations": "The coefficient is below one at finite beta but does not improve with spatial separation and approaches one at weak coupling. This is a one-step bound, not an exponential separation law or a mass gap. The bounded measurable extension below removes continuity from the transfer and finite iteration statements",
            "bounded_measurable_transfer": "All expectation, centering, variance-contraction, and covariance-decomposition statements now hold for real bounded measurable observables. The proof supplies integrability and exactly identifies real kernelMean with upstream complex back",
            "actual_locality": "Freshly rebuilt UV_STRESS.Insides.through preserves bounded measurable gauge-invariant Interior observables, transferring A to shadow(S,A)={wrap(z)+embed(x):x in A,z in box(9*patch.radius)}. This includes actual selected frames and torus wrapping, under Branches",
            "local_class_contraction": "For Interior A F, readEdges(A) contains all edges with both endpoints in A. A measurable extension by identity links gives the finite-coordinate representation, with no continuity assumption. Variance contracts by 1-exp(-2*beta*penalty*card(readEdges(A)))",
            "finite_covariance_iteration": "For every valid finite chain with nonnegative couplings, recursively transferred supports, and disjointness at every factorization step, Cov_output(F,H)^2 <= loss(A)*loss(B)*Var_output(F)*Var_output(H). loss is the product of each actual support-dependent coefficient; input laws are the actual successive pushed probabilities",
            "loss_floor": "If fixed beta,kappa>=0 obey 2*beta*kappa>=log(2), and support sizes k_j>=j+2, then every finite product of 1-exp(-2*beta*kappa*k_j) is at least 1/2. This proves a limitation of these coefficients under the stated growth condition, not a lower bound on actual correlations or an assertion that every chain has those supports",
            "iteration_limitations": "Finite loss products lie in [0,1], but no depth-uniform positive decay rate, distance-depth schedule, weak-coupling limit, or physical-time mass gap follows. Support expansion and beta*penalty remain in every factor",
            "quadratic_price": "For every upstream Gauge and v,u, price(v*u)+price(v*u^-1)-2*price(v)<=chord(u)^2. The proof uses unitarity and the nonnegative squared Frobenius norm, with no representation-dimension loss",
            "quadratic_noise": "For actual normalized product noise p_Q,p_R on any finite support, chiSquare(p_Q||p_R)=integral (p_Q-p_R)^2/p_R <= exp(beta*penalty*sum_e distance(Q_e,R_e)^2)-1, beta>=0. The reflected reference Q_e*R_e^-1*Q_e remains in the same group; unused volume contributes no factor",
            "quadratic_mixture": "The actual localDensity on A satisfies the same chi-square bound averaged over the original normalized joint site/bond-tag likelihoods. Branches supplies normalization; no tag independence or replacement of the kernel is assumed",
            "quadratic_geometry": "Prediction shift energy to R is <=2*sum_A predictionCost +2*sum_A distance(centerTransport,R)^2. For the input-dependent reference R=centerTransport, local chi-square is <=exp(beta*penalty*sum_A predictionCost)-1",
            "noise_observable_comparison": "For every bounded measurable real F and any center a, squared difference between actual local kernel expectation and reference product-noise expectation is bounded by the proved mixture chi-square majorant times the reference integral of (F-a)^2. Integrability and weighted Cauchy-Schwarz are proved",
            "quadratic_limitations": "A small first moment of predictionCost does not supply the needed exponential moment. Center-path references depend on the fine input and can retain correlations. The pairwise route below removes the need for a separate reference-to-output variance comparison. No Wilson-law uniform normalized contraction is proved",
            "pairwise_variance": "For any input probability mu and actual local kernel K, Var_mu(TF)<=D_mu(K)*Var_(pushed mu)(F), D_mu(K)=E_(U,W iid mu)[chiSquare(K_U||K_W)]. F is any bounded measurable real observable on the selected links. Joint Cauchy-Schwarz uses the true output variance; the positive density floor justifies integrability but does not enter D",
            "pairwise_quadratic_cost": "D_mu(K)<=E_(U,W iid mu)[sum_(t,s) likelihood(U,t)*likelihood(W,s)*exp(beta*penalty*sum_A distance(prediction(U,t),prediction(W,s))^2)-1]. All original tag weights are retained; measurability, boundedness, normalization, and both integrals are proved",
            "pairwise_limitations": "The exact pairwise and quadratic coefficients need not be below one. Raw prediction differences include gauge directions. A gauge-aligned uniform cost bound for actual Wilson and evolved laws is still missing; the new theorem supplies no separation or physical-time decay",
            "adaptive_alignment": "For every measurable gauge choice g(U,W), the same pairwise and quadratic bounds hold with W replaced by gauge(g(U,W),W), for every bounded measurable local gauge-invariant observable F. The true output variance is unchanged; upstream covary and transfer_gauge supply the first and centered second moments. No input-law gauge invariance or measure-preserving property of the adaptive representative is assumed",
            "alignment_limitations": "Adaptive gauges are justified and an explicit continuous path-frame choice is constructed below. The uncapped Gamma bound is refuted uniformly over general permitted steps below. The actual aligned cost or the capped replacement still needs a uniform finite bound under actual evolved laws with growing supports and fixed kernel penalty",
            "conditional_variance_ratio": "Conditional centering proves Var_mu(TF)<=D*E_mu[Var_(K_W)(F)] and the exact decomposition outputVariance=conditionalVariance+retainedVariance. Therefore Var_mu(TF)<=[D/(1+D)]*Var_(pushed mu)(F), with D the averaged adaptively gauge-aligned chi-square cost. Replacing D by its exponential majorant C gives C/(1+C), proved monotone and in [0,1) for C>=0",
            "uniform_ratio_target": "A uniform finite upper bound C<=M suffices for a uniform contraction factor M/(1+M)<1; C<1 is unnecessary. No such uniform bound has been proved for actual evolved laws with growing supports or the weak-coupling/continuum limit",
            "explicit_relative_alignment": "For every continuous fine-site frame a(U,x), g(U,W,x)=a(U,x)^-1*a(W,x) is continuous and exactly aligns the associated flat references. Actual prediction and likelihood gauge covariance are proved for the original tags and kernel",
            "alignment_energy": "Gamma_a(U)=4*sum_(e in A)[predictionCost(U,l,e)+chord(a(U,embed(src(e)))*centerTransport(U,e)*a(U,embed(tgt(e)))^-1)^2]. Every aligned two-tag shift energy is <=Gamma_a(U)+Gamma_a(W); Gamma is nonnegative and continuous",
            "single_input_exponential": "With M=E_mu[exp(beta*penalty*Gamma_a(U))]>=1, the actual averaged aligned pairExpCost is <=M^2-1. Consequently Var_mu(TF)<=(1-M^-2)*Var_(pushed mu)(F) for local bounded gauge-invariant F. Integrability and factorization under two independent copies of the actual input law are proved; no input-law gauge invariance is assumed",
            "path_frame": "a(U,x) is transport from base b to x along route(0,lift(x-b),l) in expandAt(b,U). It is continuous. Gamma for this frame is gauge invariant. Its residual edge holonomy equals a specific cover loop when lifted coarse endpoints differ by exactly one block displacement",
            "path_topology": "CompatibleLift is explicit. If every source coordinate has centered-lift absolute value <=r and fine period f.val>2*(r+L), compatibility follows, including the selected target coordinates. Without compatibility, torus winding loops are not treated as cover-closed",
            "path_curvature": "Each compatible residual admits a configuration-independent plaquette filling with at most loopLength^2 faces. Its squared chord is <=loopLength^2*sum_filled_faces chord(face)^2. Gamma's first moment under any input law with plaquette moment <=m is <=pathGeometry*m; the actual Wilson plaquetteEnvelope discharges this hypothesis",
            "path_geometry": "When both endpoints lie in a centered-lift box of radius r, loop length<=8*r+L and pathGeometry<=4*card(A)*(predictionGeometry+(8*r+L)^4). A source-only radius bound with f.val>2*(r+L) gives the same estimate with radius r+L. These constants are independent of ambient period but grow with support and radius",
            "path_limitations": "The path frame and first-moment curvature reduction are constructed. A general uniform weak-coupling bound on the uncapped Gamma moment is refuted by the SU2 family below; this does not settle a specified Calendar running-coupling diagonal. Small first moments do not control scaled exponential moments. The capped comparison removes the route-count blowup, but evolved-law stability, growing supports, separation scheduling, and physical-time/continuum decay remain open",
            "fixed_kernel_scope": "The upstream Calendar carries one KernelChoices used by every op; no cutoff-dependent retuning of its penalty is silently substituted",
            "wilson_positive_excess": "For every continuous cost C on an actual finite Wilson configuration space, one U0 with energy(U0)<kappa*C(U0) forces E_law_beta exp(beta*kappa*C)>=c*exp(beta*delta) for all beta>=0, some c,delta>0. Product Haar full support and Z_beta<=1 are proved. A coupling-uniform upper bound therefore requires kappa*C<=energy pointwise",
            "su2_witness": "Actual determinant-one subgroup of 2x2 unitary matrices, with a=diag(i,-i), b=[[0,1],[-1,0]], z=-I. Constant links a,b,1,1 give selected axial via holonomy exactly z and squared chord 4. Distinct pairs (2k,1,u,v),(1,0,p,q) give routeEnergy>=4*(floor(radius/2)+1)*(radius+1)^4",
            "uncapped_cost_growth": "For every frame and nonempty selected support, Gamma(constantField)>=51200*(floor(radius/2)+1)*(radius+1)^4, while every SU2 Wilson energy<=12*finePeriod^4. The unnormalized predictionCost term alone forces this lower bound",
            "uncapped_obstruction_family": "For any fixed kernel, use L=3, J=j+4, radius=3*(j+7), coarsePeriod=100*(j+8), finePeriod=300*(j+8). Each step satisfies 100*(radius+1)<=finePeriod, and both periods are divisible by 4. For some j, the uncapped path moment is unbounded as beta grows, on every nonempty selected support and every basepoint",
            "uncapped_obstruction_viability": "YM.Axial.viable supplies actual Branches for every patch at every prescribed fixed positive penalty. The final existential obstruction retains these branches and fixed kernel. No entire Calendar realization, prescribed running-coupling diagonal obstruction, divergence of the actual chi-square cost, covariance lower bound, or failure of mass gap is asserted",
            "capped_alignment": "Define GammaCap=2*sum_A min(2*predictionCost+2*residualChord^2,4). The exact squared chord diameter is 4. GammaCap is nonnegative, continuous, <=Gamma, and <=8*card(A), independent of patch route count. The aligned two-tag shift is <=GammaCap(U)+GammaCap(W)",
            "capped_variance": "For arbitrary input probability, continuous frame, Branches and beta>=0, MCap=E exp(beta*penalty*GammaCap)>=1 yields actual aligned pair cost<=MCap^2-1 and Var_mu(TF)<=(1-MCap^-2)*Var_(pushed mu)(F) for every bounded measurable local gauge-invariant F. MCap<=M_uncapped and MCap<=exp(8*beta*penalty*card(A))",
            "capped_limitations": "The cap repairs the radius-dependent pointwise blowup for fixed selected support. A later periodic-line witness refutes a general coupling-uniform bound even for the smaller maximum-based capped cost. Evolved-law stability, separation decay, and mass gap remain unproved",
            "max_route_prediction": "Replace routeEnergy by the maximum squared route holonomy over all patch point pairs and orders, and axialEnergy by the maximum squared axial connector error. Both maxima are nonnegative, continuous, <=4 and <=their original sums; the route maximum is gauge invariant. The actual frame squared error is <=100*routeMaximum on either branch. Every actual prediction squared error is <=Cmax=1600*(Rmax_source+Rmax_target)+8*Amax<=12832, and Cmax<=predictionCost",
            "max_capped_alignment": "GammaMaxCap=2*sum_A min(2*Cmax+2*residualChord^2,4) is continuous, nonnegative, <=GammaCap<=Gamma and <=8*card(A). It controls the actual aligned shift. With MMaxCap=E exp(beta*penalty*GammaMaxCap), the actual pair cost is <=MMaxCap^2-1 and Var_mu(TF)<=(1-MMaxCap^-2)*Var_(pushed mu)(F). MMaxCap<=MCap; all original branches and tags remain",
            "max_capped_limitations": "The finite variance comparison remains valid, but the later periodic-line theorem refutes its proposed general uniform moment over allowed growing steps at fixed positive penalty. The failure comes from long-route accumulation and holds for every continuous frame on supports containing the origin edge. No failure of actual kernel contraction, specified Calendar diagonal, or mass gap follows",
            "su2_rotations": "rotation(t)=diag(cos(t)+i*sin(t),cos(t)-i*sin(t)) is in the actual SU2 subgroup; rotation(t)^m=rotation(m*t), rotation(pi)=-I, rotation(pi/R)^R=-I for R>0, and chord(rotation(t))^2<=t^2. These are exact Lean identities and bounds",
            "sparse_action": "For any finite configuration, energy(U)<=48*sum_edges chord(U_e)^2. A periodic axis-line field equal to g on the f links of one axis-0 line and identity elsewhere has link budget exactly f*chord(g)^2, hence energy<=48*f*chord(g)^2",
            "max_capped_witness": "With R=patch.radius and g=rotation(pi/R), an actual axial via from (R,1,0,0) to the patch center equals g^R=-I on every nontrivial fine torus. Its routeMaximum is >=4, origin-edge Cmax>=6400, and GammaMaxCap>=8 for every continuous frame and support containing that edge. Its energy<=48*f*(pi/R)^2",
            "max_capped_obstruction": "Reuse the admissible family L=3, J=j+4, f=300*(j+8), R=3*(j+7), with 100*(R+1)<=f<=200*R. For any fixed kernel, choose j with penalty*R>750000. The line witness has energy<penalty<=penalty*GammaMaxCap. For every support containing the origin edge and every continuous frame, its Wilson moment is >=c*exp(beta*delta), some c,delta>0, and unbounded as beta grows. Actual viable branches are supplied for every prescribed fixed positive penalty",
            "max_obstruction_scope": "This is a rigorous obstruction to the maximum-based capped majorant, not to the actual chi-square kernel cost, a specified full Calendar or running-coupling diagonal, physical correlations, or the mass gap. The witness uses a whole periodic line and a rigorous action upper bound, not the earlier unverified finite-segment exact-action calculation",
            "coupled_tag_comparison": "For any nonnegative coupling p(t,s) whose row and column sums equal the original likelihoods of U and W, actual localPairChi(U,W)<=sum_(t,s) p(t,s)*exp(beta*penalty*shiftEnergy(pred(U,t),pred(W,s)))-1. Weighted quadratic-over-linear convexity is proved, with the actual normalized product noise. Independent tags recover the previous bound; diagonal matching gives zero cost at identical inputs",
            "coupled_tag_variance": "Every measurable family of such couplings, together with any measurable adaptive fine-input gauge alignment, gives the actual normalized variance factor C/(1+C), where C is its average aligned coupled exponential cost under two independent draws of the actual input law. Branches and bounded measurable local gauge-invariant observables are explicit; gauge covariance preserves the original tag marginals",
            "common_tag_coupling": "A concrete measurable coupling is p(t,s)=indicator(t=s)*min(wU(t),wW(t)) + rU(t)*rW(s)/m, where rU=wU-min(wU,wW), rW=wW-min(wU,wW), m=1-sum min. The zero-residual case is handled; p is nonnegative with the exact original marginals. It equals diagonal matching at identical inputs, and its unaligned self cost is zero. local_variance_shared applies the full actual-kernel normalized bound to this explicit coupling",
            "coupling_limitations": "No transport optimality, pointwise cost improvement over independent tags in general, uniform cost under actual evolving laws, support-growth control, separation decay, or physical-time/continuum mass gap is proved. Zero self cost alone supplies no average-cost bound",
            "weighted_fallback_energy": "On the fallback branch, every tag with nonzero frameMass has axialCost<=axial_factor*(2*R+1)*facesum. For the actual recentered frame, the sum of squared internal-link chords is <=2 times that bound, also after averaging with frameMass. Nonzero joint likelihood implies the corresponding site-frame support conditions. This is a finite-patch L1 curvature bound, not a beta-scaled exponential moment",
            "tag_output_gauge": "For every measurable coarse-site gauge k(U,t), transform each sampled prediction by k(U,t), retaining its original likelihood. The resulting local density has unit mass, a positive floor and a bounded measurable envelope. Every bounded local gauge-invariant expectation, including centered second moments, agrees exactly with the original channel. No equality of full output laws or invariance of the input law is assumed",
            "anchor_gauge": "k(U,t,x)=frame(U,t,x,a(x))^-1 is measurable for any fixed patch anchor at each coarse site. Predicting from the reanchored connectors gives precisely the output-gauged prediction; the original predictorMass is unchanged",
            "tag_gauge_variance": "For any measurable coupling of the original tag likelihoods, let C be its averaged exponential shift cost between the separately output-gauged predictions. For every bounded measurable local gauge-invariant F, the original kernel obeys Var_mu(TF)<=C/(1+C)*Var_(pushed mu)(F). Integrability, original-law variance identification and the explicit common-tag coupling instance are proved",
            "plaquette_gauge_reduction": "On every coarse torus with 1!=0, an explicit continuous tree gauge sets three links of a plaquette to one and the fourth to the inverse plaquette holonomy. Its exact squared shift energy is the squared chord distance between the two original plaquette holonomies. Applied tag by tag, the normalized variance bound uses only exp(beta*penalty*[d(face(pred(U,t)),face(pred(W,s)))]^2), and the original coupled tag weights",
            "loop_target_limitations": "No uniform beta-scaled exponential moment for actual predicted plaquette holonomies under Wilson or evolved laws is proved. Eligibility alone bounds linear internal-link cost. This exact finite-plaquette reduction does not establish separation decay, sufficiently rich-state control, a fixed physical time step, or the continuum mass gap",
            "connector_loop_cancellation": "At each common connector sample y, the complete connector field is a coarse gauge transform of the unframed length-L block transports. Endpoint frames cancel around the plaquette; its chord is exactly that of the translated actual fine-field L-by-L rectangle. The normalized weighted rectangle energy R is continuous, nonnegative and <=4",
            "predictor_pair_dispersion": "D(Y)=sum_y weight(y)*bondCost(Y,Y(y)) is the normalized weighted pair-price dispersion. It is continuous, nonnegative, <=2, and >=bondCost(Y,best(Y)). On usesBest, the weighted squared prediction-to-connector mismatch is <=2D. Fallback requires D>=predictor_cut; no assumption of negligible fallback is introduced",
            "all_branch_predicted_loop": "Let B(U,r,q) be the sum of D over the four actual connectors and K=16+4/predictor_cut. Then C(U,r,q)=2R(U,q)+K*B(U,r,q) bounds chord(face(prediction(U,(r,b)),q))^2 for every site and bond tag, on every branch. C is nonnegative, measurable under Branches, <=8+8K, and independent of the bond tag. On the all-best event the sharper coefficient 16 replaces K. Pairwise squared loop distance is <=2C(U,r,q)+2C(W,s,q)",
            "weighted_loop_moment": "M=E_mu sum_t likelihood(U,t)*exp(2*beta*penalty*C(U,t.site,q))>=1 is finite for fixed parameters. The bond tags sum out exactly, leaving the original product of frameMass weights. Under independent tag coupling the averaged loopExpCost is <=M^2-1. Consequently the original kernel has Var_mu(TF)<=q(M^2-1)*Var_(pushed mu)(F) for bounded measurable gauge-invariant plaquette observables on a nontrivial coarse torus; q(D)=D/(1+D)",
            "weighted_loop_limitations": "This is a reduction to a concrete weighted rectangle/connector-dispersion exponential moment. Its uniform boundedness in weak coupling and the actual calendar, stability under evolved laws, sufficient observable classes and growing supports, separation scheduling and physical-time/continuum passage remain unproved. The new cost has not been proved smaller than every older surrogate, nor has a uniform bound or a counterexample to that bound been established",
            "smoothed_rectangle_action": "The actual J-fold roll weight is <=1/card(Small)=L^-4. If 2*patch.radius<finePeriod, torus translations are injective on the patch, and the normalized rectangle energy satisfies R(U,q)<=512*Wilson.energy(U), uniformly in block size, averaging depth and period. Proof retains filling multiplicities and all four dimensions. This controls only the raw rectangle term by the total action; it supplies neither connector-dispersion control nor a volume-uniform exponential moment",
            "rectangle_moment_barrier": "For every input probability, beta>=0 and Branches, the exact weighted-loop majorant satisfies M>=exp(4*beta*penalty*E_mu R), by C>=2R, normalization of the original tag law, and Jensen. Thus a uniform M requires beta*E_mu R uniformly bounded. This is a necessary condition on the surrogate, not an obstruction to the actual kernel or to mass gap",
            "actual_su2_predictor_mean": "Explicit quaternion coordinates preserve the actual external SU2 gauge's products, inverses, price and normalized chord, and every unit quaternion is decoded to that matrix group. For any connector Y, M=sum weight*encode(Y), dispersion=1-||M||^2, M=||M||*encode(best(Y)), and ||M-encode(best(Y))||=1-||M||<=dispersion. This includes M=0 and does not assume minimizer uniqueness",
            "noncommutative_average_cancellation": "For any four quaternion fields of norm<=1 with the same nonnegative normalized weights, ||mean(abcd)-mean(a)mean(b)mean(c)mean(d)|| <= (3/2)*sum of their weighted variances. The exact six-covariance expansion, not commutativity, gives this bound. With unit predictions whose mean defects are <=variance, squared loop chord is <=2*||mean(abcd)-1||^2+50*sum variance^2",
            "averaged_su2_loop_control": "For actual connector loop samples L_y, define A=||sum_y weight(y)*encode(L_y)-1||^2 and B2=sum of four connector dispersions squared. Exactly A=R-dispersion(loopSamples), so 0<=A<=4. Cavg=2A+(50+4/predictor_cut^2)*B2 bounds the actual SU2 predicted plaquette squared chord on every site tag, bond tag and predictor branch. The all-best branch uses 50. Cavg is nonnegative, measurable under Branches and <=8+16*(50+4/predictor_cut^2); pairwise loop squared distance is <=2Cavg(U)+2Cavg(W)",
            "averaged_su2_moment": "For every SU2 input probability and beta>=0 with Branches, Mavg=E_mu sum_r frameWeight(U,r)*exp(2*beta*penalty*Cavg(U,r,q))>=1 is finite at fixed parameters. Original bond tags sum out exactly. Independent comparison tags give actual loopExpCost average<=Mavg^2-1 and Var_mu(TF)<=q(Mavg^2-1)*Var_(pushed mu)(F) for bounded measurable gauge-invariant plaquette observables on a nontrivial coarse torus",
            "averaged_su2_limitations": "The bound retains averaging before the loop norm and charges nonlinear connector errors to squared dispersion. It is not claimed to be pointwise smaller than the older cost everywhere. The group-valued loop mean is not the Gaussian average of real circulation: radial bias and nonlinear effects still need estimates. No uniform Mavg under Wilson/evolved laws, uniform scale schedule, decay with separation, continuum passage or mass gap is proved. These improvements are specific to the explicit SU2 gauge",
            "directional_su2_control": "For M=sum weight*encode(shared connector loop), H is the squared chord of M/||M|| when M!=0 and is 4 at zero. The exact measurable scalar formula uses rectangle energy and loop dispersion. Every actual predictor branch satisfies loopChord^2<=Cdir=2H+(200+4/predictor_cut^2)*B2. For M=a*1 with a>0, H=0, so radial bias is removed from this term. Squared connector dispersion remains",
            "refined_su2_moment": "Cref=min(Cavg,Cdir) is measurable, nonnegative and bounds every actual predicted loop. Under the original likelihood weights, Mref=E sum_t likelihood*exp(2*beta*penalty*Cref), with exact site-tag expansion and Mref<=Mavg. Independent comparison cost is <=Mref^2-1 and Var(TF)<=q(Mref^2-1)*Var_pushed(F). This is a pointwise improvement of the previous certified control",
            "directional_limitations": "No uniform Mref under Wilson or evolved laws, configuration-dependent frame concentration, squared-dispersion moment control, scale schedule, separation decay, continuum bridge or mass gap is proved. The separate Gaussian directional calculation applies only to fixed commuting frames and is not Lean verified",
            "actual_connector_gradient": "For every Gauge and every original frame tag, the connector change between neighboring sample points is bounded by the source and target framed fine-link chords plus an L-by-1 strip of actual plaquette chords. The exact ordered noncommutative identity is proved, including coincident axes. Squaring costs a factor 3 and L times the sum of the strip's squared tile chords",
            "weighted_connector_gradient": "If 2*patch.radius<finePeriod, original sampling weights give weighted strip square <=2*Wilson.energy/L^2 and weighted connector gradient <=3*(source frameGradient+target frameGradient)+6*energy/L^2. A parameterized estimate retains any bound max(weight)<=W: weighted strip energy <=2*L^2*W*energy. The action is total fine action, not a localized or volume-uniform law estimate",
            "frame_fourth_power_target": "For each endpoint and direction, frameGradient^2<=L^-4*frameFourth, with a generic weighted Cauchy-Schwarz version retaining W. For every nonzero-likelihood fallback tag, frameFourth<=8*axial_factor*(2*radius+1)*facesum. This retains the actual eligibility condition; no stronger frame regularity is inferred",
            "connector_gradient_limitations": "No Lean sampling Poincare inequality, uniform max(weight)<=C/(J^2*L^4), localization of total action, scale-independent fourth-power estimate for the selected frames, evolved-law exponential moment, covariance decay or mass gap is proved. Separate sampling arguments and axial-family counting formulas are analytic and numerically checked, not part of this Lean replay",
            "exceptional_sample_predictor": "For the actual SU2 connector and original roll weights, let q be the weight of an exceptional finite set A and suppose distance(Y(x),u)<=epsilon off A, with epsilon>=0. Then ||mean(Y)-u||<=epsilon+2q, bondCost(Y,u)<=epsilon^2/2+2q, dispersion(Y)<=epsilon^2+4q, and distance(best(Y),u)<=2(epsilon+2q). If epsilon^2/2+2q<predictor_cut the actual predictor takes the best branch for every bond tag",
            "exceptional_sample_loop": "For a coarse reference V with faceValue(V,q)=1 and exceptional masses q_e for the four actual connectors, every predictor branch satisfies loopChord^2<=16*sum_e(epsilon_e+2q_e)^2+(4/predictor_cut^2)*sum_e(epsilon_e^2/2+2q_e)^2. Exact constancy off the exceptional sets gives (64+16/predictor_cut^2)*sum_e q_e^2. The sums retain all four oriented plaquette positions, including repeated edges",
            "exceptional_sample_limitations": "The flat reference and off-set connector estimates are hypotheses. No axial-family classification, exceptional-mass tail under Wilson/evolved laws, measurable optimization over references/sets, uniform exponential moment, separation decay, continuum bridge or mass gap is proved by this module",
            "automatic_exceptional_control": "For each actual connector sample y, a plaquette tree gauge gives an explicit globally flat reference V_y. The exceptional set is exactly {x: distance(connector_e(x),V_y(e))>epsilon}. Its original roll mass and resulting all-branch budget B_y are measurable under Branches. For epsilon>=0, the finite minimum over y bounds the actual predicted loop. Cauto=min(Cref,min_y B_y) is nonnegative, measurable, bounded by the previous constant envelope and pointwise <=Cref. Flat-reference recovery and sparse-support comparison are checked on nondegenerate coarse plaquettes",
            "automatic_loop_moment": "Under the original likelihood, Mauto=E_mu sum_t likelihood(U,t)*exp(2*beta*penalty*Cauto(U,t.1,q,epsilon)) has exact site-tag expansion, is finite at fixed parameters, and satisfies 1<=Mauto<=Mref for beta>=0. For epsilon>=0, independent comparison cost is <=Mauto^2-1, giving the same actual plaquette variance contraction with contractionRatio(Mauto^2-1). The input probability may be Wilson or an evolved law; no stationarity or closure assumption is introduced",
            "automatic_limitations": "No uniform Mauto bound, actual-law exceptional-mass tail, selected-history estimate, sufficient growing-support observable extension, separation decay, physical-time/continuum bridge or mass gap is proved. A separate axis-family numerical probe compares a single candidate reference with the previous cost; it does not compute the exact automatic minimum or establish an input-law estimate",
            "connector_first_moment": "For m_e=sum_x weight(x)*distance(connector_e(x),V_e), where faceValue(V,q)=1, every actual predictor branch satisfies loopChord^2<=(16+4/predictor_cut^2)*sum_e m_e^2. Thus m_e^2<=b*E at all four oriented edges gives loopChord^2<=(64+16/predictor_cut^2)*b*E. Bond cost<=m, best distance<=2m, and dispersion<=2m are also checked",
            "connector_first_moment_limitations": "The flat reference and first-moment bounds remain hypotheses. Separate noncommuting-axis arguments supply localized energy bounds for a deterministic line family; the axis geometry, counting and roll peak estimate are not Lean verified here. No Wilson/evolved-law exponential moment, uniform contraction, separation decay or mass gap is proved",
            "minimizing_frame_rows": "For any finite SU2 transport array T with T(x,x,k)=1 and any global minimizing frame h, the symmetric incoming/outgoing full row mean m_x is a strictly positive multiple of encode(h_x), including the self term h_x/N. With s=average encode(h), ||s||*distance(h_x,s/||s||)<=2*||m_x-s|| whenever s!=0. The norm is taken after averaging, retaining cancellation; ||m_x-s|| is also bounded by the symmetric average path chord. No reciprocity assumption or minimizer uniqueness is needed",
            "minimizing_frame_score": "The normalized constant-frame score e gives ||s||^2>=1-4e. For e<=3/16, any nonnegative sample weights give sum w*distance(h_x,s/||s||)<=4*sum w*||m_x-s||<=4*sum w*rowChord_x. The actual center-pinned upstream minimizer is a free global minimizer, and the bound applies relative to any reference frame a with score_U(a)<=3/16",
            "minimizing_frame_application": "On the actual usesMin branch, the center-rooted axial reference has score<=frame_cut^2/2, so frame_cut^2<=3/8 discharges the score hypothesis for every original frame tag. For every prescribed positive penalty, a viable kernel exists satisfying this cutoff bound and Branches on every patch. This is an existential compatible choice, not a change to a prescribed selected history",
            "minimizing_frame_limitations": "The exact row error still depends on the actual minimizing frame; no uniform curvature or Wilson/evolved-law exponential-moment estimate for it is proved. The path-chord majorant may lose cancellation. Fallback frames, growing supports, separation scheduling and the physical-time/continuum bridge remain separate obligations. The noncommuting-axis geometry and numerical stationary frames are not promoted to Lean proofs or certified selected minimizers",
            "coupled_frame_transport": "The actual connector is a minimizing frame for the source transports expressed in the target frame carried back by the connector segment. Constant one minimizes the target-frame transport score. Their distance is exactly the chord of A_xyk*p_y*B_xyk^-1*p_x^-1, with both endpoint frames canceled. The target usesMin branch has framed path chord<=21*frame_cut; a viable kernel with frame_cut<=1/168 exists",
            "coupled_frame_row": "The baseline-subtracted price perturbation is <=distance(T,K)*distance(h_x,h_y). The exact coupled row error is <=symmetricAverage(distance(T,K))+delta*average(distance(h,1)). Positive minimizing-row alignment, mean r*1 with r>=3/4, baseline row lambda*1 with lambda>=1-delta^2/2, and delta<=1/8 give the pointwise factor 4. Scalar and weighted implications from the stated coercivity and row hypotheses are checked",
            "coupled_frame_limitations": "The complete D_w<=32*(E+Ew) finite stability proof is written analytically and numerically stressed, but the global coercivity expansion and averaged Cauchy-Schwarz/Jensen bridges are not yet combined into an unconditional Lean theorem. No actual-law uniform ribbon moment, generic fallback estimate, separation decay or mass gap is proved",
            "capped_dispersion_moment": "For beta,eta>0, b,t,Q>=0 and 0<=D<=min(1,bQ), exp(t*beta*D^2)-1 <= [2*t*b^2/(beta*eta^2)]*exp((t*b+eta)*beta*Q). Integration gives an explicit 1/beta error from a stated linear-energy MGF bound. Guarding D by any measurable event requires the energy bound only on that event. The actual connector and the complete original likelihood mixture inherit the result under Branches; no tag law is replaced",
            "capped_dispersion_wilson": "The exact global Wilson energy tilt is Z((1-a)*beta)/Z(beta). A continuous local squared-chord energy Q<=2*Wilson.energy has MGF at most Z((1-2s)*beta)/Z(beta) for s,beta>=0. This retains the partition ratio and supplies no volume-uniform estimate for it. The SU2 imaginary trace vanishes identically, distinguishing that observable from the required curvature energy",
            "capped_dispersion_limitations": "The local energy domination and its linear-energy exponential moment remain explicit hypotheses for actual evolved laws. The good-event estimate does not control its complement. Gaussian curvature projection estimates and a coherent-Gaussian counterexample to coordinate-tail inference are separate analytic/model diagnostics, not Wilson/evolved-law estimates. No uniform contraction, separation decay, continuum identification or mass gap is proved",
            "blocking_energy_moment": "Exact noise chord tilts retain penalty partition ratios, including negative tilted parameters. The product tilt and actual likelihood mixture give a local-energy exponential transfer to the pushed law for any input probability. Shared and repeated plaquette edges are counted explicitly by edgeLoad; source-moment hypotheses remain explicit",
            "blocking_energy_limitations": "No uniform predicted-energy moment, iteration-stable exponent, evolved-law Gaussian domination, mass-gap decay or physical-time bridge is proved. Analytic noise-threshold and coefficient-budget calculations are separate from the Lean replay",
            "predictor_radial_comparison": "Exact radial subtraction and original-weight finite comparisons for the actual best predictor, with both mean radii retained. This does not formalize the analytic derivative, minimizing-frame Hessian, or joint source-law estimates.",
            "all_branch_loop_mean_remainder": "The actual predicted plaquette differs from its original shared-sample loop mean by at most max(5/2,2/predictor_cut) times the sum of connector dispersions, on every branch and tag. Includes a quadratic conjugation bound and a conditional remainder interface. The full finite-geometry Taylor estimate and its moment closure are analytic, not formal endpoints.",
            "quadratic_frame_jets": "Exact degree-two quaternion-jet algebra cancels internal frames and all second frame coefficients in a loop. Products of separately averaged coefficients differ from the shared-sample coefficient by six original-weight covariances and explicit radial corrections. Equal-linear bond corrections with a site-gradient part contribute only their coarse curl. The actual minimizing-frame derivative, normalization Taylor bridge, analytic bond-covariance formula, uniform higher remainder, and evolved-law moments are not claimed as formal endpoints.",
            "remaining": "Bound the refined directional/averaged and squared-dispersion exponential moment or a sharper actual predicted-loop cost, then extend the output-gauge comparison to sufficient observables and growing supports under evolving laws; then prove separation scheduling and the physical-time/continuum bridge. General uniform moments for both the sum-based and maximum-based capped surrogates are refuted",
        },
    )

    def save():
        temporary = out / "result.tmp"
        temporary.write_text(json.dumps(record, indent=2) + "\n")
        temporary.replace(out / "result.json")

    def capture(argv, cwd=source):
        return subprocess.check_output(argv, cwd=cwd, env=env, text=True).strip()

    def run(label, argv, lean_env, strict=True):
        entry = dict(label=label, argv=argv, cwd=str(source))
        record["commands"].append(entry)
        save()
        result = subprocess.run(argv, cwd=source, env=lean_env, capture_output=True, text=True)
        log = out / (label + ".log")
        log.write_text(result.stdout + result.stderr)
        entry.update(exit_code=result.returncode, log=log.name, sha256=digest(log))
        save()
        require(result.returncode == 0, label + " failed; see " + str(log))
        if strict:
            require(not re.search(r"\b(?:error|warning):", log.read_text()), label + " emitted diagnostics")
        return log.read_text()

    try:
        save()
        require(capture(["git", "rev-parse", "HEAD"], checkout) == PINS["revision"], "Wrong upstream pin")
        require(not capture(["git", "status", "--porcelain", "--untracked-files=no"], checkout),
                "Modified upstream sources")
        for rel, expected in PINS["sha256"].items():
            require(digest(checkout / rel) == expected, "Pinned input changed: " + rel)
        dependencies = json.loads((source / "lake-manifest.json").read_text())["packages"]
        for dep in dependencies:
            package = source / ".lake/packages" / dep["name"]
            require(capture(["git", "rev-parse", "HEAD"], package) == dep["rev"], "Wrong dependency pin")
            require(not capture(["git", "status", "--porcelain", "--untracked-files=no"], package),
                    "Modified dependency: " + dep["name"])
        record["dependencies"] = [{"name": d["name"], "revision": d["rev"]} for d in dependencies]
        version = capture(["lake", "env", "lean", "--version"])
        require("version 4.32.0," in version, "Wrong Lean version")
        record["lean_version"] = version
        lean = capture(["lake", "env", "which", "lean"])
        base = capture(["lake", "env", "printenv", "LEAN_PATH"])
        lean_env = dict(env, LEAN_PATH=os.pathsep.join([str(out), str(upstream_objects), base]))
        modules = ym_closure(source)
        generic = ROOT / "UnifiedTheory/Clay/YangMills/FiniteFrameAlignment.lean"
        integration = ROOT / "external/yang_mills"
        new_sources = [generic, integration / "FrameAlignment.lean", integration / "PredictorAlignment.lean",
                       integration / "FrameTransportControl.lean", integration / "RoutePlaquetteControl.lean",
                       integration / "WilsonPlaquetteMoments.lean", integration / "WilsonConnectorMoments.lean",
                       integration / "WilsonKernelNoise.lean", integration / "PushedLaw.lean",
                       integration / "CoarsePlaquetteGeometry.lean", integration / "PushedPlaquetteMoments.lean",
                       integration / "PushedIteration.lean", integration / "LocalKernelNoise.lean",
                       integration / "KernelVarianceContraction.lean", integration / "FiniteProductSeparation.lean",
                       integration / "ProductNoiseSeparation.lean", integration / "KernelConditionalSeparation.lean",
                       integration / "SeparatedPlaquetteContraction.lean", integration / "BoundedKernelTransfer.lean",
                       integration / "BoundedLocalCovariance.lean", integration / "LocalCovarianceIteration.lean",
                       integration / "QuadraticNoiseComparison.lean", integration / "NoiseObservableComparison.lean",
                       integration / "PairwiseVarianceTransfer.lean", integration / "LocalPairwiseContraction.lean",
                       integration / "AlignedPairwiseVariance.lean", integration / "GaugeAlignedContraction.lean",
                       integration / "ConditionalPairwiseVariance.lean", integration / "NormalizedGaugeContraction.lean",
                       integration / "TransportGaugeAlignment.lean", integration / "PathFrameCurvature.lean",
                       integration / "WilsonExponentialObstruction.lean",
                       integration / "SU2ConstantField.lean",
                       integration / "SU2RouteCostGrowth.lean",
                       integration / "SU2MajorantObstruction.lean",
                       integration / "CappedTransportAlignment.lean",
                       integration / "MaxRoutePrediction.lean",
                       integration / "MaxCappedAlignment.lean",
                       integration / "SU2Circle.lean",
                       integration / "SparseWilsonEnergy.lean",
                       integration / "AxisLineTransport.lean",
                       integration / "AxisLinePatch.lean",
                       integration / "MaxMomentObstruction.lean",
                       integration / "CoupledTagComparison.lean",
                       integration / "CoupledTagVariance.lean",
                       integration / "CommonTagCoupling.lean",
                       integration / "EligibleFrameEnergy.lean",
                       integration / "TagGaugeKernel.lean",
                       integration / "TagGaugeComparison.lean",
                       integration / "TagGaugeVariance.lean",
                       integration / "PlaquetteTagGauge.lean",
                       integration / "ConnectorLoopGeometry.lean",
                       integration / "PredictorDispersion.lean",
                       integration / "PredictionLoopBound.lean",
                       integration / "WeightedLoopMoment.lean",
                       integration / "SmoothedRectangleAction.lean",
                       integration / "SU2QuaternionBridge.lean",
                       integration / "QuaternionWeightedMean.lean",
                       integration / "QuaternionLoopCancellation.lean",
                       integration / "AveragedPredictionLoop.lean",
                       integration / "AveragedLoopMoment.lean",
                       integration / "DirectionalPredictionLoop.lean",
                       integration / "RefinedLoopMoment.lean",
                       integration / "ConnectorGradient.lean",
                       integration / "WeightedConnectorGradient.lean",
                       integration / "ExceptionalConnectorSamples.lean",
                       integration / "AutomaticExceptionalControl.lean",
                       integration / "AutomaticLoopMoment.lean",
                       integration / "ConnectorFirstMoment.lean",
                       integration / "MinimizingFrameRows.lean",
                       integration / "CoupledFrameTransport.lean",
                       integration / "CappedDispersionMoment.lean",
                       integration / "BlockingEnergyMoment.lean",
                       integration / "PredictorRadialResponse.lean",
                       integration / "PredictionLoopRemainder.lean",
                       integration / "PredictionQuadraticJet.lean"]
        inputs = new_sources + [Path(__file__).resolve(), ROOT / "scripts/verify_external_yang_mills.py",
                                integration / "pins.json", integration / "lean-toolchain"]
        before = {str(p.relative_to(ROOT)): digest(p) for p in inputs}
        upstream_before = {str(p.relative_to(checkout)): digest(p) for _, p in modules}
        record.update(source_sha256=before, upstream_source_sha256=upstream_before)
        fresh_objects = set()
        imported = {}

        def check_deps(label, path):
            paths = run(label + "-deps", [lean, "--deps", str(path)], lean_env).splitlines()
            for raw in paths:
                obj = Path(raw).resolve()
                require(obj.is_file(), "Missing imported object: " + raw)
                if "/YM/" in str(obj):
                    require(obj in fresh_objects, "YM dependency was not freshly rebuilt: " + raw)
                imported[str(obj)] = digest(obj)

        for module, path in modules:
            label = module.replace(".", "_")
            target = upstream_objects / (module.replace(".", "/") + ".olean")
            target.parent.mkdir(parents=True, exist_ok=True)
            check_deps(label, path)
            run(label, [lean, "--root=" + str(source), "-o", str(target), str(path)], lean_env, strict=False)
            fresh_objects.add(target.resolve())
        record["upstream_rebuilt_modules"] = [m for m, _ in modules]
        for path in new_sources:
            check_deps(path.stem, path)
            run(path.stem, [lean, "--root=" + str(path.parent), "-o", str(out / (path.stem + ".olean")),
                            str(path)], lean_env)
        names = [PREFIX + module + "." + n for module, ns in ENDPOINTS.items() for n in ns]
        audit = out / "Audit.lean"
        audit.write_text("import PredictionQuadraticJet\n" + "\n".join("#print axioms " + n for n in names) + "\n")
        record["axioms"] = check_axioms(run("axioms", [lean, str(audit)], lean_env), names)
        require(before == {str(p.relative_to(ROOT)): digest(p) for p in inputs}, "Local source changed")
        require(upstream_before == {str(p.relative_to(checkout)): digest(p) for _, p in modules},
                "Upstream source changed")
        require(imported == {p: digest(Path(p)) for p in imported}, "Imported objects changed")
        record["imported_direct_objects_sha256"] = imported
        record["object_sha256"] = {str(p.relative_to(out)): digest(p) for p in sorted(out.rglob("*.olean"))}
        record["evidence_sha256"] = {p.name: digest(p) for p in sorted(out.iterdir())
                                     if p.is_file() and p.name not in {"result.json", "result.tmp"}}
        require(not capture(["git", "status", "--porcelain", "--untracked-files=no"], checkout),
                "Upstream changed during replay")
        record.update(status="passed", deterministic_frame_alignment_checked=True,
                      deterministic_predictor_alignment_checked=True, all_frame_branches_checked=True,
                      wilson_outer_tail_reduction_checked=True, geometric_plaquette_reduction_checked=True,
                      plaquette_moment_decay_proved=True, loop_moment_decay_proved=True,
                      uniform_fixed_patch_frame_tail_decay_proved=True,
                      axial_connector_moment_bound_checked=True, fixed_patch_prediction_tail_decay_proved=True,
                      noise_moment_bound_checked=True, kernel_mean_error_decay_checked=True,
                      pushed_probability_finite_iteration_checked=True, pushed_plaquette_recurrence_checked=True,
                      viable_kernel_finite_chain_checked=True,
                      local_kernel_variance_contraction_checked=True, plaquette_kernel_variance_contraction_checked=True,
                      covariance_decomposition_checked=True,
                      endpoint_separated_conditional_factorization_checked=True, separated_covariance_transport_checked=True,
                      separated_plaquette_correlation_bound_checked=True,
                      bounded_measurable_transfer_checked=True, actual_kernel_locality_checked=True,
                      finite_chain_covariance_bound_checked=True, support_growth_loss_floor_checked=True,
                      quadratic_noise_chi_square_checked=True, tag_mixture_chi_square_checked=True,
                      bounded_observable_noise_comparison_checked=True,
                      actual_output_pairwise_variance_checked=True, two_input_quadratic_variance_checked=True,
                      adaptive_gauge_aligned_variance_checked=True, conditional_variance_ratio_checked=True,
                      explicit_path_alignment_checked=True, single_input_exponential_reduction_checked=True,
                      cover_closed_path_curvature_checked=True, path_alignment_first_moment_checked=True,
                      wilson_positive_excess_obstruction_checked=True,
                      actual_su2_constant_field_checked=True,
                      unnormalized_route_cost_growth_checked=True,
                      uniform_uncapped_path_majorant_refuted_for_general_steps=True,
                      capped_alignment_variance_checked=True,
                      max_route_prediction_checked=True,
                      max_capped_alignment_variance_checked=True,
                      exact_small_su2_rotations_checked=True,
                      actual_periodic_line_witness_checked=True,
                      uniform_max_capped_majorant_refuted_for_general_steps=True,
                      tag_coupling_chi_square_checked=True,
                      tag_coupling_normalized_variance_checked=True,
                      explicit_common_tag_coupling_checked=True,
                      fallback_support_energy_checked=True,
                      tag_dependent_output_gauge_checked=True,
                      tag_gauge_coupled_variance_checked=True,
                      plaquette_loop_comparison_checked=True,
                      shared_connector_frame_cancellation_checked=True,
                      weighted_connector_dispersion_checked=True,
                      all_predictor_branches_loop_control_checked=True,
                      weighted_loop_moment_variance_checked=True,
                      smoothed_rectangle_action_checked=True,
        actual_su2_quaternion_predictor_checked=True,
        noncommutative_loop_average_cancellation_checked=True,
        all_branch_squared_dispersion_control_checked=True,
        averaged_loop_moment_variance_checked=True,
        directional_loop_control_checked=True,
        refined_loop_moment_variance_checked=True,
        actual_connector_gradient_checked=True,
        weighted_strip_curvature_checked=True,
        fallback_frame_fourth_bound_checked=True,
        exceptional_sample_predictor_checked=True,
        all_branch_exceptional_loop_checked=True,
        automatic_exceptional_control_checked=True,
        automatic_loop_moment_variance_checked=True,
        connector_first_moment_loop_checked=True,
        minimizing_frame_row_optimality_checked=True,
        coupled_frame_transport_checked=True, capped_dispersion_moment_reduction_checked=True, blocking_energy_moment_transfer_checked=True,
        predictor_radial_comparison_checked=True,
        all_branch_loop_mean_remainder_checked=True,
        quadratic_frame_jet_cancellation_checked=True,



                      universal_viable_kernel_exists_checked=True,
                      endpoint_count=len(names))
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
