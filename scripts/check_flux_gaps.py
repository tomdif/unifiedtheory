#!/usr/bin/env python3
"""Replay the flux-gap certificates and audit the named Lean endpoints."""
import argparse
import json
import math
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
MODULES = ('winding_hamiltonian_gap', 'shape_transfer_gap', 'winding_vacuum_selection',
           'joint_flux_gap', 'wilson_line_gap', 'wilson_flux_gap')
WILSON_MODULES = ('wilson_growing_box_gap', 'wilson_neutral_reduction', 'wilson_thermal_bound',
                  'wilson_large_volume', 'wilson_thermal_extension', 'wilson_fixed_clock',
                  'wilson_scale_endpoint', 'wilson_dyadic_test', 'wilson_local_pressure',
                  'wilson_momentum_upper', 'wilson_signal_threshold', 'wilson_band_upper',
                  'wilson_odd_upper', 'wilson_band_rigidity', 'wilson_staple_relaxation',
                  'wilson_cut_rotations', 'wilson_rotation_stability', 'wilson_orientation_sum',
                  'wilson_path_sign', 'wilson_straight_segments', 'wilson_orientation_curvature',
                  'wilson_vacuum_token', 'wilson_growing_rank', 'wilson_exponential_tests',
                  'wilson_count_bands', 'wilson_entropy_seed', 'wilson_entropy_extension',
                  'wilson_shifted_resolvent', 'wilson_slab_periods', 'wilson_pressure_windows',
                  'wilson_box_extension', 'wilson_polynomial_boxes',
                  'wilson_cumulative_pressure', 'wilson_average_cut', 'wilson_thin_clock',
                  'wilson_bridge_paths', 'wilson_finite_wall', 'wilson_aspect_pressure',
                  'wilson_clock_curvature', 'wilson_rectangle_deficit', 'wilson_purity_response',
                  'wilson_size_average', 'wilson_response_window',
                  'wilson_heat_response', 'wilson_patch_gap', 'wilson_patch_discretization',
                  'wilson_typical_patch', 'wilson_star_gap', 'wilson_buffer_gap',
                  'wilson_slab_truncation', 'wilson_log_strip', 'wilson_wall_bit',
                  'wilson_purity_angle', 'wilson_link_reveal', 'wilson_cut_information',
                  'wilson_conditional_link', 'wilson_820_replay', 'wilson_aspect_seed',
                  'wilson_mk_window', 'wilson_mk_strong', 'wilson_mk_column')
WILSON_PYTHON_ONLY = ('wilson_neutral_extension', 'wilson_neutral_closure',
                      'wilson_scale_closure', 'wilson_thermal_closure',
                      'wilson_pressure_dynamics', 'wilson_increment_dynamics',
                      'wilson_adjoint_dynamics', 'wilson_pressure_upper',
                      'wilson_record_upper', 'wilson_spectral_upper', 'wilson_local_record_upper',
                      'wilson_odd_density', 'wilson_source_upper', 'wilson_graph_exclusion',
                      'wilson_odd_sharpness', 'wilson_source_rigidity', 'wilson_staple_trig',
                      'wilson_grid_erasure', 'wilson_rotation_lower', 'wilson_odd_pressure_test',
                      'wilson_source_limit', 'wilson_rectangle_algebra', 'wilson_gradient_further',
                      'wilson_odd_grid', 'wilson_source_further', 'wilson_cell_curvature',
                      'wilson_plaquette_collective', 'wilson_curvature_pointwise',
                      'wilson_sequence_selection', 'wilson_marked_rectangles',
                      'wilson_plaquette_limit', 'wilson_plaquette_nonlinear',
                      'wilson_local_jacobian', 'wilson_vacuum_size',
                      'wilson_growing_tests', 'wilson_rare_band', 'wilson_sparse_links',
                      'wilson_boolean_cubics', 'wilson_mean_direct', 'wilson_orientation_counts',
                      'wilson_balanced_counts', 'wilson_dyadic_transport',
                      'wilson_separated_records', 'wilson_maxwell_obstruction',
                      'wilson_threshold_insertion', 'wilson_count_characteristic',
                      'wilson_stencil_sums', 'wilson_adjoint_pressure', 'wilson_coarse_pressure',
                      'wilson_conditional_affinity', 'wilson_swap_coupling', 'wilson_finite_entropy',
                      'wilson_delayed_entropy', 'wilson_holonomy_tails',
                      'wilson_swarm_sectors', 'wilson_swarm_819_sectors', 'wilson_swarm_bridge',
                      'wilson_two_cut_scales', 'wilson_seam_score', 'wilson_bridge_entropy',
                      'wilson_sym9_attenuation', 'wilson_polar_block', 'wilson_joint_cut',
                      'wilson_clock_propagation', 'wilson_cut_dictionary', 'wilson_cut_probes',
                      'wilson_bulk_trace', 'wilson_pin_comparison', 'wilson_skew_area',
                      'wilson_residual_test', 'wilson_local_suppression', 'wilson_score_transport',
                      'wilson_shift_restriction', 'wilson_fewer_shapes', 'wilson_posterior_score',
                      'wilson_link_influence', 'wilson_link_diameter',
                      'wilson_dilation_response', 'wilson_regression_score', 'wilson_swarm_820',
                      'wilson_pressure_exit', 'wilson_rg_exit_audit', 'wilson_wall_strip',
                      'wilson_same_cut', 'wilson_mk_interval', 'wilson_mk_comparison',
                      'wilson_mk_interpolation', 'wilson_window_reflection',
                      'wilson_window_gauge', 'wilson_window_thermal')
WILSON_WITNESSES = (('wilson_isotropic_bound', '805'), ('wilson_strong_extension', '810'))
AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}


def compare(old, new, path):
    """Allow cross-library variation only on floating diagnostics."""
    if type(old) is not type(new):
        raise ValueError(f'Type mismatch at {path}')
    if isinstance(old, dict):
        if old.keys() != new.keys():
            raise ValueError(f'Different fields at {path}')
        for k in old:
            compare(old[k], new[k], f'{path}.{k}')
    elif isinstance(old, list):
        if len(old) != len(new):
            raise ValueError(f'Different lengths at {path}')
        for i, (x, y) in enumerate(zip(old, new)):
            compare(x, y, f'{path}[{i}]')
    elif isinstance(old, float):
        if not math.isclose(old, new, rel_tol=5e-9, abs_tol=2e-10):
            raise ValueError(f'Float mismatch at {path}, {old} vs {new}')
    elif old != new:
        raise ValueError(f'Mismatch at {path}, {old} vs {new}')


def records(modules):
    for name in modules:
        result = subprocess.check_output([sys.executable, '-B', f'scripts/{name}.py'], cwd=ROOT)
        saved = (ROOT / 'data' / f'{name}.json').read_bytes()
        compare(json.loads(saved), json.loads(result), name)
        status = 'byte-identical' if saved == result else 'matched with float tolerance'
        print(f'{name}  {status}', flush=True)


def audit(check, output):
    module = check.stem
    requested = re.findall(r'^#print axioms (\S+)', check.read_text(), re.M)
    hits = re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", output)
    actual = [n.rsplit('.', 1)[-1] for n, _ in hits]
    if not requested or requested != actual or len(set(actual)) != len(actual):
        raise ValueError(f'Incomplete or duplicate audit for {module}\n{output}')
    for declaration, dependencies in hits:
        extra = set(re.findall(r'[\w.]+', dependencies)) - AXIOMS
        if extra:
            raise ValueError(f'Unexpected axioms in {declaration}  {extra}')
    return hits


def lean(modules):
    names = [name.title().replace('_', '') for name in modules]
    subprocess.run(['lake', 'build', *['UnifiedTheory.Audit.'+m for m in names]],
                   cwd=ROOT, check=True)
    count = 0
    for module in names:
        check = ROOT / 'scripts' / f'Check{module}.lean'
        output = subprocess.check_output(['lake', 'env', 'lean', str(check)], cwd=ROOT, text=True)
        hits = audit(check, output)
        count += len(hits)
        print(f'{module}  {len(hits)} declarations', flush=True)
    return count


def isotropic(name, endpoint, with_lean):
    # The external comparison has its own integer and Arb witness verifier.
    command = [sys.executable, '-B', f'scripts/{name}.py']
    if with_lean:
        command.append('--lean')
    result = subprocess.run(command, cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    if result.returncode:
        raise RuntimeError(result.stdout)
    print(f'{name}  interval certificate and witnesses matched', flush=True)
    if not with_lean:
        return 0
    # The sibling RectThermal build also prints its own declarations.
    selected = []
    for line in result.stdout.splitlines():
        if line.startswith("'WilsonRect.") and endpoint in line.split("'")[1]:
            selected.append(line)
        elif selected and '[' in selected[-1] and ']' not in selected[-1]:
            selected[-1] += ' '+line
    module = name.title().replace('_', '')
    hits = audit(ROOT / 'scripts' / f'Check{module}.lean', '\n'.join(selected))
    print(f'{module}  {len(hits)} declarations', flush=True)
    return len(hits)


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--python-only', action='store_true', help='Skip the targeted Lean build and audits.')
    ap.add_argument('--wilson', action='store_true',
                    help='Include the extended Wilson checks. Requires python-flint and the sibling mass-gap project.')
    options = ap.parse_args()
    modules = MODULES + (WILSON_MODULES if options.wilson else ())
    records(modules + (WILSON_PYTHON_ONLY if options.wilson else ()))
    count = lean(modules) if not options.python_only else 0
    if options.wilson:
        for name, endpoint in WILSON_WITNESSES:
            count += isotropic(name, endpoint, not options.python_only)
    if count:
        print(f'All {count} named declarations passed the axiom audit.')
