#!/usr/bin/env python3
"""Replay Gemini's 0.819 verifier in a temporary directory with exact endpoints.

The default checks just the mode and chord inequalities. Use --full for the
expensive path calculation and --lean to also check the generated scalar file.
No changes are made in the other agents' workspace.
"""

import argparse
from fractions import Fraction
import importlib.util
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

if not __debug__:
    raise RuntimeError('Run without -O to retain all interval checks.')

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / 'mass_gap_swarm_20261221/route_c_crossover'
PHYSICAL = ROOT.parent / 'yang_mills_mass_gap/circle/plaquette_gap_20261211/physical'
WITNESS = 'wilson_b0819_witnesses.json'
PROGRAM = 'verify_b0819_certified.py'


def prepare(directory):
    """Two local repairs leave the witness, bounds and inequalities unchanged."""
    source = (SOURCE / PROGRAM).read_text()
    for old, new in (
        ('3 * soup.char(2, lo)', '3 * (soup.char(2, lo) if i else A(0))'),
        ('hi = g + (4 - g) * (i + 1) / cells',
         'hi = A(4) if i + 1 == cells else g + (4 - g) * (i + 1) / cells'),
    ):
        if source.count(new) == 1:
            continue
        if source.count(old) != 1:
            raise ValueError(f'Review the updated route C source near {old!r}')
        source = source.replace(old, new)
    for name, path in [('ROOT', ROOT), ('SOURCE', PHYSICAL)]:
        original = [line for line in source.splitlines() if line.startswith(name+' = Path(')]
        assert len(original) == 1
        source = source.replace(original[0], f'{name} = Path({str(path)!r})')
    program = directory / PROGRAM
    program.write_text(source)
    shutil.copyfile(SOURCE / WITNESS, directory / WITNESS)
    return program


def preflight(program):
    spec = importlib.util.spec_from_file_location('route_c_819', program)
    check = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(check)
    w = json.loads((program.parent / WITNESS).read_text())
    assert w['beta_milli'] == 819 and w['seed_units_819'] == 2853
    assert set(w['sector_shifted']) == set('0123')
    original = sys.path[:]
    try:
        for subdir in ('memory', 'star', 'fourlink', 'sharp'):
            sys.path.insert(0, str(PHYSICAL / subdir))
        modes = check.check_modes_all_sectors(w, cells=4096)
        for sp in w['sector_shifted'].values():
            check.check_chords_sector(Fraction(w['gamma_milli'], 1000), sp, cells=8192)
    finally:
        sys.path[:] = original
    assert modes['cells'] == 4096 and len(modes['sectors']) == 4
    print('Verified 4096 mode cells and 4 x 8192 chord cells.', flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--full', action='store_true')
    parser.add_argument('--lean', action='store_true')
    parser.add_argument('--workers', type=int, default=6)
    args = parser.parse_args()
    if args.workers <= 0 or (args.lean and not args.full):
        parser.error('Use positive workers and include --full with --lean.')
    with tempfile.TemporaryDirectory(prefix='wilson819_') as work:
        directory = Path(work)
        program = prepare(directory)
        preflight(program)
        if not args.full:
            return
        command = [sys.executable, '-B', str(program), '--workers', str(args.workers)]
        if args.lean:
            command.append('--lean')
        env = dict(os.environ, OMP_NUM_THREADS='1', OPENBLAS_NUM_THREADS='1',
                   VECLIB_MAXIMUM_THREADS='1', MKL_NUM_THREADS='1')
        subprocess.run(command, cwd=ROOT, env=env, check=True)
        result = json.loads((directory / 'wilson_b0819_certified_result.json').read_text())
        assert result['beta_upper'] == '819/1000' and result['denominator'] == 10**8
        assert result['fourth_sharpened_upper_1e8'] <= 283798
        stored = json.loads((ROOT / 'data/wilson_swarm_819_path.json').read_text())
        # Check every integer input to the sector improvement. Ignore hardware-
        # dependent residual diagnostics and elapsed time.
        for key in ('mu_milli', 'gamma_milli', 'heat', 'characters', 'two_link_residual_upper',
                    'endpoint_vacuum_lower', 'vdisj_ncf_2plaq_pairs', 'fluxes'):
            if stored[key] != result[key]:
                raise ValueError(f'Review changed path data for {key}')
        print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
