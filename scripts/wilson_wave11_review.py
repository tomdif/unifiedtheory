#!/usr/bin/env python3
"""Read Gemini's Wave 11 log. Regroup named SU(2) channels without running the lab."""
import argparse
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
LAB = ROOT / 'mass_gap_swarm_20261221' / 'route_f_formal_comp'
SOURCE = LAB / 'wave11_openai_mc_results.json'
OUT = ROOT / 'data' / 'wilson_wave11_review.json'


def review(source):
    rows = source['part_B_buffer_gap']
    su2 = [r for r in rows if r['group'] == 'SU2']
    named = [r for r in su2 if 'channels' in r]
    lines = ('line_re', 'line_a1', 'line_a2', 'line_a3')
    aniso = ('aniso_23', 'aniso_31')
    corrections = []
    examples = []
    for r in named:
        channels = r['channels']

        def maximum(keys):
            return max(abs(channels[k][0]) for k in keys)

        if set(k for k in channels if k.startswith('line_')) != set(lines):
            raise ValueError('unexpected SU(2) channel list')
        if r['best_chan_corr'] != maximum(channels):
            raise ValueError('individual maximum inconsistent')
        if r['rho_line_max'] != maximum(('line_re', 'line_a2', 'line_a3')):
            raise ValueError('saved line grouping changed, review before regenerating')
        if r['rho_flux_max'] != maximum(aniso + ('line_a1',)):
            raise ValueError('saved anisotropy grouping changed, review before regenerating')
        key = {k: r[k] for k in ('L', 'd', 'bc', 'beta')}
        if maximum(lines) > r['rho_line_max'] or maximum(aniso) < r['rho_flux_max']:
            corrections.append(dict(key, saved_line=r['rho_line_max'], all_lines=maximum(lines),
                                    saved_flux=r['rho_flux_max'], anisotropy_only=maximum(aniso)))
        if r['bc'] == 'flat' and r['L'] == 6 and (r['d'], r['beta']) in ((1, 2.3), (2, 2.6)):
            examples.append(dict(key, held_out=[r['rho_oos'], r['rho_oos_err']],
                                 feature=r['best_chan'], measurement=channels[r['best_chan']],
                                 three_components=[channels[k][0] for k in lines[1:]]))

    def order(r):
        return r['L'], r['d'], r['bc'], r['beta']

    return dict(scope='Saved point estimates and reported errors only. No new simulation or population bound.',
                source=str(SOURCE.relative_to(ROOT)), buffer_rows=len(rows), su2_rows=len(su2),
                su2_rows_with_channels=len(named), su2_rows_without_channels=len(su2)-len(named),
                su2_small_box=sum(r['d'] >= 2 and r['L'] == 2*r['d'] for r in su2),
                su2_other_three_boxes=sum(r['d'] >= 2 and r['L'] == 65*r['d'] for r in su2),
                line_max_understated=sum(c['saved_line'] < c['all_lines'] for c in corrections),
                anisotropy_max_overstated=sum(c['saved_flux'] > c['anisotropy_only'] for c in corrections),
                line_threshold_changes=sum(c['saved_line'] < 0.125 <= c['all_lines'] for c in corrections),
                examples=sorted(examples, key=order), regrouped_rows=sorted(corrections, key=order))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true', help='write a separate audit under data/')
    args = parser.parse_args()
    content = json.dumps(review(json.loads(SOURCE.read_bytes())), sort_keys=True, indent=2) + '\n'
    if args.write:
        OUT.write_text(content)
    else:
        print(content, end='')
