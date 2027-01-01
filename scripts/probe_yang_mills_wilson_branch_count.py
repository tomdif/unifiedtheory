#!/usr/bin/env python3
"""Check geometry and budgets for joint Wilson fallback-frame estimates.

The reflection-positive measure argument is analytic in the README. These
finite checks cover tree fillings, route multiplicities, cell placement,
and explicit thresholds; they do not simulate the Wilson law or prove
preservation of the estimate by the RG kernel.
"""
from __future__ import annotations

import hashlib
import itertools
import json
import math
from collections import Counter
from pathlib import Path

import numpy as np

from probe_yang_mills_chessboard_energy import LOWER, UPPER

ROOT = Path(__file__).resolve().parents[1]
PIN = ROOT/'tmp/ym-20261028-upstream/submissions/openai-20261028/submission'


def route(x, y, order):
    steps = []
    for axis in order:
        sign = 1 if y[axis] >= x[axis] else -1
        steps += [(axis, sign)]*abs(y[axis]-x[axis])
    return steps


def vertices(start, steps):
    out = [tuple(start)]
    for axis, sign in steps:
        x = list(out[-1]); x[axis] += sign; out.append(tuple(x))
    return out


def tree_filling_checks(radius):
    """Move the last link through the later coordinates of the tree route.

    Each adjacent interchange has an actual unit plaquette inside the box.
    The final positive word is exactly the tree route to the link endpoint.
    """
    side = 2*radius
    checked, maximum = 0, 0
    for x in itertools.product(range(side+1), repeat=4):
        base_word = [axis for axis in range(4) for _ in range(x[axis])]
        for axis in range(4):
            if x[axis] == side:
                continue
            word = base_word+[axis]
            at, faces = len(word)-1, []
            while at and word[at-1] > axis:
                j = word[at-1]
                base = tuple(word[:at-1].count(k) for k in range(4))
                face = (base, axis, j)
                for a, b in itertools.product([0, 1], repeat=2):
                    corner = list(base); corner[axis] += a; corner[j] += b
                    assert all(0 <= z <= side for z in corner)
                faces.append(face)
                word[at-1], word[at] = word[at], word[at-1]
                at -= 1
            target = list(x); target[axis] += 1
            assert word == [i for i in range(4) for _ in range(target[i])]
            assert len(faces) == sum(x[j] for j in range(axis+1, 4)) <= 3*side
            assert len(set(faces)) == len(faces)
            maximum = max(maximum, len(faces)); checked += 1
    expected = 4*side*(side+1)**3
    assert checked == expected
    return dict(radius=radius, internal_positive_edges=checked,
                maximum_distinct_filling_faces=maximum, bound=3*side,
                tree_energy_coefficient=3*side*expected)


def frame_route_checks():
    rng = np.random.default_rng(2026111335)
    records = []
    for radius in [1, 2, 5, 21, 57]:
        max_length, max_multiplicity = 0, 0
        for _ in range(400):
            x, y = rng.integers(-radius, radius+1, size=(2, 4)).tolist()
            first, second = rng.permutation(4), rng.permutation(4)
            a = route([0]*4, x, first)
            b = route(x, y, second)
            c = [(axis, -sign) for axis, sign in reversed(route([0]*4, y, first))]
            steps = a+b+c
            path = vertices([0]*4, steps)
            assert path[-1] == (0, 0, 0, 0)
            assert all(abs(z) <= radius for point in path for z in point)
            counts = Counter()
            for point, (axis, sign) in zip(path, steps):
                base = list(point)
                if sign < 0:
                    base[axis] -= 1
                counts[(tuple(base), axis)] += 1
            multiplicity = max(counts.values(), default=0)
            assert len(steps) <= 16*radius and multiplicity <= 3
            max_length = max(max_length, len(steps))
            max_multiplicity = max(max_multiplicity, multiplicity)
        records.append(dict(radius=radius, cases=400, maximum_loop_length=max_length,
                            maximum_edge_multiplicity=max_multiplicity,
                            chord_squared_link_energy_coefficient=48*radius))
    return records


def placement_checks(length, depth):
    radius, colors_1d = (depth+3)*length, 2*depth+7
    width = colors_1d*length
    period = 2*width
    checks = 0
    for residue in range(colors_1d):
        cell_base = residue*length-radius
        sets = []
        for cell in range(2):
            start = cell_base+cell*width
            root = (residue+cell*colors_1d)*length
            patch = set(range(root-radius, root+radius+1))
            chamber = set(range(start, start+width))
            assert patch <= chamber
            # Pulling back an odd cell can shift the base-test center;
            # use its actual reflected location, not a translation fiction.
            local = [z-start for z in patch]
            pulled = [width-1-z if cell else z for z in local]
            assert min(pulled) >= 0 and max(pulled) < width
            sets.append({z % period for z in chamber})
            checks += 1
        assert sets[0].isdisjoint(sets[1]) and len(sets[0] | sets[1]) == period
    return dict(block_length=length, rolls=depth, radius=radius,
                cell_width=width, colors=colors_1d**4, one_dimensional_checks=checks,
                patch_contained_for_every_residue=True,
                reflections_use_actual_pulled_back_centers=True)


def budget(length, depth, gamma=1/256, s=1/4):
    radius = (depth+3)*length
    colors_1d = 2*depth+7
    colors = colors_1d**4
    width = length*colors_1d
    edges = 8*radius*(2*radius+1)**3
    tree = 6*radius*edges
    frame = 48*radius*tree
    assert frame == 2304*radius**3*(2*radius+1)**3
    kappa = (3*(math.log(UPPER)-1.5*math.log(1-2*s))
             +4*(1.5*math.log(24)-math.log(LOWER)))
    c0 = length**4*kappa
    d0 = 3*length**3/colors_1d
    a = s*gamma**2/(colors*frame)
    h = max(math.e, 8*d0/a)
    threshold = max(math.e, 4*c0/a, h*math.log(h))
    for multiplier in [1, 2, 10, 1000]:
        beta = threshold*multiplier
        assert c0+d0*math.log(beta) <= a*beta/2*(1+1e-14)
    for cell_count in [2, 4, 8, 16]:
        period = cell_count*width
        # The Holder/color loss cancels M^4 in both partition costs.
        assert math.isclose(width**4/colors, length**4)
        assert math.isclose(6*width**4/(period*colors), 6*length**4/period)
        assert 6*length**4/period <= d0*(1+1e-14)
    # gamma satisfies the previously derived compatible-branch margin.
    predictor_cut = 1/4
    assert gamma <= min(1/168, math.sqrt(2*predictor_cut)/126)
    return dict(block_length=length, rolls=depth, radius=radius, cell_width=width,
                colors=colors, gamma=gamma, tilt_fraction=s,
                frame_squared_energy_coefficient=frame,
                log_prefactor_per_site=c0, maximum_log_beta_coefficient=d0,
                tail_rate_before_absorbing_prefactor=a,
                uniform_coupling_threshold=threshold,
                joint_fallback_rate=a/2,
                strict_bad_face_energy_coefficient_ceiling=a/192,
                compatible_predictor_cut=predictor_cut)


def main():
    local = ['scripts/probe_yang_mills_wilson_branch_count.py',
             'scripts/probe_yang_mills_chessboard_energy.py',
             'external/yang_mills/RoutePlaquetteControl.lean']
    upstream = ['YM/RG/Patch.lean','YM/RG/Block.lean','YM/Cells/Interior.lean',
                'YM/Cells/Chess.lean','YM/Cells/Certificate.lean','YM/Cells/Tiling.lean']
    sha = lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
    report = dict(status='wilson_joint_branch_geometry_and_budgets_passed',
                  tree_fillings=[tree_filling_checks(r) for r in [1, 2, 3]],
                  frame_routes=frame_route_checks(),
                  cell_placements=[placement_checks(l,j) for l,j in [(3,4),(3,16),(7,4),(15,16)]],
                  budgets=[budget(l,j) for l,j in [(3,4),(3,16),(7,4),(15,16)]],
                  source_sha256={p:sha(ROOT/p) for p in local},
                  upstream_source_sha256={p:sha(PIN/p) for p in upstream},
                  actual_wilson_joint_fallback_argument_analytic=True,
                  actual_wilson_bad_face_count_argument_analytic=True,
                  new_argument_lean_verified=False,
                  original_history_thresholds_verified=False,
                  evolved_law_bound_proved=False, nonlinear_good_region_bound_proved=False,
                  mass_gap_proved=False,
                  limitations=[
                      'The finite checks test geometry and scalar budgets, not the Wilson measure integration or its analytic chessboard specialization.',
                      'The estimate holds at fixed L,J,gamma on fine periods N divisible by 2L(2J+7), above an explicit geometry-dependent coupling threshold.',
                      'The shifted chessboard base tests depend on cell reflection parity; no unproved reflection identity for the original frame statistic is used.',
                      'The coupling thresholds and allowed energy coefficients are extremely unfavorable; no fit to the selected history is verified.',
                      'The input law is the actual Wilson law, not a Gaussian replacement and not an arbitrary blocked law.'])
    (ROOT/'data/yang_mills_wilson_branch_count_diagnostic.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(dict(status=report['status'], tree_edges=sum(r['internal_positive_edges'] for r in report['tree_fillings']),
                          route_cases=2000, budgets=report['budgets'], mass_gap_proved=False)))


if __name__ == '__main__':
    main()
