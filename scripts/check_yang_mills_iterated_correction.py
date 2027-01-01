#!/usr/bin/env python3
"""Independent structural and transport checks for the repeated correction."""
from fractions import Fraction as F
import json
from pathlib import Path
import yang_mills_fourier_2d as a
from yang_mills_integer_convolution import install, cross_checks, REFERENCE_MUL
from yang_mills_second_correction import interpolate, reconstruct_first, FIRST
from yang_mills_taylor_transport import loop_enclosure

ROOT = Path(__file__).resolve().parents[1]


def main():
    checks = {'integer_convolution': cross_checks()}
    raw = json.loads(FIRST.read_text())
    initial = a.read_node(raw['initial'])
    reference_geometry = a.geometry(initial)
    install()
    assert a.geometry(initial) == reference_geometry
    checks['original_geometry_cross_check'] = 1
    # Reconstruct a known polynomial with all components and spatial modes.
    locations = [F(i, 10) for i in range(11)]
    probe = [[a.add(*(a.shift_time(a.scale(p, F((-1)**j, j+1)), j)
                      for j in range(11))) for p in vector] for vector in initial]
    assert interpolate([a.at_time(probe, t) for t in locations], locations) == probe
    checks['degree_10_polynomial_reconstruction'] = 1
    u, psi, duration = reconstruct_first(raw['candidates'][0], 0)
    u, psi = a.at_time(u, F(1, 2)), a.at_time([psi], F(1, 2))[0]
    w = a.pair_scale(initial, F(1, 20))
    dw = [[a.covariant(u, w[j], k) for j in range(2)] for k in range(2)]
    q = a.vadd(dw[0][0], dw[1][1])
    quadratic = [a.vadd(*(a.vadd(a.vscale(a.bracket(w[j], dw[j][i]), 2),
                                  a.vscale(a.bracket(w[j], dw[i][j]), -1))
                           for j in range(2))) for i in range(2)]
    cubic = [a.vadd(*(a.bracket(w[j], a.bracket(w[j], w[i])) for j in range(2))) for i in range(2)]
    new = a.pair_add(u, w)
    direct = a.pair_add(a.geometry(new)[1], [a.covariant(new, a.vadd(psi, q), i) for i in range(2)])
    expansion = a.pair_add(a.geometry(u)[1], [a.covariant(u, psi, i) for i in range(2)],
                           a.linear(u, w), [a.bracket(vec, psi) for vec in w], quadratic, cubic)
    assert direct == expansion
    assert [a.bracket(vec, psi) for vec in w] != [[{} for _ in range(3)] for _ in range(2)]
    # This specifically detects omitting or reversing the time-component term.
    wrong = a.pair_add(expansion, a.pair_scale([a.bracket(vec, psi) for vec in w], -1))
    assert wrong != direct
    checks['nonzero_time_component_identity_and_omission_detection'] = 2
    constant = [[{(0, 0, 0): (F(1, 5), F(0))}, {}, {}],
                [{}, {(0, 0, 0): (F(17, 100), F(0))}, {}]]
    constant_loop = loop_enclosure(constant)
    sx, sy = a.trig(F(1, 5), True), a.trig(F(17, 100), True)
    exact_trace = (a.IV(1)-2*sx*sx*sy*sy).bounds()
    lo, hi = constant_loop['trace']
    assert lo <= exact_trace[0] <= exact_trace[1] <= hi
    checks['constant_noncommuting_exact_trace'] = 1
    abelian = [[{(1, 0, 0): (F(1, 20), F(0)), (-1, 0, 0): (F(1, 20), F(0))}, {}, {}],
               [{(0, 1, 0): (F(1, 30), F(0)), (0, -1, 0): (F(1, 30), F(0))}, {}, {}]]
    alo, ahi = loop_enclosure(abelian)['trace']
    assert alo <= 1 <= ahi
    checks['variable_abelian_closed_transport'] = 1
    first_last = a.pair_add(a.read_node(raw['candidates'][0]['base_nodes'][-1]),
                            a.read_node(raw['candidates'][0]['correction_nodes'][-1]))
    new_loop = loop_enclosure(first_last)
    old = json.loads((ROOT/'data/yang_mills_linear_correction_audit.json').read_text())['certificates'][0]
    olo, ohi = map(F, old['corrected_connection_trace']['rational'])
    assert olo <= new_loop['trace'][0] <= new_loop['trace'][1] <= ohi
    checks['new_transport_inside_previous_rigorous_enclosure'] = 1
    rejected = 0
    for points in ([F(0), F(0)], [F(0)]):
        try:
            interpolate([initial, initial], points)
        except ValueError:
            rejected += 1
    assert rejected == 2
    checks['malformed_interpolation_rejections'] = rejected
    output = {'status': 'PASS', 'checks': checks, 'total': sum(checks.values()),
              'first_corrected_transport': [a.decimal_out(new_loop['trace'][0], 25),
                                             a.decimal_out(new_loop['trace'][1], 25, upper=True)],
              'first_corrected_transport_width': str(new_loop['trace'][1]-new_loop['trace'][0]),
              'first_corrected_path_error': str(new_loop['operator_path_error'])}
    (ROOT/'data/yang_mills_iterated_correction_checks.json').write_text(json.dumps(output, indent=2)+'\n')
    print(json.dumps(output, indent=2), flush=True)


if __name__ == '__main__':
    main()
