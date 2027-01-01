#!/usr/bin/env python3
"""Check the local and conditional clock parts of the proposed 0.820 endpoint.

Use --lean for the generated scalar audit. Only --full runs the costly matrix
calculation. All changes to the swarm sources are in a temporary directory.
"""
import argparse
from contextlib import redirect_stdout
from fractions import Fraction as F
import importlib.util
import io
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

if not __debug__:
    raise RuntimeError('Run without -O to enable the certificate checks.')

sys.dont_write_bytecode = True
for key in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'MKL_NUM_THREADS'):
    os.environ[key] = '1'

ROOT = Path(__file__).resolve().parents[1]
SWARM = ROOT / 'mass_gap_swarm_20261221'
SOURCE = SWARM / 'route_c_crossover'
PRESSURE = SWARM / 'route_a_pressure'
PHYSICAL = ROOT.parent / 'yang_mills_mass_gap/circle/plaquette_gap_20261211/physical'
PROGRAM = 'verify_b0820_certified.py'
WITNESS = 'wilson_b0820_witnesses.json'
W8 = 'wave8_3clock_extreme.py'
W10 = 'wave10_finite_box_rg_exit.py'
RECORD = ROOT / 'data/wilson_swarm_820.json'


def prepare(directory):
    """Apply each targeted correction only to its original code pattern."""
    source = (SOURCE / PROGRAM).read_text()
    for key, value in [('ROOT', f'Path({str(ROOT)!r})'), ('SOURCE', f'Path({str(PHYSICAL)!r})'),
                       ('ROUTE_A_DIR', 'OUT_DIR')]:
        source, count = re.subn(f'^{key} = .*$', f'{key} = {value}', source, flags=re.M)
        assert count == 1
    # Old versions called estimate.sectors with a strict subset of its keys.
    source = source.replace('sec_base = estimate.sectors(logs)',
                            'sec_base = {f: {k: sum(l.sign(h, f) * logs[h][k].exp() '
                            'for h in l.bits) / 8 for k in used_keys} for f in l.bits}')
    # Before packing either resolvent, merge each unique self-loop with I in
    # Arb. Otherwise scipy adds the two real midpoints outside the balls.
    pattern = (r'^( +)rm, rr = pack_arb_ball\(z.real\); im, ir = pack_arb_ball\(z.imag\)\n'
               r'\1M_mid\[i, j\] \+= rm \+ 1j \* im$')

    def merge(match):
        indent = match[1]
        code = """rm, rr = pack_arb_ball(z.real); im, ir = pack_arb_ball(z.imag)
if i == j:
    assert sp_re_m[i] == 1.0 and sp_re_r[i] == 0.0
    rm, rr = pack_arb_ball(A(1) + z.real)
    M_mid[i, i] = rm + 1j * im
    sp_re_m[i], sp_re_r[i] = rm, rr
    sp_im_m[i], sp_im_r[i] = im, ir
    continue
M_mid[i, j] += rm + 1j * im"""
        return '\n'.join(indent + row for row in code.splitlines())

    source = re.sub(pattern, merge, source, flags=re.M)
    source = source.replace('ball = A(mid, rad)', 'ball = A(lo).union(A(hi))')
    source = source.replace('th_arb = A(th_val)', 'th_arb = A.pi() if th_val == math.pi else A(th_val)')
    source = source.replace('abs(sorted_ths[-1] - pi_f) < 1e-14', 'sorted_ths[-1] == pi_f')
    source = re.sub(r'A\(0, float\((\w+)\.upper\(\)\)\)', r'A(0, \1.upper())', source)
    source = source.replace('float(c_p.upper()), float(tail_ub)',
                            'float(c_p.upper()), math.nextafter(float(tail_ub), math.inf)')
    # Only the raw logarithms have certified increments below pi. Accumulate
    # those first, then use the continuous argument of each linear factor.
    raw = 'cur_im = cur_im + wrap_diff(im_wrap, prev_im_wrap)'
    if source.count(raw) == 2:
        source = source.replace('H0_balls = []; H0_das = []',
                                'H0_balls = []; H0_das = []; raw_im = A(0)')
        source = source.replace('H_balls = []; H_das = []; cur_im = A(0)',
                                'H_balls = []; H_das = []; cur_im = A(0); raw_im = A(0)')
        source = source.replace(raw, 'raw_im += wrap_diff(p0_ims[k], p0_ims[k - 1])\n'
                                '                cur_im = raw_im - (lin_log.imag + A.pi())', 1)
        source = source.replace(raw, 'raw_im += wrap_diff(m_ims[k], m_ims[k - 1])\n'
                                "                    cur_im = raw_im + (lg_rat.imag if h_tag == 'h0' else A(0))")
        assert source.count('raw_im = A(0)') == 2
    for arc in ('A(p0_das[k]) + da_lin', 'A(m_das[k]) + da_extra'):
        source = source.replace(f'float(({arc}).upper())', f'({arc}).upper()')
    # Apply the actual tail threshold, interpolate any old literal braces,
    # and write reciprocals consistently before the final linear combination.
    source = source.replace('6 ≤ z j →', '10 ≤ z j →')
    rows = source.splitlines(keepends=True)
    for i, row in enumerate(rows):
        if "'    have hfin :" in row and '{tail_c_100}' in row:
            rows[i] = row.replace("        '", "        f'")
            end = next(j for j in range(i + 1, len(rows)) if "'    rw [Nat.cast_add" in rows[j])
            rows[i + 1:end] = [
                "        '      simp only [div_eq_mul_inv, one_mul] at hstep2 hstep ih ⊢',\n",
                "        '      linarith only [ih, hstep, hstep2]',\n",
            ]
            break
    program = directory / PROGRAM
    program.write_text(''.join(rows))
    shutil.copyfile(SOURCE / WITNESS, directory / WITNESS)
    clock = (PRESSURE / W8).read_text()
    clock = clock.replace('lam_m = (-rho.log()).lower()', 'lam_m = -rho.log()')
    (directory / W8).write_text(clock)
    lift = (PRESSURE / W10).read_text()
    for symbol in ('z', 'g_lb'):
        lift = lift.replace(f'round(float({symbol}.lower()), 6)',
                            f'int(({symbol} * 10**6).lower().floor().unique_fmpz()) / 10**6')
    (directory / W10).write_text(lift)
    return program


def clock_check(v, w):
    import wave10_finite_box_rg_exit as lift
    assert Path(lift.__file__).resolve().parent == v.OUT_DIR
    assert Path(lift.w8.__file__).resolve().parent == v.OUT_DIR
    A = v.A
    v.ctx.prec = 160
    tail = lift.w8.arb_certify_infinite_tail
    lower = {}

    def capture(t, z):
        rate, c = tail(t, z)
        assert t == 359 and z > A(10) and c == 3.06
        assert rate > A(21) / 1000
        lower.update(z_lower_1e12=v.down(z, 12), rate_lower_1e12=v.down(rate, 12))
        return rate, c

    p = w['wave10_prop_params']
    assert (p['t0'], p['a'], p['k1']) == (5, 4, 7)
    lift.w8.arb_certify_infinite_tail = capture
    try:
        prop = lift.certify_fixed_clock_lift_arb(
            'conditional_820', p['t0'], p['a'], p['k1'], A(w['seed_units_820']) / 10**6,
            p['pref_after'], p['r_opt_num'] / p['r_opt_den'], use_purity=False, max_t=5000, n_sub=24)
    finally:
        lift.w8.arb_certify_infinite_tail = tail
    keys = ('terminal_t', 'terminal_L', 'credit_steps_used', 'clip_B_passed', 'clip_C_passed')
    assert tuple(prop[key] for key in keys) == (359, 718, 50, 50, 33)
    assert F(102, 100)*(1-F(1, 10000)) > (1+F(10, 10000))*(1+F(1, 10000))*(1+F(1, 10**8))
    assert F(lower['z_lower_1e12'], 10**12 * 359) - F(306, 100 * 358) > F(21, 1000)
    return prop, dict(lower, **{k: prop[k] for k in keys}, tail_c_100=306, seed_upper_1e6=3063)


def preflight(program, lean):
    for path in (ROOT / 'scripts', *(PHYSICAL / name for name in ('memory', 'star', 'fourlink', 'sharp')),
                 program.parent):
        sys.path.insert(0, str(path))
    spec = importlib.util.spec_from_file_location('route_c_820', program)
    v = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(v)
    import lattice as l
    import square
    import wilson_entropy_extension as entropy
    A = v.A
    w = json.loads(v.WITNESS_PATH.read_text())
    assert tuple(w[k] for k in ('beta_milli', 'cap_millionths', 'mu_milli', 'alpha_milli',
                                'gamma_milli', 'seed_units_820', 'gap_820_milli', 'N0_pigeonhole')
                 ) == (820, 200800, 723, 535, 630, 3063, 21, 131)
    gamma, cap = F(630, 1000), F(200800, 10**6)
    q = F(w['q_rep_1e4'], 10000)
    hi, r13, r14, pf = [F(w[k + '_num'], w[k + '_den'])
                        for k in ('rho_hi', 'rho7_n13', 'rho7_n14', 'pf_bound')]
    assert (q, hi, r13, r14, pf) == (F(10075, 10000), F(7, 10), F(967, 1000),
                                      F(823, 1000), F(49155, 10000))
    local = v.check_local(w)
    cuts = v.Cuts(l, cap, 723, 535, gamma)
    heat = cuts.heat_gap(w['tree_cuts'][0])
    rp, two, three, six = v.verify_all_elementary_classes(l, w['loops8_classes'])
    used = {(), 0, 1, 2} | set(cuts.keys.values())
    assert len(used) == 48 and len(l.bits) == 8
    for f in l.bits:
        for g in l.bits:
            assert sum(l.sign(h, f) * l.sign(h, g) for h in l.bits) == 8 * (f == g)
    states, rules = v.build_dfa_4567(l.dvec)
    rho_q = F(2, 3) * q**2
    rec, trans = v.verify_recurrent_and_transient_dag(len(states), rules, float(rho_q))
    retained = set(rec)
    pairs = [(i, j) for i, j, d, hit in rules if i in retained and j in retained]
    assert len(pairs) == len(set(pairs))
    loops = sum(i == j for i, j in pairs)
    assert loops == 6
    assert {(states[i], hit) for i, j, d, hit in rules if i == j and i in retained} == {
        ((d, d, d, d), 5) for d in range(6)}
    v.check_vertex_reservation_and_pigeonhole(q, hi, r13, r14)
    pf_max = v.check_pf_certificate(rules, len(states), rho_q, w['pf_vector_1e6'], pf)
    v.ctx.prec = 128
    beta = A(820) / 1000
    d1 = square.verify(beta, A(w['square_step_milli']) / 1000, A(w['square_cap_milli']) / 1000)
    v.ctx.prec = 128
    Q, d2, _ = entropy.characters(beta, w['q_target_str'], w['pair_milli'])
    assert d2 < d1
    c = v.arb_q(cap)
    ds = ((1 + 3*c)*d1 + 3*(1 - c)*d2) / 4
    u, rho4, _, ratio = v.check_parameters(beta, q, hi, pf, rp, Q)
    vacuum = 1 + 1500*u**6 + 16*rp*u**12
    for a in range(10):
        z = -u * rho4 * (v.acb(a) / 5).exp_pi_i()
        for x in (1 + z.real, z.imag):
            mid, rad = v.pack_arb_ball(x)
            assert (x - A(mid)).abs_upper() <= A(rad)
    modes = v.check_modes_all_sectors(w, cells=4096)
    assert set(w['sector_shifted']) == set('0123') and len(modes['sectors']) == 4
    for sp in w['sector_shifted'].values():
        assert len(sp['eight_classes_1e4']) == len(w['loops8_classes']) == 9
        v.check_chords_sector(gamma, sp, cells=8192)
    rounded = [v.up(d1, 4), v.up(d2, 4), v.up(ds, 4) + 1]
    assert rounded == [3496, 1255, 2154]
    prop, clock = clock_check(v, w)
    if lean:
        import check_flux_gaps as checks
        try:
            out = v.build_and_check_lean(w, prop, *rounded, F(21, 1000))
        except subprocess.CalledProcessError as exc:
            print(exc.stdout, exc.stderr, file=sys.stderr)
            raise
        hits = checks.audit(v.LEAN_PATH, out)
        assert len(hits) == 14 and '10 ≤ z j' in v.LEAN_PATH.read_text()
        print(f'Generated Lean audit passed for {len(hits)} declarations.', file=sys.stderr)
    return dict(beta_milli=820, denominator=10**8, local=local, heat=heat,
                combinatorics=dict(rp_pairs=rp, two_plaq=two, three_plaq=three, six_plaq=six,
                                   eight_loops=sum(c['count'] for c in w['loops8_classes'])),
                automaton=dict(states=len(states), retained=len(rec), transient=len(trans),
                               self_loops=loops, pf_max=str(pf_max), diagonal_phases_checked=10),
                single_residual_upper=v.up(d1), pair_residual_upper=v.up(d2),
                two_link_residual_upper=v.up(ds), lean_inputs_1e4=rounded,
                endpoint_vacuum_lower=v.down(vacuum), repeated_pair_ratio_upper=v.up(ratio),
                mode_cells=modes['cells'], sectors=4, chord_cells_per_sector=8192,
                flux_keys_used=len(used), conditional_clock=clock, matrix_seed_checked=False)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true')
    parser.add_argument('--lean', action='store_true')
    parser.add_argument('--full', action='store_true')
    parser.add_argument('--workers', type=int, default=2)
    args = parser.parse_args()
    if args.workers < 1:
        parser.error('Use at least one worker.')
    with tempfile.TemporaryDirectory(prefix='wilson820_') as work:
        program = prepare(Path(work))
        with redirect_stdout(io.StringIO()):
            record = preflight(program, args.lean)
        text = json.dumps(record, indent=2, sort_keys=True) + '\n'
        if args.write:
            RECORD.write_text(text)
        sys.stdout.write(text)
        sys.stdout.flush()
        if args.full:
            cmd = [sys.executable, '-B', str(program), '--workers', str(args.workers)]
            subprocess.run(cmd, cwd=ROOT, stdout=sys.stderr, check=True)
            result = json.loads((program.parent / 'wilson_b0820_certified_result.json').read_text())
            assert result['beta_upper'] == '820/1000' and result['denominator'] == 10**8
            assert result['fourth_sharpened_upper_1e8'] <= 306300
            assert result['certified_gap_rational'] == '21/1000'
            print(json.dumps(result, indent=2, sort_keys=True), file=sys.stderr)


if __name__ == '__main__':
    main()
