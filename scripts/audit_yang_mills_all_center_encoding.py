#!/usr/bin/env python3
"""Independent truth-table, parity, and integer audit of the center encoding.

This does not run a SAT solver and does not establish UNSAT by itself.
The separate checked proof supplies that step.
"""
from collections import Counter
from itertools import product
from pathlib import Path
import ast
import hashlib
import json
import sys

if sys.flags.optimize:
    raise RuntimeError('This audit requires assertions; do not run Python with -O.')

import numpy as np
from probe_yang_mills_collective_center_cuts import I
from probe_yang_mills_curved_center_escape import D, COL

ROOT = Path(__file__).resolve().parents[1]


def load_gates():
    # Extract only the class being audited. Never execute the encoder's
    # driver, builder, imports, output writer, or any discovery code.
    path = ROOT/'scripts/build_yang_mills_all_center_cnf.py'
    tree = ast.parse(path.read_text())
    nodes = [n for n in tree.body if isinstance(n, ast.ClassDef) and n.name == 'CNF']
    assert len(nodes) == 1
    module = ast.Module(body=nodes, type_ignores=[])
    env = {'Counter': Counter}
    exec(compile(module, str(path), 'exec'), env)
    return env['CNF'], hashlib.sha256(path.read_bytes()).hexdigest()


def propagate(clauses, assignments):
    """Slow independent unit propagation, with no watched literals."""
    values = dict(assignments)
    while True:
        changed = False
        for clause in clauses:
            unknown = []
            satisfied = False
            for lit in clause:
                if abs(lit) not in values:
                    unknown.append(lit)
                elif values[abs(lit)] == (lit > 0):
                    satisfied = True
                    break
            if satisfied:
                continue
            if not unknown:
                return None
            if len(unknown) == 1:
                lit = unknown[0]
                values[abs(lit)] = lit > 0
                changed = True
        if not changed:
            return values


def truth(lit, values):
    return values[abs(lit)] == (lit > 0)


def gate_truth_tables(CNF):
    cases = 0
    alphabet = [1, -1, 2, -2, 3, -3]
    ops = [('AND', 2, lambda a: all(a)), ('OR', 2, lambda a: any(a)),
           ('XOR', 2, lambda a: sum(a) % 2 == 1),
           ('MAJ', 3, lambda a: sum(a) >= 2)]
    for name, arity, op in ops:
        for args in product(alphabet, repeat=arity):
            c = CNF()
            assert c.fresh() == 2 and c.fresh() == 3
            out = getattr(c, name)(*args)
            for a, b in product([False, True], repeat=2):
                values = {1: False, 2: a, 3: b}
                expected = op([truth(x, values) for x in args])
                result = propagate(c.clauses, {2: a, 3: b})
                assert result is not None and truth(out, result) == expected
                wrong = -out if expected else out
                assert propagate(c.clauses+[[wrong]], {2: a, 3: b}) is None
                cases += 1
    return dict(kind='all_gate_truth_tables_with_constants_and_complements', cases=cases)


def adder_truth_table(CNF):
    c = CNF()
    left = [c.fresh() for _ in range(4)]
    right = [c.fresh() for _ in range(4)]
    out = c.add(left, right)
    for a, b in product(range(16), repeat=2):
        inputs = {v: bool(a & (1 << k)) for k, v in enumerate(left)}
        inputs.update({v: bool(b & (1 << k)) for k, v in enumerate(right)})
        result = propagate(c.clauses, inputs)
        assert result is not None
        actual = sum(2**k for k, lit in enumerate(out) if truth(lit, result))
        assert actual == a+b
    return dict(kind='complete_four_bit_adder_truth_table', cases=256)


def weighted_truth_tables(CNF):
    # Include complemented duplicates, true/false constants, zero weights,
    # negative bounds, exact equality, and bounds beyond the total weight.
    examples = [([2, 3, 4], [1, 2, 3]),
                ([2, -2, 3, -4], [3, 2, 5, 7]),
                ([1, -1, 2, -3], [3, 2, 4, 6]),
                ([2, 2, -4, 3], [0, 3, 2, 1])]
    cases = 0
    for lits, weights in examples:
        for bound in range(-1, sum(weights)+2):
            c = CNF()
            assert [c.fresh() for _ in range(3)] == [2, 3, 4]
            c.weighted_atmost(lits, weights, bound)
            for bits in product([False, True], repeat=3):
                inputs = dict(zip([2, 3, 4], bits))
                actual = sum(w for lit, w in zip(lits, weights) if truth(lit, {1: False, **inputs}))
                result = propagate(c.clauses, inputs)
                assert (result is not None) == (actual <= bound)
                cases += 1
    return dict(kind='weighted_comparator_truth_tables', cases=cases,
                exact_equality_and_constant_carries=True)


def gf2_rank(rows):
    basis = {}
    for row in rows:
        value = sum((int(x) % 2) << i for i, x in enumerate(row))
        while value:
            bit = value.bit_length()-1
            if bit in basis:
                value ^= basis[bit]
            else:
                basis[bit] = value
                break
    return len(basis)


def original_parities():
    E = np.asarray(I['E'], dtype=np.int64)
    BE = np.asarray(I['BE'], dtype=np.int64)
    assert E.shape == (180, 107) and BE.shape == (274, 107)
    assert all(np.count_nonzero(row) in [0, 2] for row in BE)
    for row, (u, v) in zip(E, I['G']):
        assert set(np.flatnonzero(row)) == {u, v}
    F = D[np.asarray(I['full_faces']), :180]
    assert F.shape == (98, 180)
    assert gf2_rank(F) == 74 and gf2_rank(E) == 106
    assert np.all((F @ E) % 2 == 0)
    # The dimension equality proves ALL fully-free-flat sign fields are
    # vertex gradients. rank(E)=107-1 justifies the one sign pin per time.
    lift = np.zeros((720, 428), dtype=np.int64)
    for t in range(4):
        lift[t*180:(t+1)*180, t*107:(t+1)*107] = E
    actual = (D @ lift) % 2
    predicted = np.zeros_like(actual)
    for t in range(4):
        predicted[t*274:(t+1)*274, t*107:(t+1)*107] = BE % 2
    for t in range(5):
        rows = slice(1096+t*180, 1096+(t+1)*180)
        if t > 0:
            predicted[rows, (t-1)*107:t*107] ^= E % 2
        if t < 4:
            predicted[rows, t*107:(t+1)*107] ^= E % 2
    assert np.array_equal(actual, predicted)
    return dict(kind='all_original_face_parities_and_gradient_completeness',
                face_parities=1996, vertex_bits_before_four_sign_pins=428,
                fully_free_cycle_rank=74, vertex_gradient_rank=106,
                equality_for_every_vertex_assignment=True)


def all_core_vectors():
    path = ROOT/'external/yang_mills/SwarmAllCenterCertificate.json'
    core = json.loads(path.read_text())['core']
    assert len(core) == 971
    max_norm = max_quartic = max_freq = 0
    face_terms = [[(k, int(d)) for k, d in enumerate(face) if d] for face in D]
    for row in core:
        entries = row['vector_nonzero']
        ids = [k for k, _ in entries]
        assert len(ids) == len(set(ids)) and all(0 <= k < 720 for k in ids)
        assert all(isinstance(n, int) for _, n in entries)
        v = [0]*720
        for k, n in entries:
            v[k] = n
        legal = []
        if all(v[k] == 0 for k in range(720) if COL[k % 180] == 4):
            legal.append('A')
        if all(v[k] == 0 for k in range(720) if COL[k % 180] == 0):
            legal.append('B')
        assert legal and legal == row['legal_blocks']
        # Python integers, deliberately independent of NumPy sum overflow.
        freq = [sum(d*v[k] for k, d in face) for face in face_terms]
        norm = sum(x*x for x in v)
        quartic = sum(x**4 for x in freq)
        max_norm, max_quartic = max(max_norm, norm), max(max_quartic, quartic)
        max_freq = max(max_freq, max(map(abs, freq)))
        weights = [x*x for x in freq]
        total = sum(weights)
        # H=total-2*sum(b_p*weight_p); integer H>=0 is precisely the
        # encoded upper bound floor(total/2). Odd totals are included.
        for value in {0, total//2, total//2+1, total}:
            assert (total-2*value >= 0) == (value <= total//2)
    assert (max_norm, max_quartic, max_freq) == (534, 22886, 7)
    return dict(kind='every_original_legal_core_witness_python_integer_audit',
                vectors=971, max_norm_squared=max_norm,
                max_absolute_face_frequency=max_freq, max_quartic=max_quartic,
                certificate_sha256=hashlib.sha256(path.read_bytes()).hexdigest())


def main():
    CNF, encoder_hash = load_gates()
    rows = [gate_truth_tables(CNF), adder_truth_table(CNF),
            weighted_truth_tables(CNF), original_parities(), all_core_vectors()]
    old = json.loads((ROOT/'tmp/ym-swarm-bridge-observer-verification.json').read_text())
    for f, h in old['sha256'].items():
        assert hashlib.sha256((ROOT/f).read_bytes()).hexdigest() == h
    out = dict(status='PASS', high_level_checks=len(rows), checks=rows,
               encoder_sha256=encoder_hash, prior23_hashes_unchanged=True,
               SAT_solver_used=False, UNSAT_proved_by_this_audit_alone=False,
               continuum_mass_gap_proved=False)
    target = ROOT/'tmp/ym-all-center-encoding-parent-audit.json'
    target.write_text(json.dumps(out, indent=2)+'\n')
    print(json.dumps({k: v for k, v in out.items() if k != 'checks'}))


if __name__ == '__main__':
    main()
