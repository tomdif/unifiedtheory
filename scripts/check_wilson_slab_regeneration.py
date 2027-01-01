"""Small positive transfer examples for WILSON_SLAB_REGENERATION.md."""
import argparse
from collections import defaultdict
from itertools import product
import json
import os

from flint import arb, arb_mat, ctx
from check_wilson_transverse_face_bound import dot, zero
from check_wilson_one_step_sign_record import trace


def row(M, i):
    return [M[i, j] for j in range(M.ncols())]


def distance(a, b):
    return sum((x-y)**2 for x, y in zip(a, b)).sqrt()


def check(k, skew, scale, left, right, gaps):
    # A positive rectangular crossing, in Perron units.
    A = arb_mat([[k, 1, 1], [1, k+skew, 1]])
    Q = A*A.transpose()
    norm = (trace(Q)+((Q[0, 0]-Q[1, 1])**2+4*Q[0, 1]**2).sqrt())/2
    A = A/norm.sqrt()
    Q = A*A.transpose()
    N, s = 16*scale, 3*scale
    R = Q**s
    Z = trace(Q**(2*s))
    f = [dot(row(R, i), row(R, i)).sqrt() for i in range(2)]
    u = [[p/f[i] for p in row(R, i)] for i in range(2)]
    zero(dot(f, f)-Z)
    w = left+1+right
    T = sum(gaps)+w*len(gaps)
    W = trace(Q**T)
    C, weights, means = [], [], []
    approx_bound = arb(0)
    for ell in (left, right):
        c = Q**ell*A
        C.append(c)
        for entry in (c*c.transpose()-Q**(2*ell+1)).entries():
            zero(entry)
        h = [sum(f[x]*c[x, i] for x in range(2)) for i in range(3)]
        a = [[sum(f[x]*c[x, i]*u[x][j] for x in range(2))/h[i]
              for j in range(2)] for i in range(3)]
        weights.append(h)
        means.append(a)
        moment = sum(h[i]*sum(f[x]*c[x, i]*distance(u[x], a[i])**2 for x in range(2))
                     for i in range(3))
        target = trace(Q**(2*s+2*ell+1))
        zero(moment-dot(h, h)+target)
        delta = Z-target
        assert delta > 0 and moment < delta+arb("1e-36")
        assert delta < 8*(2*ell+1)*trace(Q**(N//4))/N
        approx_bound += (Z*delta).sqrt()
    base_mass = dot(weights[0], weights[1])
    zero(base_mass-sum(f[x]*(Q**w)[x, y]*f[y] for x, y in product(range(2), repeat=2)))
    approx_bound *= len(gaps)*Z**(len(gaps)-1)

    def bilinear(a, M, b):
        return sum(a[i]*M[i, j]*b[j] for i, j in product(range(2), repeat=2))

    gap_mats = [Q**g for g in gaps]
    bridge_mats = [Q**(g-2*s) for g in gaps]
    # Generate the mark and a further binary observation at the first cut.
    states = []
    for x, y, i, bit in product(range(2), range(2), range(3), range(2)):
        b = f[x]*C[0][x, i]*C[1][y, i]*f[y]*arb(3 if bit == x else 1)/4
        states.append((x, y, i, bit, b))
    sums = defaultdict(lambda: [arb(0), arb(0)])
    all_states = []
    for cells in product(states, repeat=len(gaps)):
        B, F, H = arb(1), arb(1), arb(1)
        obs = tuple((cell[2], cell[3]) for cell in cells)
        for j, cell in enumerate(cells):
            _, y, i, _, b = cell
            x, _, l, _, _ = cells[(j+1) % len(gaps)]
            B *= b
            F *= gap_mats[j][y, x]/(f[y]*f[x])
            H *= bilinear(means[1][i], bridge_mats[j], means[0][l])
        all_states.append((obs, B, F, H))
        sums[obs][0] += B
        sums[obs][1] += B*F
    zero(sum(row[0] for row in sums.values())-base_mass**len(gaps))
    zero(sum(row[1] for row in sums.values())-W)
    approximation = error = arb(0)
    reconstructed = defaultdict(lambda: arb(0))
    for obs, B, F, H in all_states:
        raw_mass, true_mass = sums[obs]
        # Condition the common product law on the *same* observation.
        sim = true_mass*B/raw_mass
        reconstructed[obs] += sim
        approximation += B*abs(F-H)
        error += abs(B*F-sim)/2
    for obs, mass in reconstructed.items():
        zero(mass-sums[obs][1])
    assert error < approximation+arb("1e-36")
    assert approximation < approx_bound+arb("1e-36")
    assert error/W > arb("1e-40")
    return len(all_states), len(sums)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true")
    args = parser.parse_args()
    ctx.prec = 384
    models = joint = records = 0
    for k, skew, scale, left, right in product((2, 7, 29, 200), (0, 1), (1, 2, 4), (1, 2), (1, 2)):
        for gaps in ((6*scale+1,), (6*scale, 8*scale+3), (9*scale, 18*scale)):
            count, obs = check(k, skew, scale, left, right, gaps)
            models += 1
            joint += count
            records += obs
    print(json.dumps({
        "scope": "finite positive transfer examples, no Wilson trace bound checked",
        "arithmetic": "Arb, 384 bits, equality radius below 1e-36",
        "models": models,
        "label_moment_comparisons": 2*models,
        "joint_entries": joint,
        "preserved_observation_masses": records,
    }, indent=2), flush=True)
    if args.lean:
        import check_wilson_invariant_return as replay
        replay.AUDITS = ("ProbePaths", "ProbeScale", "GaugeProbeCost", "PairedSlabInformation",
                         "CyclicSignTest", "VariationalSignTest", "TransverseFaceBound",
                         "SparseSlabSigns", "PlaquetteSourceEntropy", "SixLinkLabels",
                         "OneStepSignRecord", "LoopConcentration", "SlabRegeneration")
        replay.verify_lean(os.environ.copy())


if __name__ == "__main__":
    main()
