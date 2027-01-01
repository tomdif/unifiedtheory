"""Finite controls for the binary posterior, noisy bands and first binary loops arguments.

Run with Python 3.9 or newer from the repository root. The enumerated examples
check identities and inequality directions. They are not physical gap data.
"""
import argparse
from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
import json
from math import factorial, prod
import os

from flint import arb, ctx
import numpy as np


def constants():
    exp16 = sum(F(16**i, factorial(i)) for i in range(65))
    assert exp16**2 > 32*10**12
    charge = 18*F(7, 512)+19*18*F(1, 10**6)
    assert charge < F(1, 4)
    assert 2**22 == 512*8192
    assert F(8192, 512) == 16
    assert F(12, 11)/3*F(11, 2) == 2
    assert F(1, 16)/(1-F(1, 8)) <= F(1, 8)
    assert 10*F(1, 32)+F(1, 4)+6*F(1, 32) < 1
    assert 2000 > 12*140+8
    ctx.prec = 150
    assert 512*arb(2).log() > 354
    for n in (4, 8, 13, 33, 57, 97, 511, 1001):
        d = 16*n**4
        j0 = n**3//4
        p = F(32*j0, d)
        assert n**4*p**4/(1-p) <= F(1, 8)
    for j in range(13):
        q = F(j, 144)
        x = arb(q.numerator)/q.denominator
        if j:
            assert -(1-x).log() < 12*x/11
    return {"walk_charge_upper": str(charge), "trials_factor_bare": 2**22,
            "log_threshold": "11/2", "star_bound": "1/1000000"}


def qmul(a, b):
    s, x, y, z = a
    t, u, v, w = b
    return (s*t-x*u-y*v-z*w, s*u+x*t+y*w-z*v, s*v-x*w+y*t+z*u, s*w+x*v-y*u+z*t)


def conjugate(q):
    return (q[0], -q[1], -q[2], -q[3])


def quaternion_faces():
    """All comparisons use integers with a common denominator on each link."""
    axes = [(s, 0, 0, 0) for s in (-1, 1)]
    axes += [(0, s, 0, 0) for s in (-1, 1)]
    axes += [(0, 0, s, 0) for s in (-1, 1)]
    axes += [(0, 0, 0, s) for s in (-1, 1)]
    total = strict = 0
    for a in (2, 5, 101, 2048):
        den = a*a+1
        for j in range(100):
            pair = []
            for i in range(4):
                u = axes[(i*i+3*i+j*(2*i+1)+j//7) % 8]
                v = axes[2+(i+2*j+j//3) % 6]
                l = tuple(den*x for x in u)
                h = qmul(u, (a*a-1, *(2*a*x for x in v[1:])))
                if i >= 2:
                    l, h = conjugate(l), conjugate(h)
                assert sum((x-y)**2 for x, y in zip(l, h)) == 4*den
                pair.append((l, h))
            values = []
            for mask in product(range(2), repeat=4):
                terms = []
                for side in range(2):
                    value = (1, 0, 0, 0)
                    for p, m in zip(pair, mask):
                        value = qmul(value, p[m ^ side])
                    terms.append(value[0])
                values.append(sum(terms))
            osc = max(values)-min(values)
            assert osc <= 4*(6*den**3+den**2) <= 28*den**3
            strict += int(osc > 0)
            total += len(values)
    assert strict > 200
    return {"pairs": total//16, "exchange_masks": total, "nonzero_oscillations": strict}


def swap_example():
    """Two square sign faces sharing one link, with nonuniform one-link data."""
    faces = ((0, 1, 2, 3), (3, 4, 5, 6))
    fields = tuple(product((-1, 1), repeat=7))

    def local(z):
        return prod(2+(-1)**i*t for i, t in enumerate(z))

    def face(z, i):
        return 2+prod(z[a] for a in faces[i])

    def split(z, w, i):
        m = face(z, i)*face(w, i)
        # A discrepant link allows reversing both plaquette signs.
        lower = min(m, (4-face(z, i))*(4-face(w, i))) if any(
            z[a] != w[a] for a in faces[i]) else m
        return (lower, m-lower)

    weights = {z: local(z)*face(z, 0)*face(z, 1) for z in fields}
    norm = sum(weights.values())
    marg = [defaultdict(int), defaultdict(int)]
    joint = defaultdict(int)
    for z, val in weights.items():
        joint[z[0], z[-1]] += val
        marg[0][z[0]] += val
        marg[1][z[-1]] += val
    tv = F(sum(abs(joint[a, b]*norm-marg[0][a]*marg[1][b])
               for a, b in joint), 2*norm*norm)
    total = fail = pieces = moved = 0
    for z, w in product(fields, repeat=2):
        splits = [split(z, w, i) for i in range(2)]
        for u, v in product(range(2), repeat=2):
            mass = local(z)*local(w)*splits[0][u]*splits[1][v]
            if not mass:
                continue
            total += mass
            pieces += 1
            if u and v:
                fail += mass
                continue
            stop = 4 if u else 1
            zz, ww = w[:stop]+z[stop:], z[:stop]+w[stop:]
            after = local(zz)*local(ww)*split(zz, ww, 0)[u]*split(zz, ww, 1)[v]
            assert mass == after and zz[0] == w[0] and zz[-1] == z[-1]
            assert ww[:stop]+zz[stop:] == z
            moved += int(zz != z)
    assert total == norm**2 and 0 < tv <= F(fail, total) < 1 and moved
    return {"positive_pieces": pieces, "nonidentity_success": moved,
            "tv": str(tv), "failure": str(F(fail, total))}

def upper_average(items, theta):
    rest, numerator = theta, F(0)
    for val, mass in sorted(items, reverse=True):
        used = min(rest, mass)
        rest -= used
        numerator += used * val
        if not rest:
            break
    assert not rest
    direct = numerator / theta
    threshold = val
    assert direct == threshold+sum(p*max(x-threshold, 0) for x, p in items)/theta
    return direct


def gauge_squares():
    """Q8 gives the Haar first and second moments and kills imaginary conjugation means."""
    units = [tuple(int(a == i) for i in range(4)) for a in range(4)]
    group = [tuple(s*c for c in x) for s in (-1, 1) for x in units]
    assert all(sum(q[i]*q[j] for q in group) == 2*(i == j)
               for i, j in product(range(4), repeat=2))
    signed_basis = [units, units, list(map(conjugate, units)), list(map(conjugate, units))]
    sigma = {}
    for labels in product(range(4), repeat=4):
        p = units[0]
        for lst, a in zip(signed_basis, labels):
            p = qmul(p, lst[a])
        sigma[labels] = p[0]
    assert sum(bool(s) for s in sigma.values()) == 64
    count = 0
    for h, den in [((1, 0, 0, 0), 1), ((-1, 0, 0, 0), 1),
                   ((0, 1, 0, 0), 1), ((1, -1, 1, 1), 2), ((3, 4, 0, 0), 5)]:
        assert sum(x*x for x in h) == den**2
        sums = defaultdict(int)
        for a, b, c, d in product(group, repeat=4):
            # Tree representative (1,1,1,H) in traversal order, with raw links
            # three and four pointing backwards.
            first = (qmul(a, conjugate(b)), qmul(b, conjugate(c)), qmul(d, conjugate(c)))
            last = conjugate(qmul(qmul(d, h), conjugate(a)))
            inds = tuple(next(i for i, v in enumerate(q) if v) for q in first)
            sign = prod(q[i] for q, i in zip(first, inds))
            for i, val in enumerate(last):
                sums[inds+(i,)] += sign*val
        for labels, s in sigma.items():
            assert F(sums[labels], 16*8**4*den) == F(s*h[0], 1024*den)
            count += 1
    coefficient = F(6, 4*4**4)*F(3, 8)*F(1, 2*(2**20-1))
    assert coefficient == F(9, 8192*(2**20-1))
    return {"orientations_and_holonomies": count, "gauge_tuples_each": 8**4,
            "informative_labels_per_256": 64, "channel_amplitude": "1/1024",
            "information_coefficient": str(coefficient)}


def short_cycle_checks():
    """Testing frame cancellation and the fourth-power cost with repeated probes."""
    units = [tuple(int(a == i) for i in range(4)) for a in range(4)]
    group = [tuple(s*c for c in x) for s in (-1, 1) for x in units]
    perms = np.asarray(list(product(range(8), repeat=4)), dtype=np.int64).T
    total = 0
    tests = 0
    for t in (1, 2, 5, 20, 100):
        den = 1+t*t
        h = (t*t-1, 2*t, 0, 0)
        rot = np.array([[qmul(qmul(i, h), conjugate(j)) for j in group] for i in group])
        flat = np.array([[qmul(i, conjugate(j)) for j in group] for i in group])
        for coords in [(0, 0, 0, 0), (2, 0, 3, 1, 0), (1, 2, 0, 3, 3, 1)]:
            edges = [0, 1, 2, 3, 3, 1][:len(coords)]
            # Use exact integer sums over the independent vertex rotations for each string.
            f = [flat[perms[i], perms[(i+1) % 4], a] for i, a in zip(edges, coords)]
            v = [rot[perms[i], perms[0], a] if i == 3 else y
                 for i, a, y in zip(edges, coords, f)]
            m = edges.count(3)
            nn = [den if i == 3 else 1 for i in edges]
            phi = F(4*m*m, den)  # squared total chord
            values = []
            for signs in product((-1, 1), repeat=len(coords)):
                num = int(np.sum(prod(2*b+s*z for b, s, z in zip(nn, signs, v))))
                ref = int(np.sum(prod(2+s*z for s, z in zip(signs, f))))*den**m
                assert ref > 0 and num > 0
                if phi <= 1:
                    assert abs(F(num, ref)-1) <= 2*phi
                values.append((num, ref))
                total += 1
            norm = 8**4*den**m*4**len(coords)
            assert sum(n for n, _ in values) == sum(k for _, k in values) == norm
            chi = sum(F((n-k)**2, k*norm) for n, k in values)
            if phi <= 1:
                assert chi <= 4*phi**2
            tests += 1
    for r in (6, 8, 12):
        zero = (0, 0, 0, 0)
        vs = [zero, (1, 0, 0, 0), (1, 1, 0, 0), (0, 1, 0, 0)]
        incident = [{(tuple((v[i]-s*(i == j)) % r for i in range(4)), j)
                     for j in range(4) for s in (0, 1)} for v in vs]
        assert len(set.union(*incident)) == 28
        assert len(incident[0] | incident[1]) == 15
        n = r**4
        for j in range(4, n//64+1):
            assert prod(j-s for s in range(4))*32 >= 3*j**4
            assert (1-F(7, n))**(j-4) >= 1-F(7, 64)
    return {"frame_averages": tests, "positive_likelihoods": total,
            "square_incident_links": 28, "one_edge_incident_links": 15}


def binary_law(strength, steps):
    """One sign plaquette in the central subgroup, with the 12 zero coordinates retained."""
    fields = list(product((-1, 1), repeat=4))
    prior = {x: 1+strength*prod(x) for x in fields}
    origin = (0,)*4
    dimension = 16

    @lru_cache(maxsize=None)
    def metrics(net):
        mass = [prior[x]*prod(3**(abs(a)) for a, b in zip(net, x) if a*b > 0)
                for x in fields]
        total = sum(mass)

        def average(function):
            return sum(w*function(x) for w, x in zip(mass, fields))/total

        mu = [average(lambda x: x[i]) for i in range(4)]
        mean = average(prod)
        v = 1-mean**2
        cov = [average(lambda x: x[i]*prod(x))-mu[i]*mean for i in range(4)]
        mat = [[average(lambda x: x[i]*x[j])-mu[i]*mu[j] for i in range(4)] for j in range(4)]
        den = [4-m*m for m in mu]
        gain = sum(c*c/q for c, q in zip(cov, den))
        row = max(sum(map(abs, z)) for z in mat)
        assert 0 <= gain <= row*v/3 and row <= 4
        roots = np.sqrt(np.array(den, dtype=float))
        eig = np.linalg.eigvalsh(np.array(mat, dtype=float)/np.outer(roots, roots))
        assert eig[0] > -1.e-12 and float(gain) <= float(v)*eig[-1]+1.e-12
        assert eig[-1] <= float(row/3)+1.e-12
        if 0 in net:
            assert mean == strength
        return mu, v, gain, row

    probs = {origin: F(1)}
    theta_list = [F(1), F(1, 2), F(1, 10), F(1, 10000)]
    retention = {t: F(1) for t in theta_list}
    init = predicted = 1-strength**2
    transcripts = inequalities = 0
    for j in range(steps+1):
        assert sum(probs.values()) == 1
        new = defaultdict(F)
        averaged = gain = F(0)
        costs = []
        for net, p in probs.items():
            mu, v, z, row = metrics(net)
            averaged += p*v
            gain += p*z/dimension
            costs.append((row/(3*dimension), p))
            transcripts += 1
            if j == steps:
                continue
            new[net] += p*F(12, dimension)
            for a, m in enumerate(mu):
                for sign in (-1, 1):
                    nxt = net[:a]+(net[a]+sign,)+net[a+1:]
                    new[nxt] += p*(2+sign*m)/(4*dimension)
        assert averaged == predicted
        for t in theta_list:
            assert init*retention[t] <= max(t, averaged)
            if j == steps:
                continue
            ell = upper_average(costs, t)
            assert 0 <= ell <= F(1, 12)
            retention[t] *= 1-ell
            if averaged >= t:
                assert gain <= averaged*ell
            inequalities += 1
        if j < 4:
            assert averaged == init
        if j < 3:
            assert gain == 0
        predicted = averaged-gain
        probs = new
    assert averaged < init
    return {"bias": str(strength), "prefixes_after_grouping": transcripts,
            "distinct_posteriors_checked": metrics.cache_info().currsize,
            "iterations_with_tail_bounds": inequalities, "trials": steps}


def band_laws():
    """Check tensorization after a TV perturbation for all binary tests on three bands."""
    states = tuple(product((-1, 1), repeat=3))
    count = nonzero = 0

    def averaged_loss(law, f, omitted):
        totals, moments = defaultdict(F), defaultdict(F)
        for z in states:
            key = z[:omitted]+z[omitted+1:] if omitted >= 0 else ()
            totals[key] += law[z]
            moments[key] += law[z]*f[z]
        return 1-sum(moments[a]**2/p for a, p in totals.items())

    for k in (0, 1, 3, 6):
        raw = {z: 12+2*z[0]-z[2]+k*prod(z) for z in states}
        law = {z: F(w, sum(raw.values())) for z, w in raw.items()}
        marg = [{s: sum(law[z] for z in states if z[i] == s) for s in (-1, 1)}
                for i in range(3)]
        q = {z: prod(m[s] for m, s in zip(marg, z)) for z in states}
        tv = sum(abs(law[z]-q[z]) for z in states)/2
        for signs in product((-1, 1), repeat=7):
            f = dict(zip(states, (1,)+signs))
            losses = [averaged_loss(law, f, j) for j in range(-1, 3)]
            indep = [averaged_loss(q, f, j) for j in range(-1, 3)]
            assert all(abs(x-y) <= 4*tv for x, y in zip(losses, indep))
            assert indep[0] <= sum(indep[1:])
            assert losses[0] <= sum(losses[1:])+16*tv
            nonzero += int(losses[0] > sum(losses[1:]))
            count += 1
    assert nonzero
    return {"band_tests_modulo_reversal": count, "failed_without_tv_allowance": nonzero}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true")
    opt = parser.parse_args()
    if opt.lean:
        import check_wilson_invariant_return as replay
        replay.AUDITS = ("NoisyBands",)
        replay.verify_lean(os.environ.copy())
        return
    results = {
        "description": "Finite algebra checks only. No physical covariance bound is assumed measured.",
        "constants": constants(),
        "quaternion_faces": quaternion_faces(),
        "isolated_squares": gauge_squares(),
        "dilute_checks": short_cycle_checks(),
        "two_sign_faces": swap_example(),
        "sign_plaquette_experiments": [binary_law(t, 8) for t in (F(0), F(1, 2), F(15, 16))],
        "band_controls": band_laws(),
    }
    print(json.dumps(results, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
