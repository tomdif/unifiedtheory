"""Model checks of local quantum reconstruction and shifted moment determinants."""
import argparse
from fractions import Fraction as Q
from itertools import combinations, permutations
import json
import math
from pathlib import Path

import numpy as np
from scipy.special import k1
from scipy.sparse.csgraph import dijkstra

if not __debug__:
    raise RuntimeError("Checks require assertions.")
OUT = Path(__file__).resolve().parents[1]/"data/wilson_local_probe.json"


def second_difference(x):
    return x[2]-2*x[1]+x[0]


def estimate(t, samples):
    """Only three normalized real magnitudes enter. No distance argument."""
    rr = [a*(1/c - 1) for a, c in enumerate(samples, start=1)]
    y = rr[0]
    assert .45 <= samples[0] <= .55
    phi = [(a+y)*((a+y)*math.log(a+y)-a*math.log(a)) for a in range(1, 4)]
    denominator = second_difference(phi)
    assert denominator >= 1/28
    two = 2*(rr[1]-rr[0])/(y*t*t*math.log(1/t))
    three = -4*second_difference(rr)/(t*t*denominator)
    return t*math.sqrt(y), two, three


def sphere(t, r, v):
    # S^3 of unit radius. The modes of -Delta+v have squared frequencies
    # k^2 + (v-1), multiplicities k^2. The zonal factor is sin(kr)/(k sin r).
    k = np.arange(1, math.ceil(48/t)+2, dtype=float)
    freq = np.sqrt(k*k+v-1)
    weights = k*k*np.exp(-t*freq)/freq
    zonal = np.sin(k*r)/(k*math.sin(r))
    return float(np.sum(weights*zonal)/np.sum(weights))


def sphere_exact(t, r):
    return 1/(1+(math.sin(r/2)/math.sinh(t/2))**2)


def torus_kernel(t, r, theta, mass=1., side=4., cut=9):
    # W on a three-torus, omitting a common factor 1/(4 pi^2). The second
    # color is the conjugate. The chosen local gauge puts the twist at a seam.
    shift = np.arange(-cut, cut+1, dtype=float)
    x = r + side*shift
    yz = (side*shift)**2
    d = np.sqrt((t*t+x[:, None, None]**2)+yz[None, :, None]+yz[None, None, :])
    radial = mass*k1(mass*d)/d
    return complex(np.sum(np.exp(-1j*theta*shift)*radial.sum(axis=(1, 2))))


def torus(t, r, angle, cut=9):
    return abs(torus_kernel(t, r, angle, cut=cut))/torus_kernel(t, 0, angle, cut=cut).real


def local_tests():
    # Scalar curvature is 6 on the sphere and 0 on the torus.
    models = {
        "sphere_V_1": (lambda t, r: sphere(t, r, 1.), 0.),
        "sphere_V_2": (lambda t, r: sphere(t, r, 2.), 1.),
        "sphere_V_0.5": (lambda t, r: sphere(t, r, .5), -.5),
        "torus_untwisted": (lambda t, r: torus(t, r, 0.), 1.),
        "torus_twisted": (lambda t, r: torus(t, r, math.pi/2), 1.),
    }
    result = {}
    for label, (get, target) in models.items():
        rows = []
        for n in (5, 7, 9, 11):
            t = 2.**(-n)
            # The same unknown separation in the three measurements.
            r = .97*t
            obs = [get(math.sqrt(a)*t, r) for a in range(1, 4)]
            distance, two, three = estimate(t, obs)
            if label == "sphere_V_1":
                assert abs(obs[0]-sphere_exact(t, r)) < 2e-14
            if label == "torus_twisted":
                assert abs(obs[0]-torus(t, r, math.pi/2, 12)) < 2e-14
            assert abs(distance/r-1) < .006
            rows.append([n, round(distance/r, 6), round(two, 5), round(three, 5)])
        assert abs(three-target) < .0001, (label, rows)
        assert abs(two-target) < .23, (label, rows)
        result[label] = {"target": target, "rows": rows}
    return {"columns": ["minus_log2_t", "estimated_to_actual_length",
                        "two_delay_estimate", "three_delay_estimate"], "models": result}


def graph_test():
    # A great circle of S^3. Reconstruct against shuffled labels and use only
    # pairs selected by the observed normalized correlations.
    rng = np.random.default_rng(42)
    rows = []
    for n in (64, 128, 256, 512):
        points = rng.permutation(n)
        x = points*2*math.pi/n
        delta = np.abs(x[:, None]-x[None, :])
        true = np.minimum(delta, 2*math.pi-delta)
        t = 2*math.pi/n
        c = 1/(1+(np.sin(true/2)/math.sinh(t/2))**2)
        active = (.2 <= c) & (c <= .8)
        edge = np.where(active, t*np.sqrt(1/c-1), 0)
        got = dijkstra(edge, directed=False)
        assert np.all(np.isfinite(got))
        error = float(abs(got-true).max())
        assert error < 2*t*t
        rows.append([n, round(error, 8)])
    return {"points_and_maximum_error": rows}


def holonomy_test():
    rows = []
    for n in (32, 64, 128, 256):
        t = 4/n
        theta = math.pi/2
        k = torus_kernel(t, t, theta)
        seam = torus_kernel(t, t-4, theta)
        loop = (k/abs(k))**(n-1)*(seam/abs(seam))
        assert abs(loop.real-math.cos(theta)) < t*t
        assert abs(abs(loop)-1) < 3e-13
        assert abs(seam-torus_kernel(t, t-4, theta, cut=12))/abs(seam) < 3e-14
        rows.append([n, round(loop.real, 8)])
    return {"nodes_and_half_trace": rows, "target_half_trace": 0,
            "untwisted_gap": 1, "twisted_gap": round(math.hypot(1, math.pi/8), 9)}


def quat(a, b, c, d):
    return np.array([[a+1j*b, c+1j*d], [-c+1j*d, a-1j*b]])/math.sqrt(a*a+b*b+c*c+d*d)


def frame_tests():
    # Pair magnitudes, ordered loop traces and reconstruction from triples.
    rng = np.random.default_rng(31230)
    for _ in range(60):
        q = [quat(*rng.normal(size=4)) for _ in range(6)]
        g = [quat(*rng.normal(size=4)) for _ in range(6)]
        link = [g[i] @ q[i] @ g[(i+1) % len(q)].conj().T for i in range(len(q))]
        assert abs(np.trace(np.linalg.multi_dot(link))-np.trace(np.linalg.multi_dot(q))) < 1e-12
        a, b, c = q[:3]
        tr = lambda z: np.trace(z).real/2
        # Move the second walk to the first vertex along a random connector.
        transported = g[0] @ b @ g[0].conj().T
        product = (tr(a @ transported) + tr(a @ transported.conj().T))/2
        assert abs(product - tr(a)*tr(b)) < 1e-12
        pair = lambda x, y: tr(x)*tr(y)-tr(x@y)
        volume = (tr(a)*tr(b)*tr(c)-tr(c)*pair(a, b)-tr(a)*pair(b, c)
                  -tr(b)*pair(a, c)-tr(a@b@c))
        xyz = np.array([[x[0, 0].imag, x[0, 1].real, x[0, 1].imag] for x in (a, b, c)])
        assert abs(volume-np.linalg.det(xyz)) < 1e-12
    return 60


def det(a):
    n = len(a)
    total = Q()
    for p in permutations(range(n)):
        k = sum(p[i] > p[j] for i in range(n) for j in range(i+1, n))
        total += (-1)**k * math.prod(a[i][j] for i, j in enumerate(p))
    return total


def delay_tests():
    nodes = [Q(1), Q(5, 6), Q(3, 4), Q(1, 2), Q(1, 5)]
    weights = [Q(1, 2**(i+2)) for i in range(len(nodes))]
    count = 0
    for size in range(2, 6):
        for offsets in (list(range(size)), [i*i+2*i for i in range(size)]):
            for t in (0, 4, 15):
                def moment(j):
                    return sum(w*x**j for x, w in zip(nodes, weights))
                lhs = det([[moment(t+i+j) for i in offsets] for j in offsets])
                rhs = Q()
                for idx in combinations(range(len(nodes)), size):
                    mat = [[nodes[k]**i for i in offsets] for k in idx]
                    rhs += det(mat)**2*math.prod(weights[k]*nodes[k]**t for k in idx)
                assert lhs == rhs > 0
                count += 1
    return count


def finite_levels():
    # Two independent binary transfer factors with the same step eigenvalue.
    # Degenerate level at a; positive eigenvalues are 1,a,a,a^2.
    a = Q(3, 5)
    count = 0
    for n in (1, 2, 7, 31, 83):
        z = (1-a**n)/(1+a**n)
        def entry(i, j):
            return z**bin(i ^ j).count("1")
        for k in (2, 3, 4):
            got = max(det([[entry(i, j) for i in pick] for j in pick])
                      for pick in combinations(range(4), k))
            target = {2: 1-z**4, 3: (1-z**2)**2, 4: (1-z**2)**4}[k]
            assert got == target
            count += 1
    return count


def hidden_line():
    # A uniform band on [0,1/2], plus a slower discrete line at 3/4.
    # Work exactly, avoiding loss of the small difference between nearly
    # identical rows. For a k by k positive matrix det/trace(adj) is the
    # harmonic sum bound [smallest/k, smallest].
    rows = []
    for n in (16, 64, 256, 1024):
        def s(j):
            return 1+Q(1, 2**j*(j+1))+Q(3, 4)**j
        row = [n]
        for r in (2, 3):
            offsets = [0, 2, 5][:r]
            a = [[s(n+i+j) for i in offsets] for j in offsets]
            minors = []
            for i in range(r):
                keep = [j for j in range(r) if j != i]
                minors.append(a[i][i]*det([[a[j][k] for k in keep] for j in keep]))
            bound = det(a)/sum(minors)
            assert bound > 0
            rate = (math.log(bound.denominator)-math.log(bound.numerator))/n
            row.append(round(rate, 7))
        rows.append(row)
    assert abs(rows[-1][1]-math.log(4/3)) < .01
    assert abs(rows[-1][2]-math.log(2)) < .025
    return {"columns": ["delay", "two_by_two_rate", "three_by_three_rate"],
            "rows": rows, "limiting_rates": [round(math.log(4/3), 7), round(math.log(2), 7)]}


def window_tests():
    """Time-coefficient expansion vs. direct integration in the shifted coordinate."""
    rows = []
    for u in (Q(1, 3), Q(1, 2)):
        coeff = [Q(1)]
        for n in range(1, 129):
            new = [Q()]*(len(coeff)+2)
            for j, c in enumerate(coeff):
                new[j] += (1-u*u)*c
                new[j+1] += 2*u*c
                new[j+2] -= c
            coeff = new
            if n not in (2, 8, 32, 128):
                continue
            for x in (Q(0), u, Q(1), Q(2)):
                assert sum(c*x**j for j, c in enumerate(coeff)) == (1-(x-u)**2)**n >= 0
            for b in (Q(1), Q(1, 8)):
                moment_sum = sum(c*b**j/(j+1) for j, c in enumerate(coeff))
                integrated = sum((-1)**k*math.comb(n, k)*((b-u)**(2*k+1)+u**(2*k+1))
                                 / (b*(2*k+1)) for k in range(n+1))
                assert moment_sum == integrated > 0
                scaled = math.sqrt(n)*float(moment_sum)
                if n == 128:
                    if b == 1:
                        assert abs(scaled - math.sqrt(math.pi)) < .006
                    else:
                        assert scaled < .01
                rows.append([str(u), str(b), n, round(scaled, 8)])
    return {"columns": ["target_x", "uniform_band_upper_x", "degree_parameter",
                        "sqrt_n_times_filter_average"], "rows": rows}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write", action="store_true")
    args = p.parse_args()
    result = {"local": local_tests(), "geometry": graph_test(), "transport": holonomy_test(),
              "noncommuting_frame_checks": frame_tests(), "exact_moment_checks": delay_tests(),
              "finite_levels": finite_levels(), "extra_line": hidden_line(),
              "energy_window": window_tests(),
              "scope": "Prescribed free backgrounds and finite moment models. No Wilson gap inferred."}
    record = json.dumps(result, sort_keys=True, indent=2)+"\n"
    if args.write:
        OUT.write_text(record)
    if OUT.read_text() != record:
        raise SystemExit("Recorded model mismatch")
    print(record, end="")


if __name__ == "__main__":
    main()
