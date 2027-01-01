"""Check the two-axis Mellin identity, scaled windows, and alignment estimates."""
import argparse
import json
import math
from pathlib import Path

import numpy as np
from scipy.integrate import quad
from scipy.special import iv, kv

if not __debug__:
    raise RuntimeError("Checks require assertions")
OUT = Path(__file__).resolve().parents[1] / "data/wilson_loop_density.json"


def axial_rotation():
    # 1+1-dimensional orbit at fixed spectator, d p/E = d(rapidity).
    r = np.linspace(-10., 10., 20001)
    dr = 20/(len(r)-1)
    b, ell, padding = 1., 3., .65
    count = 0
    for mass in (.18, .7, 1.45, 2.7):
        energy, mom = mass*np.cosh(r), mass*np.sinh(r)
        # The spatial clock has H=energy and q=mom in its own rapidity.
        # Its rotated weight is complex and the original one is nonnegative.
        w = dr*np.exp(-padding*energy)*(energy-1.1+.2*mom)**2
        v = (dr*np.exp(-b*energy+1j*padding*mom)
             *(-1j*mom-1.1+.2j*energy)**2)
        for sign in (-1, 1):
            for absolute in (0., .25, 1., 2.5, 5., 8.):
                freq = sign*absolute
                first_phase = -ell*energy+1j*freq*(math.log(mass)+sign*r)
                left = w*np.exp(first_phase)
                right = v*np.exp(1j*ell*mom+1j*freq*(math.log(mass)-sign*r))
                phase = math.exp(-math.pi*absolute/2)
                for angle in (-.94, -.51, 0., .51, .94):
                    z = 2*b*np.exp(1j*angle)
                    first = np.sum(w*np.exp(first_phase+1j*z*mom))
                    second = phase*np.sum(right*np.exp(-(z-b)*energy))
                    assert abs(first-second) < 1e-12
                    count += 1
                budget = w.sum()**(2/3)*np.abs(v).sum()**(1/3)
                assert abs(left.sum()) <= budget*phase**(1/3) + 1e-12
    return {"quarter_turn_comparisons": count, "circle_bounds": count//5}


def scaled_window(n, m, target, a=1.):
    """sqrt(n)*J on sqrt(E^2-m^2)_+ exp(-aE) dE. Integrate in the scaled x variable."""
    u, root = math.exp(-target), math.sqrt(n)
    lo = max(-12., -root*u)
    hi = min(12., root*(math.exp(-m)-u))
    if hi <= lo:
        return 0.
    def integrand(z):
        x = u+z/root
        e = -math.log(x)
        filt = math.exp(n*math.log1p(-z*z/n))
        return filt*x**(a-1)*math.sqrt(max(0., (e-m)*(e+m)))
    opts = dict(epsabs=2e-12, epsrel=2e-12)
    result, err = quad(integrand, lo, hi, **opts)
    assert err < 1e-10
    return result


def spectra():
    target = math.log(2)
    masses = (0., .3, target, 1.1)
    # For a=1 the scaled density at u is simply sqrt(M^2-m^2)_+.
    asymptotic = [math.sqrt(math.pi*max(0., target**2-m**2)) for m in masses]
    edge = math.gamma(.75)*math.sqrt(2*target*math.exp(target))/2
    rows = []
    for n in (16, 64, 256, 1024, 4096, 65536, 1048576):
        values = [scaled_window(n, m, target) for m in masses]
        rows.append([n] + [round(v, 8) for v in values + [n**.25*values[2]]])
    assert max(abs(rows[-1][1+i]-asymptotic[i]) for i in (0, 1, 3)) < 2e-6
    assert abs(rows[-1][-1] - edge) < .003
    # Disjoint sectors, gapped primary mass 1.1, massless contaminant amplitude s.
    # Both vectors coincide after projection to the primary sector.
    mixed = []
    for h in range(6):
        s = 2.**(-h)
        low = scaled_window(65536, 0., target)
        high = scaled_window(65536, 1.1, target)
        measured = high + s*s*low
        assert abs(math.sqrt(measured) - math.sqrt(high)) <= s*math.sqrt(low) + 1e-14
        mixed.append([h, s, round(measured, 10), round(s*s*asymptotic[0], 10)])
    return {"target_energy": round(target, 10), "masses": [round(m, 10) for m in masses],
            "columns": ["n", "massless", "inside_band", "edge", "below_band",
                        "edge_times_fourth_root_n"], "scaled_window": rows,
            "limits": [round(v, 8) for v in asymptotic+[edge]],
            "mixture_columns": ["h", "amplitude", "scaled_value_n_65536", "limit"],
            "mixture": mixed}


def aligned_grids():
    rng = np.random.default_rng(301226)
    cases = 0
    for stride in (3, 9, 27, 81):
        for k in range(2, 13):
            for _ in range(8):
                current = rng.integers(-5*stride, 5*stride, size=(k, 4))
                current[:, 0] += np.arange(k)*(4*k+10)*stride
                current[:, 1] = current[0, 1]
                target = current//stride*stride
                for axis in (1, 2, 3):
                    seen = set()
                    for row in target:
                        while row[axis] in seen:
                            row[axis] += stride
                        seen.add(row[axis])
                diff = np.vstack([target-current, np.zeros((1, 4), dtype=int)])
                assert np.abs(diff).max() <= k*stride
                for j in range(k):
                    assert np.array_equal(current[:j+1]+diff[j], target[:j+1])
                    current[:j+1] += diff[j]-diff[j+1]
                    assert np.diff(current[:, 0]).min() > 0
                assert np.array_equal(current, target)
                cases += 1
    return cases


def posterior_checks():
    # Finite reflected model. Coarse states are correlated through a common
    # latent, finer states have a small shared residual at fixed coarse states.
    rng = np.random.default_rng(517)
    cases = 0
    for size in (2, 5, 11):
        for eps in (0., .001, .03, .2, 1.):
            latent = rng.random((size, size))
            coarse = latent @ latent.T
            coarse /= coarse.sum()
            noise = rng.random(6)
            noise /= noise.sum()
            iid = np.outer(noise, noise)
            joint = np.kron(coarse, (1-eps)*iid + eps*np.diag(noise))
            compared = np.kron(coarse, iid)
            tv = np.abs(joint-compared).sum()/2
            assert np.linalg.eigvalsh(joint).min() > -1e-13
            for _ in range(15):
                f = rng.uniform(-1, 1, (size, len(noise)))
                r = (f - (f @ noise)[:, None]).ravel()
                assert abs(r @ compared @ r) < 1e-13
                residual = r @ joint @ r
                assert -1e-13 <= residual <= 8*tv+1e-13
                cases += 1
    return cases


def exterior_source():
    # Smoothstep between r=1 and r=2, C^2 suffices to test the source integral.
    # The original two-point function is the fundamental solution of -Delta+m^2.
    # A compact annular source obtained by the commutator should have H_m(m,0)=1.
    def radial_integrand(r, mass):
        x = r-1.
        d = 30*x*x*(1-x)**2
        dd = 60*x*(1-x)*(1-2*x)
        if mass == 0.:
            g, dg, angular = 1/r**2, -2/r**3, 1.
        else:
            z = mass*r
            g = mass*kv(1, z)/r
            dg = -mass**2*kv(2, z)/r
            angular = 2*iv(1, z)/z
        source = -(dd+3*d/r)*g - 2*d*dg
        return .5*r**3*source*angular
    masses = (0., 1.e-6, .01, .15, .95, 2., 7., 16.)
    for m in masses:
        h, err = quad(radial_integrand, 1., 2., args=(m,), epsabs=1.e-12, epsrel=1.e-12)
        assert abs(h-1.) < 2.e-11 and err < 1.e-10
    # An accumulation of positive masses m_j=exp(-2^j) with weights 2^-j.
    # z=m_j*t=m_j/v. Evaluate only within a stable range of log z.
    def term(log_z):
        if log_z < -32:
            return 1., 1.
        if log_z > 6:
            return 0., 0.
        z = math.exp(log_z)
        ret = z*kv(1, z)
        band = 0. if z >= 1 else math.sqrt(1-z*z)-z*z*math.acosh(1/z)
        assert 0 <= ret <= 1+1.e-13 and 0 <= band <= 1
        return ret, band
    rows = []
    for j in (1, 2, 3, 4, 6, 9, 12):
        log_t = 3*2**(j-1)
        vals = [term(log_t-2**k) for k in range(1, 61)]
        a, b = [math.fsum(x*2.**(-k) for k, x in enumerate(col, 1)) for col in zip(*vals)]
        assert b <= math.e*a*2
        if j >= 6:
            assert abs(a-2.**(-j)) < 1.e-12 and abs(b-a) < 1.e-12
        rows.append([log_t] + [round(x, 10) for x in (a, b, a+.125, b+.125)])
    assert all(y[1] < x[1] and y[2] < x[2] for x, y in zip(rows, rows[1:]))
    return {"annular_integrals": len(masses),
            "columns": ["log_t", "4pi2_t2_return", "8pi2_t2_band_at_1_over_t",
                        "return_with_atom", "band_with_atom"], "rows": rows}


def multipole_test():
    # Normalized S^3 axial averages. The factor 4 pi^2 is built into both kernels.
    # Two copies of a time difference at (s,s+a) have three signed source offsets.
    phi = np.arange(1, 513)*math.pi/513
    x = np.cos(phi)
    area = 2*np.sin(phi)**2/513
    offset = np.array([1., 2., 3.])   # s=1/2, a=1
    weight = np.array([1., -2., 1.])
    mass = .7
    rows = []
    for r in (5., 9., 16., 32., 64.):
        d = np.sqrt(r*r+2*r*x[:, None]*offset+offset**2)
        free = (1/d**2) @ weight
        massive = (mass*kv(1, mass*d)/d) @ weight
        row = [r]
        for k in (0, 2, 4):
            u = np.sin((k+1)*phi)/np.sin(phi)
            expected = float(weight @ (-offset)**k)
            # B_k uses U_k/(k+1), which cancels the extraction factor k+1.
            pure = r**(k+2)*(area*u @ free)
            full = r**(k+2)*(area*u @ (free+massive))
            assert abs(pure-expected) < 1.e-7, (r, k, pure, expected)
            row.append(round(float(full), 8) or 0.)
        rows.append(row)
    assert np.allclose(rows[-1][1:], [0., 2., 50.], atol=1.e-7, rtol=0.)
    return {"columns": ["radius", "order_0", "order_2", "order_4"],
            "extra_mass": mass, "limits": [0, 2, 50], "rows": rows}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    result = {"angular": axial_rotation(), "spectra": spectra(),
              "exterior": exterior_source(), "multipoles": multipole_test(),
              "alignment_checks": aligned_grids(), "conditional_checks": posterior_checks(),
              "scope": "Model diagnostics only. No Wilson gap assumed or inferred."}
    record = json.dumps(result, sort_keys=True, indent=2)+"\n"
    if args.write:
        OUT.write_text(record)
    if OUT.read_text() != record:
        raise SystemExit("Saved diagnostics disagree with replay")
    print(record, end="")


if __name__ == "__main__":
    main()
