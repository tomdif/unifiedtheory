"""Constants and independent finite controls for WILSON_CUBE_MEAN.md."""
import argparse
from fractions import Fraction as F
from itertools import product
import json
from math import factorial
import os
from pathlib import Path

from flint import arb, ctx

from check_wilson_quarter_pair import spectral_basis

ROOT = Path(__file__).resolve().parents[1]
P = F(".03880")
D = F(".19337")
HMAX = F(1, 1000)


def exp_lo(x, n=60):
    assert x >= 0
    return sum(F(x)**j / factorial(j) for j in range(n+1))


def constants():
    """Directed rational bounds, without floating point arithmetic."""
    row, = [r for r in json.loads((ROOT/"data/wilson_fractional_shifts.json").read_text())["rows"]
            if r["seed_e8"] == 3880000]
    assert row["aspect_min"] == "3/2" and row["rate_e8"]["16"] == 10904903
    assert row["early_rate_e8"] == 5801602
    assert exp_lo(F("5.078")) > 160
    assert 2*F("5.078")-1+F(1, 80) < F("9.17")
    b, t = F(".00764"), F(".0348")
    assert b*b < P**3
    # (147 x²-.57)(x+b/2)+2b dominates 147(x-t)²(x+2t+b/2) on x >= 0.
    assert 147*(3*t*t+b*t) > F(".57")
    assert 2*b-F(".57")*b/2 > 147*t*t*(2*t+b/2)
    assert 4*F(".757")**5 < 1
    assert (57*F(".757")-32)/55 > F(".202")
    h, c, m, a = HMAX, F(".04"), F(".4"), F(".202")
    assert 1/(1-11*h) < F("1.012")
    assert 1+F("1.012")*11*h/2 < F("1.006")
    assert F("1.012")*11*h/2 < F(".0056")
    assert m/(1+m*h) > F(".399")
    assert c*(1-m*h)-F(".0056") > F(".034")
    assert 64*c*h < a*(1-m*h)
    k = F("1.006")
    assert 64*k < 320*a
    q = F(".0275")
    assert k*(q+F(1, 160)) < F(".034")
    assert k*(F("9.17")+151*q) < 320*F(".042")
    assert k*q*F(".57") > F(".375")*F(".042")
    assert F(".375") < F(".399")
    assert F(".034")*D > F(".375")*F(".0175")
    assert F("57.5")*F(".0175") >= k
    assert F(".375")/640 == F(3, 5120)
    assert F(".375")/F("57.5") == F(3, 460)
    assert F(".0003")*F("1.6") == F(".00048")
    assert F(".00048")+15*h <= F(".016")
    assert F(".57")-151*F(".00048") > (1+151*h)*F(".43")
    assert F("9.17")*(F(".00048")/F(".43")+h)+F(1, 160)+F(".016") < F(".042")
    assert 15*F("1.012")*(F(".042")+11*h) < F(".81")
    assert F(1, 4000)+1/exp_lo(10)+4/exp_lo(15) < F(".0003")
    assert 2*F(48)**2/512-F(48, 2) == -15
    assert 3/exp_lo(16) < F(3, 5120)**2
    fixed = {}
    for rate in (F(".59162"), F(".00966")):
        s = 12
        while s*rate < 16:
            s += 12
        fixed[str(rate)] = s
    examples = {}
    for A in [1, 10, 100, 1000]:
        j = 0
        while 15*A*F(".81")**j >= F(".43"):
            j += 1
        examples[str(A)] = j
    return {
        "opposite_cut_first_multiple_of_12_for_gs_16": fixed,
        "tv_mean": str(F(3, 5120)), "excited_mean": str(F(3, 2560)),
        "clipped_entropy_mean": str(F(3, 460)), "pressure_only_mean_fine_grid": str(D/15),
        "quarter_information_mean_fine_grid": str(F(".01115")),
        "single_sign_intervals_by_initial_bound": examples,
        "pressure_line_support": str(t), "max_log_step": str(h),
    }


def A(x):
    x = F(x)
    return arb(x.numerator)/x.denominator


def stronger():
    """Enclose the scalar log costs from below on all panels, including the ends."""
    rows = []
    a = P
    for t, u, count, bound in [(F(".045"), 1, 1024, F(".0223")),
                                (F(".04"), 0, 640, F(".0200"))]:
        m, d = 1-15*t, 1+u-16*t
        assert m > 0 and d > 0
        lows = []
        for i in range(count):
            l, h = F(i, 1024), F(i+1, 1024)
            z = (1-h)/(1+h)
            minus_log = 2*sum(z**(2*k+1)/(2*k+1) for k in range(7))
            lows.append(2*t*2*a/(2*h+a) + d*2*a*l*l/(2+a*l*l)
                        + 6*m*F(".98")*a*l*l*minus_log)
        assert min(lows) > bound
        if u == 1:
            assert d*F(".02") > bound
            assert bound/2 == F(".01115")
        else:
            assert F(1,49) < F(count, 1024)**6
            assert m*F(".05") >= bound
            assert 1-F(1)/(1+F(".02")) > F(".019")
            assert F(".019")*F("2.9")*m > bound
            # exp(2.9) < 20 by exp(.29) < (partial sum + geometric tail).
            x = F("0.29")
            assert (exp_lo(x, 12)+x**13/factorial(13)/(1-x/14))**10 < 20
        c = m+t*(15+64*HMAX)/(1-176*HMAX)
        rows.append({"Q_multiplier": str(t), "Y_multiplier": u, "grid_panels": count,
                     "min_lower_e9_floor": int(min(lows)*10**9),
                     "target": str(bound), "cell_corrected_target_e9_floor": int(bound/c*10**9)})
    return rows


def windows():
    """Analytic exponential entropy profiles, including very rapid decreases."""
    L = arb(2).log()
    def moment(t):
        return (t*L).expm1()/t if not t.is_zero() else L
    checked = 0
    for k in map(F, ["-80", "-17", "-5", "-1", "-.4", "0", ".5", "2", "3", "4", "6"]):
        Q = 4*moment(A(4-k))
        B = (57*moment(A(F("-.4")-k))-2*moment(A(4-k)))/55
        old = (-A(k)*L).exp()
        wL = (57*(-A(".4")*L).exp()-32)/55
        assert Q > 1 and B > 0 and A(k) < 11*(1+Q)
        assert (A(k)*B-1+A(".4")*B+A(".04")*Q+wL*old).contains(0)
        assert A("1.006")*Q < 320*B
        for h in (F(1, 10**6), F(1, 4096), F(1, 2048), HMAX):
            cell = B*(A(k*h)).expm1()/A(h)
            assert cell < A("1.006")-A(".034")*Q-A(".399")*B
            checked += 1
    return checked


def entropy_checks(e, H, Q, U, B, h):
    assert H <= Q and A("1.006")*Q <= 320*B
    assert H < A("9.17")*e+Q/160+e*Q
    if U < A(P):
        return False
    assert U > A(P)
    assert A(".57")-151*e < Q
    Y = -(1-e).log()
    assert A(".325")*H+Y+A(".045")*Q > A(".0223")
    assert A(".4")*H+A(".04")*Q > A(".0200")
    gain = A("1.006")*H-A(".034")*Q-A(".399")*B
    assert gain < (B+A(".042"))*(320*e-A(".375"))
    if B+h*gain > 0:
        assert (1+h*gain/(B+A(".042"))).log() < h*(320*e-A(".375"))
    if Q > A(D):
        assert gain < (B+A(".0175"))*(min(arb(320), A("57.5")*H)-A(".375"))
    return True


def spectra():
    """The many equal small eigenvalues test the two-thirds and half clocks differently."""
    checked = active = 0
    for m in [1, 3, 100, 10**4, 10**16, 10**40, 10**100]:
        for u in map(F, [".00001", ".03879", ".03881", ".05", ".3", ".99"]):
            # m copies with total contribution u at two thirds of a period.
            z = A(u/m).sqrt()
            e = (m*z**3)/(1+m*z**3)
            H = (1+m*z**3).log()-3*e*z.log()
            J = 2*(1+m*(z**3).sqrt()).log()-(1+m*z**3).log()
            for add, scale in product(["0", ".03", "2", "100"], [".00315", ".04", ".25"]):
                Q = J+A(add)
                active += entropy_checks(e, H, Q, A(u), Q*A(scale), A(HMAX))
                checked += 1
    return checked, active


def kernels():
    """Exact positive matrices and probabilities with interval entropy comparisons."""
    pairs = active = signs = 0
    for weights in ([1, 2], [3, 2, 1], [2, 5, 4, 1], [5, 4, 2, 8, 1]):
        n = len(weights)
        cells = list(product(range(n), repeat=2))
        proj = spectral_basis(weights)
        for top in map(F, [".40", ".71", ".86", ".975", ".999"]):
            eig = [F(1)]+[top*F(n-i, n-1) for i in range(1, n)]

            def K(t):
                return [sum(lam**t*row[c] for lam, row in zip(eig, proj))
                        for c in range(n*n)]

            s = 48
            z = sum(q**s for q in eig)
            U = sum(q**32 for q in eig)-1
            J = 2*A(sum(q**24 for q in eig)).log()-A(z).log()
            p = [q**s/z for q in eig]
            e = 1-p[0]
            H = sum(-A(x)*A(x).log() for x in p)
            active += entropy_checks(A(e), H, J, A(U), J/10, A(HMAX))
            pi = [v/z for v in K(s)[::n+1]]
            base = [pi[i]*pi[j] for i, j in cells]
            for g in (2, 4, 6, 8, 12, 14, 20, 24):
                w = [x*y/z for x, y in zip(K(g), K(s-g))]
                assert min(w) > 0 and [sum(w[i*n:(i+1)*n]) for i in range(n)] == pi
                v = sum(abs(x-y) for x, y in zip(w, base))/2
                assert e <= 2*v-v*v
                if s % (2*g) == 0 and 4*g <= s:
                    info = sum(A(x)*A(x/y).log() for x, y in zip(w, base))
                    assert info > A(F(s-2*g, s))*H+A(F(2*g,s))*A(z).log()
                best = F(0)
                for tail in product((-1, 1), repeat=n-1):
                    f = [1, *tail]
                    cov = sum((w[k]-base[k])*f[i]*f[j] for k, (i, j) in enumerate(cells))
                    assert cov >= 0
                    best = max(best, cov)
                    signs += 1
                assert A(e) < arb.pi()*A(best)/2+A(F(g, s))*J
                pairs += 1
    return {"pair_laws": pairs, "failed_two_thirds": active, "signs_mod_global_flip": signs}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true")
    args = parser.parse_args()
    ctx.prec = 320
    count, failed = spectra()
    out = {
        "constants": constants(), "level_cost_bounds": stronger(), "arb_bits": ctx.prec, "matrix_tests": kernels(),
        "entropy_profiles_and_steps": windows(),
        "spectrum_controls": count, "spectrum_controls_above_threshold": failed,
        "scope": "Finite comparisons and arithmetic only. No Wilson probability bound assumed as data."
    }
    print(json.dumps(out, indent=2, sort_keys=True))
    if args.lean:
        import check_wilson_invariant_return as replay
        replay.AUDITS = ("CubeMean",)
        replay.verify_lean(os.environ.copy())


if __name__ == "__main__":
    main()
