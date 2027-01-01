"""Deterministic checks of the local Fisher formula and its comparison laws."""
import json
import mpmath as mp

if not __debug__:
    raise RuntimeError("Run without -O for the checks")


def two_value():
    """The tilted law is supported at 0 and d with probabilities 1-p and p."""
    tests = cones = exact = 0
    for probability in ("0.5", "0.3", "0.05", "0.01", "0.001"):
        p = mp.mpf(probability)
        for d in (30, 110, 730):
            chi = p*(1-p)*d*d
            for rad in ("0.0625", "0.125", "0.25"):
                r = mp.mpf(rad)
                ratio = (1-p+p*mp.exp(r*d))*(1-p+p*mp.exp(-r*d))
                real_bound = (mp.acosh(mp.sqrt(ratio))/r)**2
                assert real_bound + mp.mpf("1e-50") >= chi
                if p == mp.mpf("0.5"):
                    assert abs(chi-real_bound) < mp.mpf("1e-50")
                    exact += 1
                limit = int(mp.ceil(r*d/mp.pi))+1
                zeros = [(mp.log(p/(1-p))+(2*j+1)*mp.pi*1j)/d
                         for j in range(-limit, limit)]
                interior = [z for z in zeros if abs(z) < r]
                h0 = mp.fsum(mp.log(r/abs(z)) for z in interior)
                local = mp.fsum(mp.re(-1/z**2+mp.conj(z)**2/r**4)
                                for z in interior)
                bound = 4*(mp.log(ratio)-h0)/r**2
                assert abs(chi-local) <= bound
                cones += sum(abs(z.imag) > abs(z.real) for z in interior)
                tests += 1
    return {"disk_checks": tests, "cone_zeros_counted_with_repetitions": cones,
            "sharp_real_axis_equalities": exact}


def comparison():
    A = mp.mpf("4.5")

    def rate(q):
        return q-1-mp.log(q)

    rows = []
    for n, denominator in ((128, 12), (512, 24), (2048, 48)):
        eps = mp.mpf(1)/denominator
        b = 4*mp.log(n)
        m = n**3//denominator**2
        d = mp.mpf(n)**4/m
        roots = [mp.findroot(lambda q: rate(q)-eps**2, (1+sign*eps, 1+sign*2*eps))
                 for sign in (-1, 1)]
        assert roots[0] < 1 < roots[1]
        net = [mp.mpf(i)/denominator for i in range(denominator//2,2*denominator+1)
               if abs(i-denominator) >= 5]
        points = roots+net
        probabilities = [mp.exp(d*A*(1+mp.log(q)-mp.log(b))) for q in points]
        probabilities.append(1-mp.fsum(probabilities))
        assert all(p > 0 for p in probabilities)
        actions = [d*A*q/b for q in points]+[12*d]
        assert max(actions) == 12*d
        tilted = [p*mp.exp(-b*t) for p,t in zip(probabilities,actions)]
        total = mp.fsum(tilted)
        mean = mp.fsum(p*b*t for p,t in zip(tilted,actions))/total
        chi = mp.fsum(p*(b*t-mean)**2 for p,t in zip(tilted,actions))/total/d
        assert abs(chi/n-2*A**2) < mp.mpf("0.25")
        radius = mp.pi/(d*A*(roots[1]-roots[0]))
        omitted = mp.fsum((p/tilted[0])*mp.exp(2*radius*b*abs(t-actions[0]))
                           for p,t in zip(tilted[2:],actions[2:]))
        assert omitted < mp.exp(-n)
        assert 0.2 < radius*n/eps < 0.3
        for i in range(65):
            t = mp.mpf("0.5")+mp.mpf(i)/64
            val = mp.log(mp.fsum(p*mp.exp(-b*t*v)
                                 for p,v in zip(probabilities,actions)))/d
            assert abs(val+A*mp.log(b*t)) <= 80*eps**2
        rows.append({"side": n, "copies": m, "relative_epsilon": "1/"+str(denominator),
                     "chi_over_side": mp.nstr(chi/n, 12),
                     "first_two_term_radius_times_side_over_epsilon": mp.nstr(radius*n/eps, 12)})
    return {"real_samples_per_profile": 65, "profiles": rows}


if __name__ == "__main__":
    mp.mp.dps = 80
    print(json.dumps({"two_value": two_value(), "comparison": comparison()},
                     indent=2, sort_keys=True))
