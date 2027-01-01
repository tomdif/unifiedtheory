"""Finite rational checks of the collective-gradient proof."""
from fractions import Fraction as F
from math import prod
import json

import sympy as sp

if not __debug__:
    raise RuntimeError("Run without -O for the checks")


def check_bochner():
    """Weighted divergence on S^3 for nonparallel quaternion frame fields."""
    q = sp.symbols("w x y z")
    w, x, y, z = q
    # E_i(q)=i q, j q, k q. Right invariant, [E_i,E_j]=-2 eps_ijk E_k.
    frame = sp.Matrix([[-x, w, -z, y], [-y, z, w, -x], [-z, -y, x, w]])

    def diff(f):
        return frame * sp.Matrix([f.diff(c) for c in q])

    def integrate(f):
        total = sp.S.Zero
        for powers, a in sp.Poly(f, *q).terms():
            if any(p % 2 for p in powers):
                continue
            num = prod(prod(range(1, p, 2)) for p in powers)
            den = prod(range(4, 4+sum(powers), 2))
            total += a * num / den
        return total

    A = sp.Matrix([[4, 1, -1], [1, 3, 1], [-1, 1, 2]])
    assert A.is_positive_definite
    values = []
    for f in (x-2*y+z, w+2*x, w-y+3*z):
        v = A * diff(f)
        dv = sp.Matrix(3, 3, lambda j, i:
            diff(v[j])[i] - sum(sp.LeviCivita(i, k, j)*v[k] for k in range(3)))
        # J=(2+w)^2 and Hess w = -w g.
        u = 2+w
        directional = v.dot(diff(w))
        lhs = integrate((u*dv.trace()+2*directional)**2)
        rhs = integrate(u**2*((dv*dv).trace()+2*v.dot(v)) +
                        2*u*w*v.dot(v)+2*directional**2)
        assert lhs == rhs and lhs > 0
        assert integrate(u**2*((dv.T*dv).trace()-(dv*dv).trace())) > 0
        values.append(str(lhs))
    return {"exact_divergence_squares": values, "weight": "(2+x_0)^2"}


def check_blocks():
    # Split the identity into dyadic blocks with uneven ranks and tiny values.
    tests = 0
    for length in (1, 3, 9, 37, 95):
        for s in (1, 3, 9):
            ranks = [((j+1)**2+2*s) % 9+1 for j in range(length)]
            masses = [F(3, 4*2**j) for j in range(length)]
            m2 = sum(k*t*t for k, t in zip(ranks, masses))
            assert sum(F(k,4**j) for j,k in enumerate(ranks)) <= 4*m2
            weighted = sum(F(k+s+j,4**j) for j,k in enumerate(ranks))
            assert weighted <= 4*m2+F(4,3)*s+F(4,9)
            for j, k in enumerate(ranks):
                radius2 = 2048*(k+s+j)
                assert F(radius2, 256)-k >= 8*(s+j)
                # exp(-k) <= 2^-k bounds both Gaussian factors after squaring.
                assert F(8,7)**k <= 2**(2*k)
            tests += 1
    return {"profiles": tests, "max_dyadic_depth": 95, "radius_factor": 2048}


def check_time():
    cases = 0
    for p in (F(1,3), F(2,3), F(127,128), 1-F(1,10**9)):
        for ticks in (1, 3, 17, 64):
            loss = sum(p**(2*j)*(1-p*p) for j in range(ticks))
            total = sum(p**(2*(j+1)) for j in range(ticks))
            assert loss == 1-p**(2*ticks)
            assert total*(1-p*p) == p*p*loss
            cases += 1
    return {"eigenstate_cancellations": cases}


if __name__ == "__main__":
    print(json.dumps({"sphere": check_bochner(), "blocks": check_blocks(),
                      "multi_time": check_time()}, sort_keys=True, indent=2))
