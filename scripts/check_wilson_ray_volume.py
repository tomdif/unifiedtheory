"""Deterministic checks of finite steps in WILSON_RAY_VOLUME.md."""
from fractions import Fraction as F
import json
import math
import numpy as np


def periods():
    count = 0
    for P in range(4, 260, 4):
        for sign in (-1, 1):
            # A column of the tilted lattice and the transverse cycle, in t,x.
            c = np.array([P//2, sign*P//2], dtype=int)
            v = np.array([P, -sign*P], dtype=int)
            assert abs(c[0]*v[1]-v[0]*c[1]) == P*P
            assert (2*c-v == (0, 2*P*sign)).all()
            # For the original axial torus the extra half-translation is present.
            assert (c+v//2 == (P, 0)).all()
            for u in range(-3, 4):
                for w in range(-3, 4):
                    t, x = u*c+w*v
                    assert (x-sign*t) % (2*P) == 0
                    assert t % (P//2) == 0
                    count += 1
    return count


def folded_powers():
    # Exponents of z(P/2), z(P), z(P/3).
    powers = (F(2, 2)+F(3, 4), F(1, 16), F(3, 16))
    assert sum(powers) == 2
    # The total per-site scalar must agree on the three squared cuts.
    assert F(1, 2)*2 == 1
    assert F(1, 2)*(F(1, 2)*1 + F(1, 2)*3) == 1
    assert F(1, 4) + F(3, 4)*F(1, 3) == F(1, 2)
    count = 0
    for ell in range(1, 80):
        for period in (2**18, 2**19+4, 10**8):
            for clock in (period, period//2):
                q = 2*(clock//(1024*ell))
                assert q >= 2 and q*ell <= clock//512
                assert F(clock, q) <= 1024*ell
                assert q*(F(clock, q)-ell) == clock-q*ell
                # Diagonal displacement and its bounded internal offsets.
                assert q*ell+4*ell <= F(period, 64)
                count += 1
    return {"powers": list(map(str, powers)), "padding_cases": count}


def energy_and_gram():
    rng = np.random.default_rng(426194)
    count = 0
    for n in range(4, 15):
        P, D, t, w = 28, 3, 2, 1
        L = P*D
        for _ in range(12):
            E = np.r_[0., rng.uniform(.01, .47, size=n-1)]
            lam = np.exp(-E/D)
            z = float(sum(lam**L))
            p = lam**L/z
            m = rng.integers(0, L, size=n)
            count_x = 6
            F0 = rng.normal(size=(n,n))+1j*rng.normal(size=(n,n))
            Fx = [F0*np.exp(2j*np.pi*(m[:,None]-m[None,:])*x/P)
                  for x in range(count_x)]
            A = Fx[0].conj().T @ ((lam**(t*D))[:, None]*Fx[-1])
            u0 = (2*w+t)*D
            lhs = p @ np.abs(np.diag(A)/lam**u0)**2
            for u in (1, 3, 17, L-2*u0-1):
                rhs = (lam**u @ np.abs(A)**2 @ lam**(L-2*u0-u))/z
                assert 0 <= lhs <= rhs + 1e-8
            for j in range(n):
                V = np.stack([B[:, j] for B in Fx], axis=1)/lam[j]**(w*D)
                B = V.conj().T @ V
                wt = np.exp(-t*(E-E[j]))
                assert np.allclose(np.diag(A)[j]/lam[j]**u0, V[:, 0].conj() @ (wt*V[:, -1]))
                total = (np.abs(V)**2).sum(axis=1)
                translated = (V.T * (-1.)**(m-m[j])).T
                signed = np.trace(V.conj().T @ (wt[:,None]*translated))
                assert np.isclose(signed, ((-1.)**(m-m[j])*wt) @ total)
                for parity in (0, 1):
                    choose = ((m-m[j]) % 2 == parity) & (E-E[j] < .14)
                    a0, at = total[choose].sum(), wt[choose] @ total[choose]
                    assert at**2 <= a0*((wt**2) @ total) + 1e-7
                    C = V[choose].conj().T @ V[choose]
                    assert np.linalg.norm(C) <= np.linalg.norm(B)+1e-7
                    assert np.trace(C).real**2 <= np.linalg.norm(C)**2*int(choose.sum())+1e-7
                    count += 1
            s = 3
            assert np.isclose(p @ np.exp(s*E), sum(np.exp(-(P-s)*E))/z)
            # Last marked time clock in the folding proof, in tick powers.
            C0 = F0
            J = C0 @ np.diag(lam**(L//4-D))
            X = C0.conj().T @ C0
            R = np.trace(X @ X @ np.diag(lam**(L-4*D))).real
            assert sum(np.linalg.svd(J, compute_uv=False)**4) <= R + 1e-8
            folded = abs(np.trace(C0 @ np.diag(lam**(L//2-D))))
            assert folded <= R**.25 * sum(lam**(L/3))**.75 + 1e-8
    return count


def shifts():
    n = 0
    for k in [2, 4, 8, 16, 32, 64, 128]:
        for z in range(17):
            P = 8*k*(3+z)+4*z
            J = P//(8*k)
            assert P//2 - (3*k-2)*J >= P//8
            assert 4*k > 3*k
            D = 1001
            L = P*D
            for h in (L//2-1, L//2, L//2+1):
                for j in (0, 1, L//3, L-2, L-1):
                    src = np.exp(2j*np.pi*h*j/L)
                    sign = 1 if src.real <= 0 else -1
                    assert abs(1-sign*src) >= math.sqrt(2)-1e-9
                    for r in range(-P//4, P//4+1, max(1, P//31)):
                        m = 2*r+(sign < 0)
                        terminal = (j+m) % L
                        phi = np.exp(2j*np.pi*h*terminal/L)
                        assert abs(phi-sign*src) <= 2*math.pi*abs(m)/L+1e-7
                        assert abs(1-phi) >= 1
                        n += 1
    return n


def exponents():
    count = 0
    for delta in (F(0), F(1, 5), F(4, 5)):
        for alpha in (F(1, 2), F(3), F(10)):
            mprime = 3*(1-delta)/alpha - F(1, 100)
            k = 2
            while k*(3*(1-delta)-alpha*mprime)-3 <= 17:
                k *= 2
            assert 3*(k-1)-3*k*delta-alpha*k*mprime > 17
            count += 1
    return count


print(json.dumps({
    "note": "WILSON_RAY_VOLUME.md",
    "scope": "finite arithmetic and matrix checks only",
    "period_lattice_cases": periods(),
    "folding": folded_powers(),
    "column_gram_cases": energy_and_gram(),
    "shift_label_cases": shifts(),
    "volume_exponent_cases": exponents(),
    "mass_gap_proved": False
}, indent=2, sort_keys=True))

