"""Chiral Fock matrix elements of the flat axial constraints and their improvement."""
from collections import defaultdict
from itertools import product
from math import sqrt

import numpy as np


def mode_terms(kind, n, eigen, ell, b, gain, cutoff, offset):
    terms = []
    for channel, lam in enumerate(eigen):
        for hand in (1,-1):
            k = hand*n
            stress = np.sign(lam) if kind=="H" else hand
            linear = (hand*ell[channel]*sqrt(abs(lam)) if kind=="H"
                      else b[channel]/sqrt(abs(lam)))
            mode = lambda r: (channel,hand,r)
            if k:
                terms.append((-1j*n*linear*sqrt(abs(k))/(gain*sqrt(2)),
                              [(mode(abs(k)),k<0)]))
            for r in range(1,cutoff-abs(k)+1):
                lo,hi = mode(r),mode(r+abs(k))
                # Actions are in application order, annihilation then creation.
                ops = [(hi,False),(lo,True)] if k>=0 else [(lo,False),(hi,True)]
                terms.append((stress*sqrt(r*(r+abs(k))),ops))
            for r in range(1,abs(k)):
                terms.append((stress*sqrt(r*(abs(k)-r))/2,
                              [(mode(r),k<0),(mode(abs(k)-r),k<0)]))
    if not n and kind=="H":
        terms.append((offset,[]))
    return terms


def apply(terms, vector):
    result = defaultdict(complex)
    for coeff, ops in terms:
        if coeff==0:
            continue
        for key, value in vector.items():
            state = list(key)
            amplitude = coeff*value
            for mode, create in ops:
                count = state.count(mode)
                if create:
                    state.append(mode)
                    amplitude *= sqrt(count+1)
                elif count:
                    state.remove(mode)
                    amplitude *= sqrt(count)
                else:
                    break
            else:
                result[tuple(sorted(state))] += amplitude
    return {key:val for key,val in result.items() if abs(val)>1e-12}


def test_algebra(d, gain, channels, offset):
    # Diagonal trace, two diagonal shears including the axial one, three off-diagonals.
    trace_gain = -1/(3*d-1)
    eigen = [trace_gain]+[1.]*(channels-1)
    ell = [(1-3*d)/sqrt(3),sqrt(2/3)]+[0.]*(channels-2)
    b = np.array(ell)*eigen
    np.testing.assert_allclose(np.dot(ell,b),1-d,atol=1e-14)
    restored = abs(1-d)>1e-12
    vacuum = {():1}
    probes = [vacuum, {((0,1,1),):.6, ((channels-1,-1,2),):.8},
              {((1,1,1),(2,-1,2)):1}]
    labels = set(range(-5,6))
    generators = {(kind,n):mode_terms(kind,n,eigen,ell,b,gain,8,offset)
                  for kind,n in product(("H","D"),labels)}
    largest = 0.
    vacuum_defect = None
    for a,c in (("H","H"),("D","D"),("D","H")):
        out = "H" if a!=c else "D"
        for n,m in ((3,-3),(2,-1),(-1,2),(1,2),(-2,-1)):
            for probe in probes:
                left = apply(generators[a,n], apply(generators[c,m],probe))
                right = apply(generators[c,m], apply(generators[a,n],probe))
                expected = apply(generators[out,n+m],probe)
                extra = 0.
                if a!=c and n==-m:
                    extra = (channels-2)*(n**3-n)/6 + n**3*(1-d)/gain**2-2*n*offset
                if n==3 and n==-m and a!=c and probe==vacuum:
                    vacuum_defect = (left.get((),0)-right.get((),0)
                                     -(n-m)*expected.get((),0)).real
                for key in set(left)|set(right)|set(expected)|set(probe):
                    diff = (left.get(key,0)-right.get(key,0)
                            -(n-m)*expected.get(key,0)-extra*probe.get(key,0))
                    largest = max(largest,abs(diff))
                if restored:
                    assert abs(extra)<1e-12
    assert largest<2e-12
    print(f"d={d:.6g}, channels={channels}: n=3 vacuum defect {vacuum_defect:.8g}, "
          f"largest unexplained Fock matrix element {largest:.2g}")


def check_tuned_bond(gain):
    from tensor_native_crossed_exchange import build_native_levels

    exchange, reference, modes = build_native_levels()
    identity = np.eye(16)
    internal_bond = identity.reshape([2]*8).swapaxes(0, 1).reshape(16, 16)/2 - identity/4
    for signature in (2, 4):
        d = 1 + gain**2*signature/6
        internal_strength = 2 - 1/d
        changed = exchange + (internal_strength-1)*internal_bond
        scaled = (changed-np.vdot(reference,changed@reference)*identity)/(internal_strength+1)
        np.testing.assert_allclose(scaled@reference, 0, atol=2e-14)
        np.testing.assert_allclose(scaled@modes, modes*np.array([-1/(3*d-1)]+[1]*5), atol=2e-14)
    print("Tuned bond reproduces the required oscillator gaps on the native 16-state cell")


if __name__=="__main__":
    gain = .7
    check_tuned_bond(gain)
    for channels in (4,6):
        nu = channels-2
        test_algebra(1.,gain,channels,0.)
        test_algebra(1+gain**2*nu/6,gain,channels,-nu/12)
