#!/usr/bin/env python3
"""Spectral difference of two positive Dirac flavor assignments."""
from itertools import product
from math import log, pi

import numpy as np
from mpmath import iv
from numpy.polynomial.legendre import leggauss
from scipy.optimize import root

from tensor_dirac_static_shear import gradient


def four_flavors(t):
    base = np.array([1., 2., 4., 8.])
    def moments(x):
        return np.array([sum(x), x@x, x**2 @ np.log(x)])
    def Jacobian(x):
        return np.array([np.ones_like(x), 2*x, x*(1+2*np.log(x))])
    wanted = moments(base)
    sol = root(lambda xyz: moments(np.r_[xyz,8+t])-wanted,
               base[:3]+t*np.array([-4,8,-5]),
               jac=lambda xyz: Jacobian(xyz), tol=1e-12)
    assert sol.success
    moved = np.r_[sol.x,8+t]
    np.testing.assert_allclose(moments(moved),wanted,atol=2e-13,rtol=0)
    return moved, base


def certify_four_flavors():
    # Fix the first two moments by radicals, then bracket the remaining log constraint.
    iv.dps = 30
    base = list(map(iv.mpf, [1, 2, 4, 8]))
    last = iv.mpf("8.035")
    s = sum(base)-last
    s2 = sum(x**2 for x in base)-last**2
    def contrast(first, power):
        remaining = s-first
        split = iv.sqrt(2*(s2-first**2)-remaining**2)
        x = [first, (remaining-split)/2, (remaining+split)/2, last]
        assert all(a > 0 for a in x)
        return sum(z**power*iv.ln(z) for z in x)-sum(z**power*iv.ln(z) for z in base)
    lower, upper = ".8816", ".8817"
    assert contrast(iv.mpf(lower), 2) < 0 < contrast(iv.mpf(upper), 2)
    score = contrast(iv.mpf([lower,upper]), 1)
    assert .024 < score and score < .026


def samples(order):
    # Three disjoint pyramids cover a positive octant of the folded zone.
    u,w = leggauss(order)
    uv = (u+1)/2
    u,v = np.meshgrid(uv,uv,indexing="ij")
    vweight = np.outer(w,w)/4
    radial, wr = leggauss(3*order)
    t = (radial+1)/2
    radii = pi/2*t*t
    weights = wr*(pi/2)*t*radii**2*(2/pi)**3
    for r, weight in zip(radii,weights):
        axis, p, q = np.sin(r)*np.ones_like(u), np.sin(r*u), np.sin(r*v)
        for k in [(axis,p,q),(p,axis,q),(p,q,axis)]:
            yield np.stack(k), weight*vweight


def vacuum_difference(am, frame, mass2, counts, order):
    # m=1 fixes the displayed physical unit. All full-zone energies scale as m⁴.
    # Subtract through second order at mass²=am². The moment sum cancels the
    # subtracted polynomial, and this rational form avoids subtracting large filled seas.
    frame = np.asarray(frame)
    gram = frame.T @ frame
    signs = [(1,1,1)] if np.allclose(gram,np.diag(np.diag(gram))) else [
        (1,j,k) for j,k in product((-1,1),repeat=2)]
    total=0.
    for momenta, weight in samples(order):
        block = np.zeros_like(weight)
        for sign in signs:
            p = momenta*np.array(sign)[:,None,None]
            squared = np.einsum("ijk,il,ljk->jk",p,gram,p)
            base = np.sqrt(squared+am*am)
            for x,c in zip(mass2,counts):
                diff = (x-1)*am*am
                shifted = np.sqrt(squared+x*am*am)
                remainder = diff**3*(shifted+3*base)/(8*base**3*(shifted+base)**3)
                block += c*remainder/len(signs)
        total += np.sum(weight*block)
    return -2*total/am**4


def shear_difference(am, mass2, counts, order):
    total = 0.
    for k,weight in samples(order):
        val = sum(c*gradient(*k, am*np.sqrt(x)) for x,c in zip(mass2,counts))
        total += np.sum(weight*val)
    return total/am**2


if __name__ == "__main__":
    x = 2.**np.arange(5)
    counts = np.array([32,-64,42,-11,1])
    for v in [np.ones(5),x,x*x,x**2*np.log(x)]:
        np.testing.assert_allclose(counts@v, 0., atol=1e-12)
    np.testing.assert_allclose(counts@(x*np.log(x)), 8*log(2))
    shear = counts@(x*np.log(x))/(6*pi*pi)
    skew = np.array([[1.15,.25,-.12],[0.,.88,.08],[.04,0.,1.12]])
    print("am   unit-frame bulk     skew-frame bulk     unit-frame shear")
    for am in (.08,.04,.02,.01,.005):
        values=[vacuum_difference(am,frame,x,counts,19) for frame in [np.eye(3),skew]]
        stiff=shear_difference(am,x,counts,19)
        print(f"{am:.3f} {values[0]:17.9g} {values[1]:17.9g} {stiff:18.10g}")
    assert abs(stiff/shear-1)<.0015
    assert max(abs(v) for v in values)<.005
    np.testing.assert_allclose(values[-1], vacuum_difference(.005,skew,x,counts,27), rtol=1e-5)
    print(f"analytic shear {shear:.10g}, Ricci {-shear/2:.10g}")
    probes = []
    eps = .0005
    for am in (.04,.01,.005):
        costs = [vacuum_difference(am,np.diag([np.exp(sign*eps),1,1])@skew,x,counts,18)
                 for sign in (-1,1)]
        probes.append((costs[1]-costs[0])/(2*eps))
    print("skew-frame first stretch response for am=.04,.01,.005", probes)
    assert abs(probes[-1]) < abs(probes[1]) < abs(probes[0])
    certify_four_flavors()
    moved, base=four_flavors(.035)
    xf=np.r_[moved,base]
    cf=np.r_[np.ones(4),-np.ones(4)]
    expected=cf@(xf*np.log(xf))/(6*pi*pi)
    observed=shear_difference(.008,xf,cf,24)
    print("four displaced mass squares",moved)
    print(f"four-flavor analytic shear {expected:.10g}, lattice {observed:.10g}")
    assert abs(observed/expected-1)<.003
