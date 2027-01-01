#!/usr/bin/env python3
"""Finite checks of the reflected slab, adaptive chart and four-loop pressure.

Integer tests are exact. Matrix and quadrature checks are diagnostics only.
Neither group proves the Wilson estimates in the research notes.
"""
import argparse
from fractions import Fraction as F
from itertools import product
import json
import os
from pathlib import Path

for key in ("OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[key] = "1"

import numpy as np

OUT = Path(__file__).resolve().parents[1] / "data/wilson_large_volume.json"


def powers():
    # All exponents refer to b, with V factored out. Logs are excluded.
    duration = scale = F(1, 2)
    large = {"pin_cost": duration-1, "mean_cubic": -F(1, 2),
             "shell_error": duration-1, "periodic_grid": duration-2*scale,
             "shift_average": -scale, "exceptional": -3, "endpoint_clip": -scale}
    assert max(large.values()) == -F(1,2)
    thermal = {}
    for g in (F(0), F(1, 11), F(1, 8), F(1, 5), F(1, 4)):
        # m=b^g. The coefficient error is log H_m divided by V/m^3.
        assert max(g-1, -3*g) >= -F(3,4)
        thermal[str(g)] = {"bulk": str(g-1), "free_trace": str(-3*g),
                           "relative": str(4*g-1)}
    return {"large": {k:str(v) for k,v in large.items()}, "thermal": thermal}


def reflected_contraction():
    # A toroidal tensor product with arbitrary positive functions of the
    # eight shared binary vertex variables of each closed cell.
    rng = np.random.default_rng(34652)
    corners = list(product(range(2), repeat=3))
    cases = []
    for dims in ((2,2,2), (3,2,2), (2,2,3), (3,3,2)):
        sites = list(product(*(range(n) for n in dims)))
        index = {x:i for i,x in enumerate(sites)}
        bits = np.arange(1 << len(sites), dtype=np.int64)
        # Products and sums below remain <2^63 even on 18 cells.
        weights = rng.integers(1, 5, size=(len(sites), 256))
        integrand = np.ones(len(bits), dtype=np.int64)
        for base, row in zip(sites, weights):
            lookup = np.zeros_like(bits)
            for h, corner in enumerate(corners):
                dst = tuple((a+c)%n for a,c,n in zip(base,corner,dims))
                lookup += ((bits >> index[dst]) & 1) << h
            integrand *= row[lookup]
        # Reflecting a unit cell to side 2 gives the same oriented input
        # at all eight copies, hence a sum of eighth powers.
        lhs = int(integrand.sum())**8
        rhs = 1
        for row in weights:
            rhs *= int(np.sum(row**8))
        assert lhs < rhs
        assert (3**len(sites)*len(bits))**8 == (256*3**8)**len(sites)
        cases.append({"periods": list(dims), "exact_denominator": str(rhs),
                      "exact_numerator": str(lhs)})
    return cases


def root_rotation():
    # Left D4 rotations on a regular orbit with three multiplicity labels.
    # K is positive and entrywise nonnegative, M commutes with rotations but
    # deliberately need not commute with K. All traces use Python integers.
    elements = list(product(range(4),range(2)))
    def mul(g,h):
        return ((g[0]+(-1)**g[1]*h[0])%4, g[1]^h[1])
    rows = list(product(elements, range(3)))
    actions = [[rows.index((mul(g,h),j)) for h,j in rows] for g in elements]
    rng = np.random.default_rng(399)
    raw = rng.integers(0,5,size=(len(rows), 7)).astype(object)
    seed = raw@raw.T
    k = sum(seed[np.ix_(ix,ix)] for ix in actions)
    cut = np.diag(np.array([1,3,7]*len(elements),dtype=object))
    assert np.any(k@cut != cut@k)
    traces = []
    for t in (2,3,4,6):
        f = cut@np.linalg.matrix_power(k,t)
        values = [int(np.trace(f[:,ix])) for ix in actions]
        assert all(0 < w <= values[0] for w in values)
        assert len(elements)*values[0] >= sum(values)
        traces.append({"time":t, "mass_at_identity":str(F(values[0],sum(values)))})
    return traces


def curl_square(a):
    result = np.zeros_like(a)
    for i in range(3):
        for j in range(i+1,3):
            face = np.roll(a[j],-1,i)-a[j]-np.roll(a[i],-1,j)+a[i]
            result[j] += np.roll(face,1,i)-face
            result[i] -= np.roll(face,1,j)-face
    return result


def doubled_endpoint():
    # Verify exact orientation, multiplicity and localization in the
    # polynomial price comparison. The two cuts are at sites 0 and 7.
    n = 16
    rng = np.random.default_rng(9613)
    a = rng.integers(-5,6,size=(3,n,n,n))
    grad_source = rng.integers(-10,11,size=(n,n,n))
    grad = np.stack([np.roll(grad_source,-1,i)-grad_source for i in range(3)])
    terms = []
    for base in product((0,7),repeat=3):
        lengths = [7 if x == 0 else 9 for x in base]
        copies = []
        for i in range(3):
            axes = []
            for j,L in enumerate(lengths):
                coords = np.arange(2*L)
                back = 2*L-coords-(i == j)
                axes.append((base[j]+np.where(coords<L,coords,back))%n)
            ix = np.ix_(*axes)
            sign = np.where(np.arange(2*lengths[i])<lengths[i],1,-1)
            shape = [1,1,1]
            shape[i] = -1
            copies.append((ix,sign.reshape(shape)))
        def pull(field):
            return np.stack([field[i][ix]*sg for i,(ix,sg) in enumerate(copies)])
        assert not curl_square(pull(grad)).any()
        terms.append((copies,pull(a)))
    field = a.copy()
    result = []
    for degree in range(4):
        combined = np.zeros_like(a)
        for copies, block in terms:
            for i,(ix,sg) in enumerate(copies):
                np.add.at(combined[i],ix,sg*block[i])
        error = combined-8*field
        interior = np.ones((n,n,n),dtype=bool)
        for coord in np.indices((n,n,n)):
            distance = np.minimum(np.minimum(coord,n-coord),abs(coord-7))
            interior &= distance > degree
        assert interior.any() and not error[:,interior].any()
        if degree == 0:
            assert not error.any()
        result.append({"degree":degree, "interior_sites":int(interior.sum()),
                       "changed_entries":int(np.count_nonzero(error))})
        field = curl_square(field)
        terms = [(c,curl_square(y)) for c,y in terms]
    return result


def adaptive_cells():
    # Open 4D grid. Edges between final cells remain in the Laplacian.
    shape = (6,6,4,4)
    sites = np.indices(shape).reshape(4,-1).T
    n = len(sites)
    lap = np.zeros((n,n))
    for i,x in enumerate(sites):
        for d,size in enumerate(shape):
            if x[d]+1 == size:
                continue
            y = x.copy()
            y[d] += 1
            j = np.ravel_multi_index(y,shape)
            lap[i,i] += 1
            lap[j,j] += 1
            lap[i,j] -= 1
            lap[j,i] -= 1
    weight = np.full(n, 1.e-4)
    weight[np.all(sites < 2, axis=1)] = .011
    eps = .05
    pending, cells = [np.arange(n)], []
    while pending:
        idx = pending.pop()
        if weight[idx].sum() <= eps:
            cells.append(idx)
            continue
        pts = sites[idx]
        mid = (pts.max(axis=0)+pts.min(axis=0))//2
        codes = (pts>mid)@np.array([1,2,4,8])
        assert len(np.unique(codes)) > 1
        pending.extend(idx[codes == code] for code in np.unique(codes))
    pins = [idx[0] for idx in cells]
    free = np.setdiff1d(np.arange(n),pins)
    block = lap[np.ix_(free,free)]
    s = np.sqrt(weight[free])
    inv = np.linalg.inv(block)
    ratio = np.linalg.eigvalsh(s[:,None]*inv*s[None,:])[-1]
    resistance = 0.
    for idx in cells:
        assert weight[idx].sum() <= eps
        if len(idx) == 1:
            continue
        local = lap[np.ix_(idx,idx)].copy()
        local -= np.diag(local.sum(axis=1))
        resistance = max(resistance,np.max(np.diag(np.linalg.inv(local[1:,1:]))))
    assert ratio <= eps*resistance and max(np.diag(inv)) <= resistance+1e-10
    return dict(pins=len(pins), sites=n, weighted_ratio=ratio,
                local_resistance=resistance, bound=eps*resistance)


def anisotropic():
    """Check power balances and restricted covariance symbols in the correction."""
    powers = {}
    for g in (F(1, 20), F(1, 6), F(1, 5), F(1, 4)):
        n = (1-g)/3
        aspect = (n-g)/2
        w = 3*n+g
        assert w == 1 and n >= g
        assert n+aspect-F(1,2) == -g
        assert w/2+3*aspect-1 == -2*g
        assert g-4*n <= -3*n == g-1
        assert (6*g < 1) == (g < F(1,6))
        powers[str(g)] = dict(spatial=str(n), chart=str(-g),
                              tail_ratio=str(-2*g), first_correction_error=str(6*g-1))
    # The spectral norm of the free i-component restricted to one i-line
    # is maximal at zero line frequency. Use both spacelike and time lines.
    worst, modes = 0., 0
    for n,m in ((6,4),(14,4),(24,6),(32,4)):
        def symbol(k):
            return 4*np.sin(np.arange(k)*np.pi/k)**2
        for length,other in ((m,n),(n,m)):
            p = symbol(n)
            perp = p[:,None,None]+p[None,:,None]+symbol(other)[None,None,:]
            perp = perp.ravel()[1:]
            vmax = np.sum(1/perp)/(len(perp)+1)
            for z in symbol(length):
                eigen = np.sum(perp/(perp+z)**2)/(len(perp)+1)
                assert 0 < eigen <= vmax+1e-13
                worst = max(worst, float(eigen))
                modes += 1
    return dict(powers=powers, line_modes=modes, maximum_line_variance=worst)


def thermal_limit(nodes):
    # Three-dimensional continuum momentum quadrature of the lattice symbol.
    # This probes the large-time coefficient after the infinite-space limit.
    x,w = np.polynomial.legendre.leggauss(nodes)
    # p = pi u^2 resolves the narrow thermal peak at low momentum.
    u = (x+1)/2
    p = np.pi*u**2
    w *= u
    sym = 4*np.sin(p/2)**2
    omega = 2*np.arcsinh(.5*np.sqrt(sym[:,None,None]+sym[None,:,None]+sym[None,None,:]))
    weights = w[:,None,None]*w[None,:,None]*w[None,None,:]
    ideal = np.pi**2/15
    values = {str(m): float(-6*m**3*np.sum(weights*np.log(-np.expm1(-m*omega))))
              for m in (4,8,16,32,64)}
    errors = [abs(y-ideal) for y in values.values()]
    assert all(y<x for x,y in zip(errors, errors[1:])) and errors[-1] < .0009
    first = 8*np.pi**4/315
    corrected = {m: int(m)**2*(value-ideal) for m,value in values.items()}
    residuals = [abs(y-first) for y in corrected.values()]
    assert all(y<x for x,y in zip(residuals, residuals[1:])) and residuals[-1] < .004
    return dict(free_coefficient=ideal, quadrature=values,
                correction=first, correction_estimates=corrected)


def run():
    coarse, fine = thermal_limit(72), thermal_limit(96)
    drift = max(abs(fine['quadrature'][k]-v) for k,v in coarse['quadrature'].items())
    assert drift < 2e-9
    return dict(powers=powers(), reflected=reflected_contraction(), root=root_rotation(),
                doubled=doubled_endpoint(), weighted=adaptive_cells(), anisotropic=anisotropic(),
                free=dict(nodes72=coarse,nodes96=fine,maximum_change=drift))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with checks enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    report = json.dumps(run(), indent=2, allow_nan=False)+"\n"
    if parser.parse_args().write:
        OUT.write_text(report)
    print(report,end="")
