"""Gaussian displacement profiles and one signed exchange mode on all six metric tangents."""

from itertools import product

import numpy as np
from numpy.polynomial.hermite import hermgauss


def measured_inertia(q, change, lock_ratio):
    volume = np.sqrt(np.linalg.det(q))
    radius = np.sqrt(volume)
    endomorphism = np.linalg.solve(q,change)
    volume_rate = .5*volume*np.trace(endomorphism)
    radius_rate = volume_rate/(2*radius)
    profile = q/volume**(2/3)
    dprofile = change/volume**(2/3)-(2/3)*(volume_rate/volume)*profile
    vals, vecs = np.linalg.eigh(profile)
    roots, weights = hermgauss(4)
    idx = np.array(list(product(range(4),repeat=3))).T
    positions = vecs@(roots[idx]/np.sqrt(vals)[:,None])
    mass = weights[idx].prod(axis=0)/np.pi**1.5
    scores = -.5*np.sum(positions*(dprofile@positions),axis=0)
    gaussian = mass@((radius_rate+radius*scores)**2)
    trace_exchange = -2*lock_ratio*radius_rate**2
    return 2*gaussian+trace_exchange


def all_velocities():
    rng = np.random.default_rng(9342)
    basis = np.eye(3)
    directions = [np.outer(v,v) for v in basis]
    directions += [(np.outer(v,w)+np.outer(w,v))/np.sqrt(2)
                   for i,v in enumerate(basis) for w in basis[i+1:]]
    errors = []
    for _ in range(9):
        mat = rng.normal(size=(3,3))
        q = mat@mat.T+np.eye(3)*.7
        volume = np.sqrt(np.linalg.det(q))
        vec = rng.normal(size=3)
        rank_one = np.outer(vec,vec)
        zero, one = (measured_inertia(q,rank_one,ratio) for ratio in (0,1))
        ratio = zero/(zero-one)
        np.testing.assert_allclose(ratio,7/3,atol=2e-12)
        for i,a in enumerate(directions):
            for b in directions[i:]:
                measured = (measured_inertia(q,a+b,ratio)-measured_inertia(q,a-b,ratio))/4
                h,k = np.linalg.solve(q,a),np.linalg.solve(q,b)
                expected = volume*(np.trace(h@k)-np.trace(h)*np.trace(k))/4
                errors.append(abs(measured-expected))
    assert max(errors)<2e-12
    print(f"All 21 inertia entries on nine metrics: maximum discrepancy {max(errors):.3g}; "
          f"rank-one clock calibration {ratio:.9f}")


def passive_shear():
    # Pull back the spatial Euclidean metric by Y=y+s(x), holding X=x and Z=z fixed.
    cost = []
    for slope, bend in ((0.,1.2),(.7,-.3),(-2.4,.85)):
        q = np.array([[1+slope**2,slope,0],[slope,1,0],[0,0,1]])
        dq = np.array([[2*slope*bend,bend,0],[bend,0,0],[0,0,0]])
        full = np.linalg.inv(q)[0,0]*measured_inertia(q,dq,7/3)
        np.testing.assert_allclose(full,bend**2/2,atol=2e-14)
        cost.append(full)
    print("Ordinary directional gradient costs on intrinsically flat shear charts:",cost)


if __name__=="__main__":
    all_velocities()
    passive_shear()
