"""Independent shared-bit and hinge curvature measurements on Euclidean tetrahedra."""

from itertools import combinations

import numpy as np
from scipy.special import ndtri
from scipy.integrate import quad
from scipy.stats import qmc


EDGES = list(combinations(range(4), 2))


def directions(count):
    index = np.arange(count) + .5
    z = 1-2*index/count
    angle = np.pi*(3-np.sqrt(5))*index
    radius = np.sqrt(1-z*z)
    return np.column_stack((radius*np.cos(angle), radius*np.sin(angle), z))


def tetrahedron_from_edges(lengths):
    squared = np.zeros((4,4))
    for pair, length in zip(EDGES, lengths):
        i,j = pair
        squared[i,j] = squared[j,i] = length**2
    gram = (squared[0,1:,None]+squared[None,0,1:]-squared[1:,1:])/2
    return np.vstack((np.zeros(3), np.linalg.cholesky(gram)))


def hinge_angles(vertices):
    angles = []
    for i,j in EDGES:
        k,l = (a for a in range(4) if a not in (i,j))
        axis = vertices[j]-vertices[i]
        axis /= np.linalg.norm(axis)
        p, q = vertices[k]-vertices[i], vertices[l]-vertices[i]
        p -= (p@axis)*axis
        q -= (q@axis)*axis
        angles.append(np.arctan2(np.linalg.norm(np.cross(p,q)),p@q))
    return np.array(angles)


def spectral_meter(vertices, weights, rays):
    edges = np.array([vertices[j]-vertices[i] for i,j in EDGES])
    a,b,c = edges.T
    length2 = np.sum(edges**2,axis=1)
    strain_components = np.linalg.solve(np.column_stack(
        (a*a,b*b,c*c,2*a*b,2*a*c,2*b*c)), weights*length2)
    u,v,w,xy,xz,yz = strain_components
    strain = np.array([[u,xy,xz],[xy,v,yz],[xz,yz,w]])
    projections = rays@vertices.T
    # Differentiate the Gaussian direction distribution under affine
    # strain. Only the spectral range is required, also at ties.
    width = np.ptp(projections,axis=1)
    quadrupole = 4*np.einsum("ij,ij->i",rays,rays@strain)-np.trace(strain)
    return 2*np.mean(width*quadrupole)


def check_closed_surface():
    # A nonregular 4-simplex boundary: five Euclidean tetrahedra, ten hinges.
    points = np.vstack((np.zeros(4),np.array([[1.1,.0,.0,.0],[.12,.93,.0,.0],
                                             [.19,.24,1.17,.0],[.11,-.18,.3,1.04]])))
    hinges = list(combinations(range(5),2))
    length = np.array([np.linalg.norm(points[i]-points[j]) for i,j in hinges])
    lapse = np.array([.7,-.3,1.8,-.6,1.15,.37,.8,1.4,-.2,1.])
    totals = []
    for count in (4096,65536):
        rays = directions(count)
        deficits = np.full(len(hinges),2*np.pi)
        valence = np.zeros(len(hinges))
        derivative = width = 0.
        for ids in combinations(range(5),4):
            indices = [hinges.index((ids[i],ids[j])) for i,j in EDGES]
            tetra = tetrahedron_from_edges(length[indices])
            deficits[indices] -= hinge_angles(tetra)
            valence[indices] += 1
            derivative += spectral_meter(tetra,lapse[indices],rays)
            width += spectral_meter(tetra,np.ones(6),rays)
        baseline = (valence/2-1)*length
        observed = 2*np.pi*np.array([width-sum(baseline),derivative-lapse@baseline])
        target = np.array([length@deficits,(lapse*length)@deficits])
        totals.append(np.max(abs(observed-target)))
    assert totals[-1] < .001 and totals[-1] < totals[0]
    print(f"closed weighted hinges: selector {observed[1]:.7f} vs deficit {target[1]:.7f}; "
          f"unweighted {observed[0]:.7f} vs {target[0]:.7f}")


def check_variable_sign():
    rays = directions(90000)
    for excess in (-.4,0.,.35):
        valence = 5
        angle = (2*np.pi-excess)/valence
        tetra = np.array([[0.,0.,-.7],[0.,0.,.7],[.9,0.,.13],
                          [1.1*np.cos(angle),1.1*np.sin(angle),-.08]])
        central_only = np.array([1.,0.,0.,0.,0.,0.])
        work = valence*spectral_meter(tetra,central_only,rays)-(valence/2-1)*1.4
        observed = 2*np.pi*work
        assert abs(observed-1.4*excess) < .0015
        print(f"central hinge with deficit {excess:+.2f}: selector {observed:+.7f}, "
              f"geometric {1.4*excess:+.7f}")


def check_four_dimensional_slices():
    points = np.array([[0.,0.,0.,0.],[1.1,0.,0.,0.],[.24,.9,0.,0.],
                       [-.12,.17,1.3,0.],[.18,.37,-.21,.97]])
    target = 0.
    for i,j,k in combinations(range(5),3):
        tangents = np.column_stack((points[j]-points[i],points[k]-points[i]))
        area = np.sqrt(np.linalg.det(tangents.T@tangents))/2
        perpendicular = np.eye(4)-tangents@np.linalg.solve(tangents.T@tangents,tangents.T)
        u,v = [perpendicular@(point-points[i]) for m,point in enumerate(points) if m not in (i,j,k)]
        interior = np.arccos(np.clip((u@v)/(np.linalg.norm(u)*np.linalg.norm(v)),-1,1))
        target += area*(np.pi-interior)/(2*np.pi)

    # Integrating slice widths in the offset direction is polygonal area
    # after projection onto a random oriented two-plane.
    sample = ndtri(qmc.Sobol(8,scramble=True,seed=896).random_base2(17))
    n = sample[:,:4].copy()
    n /= np.linalg.norm(n,axis=1)[:,None]
    m = sample[:,4:].copy()
    m -= np.sum(m*n,axis=1)[:,None]*n
    m /= np.linalg.norm(m,axis=1)[:,None]
    x,y = n@points.T,m@points.T
    twice_area = np.zeros(len(n))
    for i,j in combinations(range(5),2):
        side = [(x[:,j]-x[:,i])*(y[:,k]-y[:,i])-(y[:,j]-y[:,i])*(x[:,k]-x[:,i])
                for k in range(5) if k not in (i,j)]
        orientation = np.all(np.array(side)>0,axis=0).astype(float)-np.all(np.array(side)<0,axis=0)
        twice_area += (x[:,i]*y[:,j]-y[:,i]*x[:,j])*orientation
    observed = 1.5*twice_area.mean()
    assert abs(observed/target-1) < .001
    print(f"4-simplex integrated slice prices: {observed:.7f}, triangle angles {target:.7f}")


def check_lorentzian_hinge():
    # Ground energy of two real oscillators and one spin at a fixed test rapidity.
    # Evaluate the rationalized spectral difference to avoid cancellation at large |xi|.
    bias, gap = .37,.83
    def energy(x):
        return 2*x/(np.hypot(x+bias,gap)+np.hypot(x-bias,gap))
    def unit_time(rapidity):
        return np.array([np.cosh(rapidity),np.sinh(rapidity)])
    def reading(xi,vector):
        return energy(-np.sinh(xi)*vector[0]+np.cosh(xi)*vector[1])
    probes = [(-.23,1.31), (1.77,-.84), (-2.4,.36), (.8,0.)]
    worst = 0.
    for start,boost in probes:
        u = unit_time(start)
        holonomy = np.array([[np.cosh(boost),np.sinh(boost)],[np.sinh(boost),np.cosh(boost)]])
        v = holonomy@u
        for cutoff in (5.,12.):
            measured = .5*quad(lambda xi: reading(xi,v)-reading(xi,u),
                               -cutoff,cutoff,epsabs=2e-13)[0]
        worst = max(worst,abs(measured-boost))
    assert worst < 3e-8
    print(f"oriented Lorentzian normal-plane boost, four gapped ground-energy checks: "
          f"maximum cutoff error {worst:.2g}")


if __name__ == "__main__":
    check_closed_surface()
    check_variable_sign()
    check_four_dimensional_slices()
    check_lorentzian_hinge()
