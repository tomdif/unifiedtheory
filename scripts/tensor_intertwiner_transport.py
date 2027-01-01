"""Reconstruct intrinsic Lorentz transports and curvature from shared spin areas."""

import numpy as np
from scipy import linalg
from scipy.optimize import brentq

from tensor_corner_regge import FLAT, POINTS, SIMPLICES
from tensor_intertwiner_gluing import AreaStar, SIMPLEX_EDGES


MINKOWSKI = np.diag([-1.,1.,1.,1.])


def simplex_frame(simplex, lengths):
    """Coordinates of the five vertices in one oriented, time-oriented chart."""
    dist = np.zeros((5,5))
    for (i,j),value in zip(SIMPLEX_EDGES,lengths):
        dist[i,j] = dist[j,i] = value
    radius = dist[0,1:]
    gram = (radius[:,None]+radius[None,:]-dist[1:,1:])/2
    coordinates = POINTS[list(simplex)]
    inverse = np.linalg.inv(coordinates[1:]-coordinates[0])
    metric = inverse@gram@inverse.T
    spectrum,basis = np.linalg.eigh(metric)
    assert spectrum[0]<0<spectrum[1]
    frame = np.sqrt(abs(spectrum))[:,None]*basis.T
    future = np.linalg.eigh(FLAT)[1][:,0]
    assert future@metric@future<0
    if (frame@future)[0]<0:
        frame[0] *= -1
    if np.linalg.det(frame)<0:
        frame[-1] *= -1
    np.testing.assert_allclose(frame.T@MINKOWSKI@frame,metric,atol=2e-14)
    return dict(zip(simplex,coordinates@frame.T))


def tetra_frame(points, tetra):
    edges = np.stack([points[v]-points[tetra[0]] for v in tetra[1:]],axis=1)
    normal = linalg.null_space(edges.T@MINKOWSKI)[:,0]
    normal *= np.sign(normal[0])/np.sqrt(-normal@MINKOWSKI@normal)
    return np.column_stack([normal,edges])


def hinge_normal_transport(star, frames, tri):
    """Holonomy and oriented orthonormal directions in the hinge normal plane."""
    owners = [i for i,s in enumerate(SIMPLICES) if set(tri)<=set(s)]
    links = [(tet,left,right) for tet,left,right in star.shared if set(tri)<=set(tet)]
    first = current = min(owners)
    loop = np.eye(4)
    rays = []
    while links:
        position = next(i for i,(_,l,r) in enumerate(links) if current in (l,r))
        tetra,left,right = links.pop(position)
        rays.append(next(v for v in tetra if v not in tri))
        other = right if current==left else left
        a,b = tetra_frame(frames[current],tetra),tetra_frame(frames[other],tetra)
        transition = b@np.linalg.inv(a)
        np.testing.assert_allclose(transition.T@MINKOWSKI@transition,MINKOWSKI,atol=5e-12)
        assert np.linalg.det(transition)>0 and transition[0,0]>0
        loop = transition@loop
        current = other
    assert current==first
    plane = np.stack([frames[first][v]-frames[first][tri[0]] for v in tri[1:]],axis=1)
    np.testing.assert_allclose(loop@plane,plane,atol=2e-12)
    p = frames[first]
    outgoing,incoming = (p[v]-p[tri[0]] for v in (rays[0],rays[-1]))
    winding = np.sign(np.linalg.det(np.column_stack([plane,incoming,outgoing])))
    time = np.array([1.,0,0,0])
    time -= plane@np.linalg.solve(plane.T@MINKOWSKI@plane,plane.T@MINKOWSKI@time)
    time /= np.sqrt(-time@MINKOWSKI@time)
    space = linalg.null_space(np.column_stack([plane,time]).T@MINKOWSKI)[:,0]
    space *= np.sign(np.linalg.det(np.column_stack([plane,time,space])))/np.sqrt(space@MINKOWSKI@space)
    return loop, first, time, winding*space


def transport(star, frames, tri):
    loop, first, time, space = hinge_normal_transport(star, frames, tri)
    return loop, first, np.arcsinh(space@MINKOWSKI@loop@time)


def main():
    star = AreaStar()
    one = np.ones(6)
    root = brentq(lambda a: sum(star.evaluate(a*one)[1]),.7493,.75)
    _,deficits,decoded = star.evaluate(root*one)
    frames = [simplex_frame(s,x) for s,x in zip(SIMPLICES,decoded)]
    rng = np.random.default_rng(52)
    local_gauges = []
    for _ in frames:
        generator = rng.normal(size=(4,4))
        local_gauges.append(linalg.expm(.16*MINKOWSKI@(generator-generator.T)))
    moved = [{v:g@p for v,p in chart.items()} for g,chart in zip(local_gauges,frames)]
    reconstructed = []
    for index in range(6):
        hinge = (0,1,index+2)
        loop,owner,signed = transport(star,frames,hinge)
        transformed,_,signed_moved = transport(star,moved,hinge)
        g = local_gauges[owner]
        np.testing.assert_allclose(transformed,g@loop@np.linalg.inv(g),atol=1e-11)
        rapidity = np.arccosh((np.trace(loop)-2)/2)
        np.testing.assert_allclose(rapidity,abs(deficits[index]),atol=4e-11)
        np.testing.assert_allclose(signed,signed_moved,atol=2e-12)
        reconstructed.append(signed)
    # Section 18 uses the inverse holonomy for the phase of an oriented hinge.
    np.testing.assert_allclose(-np.array(reconstructed),deficits,atol=3e-12)
    print('  Six signed deficits from products of face transports:',np.round(-np.array(reconstructed),8))
    print('  Independent proper Lorentz chart changes preserve all six holonomy classes.')


if __name__ == '__main__':
    main()
