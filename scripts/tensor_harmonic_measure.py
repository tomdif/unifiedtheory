"""A separated-shear test of the harmonic orbit measure and its rooted-spin sum."""

from itertools import combinations, product

import numpy as np
import sympy as sp
from numpy.polynomial.legendre import leggauss


def analytic_response():
    # Spherical means <nx^4>=1/5 and <nx^2 ny^2>=1/15.
    k,d = sp.symbols('k d',positive=True)
    angular = 2*sp.Rational(1,5)-2*sp.Rational(1,15)
    radial = sp.integrate(k**4*sp.exp(-2*k*d),(k,0,sp.oo))
    value = sp.simplify(-16*angular*radial/(8*sp.pi**2))
    assert value==-2/(5*sp.pi**2*d**5)
    print('Four harmonic gauge directions, separated shear kernel per spatial volume:',value)


def lattice_response(h,lag=1.):
    roots,weights = leggauss(64)
    k = (roots+1)*np.pi/(2*h)
    weights = weights/(2*h)  # includes positive-octant multiplicity / (2 pi)^3
    squared = (2*np.sin(k*h/2)/h)**2
    x,y,z = np.ix_(squared,squared,squared)
    mag = np.sqrt(x+y+z)
    decay = 2*np.arcsinh(h*mag/2)/h
    green = np.exp(-lag*decay)/(2*mag*np.sqrt(1+(h*mag/2)**2))
    return -16*np.einsum('i,j,k,ijk->',weights,weights,weights,(x-y)**2*green**2,optimize=True)


def check_refinement():
    target = -2/(5*np.pi**2)
    previous = None
    for h in (1/4,1/8,1/16,1/32):
        value = lattice_response(h)
        error = abs(value-target)
        if previous is not None:
            assert error<0.38*previous
        previous = error
        print(f'Four-dimensional lattice h={h:.5f}, response {value:.9f}, error {error:.3g}')


def check_rooted_spins():
    vertices = range(4)
    edges = list(combinations(vertices,2))
    weights = dict(zip(edges,(2,3,5,7,11,13)))
    incidence = sp.Matrix([[int(v==i)-int(v==j) for i,j in edges] for v in (1,2,3)])
    L = incidence*sp.diag(*(weights[e] for e in edges))*incidence.T
    e,f = (0,1),(2,3)
    mixed = -weights[e]*weights[f]*(incidence[:,edges.index(e)].T*L.inv()*incidence[:,edges.index(f)])[0]**2
    mass = count = first = second = both = 0
    for targets in product(*(tuple(w for w in vertices if w!=v) for v in (1,2,3))):
        parent = (0,)+targets
        heights = [0]
        for start in (1,2,3):
            path = set()
            v = start
            while v and v not in path:
                path.add(v)
                v = parent[v]
            if v:
                break
            heights.append(len(path))
        if len(heights)!=4:
            continue
        assert all(heights[v]==1+heights[parent[v]] for v in (1,2,3))
        tree = {tuple(sorted((v,parent[v]))) for v in (1,2,3)}
        weight = sp.prod(weights[edge] for edge in tree)
        count += 1
        mass += weight
        first += weight*int(e in tree)
        second += weight*int(f in tree)
        both += weight*int(e in tree and f in tree)
    covariance = sp.Rational(both,mass)-sp.Rational(first*second,mass**2)
    assert count==16 and mass==L.det() and covariance==mixed and mixed<0
    print(f'Rooted local spin states {count}, weighted partition {mass}, mixed edge response {mixed}.')


def check_simplicial_orbit():
    # Subdivide a four-simplex twice. Hold intrinsic edge lengths fixed while
    # moving its two interior coordinate labels independently in four directions.
    base = tuple(range(5))
    positions = np.vstack([np.zeros(4),np.eye(4)])
    cells = [base]
    for _ in range(2):
        old = cells.pop(0)
        v = len(positions)
        positions = np.vstack((positions,positions[list(old)].mean(axis=0)))
        cells.extend(tuple(v if j==i else old[j] for j in range(5)) for i in range(5))
    edges = {tuple(sorted((i,j))) for cell in cells for i,j in combinations(cell,2)}
    length2 = {(i,j):float(np.sum((positions[i]-positions[j])**2)) for i,j in edges}
    length2[5,6] *= 1.001
    gradients = np.vstack([-np.ones(4),np.eye(4)])

    def stiffness(labels):
        full = np.zeros((len(labels),len(labels)))
        angles = {}
        for cell in cells:
            def squared(i,j):
                return 0. if i==j else length2[tuple(sorted((i,j)))]
            ref = cell[0]
            gram = np.array([[(squared(ref,i)+squared(ref,j)-squared(i,j))/2 for j in cell[1:]] for i in cell[1:]])
            J = (labels[list(cell[1:])]-labels[ref]).T
            invJ = np.linalg.inv(J)
            metric = invJ.T@gram@invJ
            deriv = gradients@invJ
            dots = deriv@np.linalg.solve(metric,deriv.T)
            volume = abs(np.linalg.det(J))*np.sqrt(np.linalg.det(metric))/24
            full[np.ix_(cell,cell)] += volume*dots
            for i,j in combinations(range(5),2):
                hinge = tuple(sorted(v for k,v in enumerate(cell) if k not in (i,j)))
                angles[hinge] = angles.get(hinge,0.)+np.arccos(-dots[i,j]/np.sqrt(dots[i,i]*dots[j,j]))
        return full,max(abs(value-2*np.pi) for h,value in angles.items() if max(h)>=5)

    L,deficit = stiffness(positions)
    assert deficit>1e-4
    interior = L[5:,5:]
    harmonic = positions.copy()
    harmonic[5:] = np.linalg.solve(interior,-L[5:,:5]@positions[:5])
    assert np.max(abs((L@harmonic)[5:]))<1e-14
    trial = harmonic.copy()
    trial[5:] += np.array([[0.013,-0.007,0.009,0.004],[-0.008,0.003,0.01,-0.005]])
    moved,_ = stiffness(trial)
    assert np.allclose(moved,L,rtol=0,atol=3e-13)
    change = (moved@trial)[5:]-(L@harmonic)[5:]
    assert np.allclose(change,interior@(trial-harmonic)[5:],rtol=0,atol=3e-15)
    jacobian = np.kron(interior,np.eye(4))
    assert np.isclose(np.linalg.det(jacobian),np.linalg.det(interior)**4,rtol=1e-13,atol=0)
    print(f'Intrinsic 4D orbit: {len(cells)} simplices, nonzero hinge deficit {deficit:.6g}, eight-label Jacobian {np.linalg.det(jacobian):.8g}.')


if __name__=='__main__':
    analytic_response()
    check_refinement()
    check_rooted_spins()
    check_simplicial_orbit()
