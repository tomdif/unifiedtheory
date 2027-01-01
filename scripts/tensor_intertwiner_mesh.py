"""Linearized shape compatibility of the periodic four-dimensional simplex mesh."""

from collections import defaultdict
from functools import lru_cache
from itertools import combinations, permutations

import numpy as np
import sympy as sp
from scipy import linalg

from tensor_intertwiner_gluing import PAIRS, SIMPLEX_EDGES, SIMPLEX_FACES, bend_angle, face_geometry


def cells():
    axes = np.eye(4,dtype=int)
    groups = defaultdict(list)
    for order in permutations(range(4)):
        simplex = np.vstack([np.zeros(4,dtype=int), np.cumsum(axes[list(order)],axis=0)])
        for facet in combinations(range(5),4):
            points = simplex-simplex[facet[0]]
            label = tuple(tuple(points[i]) for i in facet)
            groups[label].append((order,facet,points))
    assert len(groups)==60 and all(len(star)==2 for star in groups.values())
    return groups


def metric_numerator():
    direction = np.array([1,2,3,4])
    frame = np.array([[100,3,0,1],[0,100,-2,0],[0,0,100,1],[0,0,0,100]])
    return frame.T @ (3000*np.eye(4,dtype=int)-101*np.outer(direction,direction)) @ frame


def test_metric():
    return metric_numerator()/30_000_000


def operators():
    metric = test_metric()
    triangles = {}
    edges = {}
    cache = {}
    bending, length_rows = [], {}
    for row, star in enumerate(cells().values()):
        for side, (order, facet, points) in enumerate(star):
            if order not in cache:
                legs = np.array([points[j]-points[i] for i,j in SIMPLEX_EDGES])
                lengths = np.einsum('ni,ij,nj->n',legs,metric,legs)
                areas,jac = face_geometry(lengths)
                assert np.linalg.cond(jac)<1e5
                cache[order] = lengths, np.linalg.inv(jac)
            lengths, inverse = cache[order]
            indices = [SIMPLEX_EDGES.index(pair) for pair in combinations(facet,2)]
            six = lengths[indices]
            # Differentiate a Cholesky Gram analytically using its three-vector
            # form instead of subtracting close arccos values at narrow facets.
            gradient = np.stack([bending_gradient(six,p) for p in range(3)])
            rates = (-1)**side * gradient @ inverse[indices]
            for f, face in enumerate(SIMPLEX_FACES):
                center, second, third = points[list(face)]
                triangle = tuple(second-center),tuple(third-center)
                col = triangles.setdefault(triangle,len(triangles))
                bending.append((row,col,center,rates[:,f]))
                if col not in length_rows:
                    ids = [SIMPLEX_EDGES.index(pair) for pair in combinations(face,2)]
                    local = np.take(lengths,ids)
                    area = np.sqrt(sum(local)**2-2*(local@local))/4
                    entries = []
                    for edge, value in zip(combinations(face,2),local):
                        i,j = edge
                        beam = tuple(points[j]-points[i])
                        mode = edges.setdefault(beam,len(edges))
                        entries.append((mode,points[i]-center,(sum(local)-2*value)/(16*area)))
                    length_rows[col] = entries
    assert len(edges)==15 and len(triangles)==50
    return bending, length_rows


def bending_gradient(six, pairing):
    def gram(values):
        dist = np.zeros((4,4))
        for (i,j),v in zip(PAIRS,values):
            dist[i,j] = dist[j,i] = v
        r = dist[0,1:]
        return (r[:,None]+r[None,:]-dist[1:,1:])/2
    inverse = np.linalg.inv(gram(six))
    n = np.vstack([-np.ones(3),np.eye(3)])
    flux = n@inverse@n.T
    i,j,k,l = ((0,1,2,3),(0,2,1,3),(0,3,1,2))[pairing]
    dot = flux[i,k]*flux[j,l]-flux[i,l]*flux[j,k]
    a = flux[i,i]*flux[j,j]-flux[i,j]**2
    b = flux[k,k]*flux[l,l]-flux[k,l]**2
    sine = np.sin(bend_angle(six,pairing))
    derivatives = []
    for unit in np.eye(6):
        v = -n@inverse@gram(unit)@inverse@n.T
        dd = v[i,k]*flux[j,l]+flux[i,k]*v[j,l]-v[i,l]*flux[j,k]-flux[i,l]*v[j,k]
        da = v[i,i]*flux[j,j]+flux[i,i]*v[j,j]-2*v[i,j]*flux[i,j]
        db = v[k,k]*flux[l,l]+flux[k,k]*v[l,l]-2*v[k,l]*flux[k,l]
        derivatives.append(-(dd-dot*(da/a+db/b)/2)/(np.sqrt(a*b)*sine))
    return np.array(derivatives)


def symbols(data, k):
    rows, edges = data
    bends = np.zeros((3,60,50),dtype=complex)
    length = np.zeros((50,15),dtype=complex)
    for i, j, phase, weights in rows:
        bends[:,i,j] += np.exp(1j*(phase@k))*weights
    for i, entries in edges.items():
        for j, phase, w in entries:
            length[i,j] += np.exp(1j*(phase@k))*w
    assert np.linalg.norm(bends@length)<1e-7
    return bends, length


PRIME = 1_000_003


def modular_pivots(matrix):
    """Independent columns and square determinant over the prime field."""
    work = np.asarray(matrix,dtype=np.int64) % PRIME
    rows,cols = work.shape
    pivots = []
    determinant = 1
    for col in range(cols):
        row = len(pivots)
        if row == rows:
            break
        candidates = np.flatnonzero(work[row:,col])
        if not len(candidates):
            continue
        pivot = row+int(candidates[0])
        if row != pivot:
            work[[row,pivot]] = work[[pivot,row]]
            determinant = -determinant
        value = int(work[row,col])
        determinant = determinant*value % PRIME
        pivots.append(col)
        factors = work[row+1:,col]*pow(value,-1,PRIME) % PRIME
        work[row+1:,col:] = (work[row+1:,col:]-factors[:,None]*work[row,col:]) % PRIME
    return pivots, determinant if rows==cols==len(pivots) else 0


@lru_cache(None)
def rational_kernel(sides,pairing):
    """A cofactor kernel vector of the area and angle rows modulo PRIME.

    The quantities under square roots in the bend are common row factors.
    Performing these operations on rational data also checks spacelikeness.
    """
    def gram(values):
        dist = sp.zeros(4)
        for (i,j),value in zip(PAIRS,values):
            dist[i,j] = dist[j,i] = int(value)
        return sp.Matrix(3,3,lambda i,j:(dist[0,i+1]+dist[0,j+1]-dist[i+1,j+1])/2)
    metric = gram(sides)
    assert all(metric[:i,:i].det()>0 for i in (1,2,3))
    inverse = metric.inv()
    n = sp.Matrix([[-1,-1,-1],[1,0,0],[0,1,0],[0,0,1]])
    f = n*inverse*n.T
    i,j,k,l = ((0,1,2,3),(0,2,1,3),(0,3,1,2))[pairing]
    dot = f[i,k]*f[j,l]-f[i,l]*f[j,k]
    a,b = f[i,i]*f[j,j]-f[i,j]**2, f[k,k]*f[l,l]-f[k,l]**2
    assert a*b-dot**2 > 0
    measurements = sp.zeros(5,6)
    for row,tri in enumerate(combinations(range(4),3)):
        slots = [PAIRS.index(edge) for edge in combinations(tri,2)]
        for u in slots:
            measurements[row,u] = sum(sides[v] for v in slots)-2*sides[u]
    for col in range(6):
        derivative = -n*inverse*gram([v==col for v in range(6)])*inverse*n.T
        du = derivative[i,k]*f[j,l]+f[i,k]*derivative[j,l]-derivative[i,l]*f[j,k]-f[i,l]*derivative[j,k]
        da = derivative[i,i]*f[j,j]+f[i,i]*derivative[j,j]-2*f[i,j]*derivative[i,j]
        db = derivative[k,k]*f[l,l]+f[k,k]*derivative[l,l]-2*f[k,l]*derivative[k,l]
        measurements[4,col] = du-dot*(da/a+db/b)/2
    def reduce(x):
        num,den = x.as_numer_denom()
        return int(num)*pow(int(den),-1,PRIME) % PRIME
    small = np.array(measurements.applyfunc(reduce),dtype=np.int64)
    direction = [(-1)**c*modular_pivots(np.delete(small,c,axis=1))[1] for c in range(6)]
    assert any(direction) and not np.any(small@direction % PRIME)
    return np.array(direction)


def certify_simplex_inverses():
    axes = np.eye(4,dtype=int)
    for order in permutations(range(4)):
        points = np.vstack([np.zeros(4,dtype=int),np.cumsum(axes[list(order)],axis=0)])
        legs = np.array([points[j]-points[i] for i,j in SIMPLEX_EDGES])
        sides = np.einsum('ei,ij,ej->e',legs,metric_numerator(),legs)
        derivative = np.zeros((10,10),dtype=np.int64)
        for row,tri in enumerate(SIMPLEX_FACES):
            slots = [SIMPLEX_EDGES.index(edge) for edge in combinations(tri,2)]
            derivative[row,slots] = sum(sides[slots])-2*sides[slots]
        assert modular_pivots(derivative)[1]


def vertex_cycles(pairing=1):
    """Test the entire dual link locally, without imposing a Fourier momentum."""
    origin = (0,)*4
    axes = np.eye(4,dtype=int)
    tetrahedra = defaultdict(list)
    for order in permutations(range(4)):
        base = np.vstack([np.zeros(4,dtype=int),np.cumsum(axes[list(order)],axis=0)])
        for anchor in range(5):
            cell = tuple(map(tuple,base-base[anchor]))
            for tet in combinations(cell,4):
                if origin in tet:
                    tetrahedra[tet].append(cell)
    assert len(tetrahedra)==240 and all(len(v)==2 for v in tetrahedra.values())
    triangles = defaultdict(list)
    metric = test_metric()
    directions = []
    exact_directions = []
    for column,(tet,owners) in enumerate(tetrahedra.items()):
        edges = list(combinations(tet,2))
        d = np.array([np.subtract(j,i) for i,j in edges])
        six = np.einsum('ei,ij,ej->e',d,metric,d)
        integer_sides = np.einsum('ei,ij,ej->e',d,metric_numerator(),d)
        exact_directions.append(rational_kernel(tuple(map(int,integer_sides)),pairing))
        measurements = np.zeros((5,6))
        for i,tri in enumerate(combinations(tet,3)):
            idx = [edges.index(ij) for ij in combinations(tri,2)]
            s = six[idx]
            measurements[i,idx] = sum(s)-2*s
            if origin in tri:
                triangles[tri].append((column,idx,*owners))
        measurements[4] = bending_gradient(six,pairing)
        kernel = linalg.null_space(measurements)
        assert kernel.shape==(6,1)
        directions.append(kernel[:,0])
    cycles = np.zeros((3*len(triangles),len(directions)))
    exact = np.zeros(cycles.shape,dtype=np.int64)
    for i,star in enumerate(triangles.values()):
        first = star[0][-2]
        current = first
        remaining = list(star)
        while remaining:
            j = next(j for j,(_,_,a,b) in enumerate(remaining) if current in (a,b))
            col,idx,a,b = remaining.pop(j)
            sign = 1 if current==a else -1
            cycles[3*i:3*i+3,col] = sign*directions[col][idx]
            exact[3*i:3*i+3,col] = sign*exact_directions[col][idx]
            current = b if current==a else a
        assert current==first
    singular = np.linalg.svd(cycles,compute_uv=False)
    assert sp.isprime(PRIME)
    independent,_ = modular_pivots(exact.T)
    _,minor = modular_pivots(exact[independent])
    assert len(independent)==240 and minor
    print(f'  exact vertex-link minor of order 240 has determinant {minor} modulo {PRIME}.')
    print(f'  vertex link, {cycles.shape}, rank {sum(singular>1e-11)}, least singular value {singular[-1]:.7g}')
    return cycles, tetrahedra, triangles


def main():
    certify_simplex_inverses()
    vertex_cycles()
    rows = operators()
    for k in ([0,0,0,0],[np.pi,0,0,0],[np.pi]*4,[.3,1.7,-.6,2.4]):
        bends, length = symbols(rows,k)
        normal = linalg.null_space(length.conj().T)
        assert normal.shape == (50,35)
        ranks = [np.linalg.matrix_rank(b@normal,tol=1e-8) for b in bends]
        both = np.linalg.svd(bends[:2].reshape(120,50)@normal,compute_uv=False)
        print(f'  k={np.round(k,3)}, single-pairing ranks {ranks}, two-angle minimum {both[-1]:.7g}')
        assert both[-1]>.001


if __name__ == '__main__':
    main()
