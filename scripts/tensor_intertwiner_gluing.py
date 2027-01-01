"""Quantum tetrahedron shape readout and a Lorentzian star driven by face spins."""

from collections import defaultdict
from functools import lru_cache
from itertools import combinations
from math import factorial

import numpy as np
import sympy as sp
from scipy import linalg
from scipy.optimize import brentq
from scipy.stats import qmc

from tensor_corner_regge import BASE, EDGES, GAMMA, SIMPLICES, edge_residual


PAIRS = list(combinations(range(4), 2))
SIMPLEX_EDGES = list(combinations(range(5), 2))
SIMPLEX_FACES = list(combinations(range(5), 3))
INCIDENCE = np.zeros((4, 6), dtype=int)
for i, pair in enumerate(PAIRS):
    INCIDENCE[list(pair), i] = 1


def spinor_rows(vertices):
    """Closed two-spinor frame obtained from four oriented triangle fluxes."""
    normals = []
    for i in range(4):
        a, b, c = np.delete(vertices, i, axis=0)
        f = np.cross(b-a, c-a)/2
        normals.append(f if f @ (vertices[i]-a) < 0 else -f)
    normals = np.array(normals)
    assert np.linalg.norm(normals.sum(axis=0)) < 1e-12
    areas = np.linalg.norm(normals, axis=1)
    spinors = []
    for (x, y, z), area in zip(normals/areas[:, None], areas):
        projector = np.array([[1+z, x-1j*y], [x+1j*y, 1-z]])/2
        _, basis = np.linalg.eigh(projector)
        spinors.append(np.sqrt(2*area/sum(areas))*basis[:, -1])
    rows = np.array(spinors)
    assert np.allclose(rows.conj().T @ rows, np.eye(2))
    return rows, sum(areas)


def minors(rows):
    return np.array([rows[i,0]*rows[j,1]-rows[i,1]*rows[j,0] for i,j in PAIRS])


def tetra_edges(probabilities, area_sum):
    p = INCIDENCE @ probabilities
    gram = np.outer(p, p)
    for value, (i, j) in zip(probabilities, PAIRS):
        gram[i,j] -= 2*value
        gram[j,i] = gram[i,j]
    # At vertex 0 the three opposite-area normals used are faces 1,2,3.
    gram = (area_sum/2)**2 * gram[1:, 1:]
    metric = 2*np.sqrt(np.linalg.det(gram))*np.linalg.inv(gram)
    radii = np.diag(metric)
    return np.r_[radii, [radii[i]+radii[j]-2*metric[i,j] for i,j in combinations(range(3),2)]]


def schwinger_state(w, total):
    """Fock coefficients of the normalized power of the singlet-pair creator."""
    state = {(0,)*8: 1.+0j}
    for level in range(total):
        updated = defaultdict(complex)
        for occ, amp in state.items():
            for (i,j), value in zip(PAIRS, w):
                for a, b, sign in ((2*i,2*j+1,1), (2*i+1,2*j,-1)):
                    nxt = list(occ)
                    nxt[a] += 1
                    nxt[b] += 1
                    updated[tuple(nxt)] += amp*sign*value*np.sqrt(nxt[a]*nxt[b])
        state = updated
    normalization = np.sqrt(float(factorial(total)*factorial(total+1)))
    return {k: v/normalization for k,v in state.items()}


def check_intertwiners():
    # The shared triangle has area 1/2 for both tetrahedra, but its edges differ.
    tetra = np.array([[0.,0.,0.],[1.,0.,0.],[0.,1.,0.],[.2,.3,.9]])
    other = tetra.copy()
    other[1,0], other[2,1] = 1.25, .8
    z, area = spinor_rows(tetra)
    zz, other_area = spinor_rows(other)
    w, v = minors(z), minors(zz)
    prob = abs(w)**2
    true_edges = np.array([np.sum((tetra[i]-tetra[j])**2) for i,j in PAIRS])
    np.testing.assert_allclose(tetra_edges(prob, area), true_edges, atol=1e-13)
    other_edges = tetra_edges(abs(v)**2, other_area)
    assert np.isclose(area*(INCIDENCE@prob)[3]/2, other_area*(INCIDENCE@(abs(v)**2))[3]/2)
    assert max(abs(other_edges[[0,1,3]]-true_edges[[0,1,3]])) > .5
    for total in (1, 2, 4):
        left, right = schwinger_state(w,total), schwinger_state(v,total)
        overlap = sum(a.conjugate()*right.get(k,0) for k,a in left.items())
        cross = z.conj().T @ zz
        assert abs(overlap - (cross[0,0]*cross[1,1]-cross[0,1]*cross[1,0])**total) < 2e-13
        marginal = np.zeros(total+1)
        for occupation, amplitude in left.items():
            marginal[sum(occupation[:2])] += abs(amplitude)**2
        p = (INCIDENCE@prob)[0]
        expected = [float(sp.binomial(total,n))*p**n*(1-p)**(total-n) for n in range(total+1)]
        np.testing.assert_allclose(marginal, expected, atol=2e-14)
    rng = np.random.default_rng(20261126)
    for total in (1000, 16000):
        counts = rng.multinomial(total,prob,size=256)/total
        rms = np.sqrt(np.mean([(tetra_edges(q, area)-true_edges)**2 for q in counts]))
        print(f'  spin total {total}, RMS squared-edge error {rms:.6f} (256 packets)')
        assert rms < 7/np.sqrt(total)


def occupations(size, slots):
    if slots == 1:
        yield (size,)
        return
    for n in range(size+1):
        for sub in occupations(size-n, slots-1):
            yield (n,*sub)


def check_diagonal_algebra():
    alternatives = [(0,5), (1,4), (2,3)]
    for total in (2,4,8):
        states = list(occupations(total,6))
        groups = {occ: occ for occ in states}
        def root(occ):
            while groups[occ] != occ:
                occ = groups[occ]
            return occ
        for common in occupations(total-2,6):
            neighbors = []
            for a,b in alternatives:
                nxt = list(common)
                nxt[a] += 1
                nxt[b] += 1
                neighbors.append(root(tuple(nxt)))
            for item in neighbors[1:]:
                groups[item] = neighbors[0]
        by_legs = defaultdict(set)
        for occ in states:
            by_legs[tuple(INCIDENCE@occ)].add(root(occ))
        assert all(len(block)==1 for block in by_legs.values())
        assert len(set(map(root,states))) == len(by_legs)
        print(f'  J={total}, {len(states)} pair occupations, {len(by_legs)} allowed diagonal energies')
    tetra = np.array([[0.,0.,0.],[1.,0.,0.],[0.,1.,0.],[.2,.3,.9]])
    rows, _ = spinor_rows(tetra)
    w = minors(rows)
    def pf(z):
        return z[0]*z[5]-z[1]*z[4]+z[2]*z[3]
    assert abs(pf(w)) < 1e-14
    shifted = w.copy()
    shifted[0] *= -1
    violation = 2*abs(pf(shifted))**2/3
    assert violation > .01
    print(f'  phase flip on one pair: forbidden two-copy probability {violation:.8f}')


def face_geometry(x):
    slots = face_edge_slots()
    triple = x[..., slots]
    totals = triple.sum(axis=-1)
    areas = np.sqrt(totals**2 - 2*np.sum(triple**2, axis=-1))/4
    jacobian = np.zeros((*areas.shape, 10))
    jacobian[..., np.arange(10)[:,None], slots] = (totals[...,None]-2*triple)/(16*areas[...,None])
    return areas, jacobian


@lru_cache(None)
def face_edge_slots():
    return np.array([[SIMPLEX_EDGES.index(pair) for pair in combinations(t,2)] for t in SIMPLEX_FACES])


def invert_areas(target, seed):
    x = np.broadcast_to(seed, (*target.shape[:-1],10)).copy()
    for _ in range(9):
        areas, derivative = face_geometry(x)
        residual = target-areas
        if np.max(abs(residual)) < 3e-14:
            break
        x += np.linalg.solve(derivative, residual[...,None])[...,0]
    assert np.max(abs(face_geometry(x)[0]-target)) < 2e-13
    return x


def simplex_angles(x):
    distances = np.zeros((*x.shape[:-1],5,5))
    for n,(i,j) in enumerate(SIMPLEX_EDGES):
        distances[...,i,j] = distances[...,j,i] = x[...,n]
    angles = []
    for tri in SIMPLEX_FACES:
        indices = [*tri[1:], *[i for i in range(5) if i not in tri]]
        radii = distances[...,tri[0],indices]
        gram = (radii[...,None]+radii[...,None,:]-distances[...,np.array(indices)[:,None],indices])/2
        cross = gram[...,:2,2:]
        normal = gram[...,2:,2:]-cross.swapaxes(-2,-1) @ np.linalg.solve(gram[...,:2,:2],cross)
        assert np.all(normal[...,0,0] > 0) and np.all(normal[...,1,1] > 0)
        cosine = normal[...,0,1]/np.sqrt(normal[...,0,0]*normal[...,1,1])
        assert np.all(abs(cosine)>1)
        angles.append(-np.sign(cosine)*np.arccosh(abs(cosine)))
    return np.stack(angles,axis=-1)


def boundary():
    lengths = BASE.copy()
    lengths[2,4] += .025
    return lengths


def boundary_rigidity():
    lengths = {e: sp.Rational(str(round(x,6))) for e,x in boundary().items()}
    edges = sorted(EDGES-{(0,1)})
    triangles = sorted({t for s in SIMPLICES for t in combinations(s,3) if t[:2] != (0,1)})
    matrix = sp.zeros(len(triangles),len(edges))
    for i,t in enumerate(triangles):
        local = list(combinations(t,2))
        total = sum(lengths[e] for e in local)
        for e in local:
            matrix[i,edges.index(e)] = 2*(total-2*lengths[e])
    independent = matrix.T.rref()[1]
    assert len(independent)==len(edges)==24 and len(triangles)==32
    print('  32 boundary area squares have exact rank 24 in the 24 boundary squared lengths.')


class AreaStar:
    """Choose the local area-to-length branches by a nearby flat reference simplex."""
    def __init__(self, area_unit=0.):
        lengths = boundary()
        self.blocks = []
        self.boundary_areas = {}
        self.shared = []
        owners = defaultdict(list)
        for index, simplex in enumerate(SIMPLICES):
            edges = list(combinations(simplex,2))
            faces = list(combinations(simplex,3))
            seed = np.array([BASE[e] for e in edges])
            data = face_geometry(np.array([lengths[e] for e in edges]))[0]
            for t, a in zip(faces,data):
                if t[:2] != (0,1):
                    if area_unit:
                        j = np.rint((np.hypot(1.,2*a/(GAMMA*area_unit))-1)/2)
                        a = area_unit*GAMMA*np.sqrt(j*(j+1))
                    self.boundary_areas[t] = a
            self.blocks.append((edges, faces, seed))
            for tet in combinations(simplex,4):
                owners[tet].append(index)
        self.shared = [(tet,*indices) for tet,indices in sorted(owners.items()) if len(indices)==2]

    def evaluate(self, internal, angles=True):
        internal = np.asarray(internal)
        decoded = []
        phase = np.zeros(internal.shape[:-1])
        gradient = np.zeros_like(internal)
        for edges, faces, seed in self.blocks:
            data = np.empty((*phase.shape,10))
            for f, t in enumerate(faces):
                data[...,f] = internal[...,t[2]-2] if t[:2]==(0,1) else self.boundary_areas[t]
            lengths = invert_areas(data, seed)
            decoded.append(lengths)
            if angles:
                theta = simplex_angles(lengths)
                phase += np.sum(data*theta, axis=-1)
                for f,t in enumerate(faces):
                    if t[:2]==(0,1):
                        gradient[...,t[2]-2] += theta[...,f]
        return phase, gradient, decoded

    def bend_differences(self, decoded, choices):
        results = []
        for slot, pairing in choices:
            tet, left, right = self.shared[slot]
            local = []
            for index in (left,right):
                lookup = self.blocks[index][0]
                six = decoded[index][..., [lookup.index(edge) for edge in combinations(tet,2)]]
                local.append(bend_angle(six, pairing))
            results.append(local[0]-local[1])
        return np.stack(results, axis=-1)


def bend_angle(six, pairing):
    distance = np.zeros((*six.shape[:-1],4,4))
    for n,(i,j) in enumerate(PAIRS):
        distance[...,i,j] = distance[...,j,i] = six[...,n]
    radii = distance[...,0,1:]
    gram = (radii[...,None]+radii[...,None,:]-distance[...,1:,1:])/2
    edges = np.linalg.cholesky(gram)
    # Opposite faces in the positively oriented tetrahedron (0,e1,e2,e3).
    normals = [-np.cross(edges[...,i,:],edges[...,j,:])/2 for i,j in ((1,2),(2,0),(0,1))]
    normals = [-sum(normals), *normals]
    i,j,k,l = ((0,1,2,3), (0,2,1,3), (0,3,1,2))[pairing]
    first = np.cross(normals[i],normals[j])
    second = np.cross(normals[k],normals[l])
    axis = normals[i]+normals[j]
    sine = np.sum(axis*np.cross(first,second),axis=-1)/np.linalg.norm(axis,axis=-1)
    cosine = np.sum(first*second,axis=-1)
    return np.arctan2(sine,cosine)


def shape_jacobian(star, a, choices):
    dv = np.eye(6)*2e-7
    decoded = star.evaluate(a+np.concatenate([dv,-dv]), angles=False)[2]
    differences = star.bend_differences(decoded, choices)
    return ((differences[:6]-differences[6:])/(4e-7)).T


def matched_geometry():
    star = AreaStar()
    equal = np.ones(6)
    root = brentq(lambda a: sum(star.evaluate(a*equal)[1]), .7493, .75, xtol=1e-14)
    a = root*equal
    _, deficit, decoded = star.evaluate(a)
    assert abs(sum(deficit)) < 2e-11 and min(abs(deficit)) > .01
    assert abs(decoded[0][0]-brentq(lambda c: edge_residual(c,.025), 2.24,2.25)) < 1e-12
    candidates = [(slot,pair) for slot in range(len(star.shared)) for pair in range(3)]
    all_rows = shape_jacobian(star, a, candidates)
    chosen = []
    selection = []
    for _ in range(5):
        if not chosen:
            projection = np.eye(6)
        else:
            null = linalg.null_space(all_rows[chosen])
            projection = null@null.T
        candidates_left = [k for k, opt in enumerate(candidates) if opt[0] not in selection]
        index = max(candidates_left,key=lambda k: linalg.norm(all_rows[k]@projection))
        chosen.append(index)
        selection.append(candidates[index][0])
    choices = [candidates[k] for k in chosen]
    jac = all_rows[chosen]
    singular = np.linalg.svd(jac, compute_uv=False)
    assert singular[-1] > .05 and linalg.norm(jac@equal) < 5e-5
    print(f'  common area {root:.12f}, six deficits {np.round(deficit,8)}, sum {sum(deficit):.3g}')
    print(f'  five distinct tetrahedron/pairing choices {choices}, bend singular values {singular}')
    return star, root, choices, jac


def recoupling_half_widths(star, internal, choices):
    """Half of the real intermediate-spin range in scaled area units."""
    widths = []
    for slot, pairing in choices:
        tet = star.shared[slot][0]
        areas = []
        for i in tet:
            face = tuple(j for j in tet if j != i)
            areas.append(internal[...,face[2]-2] if face[:2]==(0,1) else star.boundary_areas[face])
        a,b,c,d = [areas[k]/GAMMA for k in ((0,1,2,3),(0,2,1,3),(0,3,1,2))[pairing]]
        widths.append((np.minimum(a+b,c+d)-np.maximum(abs(a-b),abs(c-d)))/2)
    return np.stack(np.broadcast_arrays(*widths),axis=-1)


def integer_windows(star, a, area_unit, choices, fraction):
    # Each shared leg is an integer spin; all intermediate spin labels have unit spacing.
    def index(area):
        return np.rint((np.hypot(1.,2*area/(area_unit*GAMMA))-1)/2).astype(int)
    widths = []
    for slot, pairing in choices:
        tet = star.shared[slot][0]
        spins = []
        for i in tet:
            t = tuple(k for k in tet if k != i)
            spins.append(index(a[...,t[2]-2] if t[:2]==(0,1) else star.boundary_areas[t]))
        u,v,w,y = [spins[k] for k in ((0,1,2,3),(0,2,1,3),(0,3,1,2))[pairing]]
        span = np.minimum(u+v,w+y)-np.maximum(abs(u-v),abs(w-y))
        assert np.min(span)>0
        widths.append(1+np.floor(fraction*span/2))
    return np.stack(np.broadcast_arrays(*widths), axis=-1)


def fejer(x, length):
    return (np.sinc(length*x/(2*np.pi))/np.sinc(x/(2*np.pi)))**2


def quantum_shape_sewing(star, root, choices, jac):
    fraction = .05
    a = np.full(6,root)
    deficits = star.evaluate(a)[1]
    transverse = jac[:,1:]
    widths = fraction*recoupling_half_widths(star,a,choices)
    conjugate = np.linalg.solve(transverse.T,deficits[1:])
    support = np.max(abs(GAMMA*transverse.T)@widths)
    assert support+max(abs(GAMMA*deficits[1:])) < 2*np.pi
    assert np.max(abs(conjugate)/widths) < .01
    expected = np.prod(1-abs(conjugate)/widths)
    print(f'  normal charges {conjugate}, maximum Fourier support component {support:.6f}')
    print(f'  unrestricted local transverse spin-sum magnitude / zero-phase sum {expected:.9f}')
    # Directly sum along the geometric tangent using true area eigenvalues.
    area_unit = 1e-7
    exact = AreaStar(area_unit)
    def spin_area(j):
        return area_unit*GAMMA*np.sqrt(j*(j+1.))
    for center in (root,root+.00044):
        center_j = int(round((np.hypot(1.,2*center/(area_unit*GAMMA))-1)/2))
        sigma = .073*area_unit**.6
        extent = int(np.ceil(5*sigma/(area_unit*GAMMA)))
        samples = spin_area(center_j+np.arange(-extent,extent+1))
        data = samples[:,None]*np.ones(6)
        phase, _, blocks = exact.evaluate(data)
        delta = exact.bend_differences(blocks,choices)
        length = integer_windows(exact,data,area_unit,choices,fraction)
        matching = np.prod(fejer(delta,length),axis=1)
        prob = np.exp(-.5*((samples-center)/sigma)**2)
        value = abs(np.sum(prob*matching*np.exp(1j*(phase-phase[extent])/area_unit))/sum(prob*matching))
        print(f'  discrete common-spin packet {len(samples)} labels, match {prob@matching/sum(prob):.7f}, '
              f'coherent return at area {center:.9f}: {value:.7g}')
        assert min(matching) > .1
        assert value > .98 if center==root else value < .02

    # Independent 5D finite-spin sum at fixed first spin. Integrating the
    # step function on unit cubes implements a discrete sum. A transformed
    # independent Cauchy proposal covers all five normal directions.
    area_unit = 1e-8
    exact = AreaStar(area_unit)
    j0 = int(round((np.hypot(1.,2*root/(area_unit*GAMMA))-1)/2))
    ref_phase = exact.evaluate(np.full(6,spin_area(j0)))[0]
    proposal = (widths[:,None]*GAMMA*transverse)/2
    results, all_results = [], []
    all_choices = [(slot,1) for slot in range(len(star.shared))]
    for seed in (17, 31, 53, 89):
        unit = qmc.Sobol(5,scramble=True,seed=seed).random_base2(13)
        y = np.tan(np.pi*(unit-.5))
        continuous = linalg.solve(proposal,y.T).T
        offsets = np.rint(continuous)
        take = np.max(abs(offsets),axis=1)*area_unit*GAMMA < .0003
        offsets = offsets[take]
        spins = j0 + np.column_stack([np.zeros(len(offsets)),offsets])
        data = spin_area(spins)
        phase, _, blocks = exact.evaluate(data)
        delta = exact.bend_differences(blocks,choices)
        length = integer_windows(exact,data,area_unit,choices,fraction)
        weight = np.prod((1+y[take]**2)*fejer(delta,length),axis=1)
        osc = np.exp(1j*(phase-ref_phase)/area_unit)
        results.append(abs(weight @ osc)/sum(weight))
        delta = exact.bend_differences(blocks,all_choices)
        length = integer_windows(exact,data,area_unit,all_choices,.02)
        weight = np.prod(1+y[take]**2, axis=1)*np.prod(fejer(delta,length),axis=1)
        all_results.append(abs(weight @ osc)/sum(weight))
    print('  exact nonlinear spin summand, four 8192-point 5D quadratures:', np.round(results,7))
    assert abs(np.mean(results)-expected) < .008 and np.std(results)<.006
    print('  all twelve internal tetrahedra, same 5D quadratures:',np.round(all_results,7))
    assert min(all_results) > .38


if __name__ == '__main__':
    check_intertwiners()
    check_diagonal_algebra()
    boundary_rigidity()
    quantum_shape_sewing(*matched_geometry())
