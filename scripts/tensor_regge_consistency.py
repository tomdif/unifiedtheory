"""Edgewise consistency of the Lorentzian Regge equations on the periodic mesh.

The stencil includes a factor sqrt(-det g), which cancels every irrational
volume in the flat linearization. Directions are measured in lattice units.
"""

from collections import defaultdict
from functools import lru_cache
from itertools import combinations, permutations, product

import numpy as np
import sympy as sp
from flint import fmpq as Q
from tensor_intertwiner_mesh import metric_numerator, test_metric
from tensor_intertwiner_gluing import SIMPLEX_EDGES, SIMPLEX_FACES, simplex_angles


AXES = np.eye(4,dtype=int)
TYPES = sorted((v for v in product((0,1),repeat=4) if any(v)),key=lambda v:(sum(v),v))
BIVECTORS = list(combinations(range(4),2))
COMPONENTS = [(a,b) for a in range(6) for b in range(a,6)]
METRIC_ENTRIES = [(a,b) for a in range(4) for b in range(a,4)]


def base(order):
    return np.vstack([np.zeros(4,dtype=int),np.cumsum(AXES[list(order)],axis=0)])


def exact_metric():
    return np.array([[Q(int(v),30_000_000) for v in row] for row in metric_numerator()],dtype=object)


def metric_intervals(g,directions):
    return np.array([d@g@d for d in directions])


def qmatrix(arr):
    return sp.Matrix(arr.tolist())


def wedge(x,y):
    return [int(x[i]*y[j]-x[j]*y[i]) for i,j in BIVECTORS]


@lru_cache(None)
def stencil():
    """Assemble the exact flat Hessian, indexed by target edge and translated source."""
    g = exact_metric()
    entries = defaultdict(lambda:Q(0))
    for order in permutations(range(4)):
        points = base(order)
        edges = [points[j]-points[i] for i,j in SIMPLEX_EDGES]
        lengths = metric_intervals(g,edges)
        local = np.full((10,10),Q(0),dtype=object)
        for face in SIMPLEX_FACES:
            sequence = [*face,*[i for i in range(5) if i not in face]]
            vectors = points[sequence[1:]]-points[sequence[0]]
            gram = vectors@g@vectors.T
            a,b,c = gram[0,0],gram[0,1],gram[1,1]
            ti = np.array([[c,-b],[-b,a]],dtype=object)/(a*c-b*b)
            projection = np.vstack([-ti@gram[:2,2:],np.eye(2,dtype=int)])
            normal = projection.T@gram@projection
            barycentric = np.zeros((5,2),dtype=object)
            barycentric[sequence[1:]] = projection
            barycentric[sequence[0]] = -projection.sum(axis=0)
            deriv = []
            for i,j in SIMPLEX_EDGES:
                u,v = barycentric[i],barycentric[j]
                diag = u*v
                cross = (u[0]*v[1]+v[0]*u[1])*Q(1,2)
                deriv.append(cross-normal[0,1]*(diag[0]/normal[0,0]+diag[1]/normal[1,1])/2)
            ids = [SIMPLEX_EDGES.index(e) for e in combinations(face,2)]
            for idx in ids:
                local[idx] += (sum(lengths[ids])-2*lengths[idx])*np.array(deriv)/8
        for i,(s,_) in enumerate(SIMPLEX_EDGES):
            row = TYPES.index(tuple(edges[i]))
            for j,(t,_) in enumerate(SIMPLEX_EDGES):
                col = TYPES.index(tuple(edges[j]))
                entries[row,col,tuple(map(int,points[t]-points[s]))] += local[i,j]
    entries = {key:value for key,value in entries.items() if value}
    for (i,j,offset),v in entries.items():
        assert v==entries[j,i,tuple(-k for k in offset)]
    return entries


def response(entries):
    """All bivector-curvature jets, including an unphysical Bianchi-null column combination."""
    zero = np.full((15,15),Q(0),dtype=object)
    curvature = np.full((15,21),Q(0),dtype=object)
    centered = curvature.copy()
    for (i,j,p),v in entries.items():
        zero[i,j] += v
        z = wedge(p,TYPES[j])
        zm = wedge(2*np.array(p)-TYPES[i],TYPES[j])
        for k,(a,b) in enumerate(COMPONENTS):
            curvature[i,k] -= v*z[a]*z[b]*(1 if a==b else 2)/3
            centered[i,k] -= v*zm[a]*zm[b]*(1 if a==b else 2)/12
    assert np.array_equal(curvature,centered)
    return qmatrix(zero), qmatrix(curvature)


def einstein_density(g):
    """Return det-density times the derivative wrt covariant g of (1/2) integral R."""
    inverse = g.inv()
    out = sp.zeros(10,21)
    for col,(a,b) in enumerate(COMPONENTS):
        riemann = sp.zeros(6,6)
        riemann[a,b] = riemann[b,a] = 1
        ric = sp.zeros(4)
        for i,j,k,l in product(range(4),repeat=4):
            if i!=j and k!=l:
                p = BIVECTORS.index(tuple(sorted((i,j))))
                q = BIVECTORS.index(tuple(sorted((k,l))))
                ric[j,l] += inverse[i,k]*riemann[p,q]*(1 if (i<j)==(k<l) else -1)
        raised = inverse*ric*inverse - sp.trace(inverse*ric)*inverse/2
        for row,(i,j) in enumerate(METRIC_ENTRIES):
            out[row,col] = (1 if i==j else 2)*g.det()*raised[i,j]/2
    return out


def metric_map():
    return sp.Matrix([[v[i]*v[j]*(1 if i==j else 2) for i,j in METRIC_ENTRIES] for v in TYPES])


def check_consistency():
    entries = stencil()
    flat, curved = response(entries)
    metric = metric_map()
    assert metric.rank()==10 and flat*metric==sp.zeros(15,10)
    projected = metric.T*curved
    target = einstein_density(qmatrix(exact_metric()))
    assert projected==target, 'projected edge equations differ from the Einstein tensor'
    block = flat[10:,10:]
    print('  rank of constant-edge Hessian and five extra directions:',flat.rank(),block.rank(),flush=True)
    print('  rank of metric-projected curvature response:',projected.rank(),flush=True)
    lift = sp.zeros(15,21)
    lift[10:,:] = -block.inv()*curved[10:,:]
    corrected = curved+flat*lift
    assert corrected[10:,:] == sp.zeros(5,21)
    assert metric.T*corrected == target
    for vacuum in target.nullspace():
        assert corrected*vacuum==sp.zeros(15,1)
    print(f'  {len(entries)} exact rational stencil coefficients; all 210 Einstein entries agree.',flush=True)
    return np.asarray(lift,dtype=float),np.asarray(block,dtype=float)




def plane_chart():
    values,basis = np.linalg.eigh(test_metric())
    t,x,y,z = np.sqrt(abs(values))[:,None]*basis.T
    return np.array([(z+t)/np.sqrt(2),(z-t)/np.sqrt(2),x,y])


def plane_curvature(chart,second_profile=-1):
    u,_,x,y = chart
    a = np.array([u[i]*x[j]-u[j]*x[i] for i,j in BIVECTORS])
    b = np.array([u[i]*y[j]-u[j]*y[i] for i,j in BIVECTORS])
    riemann = -np.outer(a,a)-second_profile*np.outer(b,b)
    return np.array([riemann[i,j] for i,j in COMPONENTS])


def plane_intervals(chart,left,right,h,second_profile=-1,first_profile=1):
    """Exact squared intervals divided by h^2 in a constant-profile plane wave."""
    u0,v0,x0,y0 = chart@left.T
    u1,v1,x1,y1 = chart@right.T
    du = u1-u0
    t = h*du
    sinhc = np.ones_like(t)
    np.divide(np.sinh(t),t,out=sinhc,where=t!=0)
    def transverse(x,y,profile):
        if profile==1:
            return ((y-x)**2+2*np.sinh(t/2)**2*(x*x+y*y))/sinhc
        assert profile==-1
        return ((y-x)**2-2*np.sin(t/2)**2*(x*x+y*y))/np.sinc(t/np.pi)
    return 2*du*(v1-v0)+transverse(x0,x1,first_profile)+transverse(y0,y1,second_profile)


def de_sitter_intervals(left,right,h,curvature):
    """Twice the world function divided by h^2, from the de Sitter embedding."""
    g = test_metric()
    a = h*np.sqrt(curvature*np.maximum(metric_intervals(g,left),0.))
    b = h*np.sqrt(curvature*np.maximum(metric_intervals(g,right),0.))
    da,db = 2*np.sin(a/2)**2,2*np.sin(b/2)**2
    cross = np.einsum('ni,ij,nj->n',left,g,right)
    gap = da+db-da*db-curvature*h*h*np.sinc(a/np.pi)*np.sinc(b/np.pi)*cross
    assert np.min(gap)>0 and np.max(gap)<2
    return (2*np.arcsin(np.sqrt(gap/2))/h)**2/curvature


class VertexStar:
    """Dirichlet star of the origin with all 30 radial Regge equations."""
    def __init__(self):
        origin = (0,)*4
        edge_set, simplices = set(), []
        for order in permutations(range(4)):
            simplex = base(order)
            for vertex in simplex:
                vertices = tuple(map(tuple,simplex-vertex))
                simplices.append(vertices)
                edge_set.update(combinations(vertices,2))
        self.edges = sorted(edge_set)
        idx = {e:i for i,e in enumerate(self.edges)}
        self.slots = np.array([[idx[e] for e in combinations(s,2)] for s in simplices])
        self.vectors = np.array([np.array(s[1:])-s[0] for s in simplices])
        self.a,self.b = np.asarray(self.edges).transpose(1,0,2)
        self.types = np.array([TYPES.index(tuple(v)) for v in self.b-self.a])
        interior = [e for e in self.edges if origin in e]
        self.forward = [idx[(origin,v)] for v in TYPES]
        self.backward = [idx[(tuple(-k for k in v),origin)] for v in TYPES]
        assert len(simplices)==120 and len(interior)==30
        triangles = sorted({t for s in simplices for t in combinations(s,3) if origin in t})
        lookup = {t:i for i,t in enumerate(triangles)}
        terms = [(i,j,lookup[t]) for i,s in enumerate(simplices)
                 for j,t in enumerate(combinations(s,3)) if t in lookup]
        self.simplex,self.face,self.hinge = np.asarray(terms).T
        self.triangle_edges = np.array([[idx[e] for e in combinations(t,2)] for t in triangles])
        self.scale = np.sqrt(-np.linalg.det(test_metric()))
        self.base = metric_intervals(test_metric(),self.b-self.a)
        self.flat_angles = self.angles(self.base)
        assert max(abs(self.flat_angles))<1e-10

    def angles(self,d):
        angles = simplex_angles(d[self.slots])
        return np.bincount(self.hinge,weights=angles[self.simplex,self.face])

    def equations(self,d):
        deficit = self.angles(d) - self.flat_angles
        sides = d[self.triangle_edges]
        total = sides.sum(axis=1)
        area = np.sqrt(total**2-2*np.sum(sides*sides,axis=1))/4
        gradients = (total[:,None]-2*sides)/(16*area[:,None])
        result = np.zeros(len(d))
        np.add.at(result,self.triangle_edges,(self.scale*deficit[:,None])*gradients)
        np.testing.assert_allclose(result[self.forward],result[self.backward],atol=3e-10)
        return result[self.forward],deficit

    def volume_matter_force(self,lengths,vacuum,scalar_gradient):
        """Derivative of -Lambda*V - V*(grad phi)^2/2 in each simplex."""
        d = np.zeros((len(self.slots),5,5))
        for col,(i,j) in enumerate(SIMPLEX_EDGES):
            d[:,i,j] = d[:,j,i] = lengths[self.slots[:,col]]
        radii = d[:,0,1:]
        gram = (radii[:,:,None]+radii[:,None,:]-d[:,1:,1:])/2
        inverse = np.linalg.inv(gram)
        volume = np.sqrt(-np.linalg.det(gram))/24
        n = np.vstack([-np.ones(4),np.eye(4)])
        bary = n@inverse@n.T
        gradient = self.vectors@scalar_gradient
        dual = np.einsum('nij,nj->ni',inverse,gradient)
        norm = (gradient*dual).sum(axis=1)
        legs = dual@n.T
        result = np.zeros(len(lengths))
        for col,(i,j) in enumerate(SIMPLEX_EDGES):
            dv = -volume*bary[:,i,j]/2
            val = -(vacuum+norm/2)*dv-volume*legs[:,i]*legs[:,j]/2
            np.add.at(result,self.slots[:,col],val)
        np.testing.assert_allclose(result[self.forward],result[self.backward],atol=2e-11)
        return self.scale*result[self.forward]


def star_jacobian():
    from tensor_intertwiner_mesh import PRIME, modular_pivots
    mat = np.full((15,15),Q(0),dtype=object)
    for (i,j,pos),coef in stencil().items():
        if not any(pos) or pos==tuple(-v for v in TYPES[j]):
            mat[i,j] += coef
    residue = np.array([[int(v.numerator)*pow(int(v.denominator),-1,PRIME)%PRIME
                         for v in row] for row in mat])
    _,det = modular_pivots(residue)
    assert det==815401
    return np.asarray(qmatrix(mat),dtype=float)


def check_plane(lift,cell_block):
    chart = plane_chart()
    correction = lift@plane_curvature(chart)
    star = VertexStar()
    jac = star_jacobian()
    records = []
    native = []
    for h in (.12,.06,.03,.015):
        sampled = plane_intervals(chart,star.a,star.b,h)
        raw,_ = star.equations(sampled)
        adjustment = np.zeros(15)
        adjustment[10:] = np.linalg.solve(cell_block,-raw[10:])
        measured,_ = star.equations(sampled+adjustment[star.types])
        native.append(max(abs(measured)))
        corrected = sampled+h*h*correction[star.types]
        residual,delta = star.equations(corrected)
        d = corrected.copy()
        for _ in range(12):
            force,curvature = star.equations(d)
            if max(abs(force))<2e-12:
                break
            change = np.linalg.solve(jac,-force)
            d[star.forward] += change
            d[star.backward] += change
        assert max(abs(force))<2e-12
        records.append([max(abs(raw)),max(abs(residual)),max(abs(d-corrected)),max(abs(force)),max(abs(curvature))])
        print('  h %.4f  raw %.5g  corrected %.5g  repair %.5g  solved %.3g  max deficit %.5g'
              % (h,*records[-1]),flush=True)
    orders = np.log2(np.array(records[:-1])/np.array(records[1:]))
    print('  last observed orders (raw, corrected, repair, curvature):',orders[-1,[0,1,2,4]],flush=True)
    assert np.all((orders[:,0]>1.8)&(orders[:,0]<2.2))
    assert np.all((orders[:,1]>3.55)&(orders[:,1]<4.45))
    assert np.all((orders[:,2]>3.55)&(orders[:,2]<4.45))
    assert np.all((orders[:,4]>1.8)&(orders[:,4]<2.2))
    print('  wave residual after using only the five measured edge forces:',np.array(native),flush=True)
    assert np.all(np.log2(np.array(native[:-1])/native[1:])>3.5)
    curvature = plane_curvature(chart,1)
    extra = lift@curvature
    prediction = np.array(einstein_density(qmatrix(exact_metric())),dtype=float)@curvature
    metric = np.array(metric_map(),dtype=float)
    assert max(abs(prediction))>.01
    errors = []
    for h in (.06,.03,.015):
        sample = plane_intervals(chart,star.a,star.b,h,1)+h*h*extra[star.types]
        force,_ = star.equations(sample)
        errors.append(max(abs(metric.T@force/h**2-prediction)))
    print('  scalar-flat wave with nonzero Ricci tensor, projected signal %.5g; errors %s'
          % (max(abs(prediction)),np.array(errors)),flush=True)
    assert 3.5<errors[-2]/errors[-1]<4.5
    for label,cosmological,field,sampler in (
        ('de Sitter',.9,np.zeros(4),lambda h:de_sitter_intervals(star.a,star.b,h,.3)),
        ('null scalar',0.,np.sqrt(2)*chart[0],lambda h:plane_intervals(chart,star.a,star.b,h,-1,-1))):
        errors,unbalanced = [],[]
        for h in (.06,.03,.015):
            d = sampler(h)
            def force(data):
                return star.equations(data)[0]+h*h*star.volume_matter_force(data,cosmological,field)
            adjust = np.zeros(15)
            adjust[10:] = np.linalg.solve(cell_block,-force(d)[10:])
            updated = d+adjust[star.types]
            errors.append(max(abs(force(updated))))
            unbalanced.append(max(abs(metric.T@star.equations(updated)[0]))/h**2)
        print(f'  {label}, sourced residuals {np.array(errors)}, omitted-source signal {unbalanced[-1]:.6g}')
        assert unbalanced[-1]>.01 and np.all(np.log2(np.array(errors[:-1])/errors[1:])>3.6)




def determinant_modes(entries,subset):
    """Exact Laurent coefficients of the selected five-edge Fourier Hessian."""
    slots = {idx:i for i,idx in enumerate(subset)}
    parts = defaultdict(dict)
    for (i,j,p),v in entries.items():
        if i in slots and j in slots:
            parts[slots[i],slots[j]][p] = v
    coeff = defaultdict(lambda:Q(0))
    for perm in permutations(range(len(slots))):
        sign = (-1)**sum(a>b for a,b in combinations(perm,2))
        terms = {(0,0,0,0):Q(sign)}
        for row,col in enumerate(perm):
            updated = defaultdict(lambda:Q(0))
            for u,a in terms.items():
                for v,b in parts[row,col].items():
                    updated[tuple(x+y for x,y in zip(u,v))] += a*b
            terms = updated
        for mode,v in terms.items():
            coeff[mode] += v
    return {p:v for p,v in coeff.items() if v}


def check_short_wavelength():
    coeff = determinant_modes(stencil(),range(10,15))
    by_frequency = defaultdict(lambda:Q(0))
    for mode,value in coeff.items():
        by_frequency[mode[3]] += value
    frequencies = {k for k,v in by_frequency.items() if v}
    assert frequencies=={-1,0,1} and by_frequency[1]==by_frequency[-1]
    root = -by_frequency[0]/(2*by_frequency[1])
    assert -1<root<0
    print('  five-direction Fourier determinant has an exact root at cos(k4) = %.12f'
          % float(sp.Rational(root)),flush=True)


if __name__=='__main__':
    check_plane(*check_consistency())
    check_short_wavelength()
