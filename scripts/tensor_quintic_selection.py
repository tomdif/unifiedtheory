"""Infer the spin Hamiltonian's fifth-order repair from forbidden scattering channels."""

from fractions import Fraction
from itertools import combinations

import numpy as np
from flint import nmod
from sympy import GF

from reduced_tensor_hamiltonian_audit import christoffel_lower
from tensor_five_graviton import ExactWaveCoefficients, polynomial_energy, reduced_energy, second_order, spatial_row_terms
from tensor_quartic_exchange import cubic_source_twice


LABELS = ('C14','C23','A1C13','A1C22','A2C12','A3C11','original spatial',
          'longitudinal','NT R3','NV R3','NT DK','NV DK','TT gradients','TV gradients','VV gradients')
GEOMETRIC = tuple(map(Fraction,('-1','-1','-1','-1/2','-1','-1/2','-1','-1/3',
                                '3/8','-1/8','-1/16','-1/16','-7/8','-3/4','1/8')))


def component_rows(w,q,p):
    def at_degree(a,n):
        other = a.copy()
        other[np.array(w.degrees)!=n] = w.imaginary*0
        return other

    def norm(a,b):
        return w.product('si,si->',a.reshape(w.count,-1),b.reshape(w.count,-1))

    def newton(f):
        g = w.zeros()
        pairs = np.array(w.degrees)==2
        g[pairs] = f[pairs]/np.sum(w.k[pairs]**2,axis=1)
        return g

    D = w.grad(q)
    metric,inverse = w.matrix_exp(2*q),w.matrix_exp(-2*q)
    connection = w.product('skl,slij->kij',inverse,christoffel_lower(w.grad(metric)))
    def pair(a,b):
        return w.product('skil,sljk->ij',a,b)

    def bulk(i,j,k):
        return norm(at_degree(inverse,i),pair(at_degree(connection,j),at_degree(connection,k)))[-1]

    cols = [bulk(*ijk) for ijk in ((0,1,4),(0,2,3),(1,1,3),(1,2,2),(2,1,2),(3,1,1))]
    K,_,cross = spatial_row_terms(w,q,D)
    DK = norm(D,K)
    nt,nv = newton(norm(p,p)),newton(norm(D,D))
    old_spatial = cross[-1]
    residual = w.einsum('sj,sij->si',w.k,w.commute(q,p))*w.imaginary-w.product('sab,siab->i',p,D)
    y2 = w.zeros(3,3)
    for mask in range(1,w.count-1):
        if w.degrees[mask]==2:
            y2[mask] = w.longitudinal_response(w.k[mask],residual[mask])
    vector = norm(y2,w.commute(q,w.commute(q,p)))[-1]
    V = w.product('sij,skij->k',inverse,connection)
    R3 = at_degree(norm(inverse,pair(connection,connection))+w.einsum('sk,sk->s',w.k,V)*w.imaginary,3)
    def deriv(f,g):
        return norm(w.grad(f),w.product('sij,sj->i',q,w.grad(g)))[-1]
    return cols+[old_spatial,vector,norm(nt,R3)[-1],norm(nv,R3)[-1],norm(nt,DK)[-1],
                 norm(nv,DK)[-1],deriv(nt,nt),deriv(nt,nv),deriv(nv,nv)]


def kinematics(field,imaginary,seed,soft=None):
    # Rational complex null momenta: choose all dotted spinors, then solve
    # momentum conservation for the final two undotted spinors, componentwise.
    rng = np.random.default_rng(seed)
    def draw(n):
        return np.array([[field(int(v)) for v in row] for row in rng.integers(-9,10,(n,2))],dtype=object)
    dotted = draw(5)
    directions = draw(3)
    first = directions.copy()
    if soft is not None:
        first[2] = first[2]*soft
    determinant = lambda a,b: a[0]*b[1]-a[1]*b[0]
    divisor = determinant(*dotted[-2:])
    if not divisor:
        raise ZeroDivisionError
    rhs = -first.T@dotted[:3]
    fourth = [determinant(v,dotted[-1])/divisor for v in rhs]
    fifth = [determinant(dotted[-2],v)/divisor for v in rhs]
    undotted = np.vstack([first,fourth,fifth])
    waves = []
    for lam,dot in zip(undotted,dotted):
        a,b,c,d = np.outer(lam,dot).ravel()
        waves.append([(a+d)/2,(b+c)/2,(c-b)/(2*imaginary),(a-d)/2])
    w = ExactWaveCoefficients(np.array(waves,dtype=object),imaginary)
    assert np.all(w.momenta[-1]==field(0))
    if soft is not None:
        pairs = np.array(w.degrees)==2
        if any(not (k@k) for k in w.k[pairs]):
            raise ZeroDivisionError
        undotted[2] = directions[2]
        return w,undotted,dotted
    if any(not (k@k) for k in w.k[1:-1]) or any(not v[0] for v in waves):
        raise ZeroDivisionError
    for i,j in combinations(range(5),2):
        t = w.momenta[(1<<i)|(1<<j)]
        if t[0]**2==t[1:]@t[1:]:
            raise ZeroDivisionError
    return w,undotted,dotted


def regular_soft_amplitude(field,imaginary,seed,t,negative):
    """t times the original amplitude, extending regularly to t=0."""
    w,lam,dotted = kinematics(field,imaginary,seed,soft=t)
    tensors = polarizations(w,lam,dotted,negative)
    m = np.outer(lam[2],dotted[2])
    ray_e = (m[0,0]+m[1,1])/2
    ray_k = np.array([(m[0,1]+m[1,0])/2,(m[1,0]-m[0,1])/(2*imaginary),(m[0,0]-m[1,1])/2])
    q = w.zeros(3,3)
    for i,e in enumerate(tensors):
        q[1<<i] = t*e if i==2 else e
    for i,j in combinations(range(5),2):
        a,b = 1<<i,1<<j
        mask = a|b
        energy,k = w.momenta[mask,0],w.k[mask]
        projector = np.eye(3,dtype=int)-np.outer(k,k)/(k@k)
        source = cubic_source_twice(w.k[a],w.k[b],tensors[i],tensors[j])/2
        transverse = projector@source@projector
        transverse -= projector*np.trace(transverse)/2
        if 2 in (i,j):
            hard = b if i==2 else a
            denominator = 2*(ray_k@w.k[hard]-ray_e*w.momenta[hard,0])
        else:
            denominator = k@k-energy**2
        q[mask] = -transverse/denominator
    p = -w.momenta[:,0,None,None]*q*imaginary
    return -polynomial_energy(w,q,p,integrated_five=True)[-1]


def check_soft_selection(prime):
    field = GF(prime)
    def large(value):
        return nmod(value,prime**2)
    i0 = next(i for i in range(2,prime) if i*i%prime==prime-1)
    lift = large((i0-(i0*i0+1)*pow(2*i0,-1,prime**2))%prime**2)
    assert lift*lift==-large(1)
    rows,rhs = [],[]
    for seed in (7,8,9):
        w,lam,dotted = kinematics(field,field(i0),seed,soft=field(0))
        for negative in ((),(0,),(1,),(2,),(3,),(4,)):
            tensors = polarizations(w,lam,dotted,negative)
            q = w.zeros(3,3)
            for i,e in enumerate(tensors):
                q[1<<i] = e
            p = -w.momenta[:,0,None,None]*q*field(i0)
            rows.append(list(map(int,component_rows(w,q,p))))
            base = regular_soft_amplitude(large,lift,seed,large(0),negative)
            offset = regular_soft_amplitude(large,lift,seed,large(prime),negative)
            assert base==0
            increment = int(offset-base)
            assert increment%prime==0
            rhs.append(increment//prime)
    pivots,_ = solve_mod(rows,rhs,prime)
    assert len(pivots)==14 and 3 not in pivots
    coefficients = np.array([int(field(c.numerator)/field(c.denominator)) for c in GEOMETRIC])
    assert np.all((np.array(rows)@coefficients-rhs)%prime==0)
    print('Soft-only raw spin amplitudes: rank 14, all 18 finite parts reproduce the geometric repair; first six',rhs[:6])


def polarizations(w,lam,dotted,negative):
    result = []
    ref = np.array([w.imaginary*0+1,w.imaginary*0+3],dtype=object)
    for i,(a,b) in enumerate(zip(lam,dotted)):
        mat = np.outer(a,ref) if i in negative else np.outer(ref,b)
        # The null direction remains meaningful at zero frequency. Use the
        # unscaled spinors on the soft leg to fix its transverse polarization.
        m = np.outer(a,b)
        e,kx,ky,kz = (m[0,0]+m[1,1])/2,(m[0,1]+m[1,0])/2,(m[1,0]-m[0,1])/(2*w.imaginary),(m[0,0]-m[1,1])/2
        x,y,z = (mat[0,1]+mat[1,0])/2,(mat[1,0]-mat[0,1])/(2*w.imaginary),(mat[0,0]-mat[1,1])/2
        k = np.array([kx,ky,kz])
        v = np.array([x,y,z])-np.trace(mat)*k/(2*e)
        if all(x==0 for x in v):
            raise ZeroDivisionError
        assert v@k==v@v==0
        result.append(np.outer(v,v))
    return result


def sample(w,tensors):
    q,p = second_order(w,tensors)
    old_amplitude = -polynomial_energy(w,q,p)[-1]
    linear = np.array(w.degrees)==1
    qs,ps = w.zeros(3,3),w.zeros(3,3)
    qs[linear],ps[linear] = q[linear],p[linear]
    return component_rows(w,qs,ps),old_amplitude,q,p


def solve_mod(rows,rhs,prime):
    a = np.column_stack((rows,rhs)).astype(np.int64)%prime
    pivots = []
    for j in range(len(LABELS)):
        r = len(pivots)
        candidates = np.flatnonzero(a[r:,j])
        if not len(candidates):
            continue
        i = r+candidates[0]
        a[[i,r]] = a[[r,i]]
        row = a[r]*pow(int(a[r,j]),-1,prime)%prime
        a = (a-a[:,j,None]*row)%prime
        a[r] = row
        pivots.append(j)
    assert not a[len(pivots):,-1].any()
    return pivots,a[:len(pivots)]


def check_pointwise_null():
    # Diagonalize tracefree h by a rotation. The remaining identity is
    # cubic in its eigenvalues and quadratic in the tracefree metric jets.
    base = [np.diag([1,0,-1]),np.diag([0,1,-1])]
    for i,j in combinations(range(3),2):
        e = np.zeros((3,3),dtype=np.int64)
        e[i,j] = e[j,i] = 1
        base.append(e)
    jets = np.array([axis[:,None,None]*m for axis in np.eye(3,dtype=np.int64) for m in base])
    tests = np.array([*jets,*(x+y for x,y in combinations(jets,2))])
    def twice_lower(d):
        return d.swapaxes(-3,-2)+d.transpose(0,2,3,1)-d
    def raise_index(h,c):
        return np.einsum('kl,nlij->nkij',h,c)
    for v in range(4):
        h = np.diag([1,v,-1-v])
        c1 = twice_lower(tests)
        l2 = twice_lower(h@tests+tests@h)
        c2 = l2-2*raise_index(h,c1)  # 4 C_2
        c3 = twice_lower(h@h@tests+h@tests@h+tests@h@h)-3*raise_index(h,l2)+3*raise_index(h@h,c1)  # 12 C_3
        first = np.einsum('nkil,nlik->n',c2,c3)
        second = np.einsum('ij,nkil,nljk->n',h,c2,c2)
        assert np.all(2*first==3*second)
    print('Pointwise curvature redundancy: all 480 integer interpolation and polarization tests vanish.')


def main():
    prime = 1009
    field = GF(prime)
    imaginary = field(469)
    coeff = [field(c.numerator)/field(c.denominator) for c in GEOMETRIC]
    rows,rhs = [],[]
    for seed in range(7,60):
        try:
            w,lam,dotted = kinematics(field,imaginary,seed)
            polar = [polarizations(w,lam,dotted,n) for n in ((),(0,),(1,),(2,),(3,),(4,))]
        except ZeroDivisionError:
            continue
        for tensors in polar:
            cols,amplitude,_,_ = sample(w,tensors)
            assert sum(c*v for c,v in zip(coeff,cols))==amplitude, (seed,amplitude,cols)
            rows.append(list(map(int,cols)))
            rhs.append(int(amplitude))
        pivots,_ = solve_mod(rows,rhs,prime)
        print(f'{len(rows)} vanishing channels, rank {len(pivots)}, seed {seed}',flush=True)
        if len(rows)>=36:
            break
    assert len(pivots)==14 and 3 not in pivots
    assert np.all((2*np.array(rows)[:,1]+np.array(rows)[:,3])%prime==0)
    check_pointwise_null()
    check_soft_selection(prime)
    for negative in ((0,1),(1,3),(0,2,4)):
        tensors = polarizations(w,lam,dotted,negative)
        cols,amplitude,q,p = sample(w,tensors)
        repaired = amplitude-sum(c*v for c,v in zip(coeff,cols))
        assert repaired==-reduced_energy(w,q,p)[-1]
    print('Three independent allowed-helicity comparisons agree in the exact field.')


if __name__=='__main__':
    main()
