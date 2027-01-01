"""Reproduce the finite Airy colour tests. Run from the unifiedtheory root.

A link is computed from endpoints by polar decomposition. No precomputed
U(3) links enter the diamonds. This tests a candidate ambient transport
law, not the field equations of the OpenAI papers. Requires NumPy and SymPy.
"""
from itertools import combinations
from itertools import permutations
from functools import reduce
from collections import Counter
import json
import math
import numpy as np

N = np.array([1, 0], dtype=complex)
S = np.array([0, 1], dtype=complex)
I = np.eye(3, dtype=complex)
kron = np.kron
rng = np.random.default_rng(20261218)


def adj(a):
    return a.conj().T


def projector(a):
    return np.outer(a, a.conj())


def normalized(a):
    return a / np.linalg.norm(a)


def partner(a):
    return np.array([-a[1].conjugate(), a[0].conjugate()])


def direction():
    return normalized(rng.normal(size=2) + 1j*rng.normal(size=2))


def unitary(n):
    return np.linalg.qr(rng.normal(size=(n,n))+1j*rng.normal(size=(n,n)))[0]


def err(a,b):
    return float(np.linalg.norm(a-b))


def check(a,b,tol=1.e-11):
    e = err(a,b)
    if not e < tol:
        raise ArithmeticError((e,a,b))
    return e


def canonical_state():
    # A,B,C are ordered two-level systems. D records which one flipped.
    v = np.zeros((2,2,2,3), complex)
    for i in range(3):
        v[tuple(int(i == j) for j in range(3))+(i,)] = 1/math.sqrt(3)
    return v


def reduced(v, pair=(0,1)):
    a,b = pair
    f = v.transpose(a,b,3-a-b,3).reshape(4,6)
    return f @ adj(f)


def state_tests():
    v = canonical_state()
    jv = -v[::-1,::-1,::-1,:].conjugate()
    spin = (reduced(v)+reduced(jv))/2
    check(spin, np.diag([1,2,2,1])/6)
    check(adjoint_sum(v), 1/24)
    deviations = []
    for _ in range(60):
        a,b = direction()
        g = [unitary(2) for _ in range(3)]
        mixed = np.einsum('ip,jq,kr,pqrs->ijks', *g, a*v+b*jv)
        for l,r in combinations(range(3),2):
            u = kron(g[l],g[r])
            pred = u @ np.diag([abs(a)**2,1,1,abs(b)**2]) @ adj(u) / 3
            deviations.append(check(reduced(mixed,(l,r)),pred))
    return dict(full_spin_spectrum=np.linalg.eigvalsh(spin).real.tolist(),
                selected_spectrum=np.linalg.eigvalsh(reduced(v)).real.tolist(),
                moment_squared=adjoint_sum(v), pair_tests=len(deviations),
                max_pair_error=max(deviations))


def adjoint_sum(v):
    # Direct Pauli-correlation test of the paper's formula (D, 3.2).
    # The quaternionic partner of every term has the same minus sign.
    psi = np.stack([v,-v[::-1,::-1,::-1,:].conjugate()])/math.sqrt(2)
    p = [np.array(m,complex) for m in ([[0,1],[1,0]],[[0,-1j],[1j,0]],[[1,0],[0,-1]])]
    z = [2j*(np.outer(I[i],I[j])-np.outer(I[j],I[i])) for i,j in combinations(range(3),2)]
    def act(x,op,axis):
        return np.moveaxis(np.tensordot(op,x,axes=(1,axis)),0,axis)
    return float(sum(np.vdot(act(psi,x,0),act(psi,y,i)).real**2 for x in p
                     for i in range(1,5) for y in (p if i<4 else z))/8)


def frame(a,b):
    # Complement of the moving line a (x) b. The base has excluded line
    # 00, equivalent to the reference 11 after interchanging both bits.
    c,d = partner(a),partner(b)
    return np.column_stack([kron(c,b),kron(a,d),kron(c,d)])


def polar(m):
    u,s,vh = np.linalg.svd(m)
    if min(s)<1e-10:
        raise ValueError("singular overlap")
    return u @ vh


def walk(path, ambient=None, rotations=None):
    f = [frame(*x) for x in path]
    if rotations is not None:
        f = [u@b@v for (u,v),b in zip(rotations,f)]
    w = I
    line = 1.+0j
    for j,(p,q) in enumerate(zip(f,f[1:])):
        u = np.eye(4) if ambient is None else ambient[j]
        w = polar(adj(q) @ u @ p) @ w
        t = np.vdot(kron(*path[j+1]), u@kron(*path[j]))
        if abs(t)>1e-12:
            line *= t / abs(t)
    return w,line


def diamond(axis,b,theta):
    # Optional stem takes a spectator to b. Use a safe midpoint for the pole.
    stem = [N]
    if abs(b[0]) < .1:
        stem.append((N+S)/math.sqrt(2))
    stem.append(b)
    cycle = [N, (N+S)/math.sqrt(2), S, (N+np.exp(1j*theta)*S)/math.sqrt(2), N]
    track = [(N,x) for x in stem[:-1]] + [(x,b) for x in cycle]
    track += [(N,x) for x in reversed(stem[:-1])]
    return track if axis==0 else [(v,u) for u,v in track]


def phase(axis,b,theta):
    v = b[0]*I[:,axis]+b[1]*I[:,2]
    return I+(np.exp(1j*theta)-1)*projector(v)


def finite_tests():
    errors, dets, changes, locked, synth = [],[],[],[],[]
    for j in range(48):
        axis,b,theta = j%2, direction(), rng.uniform(-math.pi,math.pi)
        path = diamond(axis,b,theta)
        w,l = walk(path)
        errors.append(check(w,phase(axis,b,theta)))
        dets.append(check(l*np.linalg.det(w),1))
        # Passive local frame changes transform both projectors and ambient links.
        frames = [(kron(unitary(2),unitary(2)),unitary(3)) for _ in path]
        frames[-1] = frames[0]
        links = [v[0] @ adj(u[0]) for u,v in zip(frames,frames[1:])]
        changed,_ = walk(path,links,frames)
        changes.append(check(changed,adj(frames[0][1])@w@frames[0][1]))
        # If the ambient connection follows the local frames on this same
        # path, the projected loop is pure gauge and trivial.
        g = [kron(np.column_stack([a,partner(a)]),np.column_stack([b,partner(b)]))
             for a,b in path]
        links = [v@adj(u) for u,v in zip(g,g[1:])]
        ws,ls = walk(path,links)
        locked.append(max(check(ws,I),check(ls,1)))
        target = unitary(3)
        out = synthesize(target)
        synth.append(check(out,target))
    # The other orientation gives a conjugate connection. Complex conjugate
    # frames here are related to the partner by the fixed quaternionic unitary.
    other = [(partner(a),partner(b)) for a,b in path]
    anti = check(walk(other)[0],w.conj())
    # A single based diamond in each independent plane, with scalar phase i.
    w1 = walk(diamond(0, (N+S)/math.sqrt(2),math.pi/2))[0]
    w2 = walk(diamond(1, (N+S)/math.sqrt(2),math.pi/2))[0]
    comm = err(w1@w2,w2@w1)
    check(comm, math.sqrt(1.5))
    return dict(cases=len(errors),max_phase_error=max(errors),
                max_line_determinant_error=max(dets),max_covariance_error=max(changes),
                max_comoving_error=max(locked),conjugate_error=anti,
                max_synthesis_error=max(synth),commutator_frobenius=comm)


def synthesize(target):
    # Givens elimination in the basis order 0,2,1. Each inverse rotation
    # is synthesized with two phase diamonds in its spectral basis.
    t = target.copy()
    todo = []
    for i,j,col in [(2,1,0),(0,2,0),(2,1,2)]:
        a,b = t[i,col], t[j,col]
        if abs(b)<1e-14:
            continue
        r = math.hypot(abs(a),abs(b))
        rot = I.copy()
        rot[np.ix_([i,j],[i,j])] = np.array([[a.conjugate(),b.conjugate()],[-b,a]])/r
        t = rot @ t
        axis = min(i,j)
        block = adj(rot)[np.ix_([axis,2],[axis,2])]
        values,vecs = np.linalg.eig(block)
        for value,v in zip(values,vecs.T):
            todo.append(diamond(axis,normalized(v),np.angle(value)))
    check(t,np.diag(np.diag(t)))
    for j in range(3):
        todo.append(diamond(j if j<2 else 0, N if j<2 else S, np.angle(t[j,j])))
    result = I
    for path in reversed(todo):
        result = walk(path)[0] @ result
    return result


def ranks():
    def rank(mats):
        flat = np.array([m.ravel() for m in mats])
        return int(np.linalg.matrix_rank(np.hstack([flat.real,flat.imag]),tol=1e-10))
    # Direct curvature of a smooth product line at one point.
    basis = [I[0],1j*I[0],I[1],1j*I[1]]
    curv = [np.outer(a,b.conj())-np.outer(b,a.conj()) for a,b in combinations(basis,2)]
    check(max(np.linalg.norm(f@I[2]) for f in curv),0)
    # Finite differences using actual polar transport near identity.
    generators = []
    for axis,b in [(0,N),(1,N),(0,S),(0,N+S),(0,N+1j*S),(1,N+S),(1,N+1j*S)]:
        b = normalized(b)
        plus,minus = (walk(diamond(axis,b,t))[0] for t in (.3,-.3))
        generators.append((plus-minus)/(2*np.sin(.3)))
    comm = [a@b-b@a for a,b in combinations(generators,2)]
    analytic = generators+comm
    observed = [rank(curv),rank(generators),rank(analytic),
                rank([a-np.trace(a)*I/3 for a in analytic])]
    if observed != [4,7,9,8]:
        raise ArithmeticError(observed)
    return dict(zip(("local_curvature","phase_directions","with_brackets","traceless"),observed))


def curvature_tests():
    """Exact F_ij from derivatives of full rectangular embeddings at identity.

    All terms before normalization are Gaussian integers. Columns of B are
    orthogonal of squared norm d. Orthonormalizing has no effect on the normal
    derivative except the common factor d^(-1/2). Use d^2 F for integer ranks.
    """
    import sympy as sp
    from functools import reduce
    def tensor(xs):
        return reduce(sp.kronecker_product,xs)
    one = sp.eye(2)
    X,Y = sp.I*sp.Matrix([[0,1],[1,0]]), sp.Matrix([[0,1],[-1,0]])
    coords = list(range(3))
    generators = [tensor([g if j==i else one for j in coords]) for i in coords for g in [X,Y]]
    T = sp.eye(8)[:,[4,2,1]]
    def delete(k,eta):
        return tensor([one if j!=k else sp.Matrix([[1,eta]]) for j in coords])
    def curv(B,derivatives):
        d = (B.H * B)[0,0]
        if B.H*B != d*sp.eye(3) or d==0:
            raise ArithmeticError("bad base Gram")
        N0 = d*sp.eye(B.rows)-B*B.H
        R = []
        for i,j in combinations(range(len(derivatives)),2):
            a = derivatives[i].H*N0*derivatives[j]
            f = a-a.H
            # Real coordinates of d^2 F in the anti-Hermitian basis.
            R.append([f[q,q].as_real_imag()[1] for q in coords]+
                     [v for p,q in combinations(coords,2) for v in f[p,q].as_real_imag()])
        M = sp.Matrix(R)
        inds = list(M.T.rref()[1])
        traceless = M[:,3:].row_join(M[:,0]-M[:,1]).row_join(M[:,1]-M[:,2])
        out = dict(rank=len(inds),su3_rank=int(traceless.rank()),norm_squared=int(d))
        if len(inds)==9:
            minor = M[inds,:]
            out.update(basis_rows=inds,determinant=int(minor.det()),
                       integer_minor=[[int(n) for n in row] for row in minor.tolist()])
        return out

    # Tag kept intact: the rank-three subspace in the full three-qubit space.
    dt = [g*T for g in generators]
    out = dict(intact=curv(T,dt))
    # Fixed local analyzers. All plus, with separate ports or coherent direct sum.
    D = [delete(j,1) for j in coords]
    for name,ks in [('one',[0]),('two',[0,1]),('three',[0,1,2])]:
        A = sp.Matrix.vstack(*(D[j] for j in ks))
        out['fixed_'+name] = curv(A*T,[A*x for x in dt])
        # The analyzer co-rotates on the deleted bit only. The other two
        # physical qubits are in a fixed laboratory frame.
        derivatives = [sp.Matrix.vstack(*[D[j]*x if i//2!=j else sp.zeros(4,3)
                                         for j in ks]) for i,x in enumerate(dt)]
        out['registered_'+name] = curv(A*T,derivatives)
    # Equal incoherent access to both binary outcomes as orthogonal registers.
    A = sp.Matrix.vstack(*(delete(j,s) for j in coords for s in (1,-1)))
    out['both_outcomes'] = curv(A*T,[A*x for x in dt])
    return out


def symbolic_contrast():
    """Compute the minor directly from the metric of the eight-state space.
    u,v,w measure the three independent coherent analyzer strengths."""
    import sympy as s
    from functools import reduce
    X = s.Matrix([[0,1],[1,0]])
    Y = s.Matrix([[0,1],[-1,0]])
    def on(k,x):
        return reduce(s.kronecker_product,[x if j==k else s.eye(2) for j in range(3)])
    T = s.eye(8)[:,[4,2,1]]
    u,v,w = s.symbols('u v w',real=True)
    G = 3*s.eye(8)+u*on(0,X)+v*on(1,X)+w*on(2,X)
    if T.H*G*T != 3*s.eye(3):
        raise ArithmeticError("base Gram")
    R0 = 3*G-G*T*T.H*G
    ds = [on(k,x)*T for k in range(3) for x in (s.I*X,Y)]
    H = []
    raw = {}
    for i,j in combinations(range(6),2):
        a = ds[i].H*R0*ds[j]
        f = a-a.H
        raw[i,j] = f
        H.append([f[q,q].as_real_imag()[1] for q in range(3)]+
                 [z for p,q in combinations(range(3),2) for z in f[p,q].as_real_imag()])
    M = s.Matrix(H)
    J = M[[0,1,2,3,4,5,6,7,9],:]
    poly = s.factor(J.det(method='domain-ge'))
    q = 3*u**4+2*u*u*v*v-2*u*u*w*w-9*u*u-9*v**4+6*v*v*w*w+63*v*v+3*w**4-45*w*w-162
    if s.expand(poly-1024*u**3*v**4*w**7*q) != 0:
        raise ArithmeticError(str(poly))
    scalar = s.factor(poly.subs({v:u,w:u}))
    if s.expand(scalar-3072*u**14*(u**2-6)*(u**2+9)) != 0:
        raise ArithmeticError(str(scalar))
    ranks0 = [M.subs({u:1,v:1,w:0}).rank(),M.subs({u:1,v:0,w:0}).rank(),
              M.subs({u:0,v:0,w:0}).rank()]
    sub = {u:-s.Rational(1,2),v:-s.Rational(1,2),w:-s.Rational(1,2)}
    def restricted(keys):
        fs = [raw[i,j].subs(sub) for i,j in combinations(keys,2)]
        def rank(ms):
            flat = s.Matrix([list(f) for f in ms])
            return int(flat.applyfunc(s.re).row_join(flat.applyfunc(s.im)).rank())
        return [rank(fs),rank(fs+[a*b-b*a for a,b in combinations(fs,2)])]
    sectors = {str(keys):restricted(keys) for keys in
               [(1,3,5),(0,2,4),(0,1,2,3),(0,1,2,4),(0,1,3,5),(0,1,2,3,4,5)]}
    return dict(tangent_rank_then_with_brackets_at_minus_half=sectors,
                zeroing_third_symbolic=int(M.subs(w,0).rank()), independent=str(poly),equal=str(scalar),zeroing_one_two_three=ranks0,
                row_order=list(combinations(range(6),2)),minor_indices=[0,1,2,3,4,5,6,7,9],fixed_three_check=int(scalar.subs(u,1)))


def family_rank(n, shape=False):
    """Control for changing the number of initial directions. A raw
    single-flip space is available for *any* n. Use a shape weight or a unit contrast analyzer."""
    # Compute the full tangent matrix only on Hamming weights 0,1,2.
    # Higher weights vanish on T and dT. X flips one bit.
    states = [0]+[1<<j for j in range(n)]+[(1<<j)+(1<<k) for j,k in combinations(range(n),2)]
    T = np.eye(len(states))[:,1:1+n]
    G = n*np.eye(len(states))
    for i,a in enumerate(states):
        for j,b in enumerate(states):
            if a^b in states[1:n+1]:
                G[i,j] = 1
    if shape:
        layers = [bin(i).count('1') for i in states]
        G = np.diag([2**m+2**(n-m) for m in layers])
    D = []
    for j in range(n):
        a = np.eye(len(states))[:,[states.index((1<<k)^(1<<j)) for k in range(n)]]
        D.extend([1j*a, a*(2*np.eye(n)[j]-1)])
    R0 = (T.T@G@T)[0,0]*G-G@T@T.T@G
    F = []
    for s,t in combinations(D,2):
        f = adj(s)@R0@t
        F.append((f-adj(f)).ravel())
    F = np.array(F)
    return int(np.linalg.matrix_rank(np.column_stack([F.real,F.imag]),tol=1e-9))


def branching():
    """Exact SU(2)^4 multiplicities. Tuples list irrep dimensions, not spins."""
    from itertools import product
    def cg(v,s):
        return Counter(z for x in v for y in s for z in
                       product(*(range(abs(a-b)+1,a+b,2) for a,b in zip(x,y))))
    def dim(h):
        return sum(n*math.prod(t) for t,n in h.items())
    v7 = [(3,1,1,1),(1,1,2,2)]
    v3 = [(1,3,1,1)]
    s = [(2,2,2,1),(2,2,1,2)]
    w = (2,2,2,3)
    kernel = cg(v7+v3,s)
    kernel.subtract(s)
    sector = cg(v7,s)
    sector.subtract(s)
    assert min(kernel.values())>=0 and min(sector.values())>=0
    assert (dim(kernel),dim(sector),kernel[w],sector[w]) == (144,96,1,1)
    q = [-1,-1,-1,0]
    return dict(gamma_traceless={str(k):n for k,n in sorted(kernel.items()) if n},
                W_in_144=kernel[w], W_in_48_times_2=sector[w], W_in_16=s.count(w),
                q=q,real_vector_p1=-4*sum(q[:2])-2*sum(q[2:]),
                vertical_metric_bundle_p1=0, index=-12-4*sum(q[:3])-24*q[3])


def volume_symbolic():
    """Pull directly from the cube inclusion order. No floating-point ranks."""
    import sympy as s
    past = [sum((j & i)==j for j in range(8)) for i in range(8)]
    future = [sum((j & i)==i for j in range(8)) for i in range(8)]
    shape = [(x+y)//3 for x,y in zip(past,future)]
    assert sum(past)==sum(future)==27 and shape==[3,2,2,2,2,2,2,3]
    a,b,c,d = s.symbols("a b c d",positive=True)
    G = s.diag(a,b,b,c,b,c,c,d)
    ds = [reduce(s.kronecker_product,[x if j==k else s.eye(2) for j in range(3)])*
          s.eye(8)[:,[4,2,1]] for k in range(3) for x in
          [s.I*s.Matrix([[0,1],[1,0]]),s.Matrix([[0,1],[-1,0]])]]
    H,raw = [],{}
    for i,j in combinations(range(6),2):
        # dT lies in layers 0 and 2, G diagonal. No tangential component.
        z = ds[i].H*G*ds[j]
        f = z-z.H  # b times the normalized curvature
        raw[i,j] = f
        H.append([f[q,q].as_real_imag()[1] for q in range(3)]+
                 [z for p,q in combinations(range(3),2) for z in f[p,q].as_real_imag()])
    M=s.Matrix(H)
    inds=[0,1,2,3,4,9,10,11,14]
    poly=s.factor(M[inds,:].det())
    assert s.expand(poly-8*(a-2*c)*(a-c)**6*(a+c)**2)==0
    def specialize(v):
        m=M.subs({a:v[0],c:v[2]})
        return dict(layers=v,rank=int(m.rank()),minor=int(m[inds,:].det()),
                    traceless_rank=int(m[:,3:].row_join(m[:,0]-m[:,1]).row_join(m[:,1]-m[:,2]).rank()))
    profiles = {key:specialize(w) for key,w in [
        ('shape',[3,2,2,3]),('uniform',[1,1,1,1]),('past',[1,2,4,8]),
        ('future',[8,4,2,1]),('future_covers_plus_self',[4,3,2,1])]}
    assert profiles['shape']['minor']==-200 and profiles['uniform']['rank']==3
    def lie_rank(keys):
        fs = [raw[i,j].subs({a:3,c:2}) for i,j in combinations(keys,2)]
        def rank(ms):
            flat = s.Matrix([list(f) for f in ms])
            return int(flat.applyfunc(s.re).row_join(flat.applyfunc(s.im)).rank())
        return [rank(fs),rank(fs+[p*q-q*p for p,q in combinations(fs,2)])]
    tests={str(k):lie_rank(k) for k in [(1,3,5),(0,2,4),(0,1,2,3),(0,1,2,4),(0,1,3,5),
                                       (0,1,2,3,4,5)]}
    # Four symmetric tangent directions. The clock is the same imaginary
    # flip on each bit. The three real spatial flips are permutation related.
    def four_controls(avec):
        def pair(i,j):
            if i==j: return s.zeros(3)
            return (raw[i,j] if i<j else -raw[j,i]).subs({a:3,c:2})
        fs = [pair(i,j) for i,j in combinations([1,3,5],2)]
        fs += [sum((h*pair(i,j) for h,i in zip(avec,[0,2,4])),s.zeros(3)) for j in (1,3,5)]
        def rank(ms):
            flat = s.Matrix([list(f) for f in ms])
            return int(flat.applyfunc(s.re).row_join(flat.applyfunc(s.im)).rank())
        return [rank(fs),rank(fs+[p*q-q*p for p,q in combinations(fs,2)])]
    tests['symmetric_clock_plus_3_real']=four_controls([1,1,1])
    tests['no_clock_3_real']=four_controls([0,0,0])
    return dict(inclusive_past=past,inclusive_future=future,shape_times_18=shape,
                scaled_minor=str(poly),minor_indices=inds,profiles=profiles,
                shape_tangent_rank_and_first_brackets=tests)


T = np.eye(8)[:,[4,2,1]]
LAYER = np.array([bin(i).count('1') for i in range(8)])
SHAPE = np.diag([3.,2.,2.,2.,2.,2.,2.,3.])
ROOT = np.sqrt(SHAPE/2)
X1 = np.array([[0,1j],[1j,0]])
Y1 = np.array([[0,1],[-1,0]],complex)


def rotate(params):
    def local(x,y):
        r=math.hypot(x,y)
        return np.cos(r)*np.eye(2)+np.sinc(r/np.pi)*(x*X1+y*Y1)
    return reduce(kron,[local(*p) for p in np.asarray(params).reshape(3,2)])


def band(r,root=ROOT):
    z=root@r@T
    u,s,vh = np.linalg.svd(z,full_matrices=False)
    if min(s)<1.e-9:
        raise ValueError("band lost dimension")
    return u@vh


def volume_tests():
    rng2=np.random.default_rng(381)
    inv=np.linalg.inv(ROOT)
    gaps,checks,symmetry=[],[],[]
    for _ in range(80):
        r=rotate(rng2.normal(size=6))
        f=band(r)
        h=inv@r@np.diag((LAYER-1)**2)@adj(r)@inv
        vals=np.linalg.eigvalsh(h)
        checks.extend([check(h@f,np.zeros((8,3))),check(vals[:3],np.zeros(3))])
        gaps.append(float(vals[3]))
        # Simultaneously permute bit labels, control axes and colour labels.
        for perm in permutations(range(3)):
            p=np.eye(8).reshape(2,2,2,8).transpose(*perm,3).reshape(8,8)
            q=T.T@p@T
            symmetry.append(check(band(p@r@p.T),p@f@q.T))
    assert min(gaps)>=2/3-1e-12
    # A small oriented square, using four actual polar links. Compare
    # minus the anti-Hermitian part with the projector-curvature convention.
    d=[reduce(kron,[k if i==j else np.eye(2) for j in range(3)])@T
       for i in range(3) for k in (X1,Y1)]
    diffs={}
    for h in (.04,.02,.01,.005):
        errs=[]
        for i,j in combinations(range(6),2):
            z=(adj(d[i])@SHAPE@d[j])/2
            f=z-adj(z)
            e,t=np.eye(6)[i]*h/2,np.eye(6)[j]*h/2
            fs=[band(rotate(x)) for x in (-e-t,e-t,e+t,-e+t,-e-t)]
            w=I
            for p,q in zip(fs,fs[1:]):
                w=polar(adj(q)@p)@w
            errs.append(err(-(w-adj(w))/(2*h*h),f))
        diffs[str(h)]=max(errs)
    assert diffs['0.005']<0.0004 and diffs['0.005']<diffs['0.04']/50
    return dict(parent_trials=len(gaps),min_sample_gap=min(gaps),gap_bound=2/3,
                max_zero_error=max(checks),permutation_checks=len(symmetry),
                max_permutation_error=max(symmetry),polar_curvature_max_error=diffs)


def walk_from_volume():
    """Three-colour version of the repo's spin-controlled spatial step.
    All links are polar factors from the four-parameter family. Only the
    passive covariance check takes arbitrary local U(3) changes of frame.
    """
    from gauge_walk_audit import lattice, PLUS
    sites, shifts = lattice(3)
    count = len(sites)
    plus = [np.array(p, complex) for p in PLUS]
    def at(x,t):
        space = [.32*math.sin(2*math.pi*j/3) for j in x]
        return band(rotate([z for y in space for z in (.17*t,y)]))
    fs = [[at(x,t) for x in sites] for t in (0,1)]
    neighbors = [np.argsort(p) for p in shifts]
    def build(f):
        links = [[polar(adj(f[0][x])@f[0][src]) for x,src in enumerate(p)] for p in neighbors]
        time = [polar(adj(b)@a) for a,b in zip(*f)]
        return links,time
    def blocks(p,ls):
        v=np.zeros((3*count,3*count),complex)
        for src,dst in enumerate(p):
            v[3*dst:3*dst+3,3*src:3*src+3]=ls[dst]
        return v
    def diag(ls):
        return kron(np.eye(2),blocks(range(count),ls))
    def assemble(f):
        ls,temp=build(f)
        out=np.eye(6*count)
        for p,shift,local in zip(plus,shifts,ls):
            link=blocks(shift,local)
            out=(kron(p,link)+kron(np.eye(2)-p,adj(link)))@out
        return diag(temp)@out,ls
    step,ls=assemble(fs)
    us=[[unitary(3) for _ in sites] for t in (0,1)]
    rotated=[[b@adj(u) for b,u in zip(f,g)] for f,g in zip(fs,us)]
    other,_=assemble(rotated)
    cov=check(other,diag(us[1])@step@adj(diag(us[0])))
    uerr=check(adj(step)@step,np.eye(6*count))
    def loop(i,j):
        a,b=shifts[i][0],shifts[j][0]
        c=shifts[j][a]
        return adj(ls[j][b])@adj(ls[i][c])@ls[j][c]@ls[i][a]
    f,g = loop(0,1),loop(1,2)
    residual=err(f@g,g@f)
    assert residual>1e-5
    return dict(lattice=[3]*3,dimension=6*count,unitarity=uerr,spacetime_covariance=cov,
                spatial_plaquette_defect=err(f,I),two_plaquette_commutator=residual)



def metric_and_flux():
    """Check coordinate-change control and determinant line on one CP1."""
    inv=np.linalg.inv(ROOT)
    errs=[]
    for k in range(36):
        r=rotate(np.sin(np.arange(6)+1.117*k))
        rg=inv@r@ROOT
        errs += [check(adj(rg)@SHAPE@rg,SHAPE),
                 check(band(rg),r@T)]
    # Forward links are future-bra times past-ket. For a polar overlap
    # the determinant phase equals that of the original overlap.
    def sphere(nt,root):
        np_ = 2*nt
        def at(t,j):
            q=t*math.pi/(2*nt)
            a=math.cos(q)*N+np.exp(2j*math.pi*j/np_)*math.sin(q)*S
            r=kron(np.column_stack([a,partner(a)]),np.eye(4))
            return band(r,root)
        mesh=[[at(t,j) for j in range(np_)] for t in range(nt+1)]
        def link(p,q):
            m=adj(q)@p
            d=m[0,0]*(m[1,1]*m[2,2]-m[1,2]*m[2,1])-m[0,1]*(m[1,0]*m[2,2]-m[1,2]*m[2,0])+m[0,2]*(m[1,0]*m[2,1]-m[1,1]*m[2,0])
            if abs(d)<1.e-10:
                raise ArithmeticError("singular plaquette")
            return d/abs(d)
        angles=[]
        for t in range(nt):
            for j in range(np_):
                p,q=mesh[t][j-1],mesh[t+1][j-1]
                r,s=mesh[t+1][j],mesh[t][j]
                angles.append(float(np.angle(link(p,q)*link(q,r)*link(r,s)*link(s,p))))
        n=math.fsum(angles)/(2*math.pi)
        check(n,-1)
        return dict(degree=n,max_abs_plaquette_phase=max(map(abs,angles)))
    return dict(changed_metric_defect=max(errs),
                determinant_on_one_sphere={label:{str(nt):sphere(nt,root) for nt in (6,12,24)}
                                           for label,root in [('shape',ROOT),('uniform',np.eye(8))]})


def orientation_clock():
    """Distinguish a diagonal phase from a possible phase/shift commutator."""
    import sympy as s
    y=s.Matrix([[0,1],[-1,0]])
    yy=[reduce(s.kronecker_product,[y if j==k else s.eye(2) for j in range(3)]) for k in range(3)]
    ys=sum(yy,s.zeros(8))
    t=s.eye(8)[:,[4,2,1]]
    def oriented(n):
        return s.I*s.diag(*[s.Rational(2**bin(i).count('1')-2**(n-bin(i).count('1')),2*3**n)
                            for i in range(2**n)])
    local=3*(y*oriented(1)-oriented(1)*y)
    assert local == s.I*s.Matrix([[0,1],[1,0]])
    cx=sum([reduce(s.kronecker_product,[local if j==k else s.eye(2) for j in range(3)])
            for k in range(3)],s.zeros(8))
    cz=oriented(3)
    grad=54*(ys*cz-cz*ys)
    assert [grad[i,j] for i,j in [(0,1),(1,3),(3,7)]] == [5*s.I,4*s.I,5*s.I]
    def test(g,clock):
        q=s.eye(8)-t*t.T
        ds=[q*k*t for k in [clock]+yy]
        fs=[]
        for r,v in combinations(ds,2):
            f=r.H*g*v
            fs.append(f-f.H)
        def rank(ms):
            m=s.Matrix([list(f) for f in ms])
            return int(m.applyfunc(s.re).row_join(m.applyfunc(s.im)).rank())
        def brackets(ms): return ms+[x*y-y*x for x,y in combinations(ms,2)]
        first=brackets(fs)
        return [rank(fs),rank(first),rank(first+[x*y-y*x for x in fs for y in first])]
    result={}
    for name,g in [('shape',s.diag(3,2,2,2,2,2,2,3)),('uniform',s.eye(8))]:
        result[name]={key:test(g,c) for key,c in [('phase_alone',cz),('edge_commutator',cx),
                                                 ('cube_commutator',grad)]}
    assert result['shape']==dict(phase_alone=[3,3,3],edge_commutator=[6,9,9],cube_commutator=[6,9,9])
    assert result['uniform']==dict(phase_alone=[0,0,0],edge_commutator=[3,3,3],cube_commutator=[3,6,9])
    return result


def main():
    import sympy
    out = dict(scope="Finite candidate under an added physical band and control law. No field dynamics.",
               seed=20261218,numpy=np.__version__,sympy=sympy.__version__,
               branching=branching(), canonical=state_tests(), shape=volume_symbolic(),
               band=volume_tests(),weyl_walk=walk_from_volume(),metric_control=metric_and_flux(),
               orientation_clock_ranks=orientation_clock(),
               pair_diamonds=finite_tests(),pair_ranks=ranks(),analyzer_controls=curvature_tests(),
               analyzer_symbolic=symbolic_contrast(),
               shape_dimension_control={str(n):family_rank(n,True) for n in range(2,9)},
               analyzer_dimension_control={str(n):family_rank(n) for n in range(2,9)})
    assert out['shape']['shape_tangent_rank_and_first_brackets']['symmetric_clock_plus_3_real']==[6,9]
    assert out['analyzer_symbolic']['fixed_three_check']==-153600
    assert list(out['shape_dimension_control'].values()) == [1,9,16,25,36,49,64]
    print(json.dumps(out,indent=2))


if __name__=="__main__":
    main()
