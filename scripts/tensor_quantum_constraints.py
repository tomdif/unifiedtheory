"""Nonlinear quantum constraint bands, the transverse shifts, and a local Clifford encoding."""

from itertools import combinations

import numpy as np
import sympy as sp
from scipy import linalg, sparse

from holomorphic_tensor_phase_audit import finite_operators


def check_adapted_variables():
    u, v, w, n, a, b = sp.symbols("u v w n a b", nonzero=True)
    g = sp.Matrix([[u, v], [v, w]])
    shift = sp.Matrix([a, b])
    ga = g*shift
    metric = g.row_join(ga).col_join(ga.T.row_join(sp.Matrix([[n*n+(shift.T*ga)[0]]])))
    p1, p2, p3, j1, j2, s = sp.symbols("p1 p2 p3 j1 j2 s")
    pi = sp.Matrix([[p1, p2, j1], [p2, p3, j2], [j1, j2, s]])
    j = sp.Matrix([j1, j2])
    pg = pi[:2, :2] + j*shift.T + shift*j.T + s*shift*shift.T
    pa = 2*g*(j+s*shift)
    pn = 2*n*s
    for coordinate, momentum in zip((u,v,w,a,b,n), (pg[0,0],2*pg[0,1],pg[1,1],pa[0],pa[1],pn)):
        assert sp.expand((pi*metric.diff(coordinate)).trace()-momentum) == 0
    trace = (g*pg).trace() + n*pn/2
    assert sp.expand((metric*pi).trace()-trace) == 0
    kinetic = (g*pg*g*pg).trace() + n**2*(pa.T*g.inv()*pa)[0]/2 + (n*pn/2)**2
    assert sp.cancel((metric*pi*metric*pi).trace()-kinetic) == 0
    assert sp.expand(metric.det()-n*n*g.det()) == 0
    print("Plane metric: exact cotangent map, determinant, trace and nonlinear kinetic identity.")


def check_vector_kernel():
    capacity = 2
    states, ann = finite_operators(12, 6, capacity, 2*capacity)
    rest_states, rest_ann = finite_operators(8, 4, capacity, 2*capacity)
    state_index = {state: i for i, state in enumerate(states)}
    inside = [state_index[(0,0)+tuple(s[:4])+(0,0)+tuple(s[4:])] for s in rest_states]
    outside = np.setdiff1d(np.arange(len(states)), inside)
    difference = np.array([[1.,-1.], [0.,1.]])  # one fixed boundary value
    rows = [difference[i,0]*ann[a]+difference[i,1]*ann[6+a] for i in range(2) for a in (0,1)]
    penalty = sum(row.T@row for row in rows)
    assert penalty[:, inside].nnz == 0
    low = linalg.eigvalsh(penalty[outside][:,outside].toarray(), subset_by_index=[0,0])[0]
    lower_bound = min(linalg.svdvals(difference))**2/capacity
    assert low >= lower_bound-1e-12
    for actual, reduced in zip((ann[i] for i in (2,3,4,5,8,9,10,11)), rest_ann):
        assert actual[outside][:, inside].nnz == actual[inside][:, outside].nnz == 0
        assert (actual[inside][:, inside]-reduced).nnz == 0
    assert len(states) == 784 and len(inside) == 225
    print(f"Actual spins: {len(inside)} of {len(states)} in vector kernel, complement gap {low:.9f}.")


def check_chiral_graph():
    # A rectangular Hermite section has the same free chiral index as the
    # oscillator. This tests the graph proof independently of finite spin doublons.
    n = 9
    lower = np.diag(np.sqrt(np.arange(1, n+1)), 1)
    x = (lower+lower.T)/np.sqrt(2)
    p = (lower-lower.T)/(1j*np.sqrt(2))
    sx, sz = np.array([[0,1],[1,0]]), np.diag([1,-1])
    a0 = np.kron(np.sqrt(2)*lower[:n], np.eye(2))
    v = 0.19*(np.kron(linalg.sinm(x)[:n], sx)+1j*np.kron(linalg.cosm(p/2)[:n], sz))
    a = a0+v
    lift = np.vstack((np.eye(2), -linalg.solve(a[:,2:], v[:,:2])))
    evals, evecs = linalg.eigh(lift.conj().T@lift)
    embedding = lift @ ((evecs / np.sqrt(evals)) @ evecs.conj().T)
    assert linalg.norm(a@embedding) < 1e-13
    gap = min(linalg.svdvals(a))
    bound = np.sqrt(2)-linalg.norm(v,2)
    assert gap >= bound and bound > 0
    slow = np.kron(np.eye(n+1), np.eye(2)+0.5*sx+0.3*sz)
    effective = embedding.conj().T@slow@embedding
    vector = np.array([0.6,0.8j])
    ref = embedding@linalg.expm(-1j*effective)@vector
    errors = []
    for b in (16,64,256):
        energies, basis = linalg.eigh(b*(a.conj().T@a)/2+slow)
        evolved = basis@(np.exp(-1j*energies)*(basis.conj().T@(embedding@vector)))
        errors.append(linalg.norm(evolved-ref))
    assert errors[-1] < errors[0]/5 and errors[-1] < 0.002
    print(f"Noncommuting rows: two exact graph states, gap singular value {gap:.6f}, lower bound {bound:.6f}.")
    print("Full unitary errors against compressed motion:", *(f"{e:.6g}" for e in errors))


def check_joint_cap():
    capacity = 2
    states, ann = finite_operators(6,6,capacity,capacity)
    masks = range(16)
    fermions = []
    for j in range(4):
        lowering = np.zeros((16,16))
        for m in masks:
            if m & (1 << j):
                sign = (-1)**bin(m & ((1 << j)-1)).count('1')
                lowering[m ^ (1 << j),m] = sign
        fermions.append(lowering)
    gamma = [g for f in fermions for g in (f+f.T, -1j*(f-f.T))]
    x = [(a+a.T).toarray()/np.sqrt(2) for a in ann]
    p = [(a-a.T).toarray()/(1j*np.sqrt(2)) for a in ann]
    allowed = [(i*16+m,bin(m).count('1')%2)
               for i,s in enumerate(states) for m in masks if sum(s)+bin(m).count('1')<=capacity]
    plus = [i for i,c in allowed if not c]
    minus = [i for i,c in allowed if c]
    assert (len(plus),len(minus)) == (34,28)
    for g in (0,0.2,0.65):
        rows = [op.copy() for j in range(4) for op in (x[j], p[j])]
        rows[0] -= g*((x[4]@x[4]).real+(p[5]@p[5]).real)/4
        rows[3] -= g*(p[4]@x[4]+x[4]@p[4])/2
        rows[5] += g*(x[1]@p[5]+p[5]@x[1])/2
        q = sum(np.kron(c,cl) for c,cl in zip(rows,gamma))
        assert np.max(abs(q[np.ix_(plus,plus)])) == np.max(abs(q[np.ix_(minus,minus)])) == 0
        a = q[np.ix_(minus,plus)]
        gap = min(linalg.svdvals(a))**2/2
        assert gap > 0.3
        print(f"Joint spin cap: g={g:.2f}, index={len(plus)-len(minus)}, six zero states, gap={gap:.8f}")


def check_local_clifford():
    x = sparse.csr_matrix([[0,1],[1,0]], dtype=complex)
    y = sparse.csr_matrix([[0,-1j],[1j,0]])
    z = sparse.diags([1,-1], format="csr")
    eye = sparse.eye(2,format="csr")
    kron = lambda a,b: sparse.kron(a,b,format="csr")
    gamma = [kron(x,eye),kron(y,eye),kron(z,x),kron(z,y)]
    identity = sparse.eye(256,format="csr")
    vertices = range(4)
    neighbors = [[j for j in vertices if j!=i] for i in vertices]
    edges = {}
    for i,j in combinations(vertices,2):
        factors = [sparse.eye(4,format="csr") for _ in vertices]
        factors[i], factors[j] = gamma[neighbors[i].index(j)], gamma[neighbors[j].index(i)]
        edges[i,j] = kron(kron(factors[0],factors[1]),kron(factors[2],factors[3]))
        edges[j,i] = -edges[i,j]
    project = identity
    for i,j in combinations((1,2,3),2):
        loop = edges[0,i]@edges[i,j]@edges[j,0]/(1j**3)
        assert (loop-loop.getH()).nnz == (loop@loop-identity).nnz == 0
        project = project@(identity+loop)/2
    assert (project@project-project).nnz == 0 and round(project.diagonal().sum().real) == 32
    _, vec = linalg.eigh(project.toarray(), subset_by_index=[224,255])
    rng = np.random.default_rng(981)
    raw = rng.normal(size=(4,2,2))+1j*rng.normal(size=(4,2,2))
    c = raw + raw.conj().transpose(0,2,1)
    q = sum(np.kron(g.toarray(),r) for g,r in zip(gamma,c))
    encoded = np.kron(np.eye(32),sum(r@r for r in c))
    for i,j in combinations(vertices,2):
        encoded += np.kron(vec.conj().T@(edges[i,j]@vec), -1j*(c[i]@c[j]-c[j]@c[i]))
    assert np.allclose(linalg.eigvalsh(encoded), np.repeat(linalg.eigvalsh(q@q),8), atol=2e-12)
    print("Four-row Clifford square: simultaneous loop code has dimension 32; full spectrum matches eight copies.")


def check_shear_transport():
    t = sp.symbols('t', positive=True)
    widths = [sp.exp(sign*t)*t/sp.sinh(t) for sign in (-1,1)]
    metric = sum(sp.diff(sp.log(w),t)**2 for w in widths)/8
    expected = (1+(1/t-sp.coth(t))**2)/4
    assert sp.simplify((metric-expected).rewrite(sp.exp)) == 0
    log_slope = 1/t-sp.series(sp.coth(t),t,0,4).removeO()
    assert sp.expand((1+log_slope**2)/8).coeff(t,2) == sp.Rational(1,72)

    # Galerkin projection of the *real* differential row in an inhomogeneous
    # shear. The ground wavefunction has precision A with A K A = L, where
    # K=M.T M, L=d.T d. Differentiating this independent identity yields the
    # two-normal-mode squeeze. Both signs of wave number are retained.
    modes = np.array([-4,-3,-2,-1,1,2,3,4])
    diff = np.diag(1j*modes)
    shear = np.array([[0.19 if abs(k-l)==2 else 0. for l in modes] for k in modes])
    dshear = diff@shear-shear@diff
    delta_row = dshear-shear@diff
    stiffness = diff.conj().T@diff
    delta_kinetic = delta_row.conj().T@diff+diff.conj().T@delta_row
    delta_precision = linalg.solve_sylvester(stiffness,stiffness,-delta_kinetic)
    # Creation coefficients in the wavefunction are -delta_precision/4,
    # with conjugate Fourier indices for a real quadratic field.
    lhs = -delta_precision/4
    k, neg_l = np.meshgrid(modes,modes,indexing='ij')
    rhs = shear*((k-neg_l)**2/2-k*neg_l)/(2*(k*k+neg_l*neg_l))
    assert np.allclose(lhs,rhs,rtol=0,atol=1e-14)
    print('Shear transport: Gaussian metric and all 64 Fourier-pair coefficients agree.')

    grid = np.linspace(-1,1,601)
    step = grid[1]-grid[0]
    mid = grid[1:-1]
    kinetic = np.full_like(mid,1/step**2)
    adjacent = np.full(len(mid)-1,-0.5/step**2)
    def splitting(diag):
        modes = linalg.eigvalsh_tridiagonal(diag,adjacent,select='i',select_range=(0,1))
        return modes[1]-modes[0]
    free = splitting(kinetic)
    for coupling in (0.6,0.4):
        strain = coupling*mid
        valid = strain!=0
        slope = np.zeros_like(strain)
        slope[valid] = 1/strain[valid]-1/np.tanh(strain[valid])
        shift = splitting(kinetic+coupling**2*slope**2/8)-free
        leading = coupling**4/(48*np.pi**2)
        assert 0.96 < shift/leading < 1.001
        print(f'Dirichlet shear excitation: g={coupling:.1f}, relative shift coefficient {shift/leading:.6f} of its analytic limit.')


if __name__ == "__main__":
    check_adapted_variables()
    check_vector_kernel()
    check_chiral_graph()
    check_joint_cap()
    check_local_clifford()
    check_shear_transport()
