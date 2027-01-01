"""Interference of overlapping Lorentz Casimirs before any intermediate spin measurement."""

from itertools import permutations

import numpy as np
from scipy import sparse
from scipy.linalg import eigh_tridiagonal, expm
from scipy.optimize import brentq
from scipy.sparse.linalg import expm_multiply
from sympy import Rational
from sympy.physics.wigner import clebsch_gordan

from tensor_corner_regge import GAMMA
from tensor_corner_lorentz import boost_overlap, complex_integral, fusion_casimir, integral, top_channel_density


def local_generators(j, depth, beta, full_magnetic=False):
    """Canonical principal series (j,beta*(j+1)), in a frame with its normal along z."""
    states = [(p, q) for p in range(depth+1)
              for q in range(int(2*(j+p))+1 if full_magnetic else min(depth-p, int(2*(j+p)))+1)]
    index = {state: row for row, state in enumerate(states)}
    size = len(states)
    rotation_plus = sparse.lil_matrix((size,size))
    excess_plus = sparse.lil_matrix((size,size))
    excess_z = sparse.lil_matrix((size,size))
    magnetic = np.array([j+p-q for p,q in states])
    rho = beta*(j+1)

    def alpha(l):
        return np.sqrt((l-j)*(l+j)*(l*l+rho*rho)/(l*l*(4*l*l-1)))

    for col, (p,q) in enumerate(states):
        l, m = j+p, magnetic[col]
        shift = j*rho/(l*(l+1))-beta
        excess_z[col,col] = shift*m
        if (p,q-1) in index:
            row = index[p,q-1]
            amplitude = np.sqrt(q*(2*l-q+1))
            rotation_plus[row,col] = amplitude
            excess_plus[row,col] = shift*amplitude
        if (p+1,q+1) in index:
            row = index[p+1,q+1]
            amplitude = alpha(l+1)*np.sqrt((q+1)*(2*l-q+1))
            excess_z[row,col] = excess_z[col,row] = amplitude
        if (p+1,q) in index:
            excess_plus[index[p+1,q], col] = -alpha(l+1)*np.sqrt((2*l-q+1)*(2*l-q+2))
        if (p-1,q-2) in index:
            excess_plus[index[p-1,q-2], col] = alpha(l)*np.sqrt(q*(q-1))

    def cartesian(plus, z):
        plus = plus.tocsr()
        return [(plus+plus.T)/2, (plus-plus.T)/(2j), z.tocsr()]

    return states, cartesian(rotation_plus,sparse.diags(magnetic)), cartesian(excess_plus,excess_z)


def frame(normal):
    direction = np.array(normal, dtype=float)
    direction /= np.linalg.norm(direction)
    seed = np.eye(3)[np.argmin(abs(direction))]
    x = seed-np.dot(seed,direction)*direction
    x /= np.linalg.norm(x)
    return np.column_stack((x,np.cross(direction,x),direction))


def pair_defect(first, second, relative, scale, beta):
    """Cross Casimir divided by scale**1.5, with the one-leg Casimirs subtracted."""
    _, left_l, left_e = first
    _, right_l, right_e = second
    terms = []
    for a,b in zip(*np.nonzero(abs(relative) > 1e-15)):
        weight = relative[a,b]/scale**1.5
        terms.extend((weight*sparse.kron(left_e[a],right_l[b],format="csr"),
                      weight*sparse.kron(left_l[a],right_e[b],format="csr"),
                      weight*2*beta/(1+beta**2)*sparse.kron(left_e[a],right_e[b],format="csr")))
    result = sum(terms).tocsr()
    result.eliminate_zeros()
    return result


def mixed_limit(sizes, normals, t, s, beta):
    a,b,c = sizes
    n1,n2,n3 = np.array(normals)
    lam = 1+beta**2
    v = lam*a*b*(a+b)*(1-(n1@n2)**2)/2
    w = lam*b*c*(b+c)*(1-(n2@n3)**2)/2
    cov = lam*a*b*c*(n1@n3-(n1@n2)*(n2@n3))/2
    oriented = lam*a*b*c*(n1@np.cross(n2,n3))
    return np.exp(-(t*t*v+s*s*w)/2+t*s*cov+0.5j*t*s*oriented)


def mixed_return(j, depth, normals, t, s):
    block = local_generators(j,depth,GAMMA)
    frames = [frame(v) for v in normals]
    d = len(block[0])
    seed = np.zeros(d*d)
    seed[0] = 1.
    left, right = [pair_defect(block,block,f.T@g,j,GAMMA) for f,g in zip(frames,frames[1:])]
    # The unacted-on exterior legs are in the input state in the opposite history.
    # The shared leg ranges over every retained radial and magnetic spin.
    bra = expm_multiply(1j*t*left,seed).reshape(d,d)[0,:]
    ket = expm_multiply(1j*s*right,seed).reshape(d,d)[:,0]
    return np.vdot(bra,ket), np.conj(bra[0])*ket[0]


def singlet_code(block):
    states = block[0]
    dim = len(states)
    half = Rational(1,2)
    code = np.zeros((dim,dim,dim,2,2))
    for a,m in enumerate((half,-half)):
        for b,n in enumerate((half,-half)):
            for c,p in enumerate((half,-half)):
                for d,q in enumerate((half,-half)):
                    for k in (0,1):
                        code[a,b,c,d,k] = (clebsch_gordan(half,half,k,m,n,m+n)*
                                           clebsch_gordan(half,half,k,p,q,p+q)*
                                           clebsch_gordan(k,k,0,m+n,p+q,0))
    return code.reshape(-1,2)


def apply_pair(op, vec, dim, pair, angle=None):
    trailing = vec.shape[1] if vec.ndim == 2 else 1
    tensor = vec.reshape(dim,dim,dim,2,trailing)
    first = np.moveaxis(tensor,pair,(0,1))
    channels = first.reshape(dim*dim,-1)
    result = op @ channels if angle is None else expm_multiply(1j*angle*op,channels)
    return np.moveaxis(result.reshape(first.shape),(0,1),pair).reshape(vec.shape)


def exact_commutator_and_echo():
    block = local_generators(.5,2,GAMMA,full_magnetic=True)
    dim = len(block[0])
    code = singlet_code(block)
    assert np.allclose(code.T @ code,np.eye(2))
    op = pair_defect(block,block,np.eye(3),1.,GAMMA)
    first, second = (0,1),(1,2)
    a_code = apply_pair(op,code,dim,first)
    b_code = apply_pair(op,code,dim,second)
    comm = a_code.conj().T @ b_code - b_code.conj().T @ a_code
    assert np.linalg.norm(code.T @ a_code)+np.linalg.norm(code.T @ b_code) < 1e-14
    # Independent SU(2) triple flux on the lowest boundary spins.
    rotations = [r[:2,:2].toarray() for r in block[1]]
    triple = np.zeros((16,16),dtype=complex)
    for axes in permutations(range(3)):
        x,y,z = axes
        sign = np.dot(np.cross(np.eye(3)[x],np.eye(3)[y]),np.eye(3)[z])
        triple += sign*np.kron(np.kron(np.kron(rotations[x],rotations[y]),rotations[z]),np.eye(2))
    small_code = code.reshape(dim,dim,dim,2,2)[:2,:2,:2].reshape(16,2)
    volume = small_code.T @ triple @ small_code
    assert np.linalg.norm(comm-1j*(1+GAMMA**2)*volume) < 1e-14
    assert np.allclose(np.linalg.eigvalsh(volume),[-np.sqrt(3)/4,np.sqrt(3)/4])
    print(f"closed tetrahedron: volume eigenvalues {np.linalg.eigvalsh(volume)}; commutator error "
          f"{np.linalg.norm(comm-1j*(1+GAMMA**2)*volume):.2g}")

    def reflect(x):
        t = -x.reshape(dim,dim,dim,2).copy()
        t[:2,:2,:2] *= -1
        return t.ravel()

    def loop(x,delta):
        for pair,sign in ((second,-1),(first,-1),(second,1),(first,1)):
            x = apply_pair(op,x,dim,pair,sign*delta)
        return x

    previous = np.inf
    for delta in (.08,.04,.02):
        initial = code[:,0].astype(complex)
        result = reflect(loop(reflect(loop(initial,delta)),delta))
        target = code @ expm(-2*delta**2*comm)[:,0]
        error = np.linalg.norm(result-target)
        assert error < previous/5
        previous = error
        print(f"two unmeasured commutator loops at step {delta}: total state error {error:.4g}")


def check_mixed_limit():
    t,s = .55,.75
    normals = np.eye(3)
    target = mixed_limit((1,1,1),normals,t,s,GAMMA)
    for j in (10,50,250):
        coarse,_ = mixed_return(j,7,normals,t,s)
        observed, shared_ground = mixed_return(j,10,normals,t,s)
        assert abs(observed-coarse) < 8e-5
        assert abs(observed-target) < 0.3/j
        print(f"j={j:3d}: mixed histories {observed:.7f}, keeping only shared ground {shared_ground:.7f}, "
              f"analytic limit {target:.7f}")
    reflected = normals.copy()
    reflected[2] *= -1
    observed,_ = mixed_return(150,9,reflected,t,s)
    assert abs(observed-target.conjugate()) < .003


def check_sharp_seam():
    """Exact overlap of two unmeasured fine-spin histories in a four-half-spin singlet."""
    center = 2*GAMMA
    density = lambda x: top_channel_density(center+x,.5,1.5*GAMMA,.5,1.5*GAMMA,1)
    d = np.sqrt((1+GAMMA**2)/2)
    assert abs(integral(density,-70,70)-1) < 1e-12
    assert abs(integral(lambda x:x*density(x),-70,70)) < 1e-12
    assert abs(integral(lambda x:x*x*density(x),-70,70)-2*d*d) < 1e-12
    median = brentq(lambda x:integral(density,-70,x)-.5,-3,3)
    m = integral(lambda x:x*density(x),median,70)
    angle = 2*np.arctan(d/(np.sqrt(2)*m))

    def moments(theta):
        relative = np.expm1(1j*theta)
        return 1+relative/2, relative*m

    def joined(left,right):
        return np.conj(left[0])*right[0]/2 - np.conj(left[1])*right[1]/(4*d*d)

    assert abs(joined(moments(angle),moments(angle))) < 1e-13
    flipped = abs(joined(moments(angle),moments(-angle)))
    assert abs(flipped-np.cos(angle/2)**2) < 1e-13
    print(f"half-spin seam: phase step {angle:.9f}, same-sign visibility zero, opposite-sign {flipped:.9f}")

    # Separate generator calculation for smooth unitary probes; the first three
    # pair coordinates are (0,0), (0,1), (1,0) in individual rotation-spin excess.
    t,s = .42,-.63
    numerical = []
    for cutoff in (22,36):
        op = fusion_casimir(.5,cutoff,GAMMA)
        root = np.zeros(op.shape[0])
        root[0] = 1
        left = expm_multiply(1j*t*op,root)
        right = expm_multiply(1j*s*op,root)
        numerical.append(np.conj(left[0])*right[0]/2 + np.conj(left[1])*right[2])
    def fourier(angle):
        return tuple(complex_integral(lambda x:x**k*np.exp(1j*angle*x)*density(x),-70,70)
                     for k in (0,1))
    exact = joined(fourier(t),fourier(s))
    assert abs(exact-numerical[-1]) < 2e-11
    assert abs(numerical[1]-numerical[0]) < 2e-10
    print(f"unmeasured smooth mixed overlap {exact:.9f}, independent matrix error {abs(exact-numerical[-1]):.2g}")


def centered_axial_return(eta, spin, beta):
    """Highest-weight boost integral with its mean phase removed before quadrature."""
    coefficient = -np.expm1(-2 * eta)

    def integrand(y):
        displacement = np.expm1(-y / (2 * spin + 1))
        log_ratio = np.log1p(coefficient * displacement)
        return np.exp(-y + (-1 + 1j * beta) * (eta + (spin + 1) * log_ratio))

    return complex_integral(integrand, 0, 80)


def check_interchanged_ports():
    """Single-port spectroscopy, coherent interchange, and the four-dimensional limit."""
    eta = .19
    for spin in (.5, 2, 7):
        direct = boost_overlap(eta, spin, spin, GAMMA * (spin + 1))
        assert abs(centered_axial_return(eta, spin, GAMMA)
                   - direct * np.exp(-1j * eta * GAMMA * spin)) < 2e-13

    # Check the complex amplitude against a doubled two-level system independently.
    identity = np.eye(2)
    swap = np.eye(4).reshape(2, 2, 4).swapaxes(0, 1).reshape(4, 4)
    psi = np.array([np.sqrt(.3), 1j * np.sqrt(.7)])
    pair = np.kron(psi, psi)
    unitary = expm(1j * eta * np.array([[.4, 1j], [-1j, -.2]]))
    first = np.kron(unitary, identity)
    q = abs(np.vdot(psi, unitary @ psi))**2
    for theta in (0, np.pi / 4, -np.pi / 4, np.pi / 2):
        join = expm(1j * theta * (swap - np.eye(4)))
        observed = np.vdot(pair, join.conj().T @ first.conj().T @ join @ first @ pair)
        predicted = 1 - (np.sin(theta)**2 + 1j * np.sin(theta) * np.cos(theta)) * (1 - q)
        assert abs(observed - predicted) < 1e-14

    theta = np.pi / 4
    mixing = np.sin(theta)**2 + 1j * np.sin(theta) * np.cos(theta)
    expected = np.exp(-(1 + GAMMA**2) * mixing / 2)
    previous_error = float("inf")
    for cells in (16, 256, 4096):
        eta = 1 / np.sqrt(2 * cells)
        single = centered_axial_return(eta, cells, GAMMA)
        pair_loss = (1 - abs(single)) * (1 + abs(single))
        forward = np.exp(cells * np.log1p(-mixing * pair_loss))
        reverse = np.exp(cells * np.log1p(-mixing.conjugate() * pair_loss))
        error = abs(forward - expected)
        assert abs(forward.conjugate() - reverse) < 1e-12
        assert error < previous_error / 8 and error < 1 / cells
        previous_error = error
        print(f"{cells} cells: one-boost visibility {abs(single):.9f}, "
              f"glued return {forward:.9f}, limit {expected:.9f}")


def centered_boost_quadrature(spin, beta, depth):
    """Spectral weights for K_z - beta*j at m=j from its tridiagonal matrix."""
    p = np.arange(depth, dtype=float)
    ell = spin + p
    rho = beta * (spin + 1)
    diagonal = -beta * spin * p * (2 * spin + p + 1) / (ell * (ell + 1))
    upper = ell[1:]
    off_diagonal = p[1:] * (upper + spin) * np.sqrt(
        (upper**2 + rho**2) / (4 * upper**2 - 1)) / upper
    nodes, vectors = eigh_tridiagonal(diagonal, off_diagonal)
    return nodes, vectors[0]**2


def check_coherent_subdivision():
    """Compare one auxiliary interaction with two half-angle interactions on the same ports."""
    coupling = 1.
    limiting_overlap = np.exp(-.25j * coupling * (1 + GAMMA**2))
    for cells in (16, 256, 4096):
        eta = 1 / np.sqrt(2 * cells)
        results = []
        for depth in (24, 40):
            nodes, weights = centered_boost_quadrature(cells, GAMMA, depth)
            assert abs(weights @ np.exp(1j * eta * nodes)
                       - centered_axial_return(eta, cells, GAMMA)) < 2e-12
            angle = eta * (nodes[:, None] - nodes[None, :])
            coarse = -2 * np.sin(angle / 2)**2
            fine = -4 * np.sin(angle / 4)**2

            def history_return(phase):
                change = weights @ np.expm1(1j * coupling * phase) @ weights
                return np.exp(cells * np.log1p(change))

            results.append([history_return(phase) for phase in (coarse, fine, coarse - fine)])
        assert np.allclose(results[0], results[1], atol=1e-11, rtol=0)
        coarse, fine, mixed = results[-1]
        assert abs(mixed - limiting_overlap) < 1 / cells
        assert 1 - abs(mixed) < .3 / cells
        print(f"{cells} cells: coarse visibility {abs(coarse):.9f}, fine {abs(fine):.9f}, "
              f"coarse/fine overlap {mixed:.9f}, limit {limiting_overlap:.9f}")


if __name__ == "__main__":
    exact_commutator_and_echo()
    check_mixed_limit()
    check_sharp_seam()
    check_interchanged_ports()
    check_coherent_subdivision()
