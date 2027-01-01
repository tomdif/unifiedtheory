"""Face lapse readings from pinned transverse-trace spins on a periodic line."""
import numpy as np
import scipy.linalg as la
import scipy.sparse as sp
from scipy.sparse.linalg import eigsh
from scipy.stats import binom

from compact_tensor_constraint_audit import stencil_symbols
from holomorphic_tensor_phase_audit import symbol_functions
from tensor_packet_radiative_clock import bracket_test


def response_matrix(n):
    # Odd j is the face between even anchors j and j+1.
    shift = np.roll(np.eye(n), 1, axis=1)
    return la.solve(6*np.eye(n)+shift+shift.T, 4*(np.eye(n)+shift),
                    assume_a='pos')


def check_axial_stencil():
    evaluate = symbol_functions(stencil_symbols()[0])
    trace = np.array([1, 1, 0, 0, 0, 0])/np.sqrt(2)
    for angle in np.linspace(.03, np.pi, 31):
        _, _, constraint, gram = evaluate([0, 0, angle])
        ell = 4*np.sin(angle/2)**2
        np.testing.assert_allclose(constraint[:3] @ trace, 0., atol=1e-14)
        np.testing.assert_allclose(gram @ trace, 2*ell*ell*trace, atol=2e-14)
    for n in (7, 19, 53):
        fine_shift = np.roll(np.eye(2*n), 1, axis=1)
        fine_lap = fine_shift+fine_shift.T-2*np.eye(2*n)
        gram = fine_lap.T @ fine_lap
        from_bending = -la.solve(gram[1::2,1::2], gram[1::2,::2], assume_a='pos')
        response = response_matrix(n)
        np.testing.assert_allclose(from_bending, response, atol=8e-15)
        for r in range(n//2+1):
            theta = 2*np.pi*r/n
            node = np.exp(1j*theta*np.arange(n))
            c = np.cos(theta/2)
            np.testing.assert_allclose(response @ node,
                                       node*np.exp(1j*theta/2)*2*c/(1+c*c), atol=3e-14)
    print("Axial scalar symbol, constrained fine-grid minimizer and all face multipliers agree.")


def local_lowering(capacity):
    j = np.arange(1, capacity+1)
    return sp.diags(np.sqrt(j*(1-(j-1)/capacity)), 1, format='csr')


def coherent_vector(capacity, amplitude):
    y = 4*amplitude**2/capacity
    assert 0 <= y < 1
    p = (y/2)/(1+np.sqrt(1-y))
    j = np.arange(capacity+1)
    signs = np.where(j%2, np.sign(amplitude), 1.)
    return signs*np.sqrt(binom.pmf(j,capacity,p)), p


def finite_spin_ground(capacity):
    anchors = np.array([.67, -.42, .18])
    n = len(anchors)
    load = capacity/5
    mass = (2*n)**-4
    faces = response_matrix(n) @ anchors
    b = local_lowering(capacity)
    eye = sp.eye(capacity+1, format='csr')
    count = sp.diags(np.arange(capacity+1),format='csr')

    def at(matrix, j):
        return sp.kron(sp.eye((capacity+1)**j), sp.kron(matrix,sp.eye((capacity+1)**(n-1-j))),
                       format='csr')

    lowers = [at(b,j) for j in range(n)]
    centered = [at(b-np.sqrt(load)*faces[j]*eye,j) for j in range(n)]
    shift = np.roll(np.eye(n),1,axis=1)
    gram = 6*np.eye(n)+shift+shift.T
    h = 2*sum(gram[i,j]*(centered[i].T @ centered[j]) for i in range(n) for j in range(n))
    q = (b+b.T)/np.sqrt(2)
    p_imag = (b-b.T)/np.sqrt(2)
    onsite = ((p_imag.T @ p_imag)+mass*(q @ q))/2+mass*(5*count/(2*capacity)
                                                          +count.power(3)/capacity**2)
    for j in range(n):
        local = onsite.copy()
        for x in (anchors[j], anchors[(j+1)%n]):
            diff = q-np.sqrt(2*load)*x*eye
            local += (diff.T @ diff)/2
        h += at(local,j)/capacity**2
    trial = np.ones(1)
    for f in faces:
        beta = np.sqrt(load)*f
        state, p = coherent_vector(capacity,beta)
        np.testing.assert_allclose(state @ (b @ state), beta, atol=1e-13)
        np.testing.assert_allclose(la.norm(b @ state-beta*state)**2, p*p, atol=1e-14)
        trial = np.kron(trial,state)
    values, vectors = eigsh(h, k=1, which='SA', v0=trial, tol=4e-13)
    ground = vectors[:,0]
    assert la.norm(h @ ground-values[0]*ground) < 1e-9
    outgoing = np.stack([(op+op.T) @ ground/(2*np.sqrt(load)) for op in lowers])
    means = outgoing @ ground
    mean_error = la.norm(means-faces)
    rms = la.norm(outgoing - faces[:,None]*ground)/np.sqrt(n)
    mismatch = sum(la.norm(op @ ground)**2 for op in centered)
    assert 8*mismatch <= values[0]+1e-10 <= trial @ (h @ trial)+1e-9
    joint_wave_check(ground, outgoing, faces, anchors)
    print(f"R={capacity:2d}, m={load:4.1f} |mean-exact faces|={mean_error:.6f}, "
          f"joint readout rms={rms:.6f}, |mean-endpoints|="
          f"{la.norm(means-(anchors+np.roll(anchors,-1))/2):.6f}")
    return mean_error, rms


def joint_wave_check(ground, outgoing, faces, anchors):
    """Apply the clock products to the actual spin ground and a wave vacuum."""
    n = len(faces)
    # Retain the two nonconstant modes on a three-site circle. The test is
    # in unit lattice spacing with a positive next-difference spring.
    diff = np.roll(np.eye(n),1,axis=1)-np.eye(n)
    lap = -(diff.T @ diff)
    gain = .25
    eig, modes = la.eigh(diff.T @ diff+gain*lap.T @ lap)
    modes, w = modes[:,1:], np.sqrt(eig[1:])
    osc = np.diag(np.sqrt(np.arange(1,5)),1)
    lowers = [np.kron(osc,np.eye(5)),np.kron(np.eye(5),osc)]
    phi = sum(modes[:,i,None,None]*(b+b.T)/np.sqrt(2*w[i]) for i,b in enumerate(lowers))
    pi = sum(modes[:,i,None,None]*1j*(b.T-b)*np.sqrt(w[i]/2) for i,b in enumerate(lowers))
    grad = np.einsum('ij,jkl->ikl',diff,phi)
    lap_phi = np.einsum('ij,jkl->ikl',lap,phi)
    kinetic = pi @ pi/2
    correction = gain*(lap_phi @ lap_phi)/2
    spring = (grad @ grad)/2+(correction+np.roll(correction,-1,axis=0))/2
    h1 = (kinetic+spring).sum(axis=0)
    vacuum = np.eye(25)[0]
    def commutator_on_vacuum(op):
        return ((h1 @ (op @ vacuum)) - (op @ (h1 @ vacuum)))/1j
    constant = commutator_on_vacuum(np.einsum('i,ijk->jk',anchors,kinetic))
    columns = np.array([commutator_on_vacuum(op) for op in spring])
    applied = np.outer(ground,constant)+outgoing.T @ columns
    ideal = np.outer(ground,constant+faces @ columns)
    residual = applied-ideal
    orthogonal = residual-np.outer(ground,ground @ residual)

    # Independent prediction from canonical pair amplitudes, without applying
    # the clock Hamiltonians. Each real symmetrized pq term creates two quanta.
    weights = []
    for j in range(n):
        k = np.outer(diff[j],diff[j])
        for node in (j,(j+1)%n):
            k += gain*np.outer(lap[node],lap[node])/2
        block = (modes.T @ k @ modes)*np.sqrt(w[:,None]/w[None,:])
        weights.append(((block+block.T)/2).flatten()/np.sqrt(2))
    gram = np.array(weights) @ np.array(weights).T
    err = outgoing-faces[:,None]*ground
    pred = np.sum(gram*(err @ err.T))
    np.testing.assert_allclose(la.norm(residual)**2,pred,atol=5e-13)
    assert la.norm(orthogonal)>0
    print(f"Unprojected three-site wave/meter error {la.norm(residual):.6f}, "
          f"component orthogonal to the prepared meter {la.norm(orthogonal):.6f}")


def common_readout(n, radius):
    # Color the circular vertex graph. The two end sites have distance zero
    # from a bond. No two near a given face can have the same color.
    indices = np.arange(n)
    delta = np.abs(indices[:, None]-indices[None,:])
    distance = np.minimum(delta,n-delta)
    face_distance = np.minimum(distance,np.roll(distance,-1,axis=0))
    colors = np.full(n,-1)
    for j in indices:
        unavailable = set(colors[distance[j]<=2*radius+1])
        colors[j] = next(c for c in range(4*radius+4) if c not in unavailable)
    response = response_matrix(n)
    shared = np.zeros_like(response)
    for color in range(max(colors)+1):
        weights = (colors==color)
        near = (face_distance<=radius)&weights
        assert np.all(near.sum(axis=1)<=1)
        shared += near*(response @ weights)[:,None]
    return response, shared, max(colors)+1


def check_common_readout():
    for n in (33, 65, 129, 257):
        for radius in (1, 3, 5):
            exact, common, colors = common_readout(n,radius)
            defect = la.norm(exact-common,np.inf)
            assert defect < 6.*3**(-radius)
            if n==129:
                print(f"Shared calibrated arrays: n={n}, radius={radius}, "
                      f"colors={colors}, worst unit-input face error={defect:.7f}")
        r = 3
        z = np.arange(n)*2*np.pi/n
        measured, shared, _ = common_readout(n,int(np.ceil(4*np.log(n)/np.log(3))))
        y = shared @ np.exp(1j*r*z)
        c = np.cos(r*np.pi/n)
        np.testing.assert_allclose(y, np.exp(1j*r*(z+np.pi/n))*2*c/(1+c*c),atol=6/n**4)
    for n in (33,65,129,257,513,1025):
        vac = np.linalg.norm([bracket_test(n,j,0,3,'spin trace')[0][0] for j in (0,1)])
        one = bracket_test(n,0,1,2,'spin trace')[0][2]
        print(f"Spin-controlled classical response: n={n}, two-shear vacuum error {vac:.7f}, "
              f"one-quantum mixed clock error {one:.7f}")
    assert vac < .01 and one < .005


if __name__ == '__main__':
    check_axial_stencil()
    small = finite_spin_ground(5)
    finite_spin_ground(9)
    large = finite_spin_ground(15)
    assert large[0]<small[0] and large[1]<small[1]
    check_common_readout()
