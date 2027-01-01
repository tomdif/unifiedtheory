"""Check the densitized Weyl spin term and the holonomy of a rotating stretch."""

from itertools import permutations, product

import numpy as np
from scipy.linalg import polar
from scipy.spatial.transform import Rotation
from scipy import sparse
from scipy.sparse.linalg import eigsh

from tensor_weyl_ball_modular import PAULI


def orient(a, b, c):
    return (b-a)*(c-a)*(c-b)//2


def spin_connection_test():
    rng = np.random.default_rng(381)
    worst = 0.
    for _ in range(12):
        trial = rng.normal(size=(3, 3))
        frame = np.eye(3)+trial.T @ trial
        derivative = rng.normal(size=(3, 3, 3))
        logarithmic = derivative @ np.linalg.inv(frame)
        connections = np.einsum('ai,ibc->abc', frame, logarithmic)
        bracket = connections-connections.swapaxes(0, 1)
        gamma = np.empty_like(bracket)
        for a, b, c in product(range(3), repeat=3):
            gamma[a, b, c] = (bracket[a, b, c]-bracket[b, c, a]+bracket[c, a, b])/2
        scalar = -sum(orient(a, b, c)*bracket[a, b, c]
                      for a, b, c in permutations(range(3)))/8

        for signs in product((1, -1), repeat=3):
            spin = np.array(signs)[:, None, None]*PAULI
            direct = np.zeros((2, 2), complex)
            symmetric = np.zeros_like(direct)
            for a, b, c in product(range(3), repeat=3):
                direct -= .25j*gamma[a, c, b]*(spin[a] @ spin[b] @ spin[c])
            for a, i in product(range(3), repeat=2):
                direct -= .5j*spin[a]*frame[a, i]*np.trace(logarithmic[i])
                symmetric -= .5j*spin[a]*derivative[i, a, i]
            expected = symmetric+np.prod(signs)*scalar*np.eye(2)
            worst = max(worst, np.linalg.norm(direct-expected))
    assert worst < 8e-14
    return worst


def stretch(angle):
    c, s = np.cos(angle), np.sin(angle)
    r = np.array([[c, -s], [s, c]])
    return r @ np.diag([2., 1.]) @ r.T


def rotating_stretch(steps):
    # Pseudoframe winds by pi; the physical SPD coframe is exactly periodic.
    frames = [stretch(t) for t in np.linspace(0, np.pi, steps+1)]
    spin_angle = 0.
    for left, right in zip(frames, frames[1:]):
        rotation, _ = polar(right @ np.linalg.inv(left))
        spin_angle += .5*np.arctan2(rotation[1, 0], rotation[0, 0])
    return spin_angle


def two_lapse_rotating_stretch(size, signs):
    """Actual finite-range coframe hopping versus metric spin transport on a z circle."""
    spacing = 2*np.pi/size
    z = spacing*np.arange(size)
    angle = z/2+.19*np.sin(z)
    frame = np.zeros((size,3,3))
    frame[:,:2,:2] = [stretch(t) for t in angle]
    frame[:,2,2] = 1
    derivative = np.zeros_like(frame)
    rotation = np.array([[0.,-1.],[1.,0.]])
    planar = frame[:,:2,:2]
    derivative[:,:2,:2] = (.5+.19*np.cos(z))[:,None,None]*(rotation@planar-planar@rotation)
    inverse = np.linalg.inv(frame)
    # Build the continuum spin connection independently using the Koszul formula.
    frame_bracket = np.einsum('na,nbc->nabc',frame[:,:,2],derivative@inverse)
    frame_bracket = frame_bracket-frame_bracket.swapaxes(1,2)
    spin = np.asarray(signs)[:,None,None]*PAULI
    omega = np.zeros((size,3,2,2),complex)
    for a,b,c in product(range(3),repeat=3):
        coefficient = (frame_bracket[:,a,c,b]-frame_bracket[:,c,b,a]+frame_bracket[:,b,a,c])/2
        omega += (inverse[:,:,a]*coefficient[:,None])[:,:,None,None]*(spin[b]@spin[c])/4
    numerical_jet = (np.roll(frame,-1,axis=0)-np.roll(frame,1,axis=0))@inverse/(2*spacing)
    potential = -(numerical_jet[:,0,1]-numerical_jet[:,1,0])/4
    lapse = 1+.22*np.sin(z)
    pulse = np.array([1.,0.])  # M=exp(ix); real and imaginary lapses by linearity.
    momentum = np.array([1.,-1.])
    wave = np.exp(2j*z)[:,None]*np.array([1.,1j])/np.sqrt(2)

    def average(f):
        return (np.roll(f,-1,axis=0)+np.roll(f,1,axis=0))/2

    def operator(k, f, repaired):
        cosine = np.asarray(signs[:2])*np.cos(spacing*k)
        d = np.asarray(signs[:2])*np.sin(spacing*k)/spacing
        transverse = d+cosine*((planar-np.eye(2))@(cosine*d))
        result = np.einsum('na,aij,nj->ni',transverse,PAULI[:2],f)
        result += (np.roll(f,-1,axis=0)-np.roll(f,1,axis=0))@spin[2].T/(2j*spacing)
        if repaired:
            result += np.prod(cosine)*signs[2]*(potential[:,None]*average(f)+average(potential[:,None]*f))/2
        return result

    def bracket(k, f, repaired):
        def n_clock(p, state):
            return (lapse[:,None]*operator(p,state,repaired)+operator(p,lapse[:,None]*state,repaired))/2

        def m_clock(state):
            return (operator(k,state,repaired)+operator(k+pulse,state,repaired))/2

        return 1j*(n_clock(k+pulse,m_clock(f))-m_clock(n_clock(k,f)))

    metric = frame.transpose(0,2,1)@frame
    one_form = np.column_stack([1j*lapse,0*z,-.22*np.cos(z)])
    shift = np.einsum('nij,nj->ni',metric,one_form)
    divergence = -metric[:,0,0]*lapse+.22*np.sin(z)
    orbital = (shift@np.array([*momentum,2.])-.5j*divergence)[:,None]*wave
    c_n = .22*np.cos(z)[:,None,None]*spin[2]
    c_m = 1j*np.einsum('na,aij->nij',frame[:,:,0],spin)
    connection = -1j*np.einsum('na,naij->nij',shift,omega)
    rotation_term = -.25j*(c_n@c_m-c_m@c_n)
    metric_result = orbital+np.einsum('nij,nj->ni',connection+rotation_term,wave)
    bare = bracket(momentum,wave,False)
    repaired = bracket(momentum,wave,True)
    # Independent scalar position probe exp(iy), measured by a commutator.
    shifted = momentum+[0.,1.]
    position_target = shift[:,1,None]*wave
    position_error = max(np.linalg.norm(bracket(shifted,wave,False)-bare-position_target),
                         np.linalg.norm(bracket(shifted,wave,True)-repaired-position_target))
    exact_potential = -(.5+.19*np.cos(z))/8
    b_a = np.einsum('naj,nj,akl->nkl',frame,one_form,spin)
    missing = np.prod(signs)*exact_potential[:,None]*np.einsum('nij,nj->ni',b_a,wave)
    norm = np.linalg.norm(wave)
    return np.array([np.linalg.norm(repaired-metric_result),np.linalg.norm(bare-metric_result),
                     position_error,np.linalg.norm(bare-metric_result+missing)])/norm


def filled_shell_alignment():
    rng = np.random.default_rng(431)
    rates = np.array([.75, 1.2, 1.7])
    t, a = .45, 1.1
    magnitudes = abs(rng.normal(size=(80, 3)))
    magnitudes /= np.linalg.norm(magnitudes, axis=1)[:, None]
    n = np.concatenate([magnitudes*np.array(signs) for signs in product((1, -1), repeat=3)])
    target = Rotation.from_rotvec([.21, -.40, .26]).as_matrix()
    transformed = (n*rates) @ target.T
    b = a*np.linalg.norm(transformed, axis=1)
    m = transformed/(b/a)[:, None]

    def sea_energy(rotation, opposite):
        x = np.sum((n @ rotation.T)*m, axis=1)
        alignment = 1 if opposite else -1
        inner = (a*b)**2+t**4+alignment*2*a*b*t*t*x
        values = -np.sqrt(a*a+b*b+2*t*t+2*np.sqrt(inner))
        return values

    def direct(rotation, opposite):
        row = 7
        left = np.einsum('a,aij->ij', a*(rotation @ n[row]), PAULI)
        right = np.einsum('a,aij->ij', (-1 if opposite else 1)*b[row]*m[row], PAULI)
        h = np.block([[left, t*np.eye(2)], [t*np.eye(2), right]])
        return np.linalg.eigvalsh(h)[:2].sum()

    minimal = sea_energy(target, True).mean()
    alternative = target @ Rotation.from_rotvec([.2, .4, -.55]).as_matrix()
    for rotation in (target, alternative, *Rotation.random(25, random_state=rng).as_matrix()):
        for opposite in (False, True):
            np.testing.assert_allclose(direct(rotation, opposite),
                                       sea_energy(rotation, opposite)[7], atol=1e-13)
        assert sea_energy(rotation, True).mean() >= minimal-1e-14
    return (sea_energy(alternative, True).mean()-minimal,
            sea_energy(alternative, False).mean()-sea_energy(target, False).mean())


def coordinate_zone_alignment(tunneling, side, taste_resolved):
    # Use quarter-period symmetry for the resolved integral. Opposite octants
    # cancel exactly for one physical spin register in the unfiltered lattice.
    length = np.pi/2 if taste_resolved else 2*np.pi
    samples = (np.arange(side)+.5)*length/side
    x, y, z = np.ix_(samples, samples, samples)
    cx, cy = np.cos(x), np.cos(y)
    sx, sy = np.sin(x), np.sin(y)
    ux, uy = (1+cx**2)*sx, sy
    weight = (ux**2+uy**2+np.sin(z)**2+tunneling**2)**(-1.5)
    numerator = np.sum(weight*cx*cy*(ux*sx-uy*sy))
    denominator = np.sum(weight*(ux**2+uy**2))
    return numerator/denominator


def auxiliary_band_energy():
    # Dressed contact is the first-copy projection in each exact dark band.
    cutoff, t = 1., .3
    left = np.einsum('a,aij->ij', [.71, -.32, .52], PAULI)
    right = np.einsum('a,aij->ij', [-.52, .41, -.86], PAULI)
    contact = np.diag([t, t, 0., 0.])

    def cell(h, penalty):
        constraint = np.concatenate([h/cutoff, np.eye(2)], axis=1)
        return np.kron(np.eye(2), h)+penalty*(constraint.conj().T @ constraint)

    def energy(penalty):
        joint = np.block([[cell(left, penalty), contact], [contact, cell(right, penalty)]])
        return np.linalg.eigvalsh(joint)[:2].sum()

    a, b = np.linalg.norm(left, 2), np.linalg.norm(right, 2)
    effective = t/np.sqrt((1+(a/cutoff)**2)*(1+(b/cutoff)**2))*np.eye(2)
    dark = np.block([[left, effective], [effective, right]])
    limit = np.linalg.eigvalsh(dark)[:2].sum()
    errors = [abs(energy(penalty)-limit) for penalty in (10., 100., 1000.)]
    assert errors[1] < errors[0]/8 and errors[2] < errors[1]/8
    return errors


def filtered_coordinate_slope(spacing, order=96):
    # The taste-specific spin rotations blend into cos(alpha/2) I - i cos(k_x)
    # cos(k_y) sin(alpha/2) sigma_z in the raw spin basis. Away from a cone its
    # singular value changes at second order; this changes the response denominator.
    nodes, weights = np.polynomial.legendre.leggauss(order)
    k = (nodes+1)*np.pi/4
    x, y, z = np.ix_(k, k, k)
    quadrature = weights[:, None, None]*weights[None, :, None]*weights[None, None, :]
    cx, cy = np.cos(x), np.cos(y)
    g2 = (cx*cy)**2
    dx, dy, dz = np.sin(x)/spacing, np.sin(y)/spacing, np.sin(z)/spacing
    ux, uy = (1+cx**2)*dx, dy
    r2 = ux**2+uy**2+dz**2
    tunneling = .3/(1+r2)
    weighted = quadrature*tunneling**2/(r2+tunneling**2)**1.5
    numerator = np.sum(weighted*g2*(ux*dx-uy*dy))
    denominator = np.sum(weighted*(g2*(ux**2+uy**2)+(r2+tunneling**2)*(1-g2)))
    return numerator/denominator


def rotor_localization(copies):
    # Finite subgroup sampling of one spin rotation (4 pi period). Keep BOTH
    # occupied orbitals in each independent shell cell and diagonalize jointly.
    from tensor_weyl_retarded_metric import fock_lift
    from itertools import combinations

    points = 24
    delta = 4*np.pi/points
    angles = np.arange(points)*delta
    states = list(combinations(range(4), 2))
    size = len(states)**copies
    blocks = []
    for angle in angles:
        spin = np.array([[np.cos(angle/2), -np.sin(angle/2)],
                         [np.sin(angle/2), np.cos(angle/2)]])
        matrix = np.block([[PAULI[0], .75*spin.T], [.75*spin, -1.2*PAULI[0]]])
        detector = sparse.csr_matrix(fock_lift(matrix, states).real)
        combined = sparse.csr_matrix((size, size))
        for index in range(copies):
            term = sparse.kron(sparse.eye(len(states)**index), detector)
            combined += sparse.kron(term, sparse.eye(len(states)**(copies-index-1)))
        blocks.append(combined)
    shift = np.roll(np.eye(points), 1, axis=0)
    kinetic = (2*np.eye(points)-shift-shift.T)/(4*delta**2)
    total = sparse.kron(kinetic, sparse.eye(size))+sparse.block_diag(blocks)
    seed = np.random.default_rng(83).normal(size=points*size)
    _, vectors = eigsh(total.tocsr(), k=1, which='SA', v0=seed, tol=1e-9)
    probability = (vectors[:, 0].reshape(points, size)**2).sum(axis=1)
    return np.dot(probability, 1-np.cos(angles))


if __name__ == '__main__':
    print(f'all-cone spin-connection matrix residual {spin_connection_test():.3g}')
    prior = None
    for size in (64,128,256,512):
        all_cones = np.array([two_lapse_rotating_stretch(size, signs)
                              for signs in product((1,-1),repeat=3)])
        fixed, wrong, position, predicted_bare = all_cones.max(axis=0)
        if prior is not None:
            assert fixed < .27*prior[0] and position < .27*prior[1] and predicted_bare < .27*prior[2]
        prior = fixed,position,predicted_bare
        print(f'{size:3} sites: metric spin error {fixed:.7f}, bare error {wrong:.7f}, '
              f'position transport error {position:.7f}')
    assert all_cones[:,1].min()>.05
    angles = [rotating_stretch(count) for count in (12, 48, 192, 768)]
    assert abs(angles[-1]+np.pi/8) < 8e-6
    print('single-period polar spin angles:', ', '.join(f'{x:.8f}' for x in angles),
          f'analytic limit {-np.pi/8:.8f}')
    flipped, plain = filled_shell_alignment()
    assert flipped > 0 and plain < 0
    print(f'vacuum energy increase on rotating away from the polar orientation: '
          f'{flipped:.8f} (opposite Weyl partners), {plain:.8f} (same partners)')
    ordinary = coordinate_zone_alignment(.3, 64, False)
    slopes = [coordinate_zone_alignment(t, 96, True) for t in (.01, .3, 20.)]
    assert abs(ordinary)<1e-13 and all(s > 0 for s in slopes)
    print('coordinate-sea spin-angle/strain slopes:', f'{ordinary:.8f} for an unfiltered link;',
          ', '.join(f'{s:.8f}' for s in slopes), 'for a taste-resolved link; metric polar −0.25')
    errors = auxiliary_band_energy()
    print('local auxiliary dark-band energy errors:', ', '.join(f'{e:.3g}' for e in errors))
    restored = [filtered_coordinate_slope(h) for h in (1., .5, .25, .125, .0625, .03125)]
    assert abs(restored[-1]+.25) < .004
    print('full coordinate-sea slopes with local auxiliary filters:',
          ', '.join(f'{x:.7f}' for x in restored))
    localization = [rotor_localization(copies) for copies in (1, 2, 3)]
    assert localization[0] > localization[1] > localization[2]
    print('actual quantum rotor error <1-cos(alpha)> for 1, 2, 3 filled detectors:',
          ', '.join(f'{x:.7f}' for x in localization))
