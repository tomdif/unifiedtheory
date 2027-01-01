"""Native particle-hole curvature sign and the two-rate test on flat spacetime."""

from itertools import combinations, permutations, product

import numpy as np
from scipy.linalg import eigh, expm
from scipy.special import expit, softmax

from tensor_spectral_price_curvature import EDGES, directions, hinge_angles, tetrahedron_from_edges


def hard_core(matrix):
    """Compression of the native single-polarization seed to binary occupations."""
    n = len(matrix)
    out = np.zeros((1 << n, 1 << n), dtype=matrix.dtype)
    for ket in range(1 << n):
        occupied = [j for j in range(n) if ket & (1 << j)]
        out[ket, ket] = sum(matrix[j, j] for j in occupied)
        for j in occupied:
            for i in range(n):
                if not ket & (1 << i):
                    out[ket ^ (1 << j) ^ (1 << i), ket] = matrix[i, j]
    return out


def timed(matrix, lapse):
    return (lapse[:, None]+lapse[None, :])*matrix/2


def hole_embedding(n, signs):
    full = (1 << n)-1
    block = np.zeros((1 << n,n))
    for x in range(n):
        block[full^(1 << x),x] = signs[x]
    return block


def verify_hole_branch():
    n = 6
    weight = np.array([.83,.57,1.07,.63,.74,1.14])
    adjacency = np.zeros((n,n))
    for i, w in enumerate(weight):
        adjacency[i,(i+1)%n] = adjacency[(i+1)%n,i] = w
    degree = adjacency.sum(axis=1)
    lap = np.diag(degree)-adjacency
    matrix = lap + np.diag([.23,.43,.17,.33,.37,.13])
    signs = (-1.)**np.arange(n)
    holes = hole_embedding(n, signs)
    flip = np.zeros((1 << n,1 << n))
    full = (1 << n)-1
    for word in range(1 << n):
        flip[full^word, word] = np.prod([signs[i] for i in range(n) if word & (1<<i)])

    pulses = [(np.array([.54,1.46,.83,.44,1.53,.64]), .7),
              (np.array([-.4,1.13,1.47,-.32,.76,1.2]), 1.3)]
    envelope = np.arange(1., n+1)
    envelope /= np.linalg.norm(envelope)
    physical = holes @ envelope
    for lapse, duration in pulses:
        target = timed(matrix, lapse)
        native = hard_core(target)
        offset = np.trace(target)
        assert np.linalg.norm(flip.T @ native @ flip + native - offset*np.eye(1 << n)) < 1e-13
        relative = native-offset*np.eye(1 << n)
        physical = expm(-1j*duration*relative)@physical
        envelope = expm(1j*duration*target)@envelope
    error = np.linalg.norm(physical-holes@envelope)
    assert error < 2e-13
    # Timing positive bond energies by the endpoint average changes their diagonal.
    n0 = pulses[0][0]
    adj_time = timed(adjacency,n0)
    bond = np.diag(adj_time.sum(axis=1))-adj_time
    defect = -bond+timed(lap,n0)
    assert np.max(abs(defect - np.diag(lap@n0)/2)) < 2e-15

    # Sign of the gauge-invariant hopping product around an odd loop.
    triangle = np.array([[0.,-.58,-.73],[-.58,0.,-.91],[-.73,-.91,0.]])
    product = np.prod([triangle[i,j] for i,j in combinations(range(3),2)])
    assert product < 0 and -product > 0
    print(f"native holes: two arbitrary clock pulses, all-sector identity, "
          f"and one-hole evolution error {error:.2g}; "
          f"positive-bond timing diagonal defect norm {np.max(abs(defect)):.5f}")


def minkowski_second_derivative():
    n, alpha, eta = 96, .85, 1e-5
    x = np.arange(n)
    adj = np.roll(np.eye(n),1,axis=0)+np.roll(np.eye(n),-1,axis=0)
    lap = 2*np.eye(n)-adj
    slow_ones = np.ones(n)
    ratios = []
    for k in (1,2,4,8):
        mode = np.cos(2*np.pi*k*x/n)
        n0 = 1+eta*mode
        gen = timed(lap,n0)/alpha
        velocity = gen@slow_ones
        initial_t_rate = -velocity/3
        adm_t_rate = -(lap@n0)/(6*alpha)
        assert np.max(abs(initial_t_rate-adm_t_rate)) < 1e-15
        native_v_acc = 6*(velocity*velocity-gen@velocity)
        adm_v_acc = -n0*(lap@n0)
        ratio = (mode@native_v_acc)/(mode@adm_v_acc)
        eigen = 4*np.sin(np.pi*k/n)**2
        assert abs(ratio - 3*eigen/alpha**2) < 4e-9
        ratios.append(ratio)
    assert ratios[-1]/ratios[0] > 40
    print("Minkowski second-derivative ratios (native/ADM) for k=1,2,4,8: "
          +", ".join(f"{v:.7f}" for v in ratios))


def verify_squeezed_quadrature_limit():
    alpha = .85
    errors = []
    for n in (32,64,128,256):
        h = 2*np.pi/n
        delta = h
        x = h*np.arange(n)
        r = 1+.19*np.cos(2*x)-.07*np.sin(x)
        dr = -.38*np.sin(2*x)-.07*np.cos(x)
        ddr = -.76*np.cos(2*x)+.07*np.sin(x)
        p = .13*np.cos(3*x)
        envelope = r+1j*delta*p
        p_target = p.copy()
        free_lap = (2*np.eye(n)-np.roll(np.eye(n),1,axis=0)-np.roll(np.eye(n),-1,axis=0))/h**2
        for offset, strength, shift, duration in ((1.,.27,.4,.26),(-.2,.72,-.3,.31)):
            lapse = offset+strength*np.cos(x+shift)
            dlapse = -strength*np.sin(x+shift)
            ddlapse = -strength*np.cos(x+shift)
            freq, modes = eigh(timed(free_lap,lapse))
            envelope = modes @ (np.exp(2j*delta*duration*freq/alpha)*(modes.T@envelope))
            p_target += 2*duration/alpha*(-lapse*ddr-dlapse*dr-ddlapse*r/2)
        r_error = np.linalg.norm(envelope.real-r)/np.sqrt(n)
        p_error = np.linalg.norm(envelope.imag/delta-p_target)/np.sqrt(n)
        errors.append([r_error,p_error])
    assert max(errors[-1]) < .004 and np.max(np.array(errors[-1])/errors[0]) < .025
    print(f"box-crossing squeezed exchange: curvature position error {errors[0][0]:.3g} -> "
          f"{errors[-1][0]:.3g}, canonical momentum error {errors[0][1]:.3g} -> {errors[-1][1]:.3g}")


def verify_real_pin():
    # One slow qubit controls three ancillary meridian amplitudes. Its bare
    # transverse Hamiltonian tests that the compressed generator drives motion.
    k = np.array([[1.15,-.7,0.],[-.7,1.48,-.51],[0.,-.51,.83]])
    n = len(k)
    lapse = np.array([.7,-.3,1.12])
    matrix = timed(k,lapse)/.8
    relative = hard_core(matrix)-np.trace(matrix)*np.eye(1<<n)
    r = np.array([[.65, .89,1.15],[1.1, .72,.84]])
    slow = .54*np.array([[0.,1.],[1.,0.]])
    init = np.array([1.,0.])
    def target(c):
        dispersion = matrix if c is None else np.linalg.solve(np.eye(n)-matrix/c,matrix)
        return slow-np.diag(np.einsum('ij,jk,ik->i',r,dispersion,r))
    for c in (None, 3.2):
        energy_errors, evolution_errors = [], []
        for eps in (.2,.1,.05,.025):
            bare = np.kron(slow,np.eye(1<<n)) + np.kron(np.eye(2),relative)/eps**2
            enc = np.zeros((len(bare),2))
            for j in range(2):
                proj_sum = np.zeros((1<<n,1<<n))
                gstate = np.array([1.])
                for x in range(n):
                    t = (-1)**x*eps*r[j,x]
                    ray = np.array([t,1.])/np.sqrt(1+t*t)
                    d = np.array([1.,-t])
                    factor = np.outer(d,d)
                    proj_sum += np.kron(np.eye(1<<(n-x-1)),np.kron(factor,np.eye(1<<x)))
                    gstate = np.kron(ray,gstate)
                region = slice(j*(1<<n),(j+1)*(1<<n))
                bare[region,region] += (eps**-4 if c is None else c/eps**2)*proj_sum
                enc[region,j] = gstate
            eig, vec = eigh(bare)
            energy_errors.append(np.max(abs(eig[:2]-np.linalg.eigvalsh(target(c)))))
            state = vec@(np.exp(-1j*1.3*eig)*(vec.T@(enc@init)))
            expected = enc@(expm(-1j*1.3*target(c))@init)
            evolution_errors.append(np.linalg.norm(state-expected))
        assert energy_errors[-1] < energy_errors[0]/45
        assert evolution_errors[-1] < .04 and evolution_errors[-1] < evolution_errors[0]/5
        print(f"real-amplitude comparison, c={c}: energy error {energy_errors[0]:.3g} -> "
              f"{energy_errors[-1]:.3g}, logical evolution error {evolution_errors[-1]:.3g}")


def comparison_hamiltonian(projected):
    """Positive two-cell hoppings depending only on projected differences."""
    h = np.zeros((len(projected),len(projected)))
    for i,j in EDGES:
        diff = projected[j]-projected[i]
        wi, wj = expit(-diff), expit(diff)
        h[i,i] += wj
        h[j,j] += wi
        h[i,j] = h[j,i] = -np.sqrt(wi*wj)
    return h


def compressed_tetra_readings(vertices, rays, bias):
    edges = np.stack([vertices[i]-vertices[j] for i,j in EDGES])
    ex, ey, ez = edges.T
    design = np.column_stack((ex**2,ey**2,ez**2,2*ex*ey,2*ex*ez,2*ey*ez))
    basis = np.linalg.solve(design,np.diag(np.sum(edges**2,axis=1)))
    proj = rays@vertices.T
    contrast = softmax(bias*proj, axis=1)-softmax(-bias*proj, axis=1)
    for proj_test in (proj[0], np.zeros(4), np.array([0.,.2,.2,-.5])):
        for sign in (-1,1):
            logits = bias*sign*proj_test
            h = comparison_hamiltonian(logits)
            eig, _ = eigh(h)
            assert abs(eig[0]) < 2e-14 and eig[1] > 1-2e-13
            assert np.linalg.norm(h@np.sqrt(softmax(logits))) < 4e-14
    readings = []
    for xx,yy,zz,xy,xz,yz in basis.T:
        strain = np.array([[xx,xy,xz],[xy,yy,yz],[xz,yz,zz]])
        readings.append(2*np.mean(np.sum(contrast*(rays@strain@vertices.T),axis=1)))
    return np.array(readings)


def check_regge_exchange():
    # General closed triangulation from the boundary of a nonregular 4-simplex.
    vertices = np.array([[0,0,0,0],[1.1,0,0,0],[-.1,.9,0,0],
                         [.14,.08,1.05,0],[-.07,.13,-.18,1.17]])
    pairs = list(combinations(range(5),2))
    ell = np.array([np.linalg.norm(vertices[i]-vertices[j]) for i,j in pairs])
    adjacency = np.zeros((5,5))
    for (i,j), length in zip(pairs,ell):
        adjacency[i,j] = adjacency[j,i] = 1/length
    lap = np.diag(adjacency.sum(axis=1))-adjacency
    lapse = np.array([1.1,.7,-.32,.8,.51])
    r = np.array([.85,1.13,1.26,.96,.89])
    # The pure hopping term at r=1 vanishes on every geometry.
    assert abs(np.ones(5)@timed(lap,lapse)@np.ones(5)) < 1e-13
    errors = []
    for nrays, bias in ((2048,12), (16384,45), (65536,160)):
        rays = directions(nrays)
        angle_sum = np.zeros(len(pairs))
        valence = np.zeros(len(pairs),dtype=int)
        response = np.zeros(len(pairs))
        for local in combinations(range(5),4):
            ix = [pairs.index((local[i],local[j])) for i,j in EDGES]
            tetra = tetrahedron_from_edges(ell[ix])
            angle_sum[ix] += hinge_angles(tetra)
            valence[ix] += 1
            response[ix] += compressed_tetra_readings(tetra,rays,bias)
        soft_edge = ell*np.tanh(bias*ell/2)
        meter = 2*np.pi*(response-(valence/2-1)*soft_edge)
        exact = ell*(2*np.pi-angle_sum)
        u, expected = np.zeros(5), np.zeros(5)
        for (i,j), measured, hinge in zip(pairs,meter,exact):
            u[[i,j]] += measured/8
            expected[[i,j]] += hinge/8
        predicted = -r@timed(lap+np.diag(expected),lapse)@r
        observed = -r@timed(lap+np.diag(u),lapse)@r
        errors.append(np.max(np.abs(meter-exact)))
    assert errors[-1] < errors[0]/30 and errors[-1] < .002
    assert abs(observed-predicted) < .001 and abs(lapse@expected) > .1
    print(f"coherent tetrahedron comparisons: hinge errors {errors[0]:.3g} -> {errors[-1]:.3g}; "
          f"signed weighted hole energy {observed:.7f} vs {predicted:.7f}; "
          f"pure-exchange missing term at r=1 is {-lapse@expected:.6f}")


def sphere_mesh(divisions):
    # Project a common ordered triangulation of the eight cubical facets
    # of the four-cube onto S^3. Subdivisions agree on shared faces.
    m = divisions
    cube = np.array(list(product(range(m), repeat=3)))
    unit = np.eye(3,dtype=int)
    tets = []
    for normal in range(4):
        axes = np.delete(np.arange(4),normal)
        for boundary in (0,m):
            for perm in permutations(range(3)):
                steps = np.vstack([np.zeros(3,dtype=int),np.cumsum(unit[list(perm)],axis=0)])
                coords = np.full((len(cube),4,4),boundary,dtype=int)
                coords[:,:,axes] = cube[:,None,:]+steps
                tets.append(np.ravel_multi_index(coords.transpose(2,0,1),(m+1,)*4))
    site_ids, simplices = np.unique(np.vstack(tets),return_inverse=True)
    simplices = simplices.reshape(-1,4)
    nodes = 2*np.column_stack(np.unravel_index(site_ids,(m+1,)*4))/m-1
    nodes /= np.linalg.norm(nodes,axis=1)[:,None]
    unmerged = np.sort(simplices[:,EDGES],axis=2)
    edges, incidence = np.unique(unmerged.reshape(-1,2),axis=0,return_inverse=True)
    return nodes,edges,incidence.reshape(-1,6)


def sphere_curvature(nodes, edges, incidence, strain):
    p = nodes.copy()
    p[:,0] *= np.exp(strain)
    p /= np.linalg.norm(p,axis=1)[:,None]
    left, right = p[edges[:,0]], p[edges[:,1]]
    lengths = 2*np.arctan2(np.linalg.norm(left-right,axis=1),np.linalg.norm(left+right,axis=1))
    sq = np.zeros((len(incidence),4,4))
    for j,(i,k) in enumerate(EDGES):
        sq[:,i,k] = sq[:,k,i] = lengths[incidence[:,j]]**2
    gram = .5*(sq[:,0,1:,None]+sq[:,None,0,1:]-sq[:,1:,1:])
    gradients = np.vstack([-np.ones(3),np.eye(3)])
    inner = gradients@np.linalg.inv(gram)@gradients.T
    diagonal = np.diagonal(inner,axis1=1,axis2=2)
    angles = []
    for i,k in EDGES:
        a,b = set(range(4))-{i,k}
        angles.append(np.arccos(np.clip(-inner[:,a,b]/np.sqrt(diagonal[:,a]*diagonal[:,b]),-1,1)))
    deficits = 2*np.pi-np.bincount(incidence.ravel(),weights=np.array(angles).T.ravel())
    lapse = np.mean(nodes[edges,0]**2,axis=1)
    return 2*np.sum(lapse*lengths*deficits)


def check_metric_derivative():
    # g_a is the pullback of the round metric by the radial projection of
    # diag(exp(a),1,1,1); the lapse is fixed in the original coordinates.
    target = np.array([3*np.pi**2, -3*np.pi**2, 1.5*np.pi**2])
    errors = []
    for m in (2,4,8,16):
        nodes, edges, incidence = sphere_mesh(m)
        da = .0006
        minus, base, plus = (sphere_curvature(nodes,edges,incidence,a) for a in (-da,0.,da))
        observed = np.array([base,(plus-minus)/(2*da),(plus+minus-2*base)/da**2])
        errors.append(abs(observed-target))
    assert np.max(errors[-1]/errors[0]) < .04 and np.max(errors[-1]/abs(target)) < .04
    print("closed S^3 weighted Regge energy and metric derivatives: "
          f"{observed.round(5)} vs {target.round(5)} on {len(incidence)} tetrahedra")


def check_twist_bound():
    # Odd prime number of sites makes every partially occupied translation
    # orbit have full length, independently of its internal separations.
    length, g = 7, .73
    lap = g*(2*np.eye(length)-np.roll(np.eye(length),1,axis=0)-np.roll(np.eye(length),-1,axis=0))
    multi = hard_core(lap)
    full = (1 << length)-1
    max_ratio = 0.
    for n in (1,2,3):
        words = [q for q in range(1 << length) if bin(q).count("1")==n]
        ids = {word:i for i,word in enumerate(words)}
        remaining = set(words)
        orbits = []
        while remaining:
            w = min(remaining)
            orbit = []
            for _ in range(length):
                orbit.append(ids[w])
                remaining.remove(w)
                w = ((w << 1)&full)|(w >> (length-1))
            orbits.append(orbit)
        h = multi[np.ix_(words,words)]
        spectrum = []
        for m in range(length):
            columns = np.zeros((len(words),len(orbits)),complex)
            phase = np.exp(2j*np.pi*m*np.arange(length)/length)/np.sqrt(length)
            for j,orbit in enumerate(orbits):
                columns[orbit,j] = phase
            spectrum.append(np.sqrt(np.maximum(0.,np.linalg.eigvalsh(columns.conj().T@h@columns))))
        spectrum = np.array(spectrum)
        for step in (1,2):
            bound = np.sqrt(n*g)*2*abs(np.sin(np.pi*step/length))
            diff = abs(spectrum-np.roll(spectrum,n*step,axis=0))
            max_ratio = max(max_ratio,np.max(diff)/bound)
        # Direct current test before diagonalization, using exact native evolution.
        rng = np.random.default_rng(136+n)
        state = rng.normal(size=len(words))+1j*rng.normal(size=len(words))
        state /= np.linalg.norm(state)
        distance = np.minimum(np.arange(length),length-np.arange(length))
        probes = np.array([sum(distance[i] for i in range(length) if word&(1<<i))/n
                           for word in words])
        current = 2*np.imag(np.vdot(probes*state,h@state))
        energy = np.vdot(state,h@state).real
        assert abs(current) <= 2*np.sqrt(g*energy/n)
    assert 1-2e-7 <= max_ratio <= 1+1e-12
    print(f"all one-, two-, three-particle bands on a ring: largest twist ratio {max_ratio:.8f}")


if __name__ == "__main__":
    verify_hole_branch()
    minkowski_second_derivative()
    verify_squeezed_quadrature_limit()
    verify_real_pin()
    check_regge_exchange()
    check_metric_derivative()
    check_twist_bound()
