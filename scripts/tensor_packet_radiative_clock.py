"""Lapse location in the radiative vacuum of the measured quadratic port.

The spatial mesh resolves z only. Both physical transverse shear components
are retained. The zero mode is held apart from the massless Fock modes.
"""
import numpy as np

from tensor_packet_rotation_force import EPS, quat, read


def coframe(amplitudes):
    plus, cross = amplitudes.T
    strain = np.zeros((len(plus), 3, 3))
    strain[:, 0, 0], strain[:, 1, 1] = plus, -plus
    strain[:, 0, 1] = strain[:, 1, 0] = cross
    r = np.hypot(plus, cross)
    shear = np.sinh(r) / np.where(r == 0, 1, r)
    rods = np.tile(np.eye(3), (len(plus), 1, 1))
    rods[:, :2, :2] *= np.cosh(r)[:, None, None]
    return rods + shear[:, None, None]*strain


def outgoing_density(amplitudes, a, length=None):
    rods = coframe(amplitudes)
    if length is not None:
        rods[:, 2, 2] = length
    difference = rods - np.roll(rods, 1, axis=0)
    source = np.einsum('ik,xkb->xib', EPS[:, 2], difference)
    mass = np.einsum('ijk,abc,xkc->xiajb', EPS, EPS, rods).reshape(-1, 9, 9)
    rotation = -np.linalg.solve(mass, source.reshape(-1, 9)[..., None])[..., 0].reshape(-1, 3, 3)
    links = quat(rotation, 1.)
    return read(rods, 1., a, [links, links, links, np.roll(links, -1, axis=0)])


def port_coefficients(a):
    return a**5 * np.array([.75-a*a/2, .25])


def check_native_hessian():
    rng = np.random.default_rng(319)
    for n in (9, 15, 27):
        a = 2*np.pi/n
        amplitudes = rng.normal(size=(n, 2))
        def quadratic_probe(h):
            return (outgoing_density(h*amplitudes, a)+outgoing_density(-h*amplitudes, a))/(2*h*h)
        measured = (4*quadratic_probe(.0006)-quadratic_probe(.0012))/3
        forward = (np.roll(amplitudes, -1, axis=0)-amplitudes)/a
        lap = (forward-np.roll(forward, 1, axis=0))/a
        target = (forward*forward+port_coefficients(a)*lap*lap).sum(axis=1)
        print('Outgoing true TT energy density errors at', n, 'sites',
              np.max(abs(measured-target))/np.max(abs(target)))
        np.testing.assert_allclose(measured, target, rtol=2e-6, atol=2e-7)


def fold(k, n):
    return (k+n//2) % n-n//2


def smear(a, r, rule):
    cosine = np.cos(a*r/2)
    if rule == 'endpoints':
        return cosine, 1.
    if rule == 'midpoint':
        return 1., cosine
    if rule == 'four sites':
        bond = (9*cosine-np.cos(3*a*r/2))/8
        return bond, bond*cosine
    if rule == 'spin trace':
        bond = 2*cosine/(1+cosine*cosine)
        return bond, bond*cosine
    raise ValueError(rule)


def bracket_test(n, polarization, r, s, rule, initial=5):
    a = 2*np.pi/n
    gain = port_coefficients(a)[polarization]
    modes = np.arange(-n//2+1, n//2+1)  # n is odd
    assert n % 2 == 1 and len(modes) == n
    def d(k):
        return 2*np.sin(a*k/2)/a
    def omega(k):
        return abs(d(k))*np.sqrt(1+gain*d(k)**2)
    def spring(l, shift):
        k = fold(l+shift, n)
        sign = (-1.)**((l+shift-k)//n)
        bond, site = smear(a, shift, rule)
        return sign*bond*d(k)*d(l)+gain*site*d(k)**2*d(l)**2
    def drift(l):
        return spring(l, r)-spring(l, s)

    total = r+s
    k = modes
    l = fold(total-k, n)
    valid = (k!=0) & (l!=0)
    k, l = k[valid], l[valid]
    ratio = np.sqrt(omega(k)/omega(l))
    pair = ratio*drift(-l) + drift(-k)/ratio
    continuum_ratio = np.sqrt(abs(k/l))
    continuum = np.where(k+l==total, -(r-s)*(continuum_ratio*l+k/continuum_ratio), 0)
    delta = pair-continuum
    # hbar=1. The extra occupation term is from applying a pair to |1_initial>.
    high = (abs(k)>abs(r)+abs(s)) | (abs(l)>abs(r)+abs(s))
    vacuum_defect = delta @ delta / 8
    extra = np.sum(delta[k==initial]**2)/4
    final = fold(initial+total, n)
    scale = np.sqrt(omega(final)/omega(initial))
    elastic = (scale*drift(initial)-drift(-final)/scale)/2
    physical_scale = np.sqrt(abs(final/initial))
    predicted = (r-s)*(initial*physical_scale+final/physical_scale)/2
    return np.sqrt([vacuum_defect, delta[high] @ delta[high]/8,
                    vacuum_defect+extra+(elastic-predicted)**2]), elastic, predicted


def energy_coefficients(k, l, transfer, n, gain, rule):
    """Pair coefficient before hbar/4. k+l=transfer modulo n."""
    a = 2*np.pi/n
    dk, dl = 2*np.sin(a*k/2)/a, 2*np.sin(a*l/2)/a
    d1, d2 = abs(dk), abs(dl)
    w1, w2 = d1*np.sqrt(1+gain*d1**2), d2*np.sqrt(1+gain*d2**2)
    phase = (-1.)**((k+l-transfer)//n)
    bond, site = smear(a, transfer, rule)
    # Rationalization avoids a loss of precision for folded opposing rays.
    smooth = np.sqrt((1+gain*d1**2)*(1+gain*d2**2))
    opposing = -np.sign(dk*dl)*phase == 1
    difference = np.where(opposing,
                          bond-1+gain*d1*d2*(site-1)
                          - gain*(d1-d2)**2/(smooth+1+gain*d1*d2),
                          -bond+gain*d1*d2*site-smooth)
    return np.sqrt(d1*d2/smooth)*difference, w1, w2


def check_energy_weighted_return():
    for transfer in (1, 3):
        law = (transfer**3-transfer)/12
        for rule in ('endpoints', 'midpoint', 'four sites'):
            for n in (129, 513, 2049):
                k = np.arange(-(n//2), n//2+1)
                l = fold(transfer-k, n)
                keep = (k!=0) & (l!=0)
                k, l = k[keep], l[keep]
                A, wk, wl = energy_coefficients(k, l, transfer, n,
                                                port_coefficients(2*np.pi/n)[0], rule)
                weighted = np.sum((wk+wl)*A*A)/(8*transfer)
            target = law + (transfer**3/12 if rule == 'endpoints' else 0.)
            print('Energy-weighted vacuum return per shear, transfer', transfer,
                  rule, weighted, 'predicted', target)
            np.testing.assert_allclose(weighted, target, atol=1e-4)


def check_direct_fock_product():
    """Compose the two quadratic clocks before projecting the outgoing state."""
    from collections import defaultdict
    from math import sqrt

    n, initial = 13, 2
    a = 2*np.pi/n
    gain = port_coefficients(a)[0]
    modes = tuple(i for i in range(-(n//2), n//2+1) if i)
    # The result is tracked in a normalized occupation basis.
    def act(vector, transfer, rule):
        out = defaultdict(complex)
        def scatter(state, amplitude, create, remove):
            work = list(state)
            for k in remove:
                multiplicity = work.count(k)
                if multiplicity == 0:
                    return
                amplitude *= sqrt(multiplicity)
                work.remove(k)
            for k in create:
                amplitude *= sqrt(1+work.count(k))
                work.append(k)
            out[tuple(sorted(work))] += amplitude
        for k in modes:
            l = fold(transfer-k, n)
            if l:
                c = energy_coefficients(k,l,transfer,n,gain,rule)[0]/4
                for state, value in vector.items():
                    scatter(state, value*c, (k,l), ())
                    scatter(state, value*c, (), (-k,-l))
            l = fold(k-transfer, n)
            if l:
                c,wk,wl = energy_coefficients(k,-l,transfer,n,gain,rule)
                for state,value in vector.items():
                    scatter(state, value*(c/2+np.sqrt(wk*wl)), (k,), (l,))
        return out

    for rule in ('endpoints', 'midpoint'):
        r,s = 1,2
        for state in ((), (initial,)):
            first = act(act({state: 1.},s,rule),r,rule)
            second = act(act({state: 1.},r,rule),s,rule)
            physical = defaultdict(complex)
            if state:
                final = initial+r+s
                physical[(final,)] += 1j*(r-s)*sqrt(initial*final)
            for k in range(1,r+s):
                l = r+s-k
                norm = sqrt((1+state.count(k))*(1+state.count(l)+(k==l)))
                physical[tuple(sorted((*state,k,l)))] += -1j*(r-s)*sqrt(k*l)*norm/2
            error = sum(abs((first.get(key,0)-second.get(key,0))/1j
                            -physical.get(key,0))**2
                        for key in set(first)|set(second)|set(physical))**.5
            predicted = bracket_test(n,0,r,s,rule,initial)[0][2 if state else 0]
            print('Direct two-clock Fock norm defect', rule, state, error, predicted)
            np.testing.assert_allclose(error, predicted, atol=5e-11)


def curved_wave_operators(length, vertex, face, gain):
    """Two reflected unit-port Hessians on a reparametrized flat background."""
    n = len(length)
    a = 2*np.pi/n
    inv = 1/length
    eye = np.eye(n)
    D = (np.roll(eye, -1, axis=0)-eye)/a
    left = -D.T
    outgoing = D @ (inv[:, None]*left)
    incoming = left @ (inv[:, None]*D)
    if face is None:
        spring_weight = (vertex*np.roll(inv,-1)+inv*np.roll(vertex,-1))/2
        plus, minus = vertex, vertex
    else:
        spring_weight = face*(inv+np.roll(inv,-1))/2
        plus, minus = face, np.roll(face,1)
    spring = D.T @ (spring_weight[:, None]*D)
    spring += gain/2*(outgoing.T @ (plus[:, None]*outgoing)
                      + incoming.T @ (minus[:, None]*incoming))
    return spring/np.sqrt(length[:, None]*length[None, :])


def check_curved_hessian():
    rng = np.random.default_rng(1852)
    n = 15
    a = 2*np.pi/n
    z = np.arange(n)*a
    length = 1+.38*np.cos(z)
    vertex = 1+.30*np.sin(z)+.14*np.cos(2*z)
    face = 1+.30*np.sin(z+a/2)+.14*np.cos(2*z+a)
    amplitudes = rng.normal(size=(n, 2))
    def local(h, rev):
        order = (-np.arange(n))%n if rev else np.arange(n)
        return outgoing_density(h*amplitudes[order], a, length[order])[order]
    for weights in (None, face):
        def energy(h):
            plus, minus = (vertex,vertex) if weights is None else (weights,np.roll(weights,1))
            return np.mean(plus*local(h,False)+minus*local(h,True))/2
        def symmetric(h):
            return (energy(h)+energy(-h))/(2*h*h)
        measured = (4*symmetric(.0006)-symmetric(.0012))/3
        target = 0.
        for k, gain in enumerate(port_coefficients(a)):
            scaled = np.sqrt(length)*amplitudes[:, k]
            target += scaled @ curved_wave_operators(length,vertex,weights,gain) @ scaled/n
        print('Nonuniform true port Hessian, sampled at', 'nodes' if weights is None else 'faces',
              measured, target)
        np.testing.assert_allclose(measured,target,rtol=3e-8)


def distorted_chart_test(n, strength, transfer, rule, polarization=0):
    from scipy.linalg import eigh
    a = 2*np.pi/n
    z = np.arange(n)*a
    measure = 1+strength*np.cos(z)
    def position(x):
        return x+strength*np.sin(x)
    node = np.exp(1j*transfer*position(z))
    face_modes = {'endpoints':None,
                  'coordinate midpoint':np.exp(1j*transfer*position(z+a/2)),
                  'proper midpoint':np.exp(.5j*transfer*(position(z)+position(z+a)))}
    face = face_modes[rule]
    gain = port_coefficients(a)[polarization]
    flat = curved_wave_operators(measure,np.ones(n),None,gain)
    levels, modes = eigh(flat,driver='evd')
    np.testing.assert_allclose(levels[0],0,atol=1e-9)
    omega, U = np.sqrt(levels[1:]), modes[:, 1:]
    restricted = U.T @ curved_wave_operators(measure,node,face,gain) @ U
    prod = omega[:,None]*omega[None,:]
    pair = restricted/np.sqrt(prod)-np.sqrt(prod)*(U.T @ (node[:,None]*U))
    drift_pair = (omega[:,None]+omega[None,:])*pair
    threshold = omega[:,None]+omega[None,:] > 2*transfer+2
    return (np.linalg.norm(drift_pair)/np.sqrt(8),
            np.linalg.norm(drift_pair[threshold])/np.sqrt(8),
            np.sum((omega[:,None]+omega[None,:])*abs(pair)**2)/(8*transfer))


def retiming_bound(n, strength, transfer):
    a = 2*np.pi/n
    z = np.arange(n)*a
    length = 1+strength*np.cos(z)
    proper = lambda x: x+strength*np.sin(x)
    node = np.exp(1j*transfer*proper(z))
    center = np.exp(1j*transfer*proper(z+a/2))
    retimed = np.exp(.5j*transfer*(proper(z)+proper(z+a)))
    gain = port_coefficients(a)[0]
    change = (curved_wave_operators(length,node,retimed,gain)
              - curved_wave_operators(length,node,center,gain))
    limit = np.sqrt(3*np.mean((transfer*strength*np.sin(z)/length**2)**2))/8
    return np.linalg.norm(change)/np.sqrt(2*n), limit


def gaussian_clock_area(n, transfer, rule):
    """Phase of actual Gaussian overlaps around a normal/shift rectangle."""
    from scipy.linalg import eigh, eigvalsh, expm, solve

    a = 2*np.pi/n
    z = np.arange(n)*a
    m = np.cos(transfer*z)
    gain = port_coefficients(a)[0]
    def matrix(frequency):
        vertex = np.cos(frequency*z)
        bond, _ = smear(a,frequency,rule)
        face = None if rule == 'endpoints' else bond*np.cos(frequency*(z+a/2))
        return curved_wave_operators(np.ones(n),vertex,face,gain)
    levels,U = eigh(matrix(0))
    G = np.diag(np.sqrt(levels[1:]))
    U = U[:,1:]
    kinetic = U.T @ (m[:,None]*U)
    spring = U.T @ matrix(transfer) @ U
    generator = -(kinetic@np.diag(levels[1:])-spring)/transfer
    zero = np.zeros_like(G)
    H = np.block([[zero,kinetic],[-spring,zero]])
    D = np.block([[generator,zero],[zero,-generator.T]])
    base = 1j*G
    def move(S,Z):
        q, p = np.split(S@np.vstack([np.eye(n-1),Z]),2)
        return solve(q.T,p.T).T
    def area(step):
        normal, shift = expm(step*H), expm(step*D)
        cycle = [base,move(normal,base),move(shift@normal,base),move(shift,base)]
        phase = 0.
        for Z,Y in zip(cycle,cycle[1:]+cycle[:1]):
            differences = eigvalsh(Y.real-Z.real,Y.imag+Z.imag)
            phase += np.sum(np.arctan(differences))/2
        return phase/step**2
    curvature = (4*(area(.0005)+area(-.0005))/2
                 -(area(.001)+area(-.001))/2)/3
    pair = spring/np.sqrt(G.diagonal()[:,None]*G.diagonal()[None,:])
    pair -= np.sqrt(G.diagonal()[:,None]*G.diagonal()[None,:])*kinetic
    spectral = np.sum((G.diagonal()[:,None]+G.diagonal()[None,:])*pair**2)/(4*transfer)
    print('Gaussian overlap curvature versus spectral sum',rule,curvature,spectral)
    np.testing.assert_allclose(curvature,spectral,atol=4e-7)


def check_distorted_chart():
    for rule in ('endpoints','coordinate midpoint','proper midpoint'):
        for n in (33,65,129,257):
            value = distorted_chart_test(n,.38,1,rule)
            print('Reparametrized flat vacuum r=1',rule,n,
                  'total and high-frequency bracket norm, weighted sum',value)
        if rule == 'coordinate midpoint':
            assert value[0] < .001
        else:
            assert value[0] > 1.
    bound,limit = retiming_bound(257,.38,1)
    print('Relative face displacement, norm lower bound / sqrt(n)',bound,'limit',limit)
    np.testing.assert_allclose(bound,limit,rtol=.0005)


def fluctuating_cell(strain, a, normals):
    """Shared-link ground expectation minus its value at the selected rotation."""
    from tensor_packet_rotation_force import GAIN
    rods = coframe(np.column_stack([strain,np.zeros(3)]))
    def pin(level, noise):
        e = rods[level]
        force = np.einsum('ik,kb->ib', EPS[:,2],e-rods[level-1])
        mass = np.einsum('ijk,abc,kc->iajb',EPS,EPS,e).reshape(9,9)
        mean = -np.linalg.solve(mass,force.ravel()).reshape(3,3)
        d,U = np.linalg.eigh(mass)
        root = (U/np.sqrt(2*GAIN*abs(d))) @ U.T
        return mean, a*(noise @ root).reshape(-1,3,3)
    pins = [pin(level,normals[:,k]) for k,level in enumerate((1,1,1,2))]
    def value(sign):
        links = [quat(mu+sign*noise,1.) for mu,noise in pins]
        return read(rods[1],1.,a,links).mean()
    return (value(-1)+value(1))/2-read(rods[1],1.,a,[quat(mu,1.) for mu,_ in pins])


def check_conditional_hessian():
    from scipy.special import ndtri
    from scipy.stats import qmc
    for n in (33,65,129):
        a = 2*np.pi/n
        results = []
        for seed in (109,171,218,327):
            z = ndtri(qmc.Sobol(36,scramble=True,seed=seed).random_base2(11)).reshape(-1,4,9)
            base = fluctuating_cell(np.zeros(3),a,z)
            def direction(v):
                h=.0015
                return (fluctuating_cell(h*v,a,z)+fluctuating_cell(-h*v,a,z)-2*base)/(2*h*h)
            I = np.eye(3)
            d = np.array([direction(v) for v in I])
            delta = np.diag(d)
            for i,j in ((0,1),(0,2),(1,2)):
                delta[i,j] = delta[j,i] = (direction(I[i]+I[j])-d[i]-d[j])/2
            # This is the entire correction to the three-by-three one-cell
            # Hessian for the plus polarization. Both neighboring gradients
            # use the same pin whenever they share a lattice vertex.
            spring = (np.outer([0,-1,1],[0,-1,1])/a**2
                      + port_coefficients(a)[0]*np.outer([1,-2,1],[1,-2,1])/a**4 + delta)
            offsets = np.arange(-1,2)
            def symbol(k,l,r,midpoint):
                angle = (-k[...,None,None]*offsets[:,None]+l[...,None,None]*offsets[None,:]
                         + (r/2 if midpoint else 0.))
                return np.sum(spring*np.cos(a*angle),axis=(-2,-1))
            wavenumbers = np.arange(-n//2+1,n//2+1)
            far = fold(wavenumbers-1,n)
            valid = (wavenumbers!=0)&(far!=0)
            k,l = wavenumbers[valid],far[valid]
            wk,wl = np.sqrt(symbol(k,k,0,True)),np.sqrt(symbol(l,l,0,True))
            row = [delta.sum(),np.linalg.norm(delta,2)]
            for centered in (False,True):
                excess = symbol(k,l,1,centered)-wk*wl
                response = excess*(wk+wl)/np.sqrt(wk*wl)
                row.append(np.linalg.norm(response)/np.sqrt(8))
            results.append(row)
        avg = np.mean(results,axis=0)
        se = np.std(results,axis=0,ddof=1)/np.sqrt(len(results))
        print('Fluctuating rotations',n,'mass^2 shift, correction norm, two r=1 clock defects',
              avg, 'replicate SE',se)
        assert np.isfinite(avg).all()
    assert avg[2] > 1 and avg[3] < avg[2]/4


def check_vacuum_and_one_quantum():
    for rule in ('endpoints', 'midpoint', 'four sites'):
        norms = []
        for n in (33, 65, 129, 257, 513):
            both = [bracket_test(n, j, 0, 3, rule)[0] for j in range(2)]
            mixed, elastic, target = bracket_test(n, 0, 1, 2, rule)
            if n in (65, 257, 513):
                print(rule, n, 'both-polarization vacuum norm defect',
                      np.linalg.norm([v[0] for v in both]), 'mixed-lapse vacuum and one-quantum',
                      mixed[[0, 2]], 'elastic', elastic, 'target', target)
            norms.append(np.linalg.norm([v[0] for v in both]))
        if rule == 'endpoints':
            np.testing.assert_allclose(norms[-1]/(9*np.sqrt(n)), np.sqrt(6)/8, rtol=.003)
        else:
            assert norms[-1] < .025*norms[0] and mixed[2] < .03

if __name__ == '__main__':
    check_native_hessian()
    check_vacuum_and_one_quantum()
    check_direct_fock_product()
    check_energy_weighted_return()
    check_curved_hessian()
    check_distorted_chart()
    for assignment in ('endpoints','midpoint'):
        gaussian_clock_area(33,3,assignment)
    check_conditional_hessian()
