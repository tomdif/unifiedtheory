"""Compute contact, constraint and propagating exchange from the Einstein action."""

import numpy as np

from tensor_five_graviton import ExactWaveCoefficients, WaveCoefficients


# Coordinates (+,-,1,2). A constant reciprocal rescaling of +,- avoids sqrt(2).
ETA = np.array([[0,-1,0,0],[-1,0,0,0],[0,0,1,0],[0,0,0,1]])


def covector(wave):
    energy, x, y, z = wave
    return np.array([-(energy-z)/2, -(energy+z), x, y])


def linear_polarization(p, helicity):
    # e_- = 0 and p.e = 0 solve the linear null constraints. Normalize h:e*=1
    # in its transverse components without taking a square root in the code.
    v = np.array([(p[2]+1j*helicity*p[3])/p[1], 0, 1, 1j*helicity])
    return np.outer(v, v)/2


def vertex(momenta, fields, *, w=None, eta=ETA):
    """Multilinear coefficient of 2 sqrt(-g) R, dropping the boundary divergence."""
    if w is None:
        w = WaveCoefficients(momenta)
    h = w.zeros(4, 4)
    for i, field in enumerate(fields):
        h[1 << i] = field
    ident = w.zeros(4, 4)
    ident[0] = eta
    mixed = h@eta
    inverse = ident.copy()
    power = ident
    for _ in range(len(fields)-2):
        power = -w.mm(power, mixed)
        inverse += power
    trace = np.trace(mixed, axis1=1, axis2=2)
    volume = w.zeros()
    volume[0] = 1
    volume += trace/2
    if len(fields) == 4:
        volume += w.scale(trace, trace)/8 - w.product('sab,sba->', mixed, mixed)/4
    derivative = w.momenta[:, :, None, None]*h[:, None]
    lower = (derivative.swapaxes(1,2)+derivative.transpose(0,2,3,1)-derivative)/2
    gamma = w.product('scd,sdab->cab', inverse, lower)
    pair = w.product('scad,sdbc->ab', gamma, gamma)
    pair -= w.product('scab,sc->ab', gamma, np.trace(gamma, axis1=1, axis2=3))
    return -2*w.scale(volume, w.product('sab,sab->', inverse, pair))[-1]


def components(unit=1.):
    # Four constraint variables followed by two trace-free transverse fields.
    fields = []
    for i,j in [(0,0), (0,2), (0,3), (2,2), (2,2), (2,3)]:
        e = np.full((4,4), unit*0)
        e[i,j] = e[j,i] = unit
        fields.append(e)
    fields[3][3,3] = unit
    fields[4][3,3] = -unit
    return fields


def channel_data(p, fields, left, right, basis, vertex_fn):
    internal = sum(p[left])
    a = np.stack([vertex_fn(np.vstack((p[left], -internal)), [fields[i] for i in left]+[v]) for v in basis])
    b = np.stack([vertex_fn(np.vstack((p[right], internal)), [fields[i] for i in right]+[v]) for v in basis])
    kinetic = np.array([[vertex_fn([internal, -internal], [v,t]) for t in basis] for v in basis])
    return kinetic, a, b


def channel(p, fields, left, right):
    internal = sum(p[left])
    kinetic, a, b = channel_data(p, fields, left, right, components(), vertex)
    eliminated = kinetic[:4,:4]
    cross = kinetic[:4,4:]
    response = np.linalg.solve(eliminated, cross)
    physical = kinetic[4:,4:]-cross.T@response
    np.testing.assert_allclose(physical, -2*(internal@ETA@internal)*np.eye(2), atol=5e-11)
    constraint = -a[:4] @ np.linalg.solve(eliminated, b[:4])
    exchange = -(a[4:]-a[:4]@response) @ np.linalg.solve(physical, b[4:]-b[:4]@response)
    np.testing.assert_allclose(constraint+exchange, -a@np.linalg.solve(kinetic,b), rtol=1e-9, atol=1e-9)
    return constraint, exchange


def diagrams(waves, hs):
    p = np.array([covector(w) for w in waves])
    fields = [linear_polarization(q, h) for q,h in zip(p, hs)]
    contact = vertex(p, fields)
    parts = [channel(p, fields, [0,j], [k for k in (1,2,3) if k != j]) for j in (1,2,3)]
    return contact, np.array(parts)


def check_null_constraints(p, fields, left, induced, basis, eta):
    """Recover trace and angular shift independently from R_{--} and R_{-A}."""
    i, m = left
    k, l = p[i,1], p[m,1]
    total = k+l
    screen = eta[2:,2:]
    qi, qm = fields[i][2:,2:], fields[m][2:,2:]
    gi, gm = screen @ qi, screen @ qm
    overlap = np.trace(gi @ gm)
    trace = (1-k*l/total**2)*overlap
    assert 2*induced[0,3] == trace
    transverse = sum(induced[0,n]*basis[n][2:,2:] for n in (3,4,5))
    shape = (total*(screen @ transverse)-l*(gi @ gm)-k*(gm @ gi))/2
    angular = p[i,2:]+p[m,2:]
    div_minus_grad = shape.T @ angular - angular*np.trace(shape)
    div_minus_grad -= (l*p[i,2:]+k*p[m,2:])*overlap/4
    advection = l*qm @ screen @ fields[i][0,2:] + k*qi @ screen @ fields[m][0,2:]
    shift = advection/total + (2/total**2)*div_minus_grad
    assert list(shift) == [induced[0,1], induced[0,2]]


def run_checks():
    rng = np.random.default_rng(913)
    largest = 0.
    for case in range(6):
        cosine = rng.uniform(-.7, .7)
        ray = np.array([np.sqrt(1-cosine**2), 0, cosine])
        z = np.array([0., 0., 1.])
        waves = np.column_stack(([-1., -1., 1., 1.], [-z, z, ray, -ray]))
        rotation, _ = np.linalg.qr(rng.normal(size=(3, 3)))
        waves[:,1:] = waves[:,1:] @ rotation
        speed = np.array([.16, -.19, .23])
        gamma = 1/np.sqrt(1-speed@speed)
        dot = waves[:,1:] @ speed
        waves[:,1:] += (gamma*waves[:,0]+gamma**2*dot/(1+gamma))[:,None]*speed
        waves[:,0] = gamma*(waves[:,0]+dot)
        p = np.array([covector(w) for w in waves])
        s,t,u = [-(p[0]+q)@ETA@(p[0]+q) for q in p[1:]]
        for hs in ((1,1,1,1), (1,1,1,-1), (-1,-1,1,1)):
            contact, parts = diagrams(waves, hs)
            total = contact+parts.sum()
            expected = abs(s**3/(4*t*u)) if sum(hs) == 0 else 0
            largest = max(largest, abs(abs(total)-expected))
            np.testing.assert_allclose(abs(total), expected, atol=2e-8, rtol=2e-8)
            if case == 0 and sum(hs) == 0:
                print('MHV contributions (contact, constraints, propagating exchange)',
                      contact, parts[:,0].sum(), parts[:,1].sum())
                assert abs(abs(total-parts[:,0].sum())-expected) > .01
    print('largest magnitude error for six boosted configurations and three helicities', largest)


def exact_planar_check():
    from flint import fmpq, fmpq_mat

    one = fmpq(1)
    eta = np.array([[fmpq(int(x)) for x in row] for row in ETA], dtype=object)
    # In planar kinematics y -> i*y converts all helicity tensors to rationals.
    eta[3,3] = -one
    basis = components(one)
    basis[3][3,3], basis[4][3,3] = -one, one
    def exact_vertex(momenta, waves):
        return vertex(momenta, waves, w=ExactWaveCoefficients(momenta, one), eta=eta)
    # With momenta multiplied by 1+t^2 the cleared residual has degree at
    # most 84 (see the derivation in TENSOR_PACKET_SELF_GRAVITY.md).
    samples = [fmpq(1,3)] + [fmpq(i, 97) for i in range(1,85)]
    assert len(set(samples)) == 85
    for t in samples:
        cosine, sine = (1-t*t)/(1+t*t), 2*t/(1+t*t)
        waves = [[-1,-1,0,0],[-1,1,0,0],[1,cosine,0,sine],[1,-cosine,0,-sine]]
        p = np.array([covector([fmpq(val) for val in w]) for w in waves])
        propagators = {}
        for j in (1,2,3):
            q = p[0]+p[j]
            kinetic = [[exact_vertex([q,-q], [e,f]) for e in basis] for f in basis]
            propagators[j] = fmpq_mat(kinetic).inv()
        for hs in ((1,1,1,1), (1,1,1,-1), (-1,-1,1,1)):
            fields = []
            for q,h in zip(p, hs):
                v = np.array([q[2]/q[1], one*0, one, -h*one])
                fields.append(np.outer(v,v)/2)
            entries = [exact_vertex(p, fields)]
            for j in (1,2,3):
                left, right = [0,j], [k for k in (1,2,3) if k != j]
                q = p[0]+p[j]
                def current(indices, virtual):
                    momenta = np.vstack((p[indices], virtual))
                    legs = [fields[i] for i in indices]
                    return fmpq_mat([[exact_vertex(momenta, legs+[e]) for e in basis]])
                induced = -current(left,-q)*propagators[j]
                check_null_constraints(p, fields, left, induced, basis, eta)
                contribution = induced*current(right,q).transpose()
                entries.append(contribution[0,0])
            target = 4/sine**2 if sum(hs) == 0 else 0
            assert sum(entries) == target
            if t == samples[0]:
                print('exact planar helicities, contact and three channels, sum', hs, entries, sum(entries))
    print('85 rational points verify the degree-84 amplitudes and the focusing and angular shift checks')


if __name__ == '__main__':
    run_checks()
    exact_planar_check()
