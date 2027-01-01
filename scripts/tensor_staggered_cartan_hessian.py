"""A registered SU(2) pulse measurement of the staggered spatial Cartan Hessian."""

import numpy as np
from scipy.linalg import null_space

from compact_tensor_constraint_audit import stencil_symbols
from holomorphic_tensor_phase_audit import symbol_functions
from tensor_packet_oblique_spring import phase_average
from tensor_packet_rotation_force import EPS, AXES, adj, density, mul, quat
from tensor_staggered_spin_curl import AXES as DIRECTIONS
from tensor_staggered_spin_curl import COFRAME, ROTATION, curl


def mass(rotation):
    return np.trace(rotation, axis1=-2, axis2=-1)[..., None, None]*np.eye(3) - rotation.swapaxes(-1, -2)


def stationary(source):
    return source.swapaxes(-1, -2) - .5*np.trace(source, axis1=-2, axis2=-1)[..., None, None]*np.eye(3)


def action(source, rotation):
    return np.sum(rotation*(2*source+mass(rotation)), axis=(-1, -2)).mean()


def pulse_level(source, rotation, amplitude, a):
    """Odd-in-orientation reads for the force and six ordinary SU(2) commutators."""
    axes = np.eye(3)
    fields = amplitude*rotation[..., None]*axes
    pulses = quat(fields, a)
    tags = 2*a*amplitude*source[..., None]*axes
    cost = .5*(density(pulses, tags, 1., a)-density(adj(pulses), tags, 1., a))
    total = cost.sum(axis=(-1, -2))
    for i,j,k in AXES:
        for first,second in (((i,i), (j,j)), ((i,j), (j,i))):
            p = pulses[..., first[0], first[1], :]
            q = pulses[..., second[0], second[1], :]
            commutator = mul(mul(p, q), mul(adj(p), adj(q)))
            total += density(commutator, 2*axes[k], 1., a)
    return np.mean(total)


def gradient(vector, positions, a):
    """One component lives on each parity subgrid; difference across the shared midpoint."""
    shape = (*vector.shape[:-1], 3, 3)
    result = np.empty(shape)
    for i in range(3):
        for j in range(3):
            field = vector[..., j]
            if positions[j,i]:
                result[..., i,j] = (field - np.roll(field, 1, axis=i))/a
            else:
                result[..., i,j] = (np.roll(field, -1, axis=i) - field)/a
    return result


def check_registered_pulses():
    n = 5
    rng = np.random.default_rng(7049)
    h, rotation = rng.normal(scale=.3, size=(2,n,n,n,3,3))
    for a in (.4,.83):
        source = curl(h, COFRAME, ROTATION, a)
        expected = action(source, rotation)
        def coefficient(t):
            return (pulse_level(source,rotation,t,a)+pulse_level(source,rotation,-t,a))/(2*t*t)
        measured = (4*coefficient(.006)-coefficient(.012))/3
        np.testing.assert_allclose(measured, expected, rtol=5e-8, atol=1e-9)
        selected = stationary(source)
        np.testing.assert_allclose(mass(selected), -source, atol=2e-15)

        xi, frame_angle = rng.normal(size=(2,n,n,n,3))
        coordinate = gradient(xi, DIRECTIONS, a)
        frame = np.einsum('iab,...b->...ia', EPS, frame_angle)
        rate = gradient(frame_angle, 1-DIRECTIONS, a)
        coordinate_curl = curl(coordinate, COFRAME, ROTATION, a)
        frame_curl = curl(frame, COFRAME, ROTATION, a)
        np.testing.assert_allclose(coordinate_curl, 0., atol=1e-13)
        np.testing.assert_allclose(frame_curl, mass(rate), atol=1e-13)
        np.testing.assert_allclose(action(source+frame_curl, rotation-rate), expected, atol=1e-13)
        print(f'a={a:g}, SU(2) level coefficient {measured:.11f}, Cartan action {expected:.11f}')


def check_symmetric_symbol():
    evaluate = symbol_functions(stencil_symbols()[0])
    pairs = [(i,i) for i in range(3)] + [(0,1),(1,2),(2,0)]
    norm = np.array([1,1,1,np.sqrt(2),np.sqrt(2),np.sqrt(2)])
    rng = np.random.default_rng(1208)
    momenta = [np.pi*np.array(q) for q in ((1,1,1), (1,0,1), (0,0,1))]
    momenta.extend(rng.uniform(-np.pi,np.pi,(20,3)))
    for q in momenta:
        d = 2*np.sin(q/2)
        cross = np.cross(d,np.eye(3)).T
        phase = np.array([np.exp(.5j*(q[i]+q[j])) for i,j in pairs])
        kernel = np.empty((6,6),complex)
        for col,(i,j) in enumerate(pairs):
            s = np.zeros((3,3),complex)
            s[i,j] = s[j,i] = phase[col].conj()/norm[col]
            source = 1j*cross@s
            force = 1j*cross@stationary(source)
            k = -cross@s@cross.T
            np.testing.assert_allclose(force, k, atol=5e-15)
            kernel[:,col] = [k[a,b] for a,b in pairs]*phase*norm
        gauge,_,constraint,_ = evaluate(q)
        tt = null_space(constraint)
        ell = d@d
        np.testing.assert_allclose(kernel@gauge, 0., atol=2e-14)
        np.testing.assert_allclose(kernel@tt, ell*tt, atol=1e-14)
        np.testing.assert_allclose(np.linalg.eigvalsh(kernel), ell*np.array([-1,0,0,0,1,1]), atol=2e-14)
    print('Coordinate and frame Ward identities, original full gauge symbol, signed trace and both TT helicities passed.')


def check_native_corner():
    q = np.pi*np.array([1,1,0])
    phase = np.exp(.5j*(q[:,None]+q))
    u = np.array([1,-1,0])/np.sqrt(2)
    z = np.array([0,0,1])
    plus = phase*(np.outer(u,u)-np.outer(z,z))/np.sqrt(2)
    cross = phase*(np.outer(u,z)+np.outer(z,u))/np.sqrt(2)
    for a in (0., .5, 1.):
        values = [phase_average(q, mode, a)/8 for mode in (plus,cross)]
        np.testing.assert_allclose(values, [-3+5*a**3-3*a**5, 3+2*a**3], atol=1e-14)
    print('Original same-site signed plaquettes have a negative TT plus polarization throughout 0 < a <= 1.')


if __name__ == '__main__':
    check_native_corner()
    check_registered_pulses()
    check_symmetric_symbol()
