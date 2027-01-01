"""Two actual Wilson probes, mobile scalar matrix elements, and the TT Green tensor."""
import math

import numpy as np
import scipy.linalg as la

from fast_penalty_dynamics_audit import finite_parent, thin_carrier_constraint
from holomorphic_tensor_phase_audit import finite_operators


def wilson_double_probe():
    electric = np.diag([0., .75, 2.])
    magnetic = np.eye(3) - .5 * (np.diag(np.ones(2), 1) + np.diag(np.ones(2), -1))
    levels, matter = la.eigh(electric + magnetic)
    stresses = np.diag(matter.T @ (magnetic - electric / 2) @ matter)
    print("Wilson plaquette gaps", np.round(levels[1:] - levels[0], 8),
          "shear loads", np.round(stresses[1:] - stresses[0], 8))

    capacity = 1
    penalty, free, spin_states = finite_parent(capacity, thin_carrier_constraint())
    spin = capacity**2 * penalty + free
    energies, states = la.eigh(spin)
    assert energies[1] - energies[0] > .04
    same_states, lowering = finite_operators(12, 6, capacity, 2 * capacity)
    assert same_states == spin_states
    shears = []
    for i in (0, 6):
        op = lowering[i] - lowering[i+2]
        shears.append((op + op.T).toarray() / 2)
    amplitudes = [states[:, 1:].T @ shear @ states[:, 0] for shear in shears]
    chi = 2 * np.dot(amplitudes[0] / (energies[1:] - energies[0]), amplitudes[1])

    ea, eb = .251, .379
    nspin = spin.shape[0]
    uncoupled = np.sort((energies[:, None, None] + ea * levels[None, :, None]
                         + eb * levels[None, None, :]).ravel())
    target = np.array([energies[0] + ea * levels[i] + eb * levels[j]
                       for i, j in ((0, 0), (0, 1), (1, 0), (1, 1))])
    index = np.argmin(abs(uncoupled[:, None] - target[None, :]), axis=0)
    for j in index:
        assert min(abs(np.delete(uncoupled, j) - uncoupled[j])) > 1.e-5

    # Use the actual exponential W(g q) on both sites and diagonalize the
    # complete 49*3*3 carrier. The four reference levels are nondegenerate.
    kin = np.kron(spin, np.eye(9))
    electric_operators = [np.kron(electric, np.eye(3)), np.kron(np.eye(3), electric)]
    magnetic_operators = [np.kron(magnetic, np.eye(3)), np.kron(np.eye(3), magnetic)]
    diagonal_shear = [la.eigh(q) for q in shears]

    def transition_cross_reading(ga, gb):
        joint = kin.copy()
        for gain, unit, (qs, vec), d, m in zip((ga, gb), (ea, eb), diagonal_shear,
                                               electric_operators, magnetic_operators):
            eplus = (vec * np.exp(gain * qs)) @ vec.T
            eminus = (vec * np.exp(-gain * qs)) @ vec.T
            joint += unit * (np.kron((np.eye(nspin) + eplus) / 2, d)
                             + np.kron(eminus, m))
        result = la.eigvalsh(joint, subset_by_index=(0, int(index.max())))[index]
        return np.dot([1, -1, -1, 1], result)

    estimates = []
    for h in (.0032, .0016):
        # Total spin parity makes the simultaneous sign flips unitarily identical.
        estimates.append((transition_cross_reading(h, h) - transition_cross_reading(h, -h))
                         / (2 * h**2))
    measured = (4 * estimates[1] - estimates[0]) / 3
    prediction = -chi * ea * eb * (stresses[1] - stresses[0])**2
    np.testing.assert_allclose(measured, prediction, atol=2e-8)
    print(f"{nspin*9}-state cross-transition energy Hessian {measured:.9f}, "
          f"spectral prediction {prediction:.9f}, spin cross susceptibility {chi:.9f}")


def mobile_scalar():
    """Measure the two independent 3D TT matrix elements by varying q at sites."""
    size, spacing, mass = 12, .6, .81
    x = np.indices((size, size, size))
    def wave(mode):
        return np.exp(2j * np.pi * np.einsum("i,ixyz->xyz", mode, x) / size) / size**1.5
    def gradients(mode):
        phi = wave(mode)
        return np.stack([(np.roll(phi, -1, axis=i) - phi) / spacing for i in range(3)])
    def energy(mode):
        return math.sqrt(mass**2 + np.linalg.norm(gradients(mode))**2)
    plus = np.diag([1., -1., 0.]) / math.sqrt(2)
    cross = np.array([[0., 1., 0.], [1., 0., 0.], [0., 0., 0.]]) / math.sqrt(2)
    strain = np.cos(4*np.pi*x[2] / size)
    def charges(transverse):
        p = (*transverse, -1)
        out = (*transverse, 1)
        gu, gv = gradients(p), gradients(out)
        coeffs = []
        for e in (plus, cross):
            vals, vec = la.eigh(e)
            gu_rot = np.einsum("ij,jxyz->ixyz", vec.T, gu)
            gv_rot = np.einsum("ij,jxyz->ixyz", vec.T, gv)
            delta = .0001
            # Exact difference q^{-1}(+delta)-q^{-1}(-delta) of this unimodular coframe.
            diff = -2*np.sinh(2*delta*vals[:,None,None,None]*strain) / (2*delta)
            da = np.vdot(gv_rot, diff * gu_rot)
            charge = -da / math.sqrt(energy(p)*energy(out))  # remove cosine half-wave
            np.testing.assert_allclose(charge.imag, 0, atol=1e-12)
            coeffs.append(charge.real)
        return np.array(coeffs)
    z = charges((0, 0))
    xbeam, ybeam = charges((1, 0)), charges((0, 1))
    lattice_p2 = (2*math.sin(math.pi/size)/spacing)**2
    expected = lattice_p2 / (math.sqrt(2)*energy((1, 0, -1)))
    np.testing.assert_allclose(z, 0, atol=1e-12)
    np.testing.assert_allclose(xbeam, [expected, 0], rtol=1e-8, atol=1e-12)
    np.testing.assert_allclose(ybeam, [-expected, 0], rtol=1e-8, atol=1e-12)
    print(f"Mobile massive Breit probes, residue with a longitudinal-only beam {z@xbeam:.3g}; "
          f"parallel {xbeam@xbeam:.9f}; orthogonal {xbeam@ybeam:.9f}")
    # A genuine independent lapse experiment: site weights on kinetic and mass,
    # midpoint weights on bonds. Fourier coefficient is twice the cosine probe.
    p, out = (0, 0, -1), (0, 0, 1)
    u, v, gu, gv = wave(p), wave(out), gradients(p), gradients(out)
    e = energy(p)
    me = (e**2+mass**2) * np.vdot(v, strain*u)
    for i in range(3):
        midpoint_lapse = np.cos(4*np.pi*(x[2]+(.5 if i == 2 else 0))/size)
        me += np.vdot(gv[i], midpoint_lapse*gu[i])
    density = me/e
    np.testing.assert_allclose(density, mass**2/e, atol=2e-14)
    print(f"Independent midpoint lapse density {density.real:.9f}, expected m²/E {mass**2/e:.9f}")


def directional_kernel():
    rng = np.random.default_rng(72628)
    def stf():
        a = rng.normal(size=(3, 3))
        return (a+a.T)/2 - np.trace(a)*np.eye(3)/3
    def kernel(a, b, n):
        return (np.sum(a*b)/8 + .75*(n@a@b@n) + 3*(n@a@n)*(n@b@n)/16)
    worst = 0.
    for _ in range(20):
        a, b = stf(), stf()
        n = rng.normal(size=3)
        n /= la.norm(n)
        tangents = la.null_space(n[None,:])
        t = 2*np.pi*np.arange(32)/32
        uvals = (tangents @ np.stack((np.cos(t), np.sin(t)))).T
        integrated = 0.
        for u in uvals:
            p = np.eye(3) - np.outer(u, u)
            projected = p@b@p - np.trace(p@b)*p/2
            integrated += np.sum(a*projected)/len(uvals)
        worst = max(worst, abs(integrated-kernel(a,b,n)))
    assert worst < 1e-13
    e = np.diag([1., 0., -1.])/math.sqrt(2)
    aligned = [kernel(e,e,axis) for axis in np.eye(3)]
    np.testing.assert_allclose(aligned,[19/32, 1/8, 19/32])
    cyclic = e + np.roll(np.roll(e, 1, axis=0), 1, axis=1) + np.roll(np.roll(e, 2, axis=0), 2, axis=1)
    np.testing.assert_allclose(cyclic, 0, atol=0)
    print(f"Independent angular plane integrals: worst error {worst:.2g}; "
          f"principal-axis coefficients {aligned}")



def native_clock_sum_rule():
    # On this periodic two-site native parent the fast row squares and directed
    # edge terms cancel in the staggered clock. This leaves only onsite terms.
    cap = 2
    penalty, free, spin_states = finite_parent(cap, thin_carrier_constraint())
    spin = cap**2 * penalty + free
    energies, states = la.eigh(spin)
    same, lowering = finite_operators(12, 6, cap, 2*cap)
    assert same == spin_states
    ground = states[:,0]
    staggered = np.zeros_like(ground)
    for i in range(2):
        occ = np.array([sum(s[6*i:6*i+6]) for s in spin_states])
        local = .4*(5*occ/(2*cap)+occ**3/cap**2)*ground
        for b in lowering[6*i:6*i+6]:
            q = (b+b.T)/math.sqrt(2)
            ip = (b-b.T)/math.sqrt(2)
            local += (.4*(q @ (q @ ground)) - ip @ (ip @ ground))/2
        staggered += (-1)**i * local / math.sqrt(2)
    gap = energies[1:]-energies[0]
    spectral = abs(states[:,1:].T @ staggered)**2
    m1 = 2*spectral @ gap
    mminus1 = 2*spectral @ (1/gap)
    bracket = 2*staggered @ (spin @ staggered-energies[0]*staggered)
    np.testing.assert_allclose(m1, bracket,atol=1e-12)
    assert min(m1,mminus1)>1e-4
    print(f"Native 784-state clock, k=pi, energy-weighted sum {m1:.9f}, "
          f"static susceptibility {mminus1:.9f}")


def hopping_clock_exchange():
    """The complete virtual one-flip sector for two moving massive flavors."""
    size, speed, kinetic, mass, eps = 7, .83, .35, .78, .77
    pin2 = .019  # Lifts the uniform mode of the finite periodic test.
    eye = np.eye(size)
    bond = eye - np.roll(eye, 1, axis=1)
    lap = bond.T @ bond
    local = []
    for x in range(size):
        left, right = bond[(x-1) % size], bond[x]
        local.append(mass*np.outer(eye[x],eye[x]) +
                     kinetic*(np.outer(left,left)+np.outer(right,right))/2)
    body = sum(local)
    clock = speed*(lap + pin2*eye)/eps**2
    one_flip = (np.kron(clock, np.eye(size**2)) +
                np.kron(eye, np.kron(body, eye) + np.kron(eye, body)))
    def state(p):
        return np.exp(1j*p*np.arange(size))/np.sqrt(size)
    def create(momentum, other, first):
        u, v = state(momentum), state(other)
        return np.stack([np.kron(term @ u,v) if first else np.kron(u,term @ v)
                         for term in local]).ravel()/eps
    def energy(p):
        return mass+4*kinetic*np.sin(p/2)**2
    for p, out in ((-1., 1.), (1.,3.)):
        p *= 2*np.pi/size
        out *= 2*np.pi/size
        q = out-p
        z = energy(out)-energy(p)
        incident = energy(p)+energy(out)
        op = incident*np.eye(size**3)-one_flip
        first = np.column_stack((create(p,out,True),create(p,out,False)))
        last = np.column_stack((create(out,p,False),create(out,p,True)))
        # Real-space site terms, both time orders, no momentum selection in this solve.
        amplitudes = np.sum(last.conj()*la.solve(op,first,assume_a="sym"),axis=0)
        measured = size*sum(amplitudes)
        ec = speed*(4*np.sin(q/2)**2+pin2)/eps**2
        density = mass+4*kinetic*np.cos(q/2)*np.sin(out/2)*np.sin(p/2)
        expected = -2*ec*density**2/(eps**2*(ec**2-z**2))
        np.testing.assert_allclose(measured,expected,rtol=1e-11,atol=1e-12)
        print(f"Moving clock with two mobile particles, transfer {z:.6f}: "
              f"343-state resolvent {measured.real:.9f}, predicted {expected:.9f}")
    # Make the moving-frame infrared and singular fast-clock limits visible.
    p = .19
    for q in (.01, .001, .0001):
        z = energy(p+q)-energy(p)
        def dynamic_ratio(duration):
            ec = speed*4*np.sin(q/2)**2/duration**2
            return 1/(1-(z/ec)**2)
        fixed, fast = dynamic_ratio(eps), dynamic_ratio(q)
        assert abs(fixed) < 140*q**2 and abs(fast-1) < q**2
        print(f"q={q:g}, moving/static reduced clock kernel at fixed rate {fixed:.8g}, "
              f"at epsilon=q {fast:.8g}")

def clock_emission_spectral_weight():
    """Full three-dimensional one-flip emission shell for axial massive matter."""
    kinetic, mass, eps, jc = .35, .78, .77, .83
    freq = jc/eps**2
    nodes, weights = np.polynomial.legendre.leggauss(32)
    theta = 2*np.pi*np.arange(64)/64
    for p in (.12, .06, .03, .015):
        speed = 2*kinetic*np.sin(p)
        upper = 2*np.arctan2(kinetic*np.sin(p), kinetic*np.cos(p)+freq)
        z = (nodes+1)*upper/2
        available = speed*np.sin(z)-4*(kinetic*np.cos(p)+freq)*np.sin(z/2)**2
        radius2 = available/(kinetic+freq)
        assert np.all((radius2>0) & (radius2<1))
        u2x = radius2[:,None]*np.cos(theta)**2
        u2y = radius2[:,None]*np.sin(theta)**2
        jac = ((1-u2x/4)*(1-u2y/4))**-.5
        density = mass+4*kinetic*np.cos(z/2)*np.sin(p/2)*np.sin((p-z)/2)
        weighted = np.dot(weights, density**2 * jac.mean(axis=1))*upper/2
        exact = weighted/(4*np.pi*eps**2*(kinetic+freq))
        leading = mass**2*speed/(4*np.pi*eps**2*(kinetic+freq)**2)
        assert abs(exact/leading-1) < 2*p**2
        print(f"Axial moving mass p={p:g}, emission coefficient per lambda² "
              f"{exact:.9g}, lattice/leading {exact/leading:.8f}")


if __name__ == "__main__":
    wilson_double_probe()
    mobile_scalar()
    directional_kernel()
    hopping_clock_exchange()
    native_clock_sum_rule()
    clock_emission_spectral_weight()
