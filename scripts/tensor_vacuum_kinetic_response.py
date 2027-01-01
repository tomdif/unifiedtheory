"""Vacuum inertia and a two-copy vacuum measurement of gravitational kinetic energy."""
import numpy as np
from scipy.linalg import eigh, eigh_tridiagonal
from scipy.sparse import diags, eye, kron

from tensor_spatial_cauchy import cof


def spin_spectral_response(capacity):
    """Evaluate the spectral sum using all states of three finite spin blocks."""
    n = np.arange(1, capacity+1)
    band = np.sqrt(n*(1-(n-1)/capacity)/2)
    q = diags([band, band], [-1, 1], format='csr')
    unit = eye(capacity+1, format='csr')
    position = []
    for axis in range(3):
        ops = [q if i == axis else unit for i in range(3)]
        position.append(kron(kron(ops[0], ops[1]), ops[2], format='csr'))
    energies = np.indices((capacity+1,)*3).sum(axis=0).ravel()
    vacuum = np.zeros(len(energies))
    vacuum[0] = 1
    symmetric_basis = []
    for i, j in ((0,0), (1,1), (2,2), (0,1), (0,2), (1,2)):
        s = np.zeros((3,3))
        s[i,j] += .5 if i==j else 1/np.sqrt(2)
        s[j,i] += .5 if i==j else 1/np.sqrt(2)
        symmetric_basis.append(s)
    transitions = []
    for s in symmetric_basis:
        v = sum(s[i,j]*(position[i]@(position[j]@vacuum))
                for i, j in zip(*np.nonzero(s)))
        transitions.append(v[1:])
    amplitudes = np.array(transitions)
    inertia = (2*amplitudes/energies[1:]**3)@amplitudes.T
    predicted = np.diag([(1-1/capacity)/8]*3+[1/8]*3)
    np.testing.assert_allclose(inertia, predicted, atol=1e-15)
    return np.diag(inertia)


def make_window(capacity, sigma):
    """Single-block window in Q, evaluated on the actual even-spin ground state."""
    n = np.arange(1, capacity+1)
    band = np.sqrt(n*(1-(n-1)/capacity)/2)
    qvalues, qbasis = eigh_tridiagonal(np.zeros(capacity+1), band)
    window = np.exp(-(qvalues/sigma)**2)/sigma
    # At unit stiffness H(I) = N + 1/2. Other stiffnesses add (a²-1) Q²/2.
    squared_diag = np.r_[0., band**2] + np.r_[band**2, 0.]
    even = np.arange(0, capacity+1, 2)
    def contact(stiffness):
        gain = (stiffness**2-1)/2
        diag = even+.5+gain*squared_diag[even]
        offdiag = gain*(band[:-1]*band[1:])[::2]
        vals, vectors = eigh_tridiagonal(diag, offdiag, select='i', select_range=(0,0))
        # Check that the lowest odd state lies above this even ground state.
        odd = np.arange(1, capacity+1, 2)
        lowest_odd = eigh_tridiagonal(odd+.5+gain*squared_diag[odd],
                                     gain*(band[:-1]*band[1:])[1::2],
                                     eigvals_only=True, select='i', select_range=(0,0))
        assert lowest_odd[0]>vals[0]
        return window @ abs(qbasis[even,:].T@vectors[:,0])**2
    return contact


def two_copy_test(capacity, sigma, e, k, eta):
    contact = make_window(capacity, sigma)
    def pair(shift):
        return np.prod([contact(a) for a in e+shift*k])**2
    return -(pair(eta)+pair(-eta)-2*pair(0))/(2*eta**2)


def retarded_volume(capacity):
    """Measure oriented three-copy volume after independent weak spin kicks."""
    occupation = np.arange(capacity+1)
    band = np.sqrt(occupation[1:]*(1-(occupation[1:]-1)/capacity)/2)
    lower = np.diag(band, 1)
    q, p = lower+lower.T, (lower-lower.T)/1j
    h0 = (p@p+q@q)/2+np.diag(occupation**2/capacity)
    energy, basis = eigh(h0)
    vacuum = basis[:,0]
    e = np.array([[1.13,.2,.13],[.09,.87,-.27],[-.1,.03,1.07]])
    boost = np.array([[.7,.23,-.34],[.11,-.5,.17],[-.12,.08,.24]])

    def volume(t, motion):
        propagation = (basis*np.exp(-1j*t*energy))@basis.conj().T
        evolved = propagation.conj().T@q@propagation
        response = np.empty((3,3))
        for a, j in np.ndindex(response.shape):
            drive = e[a,j]*p-motion[a,j]*q
            response[a,j] = (1j*np.vdot(vacuum, (drive@evolved-evolved@drive)@vacuum)).real
        # The three driven copies are independent, so the mixed derivative of
        # epsilon_abc Q1_a Q2_b Q3_c factorizes into this determinant.
        return np.linalg.det(response)

    def difference(t):
        return volume(t, boost)-volume(t, np.zeros_like(boost))
    # Five-point curvature of the measured response around the undriven time.
    dt = .005
    curvature = (-difference(2*dt)+16*difference(dt)-30*difference(0)
                 +16*difference(-dt)-difference(-2*dt))/(12*dt**2)
    inferred = -curvature/2
    target = -np.sum(e*cof(boost))
    np.testing.assert_allclose(inferred, target, atol=2e-9, rtol=0)
    for t in (-.42, .13, .51):
        np.testing.assert_allclose(volume(t, boost),
                                   np.linalg.det(e*np.cos(t)+boost*np.sin(t)), atol=1e-13)
    return inferred, target


def geometry_checks():
    rng = np.random.default_rng(133)
    for _ in range(20):
        e = np.eye(3)+.12*rng.normal(size=(3,3))
        y = rng.normal(size=(3,3))
        y = (y+y.T)/2
        k = e@y
        area = cof(e)
        area_velocity = area@(np.trace(y)*np.eye(3)-y.T)
        c = np.linalg.solve(area, area_velocity)
        v = np.linalg.det(e)
        # Distinct roles of the Hessians in area-velocity and boost coordinates.
        shape_form = v*(np.trace(c@c)-np.trace(c)**2/2)
        kinetic = -np.sum(e*cof(k))
        np.testing.assert_allclose(shape_form, 2*kinetic, atol=1e-13)
        for eta in (.03, .10):
            pair = lambda shift: np.linalg.det(e+shift*k)
            assert min(pair(eta),pair(-eta))>0
            centered = -(pair(eta)+pair(-eta)-2*pair(0))/(2*eta**2)
            np.testing.assert_allclose(centered, kinetic, atol=1e-12)
    # A twice-differentiated single contact in the affine area coordinates.
    direction = area_velocity
    delta = .0001
    contact = lambda x: np.sqrt(np.linalg.det(area+x*direction))
    numeric = -2*(contact(delta)+contact(-delta)-2*contact(0))/delta**2
    np.testing.assert_allclose(numeric, shape_form, rtol=3e-6, atol=3e-7)


if __name__ == '__main__':
    geometry_checks()
    for r in (1, 3, 8):
        measured, target = retarded_volume(r)
        print(f'R={r}: signed kinetic from vacuum time response {measured:.9f}, target {target:.9f}')
        inertia = spin_spectral_response(r)
        print(f'R={r}: diagonal vacuum inertia {inertia[0]:.8f}, off-diagonal {inertia[3]:.8f}')
    e = np.array([1.12, .89, 1.05])
    for name,k in [('shear',np.array([.8,-.6,0.])), ('expansion',.6*e)]:
        target = -np.dot(e, np.diag(cof(np.diag(k))))
        for r,sigma in ((48,.4), (128,.26), (320,.18), (640,.12)):
            measured = two_copy_test(r,sigma,e,k,.18)
            print(f'{name}, R={r}, width={sigma:.2f}, vacuum {measured:.6f}, target {target:.6f}')
        assert abs(measured/target-1)<.11
