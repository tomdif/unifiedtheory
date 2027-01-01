"""Compare the true Gaussian clock derivative with a reference phase on a bent slice."""

import numpy as np
from scipy.integrate import solve_ivp
from scipy.linalg import eigh


def lattice_kernel():
    n, mass = 5, .8
    h = 2*np.pi/n
    sites = np.indices((n, n, n)).reshape(3, -1).T
    modes = np.rint(np.fft.fftfreq(n, 1/n)).astype(int)[sites]
    fourier = np.exp(1j*h*sites @ modes.T)/n**1.5
    frequency = np.sqrt(mass**2+np.sum((2*np.sin(h*modes/2)/h)**2, axis=1))
    rng = np.random.default_rng(1243)
    lapse = rng.uniform(.2, 1.8, size=(n, n, n))
    square = mass**2*np.diag(lapse.ravel())
    for i in range(3):
        identity = np.eye(n**3).reshape(n, n, n, -1)
        d = ((np.roll(identity, -1, axis=i)-identity)/h).reshape(n**3, n**3)
        edge = (lapse+np.roll(lapse, -1, axis=i)).ravel()/2
        square += d.T @ (edge[:, None]*d)

    multiplication = fourier.conj().T @ (lapse.ravel()[:, None]*fourier)
    direct = fourier.conj().T @ square @ fourier-frequency[:, None]*multiplication*frequency[None, :]
    k, l = modes[:, None, :], modes[None, :, :]
    normal_second = 2*np.sin((k-l)*h/2)/h
    velocity = (2*np.sin((k+l)*h/2)/h)/(frequency[:, None]+frequency[None, :])[..., None]
    expected = -.5*(np.sum(normal_second**2, axis=-1)-np.sum(velocity*normal_second, axis=-1)**2)*multiplication
    error = np.linalg.norm(direct-expected, 2)
    assert np.linalg.norm(direct, 2) > .3 and error < 2e-13
    print(f"125-mode clock derivative norm {np.linalg.norm(direct, 2):.8f}, curvature-phase defect {error:.3g}")

    # The real-time covariance derivative also follows from the canonical kick.
    precision = ((fourier*frequency) @ fourier.conj().T).real
    eigenvalues = eigh(precision, eigvals_only=True)
    assert min(eigenvalues) > 0.
    real_expected = (fourier @ expected @ fourier.conj().T).real
    covariance = np.linalg.inv(precision)/2
    cross_rate = (np.diag(lapse.ravel()) @ precision)/2-covariance @ square
    assert np.max(abs(cross_rate+covariance @ real_expected)) < 1e-13


def frequency_shells():
    # One spatial Fourier component Q=(0,0,2); p=(k+l)/2 is integral.
    mass, cutoffs = 1., np.array([8, 16, 32, 64])
    axis = np.arange(-max(cutoffs), max(cutoffs)+1)
    x, y = np.meshgrid(axis, axis, indexing="ij")
    transverse = x*x+y*y
    totals = np.zeros((len(cutoffs), 3))
    for z in axis:
        radius_sq = transverse+z*z
        wk = np.sqrt(mass**2+transverse+(z+1)**2)
        wl = np.sqrt(mass**2+transverse+(z-1)**2)
        exact = -.5*(4-(4*z/(wk+wl))**2)
        leading = -.5*(4-4*z*z/np.maximum(1, radius_sq))
        trace_only = -4/3
        data = np.stack([exact**2, (exact-leading)**2, (exact-trace_only)**2], axis=-1)/(8*wk*wl)[..., None]
        for i, cutoff in enumerate(cutoffs):
            totals[i] += data[radius_sq <= cutoff**2].sum(axis=0)
    slopes = np.diff(totals, axis=0)/np.diff(cutoffs)[:, None]
    predicted = np.pi*2**4/15
    assert abs(slopes[-1, 0]/predicted-1) < .002
    assert abs(slopes[-1, 2]/slopes[-1, 0]-1/6) < .002
    assert slopes[-1, 1] < .09*slopes[-2, 1]
    print(f"Bare UV variance slope {slopes[-1, 0]:.7f}, predicted {predicted:.7f}")
    print(f"Trace-only residual fraction {slopes[-1, 2]/slopes[-1, 0]:.7f}")
    print(f"After principal extrinsic-curvature phase, cumulative variance {totals[:, 1]}")


def radiative_phase():
    # A physical shear along the direction orthogonal to its wave vector.
    # Fix transverse wave numbers (1,0), so the oscillators over x interact
    # through the changing transverse gradient energy.
    n, mass, eta = 11, .8, .40
    h = 2*np.pi/n
    x = np.arange(n)*h
    omega = 2*np.sin(h)/h
    d = (np.roll(np.eye(n), -1, axis=0)-np.eye(n))/h
    spring = d.T @ d+(1+mass**2)*np.eye(n)
    squares, basis = eigh(spring)
    blank = (basis*np.sqrt(squares)) @ basis.T
    k = np.exp(1j*x)/np.sqrt(n)
    l = k.conj()
    gap = 2*np.sqrt(1+mass**2+(2*np.sin(h/2)/h)**2)
    delta = .004
    def solve(strength):
        def rhs(time, flat):
            gamma = flat.reshape(n, n)
            shape = strength*np.cos(2*x)*np.sin(omega*time)*np.exp(eta*time)/omega
            instantaneous = spring+np.diag(np.expm1(-2*shape))
            return (-1j*(gamma @ gamma-instantaneous)).ravel()
        result = solve_ivp(rhs, (-44., 0.), blank.astype(complex).ravel(),
                           method="DOP853", first_step=.025, max_step=.20,
                           rtol=2e-10, atol=2e-12, t_eval=[0.])
        assert result.success
        return k.conj() @ result.y[:, -1].reshape(n, n) @ l
    response = (solve(delta)-solve(-delta))/(2*delta)
    prediction = -1j/((gap-1j*eta)**2-omega**2)
    assert abs(response-prediction) < 3e-6
    print(f"Radiative vacuum phase at the flat crossing {response:.9f}, clock prediction {prediction:.9f}")

    rng = np.random.default_rng(227)
    largest = 0.
    for _ in range(200):
        k, l = rng.normal(size=(2, 3))
        q = k-l
        wk, wl = np.sqrt(mass**2+np.array([k@k, l@l]))
        total = wk+wl
        raw = rng.normal(size=(3, 3))
        curvature = (raw+raw.T)/2
        stationary = ((wk*wl+k@l+mass**2)*np.trace(curvature)-2*k @ curvature @ l)/total**2
        w = (k+l)/total
        bend = (np.trace(curvature)-w @ curvature @ w)/2
        residual = (q @ curvature @ q-(q@q)*np.trace(curvature))/(2*total**2)
        largest = max(largest, abs(stationary-bend-residual))
    assert largest < 2e-14
    print(f"Arbitrary extrinsic curvature phase decomposition error {largest:.2g}")


if __name__ == "__main__":
    lattice_kernel()
    frequency_shells()
    radiative_phase()
