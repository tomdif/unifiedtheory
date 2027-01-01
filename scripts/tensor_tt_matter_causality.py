"""Remote scalar momentum response in the propagating TT spin-wave model."""
import math

import numpy as np
import scipy.integrate as si
import scipy.sparse as sp


def retarded_angular_kernel(time, distance, epsilon):
    """Abel-regularized radial Fourier integral, after azimuthal integration."""
    def integrand(mu):
        weight = (1 + 6*mu**2 + mu**4)/8
        plus, minus = time + distance*mu, time - distance*mu
        radial = epsilon * (plus/(epsilon**2 + plus**2)**2
                            + minus/(epsilon**2 + minus**2)**2)
        return weight*radial/(4*math.pi**2)

    return si.quad(integrand, -1, 1, points=[-time/distance, time/distance],
                   epsabs=1e-10, limit=300)[0]


def kernel_test():
    time, distance = 0.43, 1.4
    exact = -(3*time/distance**3 + time**3/distance**5)/(8*math.pi)
    # Extrapolate the Abel regularization error independently of our closed form.
    v1, v2 = [retarded_angular_kernel(time, distance, epsilon)
              for epsilon in (0.0004, 0.0002)]
    got = 2*v2-v1
    np.testing.assert_allclose(got, exact, rtol=1e-6)
    print(f"Spacelike wave kernel {got:.9f}, exact {exact:.9f}")


def matrix_test():
    """One shared tensor coordinate and two independent scalar probes."""
    cutoff = 7
    identity = sp.eye(cutoff, format="csr")
    annihilator = sp.diags(np.sqrt(np.arange(1, cutoff)), 1, format="csr")
    q = (annihilator + annihilator.T)/math.sqrt(2)
    p = (annihilator - annihilator.T)/(1j*math.sqrt(2))
    number = sp.diags(np.arange(cutoff), format="csr")

    def embed(matrix, site):
        factors = [identity]*3
        factors[site] = matrix
        return sp.kron(factors[0], sp.kron(factors[1], factors[2]), format="csr")

    geom, left, right = [embed(q, i) for i in range(3)]
    pa, pb = embed(p, 1), embed(p, 2)
    target_row = np.ravel_multi_index((0, 1, 1), (cutoff,)*3)
    ca, cb = 0.8, -0.6
    base = sum(embed(number, i) for i in range(3)) + 0.12*(left**4 + right**4)
    v = geom @ (ca*left**2 + cb*right**2)/2
    # 1+g c q+g² c² q² is positive for every real q.
    v2 = geom**2 @ (ca**2*left**2 + cb**2*right**2)/2
    def values(gain):
        ham = base + gain*v + gain**2*v2
        derivatives = []
        op = pb
        for j in range(4):
            derivatives.append(((op@pa-pa@op)/1j)[target_row, 0].real)
            if j < 3:
                op = 1j*(ham@op-op@ham)
        return np.asarray(derivatives)

    gain = 0.03
    def coeff(g):
        return (values(g)+values(-g)-2*values(0))/(2*g*g)
    # Four commutators can only generate a polynomial of bounded degree.
    observed = (4*coeff(gain/2)-coeff(gain))/3
    np.testing.assert_allclose(observed, [0, 0, 0, ca*cb/2], atol=3e-10)
    print(f"Local matter matrix element at orders 0,1,2,3: {observed}")


def lattice_ports(samples):
    """Evaluate the true staggered Fourier TT projection on two local ports.

    Both use (1-r²/b²)_+^6 bumps for the readout and Hessian diag(1,-1,0)/√2
    throughout their supports. Compare against an independently calculated
    continuum torus symbol, using the same discrete samples of the bump.
    """
    box, radius, separation = 4., 0.4, 1.
    step = box/samples
    ix = np.arange(samples)
    x = ((ix+samples//2) % samples - samples//2)*step
    x0, x1, x2 = np.meshgrid(x, x, x, indexing="ij", sparse=True)
    bump = np.maximum(1-(x0**2+x1**2+x2**2)/radius**2, 0.)**6
    bump /= np.sum(bump)*step**3
    derivative = [(np.roll(bump, -1, axis=i)-np.roll(bump, 1, axis=i))/(2*step)
                  for i in range(3)]
    grad = [x0/math.sqrt(2), -x1/math.sqrt(2), 0]
    indices = [(0,0), (1,1), (2,2), (0,1), (1,2), (0,2)]
    fourier = [np.fft.fftn((derivative[i]*grad[j]+derivative[j]*grad[i])/2)
               for i,j in indices]
    w = np.fft.fftn(bump)
    k = 2*math.pi*np.fft.fftfreq(samples)
    ky, kz = np.meshgrid(k, k, indexing="ij")
    native_sum = target_sum = 0.
    for i, kx in enumerate(k):
        q = np.stack(np.broadcast_arrays(kx, ky, kz), axis=-1)
        v = 2*np.sin(q/2)
        length = np.linalg.norm(v, axis=-1, keepdims=True)
        v /= np.where(length>0, length, 1)
        f = np.empty((samples, samples, 3, 3), dtype=complex)
        for raw, (a,b) in zip(fourier, indices):
            f[:,:,a,b] = f[:,:,b,a] = raw[i]*np.exp(-0.5j*(q[:,:,a]+q[:,:,b]))
        fv = (f @ v[..., None])[..., 0]
        vfv = np.sum(v*fv, axis=-1)
        norm = (np.sum(abs(f)**2, axis=(-1,-2)) - 2*np.sum(abs(fv)**2, axis=-1)
                + abs(vfv)**2 - 0.5*abs(np.trace(f,axis1=-2,axis2=-1)-vfv)**2)
        if i == 0:
            norm[0,0] = np.sum(abs(f[0,0])**2)  # all six homogeneous modes
        translate = np.cos(kz*separation/step)
        native_sum += np.sum(translate*norm)
        length = np.linalg.norm(q, axis=-1, keepdims=True)
        u = q/np.where(length>0, length, 1)
        weight = u[:,:,2]**2 + (u[:,:,0]**2-u[:,:,1]**2)**2/4
        if i == 0:
            weight[0,0] = 1.
        target_sum += np.sum(translate*abs(w[i])**2*weight)
    normalization = step**3/samples**3
    return native_sum*normalization, target_sum*normalization


def fast_response():
    weight, first_derivative = lambda t: np.exp(-t), 1.
    kappa = 0.31
    for penalty in [1, 100, 10000]:
        a, b = 1 + penalty, kappa + penalty
        omega = math.sqrt(a*b)
        measured = (a/omega)*si.quad(weight, 0, np.inf, weight="sin", wvar=omega)[0]
        np.testing.assert_allclose(measured, a/(omega**2 + 1), rtol=1e-7)
        assert measured <= (weight(0) + first_derivative)/b
        print(f"Normal penalty {penalty:5}, integrated response {measured:.8f}, "
              f"equal-time slope {a}")


if __name__ == "__main__":
    kernel_test()
    matrix_test()
    results = []
    for samples in (32, 48, 64, 96):
        values = lattice_ports(samples)
        results.append(values)
        print(f"N={samples:3}: native two-port contraction {values[0]:+.8f}, "
              f"continuum torus Hessian {values[1]:+.8f}", flush=True)
    assert results[-1][0] < -0.05
    errors = [abs(a-b) for a,b in results]
    assert errors[-1] < 0.28*errors[1]
    fast_response()
