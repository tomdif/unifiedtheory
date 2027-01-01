"""First and second graph variations of the Hankel and half-space vacua."""
import numpy as np
from scipy.special import hankel2, h2vp, roots_hermitenorm


class Channels:
    def __init__(self, time, order=448):
        self.time = time
        self.x, weights = roots_hermitenorm(order)
        self.weight = np.outer(weights, weights)/(2*np.pi)
        self.mass = np.outer(self.x, self.x)/(2*time)
        self.dlog_g = (1-self.x[:, None]**2)/(2*time)

    def inverse_root(self, n):
        return 1/np.hypot(n, self.mass)

    def variance(self, n):
        return np.sum(self.weight*self.inverse_root(n))/2

    def leg(self, n):
        return np.sum(self.weight*self.dlog_g*self.inverse_root(n))/2

    def mixed(self, n):
        return np.sum(self.weight*self.dlog_g**2*self.inverse_root(n))/2


def wave(n, time):
    n = abs(n)
    return np.sqrt(np.pi*time)/2*hankel2(0, n*time)


def velocity(n, time):
    n = abs(n)
    return wave(n, time)/(2*time) + n*np.sqrt(np.pi*time)/2*h2vp(0, n*time)


def initial_tests(ch):
    time = ch.time
    for n in (1, 3, 5):
        sigma, leg = ch.variance(n), ch.leg(n)
        native_log = (leg-.5j)/sigma
        np.testing.assert_allclose(sigma, abs(wave(n, time))**2, rtol=2e-12)
        np.testing.assert_allclose(native_log, velocity(n, time)/wave(n, time), rtol=2e-11)
    for k, l in [(1, 3), (3, 3)]:
        a, b = 1/ch.inverse_root(k), 1/ch.inverse_root(l)
        direct = np.sum(ch.weight*ch.mass**2/(time*a*b*(a+b)))
        repaired = ch.leg(k)+ch.leg(l)
        exact = np.real(velocity(k,time)*wave(k,time).conj() +
                        velocity(l,time)*wave(l,time).conj())
        difference = np.sum(ch.weight*ch.mass**2*(a-b)**2*(a*a+3*a*b+b*b) /
                            (4*time*a**3*b**3*(a+b)))
        np.testing.assert_allclose([repaired, direct+difference], exact, atol=2e-12)
        print(f"first covariance variation ({k},{l}) per unit lapse Fourier amplitude, "
              f"actual {exact:.11g}, substituted {direct:.11g}, repaired {repaired:.11g}")
    # Fourier component of a genuine positive lapse 1+cos(4z)/2 sends 1 to 5.
    z = 2*np.pi*np.arange(256)/256
    h = 1+np.cos(4*z)/2
    measurement = np.exp(-4j*z)
    eps = 1e-5
    exact_tangent = np.mean((wave(1,time+eps*h)-wave(1,time-eps*h))*measurement)/(2*eps)
    native_tangent = (ch.leg(1)-.5j)/ch.variance(1)*wave(1,time)/4
    np.testing.assert_allclose(native_tangent, exact_tangent, atol=3e-11)
    print(f"complex graph-wave tangent 1→5, absolute error {abs(native_tangent-exact_tangent):.3g}")


def graph_diagonal(ch, h, eps, k, maximum):
    # Ordinary periodic odd modes form a closed sector for the even deformation.
    z = 2*np.pi*np.arange(len(h))/len(h)
    f = ch.time + eps*h
    rate = f/ch.time
    profile_ratio = np.sqrt(rate)[None, :]*np.exp(-np.outer(ch.x**2, rate**2-1)/4)
    physical, port = 0., 0.
    for n in range(-maximum, maximum+1, 2):
        oscillation = np.exp(1j*(n-k)*z)
        physical += abs(np.mean(oscillation*wave(n, f)))**2
        amplitude = np.mean(profile_ratio*oscillation, axis=1)
        port += np.sum(ch.weight*abs(amplitude[:, None])**2*ch.inverse_root(n))/2
    return physical, port


def discrepancy(ch, k, q):
    def b(n):
        return abs(velocity(n, ch.time))**2 - ch.mixed(n)
    return (b(k+q)+b(k-q))/2-b(k)


def second_tests(ch):
    k, q, eps = 1, 4, .0025
    z = 2*np.pi*np.arange(256)/256
    h = np.cos(q*z)
    # The shift z→z+π/q flips the cosine and preserves the diagonal covariance.
    base = np.array(graph_diagonal(ch, h, 0, k, 41))
    expected = discrepancy(ch, k, q)
    for step in (eps, eps/2):
        obs = np.array(graph_diagonal(ch, h, step, k, 41))
        refined = graph_diagonal(ch, h, step, k, 63)
        np.testing.assert_allclose(obs, refined, atol=4e-14)
        got = np.dot([1, -1], 2*(obs-base)/step**2)
        print(f"second graph variation, eps {step}, direct {got:.10g}, prediction {expected:.10g}")
        assert abs(got-expected) < 10*step**2
    for q in (8, 32, 128, 512):
        print(f"q={q}, mismatch / q {discrepancy(ch,k,q)/q:.8g}")
    assert abs(discrepancy(ch,k,512)/512-.5) < .002


if __name__ == "__main__":
    channels = Channels(1.)
    initial_tests(channels)
    second_tests(channels)
