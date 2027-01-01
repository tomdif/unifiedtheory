"""Sharp and time-switched cubic Gowdy interaction on two free Hankel vacua."""
import numpy as np
from scipy.special import hankel2, roots_legendre


def modes(times, cutoff):
    n = np.arange(cutoff+1)
    x = np.outer(times, n)
    x[:, 0] = 1.
    w = np.sqrt(np.pi)/2*hankel2(0, x)
    dw = -np.sqrt(np.pi)/2*n[None, :]*hankel2(1, x)
    w[:, 0], dw[:, 0] = 0., 0.
    return w, dw


def cubic_norm(cutoff, times, weights):
    w, dw = modes(times, cutoff)
    measure = weights*times
    opposite, same = 0., 0.
    for r in range(1, cutoff+1):
        # r>0 and the reversed configuration have equal norms. Sum ordered
        # Q pairs using Wick factor two, including coincident modes.
        k = np.arange(1, cutoff-r+1)
        l = r+k
        B = (k*l)*w[:, k]*w[:, l] - dw[:, k]*dw[:, l]
        component = np.sum((measure*w[:, r])[:, None]*B, axis=0)
        opposite += 8*np.vdot(component, component).real
        k = np.arange(1, r)
        l = r-k
        B = -(k*l)*w[:, k]*w[:, l] - dw[:, k]*dw[:, l]
        component = np.sum((measure*w[:, r])[:, None]*B, axis=0)
        same += 4*np.vdot(component, component).real
    return opposite+same


def checks():
    time = 1.
    # Taking a difference removes the order-one intercept in norm² / cutoff³.
    previous = None
    for cutoff in (64, 128, 256, 512, 1024, 2048):
        norm = cubic_norm(cutoff, np.array([time]), np.array([1.]))
        scaled = norm/cutoff**3
        if previous is not None:
            slope = (scaled-previous)/np.log(2)
            print(f"sharp cutoff {cutoff}, logarithmic slope {slope:.9g}")
        previous = scaled
    assert abs(slope-4/(3*time)) < .02

    w, dw = modes(np.array([time]), 2048)
    k = 2048
    quartic = 2*time*w[0, 1]**2*(k**2*w[0, k]**2-dw[0, k]**2)
    expected = 2*abs(w[0, 1])**2
    np.testing.assert_allclose(abs(quartic)/k, expected, rtol=1e-6)
    print(f"normal-coordinate quartic fixed-pair amplitude / k {abs(quartic)/k:.9g}")

    # h(t) ∝ (1-((t-t0)/width)^2)^4 in its finite support, with unit integral.
    nodes, quadrature = roots_legendre(112)
    weights = quadrature*(1-nodes**2)**4
    weights /= np.sum(weights)
    width = .20
    values = [cubic_norm(c, time + width*nodes, weights) for c in (32, 64, 128)]
    fine_nodes, fine_w = roots_legendre(168)
    fine_w *= (1-fine_nodes**2)**4
    fine_w /= fine_w.sum()
    ref = cubic_norm(128, time + width*fine_nodes, fine_w)
    np.testing.assert_allclose(values[-1], ref, rtol=2e-11)
    assert 0 < values[-1]-values[-2] < .01 and values[-2] > values[0]
    print("finite-duration norm squared at cutoffs 32, 64, 128", [round(v, 8) for v in values])


if __name__ == "__main__":
    checks()
