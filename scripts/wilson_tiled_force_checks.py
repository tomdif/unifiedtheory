"""Small periodic Wilson tests for the local force calculation. No asymptotic inputs."""
import argparse
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
import json
from pathlib import Path

import numpy as np

if not __debug__:
    raise RuntimeError("Run the checks with assertions enabled")

OUT = Path(__file__).resolve().parents[1] / "data/wilson_tiled_force_checks.json"
AX = tuple(range(4))


def forward(a, mu):
    return np.roll(a, -1, axis=mu)


def diff(a, mu):
    return forward(a, mu) - a


def adjdiff(a, mu):
    return np.roll(a, 1, axis=mu) - a


def lap(a):
    return sum(adjdiff(diff(a, mu), mu) for mu in AX)


def dot(a, b):
    return np.sum(a*b, axis=-1, keepdims=True)


def mul(p, q):
    x, y = p[..., 1:], q[..., 1:]
    return np.concatenate((p[..., :1]*q[..., :1]-dot(x, y),
                           p[..., :1]*y+q[..., :1]*x+np.cross(x, y)), axis=-1)


def star(p):
    return p*np.array([1, -1, -1, -1])


def expq(x):
    length = np.sqrt(dot(x, x))
    return np.concatenate((np.cos(length), np.sinc(length/np.pi)*x), axis=-1)


def rotate(q, x):
    a = q[..., 1:]
    return x + 2*np.cross(a, q[..., :1]*x+np.cross(a, x))


def transverse(side, rng):
    u = np.zeros((side,)*4+(4, 3))
    for mu, nu in combinations(AX, 2):
        v = rng.normal(size=(side,)*4+(3,))
        u[..., nu, :] += adjdiff(v, mu)
        u[..., mu, :] -= adjdiff(v, nu)
    u /= np.max(np.linalg.norm(u, axis=-1))
    assert np.max(np.abs(sum(adjdiff(u[..., mu, :], mu) for mu in AX))) < 1e-14
    return u


def raw_force(U):
    """Unscaled force on independent positive links, including inverse occurrences."""
    J = np.zeros(U.shape[:-1]+(3,))
    for mu, nu in combinations(AX, 2):
        a = U[..., mu, :]
        b = forward(U[..., nu, :], mu)
        c = forward(U[..., mu, :], nu)
        d = U[..., nu, :]
        ab = mul(a, b)
        abc = mul(ab, star(c))
        word = mul(abc, star(d))
        f = word[..., 1:]
        J[..., mu, :] += f - np.roll(rotate(star(abc), f), 1, axis=nu)
        J[..., nu, :] += np.roll(rotate(star(a), f), 1, axis=mu) - f
    return J


def second_order(u):
    """Separate the adjoint curl of the wedge and the prefix rotations."""
    W = np.zeros_like(u)
    P = np.zeros_like(u)
    for mu, nu in combinations(AX, 2):
        face = (u[..., mu, :], forward(u[..., nu, :], mu),
                -forward(u[..., mu, :], nu), -u[..., nu, :])
        curl = sum(face)
        wedge = sum(np.cross(x, y) for x, y in combinations(face, 2))
        W[..., mu, :] -= adjdiff(wedge, nu)
        W[..., nu, :] += adjdiff(wedge, mu)
        prefix_c = sum(face[:3])
        P[..., mu, :] += np.roll(2*np.cross(prefix_c, curl), 1, axis=nu)
        P[..., nu, :] -= np.roll(2*np.cross(face[0], curl), 1, axis=mu)
    return W, P


def kernel(side):
    """Truncated inverse of the positive periodic Laplacian with its constant mode removed."""
    modes = np.meshgrid(*([np.fft.fftfreq(side)]*4), indexing="ij")
    symbol = sum(4*np.sin(np.pi*k)**2 for k in modes)
    inv = np.zeros_like(symbol)
    np.divide(1, symbol, out=inv, where=symbol > 0)
    G = np.fft.ifftn(inv).real
    radius = np.sqrt(sum((side*k)**2 for k in modes))
    G *= np.maximum(0, 1-(radius/(side/2))**2)**3
    return G, np.exp(-(radius/(side/4))**2)


def convolution(G, a):
    mult = np.fft.fftn(G).reshape(G.shape+(1,)*(a.ndim-4))
    return np.fft.ifftn(mult*np.fft.fftn(a, axes=AX), axes=AX).real


def check_force(cnt, rng):
    side = 6
    G, q = kernel(side)
    delta = np.zeros_like(G)
    delta[(0,)*4] = 1
    psi = delta-lap(G)
    q6 = q[..., None, None]

    def local(a):
        return (q6*convolution(G, a)+convolution(G, q6*a))/2

    for _ in range(12):
        u = transverse(side, rng)
        W, P = second_order(u)
        h = expq(rng.normal(size=(side,)*4+(3,)))
        linear = lap(u)
        errors = []
        for eps in (.04, .02, .01):
            U = expq(eps*u)
            raw = np.stack([mul(mul(star(h), U[..., mu, :]), forward(h, mu))
                            for mu in AX], axis=-2)
            J = raw_force(U)
            assert np.max(np.abs(rotate(h[..., None, :], raw_force(raw))-J)) < 2e-14
            cnt["random_vertex_gauges"] += 1
            errors.append(np.linalg.norm(J-eps*linear-eps**2*(W+P)))
            assert np.linalg.norm(J-eps*linear-eps**2*(W-P)) > 10*errors[-1]
            cnt["inverse_prefix_sign_controls"] += 1
        assert all(7.8 < x/y < 8.2 for x, y in zip(errors, errors[1:]))
        cnt["cubic_taylor_ratios"] += 2
        R = J-eps*linear
        recovered = convolution(psi, eps*u)+convolution(G, J)-convolution(G, R)
        assert np.max(np.abs(recovered-eps*u)) < 2e-14
        # Both uses of the inner identity, one with an extra curl.
        W1, P1 = second_order(recovered)
        assert np.max(np.abs(local(W1+P1)-eps**2*local(W+P))) < 1e-14
        cnt["truncated_green_reconstructions"] += 1
        b = rng.normal(size=u.shape)
        assert abs(np.sum(b*local(u))-np.sum(local(b)*u)) < 1e-11
        # Evaluate the moved discrete Laplacian against a single output row.
        y = tuple(int(k) for k in rng.integers(0, side, 4))
        row = np.roll(G, y, axis=AX)*(q[y]+q)/2
        value = np.tensordot(lap(row), u, axes=(AX, AX))
        assert np.max(np.abs(value-local(linear)[y])) < 2e-14
        cnt["symmetric_green_rows"] += 1


def adjoint_and_trace(cnt, rng):
    # Haar on S^3 pushes onto (t,x_1) as uniform measure on the unit disk.
    # For the field multiplying by i on the left, Dt=-x_1 and Dx_1=t.
    nodes, w = np.polynomial.legendre.leggauss(32)
    r = (1+nodes[:, None])/2
    angle = 2*np.pi*np.arange(96)/96
    t = r*np.cos(angle)
    x = r*np.sin(angle)
    for tilt in (.5, 1., 2., 4., 8., 16.):
        weights = r*w[:, None]*np.exp(tilt*(t-1))
        weights /= weights.sum()
        for _ in range(8):
            a, b, c = rng.uniform(.3, 1., size=3)
            h = 1+a*x+b*t
            v = 1+c*x
            dh = a*t-b*x
            dv = c*t
            # Integral of h times the score contraction = both derivative slots.
            lhs = np.sum(weights*h*v*tilt*x)
            rhs = np.sum(weights*(dh*v+h*dv))
            assert abs(lhs-rhs) < 5e-13
            assert abs(lhs-np.sum(weights*h*dv)) > 1.e-4
            cnt["variable_density_adjoint"] += 1

    for _ in range(48):
        basis = rotate(expq(rng.normal(size=3)), np.eye(3))
        a, b = rng.normal(size=2)
        z, u = rng.normal(size=(2, 3))
        # A leading derivative in the transported input direction has zero
        # contraction. A nonparallel perturbation generally survives.
        remainder = np.cross(z, basis)
        assert np.max(np.abs(np.cross(a*basis, basis))) < 1e-14
        assert np.max(np.abs(np.cross(a*basis+b*remainder, basis)
                             - b*np.cross(remainder, basis))) < 2e-14
        assert np.max(np.abs(np.cross(remainder, basis).sum(0)+2*z)) < 1e-13
        cnt["color_trace_cancellations"] += 1

        # Test both endpoint signs in the link log differential at a nonzero log.
        y, end = rng.normal(size=(2, 3))
        u *= .18
        length = np.linalg.norm(u)
        vel = basis[0]

        def logq(p):
            norm = np.linalg.norm(p[1:])
            return np.arctan2(norm, p[0])*p[1:]/norm

        def perturbed(h):
            return logq(mul(mul(expq(h*y), expq(h*vel)), mul(expq(u), expq(-h*end))))

        total = y + vel - end
        predicted = (total + (1-length/np.tan(length))/length**2
                     * np.cross(u, np.cross(u, total))-np.cross(u, y+vel+end))
        measured = (perturbed(1.e-5)-perturbed(-1.e-5))/(2.e-5)
        assert np.max(np.abs(predicted-measured)) < 3.e-8
        cnt["moving_log_differentials"] += 1


def power_ledger():
    p, s, t, d, eta, start = (Q(x, 1000) for x in (1642, 655, 990, 660, 995, 750))
    costs = {
        "low_frequency": p-t-s,
        "local_l2": p-d-2*s,
        "alignment": p-t-d,
        "defect_cubic": p-3*d,
        "regular_cubic": p+2*s-3*t,
        "uniform_derivative_product": s-d,
        "discarded_centers": 2*s+ d-t-eta,
        "derivative_of_local_cutoff": 2*s-2+2*d-eta,
        "derivative_of_root_cutoff": 2*s-1-start,
        "skew_form": 2*s-2-2*start,
        "spatial_partition": s-t,
        "inner_shells": start-t,
        "input_frame_divergence": p-2+2*s-t,
        "output_frame_divergence": p-2,
        "inner_clearance": s-start,
        "chart_restriction": t-1+Q(1,128),
    }
    assert max(costs.values()) < 0
    assert p/2 > Q(3,4)
    assert p+2*s-2*t > 0
    factor = Q(513, 640)
    result = (2+(p-1)/factor)/3
    assert result == Q(11974, 12825) > Q(14, 15)
    assert Q(14,15)/Q(2,3) == Q(7,5) and Q(14,15)/Q(4,5) == Q(7,6)
    return {"powers_of_B": {k: str(v) for k, v in costs.items()},
            "old_quadratic_exponent_at_new_scales": str(p+2*s-2*t),
            "endpoint_in_b": str(p/2), "coefficient_without_pi_squared": str(result),
            "rounded_down": "14/15"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    counts = Counter()
    rng = np.random.default_rng(102916)
    check_force(counts, rng)
    adjoint_and_trace(counts, rng)
    output = {"counts": counts, **power_ledger(),
              "scope": "Finite algebra, numerical differentiation and exact power comparisons only."}
    record = json.dumps(output, indent=2, sort_keys=True)+"\n"
    if args.write:
        OUT.write_text(record)
    assert OUT.read_text() == record
    print(record, end="")


if __name__ == "__main__":
    main()
