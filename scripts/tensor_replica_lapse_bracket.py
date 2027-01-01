"""Check the continuum lapse bracket on the unreduced five-vector coframe."""

import numpy as np


def transpose(field):
    return field.swapaxes(-1, -2)


def bracket_check():
    # Full curved three-metrics on a periodic three-torus, varying along x.
    n = 47
    x = 2 * np.pi * np.arange(n) / n
    modes = np.fft.fftfreq(n, 1 / n)
    derivative = np.fft.ifft(
        1j * modes[:, None] * np.fft.fft(np.eye(n), axis=0), axis=0
    ).real

    def diff(field):
        return np.einsum("nm,m...->n...", derivative, field)

    def gram(frame):
        return frame @ transpose(frame) / 5

    def kinetic(frame, momentum):
        metric = gram(frame)
        current = frame @ transpose(momentum)
        trace = np.trace(current, axis1=1, axis2=2)
        square = np.einsum("nij,nji->n", current, current)
        return (square - trace**2 / 2) / (4 * np.sqrt(np.linalg.det(metric)))

    def curvature(lapse, frame):
        metric = gram(frame)
        inv = np.linalg.inv(metric)
        grad = np.zeros((n, 3, 3, 3), dtype=metric.dtype)
        grad[:, 0] = diff(metric)
        connection = np.einsum(
            "nka,nija->nkij",
            inv / 2,
            grad + grad.swapaxes(1, 2) - grad.transpose(0, 2, 3, 1),
        )
        ricci = diff(connection[:, 0])
        ricci[:, :, 0] -= diff(np.einsum("nkik->ni", connection))
        ricci += np.einsum("nkkl,nlij->nij", connection, connection)
        ricci -= np.einsum("nkjl,nlik->nij", connection, connection)
        scalar = np.einsum("nij,nji->n", inv, ricci)
        # Coordinate-volume average throughout. The two inactive torus
        # directions cancel from the comparison.
        return -np.mean(lapse * np.sqrt(np.linalg.det(metric)) * scalar)

    rng = np.random.default_rng(4083)
    frame = np.tile(np.sqrt(5) * np.eye(3, 5), (n, 1, 1))
    frame += (0.16 * np.sin(x)[:, None, None] * rng.normal(size=(3, 5))
              + 0.13 * np.cos(2 * x)[:, None, None] * rng.normal(size=(3, 5)))
    metric = gram(frame)
    assert np.linalg.eigvalsh(metric).min() > 0.3
    inv = np.linalg.inv(metric)
    lapse = 1 + 0.6 * np.sin(x) + 0.2 * np.cos(2 * x)
    other = 1 + 0.5 * np.cos(x) - 0.3 * np.sin(2 * x)
    shift = inv[:, :, 0] * (lapse * diff(other) - other * diff(lapse))[:, None]
    grad_shift = np.zeros((n, 3, 3))
    grad_shift[:, 0] = diff(shift)
    lie_frame = shift[:, 0, None, None] * diff(frame) + grad_shift @ frame
    lie_metric = (shift[:, 0, None, None] * diff(metric)
                  + grad_shift @ metric + metric @ transpose(grad_shift))
    horizontal = (lie_metric @ inv / 2) @ frame
    plus = transpose(frame) @ (inv / 5)
    projector = plus @ frame
    vertical = lie_frame - horizontal
    u = plus @ vertical
    angle = u - (np.eye(5) - projector) @ transpose(u)
    np.testing.assert_allclose(angle + transpose(angle), 0, atol=2e-13)
    np.testing.assert_allclose(frame @ angle, vertical, atol=2e-13)
    projector_speed = np.max(np.abs(shift[:, 0, None, None] * diff(projector)))
    assert projector_speed > 0.05

    worst = 0.0
    for reduced in (False, True):
        for _ in range(3):
            momentum = (np.sin(x)[:, None, None] * rng.normal(size=(3, 5))
                        + np.cos(2 * x)[:, None, None] * rng.normal(size=(3, 5)))
            if reduced:
                pi = momentum[:, :, :3]
                momentum = (pi + transpose(pi)) @ frame / 5
            # Differentiate the original kinetic polynomial in each canonical
            # P component. Then vary the integrated scalar curvature along
            # that exact direction; no curvature-variation identity is used.
            eps = 1e-20
            speed = np.empty_like(momentum)
            for row, col in np.ndindex(3, 5):
                perturbed = momentum.astype(complex)
                perturbed[:, row, col] += 1j * eps
                speed[:, row, col] = kinetic(frame, perturbed).imag / eps
            def cross(first, second):
                step = 1j * eps * second[:, None, None] * speed
                return curvature(first, frame + step).imag / eps

            bracket = cross(lapse, other) - cross(other, lapse)
            predicted = np.sum(momentum * horizontal) / n
            shift_charge = np.sum(momentum * lie_frame) / n
            gauss_charge = np.sum(momentum * (frame @ angle)) / n
            np.testing.assert_allclose(predicted, shift_charge - gauss_charge, atol=5e-13)
            discrepancy = abs(bracket - predicted)
            assert discrepancy < 2e-10
            if reduced:
                assert abs(gauss_charge) < 5e-13
            else:
                assert abs(gauss_charge) > 1e-3
            worst = max(worst, discrepancy)
    print(f"Canonical lapse bracket, six phase points: max error {worst:.2e}")
    print(f"Full-shift replica projector speed: {projector_speed:.4f}")


if __name__ == "__main__":
    bracket_check()
