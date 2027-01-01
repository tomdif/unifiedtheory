"""Check the clock-derived momentum and its strain port in all eight Weyl cones."""

from itertools import product
import numpy as np


PAULI = np.array([[[0, 1], [1, 0]], [[0, -1j], [1j, 0]], [[1, 0], [0, -1]]])


def pauli(v):
    return np.einsum("j,jab->ab", v, PAULI)


def hopping(k, frame, flow_port=True):
    # Microscopic momentum k in lattice units, energy in units 1/h.
    d, c = np.sin(k), np.cos(k)
    if flow_port:
        return pauli(d + c*((frame-np.eye(3)) @ (c*d)))
    return pauli(frame @ d)


def clock(k, transfer, frame):
    return (hopping(k, frame) + hopping(k+transfer, frame))/2


def commutator(k, n, m, frame):
    return 1j*(clock(k+m,n,frame) @ clock(k,m,frame)
               - clock(k+n,m,frame) @ clock(k,n,frame))


def main():
    frame = np.array([[1.3, .23, -.18], [.23, .93, .11], [-.18, .11, 1.21]])
    inverse_metric = frame.T @ frame
    p = np.array([.52, -.72, .21])
    n, m = np.array([.18, -.31, .08]), np.array([-.22, .15, .28])
    corners = list(product([0., np.pi], repeat=3))
    for step in [.16, .08, .04, .02]:
        clocks, metrics, naive = [], [], []
        for corner in corners:
            sign = np.cos(corner)
            k = np.array(corner)+step*p
            # Two different clocks, on a normalized envelope near this cone.
            actual = commutator(k, step*n, step*m, frame)/step**2
            scalar = 1j*(m-n) @ inverse_metric @ (p+(m+n)/2)
            spin = -.5*pauli(np.cross(sign*(frame@n), sign*(frame@m)))
            clocks.append(np.linalg.norm(actual-(scalar*np.eye(2)+spin), 2))
            for port, errors in [(True, metrics), (False, naive)]:
                dispersion = np.linalg.eigvalsh(hopping(k, frame, port))[-1]/step
                errors.append(abs(dispersion**2 - p @ inverse_metric @ p))
            # Independent flat clock current from the commutator with H[1].
            eye = np.eye(3)
            q = step*(n+m)
            from_clocks = commutator(k, np.zeros(3), q, eye)
            expected = .5j*(np.sin(q) @ np.sin(2*k+q))*np.eye(2)
            assert np.linalg.norm(from_clocks-expected) < 2e-13
        print(f"h={step:.2f}: max clock error {max(clocks):.7g}, "
              f"metric error {max(metrics):.7g}, naive {max(naive):.7g}")
        assert max(clocks) < 1.5*step**2 and max(metrics) < 1.5*step**2
        assert max(naive) > .4


if __name__ == "__main__":
    main()
