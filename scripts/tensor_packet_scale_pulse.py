"""Read the response of the two TT wave energies to a physical rod-scale change."""

from functools import lru_cache

import numpy as np

from tensor_lorentz_three_clock import Ports


class ShapePort:
    def __init__(self, polarization, cells, grid=5):
        self.cells = cells
        self.lapse = np.ones((grid, grid, grid))
        self.dl = np.zeros((grid, grid, grid, 3))
        plus = np.diag([1., -1., 0.])
        cross = np.array([[0., 1., 0.], [1., 0., 0.], [0., 0., 0.]])
        tensor = (plus, cross)[polarization]
        wave = np.cos(np.arange(grid) * 2*np.pi/grid)
        self.shape = self.lapse[..., None, None] * wave[None, None, :, None, None] * tensor
        self.eigenvalues, self.frame = np.linalg.eigh(self.shape)
        self.frame_t = self.frame.swapaxes(-1, -2)

    def make(self, point):
        log_b, trace_momentum, amplitude, mode_momentum = point
        metric_diagonal = np.exp(2*log_b + amplitude*self.eigenvalues)
        # q pi = lambda I + P S exactly, also at finite shape amplitude.
        momentum_diagonal = (trace_momentum + mode_momentum*self.eigenvalues) / metric_diagonal
        q = (self.frame * metric_diagonal[..., None, :]) @ self.frame_t
        pi = (self.frame * momentum_diagonal[..., None, :]) @ self.frame_t
        return Ports(q, pi, self.cells)

    @lru_cache(maxsize=256)
    def energy(self, point, lapse_power):
        return -self.make(point).energies(np.exp(lapse_power*point[0])*self.lapse, self.dl)

    def hessian(self, log_b, trace_momentum, lapse_power, step=0.001):
        origin = np.array([log_b, trace_momentum, 0., 0.])
        q, p = step*np.eye(4)[2:]

        def read(shift):
            return self.energy(tuple(origin + shift), lapse_power)

        base = read(0)
        c = (read(q) + read(-q) - 2*base) / step**2
        a = (read(p) + read(-p) - 2*base) / step**2
        mixed = (read(q+p) - read(q-p) - read(-q+p) + read(-q-p)) / (4*step**2)
        return np.array([c, a, mixed])

    def berry(self, point, step=0.00005):
        shifts = step*np.eye(4)
        right = [self.make(point+ds) for ds in shifts]
        left = [self.make(point-ds) for ds in shifts]
        return self.make(point).lagrange_berry(right, left, step)


def retarded_pair(port, lapse_power, omega, curvature, inverse_inertia, berry_jets):
    """Coefficient of the Fourier transform of a weak closed physical scale pulse."""
    canonical = (curvature / inverse_inertia)**0.25
    norm = np.diag([canonical, 1 / canonical])
    norm_inv = np.diag([1 / canonical, canonical])
    f0 = port.berry(np.zeros(4))[2:, 2:]

    def generator(point):
        c, a, g = port.hessian(*point[:2], lapse_power)
        return np.linalg.solve(port.berry(point)[2:, 2:], [[c, g], [g, a]])

    def anomalous(matrix):
        (a, b), (c, d) = norm @ matrix @ norm_inv
        return (a - d + 1j*(b+c))/2

    # F_ww xdot = H_ww x - (d_x F_w,background) x background_dot.
    vary = []
    transport = []
    step = 0.003
    for j, direction in enumerate(np.eye(4)[:2]):
        vary.append(anomalous((generator(step*direction)-generator(-step*direction))/(2*step)))
        # Input jets have indices (wave derivative, background row, wave column).
        fw = -np.array(berry_jets)[:, j, :].T
        transport.append(anomalous(-np.linalg.solve(f0, fw)))
    w = 2j*omega
    # With positive TT energy H=-C, the homogeneous Hamilton equation gives
    # lambda=-b^2 b'/N and hence delta lambda=-F' at a unit background.
    return vary[0] - w*(transport[0]-vary[1]) - w*w*transport[1]


def main():
    rod_shift = 0.075
    expected_berry = np.array([[0., -6., 0., 0.], [6., 0., 0., 0.],
                               [0., 0., 0., -1.], [0., 0., 1., 0.]])
    for cells in [48, 96, 192, 384]:
        spacing = 2*np.pi/cells
        for pol in [0, 1]:
            port = ShapePort(pol, cells)
            curvature, inertia_inverse, cross = port.hessian(0., 0., 0.)
            omega = np.sqrt(curvature * inertia_inverse - cross**2) / abs(port.berry(np.zeros(4))[2,3])
            scale_changes = [np.array([value, 0., 0., 0.]) for value in [-rod_shift, rod_shift]]
            berry_norms = [abs(port.berry(point)[2,3]) for point in scale_changes]
            berry_slope = np.log(berry_norms[1]/berry_norms[0])/(2*rod_shift)
            assert abs(berry_slope) < 2e-7
            # Unit proper lapse (0) and proper lapse equal to rod scale (1).
            for lapse_power in [0., 1.]:
                left, right = [port.hessian(s, 0., lapse_power)
                               for s in [-rod_shift, rod_shift]]
                slopes = np.log(right[:2]/left[:2]) / (2*rod_shift)
                pair = omega * (slopes[0] - slopes[1] + 2*berry_slope) / 2
                print(f"mesh={cells} pol={pol} lapse exponent={lapse_power:g}  "
                      f"Dlog(C,A)={slopes.round(6)}  pair/(hbar*k)={pair:.7f}")
                np.testing.assert_allclose(slopes, [lapse_power+1, lapse_power-3], atol=0.012)
                np.testing.assert_allclose(pair, 2, atol=0.008)
                assert abs(left[2])+abs(right[2]) < 1e-5

            trace_shift = 0.035
            left, right = [port.hessian(0., v, 1.) for v in [-trace_shift, trace_shift]]
            trace_response = (right-left)/(2*trace_shift)
            # Check the mixed symplectic form and its linear-in-wave terms.
            off_axis = np.array([0.035, trace_shift, 0.04, -0.025])
            berry = port.berry(off_axis)
            berry_error = abs(berry-expected_berry).max()
            jets = []
            for direction in np.eye(4)[2:]:
                displaced = 0.025*direction
                jets.append(((port.berry(displaced)-port.berry(-displaced))/0.05)[:2, 2:])
            jet_error = np.max(np.abs(jets))
            print(f"mesh={cells} pol={pol} trace Hessian derivatives={trace_response.round(7)}  "
                  f"off-axis Berry max error={berry_error:.7g} mixed jet={jet_error:.7g}")
            assert np.max(abs(trace_response)) < 4.05*spacing
            assert abs(trace_response[2]) < 1.04*spacing**2
            assert abs(trace_response[1] - 4*pol*spacing) < 2e-5
            assert berry_error < 0.06*spacing**2
            assert jet_error < 2.04*spacing**2
            for lapse_power in [0., 1.]:
                pair = retarded_pair(port, lapse_power, omega, curvature, inertia_inverse, jets)
                print(f"  closed pulse lapse exponent={lapse_power:g} "
                      f"complex pair/k={pair.real:.7f}{pair.imag:+.7f}i")
                if cells == 384:
                    assert abs(pair + 2j) < 0.04


if __name__ == "__main__":
    main()
