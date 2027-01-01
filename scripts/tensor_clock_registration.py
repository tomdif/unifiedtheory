"""Check a moving projector's spin response and the regulated scalar-constraint bracket."""
import numpy as np
from scipy.linalg import eigvalsh, expm

from tensor_coframe_curvature_response import clock_channels
from tensor_covariance_exchange import gaussian


def background(x):
    q = np.array([[1.17+.09*np.sin(x[0]), .11*np.cos(x[1]), -.06],
                  [.11*np.cos(x[1]), .98+.07*np.cos(x[2]), .05*np.sin(x[0]+x[1])],
                  [-.06, .05*np.sin(x[0]+x[1]), 1.04]])
    return q, .13*np.sin(x[2]-x[0])


def verify_registration():
    origin = np.array([.3, -.4, .18])
    gradient = np.array([[.18, -.24, .13], [.11, -.17, .06], [-.12, .07, .08]])
    affine = np.eye(4)*0.
    affine[:3, :3] = gradient
    affine[:3, 3] = [.13, -.21, -.09]
    intrinsic = np.array([[.22, .17, -.03], [.17, -.11, .02], [-.03, .02, .06]])
    clock = .81
    q, _ = background(origin)
    gap = clock/np.sqrt(np.linalg.det(q))

    def ray(t, strength):
        flow = expm(t*affine)
        point = (flow @ np.r_[origin, 1.])[:3]
        shape, angle = background(point)
        jac = flow[:3, :3]
        shape = jac.T @ (shape+t*strength*intrinsic) @ jac
        angle += t*strength*.19
        return np.kron(gaussian(shape, 4), [np.cos(angle), np.sin(angle)])

    v = ray(0., 0.)
    pin = np.eye(len(v))-np.outer(v, v)
    step = 2e-4

    def commutator_drive(strength):
        plus, minus = ray(step, strength), ray(-step, strength)
        projector_change = (np.outer(plus, plus)-np.outer(minus, minus))/(2*step)
        # i[dP,P] from the two nearby projector measurements.
        tangent = projector_change @ v
        return 1j*(np.outer(tangent, v)-np.outer(v, tangent))

    registration = commutator_drive(0.)
    for strength in (0., 1.):
        relative = registration-commutator_drive(strength)
        scale = .015
        level = eigvalsh(gap*pin+scale*relative, subset_by_index=(0, 0))[0]
        measured = -level/scale**2
        expected = strength**2*(np.trace(np.linalg.matrix_power(np.linalg.solve(q, intrinsic), 2))/8+.19**2)/gap
        assert abs(measured-expected) < 8e-5
        print(f"Relative vacuum kinetic coefficient {measured:.9f}, Gaussian continuum {expected:.9f}")


def verify_bracket():
    errors = []
    for count in (20, 40, 80):
        h = 2*np.pi/count
        x = (h*np.arange(count))[:, None]
        first = 1+.25*np.cos(x)
        second = 1+.1*np.sin(x)
        for zz in (.3, -1.):
            pi = np.cos(x)[..., None, None]*np.diag([0., 1., zz])

            def variation(clock, smear):
                # e(t)=I+t*smear*pi gives the metric variation 2*smear*pi.
                shift = .0001*smear[..., None, None]*pi
                return (clock_channels(np.eye(3)+shift, clock, h)
                        -clock_channels(np.eye(3)-shift, clock, h))/.0002

            measured = variation(first, second)-variation(second, first)
            expected = 2*np.mean((first*.1*np.cos(x)+second*.25*np.sin(x))
                                 *(-(1+zz)*np.sin(x)))
            if zz > 0:
                errors.append(abs(measured-expected))
            else:
                assert abs(measured) < 1e-11
    assert errors[-1] < .35*errors[1] < .35**2*errors[0]
    print("Regulated lapse-bracket errors on divergence-free momentum with varying trace", np.array(errors))


def verify_clock_instability():
    errors = []
    for sites in (16, 32, 64):
        h = 2*np.pi/sites
        wave = np.cos(np.arange(sites)*h)[:, None]
        def energy(shape, clock):
            frame = np.exp(shape*wave)[..., None, None]*np.eye(3)
            return clock_channels(frame, 1+clock*wave, h)

        step = 1e-4
        shape = (energy(step, 0)+energy(-step, 0))/step**2
        clock = (energy(0, step)+energy(0, -step))/step**2
        mixed = (energy(step, step)-energy(step, -step)
                 -energy(-step, step)+energy(-step, -step))/(4*step**2)
        hessian = np.array([[shape, mixed], [mixed, clock]])
        eigenvalues = np.linalg.eigvalsh(hessian)
        assert eigenvalues[0] < -3. and eigenvalues[1] > 1.
        errors.append(np.max(abs(hessian-np.array([[-2., -2.], [-2., 0.]]))))
    assert errors[-1] < .3*errors[1] < .3**2*errors[0]
    print(f"Conformal-clock Hessian eigenvalues at 64 sites {eigenvalues}")


if __name__ == "__main__":
    verify_registration()
    verify_bracket()
    verify_clock_instability()
