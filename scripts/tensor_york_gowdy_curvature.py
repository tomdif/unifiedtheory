"""Calculate the spatial Ricci tensor of full transverse shapes on a marked torus."""

import numpy as np


def derivative(field):
    count = len(field)
    k = np.fft.fftfreq(count, d=1/count)
    multiplier = (1j*k).reshape((count,) + (1,)*(field.ndim - 1))
    return np.fft.ifft(np.fft.fft(field, axis=0)*multiplier, axis=0).real


def ricci_from_metric(metric):
    inverse = np.linalg.inv(metric)
    # Only theta (coordinate index zero) acts on a metric coefficient.
    dg = np.zeros((len(metric), 3, 3, 3))
    dg[:, 0] = derivative(metric)
    connection = .5*np.einsum('nil,njkl->nijk', inverse,
                              dg + dg.swapaxes(1, 2) - dg.transpose(0, 2, 3, 1))
    ricci = derivative(connection[:, 0])
    trace = np.einsum('niij->nj', connection)
    ricci[:, 0, :] -= derivative(trace)
    ricci += np.einsum('nl,nlij->nij', trace, connection)
    ricci -= np.einsum('nmil,nljm->nij', connection, connection)
    scalar = np.einsum('nij,nji->n', inverse, ricci)
    return scalar


def main():
    theta = 2*np.pi*np.arange(160)/160
    t = .83
    shape = .43*np.sin(theta)+.18*np.cos(3*theta)
    slope = .43*np.cos(theta)-.54*np.sin(3*theta)
    cross = .22*np.sin(2*theta)
    cross_slope = .44*np.cos(2*theta)
    for rod in (np.ones_like(theta), np.exp(.16*np.cos(2*theta)-.08*np.sin(theta))):
        for amplitude in (0., 1.):
            shear = amplitude*cross
            q = np.zeros((len(theta), 3, 3))
            q[:, 0, 0] = rod**2
            q[:, 1, 1] = t*np.exp(shape)
            q[:, 1, 2] = q[:, 2, 1] = q[:, 1, 1]*shear
            q[:, 2, 2] = t*np.exp(-shape) + q[:, 1, 1]*shear**2
            ricci = ricci_from_metric(q)
            predicted = -(slope**2 + np.exp(2*shape)*(amplitude*cross_slope)**2)/(2*rod**2)
            np.testing.assert_allclose(ricci, predicted, atol=2e-11)
            energy = -2*np.pi*np.mean(rod*np.sqrt(np.linalg.det(q))*ricci)
            print(f"rod range {rod.min():.3f} to {rod.max():.3f}, cross {amplitude:g}, "
                  f"curvature detector {energy:.9f}, Ricci error {max(abs(ricci-predicted)):.2e}")


if __name__ == "__main__":
    main()
