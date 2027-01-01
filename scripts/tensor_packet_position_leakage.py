"""Two-excitation and full Gaussian actions of the reflected position-clock bracket."""

import numpy as np
from scipy.special import ndtri
from scipy.stats import qmc
import torch
from torch.func import jacrev

from tensor_packet_position_wavefunction import ForceLine, coords, geometric, kinetic_blocks, matrix
from tensor_lorentz_three_clock_inverse import sym


def geometric_flux(q, lapses, derivative, spacing):
    """Conservative scalar advection and the face divergence of the clock one-form."""
    base = geometric(q, lapses, derivative)
    metric = matrix(q)
    N, M = lapses
    alpha = N * derivative(M) - M * derivative(N)
    xi = torch.linalg.inv(metric)[:, :, 2] * alpha[:, None]

    def correction(v, f):
        return (derivative(v*f) - v*derivative(f) - derivative(v)*f) / 2

    contraction = correction(xi[:, None, :], metric).sum(-1)
    ez = torch.tensor([0., 0., 1.])
    face = (N*torch.roll(M, -1) - M*torch.roll(N, -1)) / spacing
    divergence = (face-torch.roll(face, 1)) / spacing
    flux = 2*(divergence-derivative(alpha))[:, None, None] * (ez[:, None]*ez)
    flux += (correction(xi[:, 2, None, None], metric)
             - contraction[:, :, None]*ez - contraction[:, None, :]*ez[:, None])
    return base + coords(flux)


def make_drift(n, variable=False, split=False):
    z = torch.arange(n)*2*np.pi/n
    first = torch.ones_like(z) if variable else torch.cos(z)
    second = torch.cos(z) if variable else torch.sin(z)
    lapses = torch.stack((first, second))
    base = coords(torch.eye(3)).expand(n, -1).clone()
    model = ForceLine(n, n)
    model.single_lapse = True
    sign = torch.tensor([-1., 1., -1.])
    parity = coords(sign[:, None]*sym*sign[None, :])
    reverse = (-torch.arange(n)) % n

    def potential(q):
        first = model.potential(q, lapses)
        second = model.potential(q[reverse] @ parity, lapses[:, reverse])
        return (first+second)/2

    gradient = jacrev(potential)

    def derivative(w):
        return (torch.roll(w, -1, 0) - torch.roll(w, 1, 0))/(2*model.a)

    def drift(q):
        v = gradient(q)
        source = lapses[1, :, None]*v[0] - lapses[0, :, None]*v[1]
        measured = n*(kinetic_blocks(q) @ source[..., None])[..., 0]
        target = geometric_flux(q, lapses, derivative, model.a) if split else geometric(q, lapses, derivative)
        return measured - target

    if split or not variable:
        np.testing.assert_allclose(drift(base), 0, atol=3e-10)
    return drift, base


def symbols(n, variable=False, split=False):
    drift, base = make_drift(n, variable, split)
    if variable:
        # Shift by pi/2 to read the sine component. Translation covariance
        # implies an input k has exactly two outgoing modes, k-1 and k+1.
        quarter = n//4
        jac = jacrev(lambda q: drift(q)[[0, quarter]])(base).numpy().transpose(0, 1, 3, 2)
        first, second = [np.fft.ifft(row, axis=-1)*n for row in
                         (jac[0], np.roll(jac[1], -quarter, axis=-1))]
        return [(first-1j*off*second).transpose(2, 0, 1)/2 for off in (-1, 1)]
    row = jacrev(lambda q: drift(q)[0])(base).numpy().transpose(1, 0, 2)
    return np.fft.ifft(row, axis=0)*n


def variable_check(n, split):
    minus, plus = symbols(n, True, split)
    symmetric = (plus + np.roll(minus, -1, axis=0).conj().transpose(0, 2, 1))/2
    k = np.fft.fftfreq(n, 1/n)
    high = (abs(k)>1) & (abs(np.roll(k, -1))>1)
    leakage = np.linalg.norm(symmetric[high])
    print(f'{n} sites, split={split}, high-high Hermite norm {leakage:.8g}, '
          f'norm / sqrt(n) {leakage/np.sqrt(n):.8g}', flush=True)
    return leakage


def full_wave(n, width):
    drift, base = make_drift(n, variable=True, split=True)
    # Sites of one color have disjoint differentiation variables in this
    # radius-two drift. Obtain the exact full trace at each Gaussian point.
    colors = 8
    assert n % colors == 0
    def rows(q):
        return drift(q).reshape(-1, colors, 6).sum(0)
    trace_rows = jacrev(rows, chunk_size=8)
    sites = torch.arange(n)
    def residual(q, v):
        jac = trace_rows(q)
        div = jac[sites % colors, :, sites, :].diagonal(dim1=-2, dim2=-1).sum()
        return float((div - (v*drift(q)).sum()/width)/2)

    jacobian = jacrev(drift, chunk_size=8)(base).reshape(6*n, 6*n)
    linear_sq = float(((jacobian+jacobian.T)/2).square().sum()/2)
    adjustments = []
    normals = ndtri(qmc.Sobol(6*n, scramble=True, seed=985).random_base2(3))
    for point in normals:
        v = torch.from_numpy(point.copy()).reshape_as(base)
        positive = residual(base+width*v, v)
        negative = residual(base-width*v, -v)
        tangent = float((torch.trace(jacobian)-v.flatten() @ jacobian @ v.flatten())/2)
        adjustments.append((positive**2+negative**2)/2-tangent**2)
    estimates = [np.sqrt(linear_sq+np.mean(adjustments[:end])) for end in (4,8)]
    print(f'{n} sites, full nonlinear Gaussian actions, width {width:.6g}, '
          f'four and eight antithetic estimates {estimates[0]:.6g}, {estimates[1]:.6g}; '
          f'linearized exact norm {np.sqrt(linear_sq):.6g}', flush=True)
    return estimates[-1]


def longitudinal(n, verify_ports=False):
    a = 2*np.pi/n
    z = torch.arange(n)*a
    h = torch.exp(.4*torch.sin(z))
    length = torch.sqrt(h)
    def D(f):
        return (torch.roll(f,-1,0)-torch.roll(f,1,0))/(2*a)
    if verify_ports:
        for variable in (False,True):
            N = torch.ones_like(z) if variable else torch.cos(z)
            M = torch.cos(z) if variable else torch.sin(z)
            A = (N*torch.roll(M,-1)-M*torch.roll(N,-1))/a
            b = 1/length
            face_flux = A*(b+torch.roll(b,-1))/2
            exact = 2*length*(face_flux-torch.roll(face_flux,1))/a
            drift,base = make_drift(n,variable,True)
            q = base.clone(); q[:,5] = h
            measured = drift(q)+geometric_flux(q,torch.stack((N,M)),D,a)
            np.testing.assert_allclose(measured[:,5],exact,atol=4e-11)
            np.testing.assert_allclose(measured[:,:5],0,atol=4e-11)
    # Exact Jacobian of the length response minus the metric flux response.
    C = np.sin(a)/a
    diff = D(torch.eye(n))
    jacobian = torch.diag(D(1/length)/length-D(h)/(2*h**2)-D(1/h)/2)
    jacobian += (-length[:,None]*h[None,:]**(-1.5)+.5/h[:,None]+.5*h[:,None]/h[None,:]**2)*diff
    jacobian *= C
    modes = torch.linalg.qr(torch.stack((torch.ones_like(z),torch.sin(z),torch.cos(z)),dim=1)).Q
    high = torch.eye(n)-modes@modes.T
    value = float(torch.linalg.norm(high@((jacobian+jacobian.T)/2)@high)/np.sqrt(2*n))
    limit = np.sqrt(3/16*float(torch.mean((.4*torch.cos(z)/h)**2)))
    print(f'{n} sites, longitudinal outgoing pair norm / sqrt(n) {value:.9f}, limit {limit:.9f}',flush=True)
    return abs(value-limit)


if __name__ == '__main__':
    for n in (16, 32, 64, 128, 256):
        original = variable_check(n, False)
        repaired = variable_check(n, True)
    assert abs(original/np.sqrt(n)-np.sqrt(3/8)) < .0001
    assert repaired < .006
    values = [full_wave(n, .05*(2*np.pi/n)**2) for n in (8, 16, 32)]
    assert values[-1] < values[0]
    errors = [longitudinal(n,verify_ports=(n==32)) for n in (32,64,128,256)]
    assert errors[-1] < .00003
