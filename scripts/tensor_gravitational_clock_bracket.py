"""Compare two spatial regulators of the planar gravitational lapse commutator.

All Hamiltonian derivatives use independent canonical areas and boost components.
The TT substitution is made after taking the bracket.
"""
import numpy as np
import torch


def shifts(h):
    def forward(f):
        return (torch.roll(f, -1, 0) - f) / h

    def backward(f):
        return (f - torch.roll(f, 1, 0)) / h

    def average(f):
        return (f + torch.roll(f, -1, 0)) / 2

    return forward, backward, average


def centered(f, h, order):
    nearest = (torch.roll(f, -1, 0) - torch.roll(f, 1, 0)) / (2*h)
    if order == 2:
        return nearest
    return (4/3)*nearest - (torch.roll(f, -2, 0) - torch.roll(f, 2, 0))/(12*h)


def hamiltonian(area, boost, lapse, h, order):
    a, b, c = (area.prod(dim=1, keepdim=True).sqrt()/area).T
    x, y, z = boost.T
    kinetic = -(a*y*z + b*x*z + c*x*y)
    if order:
        def d(f):
            return centered(f, h, order)
        potential = lapse*(a*d(d(b)/c) + b*d(d(a)/c) + d(a)*d(b)/c)
    else:
        d, div, avg = shifts(h)
        potential = lapse*(a*div(d(b)/avg(c)) + b*div(d(a)/avg(c)))
        potential += avg(lapse)*d(a)*d(b)/avg(c)
    return h*(lapse*kinetic + potential).sum()


def canonical_bracket(coframe, boost, first, second, h, order):
    area = (coframe.prod(dim=1, keepdim=True)/coframe).detach().requires_grad_()
    boost = boost.detach().requires_grad_()
    def gradient(lapse):
        return torch.autograd.grad(hamiltonian(area, boost, lapse, h, order), (area, boost))
    ne, nk = gradient(first)
    me, mk = gradient(second)
    # The canonical momentum of E is -K.
    return torch.sum(nk*me-ne*mk)/h


def planar_checks(n=33):
    rng = np.random.default_rng(2190)
    draw = lambda *shape: torch.from_numpy(rng.normal(size=shape))
    h = 2*np.pi/n
    d, _, avg = shifts(h)
    e, k = torch.exp(.2*draw(n, 3)), draw(n, 3)
    a, b, c = e.T
    x, y, z = k.T
    first, second = draw(2, n)
    wedge = avg(first)*d(second) - avg(second)*d(first)
    inverse_metric_shift = wedge/avg(c)**2
    momentum = avg(b*c)*d(x) + avg(a*c)*d(y) - avg(z)*d(a*b)
    correction = h**2/4*(d(z)*d(a)*d(b)-d(x)*d(b)*d(c)-d(y)*d(a)*d(c))
    actual = canonical_bracket(e, k, first, second, h, 0)
    predicted = h*torch.dot(inverse_metric_shift, momentum+correction)
    torch.testing.assert_close(actual, predicted, rtol=2e-13, atol=1e-11)
    assert abs(h*torch.dot(inverse_metric_shift, correction)) > 1e-4

    s, t = .15*draw(n), draw(n)
    tt_frame = torch.stack((1+s, 1-s, torch.ones_like(s)), 1)
    tt_boost = torch.stack((t, -t, torch.zeros_like(t)), 1)
    q, p = np.sqrt(2)*s, np.sqrt(2)*t
    tt_actual = canonical_bracket(tt_frame, tt_boost, first, second, h, 0)
    tt_edge = -h*torch.dot(wedge, avg(q)*d(p))
    torch.testing.assert_close(tt_actual, tt_edge, rtol=2e-13, atol=1e-11)
    for order in (2, 4):
        def deriv(f):
            return centered(f, h, order)
        lapse = torch.ones_like(s)
        actual_center = canonical_bracket(tt_frame, tt_boost, lapse, second, h, order)
        naive = h*torch.dot(p, deriv(second)*deriv(q)+q*deriv(deriv(second)))
        defect = deriv(deriv(second*q))-deriv(second*deriv(q))
        defect -= deriv(second)*deriv(q)+q*deriv(deriv(second))
        torch.testing.assert_close(actual_center-naive, h*torch.dot(p, defect),
                                   rtol=2e-13, atol=1e-11)
    return abs(float(actual-predicted)), abs(float(tt_actual-tt_edge))


def pair_from_real_grid(n, order):
    h = 2*np.pi/n
    k = n//2 + 1
    pos = h*torch.arange(n, dtype=torch.float64)
    wave = torch.exp(-1j*k*pos)
    lapse = torch.cos(2*pos)
    d = lambda f: centered(f, h, order)
    defect = d(d(lapse*wave))-d(lapse*d(wave))-d(lapse)*d(wave)-wave*d(d(lapse))
    # Each creation operator brings e^{-ikx}; the Bose factor is sqrt(2).
    measured = abs((wave*defect).mean().item())/np.sqrt(2)
    def symbol(k):
        near = np.sin(k*h)/h
        return near if order == 2 else 4*near/3-np.sin(2*k*h)/(6*h)
    expected = abs((symbol(2)-2*symbol(k))*(symbol(k)+symbol(2)))/(2*np.sqrt(2))
    np.testing.assert_allclose(measured, expected, rtol=2e-10, atol=1e-10)
    return measured, 2*abs(symbol(k)), 4*abs(np.sin(k*h/2))/h


if __name__ == '__main__':
    full_error, tt_error = planar_checks()
    print(f'nonlinear planar edge residual {full_error:.3g}, TT edge residual {tt_error:.3g}')
    for order, limit in [(2, np.sqrt(2)), (4, 16/(9*2*np.sqrt(2)))]:
        for n in (16, 32, 64, 128, 256):
            amplitude, energy, edge_energy = pair_from_real_grid(n, order)
            print(f'order {order}, n={n}, pair defect {amplitude:.7f}, centered pair energy '
                  f'{energy:.6f}, edge pair energy {edge_energy:.3f}')
        assert abs(amplitude-limit)<.002
