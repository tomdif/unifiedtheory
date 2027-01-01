"""Microscopic oscillator-current pin and acoustic clocks for two planar shears."""

import numpy as np
from scipy.integrate import solve_ivp


def labels(degree):
    return [(i, n - i) for n in range(degree + 1) for i in range(n + 1)]


def oscillator_maps(degree):
    source, target = labels(degree), labels(degree + 1)
    up = np.zeros((2, len(target), len(source)))
    down = np.zeros_like(up)
    for j, label in enumerate(source):
        for axis in range(2):
            nxt = list(label)
            nxt[axis] += 1
            up[axis, target.index(tuple(nxt)), j] = np.sqrt(nxt[axis])
            if label[axis]:
                nxt[axis] -= 2
                down[axis, target.index(tuple(nxt)), j] = np.sqrt(label[axis])
    sym_fourier = np.diag([(-1j) ** (i+j) for i, j in source])
    for k, (i, j) in enumerate(source):
        sym_fourier[source.index((j, i)), k] -= (-1) ** i
    return source, up, down, sym_fourier


def current(up, down, left, right):
    return (up @ left).T @ (down @ right) - (down @ left).T @ (up @ right)


def gaussian(P, Q, source):
    M = np.array([[np.exp(P), np.exp(P)*Q],
                  [np.exp(P)*Q, np.exp(-P) + np.exp(P)*Q**2]])
    Z = np.linalg.solve(np.eye(2) + M, np.eye(2) - M)
    coeff = np.zeros(len(source))
    coeff[0] = np.linalg.det(np.eye(2) - Z @ Z)**.25
    for row, label in enumerate(source[1:], 1):
        axis = int(label[0] == 0)
        prev = list(label)
        prev[axis] -= 1
        for j, count in enumerate(prev):
            if count:
                back = prev.copy()
                back[j] -= 1
                coeff[row] += (Z[axis, j] * np.sqrt(count/label[axis])
                               * coeff[source.index(tuple(back))])
    return coeff


def normal_gaps():
    source, up, down, fourier = oscillator_maps(7)
    unit = np.eye(len(source))
    r = 1.3
    background = r * unit[0]
    current_jac = np.stack([(current(up, down, background, w)
                             + current(up, down, w, background)).ravel() for w in unit]).T
    stiffness = current_jac.T @ current_jac + (fourier.conj().T @ fourier).real
    for n in range(8):
        idx = [i for i, label in enumerate(source) if sum(label) == n]
        block = current_jac[:, idx]
        stiffness_n = 0 if n in (0, 2) else 2 * r**2 * n
        np.testing.assert_allclose(block.T @ block, stiffness_n*np.eye(n+1), atol=1e-13)
    values = np.linalg.eigvalsh(stiffness)
    assert np.count_nonzero(abs(values) < 1e-10) == 3 and values[3] >= min(2*r*r, 4)-1e-10
    print(f"Native pin, {len(source)} real labels: 3 tangents; first normal = {values[3]:.8f}.")


def metric_readout():
    source, up, down, fourier = oscillator_maps(20)
    A, P, Q = 1.6, .42, -.31
    v = np.array([A, P, Q])
    def profile(par):
        area, strain, cross = par
        return np.sqrt(area) * gaussian(strain, cross, source)
    f = profile(v)
    step = 1.e-5
    deriv = np.array([(profile(v+step*e)-profile(v-step*e))/(2*step) for e in np.eye(3)])
    target = np.diag([1/(4*A), A/4, A*np.exp(2*P)/4])
    err = abs(deriv @ deriv.T-target).max()
    defect = np.linalg.norm(current(up, down, f, f))
    assert abs(f@f-A)<1e-8 and err<1e-7 and defect<3e-5 and np.linalg.norm(fourier@f)<1e-12
    print(f"Mixed finite strain: area {f@f:.9f}; metric error {err:.3g}, "
          f"current truncation residual {defect:.3g}.")


def evolving_area():
    size, a, c = 35, .23, 1.37
    theta = 2*np.pi*np.arange(size)/size
    freq = lambda m: 2*c*np.sin(m*np.pi/size)/a
    def background(t):
        r = 1.28 + .16*np.cos(theta)*np.cos(freq(1)*t) + .07*np.sin(2*theta)*np.sin(freq(2)*t)
        dr = -.16*freq(1)*np.cos(theta)*np.sin(freq(1)*t) + .07*freq(2)*np.sin(2*theta)*np.cos(freq(2)*t)
        return r, dr
    def raw_tangents(t):
        v = np.array([np.cos(3*theta-freq(3)*t), np.sin(4*theta+freq(4)*t)])
        dv = np.array([freq(3)*np.sin(3*theta-freq(3)*t), freq(4)*np.cos(4*theta+freq(4)*t)])
        return v, dv
    def derivative(t, vector):
        r, _ = background(t)
        s, p = vector.reshape(2, 2, size)
        flux = (c/a)**2*r*np.roll(r,-1)*(np.roll(s,-1,axis=1)-s)
        return np.array([p/r**2, flux-np.roll(flux,1,axis=1)]).ravel()
    r, dr = background(0.)
    v, dv = raw_tangents(0.)
    initial = np.array([v/r, r*dv-dr*v])
    ts = np.linspace(0, 6, 13)
    solution = solve_ivp(derivative, (0, ts[-1]), initial.ravel(), method="DOP853",
                         t_eval=ts, atol=2e-12, rtol=2e-12)
    assert solution.success
    result = solution.y.reshape(2, 2, size, -1)[0]
    exact = np.stack([raw_tangents(t)[0]/background(t)[0] for t in ts], axis=-1)
    err = abs(result-exact).max()
    assert err < 5e-10
    print(f"Two independent shears on a moving radial wave: error {err:.3g}; "
          f"low-k limiting speed {c:g}.")


if __name__ == "__main__":
    normal_gaps()
    metric_readout()
    evolving_area()
