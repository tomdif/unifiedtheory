"""Recover scalar curvature and a smeared first variation from local scalar heat probes."""

import numpy as np


AXES = np.eye(3, dtype=int)
PAIRS = [(0, 0), (1, 1), (2, 2), (0, 1), (0, 2), (1, 2)]
BASE = np.array([[1.0, .09, -.04], [.09, 1.07, .055], [-.04, .055, .95]])


def shifted(v, offset):
    return np.roll(v, tuple(-offset), axis=(0, 1, 2))


def heat_edges(q, weight):
    # Positive face and diagonal conductances realizing weight*q^{-1}.
    density = weight[..., None, None]*np.linalg.inv(q)
    directions, coefficients = [], []
    floor = .08
    for i, e in enumerate(AXES):
        directions.append(e)
        coefficients.append(density[..., i, i]-4*floor)
    for i, j in PAIRS[3:]:
        for sign in (1, -1):
            directions.append(AXES[i]+sign*AXES[j])
            coefficients.append(floor + sign*density[..., i, j]/2)
    transfers, rates = [], []
    spacing = 2*np.pi/weight.shape[0]
    for d, c in zip(directions, coefficients):
        assert c.min() > 0
        for off in (d, -d):
            transfers.append(off)
            rates.append((c+shifted(c, off))/(2*weight*spacing**2))
    return transfers, rates, spacing


def templates(x):
    return np.r_[x, [x[i]*x[j]/(2 if i == j else 1) for i, j in PAIRS]]


def read_curvature(offsets, rates, spacing):
    # Each edge rate is the positive off-diagonal derivative of P_t at t=0.
    jets = np.array([templates(spacing*d) for d in offsets])
    heat = np.einsum("r...,ri->...i", rates, jets)
    gram = .5*np.einsum("r...,rij->...ij", rates, jets[:, :, None]*jets[:, None, :])
    inverse_metric = gram[..., :3, :3]
    densities = np.linalg.det(inverse_metric)
    assert np.min(densities) > 0
    log_gram = .5*np.log(densities)
    reverse = {tuple(off): i for i, off in enumerate(offsets)}
    drift_correction = np.zeros_like(log_gram)
    second = np.zeros_like(gram)
    for off, rate, f in zip(offsets, rates, jets):
        # The SAME nine polynomials must be used when evaluating Gamma and L
        # at the neighbor. Translating their center changes their linear jets.
        t = np.eye(9)
        for row, (i, j) in enumerate(PAIRS, start=3):
            t[row, j] += spacing*off[i]/(2 if i == j else 1)
            t[row, i] += spacing*off[j]/(2 if i == j else 1)
        d_heat = shifted(heat, off) @ t.T - heat
        d_gram = t @ shifted(gram, off) @ t.T - gram
        product = f[:, None] * d_heat[..., None, :]
        second += rate[..., None, None]*(.5*d_gram - .25*(product+product.swapaxes(-1, -2)))
        # Detailed balance gives mu_y/mu_x = rate(x,y)/rate(y,x); the
        # unknown density and its global normalization never enter the readout.
        back = shifted(rates[reverse[tuple(-off)]], off)
        d_drift = np.log(rate/back) + shifted(log_gram, off)-log_gram
        drift_correction += rate*(d_drift-.5*d_drift**2)
    a = second[..., :3, :3]
    b = second[..., :3, 3:]
    c = second[..., 3:, 3:]
    assert np.min(np.linalg.eigvalsh(c)) > .02
    schur = a - b @ np.linalg.solve(c, b.swapaxes(-1, -2))
    metric = np.linalg.inv(inverse_metric)
    raw = np.einsum("...ij,...ij->...", metric, a)
    weighted = np.einsum("...ij,...ij->...", metric, schur)
    return weighted+drift_correction, weighted, raw, 1/np.sqrt(densities)


def wave(grid, terms):
    value = np.zeros(grid.shape[:-1])
    grad = np.zeros(grid.shape)
    hess = np.zeros((*grid.shape[:-1], 3, 3))
    for gain, k, phase in terms:
        k = np.array(k)
        angle = grid @ k+phase
        term = gain*np.cos(angle)
        value += term
        grad -= (gain*np.sin(angle))[..., None]*k
        hess -= term[..., None, None]*np.outer(k, k)
    return value, grad, hess


def reference(n):
    axis = 2*np.pi*np.arange(n)/n
    points = np.stack(np.meshgrid(axis, axis, axis, indexing="ij"), axis=-1)
    v, dv, ddv = wave(points, [(0.073, (1, 0, 0), .4), (.051, (0, 1, 1), .2),
                               (-.04, (1, -1, 1), .7)])
    lapse, dl, ddl = wave(points, [(.23, (1, 0, 0), 1.1), (-.19, (0, 1, 1), .1),
                                   (.1, (1, -1, 1), .6)])
    lapse += 1
    q = np.exp(2*v)[..., None, None]*BASE
    vol = np.sqrt(np.linalg.det(q))
    gi = np.linalg.inv(BASE)
    lap = np.einsum("ij,...ij->...", gi, ddv)
    grad2 = np.einsum("...i,ij,...j->...", dv, gi, dv)
    scalar = np.exp(-2*v)*(-4*lap-2*grad2)
    ric = (-ddv - (lap+grad2)[..., None, None]*BASE + dv[..., :, None]*dv[..., None, :])
    einstein = ric - .5*scalar[..., None, None]*q
    first = dv[..., :, None]*dl[..., None, :]
    covhess = ddl-first-first.swapaxes(-1, -2)+np.einsum("...i,ij,...j->...",dv,gi,dl)[...,None,None]*BASE
    qi = np.linalg.inv(q)
    box = np.einsum("...ij,...ij->...", qi, covhess)
    force = qi @ (covhess-box[..., None, None]*q-lapse[..., None, None]*einstein) @ qi
    # General covariant-metric variation carrying trace, shear and off-diagonal entries.
    strain = np.zeros_like(q)
    for i, (gain, k, phase) in enumerate([(.3, (1, 0, 0), .8), (.24, (0, 1, 1), .33),
                                          (.28, (1, -1, 1), .3)]):
        port = np.eye(3)*(i+1)/5
        port[i, i] += .7
        port[i, (i+1) % 3] = port[(i+1) % 3, i] = .46
        strain += (gain*np.cos(points @ np.array(k)+phase))[..., None, None]*port
    derivative = np.mean(vol*np.einsum("...ij,...ij->...", force, strain))
    drift = .28*np.cos(points[..., 0]+points[..., 2]+.8)
    local_port = np.array([[.2, -.15, .05], [-.15, 1., .5], [.05, .5, .7]])
    local_derivative = vol[0, 0, 0]*np.sum(force[0, 0, 0]*local_port)
    return lapse, scalar, derivative, q, strain, drift, local_port, local_derivative


def verify():
    histories = []
    for n in (8, 12, 16, 24):
        lapse, exact, force, q, strain, drift, local_port, local_force = reference(n)
        vol = np.sqrt(np.linalg.det(q))
        measured, weighted, _, _ = read_curvature(*heat_edges(q, vol*np.exp(drift)))
        error = np.sqrt(np.mean((measured-exact)**2))
        uncorrected = np.sqrt(np.mean((weighted-exact)**2))
        step = 3e-5
        actions = []
        local_actions = []
        for sign in (-1, 1):
            g = q+sign*step*strain
            volume = np.sqrt(np.linalg.det(g))
            r, _, _, observed_volume = read_curvature(*heat_edges(g, volume*np.exp(drift)))
            actions.append(np.mean(lapse*observed_volume*r))
            g = q.copy()
            g[0, 0, 0] += sign*step*local_port
            volume = np.sqrt(np.linalg.det(g))
            r, _, _, observed_volume = read_curvature(*heat_edges(g, volume*np.exp(drift)))
            local_actions.append(np.sum(lapse*observed_volume*r))
        observed = (actions[1]-actions[0])/(2*step)
        observed_local = (local_actions[1]-local_actions[0])/(2*step)
        histories.append((error, abs(observed-force), abs(observed_local-local_force)))
        print(f"grid {n:2}: scalar rms {error:.7g}, uncorrected {uncorrected:.7g}, "
              f"smeared force {observed:.8f}/{force:.8f}, "
              f"site force {observed_local:.8f}/{local_force:.8f}", flush=True)
    assert len(histories) == 4 and abs(force) > .01
    assert abs(local_force) > .3
    ratios = np.array(histories)[-1]/np.array(histories)[-2]
    assert max(ratios) < .58
    assert error < .3*uncorrected

    # Curved rods in an exactly flat metric: X=x+0.23 sin x is periodic
    # as a degree-one torus coordinate. A scalar coordinate Hessian is large,
    # although the physical Ricci tensor vanishes identically.
    n = 24
    x = 2*np.pi*np.arange(n)/n
    jacobian = np.broadcast_to((1+.23*np.cos(x))[:, None, None], (n, n, n))
    q = np.broadcast_to(np.eye(3), (n, n, n, 3, 3)).copy()
    q[..., 0, 0] = jacobian**2
    corrected, _, raw, _ = read_curvature(*heat_edges(q, jacobian))
    corrected_rms, raw_rms = (np.sqrt(np.mean(v**2)) for v in (corrected, raw))
    print(f"curvilinear rods in flat geometry: raw Gamma2 trace {raw_rms:.8f}, "
          f"corrected scalar {corrected_rms:.8f}")
    assert corrected_rms < .25*raw_rms and raw_rms > .02


if __name__ == "__main__":
    verify()
