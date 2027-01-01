#!/usr/bin/env python3
"""Conserved flux and a displaced marker, see CONSERVED_FLUX_SHAPES.md.

Read-only by default. Use --write to update data/conserved_flux_shapes.json.
Uses the repo's Gaussian frame, radial integration grid and four-link transfer.
"""
import os
for var in ('OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'MKL_NUM_THREADS', 'OMP_NUM_THREADS'):
    os.environ[var] = '1'

import argparse
from collections import Counter
import itertools
import json
import math
from pathlib import Path
import numpy as np
from scipy import linalg as la
from scipy.special import hyp2f1

from free_shape_bridge import radial_grid, moment
from shape_clock_connection import frame
from shape_plane_maxwell import eig
from winding_selector import square_target, full_square

ROOT = Path(__file__).resolve().parents[1]
OUTPUT = ROOT / 'data' / 'conserved_flux_shapes.json'
G = .83


def arm(offset):
    """One six-cycle with a bypass along a second side of its first square."""
    a, b, c, d, e, f, h = range(offset, offset + 7)
    return [(0, a), (0, f), (f, h), (h, a), (a, b), (b, c), (c, d), (d, e), (e, 0)]


def current(w, k):
    return np.array([w-k, k, k, k, w, w, w, w, w], dtype=int)


def graph():
    edges = arm(1) + arm(8)
    n = 1 + max(max(e) for e in edges)
    incidence = np.zeros((n, len(edges)), dtype=int)
    links = {}
    neighbors = [[] for _ in range(n)]
    for j, (a, b) in enumerate(edges):
        incidence[a, j], incidence[b, j] = 1, -1
        links[a, b], links[b, a] = (j, 1), (j, -1)
        neighbors[a].append(b)
        neighbors[b].append(a)
    # Enumerate all simple cycles from adjacency, modulo start and reversal.
    loops = []

    def visit(path):
        for nxt in neighbors[path[-1]]:
            if nxt == path[0] and len(path) > 2 and path[1] < path[-1]:
                v = np.zeros(len(edges), dtype=int)
                for a, b in zip(path, path[1:] + path[:1]):
                    j, sign = links[a, b]
                    v[j] = sign
                loops.append(v)
            elif nxt > path[0] and nxt not in path:
                visit(path + [nxt])

    for i in range(n):
        visit([i])
    loops = np.array(loops)
    length = np.sum(abs(loops), axis=1)
    squares = loops[length == 4]
    cut = np.zeros((2, len(edges)), dtype=int)
    cut[0, :2], cut[1, 9:11] = 1, 1
    assert not np.any(incidence @ loops.T)
    assert not np.any(cut @ squares.T)
    assert np.linalg.matrix_rank(cut @ loops.T) == 2
    gauss_dim = len(edges) - np.linalg.matrix_rank(incidence)
    assert gauss_dim - np.linalg.matrix_rank(squares) == 2
    assert Counter(length) == {4: 2, 6: 2, 8: 2}
    # Exhaust the unit edge box on each arm, leaving the shared node open.
    box = np.array(list(itertools.product([-1, 0, 1], repeat=9)))
    legal = box[~np.any(box @ incidence[1:8, :9].T, axis=1)]
    for z in legal:
        np.testing.assert_array_equal(z, current(z[0]+z[1], z[1]))
    states = np.array([np.r_[x, y] for x in legal for y in legal])
    assert not np.any(states @ incidence.T)
    charges = states @ cut.T
    assert len(np.unique(charges, axis=0)) == 9
    diff = np.sum(states[:, None, :] != states[None, :, :], axis=2)
    changed = np.any(charges[:, None, :] != charges[None, :, :], axis=2)
    assert int(diff[changed].min()) == 6
    assert np.any(squares[:, 0]) and np.any(squares[:, 9])
    return dict(vertices=n, edges=len(edges), cycle_lengths=sorted(map(int, length)),
                gauss_dimension=int(gauss_dim), box_states=len(states), box_sectors=9,
                first_changed_winding_support=int(diff[changed].min()))


def arm_spectrum(w, cutoff):
    k = np.arange(-cutoff, cutoff+1)
    e = np.array([current(w, j) @ current(w, j) for j in k])
    np.testing.assert_array_equal(4*e, 23*w*w+(4*k-w)**2)
    diag = G**2 * e / 2 + 1/G**2
    off = np.full(len(k)-1, -1/(2*G**2))
    levels, modes = la.eigh_tridiagonal(diag, off)
    prob = modes[:, 0]**2
    direct = w-k
    # The plaquette sine is imaginary and antisymmetric in this basis.
    sine = (np.diag(off, 1) - np.diag(off, -1)) * (1j*G**2)
    assert abs(modes[:, 0] @ sine @ modes[:, 0]) < 1e-13
    return dict(ground=levels[0], gap=levels[1]-levels[0],
                direct_mean=prob @ direct,
                direct_variance=prob @ direct**2-(prob @ direct)**2,
                cut_variance=prob @ (direct+k-w)**2)


def relax():
    rows = [arm_spectrum(w, 18) for w in range(4)]
    change = max(abs(row['ground']-arm_spectrum(w, 10)['ground']) for w, row in enumerate(rows))
    assert change < 1e-10
    for w, row in enumerate(rows[1:], 1):
        assert 23*G**2*w**2/8-1e-11 <= row['ground']-rows[0]['ground'] <= 3*G**2*w**2+1e-11
        assert row['direct_variance'] > .01 and row['cut_variance'] == 0
    # On the k basis a Wilson insertion maps |0,k> to |1,k>.
    k = np.arange(-18, 19)
    off = np.full(36, -1/(2*G**2))
    def ground(w):
        diag = G**2*((w-k)**2+3*k**2+5*w*w)/2 + 1/G**2
        return la.eigh_tridiagonal(diag, off)[1][:, 0]
    init, final = ground(0), ground(1)
    fidelity = float(abs(init @ final)**4)
    price = float(G**2*((init**2) @ (6-2*k)))
    assert abs(price-6*G**2) < 1e-10
    assert .8 < fidelity < 1
    return dict(wilson_pair_cost=price, relaxed_pair_fidelity=fidelity, arms=rows, cutoff_change=change,
                cost_pair=2*(rows[1]['ground']-rows[0]['ground']),
                bounds_pair=[23*G**2/4, 6*G**2])


def fock_test(u, v, wx, wy, t, kick, size):
    """Diagonalize both modes jointly, averaging two shifted quadratic forms.

    Work in the whitened frame of the undisplaced marker. Form both Hamiltonians
    before mixing. The unshifted quadratic part uses the exact projected number
    operator, avoiding an artificial last-level commutator.
    """
    E = frame((u, v))
    a = np.diag(np.sqrt(np.arange(1, size)), 1)
    I = np.eye(size)
    Q, P = (a+a.T)/np.sqrt(2), (a-a.T)/(1j*np.sqrt(2))
    H = np.diag(np.arange(size)+.5)
    dy = E @ np.array([wx*kick, 0.])
    dp = la.solve(E.T, np.array([wy*kick, 0.]))
    base = np.kron(H, I) + np.kron(I, H)
    displaced = base.astype(complex)
    for j in range(2):
        diff = -dy[j]*Q-dp[j]*P+.5*(dy[j]**2+dp[j]**2)*I
        displaced += np.kron(diff, I) if j == 0 else np.kron(I, diff)
    levels = la.eigvalsh((1-t)*base+t*displaced, subset_by_index=(0, 5))
    shift = .5*t*(1-t)*kick**2*(wx**2 + wy**2*(u*u+v*v))/v
    return float(max(abs(levels - np.array([1, 2, 2, 3, 3, 3]) - shift)))


def contact():
    errors = {}
    for n in (8, 14):
        errors[n] = max(fock_test(u, v, wx, wy, t, .6, n)
                        for u, v in [(0., 1.), (.47, .68), (-.8, 1.4)]
                        for wx, wy, t in [(1, 1, .5), (1, -1, .25), (0, 1, .5),
                                          (1, 0, .5), (1, 1, 1.)])
    assert errors[14] < 1e-8
    # Independent equal-sector stiffness in (u, log v), t=1/2, kick=.2.
    def shift(u, s):
        E = frame((u, np.exp(s)))
        y = E[:, 0] * .2
        p = la.solve(E.T, np.array([.2, 0.]))
        return (y@y+p@p)/8

    h = 1e-4
    curv = [(shift(h*x, h*y)+shift(-h*x, -h*y)-2*shift(0, 0))/h**2
            for x, y in [(1, 0), (0, 1), (1, 1)]]
    np.testing.assert_allclose(curv, [.01, .01, .02], rtol=2e-6)
    return dict(fock_error=errors, tests_per_size=15, hessian_directions=curv)


def bridge(strength, order, last, max_mode, end):
    """Weighted radial transfer with half of the vertex cost on each edge.

    In s = -log(1-|z|^2), the radial measure is exp(s) ds and cosh(r)-1
    is 2*expm1(s). Iterate from both ends, retaining the true log normalization.
    """
    s, w = radial_grid(end, order)
    zsq = -np.expm1(-s)
    g = np.exp(-s)
    r = s + 2*np.log1p(np.sqrt(zsq))
    start = g * np.sqrt(w) * np.exp(-strength*np.expm1(s))
    zprod = np.outer(zsq, zsq)
    denom = g[:, None] + g[None, :] - np.outer(g, g)
    core = np.outer(start, start) / denom**2
    logs = np.zeros((max_mode+1, last//2))
    rms = np.zeros(last//2)
    for m in range(max_mode+1):
        kernel = core * hyp2f1((m-1)/2, -(1+m)/2, 1, zprod)
        vec, offset = start.copy(), 0.
        for i in range(last//2):
            norm = la.norm(vec)
            offset += math.log(norm)
            vec /= norm
            logs[m, i] = 2*offset
            if m == 0:
                rms[i] = la.norm(vec*r)
            vec = kernel @ vec
    return np.exp(logs-logs[:1]), rms, logs


def clocks():
    data = json.loads((ROOT/'data/free_shape_bridge.json').read_text())
    free = {r['M']: r['scaled_rms']*np.sqrt(r['M']) for r in data['spread']}
    Z = {r['M']: r['Z'] for r in data['moments']}
    score, rms, _ = bridge(0, 12, 32, 2, 96)
    for m in range(3):
        for i in range(16):
            assert abs(score[m, i]-moment(2*i+2, m)) < 1e-8
    for M in (8, 16, 32):
        assert abs(rms[M//2-1]-free[M]) < 1e-6

    # First moment bound for the unweighted four-hop order-one radial integrand.
    p = 5/6-math.pi**2/18
    mass = 2+(1/3+math.pi**2/9)-3*p
    lower = p-2*.01*mass
    assert lower > 2/9
    rows = []
    for lam in (.0001, .001, .01, .1, 1.):
        end = int(2*np.ceil(np.log1p(35/lam)/2))
        lo, low, l0 = bridge(lam, 14, 512, 2, end)
        hi, high, l1 = bridge(lam, 22, 512, 12, end+2)
        drift = max(np.max(abs(lo-hi[:3])), np.max(abs(low-high)), np.max(abs(l0-l1[:3])))
        assert drift < 1e-7
        assert np.max(high)**2 < 2/lam
        sep = hi[1] - hi[2]
        best = int(np.argmax(sep[1:]))+1
        assert np.all(np.max(hi[3:, 1:], axis=0) <= hi[2, 1:] + 1e-12)
        if lam == .01:
            chosen = hi.copy()
            assert np.exp(l1[1, 1]) > lower
        rows.append(dict(strength=lam, kick_at_half_mix=2*math.sqrt(lam), grid_drift=drift,
                         peak_M=2*(best+1), peak_separation=sep[best],
                         at_eight=sep[3], P1_four=np.exp(l1[1, 1]),
                         rms=[high[m//2-1] for m in (8, 32, 128, 512)],
                         log_retained=[l1[0, m//2-1]-np.log(Z[m]) for m in (8, 32, 128, 512)]))
    assert [r['peak_M'] for r in rows] == [8, 8, 8, 14, 54]
    return dict(rows=rows, free_rms=[free[m] for m in (8, 32, 128, 512)],
                rms_and_log_lengths=[8, 32, 128, 512], P1_lower_at_0_01=lower), chosen



def temporal(x, cutoff):
    """Normalized determinant approximation. Keep differences before rounding."""
    from decimal import Decimal, localcontext
    with localcontext() as ctx:
        ctx.prec = 55
        step = Decimal(str(x))
        r = 1-Decimal(str(G))*step.sqrt()
        mu = [r**n*(1+n*(1-r*r)/(1+r*r)) for n in range(cutoff+1)]
        # Physical diagonal on the square is mu_n^4.
        diag = np.array([float((z**4-1)/step) for z in mu])
        rates = np.array([float(-z.ln()/step) for z in mu])
    return np.array([float(z) for z in mu]), diag, rates


def stable_gap(b, x, cut):
    """Eliminate divergence states using a convergent resolvent on the finite box.

    Use the unprojected transfer R. A = (PRP-I)/x, C = QRP/sqrt(x).
    The kth low level solves t = eig_k(A + C'[(1+t*x)I-QRQ]^{-1}C)
    with the eigenvalues ordered largest first. Expand only the Q resolvent.
    """
    mu, diag, _ = temporal(x, cut)
    p = np.arange(-cut, cut+1)
    size = len(p)
    diagonal = np.ones((size,)*4)
    grids = np.ix_(p, p, p, p)
    for j in range(4):
        diagonal *= b[abs(grids[j]-grids[j-1])]*mu[abs(grids[j])]
    # Zeroing these entries implements Q on the two sides of QRQ.
    diagonal[(np.arange(size),)*4] = 0.
    qroot = np.sqrt(diagonal)
    root = mu[abs(p)]**2
    conv = b[abs(p[:, None]-p[None, :])]
    A = (conv**4)*np.outer(root, root)/x
    np.fill_diagonal(A, diag[abs(p)])
    C = np.stack([qroot * root[j] * np.einsum("i,j,k,l->ijkl", *([conv[:, j]]*4))
                  for j in range(size)], axis=-1).reshape(-1, size)/math.sqrt(x)

    def action(columns):
        y = qroot[..., None]*columns.reshape((size,)*5)
        for axis in range(4):
            y = np.moveaxis(np.tensordot(conv, y, axes=(1, axis)), 0, axis)
        return (qroot[..., None]*y).reshape(-1, size)

    rho = diagonal.max()*conv.sum(axis=1).max()**4
    assert rho < .2
    # Over |t| <= 20 use the worst scalar denominator in the iteration.
    zmin = 1-20*x
    moments = [C.T @ C]
    norm2 = la.norm(moments[0], 2)
    cur = C
    while norm2*(rho/zmin)**len(moments)/(zmin-rho) > 2e-13:
        cur = action(cur)
        moments.append(C.T @ cur)
    def level(j):
        t = 0.
        for _ in range(32):
            z = 1+x*t
            eff = A.copy()
            for k, mat in enumerate(moments, 1):
                eff += mat/z**k
            new = la.eigvalsh(eff)[-1-j]
            assert abs(new) < 20
            if abs(new-t) < 1e-12:
                return -math.log1p(x*new)/x
            t = new
        raise ArithmeticError("Schur iteration did not converge")

    ground, first = level(0), level(1)
    return dict(gap=first-ground, terms=len(moments), rho=rho, dimension=size**4)

def driver_leakage(b, M):
    """Direct entries of the original transfer, between Gauss states.

    No hard Gauss projection is inserted into the time evolution. Entries
    and their rescaling are diagnostics, not full transition probabilities.
    """
    delta = b[1]
    x = 2*G**2*delta**4
    mu, _, rates = temporal(x, 2)
    np.testing.assert_allclose(mu, eig(1-G*math.sqrt(x), np.arange(3)), atol=1e-15, rtol=0)
    def entry(w, k):
        z = abs(current(w, k))
        return np.prod(b[z])*np.sqrt(np.prod(mu[z]))
    winding = entry(1, 0)
    square = entry(0, 1)
    assert np.isclose(winding, delta**6*mu[1]**3, rtol=1e-12, atol=0)
    assert np.isclose(square, delta**4*mu[1]**2, rtol=1e-12, atol=0)
    return dict(M=M, b1=delta, step=x, unit=rates[1], square_rate=square/x,
                winding_rate=winding/x, winding_over_square=winding/square)


def gauge_test(weighted):
    # The free driver and the downstream weighted clock have distinct calibrations.
    source = [driver_leakage(np.array([moment(M, j) for j in range(3)]), M)
              for M in (8, 16, 24, 32)]
    target = square_target(1/G**2, 24)
    rows = []
    for M in (24, 36, 48, 60, 72):
        b = weighted[:, M//2-1]
        row = driver_leakage(b, M)
        x = row['step']
        mu = eig(1-G*math.sqrt(x), np.arange(7))
        # N=1 in this helper raises its last Fourier input to the second power.
        low, high = [full_square(1, x, cut, mu, np.sqrt(b), seed=1700+M) for cut in (4, 6)]
        small, large = [stable_gap(b, x, cut) for cut in (4, 6)]
        err = abs(large['gap']-high['gap'])
        assert err * x < 2e-14
        _, _, rates = temporal(x, 2)
        row.update(gap=large['gap'], cutoff_change=abs(large['gap']-small['gap']),
                   stable_cut6=large, raw_gap=high['gap'], raw_difference=err,
                   raw_box_change=abs(high['gap']-low['gap']),
                   outside=high['outside'], eig_residual=high['residual'],
                   old_clock_multiplier=(b[1]/moment(M, 1))**4,
                   unit_ratio=rates[2]/rates[1])
        rows.append(row)
    assert abs(rows[-1]['gap']-target['gap']) < .001
    assert abs(rows[-1]['unit']-G**2/2) < .0001
    assert rows[-1]['cutoff_change'] < 1e-5
    return dict(target=target, free_driver=source, weighted=rows)


def phases():
    """Test the optional independent phase integrations on the incoming links.

    Use all 49 Gauss states of the unit box, off-Gauss defects and two
    swapped-sector controls. This is a submatrix, not the finite graph spectrum.
    """
    edges = arm(1) + arm(8)
    B = np.zeros((15, len(edges)), dtype=int)
    for j, (start, end) in enumerate(edges):
        B[start, j], B[end, j] = 1, -1
    legal = [current(w, k) for w in (-1, 0, 1) for k in (-1, 0, 1) if abs(w-k) <= 1]
    states = np.array([np.r_[a, b] for a in legal for b in legal])
    source = np.r_[current(1, 0), current(1, 0)]
    target = np.r_[current(2, 0), current(0, 0)]
    states = np.vstack([states[np.any(states != source, axis=1)], source, target])
    good = len(states)
    states = np.vstack([states, np.eye(18, dtype=int), -np.eye(18, dtype=int)])
    assert np.all(states[:good] @ B.T == 0)
    assert np.all(np.any(states[good:] @ B.T != 0, axis=1))
    w = states[:, [8, 17]]
    delta = w[:, None]-w[None, :]
    distinct = np.any(delta, axis=2)
    b = np.array([moment(8, m) for m in range(7)])
    x = 2*G**2*b[1]**4
    mu, _, _ = temporal(x, 2)
    K = np.prod(mu[abs(states)], axis=1)*np.prod(b[abs(states @ B.T)], axis=1)
    R = np.sqrt(K[:, None]*K[None, :])*np.prod(b[abs(states[:, None]-states[None, :])], axis=2)
    # Roots of unity integrate the exact angular polynomials in this test box.
    angles = 2*np.pi*np.arange(9)/9
    assert abs(delta).sum(axis=2).max() < len(angles)
    def avg(j):
        return np.mean(np.exp(1j*j[..., None]*angles), axis=-1)

    together = R*avg(delta.sum(axis=2))
    separate = R*avg(delta[:, :, 0])*avg(delta[:, :, 1])
    err = float(abs(separate - R*(~distinct)).max())
    assert err < 1e-14
    i, j = good-2, good-1
    assert R[i, j] > 0 and abs(together[i, j]-R[i, j]) < 1e-15
    assert abs(separate[i, j]) < 1e-14
    # An intermediate Gauss defect can change the outgoing sum at fixed returns.
    alt = states[:, 0]+states[:, 1]
    transient = (alt[:, None] != alt[None, :]) & ~distinct
    assert abs(separate[transient]).max() > 0
    # Replace each Haar phase by a sum of J independently read eight-hop angles.
    # Entrywise domination gives a norm estimate even outside this sample.
    factor = np.prod(b[abs(delta)], axis=2)
    filtered = R*(~distinct)
    rows = []
    for copies in (1, 8, 16, 24, 32):
        out = R*factor**copies
        ratio = la.norm(out-filtered, 2)/la.norm(R, 2)
        assert ratio <= b[1]**copies
        rows.append(dict(copies=copies, norm_ratio=ratio, full_bound=b[1]**copies))
    return dict(eight_hop_controls=rows, M=8, states=len(states), gauss_states=good, integration_error=err,
                common_angle_entry=abs(together[i, j]), separate_angle_entry=abs(separate[i, j]),
                off_gauss_outgoing_change=abs(separate[transient]).max(),
                off_block_before=R[distinct].max(), off_block_after=abs(separate[distinct]).max())


def run():
    data = dict(g=G, graph=graph(), relaxation=relax(), contact=contact(), phases=phases())
    data['clock'], b = clocks()
    data['transfer'] = gauge_test(b)
    return data


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true', help='update numerical record')
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("Run without -O so all checks are enabled.")
    result = run()
    report = json.dumps(result, indent=2, sort_keys=True, allow_nan=False, default=float) + '\n'
    if args.write:
        OUTPUT.write_text(report)
    print(report, end='')

