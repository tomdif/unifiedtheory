"""Joint preparations, vacuum Schmidt support and the physical spin-tensor line."""
import numpy as np
from scipy import linalg as la

from fast_penalty_dynamics_audit import finite_parent, thin_carrier_constraint
from holomorphic_tensor_phase_audit import finite_operators
from tensor_vacuum_seam import crossed_cell_modes


def symmetric_pair(basis):
    pair = np.zeros((7, 7, len(basis)))
    for i, state in enumerate(basis):
        a, b = np.repeat(np.arange(7), [2-sum(state), *state])
        pair[a, b, i] += 1
        pair[b, a, i] += 1
        pair[:, :, i] /= la.norm(pair[:, :, i])
    return pair


def tensors_and_spectrum():
    hfast, hslow, states = finite_parent(2, thin_carrier_constraint())
    h = 4*hfast+hslow
    labels, lower = finite_operators(12, 6, 2, 4)
    assert labels == states
    q = [(b+b.T)/np.sqrt(2) for b in lower]
    cross = (q[5]-q[11])/np.sqrt(2)
    plus = (q[0]-q[2]-q[6]+q[8])/2
    levels, vectors = la.eigh(h)
    ground = vectors[:, 0]
    probes = np.column_stack([cross@ground, plus@ground])
    energy, bins = np.unique(levels.round(8), return_inverse=True)
    weights = np.bincount(bins, weights=abs(vectors.T@probes[:, 0])**2)
    peak = np.argmax(weights)
    degenerate = vectors[:, bins == peak]
    line, singular, _ = la.svd(degenerate@(degenerate.T@probes), full_matrices=False)
    assert singular[-1] > .2
    lookup = {state: i for i, state in enumerate(states)}
    translation = [lookup[s[6:]+s[:6]] for s in states]
    parity = np.array([(-1)**sum(s) for s in states])
    np.testing.assert_allclose(line[translation], -line, atol=1e-11)
    np.testing.assert_allclose(parity[:, None]*line, -line, atol=1e-11)
    np.testing.assert_allclose(h@line, line*energy[peak], atol=1e-8)
    print(f'energy gap {energy[peak]-levels[0]:.9f}, total multiplicity {degenerate.shape[1]}, '
          f'staggered tensor polarizations {len(singular)}')
    basis = sorted({s[:6] for s in states})
    idx = {s: i for i, s in enumerate(basis)}
    left, right = ([idx[s[part]] for s in states] for part in (slice(0, 6), slice(6, 12)))
    pair = symmetric_pair(basis)
    def encode(v):
        blocks = np.zeros((len(basis),)*2, dtype=complex)
        blocks[left, right] = v
        return np.einsum('abi,ij,cdj->abcd', pair, blocks, pair, optimize=True)
    # A cut is absent here. Resolve the connected two-shear response of the
    # same vacuum under the ordinary Hamiltonian, including finite-size effects.
    xx = cross@(cross@ground)
    pp = plus@(plus@ground)
    np.testing.assert_allclose(degenerate.T@xx, 0, atol=3e-12)
    pair_spectrum = (vectors.T@pp).conj()*(vectors.T@xx)
    cross_spectrum = (vectors.T@probes[:, 1]).conj()*(vectors.T@probes[:, 0])
    phase = np.exp(-.4j*(levels-levels[0]))
    disconnected = np.vdot(pp, ground)*np.vdot(ground, xx)+2*(cross_spectrum@phase)**2
    connected = pair_spectrum@phase-disconnected
    print(f'autonomous finite-R connected four-point at t=0.4 {connected:.8g}, '
          f'pair weight on the tensor line {la.norm(degenerate.T@xx)**2:.3g}')
    return [encode(v) for v in (ground, *line.T)]


def cut_matrix(tensor, layout, modes):
    # Two physical qubits on each side of every 'split' cell. Whole active
    # cells can be indexed by their seven orthogonal levels without loss.
    incoming = list(range(4))
    left, right = [], []
    args = [tensor, incoming]
    for i, side in enumerate(layout):
        if side == 'split':
            a, b = 4+2*i, 5+2*i
            args.extend([modes, [a, b, i]])
            left.append(a)
            right.append(b)
        elif side == 'A':
            left.append(i)
        elif side == 'B':
            right.append(i)
        else:
            raise ValueError(side)
    array = np.einsum(*args, left+right, optimize=True)
    return array.reshape(np.prod(array.shape[:len(left)], dtype=int), -1)


def joint_line(tensors, layout, modes):
    w, *probes = [cut_matrix(t, layout, modes) for t in tensors]
    lu, s, vh = la.svd(w, full_matrices=False)
    live = s > 1e-12
    rank = live.sum()
    lu, s, vh = lu[:, live], s[live], vh[live]
    coords = np.stack([lu.conj().T@p@vh.conj().T for p in probes], axis=-1)
    freq = 2*(np.log(s[:, None])-np.log(s[None, :]))
    gram = lambda c: c.conj().T@c
    flat = coords.reshape(-1, 2)
    support = la.eigvalsh(gram(flat))
    # Search every contiguous interval of width 0.05 lying away from
    # |frequency|<0.1. A maximal one can start on an eigenvalue.
    keep = abs(freq) >= .1
    omega, rows = freq[keep], coords[keep]
    order = np.argsort(omega)
    omega, rows = omega[order], rows[order]
    grams = rows.conj()[:, :, None]*rows[:, None, :]
    prefix = np.concatenate([np.zeros((1, 2, 2)), grams.cumsum(axis=0)])
    right = np.searchsorted(omega, omega+.05, side='right')
    window = prefix[right]-prefix[:-1]
    best = np.max(np.linalg.eigvalsh(window)[:, -1], initial=0.)
    target = 2*np.pi*.274066858232830*np.sqrt(6)
    plus = la.eigvalsh(gram(coords[abs(freq-target)<=.025]))[-1]
    minus = la.eigvalsh(gram(coords[abs(freq+target)<=.025]))[-1]
    print(f'{"/".join(layout)}: Schmidt rank {rank}, tensor supports {support}, '
          f'best squared joint overlap in any nonzero window {best:.8g}, '
          f'quadrupole windows + {plus:.8g}, - {minus:.8g}')
    assert 0 <= best < 1 and max(plus, minus) < 1e-3, (best, plus, minus)
    if layout[0] == 'split' and layout.count('A') == 0:
        # Compute E = <blank|I x supp(rho_B)|blank> on the uncut cells.
        # Right axes currently interleave the two b indices with the rest.
        right_shape = [4 if k == 'split' else 7 for k in layout]
        split = [i for i, k in enumerate(layout) if k == 'split']
        env = [i for i, k in enumerate(layout) if k == 'B']
        frames = vh.reshape([rank]+right_shape).transpose([0]+[i+1 for i in split+env])
        nsplit = len(split)
        blank = modes[:, :, 0]
        beta = blank
        for _ in range(nsplit-1):
            beta = np.kron(beta, blank)
        d = 4**nsplit
        frames = frames.reshape(rank, d, -1)
        compress = np.einsum('ab,kbe->kae', beta, frames.conj()).reshape(rank*d, -1)
        effect = gram(compress)
        trace = np.trace(effect).real
        assert abs(trace-1) < 1e-10
        def blank_env(m):
            reshaped = m.reshape([d]+right_shape).transpose([0]+[i+1 for i in split+env])
            return np.einsum('ab,abe->e', beta.conj(), reshaped.reshape(d, d, -1))
        projected = blank_env(w)
        d_vac = max(0., 1-la.norm(projected)**2)
        residual = effect - np.outer(projected, projected.conj())
        np.testing.assert_allclose(np.trace(residual), d_vac, atol=2e-12)
        assert la.eigvalsh(residual)[0] > -1e-12
        print(f'  blank compression trace {trace:.12f}, remaining trace {d_vac:.9f}, '
              f'largest residual eigenvalue {la.eigvalsh(residual)[-1]:.9f}')
    return best


if __name__ == '__main__':
    tensors = tensors_and_spectrum()
    modes = np.column_stack(crossed_cell_modes()[-1]).reshape(2, 2, 2, 2, 7)
    modes = modes.transpose(0, 2, 1, 3, 4).reshape(4, 4, 7)
    for cut in [('split', 'B', 'split', 'B'), ('A', 'split', 'B', 'split'),
                ('A', 'split', 'B', 'B'), ('A', 'A', 'B', 'B')]:
        joint_line(tensors, cut, modes)
