"""Signed, translation-covariant TT readout for a fixed menu of Fourier clocks."""

from itertools import product

import numpy as np
from scipy.sparse import coo_matrix, diags, eye

from tensor_york_spin2_anchor import polarization_frame


SQUARE = np.array([[1, 1, 1], [2, 1, 1], [2, 2, 1], [1, 2, 1]])
ANCHOR = np.array([4, 4, 4])
AXES = np.eye(3, dtype=int)
SHIFTS = np.concatenate([AXES[:2], ANCHOR-SQUARE])
DEGREE = 2*len(SHIFTS)
J = np.diag([1., -1.])  # cross polarization changes sign under k -> -k


def shortest(k, j):
    n, m = k/np.linalg.norm(k), j/np.linalg.norm(j)
    axis = np.cross(n, m)
    c = n @ m
    if np.any(np.cross(k, j)):
        u, v, w = axis
        skew = np.array([[0, -w, v], [w, 0, -u], [-v, u, 0]])
        return np.eye(3) + skew + skew @ skew / (1+c)
    if c > 0:
        return np.eye(3)
    # Paired antipodal links use the same unoriented transverse rotation axis.
    trial = np.eye(3)[np.argmin(abs(n))]
    a = trial - (trial @ n)*n
    a /= np.linalg.norm(a)
    return 2*np.outer(a, a) - np.eye(3)


def sparse_blocks(blocks, shape):
    rows, cols, values = [], [], []
    indices = np.arange(2)
    for r, c, block in blocks:
        rows.extend(np.repeat(2*r+indices, 2))
        cols.extend(np.tile(2*c+indices, 2))
        values.extend(block.ravel())
    return coo_matrix((values, (rows, cols)), shape=(2*shape[0], 2*shape[1])).tocsr()


class ClockGraph:
    def __init__(self, cutoff):
        self.modes = np.array([k for k in product(range(-cutoff, cutoff+1), repeat=3) if any(k)])
        self.index = {tuple(k): i for i, k in enumerate(self.modes)}
        self.reverse = np.array([self.index[tuple(-k)] for k in self.modes])
        size = len(self.modes)
        frames = [polarization_frame(k).reshape(2, 3, 3) for k in self.modes]
        edge_blocks, incidences = [], []
        degree, row = np.zeros(size, dtype=int), 0
        self.by_shift, self.transports = {}, {}
        for shift in SHIFTS:
            blocks = []
            for i, k in enumerate(self.modes):
                j = self.index.get(tuple(k+shift))
                if j is None:
                    continue
                rotation = shortest(k, k+shift)
                transported = rotation @ frames[i] @ rotation.T
                u = frames[j].reshape(2, 9) @ transported.reshape(2, 9).T
                self.transports[j, i] = u
                self.transports[i, j] = u.T
                edge_blocks.extend([(j, i, u), (i, j, u.T)])
                blocks.append((j, i, u))
                incidences.extend([(row, i, u), (row, j, np.eye(2))])
                row += 1
                degree[[i, j]] += 1
            self.by_shift[tuple(shift)] = sparse_blocks(blocks, (size, size))
        assert degree.max() <= DEGREE
        for i, d in enumerate(degree):
            if d < DEGREE:
                incidences.append((row, i, np.sqrt(DEGREE-d)*np.eye(2)))
                row += 1
        incidence = sparse_blocks(incidences, (row, size))/np.sqrt(DEGREE)
        self.q = (incidence.T @ incidence).tocsr()
        self.g = eye(2*size, format="csr") + sparse_blocks(edge_blocks, (size, size))
        diff = self.g - (DEGREE*self.q - (DEGREE-1)*eye(2*size))
        assert max(abs(diff.data), default=0.) < 2e-12
        # The gradient energies pay the same signed costs under every probe.
        self.momentum = [diags(np.repeat(self.modes[:, i], 2)) for i in range(3)]
        edge_error = max(np.linalg.norm(u.T @ u-np.eye(2)) for u in self.transports.values())
        reality_error = max(np.linalg.norm(self.transports[self.reverse[j], self.reverse[i]]
                                            - J @ u @ J) for (j, i), u in self.transports.items())
        assert max(edge_error, reality_error) < 2e-12
        print(f"cutoff {cutoff}, {size} nonzero momenta, maximal degree {degree.max()}, "
              f"unitary-link error {edge_error:.2g}, signed reality error {reality_error:.2g}")

    def gradient(self, a):
        return sum((d @ a @ d for d in self.momentum), start=0*a)

    def block(self, k):
        i = self.index[tuple(k)]
        return slice(2*i, 2*i+2)

    def transport(self, j, k):
        return self.transports[self.index[tuple(j)], self.index[tuple(k)]]

    def real_conjugate(self, v):
        return (v.reshape(-1, 2)[self.reverse].conj() @ J).ravel()


def four_charges(graph):
    errors, charges = [], []
    rng = np.random.default_rng(1729)
    raw = rng.normal(size=len(graph.modes)*2) + 1j*rng.normal(size=len(graph.modes)*2)
    real = raw + graph.real_conjugate(raw)
    uniform = eye(len(real), format="csr")
    energy = graph.gradient(uniform)
    assert min(energy.diagonal()) == 1 and min(uniform.diagonal()) == 1
    for k in SQUARE:
        shift = ANCHOR-k
        raised = graph.by_shift[tuple(shift)]
        cosine, sine = (raised+raised.T)/2, (raised-raised.T)/(2j)
        for op in (cosine, sine, graph.gradient(cosine), graph.gradient(sine)):
            assert np.max(abs(graph.real_conjugate(op @ real) - op @ real)) < 2e-12
        charge = sine @ graph.gradient(cosine) - cosine @ graph.gradient(sine)
        for momentum, sign in ((k, 1), (-k, -1)):
            cols = graph.block(momentum)
            observed = charge[:, cols].toarray()/1j
            target = np.zeros_like(observed)
            target[cols] = sign * (k @ shift) * np.eye(2)
            errors.append(np.linalg.norm(observed-target, 2))
        charges.append(int(k @ shift))
    assert max(errors) < 2e-12
    print(f"four cosine/sine charges {charges}; full-column error {max(errors):.2g}")


def crossed_clocks(graph):
    k, x, f, y = SQUARE
    first = graph.transport(f, x) @ graph.transport(x, k)
    second = graph.transport(f, y) @ graph.transport(y, k)
    loop = second.T @ first
    theta = abs(np.arctan2(loop[1, 0], loop[0, 0]))
    assert abs(theta-.162911175191) < 8e-13
    assert np.linalg.norm(loop.T @ loop - np.eye(2)) < 2e-12
    # For a positive lapse F4(x)F4(y)+1/10, F4 the normalized Fejer kernel,
    # each square edge has weight 3/4, each vertex has weight 1+1/10.
    ids = [i for v in SQUARE for i in range(graph.block(v).start, graph.block(v).stop)]
    adj = graph.g[ids, :][:, ids].toarray() - np.eye(8)
    minimum = np.linalg.eigvalsh(1.1*np.eye(8) + .75*adj)[0]
    assert abs(minimum - (1.1-1.5*np.cos(theta/4))) < 2e-12 and minimum < -.39
    # A real field uses both z=+1 and z=-1. This particular probe has only
    # zero z-Fourier transfer, so conjugate completion preserves the quotient.
    mirror = [i for v in -SQUARE for i in range(graph.block(v).start, graph.block(v).stop)]
    square_j = np.kron(np.eye(4), J)
    opposite = graph.g[mirror, :][:, mirror].toarray() - np.eye(8)
    assert np.max(abs(opposite - square_j @ adj @ square_j)) < 2e-12

    # Complex lapses exp(ix), exp(iy) are the complex linear combinations
    # of the four real sine/cosine tests. Diffeomorphism shift is
    # xi=N grad M-M grad N = i(e_y-e_x) exp(i(x+y)).
    ax, ay = (graph.by_shift[tuple(axis)] for axis in AXES[:2])
    cross = ay @ graph.gradient(ax) - ax @ graph.gradient(ay)
    actual = cross[graph.block(f), graph.block(k)].toarray()
    assert np.linalg.norm(actual - 4*(first-second)) < 2e-12
    assert abs(np.linalg.norm(actual, 2) - 8*np.sin(theta/2)) < 2e-12
    s, d = AXES[0]+AXES[1], AXES[1]-AXES[0]
    initial = polarization_frame(k).reshape(2, 3, 3)
    stretched = []
    for h in initial:
        index_term = np.outer(s, d @ h)
        stretched.append(-(d @ k)*h - index_term - index_term.T)
    target = polarization_frame(f) @ np.array(stretched).reshape(2, 9).T
    singular = np.linalg.svd(target, compute_uv=False)
    assert np.allclose(singular, [2/3, 10/(9*np.sqrt(3))], rtol=0, atol=2e-12)
    helicity = np.array([[1, 1], [1j, -1j]])/np.sqrt(2)
    circ_actual = helicity.conj().T @ actual @ helicity
    circ_target = helicity.conj().T @ target @ helicity
    assert max(abs(circ_actual[0, 1]), abs(circ_actual[1, 0])) < 2e-12
    target_flip = abs(circ_target[0, 1])
    assert abs(target_flip - (1/3-5/(9*np.sqrt(3)))) < 2e-12
    error = np.linalg.norm(actual-target, 2)
    assert .0157 < error < .0158
    print(f"square angle {theta:.12f}, positive-lapse kinetic witness {minimum:.9f}")
    print(f"mixed Fourier lapses amplitude {np.linalg.norm(actual, 2):.9f}, "
          f"projected tensor Lie singular values {singular}, error {error:.9f}, "
          f"target helicity flip {target_flip:.9f}")


def main():
    # Signed area exposure D Q-(D-1)I has constant total unsigned weight 2D-1.
    assert DEGREE == 12 and len(set(map(tuple, SHIFTS))) == len(SHIFTS)
    for cutoff in (4, 5):
        graph = ClockGraph(cutoff)
        four_charges(graph)
        crossed_clocks(graph)


if __name__ == "__main__":
    main()
