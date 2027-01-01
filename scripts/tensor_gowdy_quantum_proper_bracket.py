"""Finite proper-lapse principal symbol from the reconstructed Gowdy metric."""
import numpy as np
from scipy.linalg import expm, eigvalsh, norm


def matter_data(cap, epoch):
    # Two standing k=1 modes. Compute the true quadratics before compressing.
    size = cap + 3
    lower = np.diag(np.sqrt(np.arange(1, size)), 1)
    q = (lower + lower.T)/np.sqrt(2)
    p = (lower - lower.T)/(1j*np.sqrt(2))
    unit = np.eye(size)
    qc, qs = np.kron(q, unit), np.kron(unit, q)
    pc, ps = np.kron(p, unit), np.kron(unit, p)
    shear = 1/(2*epoch)
    pc, ps = pc - shear*qc, ps - shear*qs
    d0 = (pc@qc + qc@pc - ps@qs - qs@ps)/4
    d1 = (pc@qs + ps@qc)/2
    total = pc@qs - ps@qc
    occupancies = np.add.outer(np.arange(size), np.arange(size)).ravel()
    chosen = np.flatnonzero(occupancies <= cap)
    sq = np.ix_(chosen, chosen)
    return d0[sq], d1[sq], total[sq], occupancies[chosen]


def anti(a, b):
    return a@b - b@a


def test_bracket(cap=6, epoch=1.):
    a, b, charge, numbers = matter_data(cap, epoch)
    vacuum = np.eye(len(a))[:, 0]
    interior = np.flatnonzero(numbers <= cap - 2)
    np.testing.assert_allclose((anti(a,b) - 1j*charge/2)[:, interior], 0, atol=5e-14)
    leading = -(anti(a@a, b) + anti(a, b@b)) @ vacuum / 2
    root = np.sqrt(1+1/(4*epoch**2))/(2*np.sqrt(2))
    np.testing.assert_allclose(norm(leading), root, atol=2e-13)
    np.testing.assert_allclose(anti(a, b) @ vacuum, 0, atol=1e-14)
    for lam in (.05, .025, .0125):
        fa, fb = expm(-lam*a), expm(-lam*b)
        ratio = norm(anti(fa, fb) @ vacuum)/lam**3
        print(f"amplitude {lam:.4f}, scaled vacuum norm {ratio:.9g}, limit {root:.9g}")
    assert abs(ratio - root) < .001
    fa, fb = expm(-a), expm(-b)
    comm = anti(fa, fb)
    # Mixed diagonal blocks of two separate spectral embedding momenta.
    for cutoff in (3, 6):
        result = sum(s*t*anti(s*cutoff*fa, t*cutoff*fb)
                     for s in (-1, 1) for t in (-1, 1))/4
        np.testing.assert_allclose(result, cutoff**2*comm, atol=1e-10)
        print(f"clock cutoff {cutoff}, mixed contrast / 4 has norm {norm(result, 2):.9g}")
    evals, evecs = np.linalg.eigh(charge)
    neutral = evecs[:, abs(evals) < 1e-10]
    np.testing.assert_allclose(neutral.conj().T @ fa @ neutral,
                               neutral.conj().T @ fb @ neutral, atol=4e-13)
    np.testing.assert_allclose(neutral.conj().T @ comm @ neutral, 0, atol=8e-13)
    outside = np.eye(len(fa)) - neutral @ neutral.conj().T
    f_neutral = neutral.conj().T @ fa @ neutral
    square_excess = neutral.conj().T @ (fa@fa) @ neutral - f_neutral @ f_neutral
    np.testing.assert_allclose(square_excess, neutral.conj().T @ fa @ outside @ fa @ neutral,
                               atol=1e-13)
    square_vacuum = norm(outside @ fa @ vacuum)**2
    assert square_vacuum > 0
    print(f"neutral vacuum squared-length excess {square_vacuum:.9g}")
    print(f"cap {cap} unscaled commutator norm {norm(comm, 2):.9g}, "
          f"vacuum image {norm(comm@vacuum):.9g}, neutral block {norm(neutral.conj().T@comm@neutral):.2g}")
    # A physical cyclic origin transports the spatial metric with the wave.
    angles = np.arange(16)*2*np.pi/16
    rotations = [(evecs * np.exp(-1j*angle*evals)) @ evecs.conj().T for angle in angles]
    reached = np.array([anti(u @ fa @ u.conj().T, u @ fb @ u.conj().T) @ (u @ vacuum)/4
                        for u in rotations])
    expected = np.array([u @ (comm @ vacuum)/4 for u in rotations])
    np.testing.assert_allclose(reached, expected, atol=2e-13)
    np.testing.assert_allclose(np.roll(reached, -1, axis=0), (rotations[1] @ reached.T).T,
                               atol=2e-13)
    print(f"exact simultaneous-translation code, commutator norm {norm(reached):.9g}")
    # Make an explicitly commuting dilation preserving positivity and first moments.
    unit = np.eye(len(fa))
    floor = .5*min(eigvalsh(fa)[0], eigvalsh(fb)[0])
    lifts = [np.kron(np.eye(2), floor*unit) + 2*np.kron(flag, f-floor*unit)
             for flag, f in zip([np.diag([1,0]), np.diag([0,1])], [fa, fb])]
    encode = np.vstack([unit, unit])/np.sqrt(2)
    off = np.eye(2*len(unit)) - encode @ encode.T
    np.testing.assert_allclose(anti(*lifts), 0, atol=1e-14)
    for lift, desired in zip(lifts, [fa, fb]):
        np.testing.assert_allclose(encode.T @ lift @ encode, desired, atol=2e-14)
    outgoing = [off @ f @ encode for f in lifts]
    np.testing.assert_allclose(comm, outgoing[1].conj().T @ outgoing[0] -
                              outgoing[0].conj().T @ outgoing[1], atol=2e-12)
    assert norm(comm, 2) <= 2*norm(outgoing[0], 2)*norm(outgoing[1], 2)


if __name__ == "__main__":
    test_bracket()
