"""Polarization selection in the vacuum of a finite periodic cochain Hamiltonian."""
from itertools import combinations, product

import numpy as np
from scipy.linalg import block_diag, eigvalsh

from tensor_hodge_vacuum_curvature import mass_filter


PAIRS = tuple(combinations(range(4), 2))
WEDGE = np.zeros((4, 6, 4))
STAR = np.zeros((6, 6))
for row, (a, b) in enumerate(PAIRS):
    WEDGE[a, row, b] = 1
    WEDGE[b, row, a] = -1
    for col, (c, d) in enumerate(PAIRS):
        sequence = (a, b, c, d)
        if len(set(sequence)) == 4:
            swaps = sum(sequence[i] > sequence[j] for i, j in PAIRS)
            STAR[row, col] = (-1)**swaps


def profile_energy(stiffness, mass=1.2, orientation=None):
    """Exact partial Fourier blocks for coefficients depending on the first coordinate."""
    length = len(stiffness)
    ident = np.eye(length)
    grad = (np.roll(ident, 1, axis=1)-np.roll(ident, -1, axis=1))/2
    weights = block_diag(*stiffness)
    assert np.linalg.eigvalsh(stiffness).min() > 0
    np.testing.assert_allclose(np.trace(stiffness, axis1=1, axis2=2).mean(), 6.)
    total = 0.
    largest_deviation = 0.
    for modes in product(range(length), repeat=3):
        freqs = np.sin(2*np.pi*np.array(modes)/length)
        if orientation is None:
            ds = [grad]+[1j*v*ident for v in freqs]
        else:
            d0_axis = orientation[0]*(np.roll(ident, orientation[0], axis=1)-ident)
            momenta = 2*np.pi*np.array(modes)/length
            signs = np.asarray(orientation[1:])
            forward = signs*np.expm1(1j*signs*momenta)
            ds = [d0_axis]+[v*ident for v in forward]
        d0 = sum(np.kron(d, np.eye(4)[:, j:j+1]) for j, d in enumerate(ds))
        d1 = sum(np.kron(d, WEDGE[j]) for j, d in enumerate(ds))
        scalar = d0.conj().T@d0
        vector = d1.conj().T@weights@d1 + d0@d0.conj().T
        largest_deviation = max(largest_deviation, np.max(abs(vector-np.kron(scalar,np.eye(4)))))
        occupied = eigvalsh(vector)
        reference = eigvalsh(scalar)
        total += mass_filter(occupied, mass)[0].sum()-4*mass_filter(reference, mass)[0].sum()
    return total, largest_deviation


def check():
    length = 5
    n = np.arange(length)
    eye = np.eye(6)
    np.testing.assert_array_equal(STAR@STAR, eye)
    print("Centered difference complex")
    for name, profile in [
        ("matched", [eye]*length),
        ("constant pseudoscalar", [eye+.34*STAR]*length),
        ("constant anisotropy", [eye+np.diag([.2,-.2,0,0,0,0])]*length),
        ("varying pseudoscalar", [eye+.34*np.cos(2*np.pi*j/length)*STAR for j in n]),
        ("varying trace", [(1+.24*np.sin(2*np.pi*j/length))*eye for j in n]),
    ]:
        excess, defect = profile_energy(np.array(profile))
        print(f"{name:23}  full energy excess {excess:.9f}  operator defect {defect:.6f}")
        if name in ("matched","constant pseudoscalar"):
            assert abs(excess) < 5e-11 and defect < 1e-12
        else:
            assert excess > .001 and defect > .01

    print("Reflection-symmetric set of forward complexes")
    length = 3
    # Off-diagonal perturbation exposes the force bias of a single oriented stencil.
    off_diagonal = np.zeros((6, 6))
    off_diagonal[0,1] = off_diagonal[1,0] = .15
    for name, profile in [
        ("matched", [eye]*length),
        ("constant pseudoscalar", [eye+.34*STAR]*length),
        ("off diagonal", [eye+off_diagonal]*length),
        ("varying trace", [(1+.24*np.sin(2*np.pi*j/length))*eye for j in range(length)]),
    ]:
        rows = [profile_energy(np.array(profile), orientation=o)
                for o in product((-1, 1), repeat=4)]
        mean = np.mean([excess for excess, _ in rows])
        print(f"{name:23} mean {mean:.8f}, individual range "
              f"[{min(e for e,_ in rows):.6f}, {max(e for e,_ in rows):.6f}]")
        if name == "matched":
            assert abs(mean) < 1e-11
        else:
            assert mean > .001



if __name__ == "__main__":
    check()
