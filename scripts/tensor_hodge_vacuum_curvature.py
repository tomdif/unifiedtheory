"""Full vacuum energy of mass-split boson oscillators and filled Hodge bands."""

from itertools import combinations

import numpy as np
from scipy.integrate import quad
from scipy.linalg import eigvalsh


def mass_filter(lam, mass):
    """Third forward difference of the square root in manifestly positive form."""
    lam = np.asarray(lam)
    roots = np.sqrt(lam[..., None] + mass**2*np.arange(1, 5))
    total = roots.sum(axis=-1)
    value = 6*mass**6*total
    log_derivative = (.5/roots).sum(axis=-1)/total
    for i, j in combinations(range(4), 2):
        value = value/(roots[..., i]+roots[..., j])
        log_derivative -= .5/(roots[..., i]*roots[..., j])
    return value, value*log_derivative


def finite_band_check():
    # Weighted cochain complex of an oriented four-simplex. The arbitrary
    # positive weights also exercise the adjoints and complementary zero modes.
    cells = [list(combinations(range(5), p+1)) for p in range(5)]
    weights = [np.linspace(.7+.1*p, 2.3, len(k)) for p, k in enumerate(cells)]
    d = []
    for p in range(4):
        incidence = np.zeros((len(cells[p+1]), len(cells[p])))
        for row, cell in enumerate(cells[p+1]):
            for j in range(len(cell)):
                face = cell[:j]+cell[j+1:]
                incidence[row, cells[p].index(face)] = (-1)**j
        d.append(np.sqrt(weights[p+1][:, None]/weights[p][None, :])*incidence)
    np.testing.assert_allclose(d[1]@d[0], 0, atol=1e-15)
    total, expected = 0., 0.
    for weight, b in ((-4, d[0]), (1, np.vstack((d[0].T, d[1])))):
        eigen = np.maximum(eigvalsh(b.T@b), 0.)
        expected += weight*sum(mass_filter(eigen, 1.2)[0])
        for j, mult in enumerate((-1, 3, -3, 1), 1):
            copies = mult*weight
            m = 1.2*np.sqrt(j)
            if copies > 0:
                # Two real oscillators per degree of freedom in each copy.
                energies = eigvalsh(m*m*np.eye(b.shape[1])+b.T@b)
                total += copies*np.sqrt(energies).sum()
            else:
                h = np.block([[-m*np.eye(b.shape[1]), b.T],
                              [b, m*np.eye(b.shape[0])]])
                levels = eigvalsh(h)
                assert sum(levels < 0) == b.shape[1]
                total += abs(copies)*levels[levels < 0].sum()
    np.testing.assert_allclose(total, expected, atol=4e-12)
    print(f"Finite cochain ground, raw occupied and oscillator levels {total:.12f}, "
          f"filtered Hodge sum {expected:.12f}")


def surface_energy(radius, mass, cutoff):
    ell = np.arange(cutoff+1, dtype=float)
    lam = ell*(ell+1)/radius**2
    val, deriv = mass_filter(lam, mass)
    degeneracy = 2*ell+1
    total = degeneracy@val
    log_radius_deriv = degeneracy@(-2*lam*deriv)
    # ell>K: (2ell+1) f <= (9/8) M^6 r^5 ell^-4.
    tail = (3/8)*mass**6*radius**5/cutoff**3
    return total, log_radius_deriv, tail


def smooth_test():
    c_r = (9*np.sqrt(3)-6*np.sqrt(2)-7)/(24*np.pi**2)
    c_next = (1+3*np.sqrt(2)-3*np.sqrt(3))/(16*np.pi**2)
    integral = quad(lambda y: np.exp(-y)*(-np.expm1(-y))**3/y**2.5, 0, np.inf,
                    epsabs=2e-12)[0]
    np.testing.assert_allclose(c_r, integral/(32*np.pi**2.5), rtol=1e-11)
    q = .28
    radii = np.exp([q, -q])
    target = 32*np.pi**2*np.sum(radii**2)
    target_force = 64*np.pi**2*(radii[0]**2-radii[1]**2)
    target_next = 64*np.pi**2/3
    print("Sphere product at fixed four-volume")
    print("   M    -E/(M^3 c_R)     exact R      derivative       tail bound")
    previous = None
    for mass in (2., 4., 8., 16., 32.):
        pieces = [surface_energy(r, mass, 65536) for r in radii]
        # Report minus the energy to compare directly with positive scalar curvature.
        energy = 2*(pieces[0][0]+pieces[1][0])
        force = 2*(pieces[0][1]-pieces[1][1])
        norm = mass**3*c_r
        tail = 2*(pieces[0][2]+pieces[1][2])/norm
        print(f"{mass:4.0f} {energy/norm:17.8f} {target:12.7f} "
              f"{force/norm:15.8f} {tail:13.4g}")
        errors = np.array([abs(energy/norm-target), abs(force/norm-target_force)])
        if previous is not None:
            assert np.all(errors < previous)
        previous = errors
        if mass == 32.:
            np.testing.assert_allclose((energy/norm-target)*mass**2*c_r/c_next,
                                       target_next, rtol=3e-4)
            assert errors[1] < 7e-5 and tail < .0001
    print(f"Exact shape derivative {target_force:.9f}")


if __name__ == "__main__":
    finite_band_check()
    smooth_test()
