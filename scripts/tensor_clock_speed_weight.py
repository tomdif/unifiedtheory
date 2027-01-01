"""Compare a static Newton pole with the time response of positive oscillator ports."""
import numpy as np
from scipy.linalg import eigh


def response(mass, gap, stiffness, drive, x, y):
    return drive @ np.linalg.solve(gap+x*stiffness+y*mass, drive)


def test_coupled_modes():
    mass = np.array([[1.3, .4, -.2], [.4, 2.1, .13], [-.2, .13, .91]])
    stiffness = np.array([[.83, .26, .07], [.26, 1.4, -.21], [.07, -.21, .69]])
    row = np.array([[0.,1.,.5], [0.,-.4,1.]])
    gap = row.T @ row
    drive = np.array([1.15, .82, -.6])
    v2 = eigh(stiffness, mass, eigvals_only=True)[-1]
    exact_residue = drive[0]**2/stiffness[0,0]
    for k in (.25, .07, .02, .004):
        x = k*k
        static = response(mass, gap, stiffness, drive, x, 0.)
        static_shorter = response(mass, gap, stiffness, drive, 2*x, 0.)
        imaginary = response(mass, gap, stiffness, drive, x, v2*x)
        frequencies2, modes = eigh(gap+x*stiffness, mass)
        weights = (modes.T @ drive)**2/frequencies2
        np.testing.assert_allclose(weights.sum(), static)
        deficit = 1-imaginary/static
        bound = 1-static_shorter/static
        fraction = weights[frequencies2 <= 3*v2*x].sum()/static
        assert deficit >= bound-1e-13 and fraction >= (4*deficit-1)/3-1e-13
        print(f"k={k:g}: k² chi={x*static:.7f}, Euclidean deficit={deficit:.7f}, "
              f"static lower bound={bound:.7f}, low-frequency fraction={fraction:.7f}")
    np.testing.assert_allclose(x*static, exact_residue, rtol=2e-5)
    assert bound > .4999 and fraction > 1/3


def test_fast_auxiliary():
    """At fixed nonzero k the slow Euclidean experiment distinguishes the speed regimes."""
    k, nu, B = .31, .31, 1.
    for gain in (8., 32., 128., 512.):
        x = k*k
        static = 1/(B*x+1/gain)
        fast = 1/(B*x+1/gain+nu**2/gain**2)
        slow = 1/(B*x+1/gain+nu**2)
        mass_gap_fast = np.sqrt(gain)
        mass_gap_slow = 1/np.sqrt(gain)
        print(f"gain={gain:g}: response / static at fixed frequency: "
              f"fast {fast/static:.8f}, bounded speed {slow/static:.8f}, "
              f"respective gaps {mass_gap_fast:.4f}, {mass_gap_slow:.4f}")
    assert fast/static > .9999 and .5 < slow/static < .506


if __name__ == "__main__":
    test_coupled_modes()
    test_fast_auxiliary()
