"""Filled two-orbital clock on round S³. Units set the mixing entry to one.

The two radii use the same normalized angular harmonics in the half-density
representation. One orbital is occupied per harmonic. All sums are limits of
angular cutoffs at fixed m. The volume subtraction is a chosen scalar offset.
We also evaluate a single joint sequence of finite orbital cutoffs n <= m^5.
Scaling n=mR y gives the dressing and rotation constants from the convergent
integrals of y²/(1+y²)^4 and y²/(1+y²)^6, which are π/32 and 7π/512.
"""
import math
import numpy as np


def sphere_sum(radius, mass):
    """Sum n²/A², with A=m²+(n²−1)/R², from the coth partial fractions."""
    u = math.sqrt((mass * radius) ** 2 - 1)
    x = math.exp(-2 * math.pi * u)
    coth = 1 + 2 * x / (1 - x)
    csch2 = 4 * x / (1 - x) ** 2
    return radius**4 * (math.pi * coth / u - math.pi**2 * csch2) / 4


def reference_energy(radius, mass):
    """s sum n²/A² minus 6m²Vol, rationalized before evaluating."""
    mr = mass * radius
    u = math.sqrt(mr**2 - 1)
    x = math.exp(-2 * math.pi * u)
    return 12 * math.pi**2 * mass**2 * radius**3 * (
        1 / (u * (mr + u)) + mr / u * 2 * x / (1 - x)
        - math.pi * mr * 4 * x / (1 - x) ** 2)


def mixed_sum(r, s, mass):
    """Sum n²/(A_r A_s), including two distinct nonzero radii."""
    if r == s:
        return sphere_sum(r, mass)
    u, v = [math.sqrt((mass * x) ** 2 - 1) for x in (r, s)]
    def thermal(t):
        x = math.exp(-2 * math.pi * t)
        return 2 * t * x / (1 - x)
    return r*r*s*s * math.pi / 2 * (
        1 / (u + v) + (thermal(v) - thermal(u)) / (v*v - u*u))


def band(n, radius, mass):
    a = mass**2 + (n*n - 1) / radius**2
    gain = 48 * math.pi * mass**3
    gap = mass**2
    z = gain / gap
    summed = a*a + 1 + z
    energy = 2 * gain / (summed + np.hypot(a*a + z - 1, 2*a))
    bare = gain / (a*a + 1)
    loss = bare * (gain - bare) / (gap * summed - bare - energy)
    # tan(theta_bare) and tan(theta_dressed), toward the negative first orbital.
    return a, energy, loss, 1 / a, (1 - energy / gap) / a


def distance_sq(log_inverse_fidelity_times_two):
    return -2 * np.expm1(-.5 * log_inverse_fidelity_times_two)


def distances_from_blank(n, radius, mass, raw, dressed, move):
    """Sum the leading 1/A² over all harmonics and only cut the remainder."""
    lead = sphere_sum(radius, mass)
    def blank(t):
        return distance_sq(lead + np.sum(n*n * (np.log1p(t*t) - raw*raw)))
    angle = move / (1 + raw*dressed)
    bare_dressed = distance_sq(np.sum(n*n * np.log1p(angle*angle)))
    return blank(raw), blank(dressed), bare_dressed


def run(mass, radii=(1., 1.5)):
    gain = 48 * math.pi * mass**3
    gap = mass**2
    cap = math.ceil(64 * mass * max(radii))
    n = np.arange(1, cap+1, dtype=float)
    occupations = []
    changes = []
    for r in radii:
        a, e, loss, raw, dressed = band(n, r, mass)
        # Compared to n² s/A², these residuals fall at least as n^−6.
        missing = np.sum(n*n * gain / (a*a * (a*a + 1)))
        bare_energy = reference_energy(r, mass) - missing
        dressing = np.sum(n*n * loss)
        energy = bare_energy - dressing
        # A >= n²/r², e0-e <= s²/(gap A⁴). Summation by an integral.
        energy_error = (gain + gain**2/gap) * r**8 / (5 * cap**5)
        # An actual finite angular regulator, independent of the radius.
        # The leading omitted tail is gain*r^4/K. The integral test bounds
        # the n^-2 sum by 1/K ± 1/K², and 1-(1+x)^-2 <= 2x.
        cutoff = mass**5
        joint_energy = energy - gain*r**4/cutoff
        u_squared = (mass*r)**2 - 1
        joint_error = (energy_error +
                       gain*r**4*(1/cutoff**2 + 2*u_squared/(3*cutoff**3)) +
                       (gain + gain**2/gap)*r**8/(5*cutoff**5))
        ref = 6 * math.pi**2 * r
        blank0, blank1, rotated = distances_from_blank(
            n, r, mass, raw, dressed, e/(gap*a))
        # These bound errors in squared distances as well, since d/dx of
        # 2(1−exp(−x/2)) is at most one for nonnegative exact exponent.
        distance_error = (4 * gain/gap + 3) * r**8 / (5 * cap**5)
        rotation_error = (gain/gap)**2 * r**12 / (9 * cap**9)
        print(f"R={r:.2f} m={mass:5d}  E_bare={bare_energy:.9f}"
              f"  E_dressed={energy:.9f}  target={ref:.9f}"
              f"  E_tail<{energy_error:.2g}  m*d²_blank={mass*blank1:.8f}"
              f"  m^7*d²_rotation={mass**7*rotated:.6f}"
              f"  E_joint={joint_energy:.9f} (tail <{joint_error:.2g})")
        assert 0 < blank1 < blank0 + distance_error
        assert rotated > 100 * rotation_error
        assert energy_error < 2.e-7 * dressing
        if mass >= 2048:
            np.testing.assert_allclose(mass*dressing, 72*math.pi**3*r**3, rtol=2.e-6)
            np.testing.assert_allclose(mass*blank1, math.pi*r**3/4, rtol=.001)
            np.testing.assert_allclose(mass**7*rotated, 31.5*math.pi**3*r**3, rtol=3.e-6)
        occupations.append((raw, dressed))
        changes.append(energy-ref)
    r, s = radii
    raw_r, state_r = occupations[0]
    raw_s, state_s = occupations[1]
    tangent = (state_r-state_s) / (1 + state_r*state_s)
    lead = sphere_sum(r, mass) + sphere_sum(s, mass) - 2*mixed_sum(r, s, mass)
    separation = distance_sq(lead + np.sum(n*n * (
        np.log1p(tangent*tangent) - (raw_r-raw_s)**2)))
    # For B=max(r,s)^2/n², |tan Δθ−(1/A_r−1/A_s)| ≤ (2s/gap+1)B³.
    pair_error = (4*gain/gap+3) * max(r,s)**8 / (5*cap**5)
    cross_limit = math.pi*((r**3+s**3)/4-r*r*s*s/(r+s))
    print(f"  two-radius m*d²={mass*separation:.8f}, limit={cross_limit:.8f},"
          f" d²_tail<{pair_error:.2g}, relative phase rate error={changes[1]-changes[0]:.8f}")
    if mass >= 2048:
        np.testing.assert_allclose(mass*separation, cross_limit, rtol=.001)
    return changes


if __name__ == "__main__":
    for radius in (1., 1.5):
        for n_test in (1, 7, 31):
            mass = 4
            a, e, _, _, tangent = band(np.array(n_test), radius, mass)
            h = mass**2*np.array([[a*a, a], [a, 1.]])
            h[0,0] += 48*math.pi*mass**3
            vals, vec = np.linalg.eigh(h)
            np.testing.assert_allclose(e, vals[0], rtol=1.e-10)
            np.testing.assert_allclose(tangent, -vec[0,0]/vec[1,0], rtol=1.e-10)
    offsets = [run(m) for m in (32, 128, 512, 2048, 8192)]
    np.testing.assert_allclose(np.array(offsets[-2])/offsets[-1], 4, rtol=.001)
