# Dispersion and invariant masses from lattice reflections

29 December 2026 · Proofs for review · [Project index](WILSON_MASS_GAP_PROGRESS.md)

## 1. What the comparison determines

For the isotropic four-dimensional $SU(2)$ Wilson specification, the [periodic Gibbs state result](WILSON_PERIODIC_MIRRORS.md#1-claim-and-scope) supplies the axial and diagonal reflection hypotheses on the **whole infinite lattice**. Consider the reflected time transfer in any such state, with the ordinary translation-invariant sector removed. Use positive finite energies $E=-\log q$ and spatial momenta $p_i$ of the unit lattice translations. The following argument is independent of the value of the positive coupling.

Put $y=\sinh^2(E/2)$, $u_i=\sin^2(p_i/2)$, $m_0=\sinh^2(\gamma/2)$ for the positive energy infimum $\gamma$, and $\Phi(v)=\sqrt{1+2v}-1$. Order the $u_i$ from smallest to largest. Then
$$
         y\ \ge\ u_3+\Phi\!\left(u_2+\Phi\!\left(
                                     u_1+\Phi(m_0)\right)\right).
$$
The right side differs from $H=m_0+\sum_i u_i$ by at most $3H^2/2$ and is at least $\max_i u_i$. This gives the leading Euclidean coefficient one simultaneously for all momentum components. It also supplies comparisons with the diagonal transfers, whose time steps have length $\sqrt2$.

There are **two different limit statements** when a unit of length contains $D\to\infty$ lattice spacings.

* If $D\gamma\to m<\infty$, the [moving spectra](WILSON_LIGHT_RAY_TEST.md) come arbitrarily close to the entire lower shell $(\sqrt{m^2+|P|^2},P)$ in the coordinates $(DE,Dp)$. Every finite cluster point lies on or above that shell. No uniform matrix element is required.
* Take instead [limits of measures](WILSON_CLOCK_CONE_LIMITS.md) for a family of local marks closed under the specified lattice symmetries and bounded physical translations, with the reflected norm bounds there. For their closed spectral support at finite positive energies [every mass fills its entire shell](WILSON_ALL_MASS_SHELLS.md). More precisely there is a closed set $\mathcal M\subset [0,\infty)$ for which
$$
        \mathcal S_t^+=\{(\sqrt{\mu^2+|P|^2},P):
                \mu\in\mathcal M,\ \mu^2+|P|^2>0\}.
$$
The set $\mathcal M$ could be empty. If nonempty its minimum may exceed $m$ when lower weights disappear. An energy-zero atom is treated separately.

The second statement can be tested in any nonempty open momentum ball. An open relative interval of masses is absent from the full positive support if and only if all the limiting measures in this family assign zero weight to it there. There is no assumption of rotational symmetry of the continuum limits in this argument.

## 2. How the proofs fit together

1. A [mixed moment identity](WILSON_CROSS_CLOCK_SPECTRUM.md) uses two choices of time direction in the same lattice correlation. It remains valid after removing the invariant projections, including in a nonergodic state. A [slit-disk calculation](WILSON_SLIT_MOMENT.md) and [iteration keeping spectator momenta](WILSON_SPECTATOR_MASS.md) give the lattice dispersion bound.
2. A [narrow cone](WILSON_NARROW_CONE.md) rules out every sufficiently low positive energy, including states at spatial momentum zero. [Four analytic tests](WILSON_SPEED_FILTER.md) give a sufficient condition on a [finite interval with explicit constants](WILSON_SPEED_ANNULUS.md). An [interpolation in a strip](WILSON_SPEED_STRIP.md) permits a [band with arbitrary fixed endpoint ratio](WILSON_SPEED_BAND.md) at sufficiently low energies.
3. The [Poisson kernel representation](WILSON_TWISTED_PLANE_MASS.md) yields the [lower shell](WILSON_SOFT_CONTINUUM_CONE.md) by bounded analytic tests after scaling. This argument also applies to limits of unweighted spectral sets, giving the sharp constant in [the moving test](WILSON_LIGHT_RAY_TEST.md#3-the-optimal-limiting-constant-in-a-band-test).
4. For actual limiting measures a [square-root lift of the mass moments](WILSON_CLOCK_MASS_WINDOWS.md) permits exact comparison on each mass interval. The [unique comparison probability](WILSON_RAPIDITY_LAW.md) has density $2/(\pi\cosh(2u))$ in relative rapidity. It yields [all the shells](WILSON_ALL_MASS_SHELLS.md), without asserting a particle pole or any particular physical spectral density.

## 3. What would be sufficient for a positive lower bound

For example, fix a nonzero physical momentum $P$ and any $s>|P|$. Proving absence of all positive energies less than $s$ throughout some fixed open ball about $P$ on the rescaled supports would imply
$$
                   \liminf D\gamma\ \ge\ \sqrt{s^2-|P|^2}.
$$
Proving the corresponding absence on limiting measures would suffice for the same lower bound on $\min\mathcal M$ for the chosen nonempty family. In both versions the open ball can be arbitrarily small but must be fixed in the stated units. A weaker estimate that the total weight is small without vanishing does not supply this input. A strict comparison of mass estimates at distinct lattice couplings is also insufficient.

The missing step is dynamical. No such exclusion on a physical Wilson trajectory, full continuum construction, nontriviality, or uniqueness of the vacuum follows here. The [neutral ultraviolet window](WILSON_NEUTRAL_SPECTRAL_WINDOW.md) concerns a different choice of scale and permits arbitrarily small masses there.

## 4. Checks

[Two-clock checks](scripts/wilson_clock_cone_checks.py) use independent axial and diagonal free-field formulas, quadratures of the slit primitive and finite meshes. [Band checks](scripts/wilson_clock_shell_checks.py) test the boundary jump in the strip, free thresholds and capped powers. [Mass checks](scripts/wilson_clock_mass_checks.py) compare both rapidity laws and free mass-restricted moments including deliberate sign errors. The [cone](UnifiedTheory/Audit/WilsonClockConeBounds.lean), [shell](UnifiedTheory/Audit/WilsonClockShellBounds.lean) and [mass](UnifiedTheory/Audit/WilsonClockMassBounds.lean) Lean files check selected scalar deductions. They do not formalize the infinite-volume, harmonic-analysis or passage-to-the-limit arguments.

