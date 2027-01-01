# The spectrum of one local reading and the scalar Wilson mass measure

29 December 2026 · Proofs for review · [Project index](WILSON_MASS_GAP_PROGRESS.md) · [Reflection comparison](WILSON_LATTICE_DISPERSION.md)

## 1. The fixed reading

Use [whole-lattice limits](WILSON_CLOCK_CONE_LIMITS.md) at increasing numbers of steps $D$ per unit, with the displaced reflected norm bounds in that definition. Take a single allowed sequence of local marks of bounded physical extent. Fix any one limiting positive measure in the ordinary time direction. Remove its possible atom at the origin. No covariance under continuous rotations of the limiting fields is assumed.

* The [Mellin calculation](WILSON_NULL_MOMENTUM_MELLIN.md) controls the Fourier transform of the measure in $\log(E+p_i)$ by $C\exp(-\pi|\xi|/4)$ after a fixed positive time tilt. It also applies with arbitrary restrictions on the invariant mass and the two transverse momenta. It uses the exact [mass-window identity](WILSON_CLOCK_MASS_WINDOWS.md) and a complex phase $\exp(i\pi/4)$ from the diagonal clock.
* The [conditional density](WILSON_ANALYTIC_SHELL_DENSITY.md) at almost every mass is analytic in the three momenta at positive energy. For this individual reading the [mass orbits and energy density](WILSON_ONE_READING_THRESHOLD.md) follow. Restricting momentum to any set of positive Lebesgue volume leaves the same null sets of masses. The continuous energy density is locally Hölder of exponent $1/2$, with only isolated zeros strictly above its threshold. The earlier [individual-orbit argument](WILSON_MASS_ORBITS.md) used complex momentum completion under a different set of limit assumptions.

These results concern the spectrum seen by the reading. A given family may fail to create states in other channels. The individual measure need not give the same weight to different parts of an orbit.

## 2. Shrinking scalar marks

For a real mark invariant under the signed coordinate permutations, with support shrinking to zero in the new units and a two-point function bounded at each fixed positive separation, assume that its limiting axial correlation satisfies $C(t)=o(t^{-10})$ as $t\downarrow0$. The [plane comparison](WILSON_SCALAR_CLOCK_SLICES.md) preserves diagonal positivity at fixed invariant mass and transverse momenta. The [angular expansion](WILSON_SCALAR_CLOCK_HARMONICS.md) and three-dimensional growth bound imply [scalar rigidity](WILSON_SCALAR_CLOCK_RIGIDITY.md),
$$
               d\nu=d\zeta(m)\frac{d^3p}{E},\qquad
                           E=\sqrt{m^2+|p|^2}.
$$
The two-point function is continuously rotation invariant away from contact. An explicit free lattice example shows that the strict exponent condition matters. [Inversion](WILSON_SCALAR_MASS_INVERSION.md) recovers the positive mass measure including any atoms, and now a **single** zero of this scalar's energy density at $M>0$ would exclude every positive energy below $M$ in that channel.

## 3. Application and checks

For the actual infinite-lattice isotropic $SU(2)$ Wilson action, the [symmetric plaquette sum](WILSON_POINT_MASS_PROFILE.md) has nontrivial scalar two-point limits along subsequences even at $D\asymp b^{1/3}$ using the earlier local and bulk estimates. Their large invariant-mass behavior is $\zeta([0,M])\sim M^6/(1024\pi^5)$. At the smaller scales $D=o(b^{1/3})$ the pure power law holds for every $M$. The [choice of distance by maximizing a weighted correlation](WILSON_SCALAR_ENVELOPE.md) permits other scales and gives a normalized nontrivial scalar limit, with an explicit constraint on how far the chosen distance can exceed the target.

Neither the lower edge at physical scales nor a whole continuum hierarchy is obtained. In particular a mass measure with weight at arbitrarily small positive masses is allowed by the growth bound, even if the massless pole vanishes.

[Mellin checks](scripts/wilson_mellin_clock_checks.py) test contour phases, density recovery, isolated zeros and near-null coordinate charts. [Scalar checks](scripts/wilson_scalar_clock_checks.py) include the anisotropic derivative model, angular transforms, Abel inversion and model scale choices. The corresponding [Mellin](UnifiedTheory/Audit/WilsonMellinClockBounds.lean) and [scalar](UnifiedTheory/Audit/WilsonScalarClockBounds.lean) Lean files cover selected scalar identities and inequalities, leaving the analytic proofs for review.

