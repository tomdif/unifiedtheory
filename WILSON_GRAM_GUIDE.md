# Gradients and scores for all spatial plaquettes on a Wilson slice

27 December 2026 · Proofs for review · [Progress](WILSON_MASS_GAP_PROGRESS.md) · [Polynomial estimate](WILSON_FACE_COST_GUIDE.md)

The measures are the original periodic and time-stationary four-dimensional $SU(2)$ Wilson laws. Let $h=(1+b)^{-1/2}$. There are two normalizations with different behavior at central holonomies.

* For the scaled prices $t_f=(1+b)(1-\operatorname{Re}H_f)$, the Gram of the rows $h\nabla t_f$ has [expected eigenvalue count](WILSON_INVERSE_PLAQUETTE_GRAM.md) at most $Ck\,u^{3/2}$ below $u$ on any deterministic compression to rank $k$, including the full spatial slice. The inverse moment threshold is sharp. The proof uses a [joint density estimate](WILSON_STAR_DENSITY_ENVELOPE.md) on twelve full holonomies and [a small singular value estimate](WILSON_GAUSSIAN_OCTAHEDRON.md) on the octahedral graph.
* For the scaled angles $r_f=h^{-1}\arccos\operatorname{Re}H_f$, the rows are normalized. At [two opposite vertices](WILSON_OPPOSITE_VERTEX_ANGLES.md) there is enough joint integrability to [move any one angle at unit rate](WILSON_LOCAL_PLAQUETTE_LIFT.md) while holding every other angle stationary to first order. This yields a [uniform operator bound on averaged conditional Fisher information](WILSON_DIRECTIONAL_ANGLE_FISHER.md) for the complete angle record. [Directional shifts, prediction and spectral tests](WILSON_ANGULAR_SHIFT_CONSEQUENCES.md) follow even when the perpendicular angles are given. [Ordered tests](WILSON_SMOOTH_PLAQUETTE_PREDICTION.md) permit earlier angles in every coefficient.

All estimates hold at arbitrary $b\ge0$, on spatial periods at least three and temporal periods at least two or in stationary time. They control particular derivatives and high frequencies, allowing general low-energy states outside the tested classes. An estimate on the response of the entire physical slow subspace at fixed physical time is still needed.

## Verification

The [graph test](scripts/wilson_star_tail_tests.py) with [its record](data/wilson_star_tail_tests.json) enumerates all 4,095 nonempty edge sets. Twelve single edges give exponent three and the other sets give at least four. It checks the 22 exclusive links for each of eight seam patterns. Matrix diagnostics include 144 inverses and 1,008 compressed counts. The [oriented test](scripts/wilson_angular_score_tests.py) and [its record](data/wilson_angular_score_tests.json) build actual spatial tori. They check the local inverse by finite differences of the complete list, including the use of incoming links. There are 100 single changes, 18,525 individual derivatives, 20 simultaneous directions and three one-component integration by parts checks on periodic orbits. Graph counts are exact. Matrix, derivative and quadrature diagnostics use floating point and do not certify probability estimates.

~~~sh
python3 -B scripts/wilson_star_tail_tests.py
python3 -B scripts/wilson_angular_score_tests.py
~~~

The [graph algebra](UnifiedTheory/Audit/WilsonStarInverseChecks.lean) and [score algebra](UnifiedTheory/Audit/WilsonAngularScoreChecks.lean) cover 21 finite deductions, including the component counts, dyadic exponents, quadratic variational bound and a differentiated inverse cost. The [first](scripts/CheckWilsonStarInverseChecks.lean) and [second](scripts/CheckWilsonAngularScoreChecks.lean) axiom queries used only subsets of propext, Classical.choice and Quot.sound. Lean 4.28.0 compiled both without warnings. The analytic statements and mass gap problem are outside these formalizations.
