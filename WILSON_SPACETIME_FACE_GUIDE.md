# From a spacetime rank calculation to a one-frequency test

27 December 2026 · Proofs for review · [Progress](WILSON_MASS_GAP_PROGRESS.md)

For the four-dimensional $SU(2)$ Wilson law the following implications concern polynomials in the half traces of the elementary plaquettes. Write $T$ for the time period in ticks and $w$ for a slab width.

1. [A set of six vertices](WILSON_FOUR_DIMENSIONAL_CHART.md) gives full rank for 104 scalar variations at the first nonvanishing order, verified by an integer determinant. [Recovery in the interacting law](WILSON_SPACETIME_DERIVATIVE_BUDGET.md) bounds every order of scalar derivatives in terms of the prediction error from outside the links actually used. The constants depend on the degree, uniformly in volume and coupling.
2. [Appell coordinates](WILSON_APPELL_FACE_MATRICES.md) determined by the exact joint law give a lower covariance bound on the entire coefficient space. The upper covariance problem reduces to operator norms of cumulant arrays, with no growth in the number of faces from this reduction.
3. [A single temporal mode](WILSON_JOINT_CUMULANT_BANDS.md) gives a test for the ordinary-variance fraction of the reflected spectral mass in $u\le T|E|\le A$. The odd component has fraction at most $C_{u,A}w/T$ for every bounded slab reading. For general degree-two polynomials, under the stated linear input, it would suffice that the upper fourth cumulant on the displayed mode be $o(T/(1+w))$ for $w=o(T)$. This last estimate remains open for the whole quadratic space.

The fraction estimates involve the ordinary $L^2$ norm before heat evolution. An operator bound in this normalization on a thin slab would still allow states with small ordinary overlap and nonzero separated continuum correlations. A full gap proof needs further control of those states.

## Checks

The [spacetime script](scripts/wilson_spacetime_chart_tests.py) and [record](data/wilson_spacetime_chart_tests.json) use exact integer and modular elimination. They also compare 38,376 entries of quaternion derivatives with their first-order model at small nonzero perturbations. The [Appell and frequency script](scripts/wilson_appell_projection_tests.py) and [record](data/wilson_appell_projection_tests.json) check 196 cross-partition identities in both directions on a dependent scalar list and 506 contractions on positive finite transfers, together with 675 kernel identities and 14,970 lag truncation bounds. Apart from the integer certificate, these are floating-point diagnostics. The toy scalar lists and positive matrix examples are not Wilson samples.

~~~sh
python3 -B scripts/wilson_spacetime_chart_tests.py
python3 -B scripts/wilson_appell_projection_tests.py
~~~

The [spacetime algebra](UnifiedTheory/Audit/WilsonSpacetimeChartChecks.lean) with [its queries](scripts/CheckWilsonSpacetimeChartChecks.lean) and [frequency algebra](UnifiedTheory/Audit/WilsonAppellFaceChecks.lean) with [its queries](scripts/CheckWilsonAppellFaceChecks.lean) cover 21 finite identities and implications. Both compiled without warnings in Lean 4.28.0 with axiom lists contained in propext, Classical.choice and Quot.sound. This includes the residue of the reported integer. The computation of the determinant from the graph itself is in the Python script. The integration, operator arguments and spectral claims are not formalized.
