# A prediction cost for spatial plaquette polynomials

27 December 2026 · Proofs for review · [Progress](WILSON_MASS_GAP_PROGRESS.md)

The variables are the half traces of elementary spatial plaquettes on a cut of the original four-dimensional $SU(2)$ Wilson law. The polynomial can use as many faces as desired. For $g$ of total degree $m\ge1$ in these variables, let $A$ be the number of nonconstant monomials in the list closed under lowering exponents, including all terms used by $g$. Then
$$
          \operatorname{Var}g\le
            A[C(1+m)]^{Cm}\,\mathbb E\operatorname{Var}(g\mid\mathcal O)
$$
with $\mathcal O$ all spacetime links outside the cut. The constant has no volume or coupling dependence. For example, $n$ individual face powers of fixed degree use $A\le m n$ even on a slice with all its neighbors interacting. This is a deduction for a single prediction, with no assumption on the degree of the predictor in the exterior.

1. [A twelve-face determinant](WILSON_OCTAHEDRAL_FACE_CHART.md) at a spatial vertex controls sensitivity to changes of its scalar face variables, using small rotations of the outer links.
2. [Local recovery](WILSON_LOCAL_JACOBIAN_TRANSFER.md) compares each formal derivative with the actual gradient of the link reading near the face. The conditional argument keeps a half ball on which the loss in Wilson density is bounded.
3. [Reverse moment estimates](WILSON_CIRCLE_REVERSE_MOMENTS.md) on independent conditional angles allow repeated use with small changes in the exponent.
4. [A summed bound](WILSON_PLAQUETTE_DERIVATIVE_BUDGET.md) controls the Taylor coefficients about the random field. [Prediction and energy](WILSON_PLAQUETTE_PREDICTION_COST.md) follow by comparison with an independent draw.

Even when the right coefficient is $o(D)$ for $D$ ticks per physical unit, this argument gives no bound excluding a small positive-energy projection of the reading. It does not remove the factor $A$ for extensive readings.

## Checks

The [Python test](scripts/wilson_octahedron_tests.py) with [record](data/wilson_octahedron_tests.json) computes determinant 16 exactly, checks 1,200 coefficient matrices, and tests the cleared determinant and derivative chain rule on 100 sets of link data, including initially flat and initially equatorial holonomies. Apart from the integer calculation these are floating-point checks. Use Python, NumPy, SciPy and SymPy with assertions enabled.

~~~sh
python3 -B scripts/wilson_octahedron_tests.py
~~~

The [Lean file](UnifiedTheory/Audit/WilsonFaceDerivativeChecks.lean) and [axiom queries](scripts/CheckWilsonFaceDerivativeChecks.lean) cover 11 identities and deductions including the coefficient Gram formula, reverse fourth moment algebra and the derivative iteration. They compiled without warnings under Lean 4.28.0 with only subsets of propext, Classical.choice and Quot.sound. These checks do not formalize the integration, transfer or continuum arguments.
