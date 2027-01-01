# Signed curvature, gradient transfer and verification scope

27 December 2026 · [Progress](WILSON_MASS_GAP_PROGRESS.md) · [Main estimate](WILSON_GRADIENT_INVERSE_COST.md)

For $N=2^J$ normalized isotropic blocking of the four-dimensional $SU(2)$ Wilson field, the leading squared gradient amplification in the estimate for review is $N^2+P/b$ with separate higher-norm errors, $P=C N^a$. There is no known sign of the $1/b$ correction here. At fixed $J$ the high-norm errors decay as $e^{-\sqrt b/P}$ times the sum of squared $L^4$ gradient norms and $e^{-b/P}$ times the sum of squared $L^{2(P+1)}$ norms. See [the precise hypotheses and tradeoff](WILSON_GRADIENT_INVERSE_COST.md#1-result). The result still requires $b\ge P$ and starts at a Wilson law.

## 1. Where the gain comes from

* [Conditional Gaussian domination](WILSON_MIDPOINT_DOMINATION.md) on a crossing uses noisy midpoints on all the untested slots. This permits a random parallel transport in the linear moment estimate.
* The [two-dimensional bound](WILSON_RANDOM_PLANE_FORMS.md) gives [a signed curvature inequality](WILSON_CURVATURE_FORM_BOUND.md) when both directions of the face are excluded from the difference cost. Its local weight has exponential scale $C\log^2(2b)/(\epsilon b)$. It uses an elementary second moment of the matrix coefficients.
* [Propagation to the actual output](WILSON_SIGNED_COARSE_CURVATURE.md) and [the first variation of a covariant matrix](WILSON_COVARIANT_TAYLOR_FORM.md) preserve this structure. The signed term in the group $SU(2)$ uses the invariant scalar triple product. A deterministic bound by face chords before this step has an error on the scale $1/\sqrt b$.
* For the stronger conclusion [use detours](WILSON_SPECTATOR_DETOURS.md) around the tested slots. This restores a third dimension and allows the use of [a fourth moment of a Gaussian matrix and a tensor square estimate](WILSON_SPATIAL_FORM_BOUND.md#2-a-fourth-moment-and-a-smaller-lipschitz-constant). The transfer from projections to the exponential of a norm uses [van Handel, Theorem 1.1](https://web.math.princeton.edu/~rvan/subgnote251220.pdf#page=1). The unsigned remainders are treated by a simultaneous moment estimate and the scalar inverse.
* The [gradient proof](WILSON_GRADIENT_INVERSE_COST.md) uses the actual gauge directions to remove an unphysical component. In the remaining conditional Gram matrix, average the fluctuation before taking its absolute size. Combine this with the difference margin of the local factorization.

## 2. Finite checks

[Midpoint tests](scripts/wilson_midpoint_tests.py) · [record](data/wilson_midpoint_tests.json). The binary tetrahedral group supplies a finite comparison. There are two tested slots and a spectator slot. The check uses 4,608 binary-exact twist entries, 9,216 midpoint entries and 64 choices of pairs of twists after compression of a rank-seven positive kernel. It checks 21,233,664 pointwise comparisons for those pairs and their integrated inequalities. An intentional counterexample fixes the spectator to two **different** values on opposite sides. A rank-one positive kernel then gives a nonzero first moment and violates the sub-Gaussian bound. This illustrates the importance of shared conditioning. The same script checks the choice of a detour on circle lengths 2 through 260.

[Potential tests](scripts/wilson_signed_form_tests.py) · [record](data/wilson_signed_form_tests.json). There are 40 boxes of dimension three or four with trivial and noncommuting orthogonal connections. The script checks scalar domination of 44,445 inverse blocks and 480 scalar comparisons, including free boundaries. It compares the tensor square to its block formula on 25 boxes, uses 11,620 ordered pairs in the Gaussian fourth moment, checks 500 Lipschitz estimates and compares both sides of the fourth-moment identity by polynomial quadrature on the smallest examples. These are floating-point tests. The Gaussian comparison theorem itself is an external input.

Both scripts were rerun without writing, with assertions enabled, using Python 3 and NumPy. The following check the saved records.

~~~sh
python3 -B scripts/wilson_midpoint_tests.py
python3 -B scripts/wilson_signed_form_tests.py
~~~

[Lean file](UnifiedTheory/Audit/WilsonPlaneFormChecks.lean) · [axiom queries](scripts/CheckWilsonPlaneFormChecks.lean). All 16 theorems compiled under Lean 4.28.0 and the queries reported only subsets of the usual propext, Classical.choice and Quot.sound. These verify finite algebra including the midpoint split, twist and trace inequalities, detour and difference costs, symmetric Schur estimate and Chernoff arithmetic. The group integrals, probability comparisons, uniform analytic estimates and mass gap have no formal verification in this file.

## 3. Why this falls short of an iteration

The hypotheses concern the bare input and a stack whose length is limited by a polynomial in the spacing ratio. Extending the result through order-$b$ depths needs scale-uniform estimates on the successive input distributions and control of the accumulated correction and exceptional terms. Even then, a positive excitation threshold in physical units needs a long-distance estimate for the final law and passage to the selected continuum theory.
