# Finite Wilson boxes and the entropy cost of a chart failure

29 December 2026 · Proposed proof for review · [Progress](WILSON_MASS_GAP_PROGRESS.md) · [Earlier interval](WILSON_STRETCHED_WILSON_WINDOW.md)

For four-dimensional $SU(2)$ Wilson theory let $b$ multiply half the trace, $B=\sqrt b$, $t_B=b^{1/200000}$, $S=e^{t_B}$. On a finite torus with $V$ sites and shortest period $M\ge S^5$, write $\mu$ for the ordinary Wilson law and $\nu$ for any competing probability. Write $Y_z$ for failure of the small open Coulomb chart on the cube of side $D\le S^{3/2}$ based at $z$, as in [the full statement](WILSON_FINITE_WILSON_CHARTS.md#1-result). The proposed inequality is
$$
   V^{-1}\sum_z \nu(Y_z)\le
        e^{-t_B^3/4}+ D^4 S^{50000}\left(\frac{D_{\rm KL}(\nu\Vert\mu)}V
                                                      +\frac1M\right).
$$
Ordinary rectangular tori of arbitrary parity and aspect are included. At $M\ge e^{t_B^3}$ this gives [the stretched-interval adjoint estimate](WILSON_FINITE_STRETCHED_CHARGE.md#1-ordinary-finite-tori) at a fixed root. It also gives a [bound on the number of exceptional cubes near a selected link](WILSON_FINITE_STRETCHED_CHARGE.md#3-selecting-a-root-using-the-field). Selection at an individual center and a positive limiting physical mass remain open.

## Argument

1. [Compare different finite geometries](WILSON_MIRROR_ENTROPY_COMPARISON.md) while retaining the relative entropy of the output law. Choose the period lattice separately for each mirror. This avoids any diagonal positivity assumption on the input law.
2. [Transfer local Wilson specifications](WILSON_AVERAGED_WILSON_SPECIFICATION.md) by a coloring and conditional entropy. [Propagate the derivative of a cutoff](WILSON_TRANSPORTED_CUTOFF_ESTIMATE.md) to pay only the ratio of lengths in the oscillation inequality.
3. [Use a signed squared angular mark](WILSON_PENALIZED_GRAM_TEST.md). Its radial subtraction pays for the oscillation of the radial factor in the measure tilted by that very mark. A spatial grid at each [matched length](WILSON_FINITE_WILSON_CHARTS.md#3-oscillations-at-a-matched-length) controls the accumulation in the entropy coefficient.

## Checks

|Finite controls|Lean deductions|
|---|---|
|[Entropy comparisons and a diagonal finite-group model](scripts/wilson_mirror_pressure_checks.py)|[Variational inequalities](UnifiedTheory/Audit/WilsonMirrorPressureBounds.lean)|
|[Angular mark parities and penalty](scripts/wilson_penalized_gram_checks.py)|[Rank and penalty implications](UnifiedTheory/Audit/WilsonPenalizedGramBounds.lean)|
|[Geometric counts and margins](scripts/wilson_chart_entropy_checks.py)|[Scale factors](UnifiedTheory/Audit/WilsonChartEntropyBounds.lean)|

The finite-group enumeration uses a two-dimensional $\mathbb Z_2$ comparison only. It tests the wall geometry. The four-dimensional $SU(2)$ argument uses the analytic factorization, and the full estimates depend on the preceding chart and joint-flow proofs. They require independent review.

