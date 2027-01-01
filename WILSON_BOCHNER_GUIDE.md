# Guide to the local integrated bound

27 December 2026 (New York) · Proofs for review · [Progress](WILSON_MASS_GAP_PROGRESS.md) · [Sampled Hessian analysis](WILSON_HORIZONTAL_GUIDE.md)

## 1. Why the sign changes again

A gauge-orthogonal variation at a single sample can have negative Hessian energy even on the $\sqrt b$ scale. A field of variations depending on all the samples also pays a cost for its derivatives in the configuration. The following calculation gives a local integrated lower bound with the full Dirichlet Stokes energy on the limiting cube. In particular it recovers $4\pi^2/L^2$ on side $L\sqrt b$ for readings satisfying the norm hypothesis. The two positive derivative contributions in the bound exactly cancel the negative constant remaining after adding the Ricci term.

1. [Integrated form and bounds](WILSON_INTEGRATED_BOCHNER.md) gives the normalization, assumptions and compactness in mean needed for the derivative calculation.
2. [Gauge derivatives](WILSON_VERTICAL_BOCHNER_COST.md) gives two exact identities and the vertical contribution $12G_4-1/2$.
3. [Local derivative tests](WILSON_LOCAL_DERIVATIVE_TESTS.md) perform integration by parts on the original links. [The transverse pairing](WILSON_TRANSVERSE_BOCHNER_PAIRING.md) shows why the path dependence of these tests cancels at leading order.
4. [The cell square](WILSON_BOCHNER_CELL_SQUARE.md) identifies the transverse multiplier, the $24G_4-3$ contribution and the loss of each finite filter.
5. [The integrated argument](WILSON_BOCHNER_CANCELLATION.md) and [the local result](WILSON_MESOSCOPIC_BOCHNER_GAP.md) combine the two kinds of derivatives. The latter note specifies the spectral interpretation and why the result does not yet yield a mass gap.

## 2. Checks

* [Gauge derivative tests](scripts/wilson_vertical_bochner_tests.py) and [output](data/wilson_vertical_bochner_tests.json) check both differentiated gauge identities on smooth test fields with a nonsymmetric configuration derivative, and the finite trace computation.
* [Pairing tests](scripts/wilson_bochner_pairing_tests.py) and [output](data/wilson_bochner_pairing_tests.json) check the two-sided transverse projection, longitudinal path cancellation for two path orders and the score-to-difference sign on a finite Fourier grid.
* [Square tests](scripts/wilson_bochner_cancellation_tests.py) and [output](data/wilson_bochner_cancellation_tests.json) exercise the vertical and transverse matrix formulas on 122,296 Fourier inputs each and check 120 finite-filter identities. The skew color map is included in taking the adjoint.
* [Lean algebra](UnifiedTheory/Audit/WilsonBochnerChecks.lean) and [queries](scripts/CheckWilsonBochnerChecks.lean) check 17 component implications and identities, including the scalar deficit and cancellation.

The scripts are numerical checks. The passage from the Wilson integral to a limiting estimate is mathematical work for review, outside the finite algebra modules.
