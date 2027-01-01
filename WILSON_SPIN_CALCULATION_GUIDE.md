# From the regular gauge to the spin coefficients

27 December 2026 (New York) · Proofs for review · [Progress](WILSON_MASS_GAP_PROGRESS.md) · [Horizontal forms](WILSON_HORIZONTAL_GUIDE.md)

## 1. What changes on going from the scalar to a gauge variation

The [scalar result](WILSON_MESOSCOPIC_GUIDE.md) has a positive constant in the limiting quadratic form. The same background in the full Hessian permits short-wavelength adjustments of tangent fields. Keeping both sources of the spin term changes the sign of the limiting constant. In the exact constraint calculation the four-dimensional coefficient is $3/2-36G_4$ and the spatial coefficient is $1-(64/3)G_4-20 I_3$ with $I_3$ defined in the calculation. Both are below $-2$ in the unit three-sphere convention.

1. [Optimal gauge](WILSON_OPTIMAL_GAUGE.md) gives genuine rotations with controlled high moments and the same leading energy. [Tensor averages](WILSON_TILE_MOMENT_LAW.md) give the fixed-list product limits in this sample-dependent gauge. [Transverse approximation](WILSON_TRANSVERSE_APPROXIMATION.md) identifies linear and quadratic averages of the potential itself.
2. [Exact spin Hessian](WILSON_SPIN_HESSIAN.md) separates the commutator and ordered insertions. [Expansion on the sampled fields](WILSON_SPIN_EXPANSION.md) controls the remainder for varying tangent lists.
3. [The cell problem](WILSON_SPIN_CELL_PROBLEM.md) computes the minimizing short-wavelength correction in a closed gradient space. [The spin coefficients](WILSON_SPIN_COEFFICIENTS.md) evaluate its energy, including the correlations among all faces incident on the same component.
4. The [form and spectral proofs](WILSON_HORIZONTAL_GUIDE.md) treat the actual sampled operators, including the exact divergence constraint.

## 2. Independent finite checks

* [Gauge tests](scripts/wilson_gauge_sampling_tests.py) and [output](data/wilson_gauge_sampling_tests.json) check the polar inequality and finite reconstruction filters.
* [Hessian tests](scripts/wilson_spin_expansion_tests.py) and [output](data/wilson_spin_expansion_tests.json) differentiate the four quaternion factors directly. These include 8,136 face checks in the initial random arrays, gauge invariance and variation of the small parameter in the expansion.
* [Coefficient tests](scripts/wilson_spin_coefficient_tests.py) and [output](data/wilson_spin_coefficient_tests.json) contract the mixed finite Fourier matrices and separately evaluate the scalar integrals by numerical heat quadrature. The estimates are $G_4\simeq0.1549333902$, $I_3\simeq0.0643591672$, $\mu_\infty^{(3)}\simeq-3.5924290$, $\mu_\infty^{(4)}\simeq-4.0776020$. The analytic sign proof in the notes needs none of those decimals. For the $I_3$ integral the script integrates the time for $1/w$ separately from the full Green factor. The resulting time integral of $e^{-2s}I_0(2s)$ from zero to $t$ equals $t e^{-2t}(I_0(2t)+I_1(2t))$ by differentiation, with $I_0,I_1$ here the modified Bessel functions.
* [Lean algebra](UnifiedTheory/Audit/WilsonSpinCoefficientChecks.lean) and [queries](scripts/CheckWilsonSpinCoefficientChecks.lean) check 18 identities and implications. All matrix, spectral, probabilistic and limiting proofs beyond these components are in the research notes.

The scripts are finite numerical diagnostics. The common coefficient is the bare Wilson coefficient, with each face priced by one minus the real quaternion part. There is no spin term in the earlier scalar theorem.
