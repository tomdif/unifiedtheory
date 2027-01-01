# Checks for the sampled Wilson stack and its gradient scale

27 December 2026 · [Leading gradient bound](WILSON_GRADIENT_SCALING.md) · [Variance](WILSON_SHARP_POSTERIOR_GAP.md) · [Coarse action](WILSON_TRUE_COARSE_ACTION.md)

These tests separate the finite assertions checked by machine from the analytic arguments in the attached notes. No script here verifies a volume-uniform functional inequality or any statement about a continuum mass. The numeric outputs are deterministic test records. Python 3 with NumPy and SciPy is used, and assertions must be enabled.

## 1. Exact enumeration

The [component test](scripts/wilson_posterior_weight_tests.py) with its [record](data/wilson_posterior_weight_tests.json) uses four variables taking three values each, nonconstant one-site weights, four interacting edges and a triangular change of variables. It enumerates 15,841 graph pieces and 47,042 whole-component involutions with integer weights. It checks the graph marginal, full and partial swap identities, the variance inequality, the score covariance, raw support enlargement and the independent redraw bound with exact fractions. It would not suffice to verify a weight-preserving swap on the original pair after ignoring the indicator law.

The [block test](scripts/wilson_weak_block_checks.py) with its [record](data/wilson_weak_block_checks.json) uses the noncommutative quaternion group of order eight for an exact check of 40,960 pair images and the projected Jensen estimate. The moving pair has to use a multiplier commuting with the relative group element. Substituting a general right multiplier in the test broke that property. The script retains 20,480 noncommuting controls, and the [proof](WILSON_RAW_BRIDGE_COSTS.md#2-paths-and-their-density-cost) explicitly uses commutation with the exponential of the same logarithm. The numerical part of this script checks conditional heat baths on finite chains. Changing a field at the last site gives identical left responses through $n-1$ steps, with the first difference at $n$ steps in the $n$-site example. It checks 50 spectral splits and 400 interpolation inequalities.

## 2. Continuous and Fourier diagnostics

* [Stack checks](scripts/wilson_stack_checks.py) and [record](data/wilson_stack_checks.json) compare 377 $SU(2)$ character integrals with Bessel coefficients, 1,040 radial ratios, a finite quaternion example of positive compression and the periodic Schatten bound for noncommuting products, and the change of Gaussian coordinates under arbitrary pinned lists. The finite group example only exercises the operator manipulations.
* [Transport checks](scripts/wilson_transport_field_checks.py) and [record](data/wilson_transport_field_checks.json) use 400 pointwise tests of the Gaussian velocity equation with a perturbed precision and 180 checks on a single $S^3$ link subject to two tilts. The compact example compares exact radial flux integrated numerically, score covariance and differences of normalized means. The initial two-point finite difference at a nearly opposite tilt had an error about $2.23\,10^{-8}$ against a $2\,10^{-8}$ tolerance. The two integral methods agreed within $5\,10^{-15}$ there. The replay uses fourth-order differences at two step sizes and requires error below $10^{-9}$ for both.
* [Velocity symbols](scripts/wilson_velocity_symbol_tests.py) and [record](data/wilson_velocity_symbol_tests.json) follow 334 transverse stacks at depths one through four, including 1,947,872 alias matrices. The first 5,344 matrices of the individual stack calculations are also built by enumerating oriented path steps. Tests include very small nonzero momenta, boundary momenta, the two pin strengths and the upper test precision $12.1$. Sampled singular values are no substitute for the [all-depth proof](WILSON_TRANSVERSE_VELOCITY.md).
* [Tree and lift](scripts/wilson_covariant_lift_tests.py) and [record](data/wilson_covariant_lift_tests.json) form a one-cell Bloch gradient, curl, 79-path average and independent 49-free-link tree solve. All 531 solves agree modulo gauge with the transverse Fourier calculation, with 1,593 pure gradient residuals below $10^{-9}$. The unmodified tree norm reaches $3.895382$ in the sample. An inversion average and one trial longitudinal filter also pass on these data. No optimal numerical choice of filter exponent for the full hypercubic proof is inferred.

Run each linked Python script from the project root with `python3 -B`, without `--write`, to compare with its local record.

## 3. Lean scope

The following four Lean 4.28.0 files and their axiom queries were compiled locally. The 70 theorem statements use only subsets of `propext`, `Classical.choice` and `Quot.sound`. The formalization covers the indicated finite steps. Spatial estimates on all lattices, the stochastic differential equation, gauge choices, the operator-valued Fourier factorization and the application to the full probability remain mathematical arguments for review.

| Algebra checked | Theorems | Axiom query |
| --- | ---: | --- |
| [Cell counts, coupling, spectral splitting and density costs](UnifiedTheory/Audit/WilsonPosteriorArithmetic.lean) | 19 | [Query](scripts/CheckWilsonPosteriorArithmetic.lean) |
| [Group pair bijection, relative element, conditional projections and costs](UnifiedTheory/Audit/WilsonRawBridgeChecks.lean) | 12 | [Query](scripts/CheckWilsonRawBridgeChecks.lean) |
| [Velocity signs, gradient and covariance algebra](UnifiedTheory/Audit/WilsonVelocityChecks.lean) | 19 | [Query](scripts/CheckWilsonVelocityChecks.lean) |
| [Transverse scalar bounds, longitudinal damping and Gram margins](UnifiedTheory/Audit/WilsonVelocitySymbolChecks.lean) | 20 | [Query](scripts/CheckWilsonVelocitySymbolChecks.lean) |

## 4. Quantifiers that matter

The real action and posterior claims use a polynomial depending on each **fixed** order, and the bound $b\ge C N^a$ with $N=2^J$. Only a short initial portion of the expected number of doublings is covered. The realization and averaging of the data are essential. The statement about a leading $N^2$ cost for the gradient additionally requires a gauge-invariant reading, and its error depends on the distribution of that gradient. No strict contraction at frequency zero, uniform bound on every posterior, or bound on the coarse infrared variance is established by these tests.
