# Signed curvature on four-dimensional boxes

27 December 2026 · [Progress](WILSON_MASS_GAP_PROGRESS.md)

The conclusions below are proofs for review for four-dimensional $SU(2)$ with the ordinary Wilson action and the specified normalized observations.

| Step | Input | Conclusion |
|---|---|---|
| [Rows](WILSON_CONDITIONAL_FIELD_ROWS.md) | One-crossing domination conditional on untested noisy midpoints | Nonlinear product bound around a whole time circle |
| [Spatial routing](WILSON_SPATIAL_FLUX_ROUTING.md) | Arbitrary orthogonal spatial connection | Exact telescoping with $O((1+r)^{-2})$ kernels and a weighted operator bound |
| [Scalar comparison](WILSON_FOUR_DIMENSIONAL_GREEN.md) | Free-end inverse in four dimensions | The spatial weight just needed, with total row sum $L^2$ |
| [Simultaneous boxes](WILSON_SIGNED_BOX_PROBABILITY.md) | These three steps | Joint failure probability at most $e^{-c\epsilon^2 b |S|}$ for specified disjoint boxes of side in $[L,2L]$ with $L\le c\epsilon\sqrt b$ |
| [Wilson form](WILSON_FOUR_DIMENSIONAL_FORM.md) | Detours, the signed expansion through the observations and unsigned price control | $P/L^2$ deterministic cost, exceptional weight of mean at most $P e^{-b/P}$ through the sampled levels |
| [Round gradients](WILSON_EXPONENTIAL_GRADIENT_RESIDUAL.md) | This form and the regular conditional transport | Squared amplification at most $N^2+P/b$ with a positive covariant difference term and residual rate $e^{-b/P}$ |

The improvement uses a fourth difference direction in the test form. No joint sub-Gaussian assertion about all Wilson curvatures after conditioning on all midpoints enters any step. The connection across time can depend on the entire sample in the scalar comparison. The spatial routing matrices have the stricter dependence in the box theorem.

The gradient conclusion uses fine periods divisible by $N=2^J$ and at least $\sqrt b$, with $b\ge P=C N^a$. Its residual multiplies a high input gradient norm or [a local variation of the reading](WILSON_LOCAL_READING_ERRORS.md). The argument gives no uniform threshold in $J$ and no estimate of an infrared mass.

## Verification

[Routing tests](scripts/wilson_flux_routing_tests.py) and [record](data/wilson_flux_routing_tests.json) implement 46,932 digital paths. There are 23,466 matrix coefficient checks in integer arithmetic and as many with real orthogonal matrices. The code compares 330,913 entries of the direct free-end inverse with Fourier inversion on the doubled torus followed by folding. Omitting the reflected images is detected by boundary tests. The other finite tests include 210 Young bounds and 30 weighted operator comparisons. The numerical cutoffs on those matrices apply only to the tested examples.

[Row tests](scripts/wilson_row_cycle_tests.py) and [record](data/wilson_row_cycle_tests.json) check 22,140 even and 7,371 odd words with six indefinite modified transfers. For the finite examples $P-T_{\phi^2}$ is positive semidefinite, which implies the required comparison on positive complementary operators. Each example also violates a unit multiplier in the mixed two-vector inequality. This checks that the abstract intermediate estimate requires care and makes no claim of sharpness of the final Wilson constant. Additional tests cover 480 conditional kernel inequalities, 400 discrete quadratic moment inequalities and a list of identical signs for which one-coordinate domination alone is insufficient.

~~~sh
python3 -B scripts/wilson_flux_routing_tests.py
python3 -B scripts/wilson_row_cycle_tests.py
~~~

The [Lean file](UnifiedTheory/Audit/WilsonRoutingChecks.lean) and [axiom queries](scripts/CheckWilsonRoutingChecks.lean) cover 13 deductions including the even norm cancellation, odd-word counting, a bilinear flux identity, the Schur and Young inequalities and the dual gradient calculation. They compiled without warnings under Lean 4.28.0 and use only subsets of propext, Classical.choice and Quot.sound. The analytic theorems are outside these finite checks.
