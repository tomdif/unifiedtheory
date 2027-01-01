# Tests on the spatial cut at arbitrary Wilson coupling

27 December 2026 · Proofs for review · [Progress](WILSON_MASS_GAP_PROGRESS.md)

Let $b$ be the Wilson coefficient and $P$ the positive one-tick transfer in stationary cut probability. There are two different controls on $L(g)=\|g\|_2^2-\|Pg\|_2^2$.

* [Weighted frequencies on circles](WILSON_WEIGHTED_CIRCLE_DEGREES.md) and [conditioning on the other links](WILSON_PREDICTABLE_SLICE_GRADIENTS.md) give
$$
       \|\Pi_d\nabla g\|_2^2
              \le 27[6b+(d+2\sqrt{12db})^2]L(g)
$$
for the full projection onto total link degree $\le d$, taken after differentiating. The numerator uses the full gradient for a polynomial of that degree. [Spectral consequences](WILSON_SLICE_GRADIENT_SPECTRUM.md) include the whole subspace of energies up to $A/D$ in tick units. Its projected gradient tends to zero in operator norm when $b=O(\log D)$ and $d=o(\sqrt D)$.
* [A random rotation](WILSON_RANDOM_TARGET_ROTATION.md) replaces the final Haar dimension estimate of [the earlier argument](external/yang_mills/TotalAngularDegreeOnAnInteractingWilsonBlock.txt). [Mixed derivatives](WILSON_DISTINCT_LINK_DERIVATIVES.md) give a [point evaluation and prediction estimate](WILSON_SPARSE_POLYNOMIAL_COST.md) costing at most
$$
               [C(1+b)]^{2d}\sum_{s=0}^{\min(d,k)}\binom{k}{s}
$$
for a polynomial on $k$ interacting links. The powers are [sharp for unrestricted point evaluation](WILSON_SHARP_EVALUATION_EXAMPLES.md). For a gauge-invariant polynomial in just those links with spatial periods at least four, [counting connected components](WILSON_LOOP_DEGREE_BUDGET.md) allows truncation of the sum at $\lfloor d/4\rfloor$, up to $C^d$.

For scalar spatial plaquettes, the [polynomial derivative argument](WILSON_FACE_COST_GUIDE.md) removes the growing coupling factor. A separate [angular argument](WILSON_GRAM_GUIDE.md) permits arbitrary smooth tests of the normalized angles, controlling weaker norms of the derivatives.

## Verification

The [circle test](scripts/wilson_oriented_slice_tests.py) and [record](data/wilson_oriented_slice_tests.json) use Bessel Gram matrices in multiprecision arithmetic for tilts from zero through 2400. The replay checks 136 commutator traces and 64 adjacent frequency blocks, and checks the divergence identity by ordinary periodic quadrature in 45 cases. Seven tilts also verify that the compressed derivative on one block can be nonnormal. The [rotation test](scripts/wilson_target_rotation_tests.py) and [record](data/wilson_target_rotation_tests.json) check 1,536 positions, the radial formula through 35 integrals, mixed differences on 32 configurations and 160 second-order comparisons on a quaternion plaquette. These are finite diagnostics. With Python, NumPy, mpmath and SciPy, run

~~~sh
python3 -B scripts/wilson_oriented_slice_tests.py
python3 -B scripts/wilson_target_rotation_tests.py
~~~

The [Lean checks](UnifiedTheory/Audit/WilsonSpectralDegreeChecks.lean) and [axiom file](scripts/CheckWilsonSpectralDegreeChecks.lean) cover 13 algebraic statements including the target radius, the four-factor curvature cost, the support count by Cauchy and telescoping the heat loss. They compiled without warnings in Lean 4.28.0 using only subsets of propext, Classical.choice and Quot.sound. The weighted analytic estimates and continuum problem are outside these checks.
