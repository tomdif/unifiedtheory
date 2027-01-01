# Scope and cross-checks of the conditional Wilson variance argument

27 December 2026 (New York) · Internal mathematical review · [Variance bound](WILSON_CONDITIONAL_WILSON_VARIANCE.md) · [Guide](WILSON_CONDITIONAL_VARIANCE_GUIDE.md)

## 1. Inputs and quantifiers

The sole probabilistic estimate on the interacting homogeneous law used to enter the coordinate region is [the simultaneous path bound](WILSON_UNIFORM_PATH_GAUGE.md), based on [the rectangle argument and its derivative extension](WILSON_LONG_STRIPS.md#9-keeping-the-first-marked-link-at-every-derivative-order). Its range applies since $m+2\le B^{6/5}$ and the periods are greater than $400m$. For lengths close to $m$ one must use the extended $b/16$ range of the high-moment estimate, tiling to meet its logarithmic period condition. For fixed moments its constants need not be numerically small. To turn a bound $C_q h r^{5/8}$ on each rectangle into an exceptional estimate at $h A r^{5/8}$, the moment $q$ is taken sufficiently large **after** specifying the desired fixed inverse power, since $A=B^{10^{-9}}$. The number of rectangles and all further tests in a specified lift is polynomial. This reasoning does not control the union over an exponentially large torus.

[The frame choice](WILSON_COMPATIBLE_WILSON_FRAMES.md) uses countably many candidates, so the selected boundary transform is exterior measurable. The transformation identifies a fixed free fiber with the corresponding fiber at the transformed exterior. Its extension to interior vertices is arbitrary. In particular a reading invariant only at $I$ can be evaluated by applying the inverse of the chosen change of frames. The proof never applies a derivative in exterior variables. The site action is free on this connected relative graph since any transformation stabilizing the links propagates its boundary identity along paths to all vertices.

## 2. Checks of boundary conditions

* The tangential boundary values of free variations are zero. Only the two normal endpoint jumps for each component line are removed. The sine coefficient uses three Dirichlet directions.
* The segment norm controls only sums of a component along its own direction. The multiplier $d_0 J$ mixes directions. Its estimate uses partial summation **before** taking the output difference, via the potential in [the kernel calculation §2](WILSON_RELATIVE_COULOMB_OPERATORS.md#2-kernels-and-line-norm).
* The fixed boundary source to the massive center includes a difference of endpoint terms acting on the normal links. Retaining only the parallel link extension would omit this source. See [the two estimates in §3](WILSON_MASSIVE_CONDITIONAL_CENTER.md#3-contribution-of-the-fixed-boundary).
* In the cubic action integration by parts the deleted jumps multiply a shifted tangential value of zero. Their coefficients cannot be bounded by asserting that the full zero-extension difference norm is small in terms of the relative energy.

## 3. Normalization and cancellations

There are three measures in the proof. The original measure is first restricted to the section times the interior gauge group separately on each fiber. The resulting normalized law is observed with independent noise. At a fixed observation its posterior on the **whole** section is used, including for the derivatives of the smoothed marginal. Only in the variance split is the marginal then restricted to $\mathcal Z_Y$. The conditional good mass $\alpha$ multiplies the restricted estimates before averaging. This order is essential when $\alpha$ is small for some exterior choices.

In the flat determinant computation the ordinary fixed slice is $g^\perp$ and the connection-shifted gradient is $k$. They need not coincide. Appending $k/|k|$ to the transformed slice columns is what produces the gauge determinant squared. The sign of the second derivative of the fluctuation integral and the factor $1/2$ are both needed. Applying only the first-order Poincaré inequality to the quadratic score gives an insufficient coefficient. The half weight on fluctuations follows from a second use of Poincaré on the gradient of the Neumann solution in [the convex score proof](WILSON_CONVEX_QUADRATIC_SCORES.md).

## 4. Reproduction and limitations

The following commands read the recorded outputs. Each numerical comparison is a finite diagnostic with assertions. The exponent list uses rational arithmetic.

    python3 -B scripts/wilson_relative_coulomb_tests.py
    python3 -B scripts/wilson_flat_determinant_tests.py
    python3 -B scripts/wilson_relative_trace_tests.py
    python3 -B scripts/wilson_convex_score_tests.py

The modules [CompatibleFrameChecks](UnifiedTheory/Audit/WilsonCompatibleFrameChecks.lean) and [SmoothedVarianceChecks](UnifiedTheory/Audit/WilsonSmoothedVarianceChecks.lean) cover algebra, inequalities and parameter deductions. The [first](scripts/CheckWilsonCompatibleFrameChecks.lean) and [second](scripts/CheckWilsonSmoothedVarianceChecks.lean) axiom queries check those declarations. The change of variables in growing dimension, conditional estimates, Fourier limit and operator arguments are analytic proofs for review, outside those Lean checks. This is an internal review and supplies no independent certification of the full chain.

Even a bound for every bounded reading on the conditional box with the indicated error is weaker than an exact spectral gap uniform over exterior data. In addition the Wilson coefficient in this argument is the bare coefficient. A comparable estimate on a sequence of renormalized laws approaching a physical box would need new inputs. No claim about a nonzero mass in the continuum follows by substituting the auxiliary diffusion time for Euclidean time.

