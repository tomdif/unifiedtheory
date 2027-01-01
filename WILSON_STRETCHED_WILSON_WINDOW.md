# A proposed stretched exponential interval for the Wilson theory

29 December 2026 · Research draft for review · [Index](WILSON_MASS_GAP_PROGRESS.md) · [Polynomial interval](WILSON_POLYNOMIAL_DISTANCE_WINDOW.md)

## 1. Statement and interpretation

Consider isotropic four-dimensional $SU(2)$ Wilson theory with coefficient $b$ and half-trace convention, in a periodic Gibbs state on $\mathbb Z^4$. Let $X_f=b(1-\tfrac12\operatorname{Tr}U_f)$ and $m$ be one plus the maximum-norm separation of the bases of two faces $f,h$. Put
$$
                        S=\exp(b^{1/200000}).
$$
These notes propose the following estimates for all sufficiently large $b$:
$$
 \begin{aligned}
 \operatorname{Cov}(X_f,X_h)&=
         \tfrac32\Pi_{fh}^2+O(b^{-9/10}m^{-8})\qquad(m\le S),\\
 \gamma_A(b)&=o(S^{-\ell})\qquad\text{for every fixed }\ell>0 .
 \end{aligned}
$$
Here $\Pi$ is the one-color free lattice curl projection. The second estimate is an **upper bound** for the first positive energy visible to the symmetric plaquette scalar, measured in lattice units. There is also an expansion for a fixed list of centered prices up to $N=\lceil b^{1/50000}\rceil$ powers of $b^{-1/2}$, with only even powers present. Constants can be large and the small exponent is an asymptotic result only.

The proposed improvement over the polynomial interval is the uniformity as the order, number of chart enlargements and logarithm of the distance all grow together. The length is still asymptotically shorter than $e^{c b}$ for every fixed $c>0$. Existence of an interacting continuum theory and the physical lower spectral bound are unresolved.

## 2. Steps

1. [Count the order dependencies](WILSON_QUANTITATIVE_JOINT_FLOW.md). The compensated [gauge identity](WILSON_REGULATED_GAUGE_IDENTITY.md) admits an order count with at most $6d$ vertices. Normalized tensor coefficients avoid a factorial cost at every step. This gives explicit bounds simultaneously in order and time.
2. [Iterate the weak identity at growing order](WILSON_UNIFORM_JOINT_ITERATION.md). Derivatives of the chart cutoff are paid only once along each terminating branch. [Use a bounded scalar test](WILSON_BOUNDED_CURL_TAILS.md) to avoid multiplying the cutoff error by a high power of the measured fluctuations.
3. [Apply reflection positivity to bounded angular tests](WILSON_REFLECTED_SHELL_TAILS.md). The exceptional probability enters additively. The [chart construction](WILSON_STRETCHED_WILSON_CHARTS.md) controls this error over a growing sequence of enlargements, using the [periodic mirror property](WILSON_PERIODIC_MIRRORS.md).
4. [Predict a single price](WILSON_STRETCHED_PRICE_PREDICTION.md) and [propagate products](WILSON_STRETCHED_PRODUCT_SERIES.md) after their smoothing regions first overlap. The ordinary mean must be subtracted with the distance bounds on all sublists. [The spectral calculation](WILSON_STRETCHED_SCALAR_SPECTRUM.md) then uses only reflection positivity and the leading pair estimate.

## 3. Verification scope

|Finite tests|Lean proofs on selected deductions|
|---|---|
|[Order dependencies and alternating slots](scripts/wilson_order_tree_checks.py)|[Inductive tree bound](UnifiedTheory/Audit/WilsonOrderTreeBounds.lean)|
|[Angular tests and bounded heat data](scripts/wilson_stretched_tail_checks.py)|[Geometric tail iterations](UnifiedTheory/Audit/WilsonStretchedTailBounds.lean)|
|[Product margins and failure recurrences](scripts/wilson_stretched_window_checks.py)|[Power inequalities](UnifiedTheory/Audit/WilsonStretchedWindowBounds.lean)|

The combined replay is `python3 -B scripts/check_wilson_invariant_return.py`. These checks do not establish the full analytic estimates. In particular independent review should test the uniformity of the norm constants and support bounds, the cutoff terms at growing order and the passage from formal to actual conditional expectations.

