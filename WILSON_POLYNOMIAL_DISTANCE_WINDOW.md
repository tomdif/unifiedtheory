# A proposed polynomial-distance theorem for four-dimensional Wilson theory

29 December 2026 · Research draft for independent review · [Index](WILSON_MASS_GAP_PROGRESS.md) · [Earlier interval](WILSON_REFLECTION_FLOW_WINDOW.md)

## 1. What the result would say

Consider isotropic $SU(2)$ Wilson theory in a periodic Gibbs state on $\mathbb Z^4$ at coefficient $b$, with half trace, $g=b^{-1/2}$ and $X_f=b(1-\operatorname{Re}U_f)$. For every pair of fixed powers $K,J$, the following notes propose a proof of a uniform asymptotic expansion through order $b^{-J}$ for a fixed number of centered prices out to distance $b^K$. For example, if $m$ is one plus the distance between two face bases and $m\le b^K$, they give
$$
 \operatorname{Cov}(X_f,X_h)=
            \tfrac32 \Pi_{fh}^2+
             O_K\!\left(b^{-1}(1+\log m)^{C_K} m^{-8}\right),
 \qquad \Pi=d C d^* ,
$$
where $C$ is the one-color transverse free covariance. There is a corresponding expansion of the pressure at every fixed order. For the positive spectral edge $\gamma_A$ of the symmetric plaquette scalar in lattice units the proposed consequence is
$$
                     \gamma_A(b)=o(b^{-K})\qquad(K>0).
$$
This is an **upper bound**. A positive physical mass and an interacting four-dimensional continuum construction remain open. These arguments use arbitrary fixed powers. The order of truncation, size thresholds, box margins and constants all depend on the requested powers. None of these estimates may be evaluated by taking $K$ to grow with $b$.

## 2. Where the distance loss went

The [earlier argument](WILSON_HIGHER_FLOW_ORDERS.md) kept a fixed long inverse gradient in the density. It lost a power of the smoothing length at successive orders. The following changes address that problem.

1. [Run the determinant variables with the link fields](WILSON_JOINT_LOCAL_FLOW.md). All contractions at one length have finite range at that same length. The link field used for the polynomial calculation is unrestricted, though its Gaussian increments are transverse.
2. [Use a compensated gauge variation](WILSON_REGULATED_GAUGE_IDENTITY.md). In the differentiated identity the two residual traces each have one smoothing kernel. [Test by a longitudinal wave](WILSON_JOINT_POWER_COUNTING.md#3-the-only-missing-constant) to bound the relevant quadratic coefficient at each order. A parameter for all parallel faces gives the needed constant-field cancellation also for a single localized price.
3. On the **actual** open chart [contract the remaining ghost pairs](WILSON_LOW_GHOST_PAIRINGS.md) with the full determinant tilt. The primitive bounds make the correction a bounded operator between two low-frequency endpoints. [Earlier-time differentiation](WILSON_JOINT_FUTURE_EQUATION.md) then cancels all derivatives of later tests. The [weak iteration](WILSON_JOINT_WEAK_ESTIMATE.md) gives arbitrary inverse powers of $B=\sqrt b$ by increasing a fixed order.
4. Use [color rank and reflection positivity](WILSON_COLOR_GRAM_REFLECTION.md) to bound the curls themselves by their spatial changes. [Rebuild the chart at successive powers](WILSON_POLYNOMIAL_WILSON_CHARTS.md). This part uses [periodic mirrors](WILSON_PERIODIC_MIRRORS.md) and [deterministic primitive recovery](WILSON_RECOVERING_PRIMITIVES.md). It does not assume reflection positivity in arbitrary diagonal mirrors of finite periodic rectangles.

## 3. Observables

* [The single price and pressure](WILSON_ALL_ORDER_FACE_PRICE.md) use the limit of the constant part of a local insertion. [Smooth bounded local observables](WILSON_LOCAL_WILSON_EXPANSION.md) need only the absence of invariant linear terms.
* [Separated centered products](WILSON_SEPARATED_PRICE_EXPANSION.md) evolve individually up to a fixed fraction of the smallest separation. Thereafter one must use the combined insertion. The individual powers of the distance gained before that scale are retained at every fixed order.
* [Scalar spectral estimates](WILSON_POLYNOMIAL_WILSON_SPECTRUM.md) follow by positivity, with a direct ratio argument for the upper bound. The final example there illustrates why a lower bound requires information beyond all the displayed inverse power expansions.

## 4. Checks

|Finite example or calculation|Selected Lean proof|
|---|---|
|[Single-cycle gauge variations and quadrature](scripts/wilson_regulated_gauge_checks.py)|[Matrix identities](UnifiedTheory/Audit/WilsonRegulatedGaugeBounds.lean)|
|[Rational graded heat operations](scripts/wilson_joint_flow_checks.py)|[Parity and algebra](UnifiedTheory/Audit/WilsonJointFlowBounds.lean)|
|[Field degrees and longitudinal test](scripts/wilson_power_induction_checks.py)|[Subtractions and power bounds](UnifiedTheory/Audit/WilsonPowerInductionBounds.lean)|
|[Open pairings and factorization](scripts/wilson_low_ghost_checks.py)|[Resolvent identities](UnifiedTheory/Audit/WilsonLowGhostBounds.lean)|
|[Time-ordered odd and even tests](scripts/wilson_joint_future_checks.py)|[Drift and budgets](UnifiedTheory/Audit/WilsonJointFutureBounds.lean)|
|[Propagation beyond first contact](scripts/wilson_polynomial_window_checks.py)|[Chart and spectral inequalities](UnifiedTheory/Audit/WilsonPolynomialWindowBounds.lean)|

The combined replay is `python3 -B scripts/check_wilson_invariant_return.py`. These are limited checks. In particular the finite quadrature is a numerical diagnostic. None of them verifies the whole polynomial-distance theorem. Independent scrutiny should address the order induction in the regulated identity, the normalized multitime contractions on the Wilson chart, cutoff and reflection hypotheses and the dependence of the estimates on distance and volume.

