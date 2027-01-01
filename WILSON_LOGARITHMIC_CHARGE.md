# A logarithmic lower bound on the cost of a critical adjoint color

28 December 2026 · Analytic argument for review · [Equality reduction](WILSON_CRITICAL_MODE_EXCLUSION.md) · [Earlier bound](WILSON_WEIGHTED_COLOR_CHARGE.md) · [Finite checks](scripts/wilson_growing_charge_checks.py)

## 1. Statement and significance

Use the actual periodic four-dimensional $SU(2)$ Wilson probabilities, with coefficient $\beta$ for half the trace. Let $R,\beta\to\infty$, $\sqrt\beta=O(R)$ and periods exceed $4R+8$. For the gauge-invariant critical readings of [the earlier color argument](WILSON_CRITICAL_LINK_COLOR.md#1-necessary-form-of-the-response), including the logarithmic size condition there, the coefficients $c_i=P_i(\xi_i Q_i h)$ satisfy
$$
 \boxed{\displaystyle
       \liminf\frac{\beta}{\log\beta}\mathcal A\ \ge\ \frac{1}{9\pi^2},
 \qquad
 \mathcal A=
 \frac{\sum_{i,k}(1+\min(|x_i-x_k|^2,R^2))\|Q_k c_i\|^2}
      {\sum_i\|c_i\|^2}.}                                           \tag{1}
$$
Here $Q_k$ is identity minus the one-link conditional mean. Distances are between link midpoints in ticks. The earlier estimate gave $\beta\mathcal A\to\infty$ without a rate. In particular, under the open inputs of [the non-strict test](WILSON_CRITICAL_MODE_EXCLUSION.md#1-the-open-inputs), failure of a common positive selected mass would require (1) **and** $\mathcal A\to0$ on the same sequence.

This is a necessary condition. The lower bound still vanishes. It does not prove a mass gap, the non-strict test, or construction of the continuum theory.

In fact the following proof works for arbitrary adjoint triples at their respective starting vertices, with no other gauge charges, provided that for $l=\lfloor\beta^{1/6}\rfloor$ the total unscaled plaquette price in $B_{4l}$ tends to zero in probability when the root and configuration have distribution $|c_i|^2 d\mu/\sum_j\|c_j\|^2$. The boxes are centered at the starting vertices and use maximum distance. This assumption for the critical coefficients is a consequence of [growing-root flatness](WILSON_GROWING_ROOT_FLATNESS.md#1-scale-of-the-conclusion), not an assumption on the maximum over the torus.

## 2. Interior force at a weighted root

Normalize $\sum_i\|c_i\|^2=1$ and write $\mathbb P_c,\mathbb E_c$ for the resulting joint law. Pass to any subsequence with $\beta\mathcal A/\log\beta$ bounded, as otherwise the lower bound is automatic. Write $J_k$ for the force without $\beta$ as in [the interior estimate](WILSON_SMALL_ACTION_INTERIOR.md#2-the-discrete-differential-identities). We have
$$
            \mathbb E_c\|J\|_{2,B_{4l}}^2
                       \le C(l^4/\beta+\mathcal A)=O(\beta^{-1/3}). \tag{2}
$$
For a proof, $P_k |J_k|^2\le18/\beta$ uniformly. Indeed at tilt $r=\beta|\Sigma_k|$, pole coordinate $t$, $|J_k|^2=|\Sigma_k|^2(1-t^2)$. Integration of the derivative of $(1-t^2)^{3/2}e^{rt}$ gives $r\,\mathbb E(1-t^2)=3\mathbb E t$, and $|\Sigma_k|\le6$. The claim also holds at zero tilt. Split $c_i=P_k c_i+Q_k c_i$ for each term. Apply the conditional bound on the first part, and $|J_k|\le6$ on the second. Summing proves (2).

Consequently, for every fixed sufficiently small $\delta>0$, with $\mathbb P_c$ probability tending to one, both
$$
       \sum_{p\in B_{4l}} S_p\le\delta^2,\qquad
       \|J\|_{2,B_{4l}}\le (\log\beta)/l
$$
hold. Write $\mathcal G$ for this event. The [deterministic estimate (1)](WILSON_SMALL_ACTION_INTERIOR.md#1-estimate-with-no-gauge-fixing) on it gives
$$
              \|\,|1-P_p|\,\|_{4,B_{2l}}\le C(\log\beta)/l .
$$
No differentiability of $c_i$ was used to bound these exceptional probabilities.

## 3. Computing the lower bound

Use $M=\lfloor l/(\log\beta)^3\rfloor$ as the radius in [the radial gauge estimate](WILSON_RADIAL_GAUGE_COST.md#1-the-rotation-cost), with the weight parameter $m$ fixed. Its curvature term on $\mathcal G$ is $O_m((\log\beta)^{-7/4})$, whereas the scalar term is of order $(\log\beta)^{-1/2}$. Thus the squared norm in that proof is at most
$$
              (2\pi^2+o_m(1))/\log M,\qquad
                          \log M/\log\beta\to1/6 .                 \tag{3}
$$
For each $i$, smooth $c_i$ on $B_{2l}$ as in [the localized inequality](WILSON_LOCAL_COLOR_SMOOTHING.md#1-the-localized-inequality) and write $f_i$ for the result. The total squared change is $O(\mathcal A)=o(1)$. Therefore $\sum_i\mathbb E[1_{\mathcal G}|f_i|^2]=1-o(1)$, with the event evaluated at $i$. These smoothed triples still transform under the adjoint at the starting vertex. All links moved by the gauge transformations of radius $M$ are in the smoothing set. In particular one may apply [the differential estimate (3)](WILSON_RADIAL_GAUGE_COST.md#3-the-scalar-constant). For form-domain inputs the gauge identities hold almost everywhere by using the finitely many fixed vertex generators at each mesh. Linear combinations of these identities can be chosen pointwise.

The smoothing cutoff equals one on $\mathcal G$. Combine (3) with the differential estimate, integrate on that event and then sum over roots:
$$
  8(1-o(1))\le
    \frac{2\pi^2+o_m(1)}{\log M}
    \frac{(6+o_{\delta,m}(1))\beta\mathcal A}
         {1-C(\delta+m^{-1})-o_{\delta,m}(1)} .
$$
Choose $\delta$ small and $m$ large enough for a positive denominator. Take the lower limit first, then $\delta\downarrow0$ and $m\to\infty$. The coefficient is $8/(2\pi^2\cdot6\cdot6)=1/(9\pi^2)$. This proves (1).

## 4. What limits this proof

The growing moment argument uses the Wilson face price on a box of $O(\beta)$ cells to control rare configurations under the resampling weight. The next step uses a squared force estimate of order $l^4/\beta$ and an interior error of order $1/l$ in norm. Balancing $l^2/\sqrt\beta$ with $1/l$ gives the scale $\beta^{1/6}$ used here. The scale is a limitation of these estimates, with no assertion of optimality. The Ward estimate gains a factor $\log M$ from the number of radial scales. A positive constant by that calculation would require a comparable gain through order $\beta$ scales or a different source of coercivity. Extending the estimates unchanged to an exponentially growing radius would be invalid.

[Finite controls](scripts/wilson_growing_charge_checks.py) and [record](data/wilson_growing_charge_checks.json) cover local identities, geometric counts and finite diagnostics. [Selected Lean deductions](UnifiedTheory/Audit/WilsonGrowingChargeBounds.lean) and [axiom queries](scripts/CheckWilsonGrowingChargeBounds.lean) are part of the [combined replay](scripts/check_wilson_invariant_return.py). The weighted limiting arguments and the physical implications are not formalized there.
