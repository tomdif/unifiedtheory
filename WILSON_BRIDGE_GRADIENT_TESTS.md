# Finite checks on reversing a step and balancing spectral weights

27 December 2026 (New York) · [Exact replay](scripts/wilson_bridge_gradient_tests.py) · [Record](data/wilson_bridge_gradient_tests.json) · [Lean comparisons](UnifiedTheory/Audit/WilsonBridgeGradient.lean)

Run the following command in the project root to compare the calculation with the stored record.

```sh
python3 -B scripts/wilson_bridge_gradient_tests.py
```

All calculations use integers and rational numbers. Reported fields ending in `_e9` truncate the nonnegative result times $10^9$.

**Correction to the entropy step, 27 December.** The exact finite checks below stop at triangular discrimination. See [the new regression](WILSON_LONGER_RING.md) for the incorrect equality they missed and [the two extra ticks in the proof](WILSON_BRIDGE_GRADIENT.md#2-the-two-reversals) for the repair.

## Moving the anchors

For 36 choices of a positive definite transfer, test, lag and period, the script checks [the two reversals](WILSON_BRIDGE_GRADIENT.md#2-the-two-reversals) at all 450 resulting anchor pairs. The periods are 64 and 96, and the cut dimensions 2, 3 and 4. The script sums the joint laws and the reversed densities separately. It checks

* the exact drift difference, against the two original marginal expectations,
* the Cauchy bound using the rational triangular discrimination, before its conversion to an entropy,
* the orthogonal decomposition of each squared increment into the martingale part and the one-step error, including pointwise centering given the outer endpoints, and
* both sums of martingale variances.

In particular both orientations are checked, with the backward martingale indexing the observation at $l-1$. The tests require no fits to a limiting power law. No numerical bound for the constant $C_B$ of the analytic interpolation argument is used.

## Opposite signs

Use a tensor product of two positive symmetric two-state transfers diagonal in the basis of the four Walsh signs. To test [spectral balance](WILSON_LAG_BALANCE.md#2-two-opposite-signs-from-the-same-kernel) without solving a transcendental equation, take an arbitrary positive rational multiplier in the ratio $A^+/A^-$ and set $T=A^+-A^-$. Replace $T$ in the two numerators by $S=T-p(T)$. Then
$$
          p(A^+S)=\operatorname{Var}_p(T)/2,\qquad
          p(A^-S)=-\operatorname{Var}_p(T)/2.
$$
The two second moments are bounded by $\operatorname{Var}_p(T)$. The final common-mass comparison therefore holds for this variance. The balance equation in the proof lets us identify the variance with the second moment of $T$ itself.

All 30 cases check kernel proportionality, the pointwise error alternative, both integrated inequalities and the final comparison. The script uses the full enumeration of symmetric signs in [the earlier replay](scripts/wilson_cut_entropy_tests.py) at the longer lag. The smallest observed common mass exceeds 0.8341. The largest observed ratio of the left side of the final comparison to its upper bound is below 0.000213.

The Lean module checks 18 finite algebraic steps in the bridge, sign and entropy estimates. No claim about the actual large-volume covariance, stochastic sampling assumptions, or continuum limits is included in these verifications.
