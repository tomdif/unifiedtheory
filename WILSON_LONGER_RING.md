# Regression for the entropy of a reversed step

27 December 2026 (New York) · [Corrected proof §2](WILSON_BRIDGE_GRADIENT.md#2-the-two-reversals) · [Script](scripts/wilson_longer_ring.py) · [Record](data/wilson_longer_ring.json) · [Earlier comparisons](WILSON_BRIDGE_GRADIENT_TESTS.md)

## What changed

For a cut $y'$ at time $i$ and $y$ at $i+1$, the reversed term $\log K_i(x,y)$ is evaluated at lag $i+1$. Consequently the old identification of $D_{\rm KL}(\alpha\Vert\alpha^*)$ with $d_i+d_T$ is false. The previous exact drift and orthogonality checks never used that identification. The [corrected argument](WILSON_BRIDGE_GRADIENT.md#2-the-two-reversals) uses a different probability $\beta$ on the same four variables with period $s+2$. It proves
$$
    D_{\rm KL}(\alpha\Vert\beta)=d_i+d_T+Y(s+2)-Y(s),\qquad
               H(\beta,\alpha^*)=O_B(s^{-1}),
$$
where $H$ is the unscaled distance between square roots. The second estimate is at fixed earlier trace bound $B$. It uses the regularity of two long kernels. The one-step kernel is integrated out.

A stricter count of anchors and the bound $d_T\le2M/s$ preserve **both original constants** for the lag comparison. The new squared root estimate costs $40M/s$ and the averaged martingale variance is at most $32/s$. Their product before the interpolation error is smaller than the previous numerical allowance $32\cdot64\,M/s^2$. The original (unmodified) numerical thresholds in the subsequent comparisons can therefore still be used.

**Cross-reference for the parallel audit.** Line 35 of [Route E Wave 192](mass_gap_swarm_20261221/route_e_redteam/AUDIT_WAVE192_OPENAI_387_390_AND_MH1AM.md#L35) repeats the old equality. The involution does make the two directed entropies between $\alpha,\alpha^*$ equal to each other. Their asserted common value $d_i+d_T$ is contradicted below. The Lean algebra and the earlier replay alone cannot certify that step.

## A case the earlier check missed

With counting reference, take
$$
     Q=\tfrac1{33}\begin{pmatrix}32&1\\1&32\end{pmatrix},
                    \quad s=32,\quad i=j=5,\quad T=21 .
$$
The following intervals have width $10^{-9}$.

| Quantity | Lower endpoint | Upper endpoint |
|---|---:|---:|
| $D_{\rm KL}(\alpha\Vert\alpha^*)$ | 0.022688373 | 0.022688374 |
| $d_i+d_T$ | 0.036421549 | 0.036421550 |
| $D_{\rm KL}(\alpha\Vert\beta)$ | 0.022319625 | 0.022319626 |

The regression uses 64 cases on strictly diagonally dominant symmetric circulants of dimensions 2 through 5, with periods 32, 64, 96 and 128. It verifies all three probability normalizations using integer powers. For the corrected formula it groups terms by the integer inside each logarithm and checks equality of the integer coefficients after clearing the common denominator. In particular the Perron factors in the two decrements cancel the ones in the change of normalizer.

The script then checks the two marginal identities for changing the lengths, the conversion to root distance, triangular discrimination and other scalar comparisons at 160 and 256 bits using Arb. The original equality fails in every one of the 64 cases. The fields ending in `_e12` give floors after multiplication by $10^{12}$. Run from the project root.

```sh
python3 -B scripts/wilson_longer_ring.py
```

This regression checks finite formulas. The interpolation bound uniform in the fine mesh is proved in the note. None of these examples certifies small covariance in the Wilson scaling regime.
