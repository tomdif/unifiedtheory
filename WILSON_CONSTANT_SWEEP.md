# Tests with a fixed number of whole time cuts

27 December 2026 (New York) · Conditional proof for review · [Constant threshold](WILSON_CONSTANT_THRESHOLD.md) · [Arithmetic and Lean](WILSON_SLOPE_BARRIER_TESTS.md) · [Heat propagation](WILSON_HEAT_PROPAGATION.md) · [Alternating projections](WILSON_TEMPORAL_HEAT_SWEEP.md)

## 1. Fixed numerical tests

Use the physical hypotheses and [three spatial shapes and time windows (1)](WILSON_CONSTANT_THRESHOLD.md#1-statement). For a time period of $s$ ticks, $16\mid s$, take $r$ cuts at $\lfloor js/r\rfloor$, $0\le j<r$, with $8\mid r$ and $r\le s$. A **fixed** $r$ suffices. Use their exact marginal and the true bridge update of one complete cut given its two neighbors. All spatial links on each recorded section are kept. Use every center sector. Cut tests and the following operator inequalities may be restricted to the gauge-invariant space.

Let $P_i$ be the single-cut conditional integration, $H=\sum_i(1-P_i)$, at rate one per cut. On centered functions let $\rho$ be the maximal correlation between the list of even cuts and the list of odd cuts. The following are separate sufficient conditions. The chosen bound is needed on all the indicated boxes at sufficiently fine refinement. Each is **open**.

| Number of cuts | Sufficient condition |
|---:|---|
| 128 | $\rho\le1/8$ |
| 256 | $\rho\le1/2$ |
| 512 | $\operatorname{gap}H\ge1/2$ |
| 1024 | $\operatorname{gap}H\ge1/10$ |
| 2048 | $\langle f,Hf\rangle\ge\|f\|^2/8-10^{-35}$ for centered real $|f|\le2$ |

The last condition allows a fixed additive error. For example if a variance estimate is known outside an exceptional part of the law, one must still account for that part in the displayed error. Merely knowing an inequality for update sets with large marginal probability need not give the required bound for functions depending on all the cuts. An alternative on the full original Wilson law, using **single fine links**, is given in §3.

## 2. The first four rows

Let $P_{\rm e}$ be conditional expectation onto the even cuts, $P_{\rm o}$ onto the odd ones. They integrate the other parity as a product conditional on the retained cuts, by the nearest-neighbor Markov law. Put $R=P_{\rm e}P_{\rm o}P_{\rm e}$ on the centered even space. It has norm $\rho^2$. Under a true Poincaré inequality with gap $\Gamma$ for $H$ we have
$$
       \rho\le b=\frac{2}{1+\sqrt{1+2\Gamma}}.                     \tag{1}
$$
Here is the short finite argument of [the alternating estimate (6)–(7)](WILSON_TEMPORAL_HEAT_SWEEP.md). For centered $f$ on even cuts let $g=P_{\rm o}f$, $w=Rf$ and $h(f)=\langle f,Hf\rangle$. Then
$$
 h(g)\le2(\|f\|^2-\|g\|^2),\qquad
 h(w)\le2(\|g\|^2-\|w\|^2),\qquad h(w+a g)=h(w)+a^2 h(g).
$$
For the first estimate decompose $f$ using the commuting pairs $P_i,1-P_i$ on even indices, with one projection chosen at each index. For an odd index, its residual kills $f$ and commutes with all but the two neighboring even projections. Thus it kills $g$ plus just those other components whose nonempty residual sets lie among the two neighbors. Its squared norm on $g$ is at most the sum of the squared norms of those components. Each nonempty residual set occurs at most twice. For the second estimate exchange parities. Each residual kills at least one of $w,g$, proving the identity.

Take unit vectors $f$ with spectral support of $R$ approaching the top $x=\rho^2$. Then $\|g\|^2\to x$, $\|w\|^2\to x^2$ and $\langle g,w\rangle=\|w\|^2$. Apply the gap to $w+\rho g$. For $\rho>0$ this gives $\Gamma \rho^2\le2(1-\rho)$, proving (1). The case $\rho=0$ is immediate. In the gauge space the projections preserve invariance.

In the first two rows put $b$ equal to the stated bound on $\rho$. Let $f,g$ be the centered opposite pair tests at positions $0,r/4$ and $r/2,3r/4$. All are even positions and the specified quarter ticks are exact. Then
$$
        \langle g,R^i f\rangle=\langle g,f\rangle
                       \qquad (0\le i\le k=r/8-1).
$$
Inserting one parity integration expands support by at most one position. As long as the two sets have not met, conditioning on the retained parity leaves the updated variables of the two tests disjoint and independent. Thus the insertion preserves the pairing, and there are $2i<r/4$ effective stages.

Use the Chebyshev polynomial $T_k(2x/b^2-1)/T_k(2/b^2-1)$, which is one at 1. The norms of the centered tests are at most one. The spectral theorem gives
$$
                   D_s\le 2e^{-2k\operatorname{arcosh}(1/b)} .    \tag{2}
$$
In order down the first four rows the exponents exceed $83,81,79,77$ respectively. Each bound is below $10^{-32}$. In fact it also suffices to bound the sum of (2)'s right side and the product of the two projection norms on $(b^2,1]$ by the same threshold. This uses that the polynomial has modulus at most one on the rest of $[0,1]$. No eigenfunction-count bound or control of very slow states orthogonal to these readings is then required.

## 3. A fixed error allowance

Suppose for centered real readings bounded by two we have
$$
       h(f)\ge\lambda(\|f\|^2-\varepsilon).
$$
The heat semigroup $S_t=e^{-tH}$ preserves the mean, invariance and sup bound. Applying the inequality along this evolution and integrating gives
$$
          \|S_{t/2}f\|^2\le e^{-\lambda t}\|f\|^2+\varepsilon .
$$
By [weighted propagation (2)](WILSON_HEAT_PROPAGATION.md#1-only-the-norms-of-the-observations-enter) on the cut circle and the two centered tests of norm at most one,
$$
       D_s\le 4 e^{-\theta r/4+(e^\theta-1)^2 t}
                                      + e^{-\lambda t}+\varepsilon .
$$
Here only nearest neighbors can give negative cross terms. In the last row take $\theta=1/4$, $t=625$, $\lambda=1/8$, $\varepsilon=8\cdot10^{-35}$. The right side is below $10^{-32}$.

For the full fine links of the original law, instead assume the following **open** estimate on the same centered invariant class. Use $H$ for the single-link heat bath with rate one per link.
$$
     h(f)\ \ge\ \frac{14745600}{s^2}
                          \big(\|f\|^2-10^{-34}\big).
$$
Choose $\theta=640/s$, $t=s^2/184320$ at sufficiently fine mesh. At most 18 other links meet a given link in a plaquette. Thus $A_\theta\le72\theta^2$, the distance is $s/4$ and both decay exponents in the propagation estimate are 80. We obtain $D_s\le5e^{-80}+10^{-34}<10^{-32}$. The time length $s$, not the number of links in a cut, determines the scale of this estimate.

All alternatives imply the hypothesis of the [fixed-threshold theorem](WILSON_CONSTANT_THRESHOLD.md). The mesh lower limit there even permits taking a successful subsequence on each geometry of the common extraction. Having few time variables does not make the inequalities finite-dimensional tests uniform in the spatial cutoff. Each recorded variable is an entire three-dimensional gauge field. No proof of these estimates on the refining family follows from a finite-temperature sample or a count of formal arithmetic checks.
