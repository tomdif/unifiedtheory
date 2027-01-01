# Testing both pairings of four equally spaced time slices

28 December 2026 · Conditional result for review · [Narrow separation](WILSON_NARROW_CUT_SWAPS.md) · [Sign lemma](WILSON_DIAMETER_READINGS.md) · [Starting comparison and rounding](WILSON_TURNING_DIAMETERS.md) · [One physical cube](WILSON_ONE_CUBE_SEED.md)

## 1. The two tests

On the full ordinary Wilson cube write $s=P D_N$ for the period in ticks, $16\mid s$, $m=s/2$, $h=s/4$. For complete spatial fields $X_t$ put
$$
 \begin{aligned}
  D_{\rm arc}&=\sup_{|f|\le1}
     \operatorname{Cov}\big(f(X_0,X_h), f(X_m,X_{m+h})\big),\\
  D_\times&=\sup_{\sigma}
     \operatorname{Cov}\big(\sigma(X_0,X_m), \sigma(X_h,X_{m+h})\big).
 \end{aligned}
$$
In both cases use real, symmetric functions invariant under independent gauge transformations on the two records. In the second test one need only take signs with $|\mathbb E\sigma|\le1/2$, taking the supremum to be zero on an empty class. Thus the second test excludes a nearly balanced binary decision that agrees almost perfectly after turning a diameter through a right angle.

Assume $Y(s/4)\le M=B_0P^2$ with fixed $B_0\ge1$, and the information budget (1) of [the turning argument](WILSON_TURNING_DIAMETERS.md#1-the-record-budget) under either input there. For $P$ sufficiently large and then meshes sufficiently fine the following alternative holds whenever $D_{\rm arc}\le P^{-128}$,
$$
 \boxed{\qquad Y(s)=O(P^{-124})
             \quad\text{or}\quad D_\times\ge1-O(P^{-3/2}).\qquad}    \tag{1}
$$
Here $Y$ is the log trace of the original transfer in Perron units, including the center and all momenta. Consequently, under the common-coefficient, uniformity and reconstruction hypotheses of [the physical implication](WILSON_ONE_CUBE_SEED.md#5-scope-of-a-physical-conclusion), it suffices to prove on **one** such physical side $P$, throughout the required reference and fine mesh family,
$$
 \boxed{\displaystyle
             D_{\rm arc}\le P^{-128},\qquad D_\times\le1-P^{-1}.}    \tag{2}
$$
The selected gap would then be at least $1/(60P)$ in physical units. These are open Wilson estimates. The powers in (2) are sufficient choices, with no claim of sharpness. Compared with [testing the quarter lag at many sizes](WILSON_EXACT_CUBE_CRITERION.md), (2) requires a much smaller arc error and a second pairing, but uses just one period.

## 2. Proof

By [the narrow separation estimate (1)](WILSON_NARROW_CUT_SWAPS.md), either $Y(s)=O(P^{-124})$ already or $p_0=O(P^{-124})$. In the latter case the affinity between the law of opposite cuts and its product of marginals satisfies
$$
                     a\le\sqrt{p_0}=O(P^{-62})
$$
by [the antipodal identity](WILSON_ANTIPODAL_INFORMATION.md#1-two-sided-estimates). On the four cuts separated by $u=\lfloor h/(2k)\rfloor$ and $m-u$, $k=\lceil P^2\rceil$, the same narrow separation estimate gives $\eta=O(P^{-62})$. Apply [the sign lemma](WILSON_DIAMETER_READINGS.md#1-a-stationary-chain-of-pairs) at $T=\lceil P^{14}\rceil$, $\mathcal B=P^7$, $\zeta=2P^{-60}$. Then
$$
  \zeta+8T^2\sqrt{2\eta}=O(P^{-3}),\qquad
  a+2\sqrt{2(\zeta+8T^2\sqrt{2\eta})}+2k\sqrt{3\mathcal B/T}
                                                  =O(P^{-3/2}).
$$
After [rounding the rotation](WILSON_TURNING_DIAMETERS.md#2-removing-the-remainder-in-ticks), there is a sign on ordered diameters of covariance at least $1-O(P^{-3/2})$ at lag $h$. An arbitrarily small approximation of the supremum suffices.

It remains to enforce the stated symmetries. For the exact quarter-period joint law, the two endpoints of either diameter can be interchanged while holding the other two endpoints fixed. This follows directly from the product of four equal-length symmetric kernels. The law is also invariant under independent gauge changes on all four cuts. Average the sign over endpoint exchange and the independent compact gauge groups to give a reading $g$ on one diameter, $|g|\le1$. Its covariance with the same reading on the other diameter is unchanged. If that covariance is at least $1-\delta$, then $\mathbb E g^2\ge1-\delta$ and $|\mathbb E g|\le\sqrt\delta$ by Cauchy–Schwarz. The sign of $g$, with either convention at zero, differs from it by at most $\delta$ in $L^1$ since $1-|g|\le1-g^2$. Thus its covariance drops by at most $4\delta$, and its absolute mean is at most $\sqrt\delta+\delta$. This proves (1) with exactly the indicated tests.

For large $P$, (2) forces the first branch. It yields $Y(s)\le .0049/M^3$ and we already have $Y(s/2)\le M$. This is the input of [the one-cube criterion (1)](WILSON_ONE_CUBE_SEED.md#1-one-small-number-on-the-symmetric-geometry).

## 3. Scope

The required rough input uses the same coefficient on the cube and the other geometries of the comparison. At sufficiently large fixed $P$ one may take it from [the rectangular calculation](WILSON_BULK_TRACE.md) with slack. A result obtained by tuning separately on each auxiliary cube would require further work. The argument uses the short-lag cuts to prove the implication. Neither estimate in (2) is requested on those additional cuts.

For general symmetric positive transfers the same finite alternative holds without the gauge conditions. The [discrete rank example](WILSON_RANK_STEP_GUIDE.md) demonstrates the risk of replacing the whole comparison by the first statistic on a single discrete ring at uncontrolled mesh. The second pairing and the control of refinement have specific roles in (1).
