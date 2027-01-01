# Local posterior bounds after pinning the original tree coordinates

27 December 2026 (New York) · Analytic extension for review · [Conditioning the transformed seeds](WILSON_SEED_CONDITIONING.md) · [Two local directions](WILSON_REVERSIBLE_POSTERIOR_MAP.md)

## 1. Raw site groups

Use the same history, one-step estimates and arbitrary-volume expansion as in [the transformed-seed argument](WILSON_SEED_CONDITIONING.md). In a step $U_i\to V=U_{i-1}$ use the **original** site groups $X$ of [the tree construction (T5)](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/sampling.md#3-local-tree-coordinates), comprising the $z$ coordinates on the nontree links, the Haar frames and step tags. In particular the pinned data can be recovered locally from the sampled variables of the actual forward step. The coordinate groups and which variables are assigned to them are fixed geometrically. The frames at internal vertices are included so the untransformed finer links can be reconstructed.

For deterministic disjoint site sets $A,F$, using $b=b_i$, the proposed extension of (1) in the transformed-seed argument is
$$
 \boxed{\displaystyle
 \mathbb E\big\|\mathcal L(X_A\mid V,X_F)-
                 \mathcal L(X_A\mid V|_{A[d]},X_{F\cap A[d]})\big\|_{\rm TV}
                 \le C (1+d)^4 |A| e^{-c d/b^{80}} .}                       \tag{1}
$$
The proof uses a separate substitution for each **set** $F$. All bounds are independent of the set and averaged in the true pin law. A uniform assertion conditional on every value of $X_F$ is not used. The [single-step whitening estimates](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/whitening.md) and [the exact tails](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/volume.md#1-an-exact-local-comparison-of-the-two-copy-weights) are analytic inputs. Here are details of the changes required with the extra pins.

## 2. The new substitution

At fixed $V,X_F$ let $I$ be the list of free real $z$ coordinates, retaining the corresponding free frames and tags. Use (T11)–(T12), writing $D_I,D_F$ for the indicated columns. Let $m=\exp((\log\log b)^2)$ and let $\bar z_F$ denote coordinate clipping of $z_F$ at $m^{1/4}$. Use
$$
      H_I=H[I,I],\qquad \bar q=q+D_F\bar z_F,\qquad
                              l_I=D_I^*\bar q .
$$
The linear term has no contribution from the diagonal near-mark projection. On vectors supported on $I$, (T12) gives
$$
                   \mathcal L_b^{-1}\le H_I\le\mathcal L_b
$$
as forms. All row-sum, column-sum, range and finite-read bounds are unchanged or increased by a polylogarithmic factor. One has $\|l_I\|_\infty\le\mathcal L_b m^{1/4}$. Rows and powers with omissions at $F$ can be implemented by coordinate projections in the original space. There is no inversion on the pin set.

Use the same finite polynomial order $J$ as in the volume comparison, a sufficiently large power of $1+\log b$. With $\Lambda$ a polylogarithmic strict upper bound, put
$$
 \begin{aligned}
   M&=1-H_I/\Lambda,\qquad
   S=\Lambda^{-1/2}\sum_{\nu=0}^J 4^{-\nu}{2\nu\choose\nu}M^\nu,\\
   u&=-\Lambda^{-1}\sum_{\nu=0}^J M^\nu l_I,\qquad z_I=u+S v .
 \end{aligned}                                                      \tag{2}
$$
This substitution is exact in integration with the true domain indicator. Its determinant depends on the fixed data only. The clipped quadratic on the free coordinates is
$$
    \tfrac12\|v\|^2
        +\tfrac12 v^*(S^* H_I S-1)v+v^*S^*(H_I u+l_I)
        + \text{a constant}.
$$
Both residual matrices or vectors have sup row bounds at most $\mathcal L_b m^{1/4}e^{-J/\mathcal L_b}$ by (T13)'s polynomial estimates on the principal block. The quadratic with the **actual** pins adds, up to an irrelevant constant,
$$
                  (D_F(z_F-\bar z_F))^*D_I(u+Sv).                 \tag{3}
$$
Keep (3) exactly. Each summand after grouping at a clipped pin has polylogarithmic radius and vanishes unless that pin is marked. It is never treated as a uniformly small perturbation. This clipping of the shift avoids assigning a small absolute bound to an uncontrolled linear source.

## 3. Rechecking the inputs to the crossing estimate

**Marks.** Keep the $V$ marks of the whitening argument. Mark a pinned site if any $|z_F|$ component exceeds $m^{1/4}$. Mark a free site if any $|v|$ component exceeds $m^{1/3}$. The true $z$ is bounded globally by $C\sqrt b$ by the chart. As in §2 there, $S^{-1}$ has polylogarithmic row sum and a finite-radius polynomial approximation with row error $o(1/\sqrt b)$ by increasing $J$. Thus the actual $v$ is bounded globally by $\mathcal L_b\sqrt b$. Where all local tests in (T3) pass in a suitable polylogarithmic neighborhood, the raw $z$ entries are bounded by $\mathcal L_b m^{1/20}$, far below the pinned threshold. The shift has sup norm $\mathcal L_b m^{1/4}$. Using the local approximation of $S^{-1}$ gives $|v|\le\mathcal L_b m^{1/4}+o(1)<m^{1/3}$ at the specified site. These statements hold uniformly for the chosen deterministic pattern of pins. In particular every mark implies a nearby true marginal failure, giving the union-mark estimate by (T2)–(T4) as for (T15). The conditional replicas used below each have this marginal **after averaging**. No probability bound is needed at specified values of the pins.

Conversely, in hybrids of two samples, away from the marks and the polylogarithmic read halos, the actual reconstructed $z$ is bounded by $\mathcal L_b m^{1/3}$ by (2) and its row bounds. This applies also to the fixed raw coordinates. Thus (T6) and the chart-domain conclusion used in the dirty-cell estimate hold away from these marks.

**Bounded factors.** In the clipping and telescoping proof of (T17) use the clipped pins in addition to clipped $v$ for the bounded expressions. All intermediate polynomial substitutions with $J$ replaced by $\nu\le J$ have the same $\mathcal L_b m^{1/3}$ range bounds for $z$. Successive differences are at most $\mathcal L_b m^{1/3}e^{-\nu/\mathcal L_b}$ at radius $(\nu+1)\mathcal L_b$. The Taylor estimates in $z$, including the row-pair cutoffs and regular-term estimates of §3 there, therefore give exactly the same small local sums. The only estimates involving substitution derivatives here are differences along these successive approximants with pins fixed. No derivatives in $X_F$ enter. The residual quadratic terms in §2 are kept globally on the sup bound for $v$ with the same small budget by the choice of $J$. The tails of long walks and large supports from the volume comparison use only bounded group entries or the corresponding uniform regular budgets, with the same finite read enlargement. The indicator budget (V11) follows with the same large-$b$ convention.

**Exceptional factors and gas.** The actual ratios to the bounded factors, including the pin effect (3) if separated out, are supported near the enlarged marks for the local terms. The very long bounded tails are retained on their full deterministic supports as in §1 of the volume comparison. Pinned tag values in a good region cause no extra factor since there the likelihood against the reference is one. In a bad region treat the fixed likelihood as part of the exceptional factor. No regularity is required there. The exact gas depends on the actual finer field. Its dirty owners are still covered by the union-mark enlargement by the preceding converse estimate. Hence the [same exceptional-ball and crossing bounds (V9)–(V12)](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/animals.md) hold. Include the reads of the fixed pins in the deterministic ball radii along with the $V$ reads. They have the same polynomial ranges. For grouping and component selection the exceptional lists are computed from the unchanged union of marks as in the volume proof.

## 4. Exchange

Draw two replicas independently conditional on $V|_{A[d]},X_{F\cap A[d]}$ in their true law. At fixed complete backgrounds $(V,X_F),(V',X'_F)$ the independent free conditional samples in their respective coordinates (2) now meet the hypotheses of the exact two-copy comparison. The principal coordinate sets agree. Start the graph at all sites needed to reconstruct $X_A$ by (2), including free frames and tags. There are at most $\mathcal L_b |A|$ starts within polylogarithmic distance of $A$. For $d$ exceeding $b^{80}$ these can be taken within $d/10$, and a component staying within distance $d/2$ accesses only agreeing pins and coarse data. The distribution is preserved by the success-piece exchange, with held data and both normalizing factors unchanged. In particular pinned $z$ coordinates are never moved by this map. On success the recovered $X_A$ is exchanged. The failure cost is bounded by (V12) at all starts. Equivalently use $C(1+d)^4|A| e^{-c d/b^{80}}$ for this union bound. For smaller $d$ the same bound follows by increasing $C$. Disintegration as in the transformed-seed proof gives (1). All distances used in the all-level argument absorb this polynomial prefactor in a smaller exponent.
