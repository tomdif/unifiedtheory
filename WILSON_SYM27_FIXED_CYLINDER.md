# Uniform response for a fixed spatial cylinder

23 December 2026 · Research proof for review · [Cylinder recursion](WILSON_SYM27_CYLINDER.md) · [Derivative estimates](WILSON_SYM27_RESPONSE.md) · [Compact integration](WILSON_SYM27_COMPACT_REFERENCE.md)

## 1. What changes

Assume the analytic estimates of the linked calculations, including the marked reduction up to the switch in [§2 of the cylinder argument](WILSON_SYM27_CYLINDER.md#2-where-to-start-using-the-cylinder). In (1) there we can replace the restriction on side by
$$
                         m\ge m_0,\qquad T\ge m                      \tag{1}
$$
for **fixed** sufficiently large $m_0$, with the other large-parameter conditions unchanged. We retain the conclusion (2) there. In this statement the smallness in $m$ of the stored correction does not imply smallness of its integral over time. It is still included.

Only (5), (7) and (8) of the cylinder calculation require improvement. In their use for the log normalization in §5 there, the coupling-dependent norm below gives exactly the same estimates for values, first and second derivatives. At higher orders all that is needed in that section is the existence of the derivatives. The construction below replaces the cost $b_i^p$ per application of (7) by a constant. The reason it works is that a fourth derivative of an interaction appearing in a score is always paired with a **centered** observable in the only term with four derivatives on that score.

## 2. Norm and fixed-slot estimates

Write $t=b_i^{-1/2}$ and let $S>0$ be a sufficiently small fixed rate, $s=S/1000$. Use the same derivatives and periodic cylinder distances as in the cylinder calculation. Define $\mathfrak J_t$ by summing the following seminorms of one anchored real density $h$, taking suprema over the required regular domain.
 
* Keep the strong supremum through order two, including the value. Use $\exp(S\,\mathrm{diam}(0,e_1,\ldots,e_j))$ for the derivatives.
* For order three keep the weak summed bound with weight $\exp(s \max |e_l|)$.
* For order four keep both the **unweighted supremum** at arbitrary fixed slots and **$t$ times** the weak summed bound with the preceding weight.

The sums are absolute. In particular no factor $t$ is used for a fourth derivative of a specified translate with specified slots. This norm is finite whenever the previous $J$ is. Write $J_*=\mathfrak J_t(h)\le 1$. As before use the law with the full regular $f_i$ tilt, and add $\rho\sum_y h_y$ for $0\le\rho\le1$. Let $H=h_\xi(U(V,Y))$ at one input offset, $A=\langle H\rangle_\rho$. Calculations with scores first use finite active domains, subtracting unneeded constants in the potential. All bounds below are uniform in this choice except that the integration by parts for a varying argument uses exhaustion as in §4 of the response proof.

The compact real law retains its moment and mixing estimates. Its perturbation by $h$ has the same Hessian rows at rate $1.9S$ as before since it uses only the strong part of the norm. A score with up to three external slots has bounded fixed moments, using one specified slot to sum over all input bases. A fourth score has fixed moments bounded by $C(1+t^{-1}J_*)$, by the weighted sum through four. These assertions concern scores modulo deterministic constants, which may always be discarded in a covariance. For the observable $H$ itself every fixed-slot derivative through four is bounded by $C J_*$. In the fourth derivative the four pullback columns at fixed external slots have bounded absolute sums by the stationary estimates. They pair with the supremum on a **single** input translate. We do not pay $t^{-1}$ there.

In addition,
$$
 \|H-\langle H\rangle_\rho\|_{L^p}\le C_p t J_*,
         \qquad |\nabla_{Y_d}H|\le C t J_* e^{-c\,d(\pi d,0)} .       \tag{2}
$$
Here $\pi d$ is the cell of the differentiated link, and the exponent can be small. For the first bound subtract the value at zero, integrate along the segment in the compact balls and use the first-derivative sum and the fixed moments of individual $Y$ coordinates. This also proves the second bound by the coordinate formula. The gradient bound holds without any centering.

For $0\le j\le4$ we claim
$$
             \sup_{\boldsymbol e}|D^j_{\boldsymbol e} A|\le C J_*,
             \qquad
       \sup_{e,\boldsymbol e}\operatorname{Lip}_{e}D^4_{\boldsymbol e} A
                                                        \le C t^{-1}J_* . \tag{3}
$$
For the first use the normalized differentiation formula. The only term in which the fourth score appears is its covariance with $H$. Apply (2). This cancels the cost $t^{-1}$ of summing the bases of a fourth score. All remaining products have either a derivative of a single observable or the observable as an ordinary factor, and scores through order three. They satisfy the claimed bound by Hölder.

Here are details for the Lipschitz estimate, where counting only the uncentered powers of $t$ would give a loss. Variations of lower derivatives and of the measure in the fourth-order formula cost at most $C t^{-1}J_*$. After one extra derivative there is at most one fourth-order score, and every term has a factor from $H$ or one of its derivatives or expectations. For a derivative of the fourth score split off the smooth high action first. It has bounded fixed moments through order five. For all input fourth derivatives on which the argument must move, use [the physical-link change of variables](WILSON_SYM27_RESPONSE.md#4-a-one-derivative-smoothing-estimate), including the compact barrier. The vector field and its divergence have summable size $C/t$, and a fixed component of the logarithmic gradient of the compact density has all fixed moments. The barrier contribution obeys (2) of the compact calculation.

* On the differentiated observable the fourth derivative has a fixed-slot bound $J_*$ before the change of variables. All pullback rows, also differentiated once, are summable at fixed slots. The integration by parts costs at most $C t^{-1} J_*$.
* In a score it is enough to consider a fourth derivative of $h$ or $f_i$. In the variation of its argument the other factor can be kept as $H-\langle H\rangle_\rho$. Indeed the contribution of a varying score $Q$ to the derivative of $\operatorname{Cov}(H,Q)$ at fixed law and $H$ is the pairing with this centered factor. The absolute sum before integration by parts of the pulled-back fourth derivatives over input bases is at most $C(1+t^{-1}J_*)$. In (11) of the response proof the terms with a divergence or a logarithmic gradient still have the factor $O_{L^p}(tJ_*)$ by (2). When a $Y$ derivative falls on the centered factor the second estimate in (2) applies. A derivative of a coefficient preserves summability. This bounds the cost by
$$
             C t^{-1}(1+t^{-1}J_*)\,tJ_*\le C' t^{-1}J_* .
$$
  In changing a pulled-back coefficient only, the uncentered estimate would already suffice. Adding constants at $Y=0$ never requires their fifth derivatives since the original pairing cancels them exactly.

For continuous fourth derivatives the hybrid argument of the response calculation applies directly. In the argument only of the fourth derivative freeze the inactive links at the start of a short variation. On active links pass to the physical-link variables so the derivative of the weight includes the stated divergence and score terms. On this arc the **true** $H$ and its current mean are used for the centered multiplier, including when the score has a hybrid argument. Differentiating that multiplier or the mean costs $C J_*$ and is allowed against the fourth score of size $C(1+t^{-1}J_*)$. Thus the estimates are uniform on the arc. Exhaust active sets first at fixed $t$ and fixed arc length. The tails of the summations at four fixed external slots are summable for that $t$ by the input norm. This proves (3) without a derivative at order five of any input error.

## 3. Spatial localization of the output

Keep $q=1.8S$. The one-slot bound and the two-slot diameter estimate in (12)–(13) of the response calculation give
$$
            |D_e A|\le C J_*e^{-q|e|},\qquad
 |D_eD_l A|\le C J_*e^{-(2q/3)\,\mathrm{diam}(0,e,l)}.              \tag{4}
$$
To see that their constants still apply, the tilted pair score uses just the first two derivatives. The central difference in the auxiliary scalar tilt of the distinguished density uses third derivatives in the **scalar** and two external derivatives. These cost $C J_*^3$, by the same normalized formulas using two external slots. The tilt range of size $1/J_*$ remains allowed by the strong norm. For the distances from the anchor use the uniform third and fourth fixed-slot bounds in (3). As in the cylinder proof if $J_*=0$ all assertions for $A$ are immediate.

Move a farthest external slot to the first derivative position in a coordinate stencil (retaining any lower commutators), set $R=\max |e_l|$, and use the first estimate of (4). Two further derivatives cost $C J_* e^{-qR/3}$ by a difference of mesh $c e^{-qR/3}$ and the fourth fixed-slot bound. Three further derivatives cost $C t^{-1} J_* e^{-qR/4}$ by a stencil exact on cubics of mesh $c e^{-qR/4}$ and (3). The first error estimate uses the Taylor remainder through degree two of the first derivative. The second uses its Lipschitz third derivative. With polynomial ball growth these sum at weight $s$. The unweighted fourth supremum remains bounded by the first estimate in (3). Since $t'=b_{i+1}^{-1/2}\le2t$, we get
$$
                         \mathfrak J_{t'}(A)\le C J_* .             \tag{5}
$$
This estimate has a uniform constant even when $t$ is arbitrarily small. There is no claim of contraction.

## 4. Source and iteration

For the forcing $r_i^{\rm sp}$ in (4) of the cylinder proof, use the **original** norms of $f_i$ and the compact high action with no $h_i$. In the comparison of the two anchored negative log integrals both systems have a fourth fixed-slot Lipschitz bound independent of $b_i$. The Gaussian interpolation and remainder terms have bounded fifth derivatives at fixed slots. The term with the $f_i$ tilt costs at most $C t^{-1} J(f_i)$, bounded by the running estimate at sufficiently high fixed order. The exponentially localized bounds through order four are uniform for the same reason. The constant $-\log h_{b_i}$ cancels between the two systems. Thus the finite-copy and stencil proof of (5) of the cylinder calculation applies with power $p=0$. We obtain
$$
                 \mathfrak J_{t'}(r_i^{\rm sp})\le C e^{-a_1 m_{i+1}}.
$$
Here the $J$ norm for $f_i$ is the original combined strong and weak norm. Its smallness is provided by the grouped argument, not by the new norm. The choice of $S$ in the cylinder calculation can be decreased by a fixed factor for the source comparisons.

By (5) and (6) of the cylinder calculation,
$$
                J_{i+1}\le C(e^{-a_1 m_{i+1}}+J_i),
                \qquad J_i=\mathfrak J_{b_i^{-1/2}}(h_i).
$$
Start from zero at the switch. Since $m_i=2m_{i+1}$, choose $a_2<a_1/2$ and then $m_0$ so large that
$C(e^{-(a_1-a_2)m_0}+e^{-a_2 m_0})\le1$.
Induction gives $J_i\le e^{-a_2 m_i}$ at every remaining step. This is sufficient for the clamp, normalizing error and iteration arguments in §§5–6 there. They use the strong estimates through order two, which have not changed. This proves the stated extension, under the assumptions of §1. The estimates also apply if the last side exceeds the switching threshold and $h_k$ is zero throughout.

