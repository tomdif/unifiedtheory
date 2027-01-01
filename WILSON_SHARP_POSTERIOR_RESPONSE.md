# A local response estimate with the same leading gradient norm

27 December 2026 · Proof for review · [All-moment bound](WILSON_PINNED_WEIGHT_COROLLARIES.md) · [Variance result](WILSON_SHARP_POSTERIOR_GAP.md) · [Block dynamics](WILSON_LOCALIZED_RELAXATION.md)

## 1. Result

In the [actual Wilson stack](WILSON_SHARP_POSTERIOR_GAP.md#1-result) write $D=(V,U_F)$, $I$ for the unretained section links, $H(D)=\mathbb E[f(U)\mid D]$ for a smooth reading with no explicit dependence on $V$. For $b\ge P$, with $P=C(2^J)^a$ independent of $b$, the periods and $F$, there exist nonnegative residual weights, independent of $f$, such that for almost every $D$ and every output link $v$,
$$
 \boxed{\begin{aligned}
 |\nabla_v H|^2
   &\le \sum_{e\in I}\mathbb E_{\nu_D}
       \left[\left(P e^{-d(v,e)/P}+R_{ve}\right)|\nabla_e f|^2\right],\\
      \|R_{ve}\|_{L^{1+1/P}(D,U)}&\le e^{-(b+d(v,e))/P}.
 \end{aligned}}                                                       \tag{1}
$$
In particular, for a possibly larger polynomial,
$$
 \sum_v\mathbb E|\nabla_v H|^2
 \le P\sum_{e\in I}\mathbb E|\nabla_e f|^2+
                e^{-b/P}\sum_{e\in I}\|\ |\nabla_e f|\ \|_{2(P+1)}^2. \tag{2}
$$
Here the ordinary $L^2$ gradient norm occurs on both sides of the leading inequality. The small residual permits use on arbitrary smooth functions without postulating bounds uniform in the output. When $F$ is empty, (2) holds also in the original coordinates for an arbitrary smooth reading of the lower fields, by first averaging omitted rotations as in [§4 of the all-moment bound](WILSON_PINNED_WEIGHT_COROLLARIES.md#4-what-transfers).

## 2. A small local covariance

We first record a consequence of [the small-mass comparison](WILSON_RARE_COUPLINGS.md). Use $n\in[b,2b]$ and speed $s\le P$ from [the localized dynamics](WILSON_LOCALIZED_RELAXATION.md#1-finite-propagation-and-coupling). Suppose $g=g(D,U)$ is supported, for given $D$, within distance $P(n+1)$ of $v$. Suppose $|g|\le h(D)\le P b$ and $\mathbb E h^2\le e^{-b/P}$. Then
$$
        |\operatorname{Cov}_{\nu_D}(f,g)|^2
           \le\sum_{e\in I}\mathbb E_{\nu_D}[Q_{ve}|\nabla_e f|^2],
         \qquad \|Q_{ve}\|_{1+1/P'}\le e^{-(b+d(v,e))/P'}.            \tag{3}
$$
To prove it use the independent pair and fixed-range graph from [the exchange construction](WILSON_FIXED_RANGE_EXCHANGE.md). Select all components touching the deterministic tile list needed to read $g$ in the transformed variables. Its size is at most $P(n+1)^4$. If $\mathscr A$ is their union, then
$$
       \operatorname{Cov}_{\nu_D}(f,g)
                   =\mathbb E[g(U)(f(U)-f(U^{\mathscr A}))\mid D]
$$
by exchanging that union. Apply Jensen and $|g|\le h(D)$, then telescope over the selected components, costing at most the list size by Cauchy. Undo the preceding whole-component swaps. For each candidate $C$ of $k$ tiles meeting the list we are left with the squared difference on $U,U^C$ weighted by $h(D)^2\mathbf1_{E_C}$.

Divide this multiplier by $(P b)^2$. Both marginals are then dominated by the true law, by exchange invariance. The changes are on a deterministic list of at most $P k$ links for this $C$. The mass is at most $\min(e^{-b/P},\Pr(E_C))$. The small-mass comparison pays for the term with a weight of norm at most
$$
                   (P/b)\,k\,e^{-b/P'}\Pr(E_C)^{1/32}
$$
before restoring $(P b)^2$ and the list-size factor. Count from the selected list, with at most $(2+D_*)^{2k}$ choices per initial tile. As in [the variance proof §2](WILSON_SHARP_POSTERIOR_GAP.md#2-smoothing-the-variance), the exponent $1/32$ pays for this count with exponential decay in $k$ left over. For each contributing link $d(v,e)\le P(n+1+k)$, including $k=1$. Use part of the exponential in $b$ and part of that in $k$ to give the stated spatial decay, and absorb all fixed polynomial factors by increasing $P'$. This proves (3).

## 3. Resolving the score over update times

Work with a scalar tangent component $S_v$ of the last score. Let $A_v$ be its fixed stencil. Set $B_v=1$ for data on which $A_v$ is clean for $n$ steps and zero otherwise. At fixed data the corresponding derivative of $H$ is
$$
 \begin{split}
 \operatorname{Cov}_{\nu_D}(f,S_v)
   &=\operatorname{Cov}_{\nu_D}(f,g)
       + B_v\sum_{i=0}^{n-1}\langle f,(1-K)K^i S_v\rangle_{\nu_D},\\
 g&=(1-B_v)S_v+B_v(K^n S_v-c_D).
 \end{split}                                                         \tag{4}
$$
Take $c_D$ to be $K^n S_v$ evaluated on one fixed initial array. This identity uses the exact score formula, then an algebraic telescoping at the realized data. There is no differentiation of the clean test or of a kernel.

By [the local estimates (1),(3)](WILSON_LOCALIZED_RELAXATION.md#2-local-laws-and-a-local-score), $g$ satisfies the hypotheses of (3). Indeed its magnitude on the clean event is at most $P b(n+1)^4 e^{-cn}$ for absolute $c>0$, and otherwise at most $Cb$. Its support is in the required ball and the probability of the latter alternative is at most $e^{-b/P}$. This bounds the first term in (4).

On clean data put $g_i=K^i S_v$. For a fixed packing translation condition on the exterior of all selected blocks. Their interiors are independent, and $g_i$ only reads, besides that exterior, the blocks that meet $A_v^{+si}$. Denote this sublist by $\mathcal T_\sigma(i,v)$. In the conditional covariance integrate out the other interiors from $f$. Product variance on the sublist and Jensen for the integrations just made give
$$
 |\langle f,(1-K)g_i\rangle_{\nu_D}|
 \le
 \left(\mathbb E_\sigma\sum_{B\in\mathcal T_\sigma(i,v)}E_B(f)\right)^{1/2}
        \operatorname{Var}_{\nu_D}(g_i)^{1/2},
$$
where $E_B(f)$ is the expected conditional variance given all variables off that block. This follows by Cauchy over the exterior and translations, since the expected conditional variance of $g_i$ is at most its variance. By [the interpolated local estimate (5)](WILSON_LOCALIZED_RELAXATION.md#2-local-laws-and-a-local-score), the second factor is at most $(P b)^{1/2}e^{-c'i/2}$. Hence by Cauchy with summable weights, the square of the second term in (4) is bounded on all data by
$$
       P b \sum_{i=0}^{n-1} e^{-c'i/2}
            \mathbb E_\sigma\sum_{B\in\mathcal T_\sigma(i,v)}E_B(f).  \tag{5}
$$

By [the good block inequality](WILSON_LOCALIZED_RELAXATION.md#3-restricted-block-estimates-for-the-true-posterior) and the small-mass comparison on the complementary redraw event, each $E_B$ is bounded by a sum over links of $B$ with leading coefficient $P/b$ and residual weights of norm at most $e^{-b/P}$ in $L^{1+1/P}$. A link contributes at most once per translation at time $i$, and only if $d(v,e)\le P(i+1)$. Sum (5), using Minkowski for the residual, and absorb the extra $P b$ in the residual using its exponential factor. This yields (1) after including (3), the squared triangle inequality and the three tangent components. Hölder and a four-dimensional shell sum imply (2).

The polynomial factor in (2) has no contraction guarantee. Equations (1)–(2) are estimates on the early part of the trajectory. The accumulated effect on gradients under a number of steps proportional to $b$ and the infrared spectrum remain open.
