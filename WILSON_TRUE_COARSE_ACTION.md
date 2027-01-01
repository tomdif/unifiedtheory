# An expansion of the actual coarse Wilson action in sampled derivative norms

27 December 2026 · Proof for review · [Comparison prices](WILSON_PROTECTED_STACK.md) · [Smooth coefficients](WILSON_PROTECTED_ACTION.md) · [Finite propagation](WILSON_LOCALIZED_RELAXATION.md)

## 1. Statement

Use the [normalized isotropic stack](WILSON_PINNED_ENERGY.md#1-model-and-conclusion) and any retained lower section links $F$. Write $D=(V,U_F)$, $I$ for the other lower free links and
$$
       \mathcal A_b(D)=-\log\int e^{-bS_W}\prod_h k_b\,dU_I,\qquad
                 \Delta_b=\mathcal A_b^\circ-\mathcal A_b .
$$
Thus $e^{-\mathcal A_b}$ normalized over $D$ gives the actual output and retained-link law $\rho_b$. With $F$ empty this is the full coarse action for $J$ steps. Use $N=2^J$, $M=|\Lambda|$ in final units and any periodic rectangles with fine periods divisible by $N$.

**Result.** For fixed $p\ge1$ and $1\le q<\infty$ there is a polynomial $P=C N^a$ independent of the periods and of $F$ such that for $b\ge P$,
$$
 \boxed{\begin{aligned}
         0\le \Delta_b &\le P b\,|\mathcal B(D)|,\qquad
         \log\mathbb E_{\rho_b} e^{\Delta_b/P}\le M e^{-b/P},\\
 \|\partial_{v_1}\cdots\partial_{v_p}\Delta_b\|_{L^q(\rho_b)}
          &\le e^{-(b+\operatorname{diam}(v_1,\ldots,v_p))/P}.
 \end{aligned}}                                                       \tag{1}
$$
Here $\mathcal B$ is the exceptional set in [the comparison construction](WILSON_PROTECTED_STACK.md#1-data-and-comparison) and derivatives have the conventions of [the smooth expansion](WILSON_PROTECTED_ACTION.md#1-result). In particular $\mathbb E\Delta_b\le M e^{-b/P'}$ with a possibly larger polynomial. Constants may depend on the requested orders. Derivatives in (1) are of the action difference **before** evaluating the norm. No data are discarded.

Consequently, for each fixed $m\ge0$,
$$
 \begin{aligned}
  \mathcal A_b&=c_b+bH_*^\circ+W^\circ+
                        \sum_{j=1}^m b^{-j}F_j^\circ+\mathcal R_m,\\
        \|\mathcal R_m\|_{L^q(\rho_b)}&\le M P b^{-m-1},\\
  \sup_{v_1}\sum_{v_2,\ldots,v_p}
        e^{\operatorname{diam}/P}
        \|\partial_{v_1}\cdots\partial_{v_p}\mathcal R_m\|_{L^q(\rho_b)}
         &\le P b^{-m-1} .                                           \tag{2}
 \end{aligned}
$$
Sum over links, taking unit directions or any fixed orthonormal frames. The coefficients on the right are the explicitly specified smooth extensions. In particular $W^\circ$ is the full order-one action with determinant and radial terms. On data with all tests strictly regular these coefficients are the exact fixed-period stationary coefficients. The specialization (2) follows from (1) by Minkowski on the site count for the undifferentiated term, [the smooth comparison result](WILSON_PROTECTED_ACTION.md), and shell summation in the $p-1$ indices.

## 2. Values and change of probability

[The integrand bound (4)](WILSON_PROTECTED_STACK.md#1-data-and-comparison) immediately implies the first pointwise inequality in (1). If $P_0$ bounds its coefficient and is valid for the count probability, then for $s\ge0$,
$$
 \mathbb E_{\rho_b} e^{s|\mathcal B|}
  =\mathbb E_{\rho_b}\prod_{x\in\Lambda}
            (1+(e^s-1)\mathbf1_{\{x\in\mathcal B\}})
       \le (1+(e^s-1)e^{-b/P_0})^M .
$$
Take $s=b/(2P_0)$ and enlarge $P$ to obtain the log moment. The $L^q$ bound follows also from the sum of the norms of the individual indicators.

For the normalized comparison marginal $\rho_b^\circ$ one has
$$
 0\le\log(Z_b/Z_b^\circ)
       =-\log\mathbb E_{\rho_b} e^{-\Delta_b}
       \le\mathbb E_{\rho_b}\Delta_b,\qquad
 \mathrm{KL}(\rho_b\mid\rho_b^\circ)+\mathrm{KL}(\rho_b^\circ\mid\rho_b)
       =\mathbb E_{\rho_b}\Delta_b-\mathbb E_{\rho_b^\circ}\Delta_b
       \le M e^{-b/P}
$$
after enlarging $P$, by nonnegativity of $\Delta_b$. Here $Z_b$ is the integral over the data of the unnormalized density and likewise for $Z_b^\circ$. These are **extensive** estimates and can become large if the number of sites is large. A comparison of values alone would not control the derivative in (1).

## 3. Differentiating at an arbitrary list of marks

Expand each action derivative by the log-integral cumulant formula in [the correlation proof](WILSON_CONDITIONAL_CLUSTERING.md#3-a-derivative-estimate-at-every-fixed-order). Derivatives of the local negative logs are summed over at most $P$ choices per mark, with magnitude bounded by $P b^k$ for a fixed $k$ at the orders in question. Each differentiated term has bounded radius, and a term differentiated on several links contains all those marks in its stencil. These observations hold also for retained-link derivatives, using the full smooth normalized likelihood. The total magnitude before accounting for any decay is bounded by $P b^{k'}$, for another fixed $k'$.

Let $A$ be the union of fixed-radius neighborhoods of the marked sites containing all the local terms and all the data tests they use. Its size is bounded in terms of $p$. For clean $A$ as in [the local relaxation proof](WILSON_LOCALIZED_RELAXATION.md#1-finite-propagation-and-coupling), the differentiated local terms of both systems agree exactly as functions of the free links. Indeed all their cutoffs are constant in a neighborhood of the current relevant data. The joint posterior laws on $A$ have TV difference at most $P |A|(n+1)^4 e^{-c n}$ by [the stationary comparison (4)](WILSON_LOCALIZED_RELAXATION.md#2-local-laws-and-a-local-score), with $b\le n\le2b$. In the cumulant formula each difference of products of moments is therefore bounded by this error times a fixed polynomial in $b,N$, by telescoping. Cleanliness fails with probability at most $P |A|(n+1)^4 e^{-b/P}$. On that event use just the global derivative bounds. Taking $L^q$ proves
$$
         \|\partial_{v_1}\cdots\partial_{v_p}\Delta_b\|_q
                                     \le e^{-b/P}.                  \tag{3}
$$
This argument uses only a union bound over the marked stencils and their finite dependence cones, regardless of the distances between marks.

## 4. Recovering diameter decay

For the comparison law the gap implies the required spatial bound up to the polynomial prefactor as in [the smooth proof §3](WILSON_PROTECTED_ACTION.md#3-derivatives-and-distances). For the true law use the [conditional separation estimate (3)](WILSON_AVERAGED_STACK.md#1-statement), or directly the fixed-range exchange at the same data. Indeed for a pair of groups on separated supports, exchanging the union of graph components meeting the first read list converts the two-copy product into the single-copy product except if a component joins the lists. The probability of such a connection is at most $P e^{-d/P}$ by [the tile estimate](WILSON_FIXED_RANGE_EXCHANGE.md#3-component-probability), for boundedly many stencils a distance $d$ apart. For this TV argument the enlarged read lists include the forward map radius. The event probability conditional on $D$ is at most one and has that mean, hence has $L^q$ norm at most $P e^{-d/P'}$.

Split the distinct sites of the marks into two groups at distance at least $\operatorname{diam}/(p-1)$ when the diameter is positive. Beyond fixed stencil sizes a local derivative cannot meet both groups. In each mixed cumulant compare with independent groups, where the cumulant is zero. The products of moments in the difference again telescope, now with the conditional TV bound. For bounded diameters use the global estimate. This shows
$$
        \|\partial_{v_1}\cdots\partial_{v_p}\Delta_b\|_q
                      \le P b^{k'}e^{-\operatorname{diam}/P}.
$$
Take the geometric mean with (3), enlarge $P$, and obtain (1).

The norm estimate is uniform over the location of the first mark **outside** the probability norm. Replacing that by the norm of the largest row in an unbounded volume is not justified. Likewise the probability in (2) is the true Wilson observation law, which can change substantially on conditioning or after a further change of action. No closure of the scale recursion at depths comparable to $b$ has yet been proved.
