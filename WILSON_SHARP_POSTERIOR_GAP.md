# A deterministic leading gradient cost and an exponentially small posterior error

27 December 2026 · Proof for review · [Actual stack](WILSON_AVERAGED_STACK.md) · [Local relaxation](WILSON_LOCALIZED_RELAXATION.md) · [Small-mass lemma](WILSON_RARE_COUPLINGS.md) · [Response](WILSON_SHARP_POSTERIOR_RESPONSE.md)

## 1. Result

Start with the four-dimensional $SU(2)$ Wilson law at coefficient $b$ and $J\ge1$ normalized [isotropic scale-two observations](WILSON_PINNED_ENERGY.md#1-model-and-conclusion) using this same coefficient. Work in the simultaneous tree section. Use $N=2^J$, any rectangular periods divisible by $N$, and any deterministic split $F,I$ of the lower free links, retaining $D=(V,U_F)$. Expectations without a subscript will include the **true** data law. There is no smallness restriction on the realized data.

There is a polynomial $P=C N^a$ such that, for $b\ge P$, nonnegative weights $R_e$ independent of $f$ satisfy
$$
 \boxed{\begin{aligned}
 \operatorname{Var}_{\nu_D}f &\le
        \sum_{e\in I}\mathbb E_{\nu_D}
                  \left[\left(\frac{P}{b}+R_e(D,U)\right)|\nabla_e f|^2\right],\\
       \sup_{e\in I}\|R_e\|_{L^{1+1/P}(D,U)}&\le e^{-b/P}.
 \end{aligned}}                                                       \tag{1}
$$
The first line is conditional for almost every $D$ and all smooth functions of the remaining links. In particular,
$$
 \mathbb E\operatorname{Var}(f\mid D)
 \le\frac{P}{b}\sum_{e\in I}\mathbb E|\nabla_e f|^2+
         e^{-b/P}\sum_{e\in I}\|\ |\nabla_e f|\ \|_{2(P+1)}^2.        \tag{2}
$$
This improves [the direct weighted inequality](WILSON_WEIGHTED_POSTERIOR_GAP.md#1-result-for-the-directly-sampled-wilson-stack) by placing the higher moment solely in an exponentially small term. For $F$ empty the same conclusion applies to gauge-invariant original readings as explained [there](WILSON_WEIGHTED_POSTERIOR_GAP.md#3-original-links-and-a-useful-limitation).

There is also a packing of blocks of side at most $P$ with true parallel heat bath $K$ for which
$$
 \operatorname{Var}_{\nu_D} f\le
       C P\,\langle f,(1-K)f\rangle_{\nu_D}
           +\sum_{e\in I}\mathbb E_{\nu_D}[\widetilde R_e|\nabla_e f|^2],       \tag{3}
$$
where $\widetilde R_e$ obey the same moment bound. We use the packing of [the localized dynamics](WILSON_LOCALIZED_RELAXATION.md). Equation (3) concerns a block relaxation form. Neither equation gives a hard spectral gap on all realized posteriors.

## 2. Smoothing the variance

Use $n$ from [the localized dynamics](WILSON_LOCALIZED_RELAXATION.md#1-finite-propagation-and-coupling), between $b$ and $2b$. We first prove
$$
   \operatorname{Var}_{\nu_D}(K^n f)
       \le\sum_{e\in I}\mathbb E_{\nu_D}[T_e|\nabla_e f|^2],
          \qquad \|T_e\|_{1+1/P}\le e^{-b/P}.                        \tag{4}
$$
Start at $D$ with a pair of conditional samples and use [the component variance inequality (3)](WILSON_FIXED_RANGE_EXCHANGE.md#4-an-inequality-retaining-component-events) on $K^n f$. For a candidate set $C$ of $k$ tiles restrict to $E_C$, the event it forms a component. On that event the first copy $U$ and its exchange $U^C$ coincide off the cells $A_C$ within the forward read radius of $C$. The exchange preserves the event and the augmented joint law. Both restricted initial marginals are consequently dominated by the true law.

Couple the $n$-step outcomes $X,Y$ from $U,U^C$ by [the finite propagation coupling (2)](WILSON_LOCALIZED_RELAXATION.md#1-finite-propagation-and-coupling) with the deterministic set $A_C$. Restrict the resulting measure further to $X\ne Y$, and call this subprobability measure on $(D,X,Y)$ $\Gamma_C$. The two dominated marginals persist by stationarity. They agree off the list $G_C$ of links of $I$ in $A_C^{+sn}$. In particular
$$
          |A_C|\le P k,\qquad |G_C|\le P k(n+1)^4 .
$$
Taking the conditional squared difference of the initial expectations costs at most the expectation of the squared difference of the outputs by Jensen. Consequently
$$
       \operatorname{Var}_{\nu_D}(K^n f)
          \le \tfrac12\sum_C\int |f(X)-f(Y)|^2\,d(\Gamma_C)_D .       \tag{5}
$$
The restricted measures are disintegrated against the original data distribution.

For the total mass $m_C$ we have two simultaneous bounds
$$
 m_C\le\Pr(E_C),\qquad
 m_C\le P k(n+1)^4 e^{-b/P}.
$$
The second follows by adding the probability of nonclean data on $A_C$ and the coupling failure on clean data. It uses no independence between the event of the component and the data. Now [the small-mass comparison](WILSON_RARE_COUPLINGS.md#1-domination-suffices) gives for each $e\in G_C$ a weight of norm at most
$$
               (P/b)\,|G_C|\,m_C^{1/16}
       \le P(k+1)^2(n+1)^5 e^{-b/P}\Pr(E_C)^{1/32}.                  \tag{6}
$$
For each fixed $e$ there are at most $P(n+1)^4$ starting tiles and at most $(2+D_*)^{2k}$ possible connected sets per starting tile. Since $A_0>100(1+\log(2+D_*))$, [the size estimate](WILSON_FIXED_RANGE_EXCHANGE.md#3-component-probability) at exponent $1/32$ pays for all these counts in $k\ge2$. The singleton case only costs a polynomial. Minkowski in (5), absorbing the fixed powers of $n$ into the exponential by increasing $P$, gives (4). Importantly no exponent is lost as $n$ increases in the small-mass comparison.

## 3. Separating the slow part of the update

For $0<\lambda<1$ and $0\le z\le1$,
$$
                  1\le \frac{1-z}{1-e^{-\lambda}}
                                      +e^{2\lambda n}z^{2n}.
$$
Split at $z=e^{-\lambda}$. Integrate against the spectral measure of $K$ at $f-\nu_D f$ and take $\lambda=1/(16P_0)$ where $P_0\ge1$ is a polynomial valid in (4). As $n\le2b$, the weight multiplier $e^{2\lambda n}$ consumes at most a quarter of the exponent there. This proves (3). Using $n$ in place of the first coefficient, as in a direct telescoping sum of variances, would lose the desired scale.

For each translation $\sigma$, write $\mathcal T_\sigma$ for the selected blocks. Conditional independence and product variance give
$$
 \langle f,(1-K)f\rangle_{\nu_D}\le
       \mathbb E_\sigma\sum_{B\in\mathcal T_\sigma} E_B(f),\qquad
 E_B(f)=\mathbb E_{\nu_D}\operatorname{Var}(f\mid D,U_{I\setminus B}).
$$
Express $E_B$ by the independent conditional redraw on $B$. The good part is at most $(P/b)\sum_{e\in I\cap B}\mathbb E_{\nu_D}|\nabla_e f|^2$ by [the restricted block calculation (6)](WILSON_LOCALIZED_RELAXATION.md#3-restricted-block-estimates-for-the-true-posterior). The rest is half the integral against a subprobability on pairs agreeing outside $B$, with marginals dominated by the true law and mass at most $e^{-b/P}$. Apply the small-mass comparison with $|G|\le P$. Each link belongs to at most one block per translation. Thus summation and averaging, using Minkowski for the residual weights, give a leading term of the required order and another residual of norm at most $e^{-b/P'}$. Multiplication by the coefficient in (3) changes only the polynomials. This gives (1), and Hölder gives (2).

The estimates apply also when the gradients in (2) depend on the data, provided that the displayed norms exist. The residual is necessary to the present argument. For example, allowing tests whose higher norms cost $\exp(c b)$ relative to their ordinary energy would require an explicit comparison between $c$ and $1/P$. Also the constants depend polynomially on $2^J$. The proof does not justify $J$ proportional to $b$ or a bound on the remaining variance of the coarse conditional mean.
