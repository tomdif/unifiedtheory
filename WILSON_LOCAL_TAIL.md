# Local time differences cannot retain weight in a limiting zero eigenspace

27 December 2026 (New York) · Conditional estimate for review · [Interior estimate](WILSON_INTERIOR_PRESSURE.md#4-a-prediction-bound-without-a-spacing-loss) · [Time-only estimate](WILSON_TIME_EXTERIOR.md) · [Dissipation test](WILSON_TAIL_DISSIPATION.md)

## 1. A projection bound

Let $L$ be a nonnegative self-adjoint operator on $L^2$ of a probability law with closed form $\mathcal E$, and $Q$ the projection on functions of a record. Suppose
$$
                     \|(1-Q)u\|^2\le A\,\mathcal E(u)
$$
on the form domain. For any $F$ and $\eta\ge0$,
$$
      \boxed{\qquad \|\mathbf1_{[0,\eta]}(L)F\|
             \le\|QF\|+\sqrt{A\eta}\|F\|.\qquad}                   \tag{1}
$$
Take the supremum of $|\langle u,F\rangle|$ over unit vectors in the indicated spectral subspace and split $u=Qu+(1-Q)u$. This estimate is useful when $A$ may be extremely large on each **fixed** region, with no bound independent of the region.

## 2. The original Wilson terms

Take the actual fine Wilson cubes at integer physical periods $P$ with integer $D_N$ ticks per physical unit. One can use a centered interval of consecutive integer physical clocks with its two end cuts fixed in the updates instead of a whole ring. The endpoints in that variant should tend to both infinities. For the ring use all intervals $I=[i,i+k]$ from integer physical cuts, $1\le k\le P/3$, cyclically. Use **one** conditional resampling of the whole open interval, keeping the two end spatial cuts. This includes the interior spatial links and all temporal links from the first cut through the step into the last. Write $P_I$ for conditional expectation given its complement and $D_I=1-P_I$. Resampling is defined on the original fine law. Put
$$
                     L=\sum_I 16^{-k(I)}D_I .                      \tag{2}
$$
This is a bounded operator at each finite $P$. Its form is the weighted sum of the single conditional variances. No measure on blocked links is needed here.

Use the [time exterior hypotheses](WILSON_TIME_EXTERIOR.md#1-an-estimate-without-a-history). Let $B=2^{-p}(1-\tau_\ell)^p F$ for any fixed $p\ge5$, $\ell>0$ an even integer, $|F|\le1$ in a fixed bounded physical region. For $I=[-R,R]$ with $R$ a large fixed integer, the complement is included in the time exterior $\mathcal T_{R-1}$, and $A=16^{2R}$ is available in (1) directly from this one summand. Therefore
$$
          \overline{\lim}\ \|\mathbf1_{[0,\eta]}(L) B\|^2
             \le C/R+2\eta\,16^{2R}.                              \tag{3}
$$
In particular for $0<\eta$ sufficiently small take $R=\lfloor\log(1/\eta)/(4\log16)\rfloor$ to get $O(1/\log(1/\eta))$. The limit as $\eta\downarrow0$ is zero even if the finite generators themselves have arbitrarily slow modes. In weak limits of these **dynamical** spectral measures there is no atom at zero. Indeed use an open interval about zero inside $(-\eta,\eta)$ in the relative topology of $[0,\infty)$ and apply the open-set bound for weak convergence.

This uses no conditional variance comparison between two block sizes. A fixed positive weight at every fixed size is the reason one can identify the part invisible to updates. For operators using only a fixed maximum size, an additional comparison may be necessary.

## 3. Local updates at a fixed physical mesh

Now assume the [full exterior hypotheses](WILSON_EXTERIOR_PREDICTION.md#1-a-bound-against-the-entire-fine-exterior), at fixed $h<N$. Let $Y=U_h$ and $B_*=\mathbb E[B\mid Y]$. Use either the positive weighted product Laplacian of [the diffusion calculation](WILSON_LANGEVIN_PROPAGATION.md) or the sum of the one-link heat-bath projections subtracted from identity, one term $1-P_e$ per output link $e$, all at rate one. Let $Q$ condition on the $Y$ links outside a physical cube of radius $R$. By [the weighted bound (4)](WILSON_INTERIOR_PRESSURE.md#4-a-prediction-bound-without-a-spacing-loss),
$$
                        \overline{\lim}\ \|Q B_*\|^2
                             \le C_h\log(2R)/R .
$$
This is an exact tower property followed by an exterior bound. There is no locality assumption on $B_*$.

For completeness one can take $A\le\exp(C_h R^4)$ in (1). Given the outside, the conditional density on the $n\le C_h R^4$ inside links is a mixture of products of the last output noises, between $e^{-a_h n}$ and $e^{a_h n}$ against probability Haar product. Bound variance first using the Haar mean, then use product tensorization. For the Laplacian use the one-sphere inequality with the unit-sphere constant $1/3$ and compare the integrated gradient back by the density lower bound. For the heat bath, the Haar contribution of coordinate $e$ is the infimum of $\int(f-g)^2$ over predictors $g$ not reading $e$ under that Haar product. Inserting the true conditional predictor as a competitor and using the density lower bound costs at most $e^{a_h n}$ times the true update term. Integrate over the outside. This gives the asserted comparison in both cases.

Taking $R$ a sufficiently small fixed multiple of $(\log(1/\eta))^{1/4}$ thus gives
$$
           \overline{\lim}\ \|\mathbf1_{[0,\eta]}(L) B_*\|^2
                   \le C_h\frac{\log\log(1/\eta)}
                                     {(\log(1/\eta))^{1/4}}         \tag{4}
$$
for all sufficiently small $\eta$. Also, if unit-ball tests $f$ have update energy tending to zero on **every fixed cube separately**, then $\mathbb E[fB_*]\to0$ in the ordered limits. Use the split in §1 at fixed $R$ with the sum of only the inside terms, and then increase $R$.

Neither (3) nor (4) excludes a continuous distribution of positive update rates approaching zero. The distinction between zero weight and a neighborhood free of positive rates matters for a physical mass estimate.

