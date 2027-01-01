# Recovering the whole thermal variance from a short interval of clocks

27 December 2026 (New York) · Proof for review · [Moving bridge](WILSON_BRIDGE_GRADIENT.md) · [Bounded multipliers](WILSON_LAG_BALANCE.md) · [Rectangular application](WILSON_SIX_SHAPES.md)

## 1. Thermal notation and statement

Fix the three spatial lengths and a common-coefficient rectangular extraction as in [the bulk comparison](WILSON_BULK_TRACE.md#1-normalization-and-main-estimate). Use the ordered mesh limits with their trace series. Put
$$
     Y(v)=\log\sum_i e^{-v E_i},\qquad p_v(i)=e^{-vE_i-Y(v)}
$$
with $E_0=0$. All times used below, down to $t/128$, are above the reference threshold. At time $v$ let $D(v)$ bound the mesh lower limit of the supremum of covariance on opposite pairs at lag a quarter period, as in [the cube proof](WILSON_MEAN_CUBE_ENTROPY.md#1-statement), now with the indicated spatial lengths held fixed. The test can impose simultaneous spatial symmetries. Mesh periods are multiples of 16, approaching the given times in physical units. No change of the coefficient between spatial and temporal comparisons is made.

Set
$$
           M=1+Y(t/8)-Y(2t),\qquad L=2048\sqrt M .
$$
Suppose $D(v)\le d\le10^{-12}$ on $|v/t-1|\le 1/(2L)$. Then
$$
        \boxed{\displaystyle t^2Y''(t)
                    =\operatorname{Var}_{p_t}(tE)
                    \le 10^{13}\,M d.}                              \tag{1}
$$
The hypothesis can be taken on just a dense subset of that time interval. The full variance, including energies arbitrarily far from the center, occurs on the left. The size on the right involves a **difference** of log traces. An additive constant from a uniform multiplicity has disappeared from this factor.

## 2. A family of clipped moments

For the entropy cost (4) in [the moving bridge argument](WILSON_BRIDGE_GRADIENT.md#2-the-two-reversals), only $\log z(s/4)-\log z(s)$ has to be bounded by $M$, in addition to $M\ge1$. The bound $B$ on $\log z(s/64)$ for the interpolation error can still be chosen separately as large as necessary, with the mesh limit at fixed geometry. No change is needed to the subsequent sign proof (1) in [the balanced spectral argument](WILSON_LAG_BALANCE.md#1-a-clipped-second-moment) or to the first inequality of (3) there. We do not use its absolute tail estimates here.

Write $X_i=tE_i$ and $a=v/t$. For $1/2\le a\le2$ with the covariance hypothesis, the choice of $M$ has strict slack by monotonicity. The bridge and balance arguments therefore give a center $m_a$ such that
$$
       \mathbb E_{p_{at}}\!\min\{1,(X-m_a)^2/L^2\}\le
                          \epsilon,\qquad \epsilon=189 d .         \tag{2}
$$
Indeed the scale for $vE$ was at most $1024\sqrt M$ and $a\ge1/2$. At each fixed geometry the centers stay in a bounded set along the mesh limit since the distributions of $vE$ are tight by the earlier clock, and $\epsilon$ is small. Take a subsequence realizing the lower limit, then a convergent subsequence of centers. The same compactness proves (2) at all times in the specified interval if it holds on a dense subset. The probabilities vary continuously in total variation by the trace series, and tightness is uniform in this interval. Only the centers and probabilities are passed to limits. There is no compactness assertion for the maximizing tests.

## 3. Reweighting on a short interval

Take $a,b$ in the interval and write $p=p_{at}$, $q=p_{bt}$. Thus $L|a-b|\le1$. We claim
$$
       \|\sqrt p-\sqrt q\|_2\le 26\sqrt\epsilon.                    \tag{3}
$$
First suppose $\|p-q\|_{\rm TV}\le1/4$. Each distribution assigns mass at least $1-16\epsilon$ to the interval of radius $L/4$ about its center. These two intervals intersect since $32\epsilon+1/4<1$. Hence $|m_a-m_b|\le L/2$. The set $G=\{|X-m_a|\le L\}$ has complement of mass at most $16\epsilon$ under both laws.

Let $v_i=e^{-(b-a)(X_i-m_a)/2}\sqrt{p_i}$ and $q_i^{1/2}=v_i/\|v\|_2$. On $G$ the mean-value theorem gives $|v_i-\sqrt{p_i}|\le |X_i-m_a|\sqrt{p_i}/L$. Consequently
$$
      \|v-\sqrt p\|_2
          \le\sqrt\epsilon +4\sqrt\epsilon (1+\|v\|_2).
$$
This implies $\|v\|_2\le2$, then $\|v-\sqrt p\|_2\le13\sqrt\epsilon$. The normalization costs at most another such distance by the reverse triangle inequality. This proves (3) in the stated case.

Now fix $a$ and move $b$ continuously from $a$ to its final position. The total variation is bounded by the distance between the square roots. Its first possible value $1/4$ contradicts (3) since $26\sqrt\epsilon<1/4$. Thus (3) holds throughout. It is essential to have the clipped bounds at intermediate times for this argument. A very rare group of levels can otherwise become dominant while evading a clipped test at the two endpoints.

## 4. The variance

Put $h=1/(2L)$. The affinity of the two endpoint probabilities in (3) is
$$
      \frac{e^{Y(t)}}{e^{[Y((1-h)t)+Y((1+h)t)]/2}}
                            \ge 1-338\epsilon .
$$
With $X,X'$ independent under $p_t$ the negative second power of this affinity is exactly
$$
          \mathbb E \cosh(h(X-X'))
                     \ge 1+h^2\operatorname{Var}_{p_t} X .
$$
Use $(1-u)^{-2}\le1+4u$ at $0\le u\le1/4$, and $4\cdot338\cdot189\cdot4\cdot2048^2<10^{13}$. This proves (1).

A useful consequence on a fixed time interval $[v_0,v_1]$ is obtained by imposing the covariance bound throughout $[v_0/2,2v_1]$. The same argument at every $t\in[v_0,v_1]$ yields
$$
   0\le Y''(t)\le\frac{10^{13}d}{t^2}
          \{1+Y(t/8)-Y(2t)\}.                                    \tag{4}
$$
One can always use the cruder factor $1+Y(v_0/8)$ in braces, independent of $v_1$. An arbitrary bulk term linear in the clock drops out of the left side. The right side uses the traces in Perron units.

This controls a time curvature with one fixed spatial box. The argument neither differentiates the spatial transfer eigenfunctions nor assumes an individual bound on the rate of change of spatial eigenvalues.
