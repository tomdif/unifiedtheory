# A slow test across overlapping Wilson boxes

28 December 2026 (New York) · Proof for review · [Variance comparison](WILSON_CONDITIONAL_BLOCK_COMPARISON.md) · [Necessary rate](WILSON_BARE_PROJECTION_OBSTRUCTION.md)

## 1. One mode for the entire window

Use the parameters of [the block comparison](WILSON_CONDITIONAL_BLOCK_COMPARISON.md#1-geometry-and-conclusion), including $B\le w-1$, and $F_i^-\subset U_i\subset F_i$ as in its §5. Put
$$
     d_0=n-1+c,\quad \rho=\frac c{d_0},\qquad
        J(n,c)=\sum_{j=0}^{n-1}
                 \int_{j/d_0}^{(j+c)/d_0}2\sin^2(\pi t)\,dt .
$$
Write $K=\sum_i D_{U_i}$. There are real readings $f$ with the following properties under the full law,
$$
 \boxed{\begin{aligned}
       &\|f\|_2^2\to1,\qquad \|f\|_4=O(1),\qquad \|P_{F^-} f\|_2=o(1),\\
       &\limsup\langle f,Kf\rangle\le
                    \rho^2(n\rho)J(n,c)^3\le 16\rho^2 .
 \end{aligned}}                                                       \tag{1}
$$
The $f$ can grow with $B$, and bounded truncations will be used in the [necessary-rate proof](WILSON_BARE_PROJECTION_OBSTRUCTION.md).

Choose a single unit color $v$, one link direction $k$ and the [lowest relative mode](WILSON_CONDITIONAL_MAXWELL_MODES.md) of $F$,
$$
      a_k(x)=v\,(m+1)^{-2}\prod_{j\ne k}\sqrt2\sin(\pi x_j/(m+1)),
                            \qquad a_\ell=0\quad(\ell\ne k).
$$
Take the [smooth reading](WILSON_CONDITIONAL_SLOW_READINGS.md) for this mode, using exterior-dependent frames, centering and cutoff. Its $L^2$ assertion follows there, and its fourth moment bound follows from [the uniform mode moments](WILSON_CONDITIONAL_PATH_BOUNDS.md#3-moments-of-mode-readings). The suprema of the reading and its gradient in $F$ are polynomially bounded.

## 2. Inner frames and the missing layer

Use the inner cube $I^-=\{2,\ldots,m\}^4$, outer cube $I=\{1,\ldots,m\}^4$ and their surrounding vertex sets $\Omega^-=\{1,\ldots,m+1\}^4\subset\Omega=\{0,\ldots,m+1\}^4$. The relative gauges of both have [exterior-only boundary choices](WILSON_COMPATIBLE_WILSON_FRAMES.md). Their relative rotation $R$ at the common upper corner $z=(m+1,\ldots,m+1)$, taking outer frames to inner frames, is known from the exterior of $F^-$. Take $f^-$ to be the corresponding lowest reading of the inner cube with color $\operatorname{Ad}_R v$. The conditional estimates used for $f$ apply uniformly to this choice of color.

With exception probability $O(B^{-\infty})$ both sections have cutoff one and all scaled logs in their representative frames have straight segment norm at most $C M$, where $M=B^{1/5000}$ and the exponent is $\beta=5/8$. This uses the free log bound on the sections and the exterior bound for tangential segments. A straight line is either entirely tangential or entirely free. The two representative gauges thus differ, at any vertex $x\in\Omega^-$, by a rotation $R_x$ satisfying
$$
                |R_x-R|\le C B^{-1} M (m+1)^\beta=o(1).              \tag{2}
$$

Here is a direct product estimate for (2). If all partial segment sums of the unscaled logs $A_e$ obey $|\sum A_e|\le H r^\beta$ on every interval of length $r$ with $H(m+1)^\beta=o(1)$, then
$$
        \left|\prod_e \exp A_e-1-\sum_e A_e\right|\le C H^2 r^{2\beta}.
$$
Use induction with a near-middle split into $r_1,r_2$. The sum of the two powers $r_i^{2\beta}$ is at most $q r^{2\beta}$ with fixed $q<1$. The linear increments of the two products from one have norms at most $2H r_i^\beta$ by the induction hypothesis for sufficiently small $H(m+1)^\beta$. The product of these increments is absorbed by the slack $(1-q)C H^2r^{2\beta}$, choosing $C$ large, also covering the one-link exponential remainder. Use $H=C_0 B^{-1}M$ in both gauges, and go from $z$ to $x$ using at most four straight segments. The endpoint transformation law for the product proves (2).

In the inner representative, on the high probability event, the outer gradient restricted to $F^-$ is
$$
       B\sqrt{\lambda_m}
          \left((\operatorname{Ad}_{R_x}a_e)_{e=xy\in F^-}+o(1)\right)
$$
in counting norm after extracting the displayed factor, by [the actual gradient estimate](WILSON_CONDITIONAL_SLOW_READINGS.md#2-variances-distributions-and-gradients). Only isometric transport of an already computed gradient is involved. The analogous inner gradient has $m-1$ in place of $m$ and the translated mode in color $\operatorname{Ad}_R v$. Their relative factors tend to one and the fixed-color lists on $F^-$ differ by $O(1/m)$ in counting norm after matching the colors. Indeed the two sine arguments in each transverse direction differ by $O(1/m)$, and the normalization ratio differs from one by $O(1/m)$. Using (2) and the polynomial bounds off the event gives
$$
           \|\nabla_{F^-}(f-f^-)\|_2=o(B/m).
$$
Both readings are smooth for changes in $F^-$ and invariant at $I^-$. The [conditional variance estimate](WILSON_CONDITIONAL_WILSON_VARIANCE.md) on this cube yields $V_{F^-}(f-f^-)=o(1)$. Since $V_{F^-}(f^-)\to1$, we get $V_{F^-}(f)\to1$ and hence the assertion about $P_{F^-} f$ in (1). This argument estimates conditional fluctuations without requiring that the two exterior-dependent conditional means agree in a prescribed frame.

## 3. Sum of update costs

Monotonicity gives $V_{U_i}(f)\le V_{F_i}(f)$. Apply the same conditional variance theorem at side $w$ to the smooth outer reading. It is invariant at all the sites in $I_i$. Its pointwise gradient estimate in the outer representative gives
$$
      V_{F_i}(f)\le
        (1+o(1))\,\frac{w^2}{3\pi^2 b}
                       b\lambda_m\sum_{e\in F_i}|a_e|^2+o(1).
$$
The polynomial sup norm is harmless for the arbitrarily high power error. There are only $n^4$ terms with $n$ fixed. In the sum of squared lists the coordinate in direction $k$ contributes $n(w+1)/(m+1)\to n\rho$. Each transverse coordinate contributes
$$
      \sum_{j=0}^{n-1}\sum_{x=jL+1}^{jL+w}
                     \frac{2}{m+1}\sin^2(\pi x/(m+1))\ \to\ J(n,c).
$$
Finally $w^2\lambda_m/(3\pi^2)\to\rho^2$. On the unit interval the limiting multiplicity is at most two almost everywhere even when $c=2$. Hence both $n\rho$ and $J(n,c)$ are at most two. This proves (1), including the endpoint without a pointwise claim on lattice multiplicities there.

