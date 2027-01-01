# The exact rate problem for the limiting Gaussian updates

28 December 2026 (New York) · Proof for review · [Gaussian conditional updates](WILSON_BLOCK_HEAT_CHAOS.md) · [Wilson rate transfer](WILSON_SHARP_BLOCK_RATE.md)

## 1. A deterministic Hilbert space number

Use $n\ge2$, $1<c\le2$, $d=n-1+c$, $\rho=c/d$ and $Q_i=i/d+(0,\rho)^4$ for $i\in\{0,\ldots,n-1\}^4$. Take the [space of curls](WILSON_MAXWELL_BLOCK_PROJECTION.md#1-a-space-of-curls) $\mathcal E$ on the unit cube and write $C_i$ for the orthogonal projection onto the curls of $Q_i$ extended by zero. Define
$$
   \lambda(n,c)=\inf_{0\ne v\in\mathcal E}
                   \frac{\sum_i\|C_i v\|^2}{\|v\|^2},\qquad
        \mathcal A=\sum_i C_i .
$$
Thus one has an ordinary deterministic projection problem, without a measure on Wilson configurations. The following bounds will be used,
$$
   \boxed{\displaystyle
      \frac1{1+\frac23(\frac d{c-1})^2}\le\lambda(n,c)
                                \le\min\{1,G(n,c)\}.}                 \tag{1}
$$
Here $G$ is the [three-variable series](WILSON_BARE_BLOCK_RESOLVENT.md#1-a-three-variable-series).

Here is a direct lower bound. First take a finite sum $v$ of the normalized curls $\xi_a$. Write it as $v=d_{\rm ext}A$ using the corresponding sum of $\Phi_a/\sqrt{r_a}$ with the same coefficients, so that $\|A\|^2\le\|v\|^2/(3\pi^2)$. The derivative $d_{\rm ext}$ is the ordinary exterior derivative. Use [the product partition with one extra coordinate](WILSON_CONDITIONAL_BLOCK_COMPARISON.md#2-a-partition-for-the-link-sets) on the continuous unit cube. The transitions now run from $(j+1)/d$ to $(j+c)/d$, over length $h=(c-1)/d$. Write the regular coordinates as $p_i$ and the extra coordinate as $p_*$. Then $\sum_i p_i=1$ and the list including the extra coordinate has squared norm one, with summed squared gradients at most $4\pi^2/(2h^2)$ almost everywhere by the one-coordinate calculation there.

For each regular coordinate $v_i=d_{\rm ext}(p_i A)$ belongs to the range of $C_i$. Indeed the factors vanish at transverse inner faces of $Q_i$ and the original tangential components vanish at outer faces. Factorwise expansion in cosines along each component and sines transversely gives convergence of the curl as in [the extension proof](WILSON_MAXWELL_BLOCK_PROJECTION.md#1-a-space-of-curls). The $v_i$ sum to $v$. The squared norms obey
$
   \sum_i\|v_i\|^2\le
      \sum_{j\ \mathrm{including}\ *}\|p_j v+d_{\rm ext}p_j\wedge A\|^2
       \le \|v\|^2+\frac{2\pi^2}{h^2}\|A\|^2 .
$
The cross term vanishes by $\sum_j p_j d_{\rm ext}p_j=0$ and exterior multiplication has operator norm at most the length of the multiplier. Use $\|v\|^2=\sum_i\langle C_i v,v_i\rangle$ and Cauchy, then density.

For the upper bound use the lowest mode and [the projection identity](WILSON_MAXWELL_BLOCK_PROJECTION.md#2-returning-the-subcube-readings-to-the-outer-space) together with the series. Also choose a nonzero smooth curl with compact support strictly inside $(0,1/d)^4$. It belongs to the curl space of $Q_0$ and is orthogonal to all the others by support. Membership follows by the product expansion in the curl proof, or by choosing a smooth product potential of compact support. This test has quotient one.

## 2. Products cannot lower the Gaussian rate

Write $\mathcal P_i$ for the Gaussian expectation retaining the variables orthogonal to the range of $C_i$. The positive operator
$$
                   \mathcal K=\sum_i (1-\mathcal P_i)
$$
has infimum of the Rayleigh quotient on the orthogonal complement of the constants exactly $\lambda(n,c)$.

For completeness let $\mathscr G_r$ be the homogeneous Gaussian chaos of degree $r$, spanned and closed by normalized Hermite products of total degree $r$. By the [Hermite expansion argument](WILSON_CONDITIONAL_RATE_QUANTIZATION.md#2-limits-of-spectral-measures), these give an orthogonal decomposition. On $\mathscr G_r$ the operator $\mathcal P_i$ is the symmetric tensor power of $1-C_i$. To check this, the degree-$r$ coefficients of
$$
                  \exp(t W(v)-t^2\|v\|^2/2)
$$
identify $v^{\otimes r}$ with the corresponding Hermite expression after multiplication by $\sqrt{r!}$. Inner products are $\langle v,w\rangle^r$ by the normal exponential formula. These powers span densely by polarization and the product expansion. Conditioning replaces $v$ by $(1-C_i)v$ in the displayed exponential by independent normal integration. Comparing coefficients proves the claim.

For $r\ge1$ on the full tensor power,
$$
      1-(1-C_i)^{\otimes r}\succeq C_i\otimes 1^{\otimes(r-1)}
$$
by inclusion of the ranges of the complementary projections. Sum and use $\mathcal A\succeq\lambda(n,c)1$. Restrict the resulting form to the symmetric power to obtain the same lower bound there. Equality of the infima now follows by using $r=1$. This also proves that only constants have zero energy and that the best constant in $\|\mathcal K g\|^2\ge\gamma\langle g,\mathcal K g\rangle$ is $\lambda(n,c)$ by the spectral theorem.

