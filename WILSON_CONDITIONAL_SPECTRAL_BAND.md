# A band with negligible weight for bounded Wilson readings

27 December 2026 (New York) · Proof for review · [Conditional Bochner rate](WILSON_CONDITIONAL_BOCHNER_RATE.md) · [Guide](WILSON_CONDITIONAL_RATE_GUIDE.md)

## 1. Result on the conditional heat spectrum

Use the same ordinary four-dimensional $SU(2)$ law, $B=\sqrt b\to\infty$, periods greater than $400m$, free links $F$ touching the interior cube $I$ of side $m$. Assume
$$
                       B\le m\le B^{1+1/10000000},\qquad r=b/m^2 .
$$
Equivalently the argument below works along any sequence $B\le m=o(B^{1+1/8000000})$. Use the conditional heat $S_t=e^{-t\mathscr L_F}$ with exterior links held fixed, acting on the full probability space. Write $\Pi_E$ for the spectral projection of $\mathscr L_F$ on $E$ and $\mathbb E_F$ for conditional expectation given all exterior links. Take any real measurable reading $u$ invariant at $I$ and bounded by one. For every fixed $D>0$ and $0<\eta<3\pi^2$,
$$
  \boxed{\displaystyle
      \|\Pi_{[B^{-D},\,(3\pi^2-\eta)r]}u\|_2^2=O(B^{-\infty}).}       \tag{1}
$$
All $L^2$ norms here average over the actual exteriors. The estimate is uniform in the reading, including arbitrary measurable exterior dependence. The notation $O(B^{-\infty})$ means a bound by $C_a B^{-a}$ for every fixed $a>0$. The interval is empty if its lower endpoint exceeds its upper endpoint. Also with $T=r^{-1}(\log B)^2$,
$$
 \begin{aligned}
      \sup_{t\ge T}\mathbb E|\nabla_F S_t u|^2&=O(B^{-\infty}),\\
      \sup_{T\le s\le t\le T+B^D}\|S_t u-S_s u\|_2^2&=O(B^{-\infty}).
 \end{aligned}                                                       \tag{2}
$$

For each fixed torus and $b$, $\Pi_{\{0\}}u=\mathbb E_F u$ since every conditional density is positive and smooth on a connected compact product. The band estimate gives no bound on $\|\Pi_{(0,B^{-D})}u\|_2^2$. Thus (2) allows for a conditional heat evolution that is nearly stationary on every polynomial time interval after $T$ and still far from conditional equilibrium.

## 2. Heat gradients with no input moment hypothesis

Each conditional product carries the unit round link metrics. Its weighted Ricci tensor is bounded below by $-C b$ for $b\ge1$. Indeed the Hessian of the action has bounded entries and bounded row and column sums in orthonormal frames by finite plaquette range. The conditional heat acts fiberwise as a symmetric Markov semigroup. One can for example first act on continuous functions of all links by the conditional heat equation, whose coefficients depend smoothly on exterior parameters on this finite compact product, then extend by contraction and density in the full $L^2$. The conditional and full spectral calculations agree after integration by bounded functional calculus. Invariance at $I$ is preserved by the isometric action preserving each fiber density.

For $t\ge b^{-1}$, the [Bochner variance bound](WILSON_LANGEVIN_PROPAGATION.md#2-why-an-averaged-error-can-be-used-here) gives the pointwise estimate
$$
                         |\nabla_F S_t u|^2\le C' b .                 \tag{3}
$$
For example apply it on the last interval $1/(2b)$ with the earlier reading smooth in the free factors and bounded by one. This uses only the uniform lower curvature $-Cb$ there. Positive-time smoothing on each fiber holds for bounded measurable inputs by the heat kernel of its smooth elliptic operator. Norms in (3) sum over the free gradient with counting weights.

Let $e(t)=\mathbb E|\nabla_F S_t u|^2$. By spectral calculus for $t>0$,
$$
                  e'(t)=-2\mathbb E|\mathscr L_F S_t u|^2\le0 .
$$
For fixed $M>0$, whenever $e(t)\ge B^{-M}$ and $t\ge b^{-1}$, (3) gives the relative moment hypothesis of [the conditional Bochner estimate (1)](WILSON_CONDITIONAL_BOCHNER_RATE.md#1-result), with constants depending only on $M$ and the universal curvature bound. All needed derivative integrals are finite by the integrated Bochner identity on fibers, the Hessian bound and spectral smoothing. Because $B^{-1/4000000}=o(r)$, for sufficiently large $B$ the quotient is at least $\lambda=(3\pi^2-\eta/2)r$. Thus $e'\le-2\lambda e$ until the threshold is reached. Monotonicity thereafter proves
$$
            e(t)\le C b e^{-2\lambda(t-b^{-1})}+B^{-M},
                                \qquad t\ge b^{-1}.                \tag{4}
$$
The first line of (2) follows since $M$ is arbitrary. For $t\ge s>0$, spectral calculus gives $\|S_t u-S_s u\|_2^2\le(t-s)e(s)$ using $(1-e^{-x})^2\le x$. This proves the second line.

## 3. Excluding spectral mass

Put $\ell=(3\pi^2-\eta)r$. The spectral integral for $e(t)$ gives
$$
           \|\Pi_{[B^{-D},\,\ell]}u\|_2^2\le B^D e^{2\ell t} e(t).
$$
Fix a desired power $a$. At $t=L r^{-1}\log B$, the first term on the right using (4) is at most $C B^{D+2-\eta L}$ since $\lambda/b$ is bounded. Choose $L>(D+2+a)/\eta$. Now choose $M>D+2(3\pi^2-\eta)L+a$. The second term is then $O(B^{-a})$ as well. This order of choices only requires **fixed** moment exponents in the conditional estimate. This proves (1).

One useful equivalent consequence for the same band is that any real $L^2$-normalized, interior gauge-invariant vector $v$ in that spectral range must have $\|v\|_1=O(B^{-\infty})$. Take $u=\operatorname{sgn}v$ and pair with $v$. Conversely the uniform $L^1$ statement implies (1) by taking a normalized projection. Thus even vector tests depending on the exterior and selected to concentrate on an exceptional set of boundary data are covered at the level of this norm.

## 4. The residual question

For a bounded invariant reading, remove its conditional mean. Up to $O(B^{-\infty})$ in $L^2$, its value after time $T$ is precisely the projection of the initial reading onto $(0,B^{-D})$ for any fixed $D>1$. To see this, spectral values below $B^{-D'}$ with $D'$ arbitrarily large change by at most $T B^{-D'}$. Those from $B^{-D'}$ up to $(3\pi^2-\eta)r$ have negligible weight by (1), and the remaining multipliers are exponentially small in $(\log B)^2$. Use $D'\ge D$ and $B^{-D}<(3\pi^2-\eta)r$ eventually.

Consequently a polynomial conditional variance comparison for bounded invariant readings with errors smaller than any fixed inverse power would remove the residual if available at this size. In detail, it would suffice to have for some $d<\infty$, uniformly on smooth fiber readings $|v|\le1$ invariant at $I$,
$$
        \|v-\mathbb E_F v\|_2^2\le B^d\mathbb E|\nabla_F v|^2+
                                                       O(B^{-\infty}).
$$
Apply this to $S_T u$ and use (2). The coefficient $B^d$ could even depend on the desired power in the error. The argument through (4) alone supplies no such variance comparison. The spectrum here is in configuration diffusion time and the support length is a small power of the weak-coupling parameter. Additional work is required to control physical time correlations in the continuum limit.

