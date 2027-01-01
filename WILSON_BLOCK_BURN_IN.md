# Block updates from arbitrary fine configurations

27 December 2026 · Proof for review · [Pinned energy and notation](WILSON_PINNED_ENERGY.md) · [Uniform relaxation](WILSON_PINNED_RELAXATION.md)

## 1. Local heating bound

Use the full posterior (1) and hypotheses of [the pinned energy comparison](WILSON_PINNED_ENERGY.md). A site means a final cell with all its free group variables. Write $Y_B=\sum_{x\in B}Y_x$. For a set $B$ let $\partial B$ be the **outside** layer of sites at distance at most $R$ from $B$, where $R$ bounds the diameter of every interaction. All constants called $P$ may grow polynomially in $N=2^J$ but are independent of the physical periods. Set $b\ge P$ and $\delta(V)\le P^{-1}$.

Given *any* outside fine configuration $\eta$, the true conditional resampling of $B$ satisfies
$$
       \mathbb E_\eta \exp(bY_B/P)
                 \ \le\ \exp\{P|B|+P b Y_{\partial B}(\eta)\}.          \tag{1}
$$
Consequently
$$
       \mathbb E_\eta Y_B\le P |B|/b + P Y_{\partial B}(\eta).          \tag{2}
$$
These are claims for arbitrary finite $B$. They require no good behavior of the exterior. The given output $V$ still has the small-curvature condition.

To prove (1), replace the exterior beyond the layer by the stationary field. The conditional density is unchanged. Denote this completed configuration by $(u,\eta,*)$, with $u$ in $B$. In both integrals subtract the number $H(U_*,V)$, and keep only $\chi_b$ factors of pins whose mean uses a variable in $B$. Every such factor is at most one. It is bounded below by an absolute constant if $t\ge1/2$. Indeed
$$
 w(s)=\frac2\pi\int_0^2 e^{-sy}\sqrt{y(2-y)}\,dy
              \asymp (1+s)^{-3/2}.
$$
The upper bound follows by the gamma integral for $s\ge1$, and the lower by integration up to $1/(1+s)$. If $t<1/2$, its local input is at least an absolute distance from the stationary one in at least one link. This follows from the reference frames of the energy proof, the bounded path lengths and small curvature. Then the global lower bound $\chi_b(t)\ge C^{-1}(1+b)^{-3/2}$ gives, on the stencil $I_h$,
$$
 \chi_b(t)\ge C^{-1}\exp\!\left[-C b\sum_{e\in I_h}|u_e-U_{*,e}|^2\right],
$$
using the corresponding value of $\eta$ for any exterior link. The site multiplicities can be absorbed into $P$.

By the two sides of the energy comparison, the numerator is bounded above by the integral of $\exp(-bY_B/P)$ after decreasing the insertion exponent. The denominator is bounded below by the integral of $\exp[-P|B|-P b(Y_B+Y_{\partial B})]$. The Haar integral of $\exp(-s|U-U_*|^2)$ equals $w(2s)$. Thus the common powers $b^{-3/2}$ per group variable cancel, and the remaining factors cost at most $\exp(P|B|)$. This proves (1) and Jensen gives (2).

## 2. Stationary sub-Gaussian tails

Under the posterior itself, uniformly in the tori and $x$,
$$
                         \mathbb E e^{bY_x/P}\le e^P.                \tag{3}
$$
This is more than a bound on the expected total energy. It also works without translation invariance of $V$.

For $B_j$ the ball of radius $jR$ about $x$ put $S_j=bY_{B_j}$. Fix coefficients $a=P^{-1}$, $A=P$ in (1). With $Z_j=(aS_j-A(S_{j+1}-S_j)-A|B_j|)_+$ one has $\mathbb E e^{Z_j}\le2$. Deterministically
$$
     S_j\le \lambda S_{j+1}+\frac{A|B_j|+Z_j}{a+A},
                         \qquad\lambda=A/(a+A)<1 .
$$
Iterate. The last term tends to zero at each finite volume since the spins are compact. The sum of the size terms is polynomial since $|B_j|\le C(1+jR)^4$ and $(1-\lambda)^{-1}$ is polynomial. The coefficients of the $Z_j$ sum to $1/a$. Jensen with their normalized weights gives (3), with the same conclusion by truncating the sum first. In particular for each fixed $p$, $\|Y_x\|_p\le P_p/b$ with a polynomial $P_p$, by integrating the minimum of one and the exponential tail.

## 3. Common random translated blocks

Take a common block side $L$ sufficiently large compared with $R$ and the coefficient of the exterior in (2). We will also increase it to suit §4. Each requirement is a polynomial lower bound and $L$ can be chosen polynomial. In a coordinate of period $l\ge L+R$, take $\lfloor l/(L+R)\rfloor$ disjoint intervals of length $L$, spaced by gaps of at least $R$ including the periodic gap. For a shorter period use the whole circle. Take products, translate by a uniformly chosen lattice vector, and update every selected block simultaneously given the complement. The blocks are conditionally independent since their distances exceed $R$.

This defines a single reversible Markov operator $K$, a mean of orthogonal projections in the true posterior. Every site is updated with the same probability $p\ge 4^{-4}$ for $L\ge R$. The expected number of blocks whose outside layer contains a specified site is
$$
           \frac{\sum_B|\partial B|}{|\Lambda|}
                         \le C R p/L .                               \tag{4}
$$
This counts overlaps. It follows by translation and enlarging the intervals in the nonsaturated coordinates.

Start anywhere. For a site $z$ let $w_x=\exp(-d(x,z)/L)$. The ratio of weights in a block with its layer is bounded by an absolute constant. Also $\sum w_x\le C L^4$. Put $S=\sum w_x Y_x$. At one update (2) gives
$$
  \mathbb E[S_{\rm new}\mid U]\le
     (1-p+C P R p/L) S + C P p L^4/b .
$$
Indeed, bound each new block by its largest weight times (2), then move that weight to each exterior site at bounded cost and apply (4). Choose $L$ so the multiplier is at most $\theta=1-4^{-4}/2$. The initial value of $S$ is bounded by a polynomial for every starting configuration. Since $w_z=1$ this gives the **pointwise in space** estimate
$$
     \sup_{z,U_{\rm initial}}\mathbb E Y_z(U_t)
                                      \le P(\theta^t+1/b).           \tag{5}
$$
No uniform lower bound on the probability that the *whole torus* ever enters a single coordinate chart was used.

## 4. Coupling inside a fixed good chart

Call a site good when all its free left logs about the stationary field belong to the product of intervals $[-r,r]$ in each component, for an inverse-polynomial $r$ chosen sufficiently small. An outside layer is good when all its sites are good. Write
$$
 \mathcal D_A(U,U')=\sum_{x\in A}\sum_{e\text{ free in }x}|U_e-U'_e|^2 .
$$
If the two exterior layers are good, there is a coupling of the two conditional resamplings **restricted to all sites of the block being good** satisfying
$$
           \mathbb E\mathcal D_B(U,U')
                            \le P\,\mathcal D_{\partial B}(\eta,\eta'). \tag{6}
$$
The polynomial here is independent of the side $L$.

On the product box of good logs the negative log densities have Hessian at least $(b/P)I$. Indeed the leading part is covered by [the centered Hessian estimate](WILSON_PINNED_ENERGY.md#4-solving-for-the-center) with the remote exterior completed by the center. Haar contributes smooth log Jacobians. For $\log w(b\alpha r(t))$ the first two derivatives in the field are uniformly bounded on the good chart by the bounds $|w^{(j)}(s)|\le C_j(1+s)^{-3/2-j}$, obtained from the same integral as in §1. All means there have $t\ge1/2$. Increasing the lower bound on $b$ absorbs these terms. The mixed block-to-layer Hessian has operator norm at most $Pb$ by finite range and the row and column bounds. Thus the two interior gradients at a common argument differ by at most $Pb$ times the Euclidean distance of the two layer logs, by interpolating in the good layer box.

For completeness consider smooth strictly positive densities proportional to $e^{-F},e^{-G}$ on the same closed rectangular box. Let $T$ transport the first to the second by successive one-dimensional increasing conditional quantiles. These maps and their inverses are differentiable by strict positivity and the implicit derivative of a distribution function. Each $T_i$ fixes the two endpoints of interval $i$ irrespective of earlier coordinates. Let $X$ have the first density, $Y=T(X)$. Integrating by parts in coordinate $i$, first in $X$, then in $Y$, gives
$$
 \begin{aligned}
 \mathbb E\langle\nabla F(X)-\nabla G(Y), X-Y\rangle
 &=\mathbb E\sum_i (2-\partial_i T_i(X)-\partial_i(T^{-1})_i(Y))\\
 &\le0 .
 \end{aligned}
$$
The two diagonal entries are reciprocal and positive by triangularity. If $\nabla^2 F\ge hI$ it follows that
$$
           h(\mathbb E|X-Y|^2)^{1/2}
                      \le \sup_u|\nabla F(u)-\nabla G(u)|.
$$
Apply this with $h=b/P$, and use uniform chord and log comparison in the chart. This proves (6). Increase $L$ before running §3 so that the coefficient on the right of (6) times $C R/L$ in (4) is at most $1/2$ too.

## 5. An unrestricted comparison for the final matching step

For **any** pair of exterior layers the true block conditionals satisfy
$$
       \|\nu_B^\eta-\nu_B^{\eta'}\|_{\rm TV}
                  \le Pb\sum_{e\text{ in }\partial B}|\eta_e-\eta'_e|. \tag{7}
$$
The full normalized likelihood is smooth even at $M=0$. In fact it is the exponential of $b\alpha Q\cdot M/D(t)$ divided by its integral in $Q$. The exponent and the logarithm of that integral have first derivatives bounded by $Cb$ since $c>0$. Wilson prices are Lipschitz as well. Move exterior links along shortest geodesics and differentiate the normalized conditional density, subtracting its mean score. The resulting integrated absolute derivative proves (7) since only a polynomial number of terms meet any one link. This bound is used when the aggregate distance is already tiny. It is not by itself a contraction.

