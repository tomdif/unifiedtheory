# Local expansions with all integrated links present

27 December 2026 · Proof for review · [Pinned comparison](WILSON_PINNED_ENERGY.md) · [Posterior tails](WILSON_BLOCK_BURN_IN.md) · [Action derivatives](WILSON_COARSE_DERIVATIVES.md) · [Earlier real Laplace method](WILSON_SYM27_REAL_LAPLACE.md)

## 1. An estimate on marked expectations

Use the exact normalized stack, $N=2^J$, prescribed $V$, $\delta(V)\le P^{-1}$ and $b\ge P$ as in the [energy proof](WILSON_PINNED_ENERGY.md). Below, a polynomial $P$ in $N$ can also depend on all fixed expansion orders, moment orders and numbers of marks. It never depends on the four periods. In particular only a fixed number of factors $P$ may be multiplied when the integration depth grows. Work on the simultaneous tree section. Let $U_*$ be the stationary field, $H$ the classical action, $K$ its Hessian in free left log coordinates at $U_*$ and $G=K^{-1}$. Set $\epsilon=b^{-1/2}$.

A marked observable here is a product of a fixed number of functions on individual bounded stencils at arbitrary positions and levels. Allow polynomially many terms with polynomial absolute coefficient sum as well. Each factor is globally bounded by a polynomial, and has uniformly polynomially bounded derivatives to the required fixed orders near the center. The neighborhood can be an inverse-polynomial product chart in its stencil. One may use finite inverse-$b$ expansions of such functions with uniformly bounded Taylor remainders in that neighborhood. For simplicity first suppose the observable $O$ is independent of $b$.

**Claim.** For each fixed $m\ge0$,
$$
    \mathbb E_\nu O=\sum_{l=0}^m b^{-l} E_l(O)
                                       +O(P b^{-m-1}).               \tag{1}
$$
The coefficients are the finite-volume formal stationary expectations with the normalized pins and Haar factors. They are bounded by a polynomial, **independently of the positions of the marks**. The error has no cell-count multiplier. In particular this expansion is under the true posterior on the full group. There is no restriction that *all* integrated links are inside one chart with high probability.

## 2. Scaled variables and local integration by parts

Take free logs $X_e$ at $U_{*,e}$ on a fixed small chart and extend them smoothly with a cutoff to the entire group, bounded by a constant times chord distance from the center. Set $Y=X/\epsilon$ in this note, where components $i$ run over free real coordinates. The [site tail bound](WILSON_BLOCK_BURN_IN.md#2-stationary-sub-gaussian-tails) implies
$$
    \sup_i\|Y_i\|_{L^q(\nu)}\le P_q\qquad(q<\infty\text{ fixed}).
$$
The event that any link in a prescribed polynomial list leaves a specified inverse-polynomial neighborhood has probability at most $P\exp(P-b/P)$ after enlargement of $P$. Thus after any prescribed polynomial factors in $b,N$ it is below $P_m b^{-m}$ for every fixed $m$, choosing the initial polynomial lower bound on $b$ sufficiently large. These assertions follow by a union bound over the **list**.

For each coordinate $j$ use a vector field supported in the chart of its link, equal to $\epsilon\partial_{X_j}$ on a smaller chart. In the region where all coordinates in its incident stencils are small, the effective potential including Haar is, up to constants,
$$
  \Psi_b(Y)=b H(\exp(\epsilon Y)U_*,V)+R_b(\epsilon Y),\qquad
  R_b(X)=\sum_h\log\frac{w(b\alpha r(t_h))}{w(b\alpha)}
         -\sum_e 2\log\frac{\sin |X_e|}{|X_e|}.
$$
Only summands meeting the differentiated coordinate are asserted in that chart. The derivative of the first term has no $\epsilon^{-1}$ part, since the gradient of the summed $H$ vanishes. Write locally
$$
       \partial_{Y_j}\Psi_b=(KY)_j+
                 \sum_{a=1}^s\epsilon^a W_{a,j}(Y)+\mathrm{error}.     \tag{2}
$$
Here $W_{a,j}$ are polynomials of degree at most $a+1$, of parity $a+1$, supported on the incident stencils with polynomial coefficient sums. For the classical part use the $(a+2)$-nd Taylor tensor of $H$, differentiated once. For $R_b$ use its expansion in $b^{-1}$ and the Taylor series in $X$, also differentiated once. At power zero in $b^{-1}$ the normalization contribution to $R_b$ is $-\tfrac32\sum\log r(t_h)$.

To justify the expansion of $w$, use its real integral in [the local bound](WILSON_BLOCK_BURN_IN.md#1-local-heating-bound). Expand $\sqrt{2-y}$ to any fixed order for $0\le y\le1$ and integrate against $e^{-s y}\sqrt y$. Replacing the upper limits of the polynomial terms by infinity and discarding $y>1$ costs exponentially little. Each fixed derivative in $s$ introduces a power of $-y$, giving the differentiated expansion. On the small stencil $r(t_h)$ is bounded below. After factoring out the positive leading multiple of $s^{-3/2}$, ordinary differentiation and Taylor division justify the log and its needed derivatives. The Taylor integral remainders in (2) have $L^q$ bounds $P_{s,q}\epsilon^{s+1}$ on the local small event by the moment estimates. The number of terms is polynomial at each fixed order by the bounded incidence and local derivatives.

Integrate the vector field by parts against the full probability density on the compact product. On the small chart the Jacobian derivative is exactly the Haar term in (2). Outside, the true log-density derivative has size at most $P b$ using the integral-normalized form of the pin, and all cutoff terms have polynomial bounds. In particular no separate derivative of $t=|M|$ at $M=0$ is needed. The local tail estimate disposes of these errors, also multiplied by any fixed-degree monomial $D$ in the scaled coordinates at arbitrary sites. On the chart of $j$, the vector field acts on that monomial as the usual $\partial_j$ in the $Y$ variables. Multiplying the resulting identities by $G_{ij}$ and summing in $j$ yields
$$
 \mathbb E_\nu[Y_i D]
    =\sum_j G_{ij}\left(\mathbb E_\nu\partial_jD-
         \sum_{a=1}^s\epsilon^a\mathbb E_\nu[D W_{a,j}]\right)
        +O(P\epsilon^{s+1}).                                          \tag{3}
$$
The sum of absolute inverse entries in a row is polynomial by [the inverse estimate](WILSON_PINNED_ENERGY.md#4-solving-for-the-center). This permits using a *different* small event for each $j$. The resulting identity also holds for monomials of the globally cut coordinates, since the local replacement of differentiated coordinates took place only on a good stencil.

## 3. Recursion and identification of coefficients

Solve (3) to a fixed power $s$ for a monomial of degree $d$. On the first term the degree falls by two. On a term with $a\ge1$ the available order falls by $a$ and the degree rises by at most $a$. More explicitly, the integer $2s+d$ strictly decreases in either recursion. The expectation of 1 is exactly one. At a terminal truncation the fixed moment bounds control the error. Thus for fixed $s,d$ only a bounded number of recursive layers and polynomial **sums** of absolute weights occur. This proves a uniform expansion through $\epsilon^s$ with error $P\epsilon^{s+1}$.

The normalized formal Gaussian expectation with covariance $G$ and Taylor interactions from $\Psi_b-\langle Y,KY\rangle/2$ satisfies exactly this recursion coefficient by coefficient. This follows by differentiating the polynomial numerator against the Gaussian, before dividing by its formal normalizing series. Hence the coefficients agree by the decreasing-index argument. Equivalently one may identify them at each finite volume by ordinary Laplace expansion about the unique nondegenerate minimum. Odd total parity vanishes in the formal Gaussian. Taylor expanding $O$ through order $2m+1$, using the moment and local tail estimates for its remainder, proves (1). The $b$-dependent version follows by first expanding the finitely many marked factors on their own stencils.

There is no assumption of a uniform convergent series. Both the required polynomial lower bound on $b$ and the constants in (1) may grow with the requested order. The next use is to obtain estimates for the derivatives of a logarithm without introducing an extensive error for each derivative.

