# Sharp negative correlation for a pair of strongly pinned Wilson links

28 December 2026 · Analytic proof for review · [Use on a large torus](WILSON_CRITICAL_LINK_COLOR.md) · [Checks](scripts/wilson_critical_wilson_checks.py)

## 1. A uniform two-spin estimate

On $S^3\times S^3$ use density proportional to
$$
             \exp\{\beta(A\cdot U+B\cdot V+U\cdot V)\}
$$
relative to independent Haar measures. Let $\beta\to\infty$ and $\inf_{e\in S^3}(|A-5e|+|B-5e|)\to0$. Conditional on $V$, write $m_U=(A+V)/|A+V|$ and define
$$
  \xi_U=\operatorname{Im}(U m_U^{-1})/\sigma_U,\qquad
  \sigma_U^2=\mathbb E[|\operatorname{Im}(U m_U^{-1})|^2\mid V]/3 .
$$
Use the exchanged definitions for $\xi_V$. Each triple is conditionally centered with identity covariance. With $a=h-\mathbb E[h\mid V]$ and $b=h-\mathbb E[h\mid U]$ for any real square-integrable joint reading, define
$$
 L=\|a\|^2+\|b\|^2,\qquad
 T=\inf_{c\in\mathbb R^3}
          (\|a-c\cdot\xi_U\|^2+\|b-c\cdot\xi_V\|^2).
$$
We obtain uniformly in $h$
$$
 \boxed{\displaystyle
        \langle a,b\rangle+\tfrac1{12}L
                           \ge \tfrac1{32}T-o(1)L .}                 \tag{1}
$$
The factor $1/12$ is sharp in the limit. The *same* vector $c$ is required on the two links in their aligned frames. The statement allows $h$ to vary without bounds on derivatives or pointwise size.

## 2. Convergence of the conditional expectation operator

Choose a maximizer $u,v$ of the exponent divided by $\beta$. Along any converging subsequence of the common pole it tends to $(e,e)$ since each of the three scalar products in the limiting objective is then individually maximized. For large $\beta$ we have
$$
      A+v=\lambda u,\quad B+u=\tau v,\qquad \lambda,\tau\to6.
$$
Set $x=\sqrt\beta(U-u)$ and $y=\sqrt\beta(V-v)$ in $\mathbb R^4$. Subtracting the maximum from the exponent gives exactly
$$
                   -\lambda |x|^2/2-\tau |y|^2/2+x\cdot y .         \tag{2}
$$
Let $\pi,\rho$ be the normalized single-spin laws using the first two terms separately. Define $m(x)=\int e^{x\cdot y}d\rho(y)$ and $n(y)=\int e^{x\cdot y}d\pi(x)$. Identifying marginal $L^2$ spaces isometrically with the reference spaces by square roots of densities, the conditional expectation from $V$ to $U$ has kernel
$$
                        K(x,y)=e^{x\cdot y}/\sqrt{m(x)n(y)} .
$$
Indeed the marginal densities relative to $\pi,\rho$ are $m/Z,n/Z$ with the same normalization $Z$.

Here are details for comparing the variable spaces. Realize each reference on a fixed copy of $(0,1)\times S^2$ with uniform factors. For $x$ use the quantile of $l=|x|$ with density proportional to
$$
                 l^2(1-l^2/(4\beta))_+^{1/2} e^{-\lambda l^2/2}
                  \quad (0\le l\le2\sqrt\beta).
$$
In the quaternion frame of $u$, $x u^{-1}$ has real part $-l^2/(2\sqrt\beta)$ and imaginary part $l\sqrt{1-l^2/(4\beta)}$ times the uniform direction. This gives an isometry onto the fixed $L^2$ space up to null sets. The analogous formula uses $v$ for $y$. Dominated convergence of the densities gives almost sure quantile convergence to Gaussian radii. The limiting $x,y$ have a common tangent frame and independent component variances $1/6$ under the reference product.

For each fixed converging pair of arguments the functions $m,n$ converge by uniform exponential integrability of the radii against any linear exponent. They are bounded below by $e^{-C|x|}, e^{-C|y|}$ by Jensen. Thus $K$ converges in Hilbert–Schmidt norm by pointwise convergence and uniform integrability. In detail $|K|^3$ is bounded by $\exp(3(|x|^2+|y|^2)/2+C'(|x|+|y|))$ with uniformly bounded integral for $\lambda,\tau\ge5$. The same reasoning gives convergence of the square roots of the marginal and joint densities in $L^2$, also when multiplied by any fixed polynomial of the radii. This rules out undetected singular values supported in the tails.

In the limit the joint tangent coordinates $X,Y\in\mathbb R^3$ have precision blocks $6\,\mathrm{Id},-\mathrm{Id},6\,\mathrm{Id}$ by (2). Each matched pair has marginal variances $6/35$ and correlation $s=1/6$. On the centered spaces the first three singular values are $s$ and all others are at most $s^2$. Indeed conditional expectation of normalized Hermites multiplies each degree $k$ by $s^k$ by conditioning the Gaussian generating exponential, followed by tensor products. The constants are the sole singular pair at one, both here and before the limit by strict positivity of each finite density.

Consequently the leading three centered singular values converge to $s$ and the remaining centered norm is at most $s^2+o(1)$. To specify the frames take any orthonormal matched singular triples $f_j(U),g_j(V)$ at those three values. Pass to a subsequence. Under the marginal identifications the triples converge strongly to matched normalized linear Gaussian coordinates in a common orthonormal basis. Indeed the singular equations, compactness of the limiting kernel, and norm convergence give precompactness since these values stay bounded below. The limiting equations give the claimed common basis. Marginal convergence of these functions implies convergence on the joint product in the square-root identification. For detail, embedding a function of the first reference variable into the joint space multiplies it by $(e^{x\cdot y}/m(x))^{1/2}$, an isometry. These embeddings converge strongly on bounded fixed functions by convergence of the conditional densities in $L^1$ (pointwise convergence and total mass one), then on all functions by density. Likewise for the second variable.

The standardized conditional residuals $\xi_U,\xi_V$ converge in the joint identification to $\sqrt6(X-Y/6),\sqrt6(Y-X/6)$ respectively. Indeed $A+V=\lambda u+y/\sqrt\beta$. The differential of normalization at $\lambda u$ is tangential projection divided by $\lambda$. At tilt $r$ the variance per transverse coordinate satisfies $r\sigma^2\to1$ by the same radius integral, and the conditional tilts here are uniformly between $3\beta$ and $7\beta$ eventually. Thus the pointwise limit follows, with the unweighted sizes bounded by $C(|x|+|y|)$ for the $U$ and $V$ residuals. The joint density estimates justify the norm limit.

## 3. Two projections and the equality directions

Expand the two single-variable centered spaces in singular pairs with correlations $s_j$. Unpaired null spaces, if present, contribute uncorrelated single-variable terms. In the two-dimensional plane spanned by $f_j,g_j$, the residual pair is of the form
$$
    (u_j F_j,v_j G_j),\qquad
 F_j=\frac{f_j-s_j g_j}{\sqrt{1-s_j^2}},\qquad
 G_j=\frac{g_j-s_j f_j}{\sqrt{1-s_j^2}} .
$$
These are unit vectors with inner product $-s_j$. Different planes are orthogonal, and the residuals of a component orthogonal to both single-variable spaces and constants are two identical copies. The sum of the single-variable spaces is closed since the centered norm is below one. On each plane the left side of (1) equals
$$
         \tfrac{s-s_j}{2}(u_j^2+v_j^2)+
                               \tfrac{s_j}{2}(u_j-v_j)^2 .
$$
Outside the leading three planes it dominates $(5/72-o(1))$ times the residual pair norm squared, since $(s-s^2)/2=5/72$. In the leading planes the squared distance from equal coefficients is $\sum_{j=1}^3(u_j-v_j)^2/2$. This proves (1) with the subspace spanned by $(F_j,G_j)$ for $j\le3$ in place of the common $\xi$ subspace.

By §2 the two three-dimensional subspaces have projections differing by $o(1)$ in operator norm. Indeed after a common rotation both orthonormal frames, using the factor $1/\sqrt2$ on pairs, converge to the same frame. The distance squares therefore differ by $o(1)L$. This proves (1) along every subsequence and hence uniformly in the stated regime. Taking equal leading coefficients also proves sharpness.

## 4. Finite checks and scope

The [quadrature script](scripts/wilson_critical_wilson_checks.py) treats aligned fields $A=B=5e$. Given polar angles $\theta,\phi$, the relative $S^2$ density is proportional to $\exp(t\,n\cdot m)$ with $t=\beta\sin\theta\sin\phi$. Integration against the first three Legendre polynomials gives the common factor $\sinh(t)/t$ times $1$, $\coth t-1/t$ and $1-3(\coth t-1/t)/t$. The script compares two latitude quadratures in each of those sectors. At $\beta=256$ the 144-node leading degree-one singular value is about $.166543$, the second radial value $.027867$ and the leading degree-two value $.027724$. The limiting values from §2 are $1/6$, $1/36$ and $1/36$. These numerical controls do not treat arbitrary pins or prove norm convergence.

The [replay](scripts/check_wilson_invariant_return.py) includes the [finite record](data/wilson_critical_wilson_checks.json), [scalar Lean proofs](UnifiedTheory/Audit/WilsonCriticalWilsonBounds.lean) and [axiom queries](scripts/CheckWilsonCriticalWilsonBounds.lean). The proofs in §§1–3 and the continuum implications are outside the formal checks.
