# Local approximation of a reading controls the rare gradient terms

27 December 2026 · Proof for review · [Exchange graph](WILSON_FIXED_RANGE_EXCHANGE.md) · [Posterior equation](WILSON_POSTERIOR_CONTINUITY.md) · [Application](WILSON_EXPONENTIAL_GRADIENT_RESIDUAL.md)

## 1. Actual probabilities and local variation

Consider the [sampled Wilson stack](WILSON_PINNED_ENERGY.md#1-model-and-conclusion) through $s\ge1$ steps with $N=2^s$, either specified pin precision and no extra retained links. Write $V=U^s$ for its output, $\mu_i$ for the true marginal at $0\le i<s$ in the original group variables, and $H(V)=\mathbb E[f(U^i)\mid V]$ for a gauge-invariant reading $f$ at that level. Use polynomial constants in $N$ and $b\ge P$ as in [the fixed-range exchange](WILSON_FIXED_RANGE_EXCHANGE.md#1-flags-and-weights). Distances are in **final cells**, with origins assigned by floor.

For a final cell $x$ let $B(x,r)$ be the set of links at level $i$ assigned to cells within periodic maximum distance $r$ of $x$. Define
$$
  d_{x,r}(f)=\inf_{g}\|f-g\|_{L^4(\mu_i)},\qquad
  \mathcal V_{i,P}(f)=\sum_x\sum_{r\ge0} e^{-r/P} d_{x,r}(f)^2 ,        \tag{1}
$$
where $r$ is integral and $g$ ranges over gauge-invariant functions of the level-$i$ links **outside** $B(x,r)$. These numbers depend just on the unconditioned marginal. The conditional mean given the exterior is admissible in its gauge-averaged version and attains error within a factor two of this infimum. Indeed by joint gauge invariance its rotated versions are also conditional means, and the triangle inequality and $L^4$ contraction applied to $f-g$ give the factor. All readings in this note are real.

For the terminal gradient in the round metric write $h_v=\nabla_v H$. Write $Y_v$ for the residual covariance in [the compact continuity formula (5)](WILSON_POSTERIOR_CONTINUITY.md#3-the-exact-defect-of-the-compact-velocity), applied at that same output link and assembled over three orthonormal directions. We show
$$
 \boxed{\begin{aligned}
      \sum_v\|\,|h_v|\,\|_{3}^2 &\le P b^2\mathcal V_{i,P}(f),\\
                 \sum_v\mathbb E|Y_v|^2 &\le e^{-b/P}\mathcal V_{i,P}(f).
 \end{aligned}}                                                       \tag{2}
$$
Both use just fourth moments of a reading modulo its exterior. The continuity formula is used for smooth readings. For $L^4$ readings the residual in (2) means the covariance itself.

## 2. How far the exchanged variables move

Given $V$ draw the [fixed-range graph](WILSON_FIXED_RANGE_EXCHANGE.md#2-exchange-on-tiles) for a conditional pair in the simultaneous tree section. Suppose a score term $a$ reads integrated links in cells within radius $R$ of $x$, at fixed $V$. It may depend arbitrarily on $V$. Exchange every component touching the tiles needed to read these links, including all tiles in the forward transformation range. Denote the first copy after exchange by $U'$. Whole exchanges preserve both the graph and the augmented measure, so
$$
 \operatorname{Cov}(f,a\mid V)
                  =\mathbb E[a(U)(f(U)-f(U'))\mid V].               \tag{3}
$$
Indeed exchanging back in the second product replaces its score by that on the second copy, and the two unaugmented copies are conditionally independent. Here $f(U)$ is the reading on level $i$ in that copy.

Let $K$ be the largest number of tiles in one of the selected components, zero if none. At fixed $K=k$ the two fields at level $i$ agree off $B(x,m_k)$ in the section, where $m_k=\lceil R+P_0(k+1)\rceil$. This follows from bounded steps on the tile graph, polynomial tile diameters and the range of the forward map. By [the component bound (2)](WILSON_FIXED_RANGE_EXCHANGE.md#3-component-probability) and the count of connected sets through a tile,
$$
                \Pr(K=k)\le P(1+R)^4 e^{-c k},\quad k\ge0.           \tag{4}
$$
These probabilities include averaging the data. An enlarged constant covers the singleton and empty cases. No product bound between the graph and an exceptional score event is assumed.

Take any event $A$ on the joint space and assume $a$ vanishes off $A$ and $|a|\le B$. Both $f$ and any gauge-invariant $g$ in (1) have their true joint marginal on each copy in (3), since evaluation on the section preserves their values. For $K=k$ cancel such a $g$ on the common exterior. Conditional Jensen, Minkowski and Hölder give, for $2\le q<4$,
$$
   \|\operatorname{Cov}(f,a\mid V)\|_q
      \le 2B\sum_{k\ge0}
          \min(\Pr(A),\Pr(K=k))^{1/q-1/4} d_{x,m_k}(f).               \tag{5}
$$
One can choose a different approximant for each $k$ because this argument estimates one term at a time. It does not assert a conditional exterior law in the section. The separate, unconditional norms suffice.

## 3. The two applications

For a unit component of $h_v$ differentiate the last observation density at fixed lower fields. Its log derivative has absolute value at most $\alpha b$ and reads the bounded stencil of that link at level $s-1$. The derivative of the conditional mean is its covariance with $f$. Use (5) with $q=3$, $x$ the origin cell of $v$, $R$ bounded, and the full event. By (4), Cauchy with half the exponential saved for summation gives an upper bound on the squared norm of
$$
                 P b^2\sum_{k\ge0} e^{-c' k} d_{x,m_k}(f)^2 .
$$
Here $c'>0$ is absolute. Since $m_k\le P_1(k+1)$, the sum over $k$ is bounded by $P\sum_r e^{-r/P}d_{x,r}^2$ with a larger polynomial. Summing proves the first assertion of (2).

For $Y_v$ take the [decomposed defects (7) and their telescoping increments](WILSON_POSTERIOR_CONTINUITY.md#3-the-exact-defect-of-the-compact-velocity). Each term is anchored at some $x$ with increment index $j\ge0$, range $R\le P_2(1+j)$, deterministic bound $P_2 b e^{-(d(v,x)+j)/P_2}$ and probability at most $e^{-b/P_2}$ of being nonzero. Use (5) with $q=2$, bounding the minimum by the geometric mean. There are polynomially many terms per $x,j$. Thus each unit component has $L^2$ norm at most
$$
          P b e^{-b/P}
            \sum_{x,j,k}e^{-(d(v,x)+j+k)/P}
                  d_{x,\lceil P_3(1+j+k)\rceil}(f),
$$
where the radius was enlarged by monotonicity. Terms with larger radii than the torus do no harm. Square by Cauchy in the same summable weights and sum over $v$, using the polynomial bounds on the exponential row sums. The factor $1+j+k$ from grouping by $j+k$ is absorbed by reducing the rate once. Increasing the polynomial, including in the lower threshold for $b$, absorbs the prefactors into the exponential. This proves (2).

## 4. Simple deterministic bounds

Write $\delta_e f$ for the largest change when just link $e$ is varied, and $\operatorname{osc} f=\sup f-\inf f$. For bounded continuous $f$ we have
$$
 \mathcal V_{i,P}(f)\le P'\min\left\{
     \sum_e(\delta_e f)^2,\quad
     \#\{\text{cells meeting a support of }f\}\,(\operatorname{osc}f)^2,
       \quad |\Lambda_s|\inf_c\|f-c\|_4^2 \right\},                 \tag{6}
$$
where $\Lambda_s$ is the final site set and $P'$ a polynomial for polynomial $P$. For the first estimate evaluate $f$ with the interior links replaced by fixed ones and average the resulting exterior function over gauge rotations. Gauge invariance and a telescope give $d_{x,r}\le\sum_{e\in B(x,r)}\delta_e f$. Apply Cauchy and use the polynomial bound on links per cell and the $O((1+r)^4)$ bound on ball sizes in the sum. For the second, $d_{x,r}=0$ when the ball misses the support, and otherwise it is bounded by the oscillation. The third uses constants directly.

In (6) the supports can be taken in the original links, even for loops crossing a seam. The estimate for a single bounded local reading has no total volume multiplier. The number of links needed for a reading fixed in physical units can still diverge with the cutoff.
