# Empirical local moments in one slowly varying color frame

27 December 2026 · Proof for review · [Regular gauge](WILSON_OPTIMAL_GAUGE.md) · [Transverse potential](WILSON_TRANSVERSE_APPROXIMATION.md)

## 1. Averages of tensors

Use [the gauge (1)](WILSON_OPTIMAL_GAUGE.md#1-statement-in-one-common-gauge) on $m^d$ sites and write
$$
       Z_{ij}(x)=h^{-1}\operatorname{Im}
         \left[u_i(x)u_j(x+\hat i)u_i(x+\hat j)^{-1}u_j(x)^{-1}\right],
          \qquad i<j .
$$
For reversed order use $Z_{ji}=-Z_{ij}$. On faces in the $d$ axes let $\mathcal Z$ be the restriction of the infinite four-dimensional Gaussian curl with three colors from [the local limit (1)](WILSON_LOCAL_CURL_LIMIT.md#1-statement). For any fixed finite list of oriented offsets and any real polynomial $P$ on that list, set $P_x(Z)$ equal to its value on the translated list. Use only translations for which the entire list is in the cube. For every continuous scalar $\phi$ on $[0,L]^d$, writing $z_x$ for the centers of the mesh cells of side $L/m$,
$$
 \boxed{\displaystyle
       m^{-d}\sum_x \phi(z_x)P_x(Z)
            \ \xrightarrow{\Pr}\ L^{-d}\int_{(0,L)^d}\phi(z)\,dz
                                     \ \mathbb E P_0(\mathcal Z).}    \tag{1}
$$
In fact convergence is in $L^1$ of the randomness. This includes all individual color components. The common gauge may have been selected using the entire field.

## 2. Why the random choice of frame causes no bias in these averages

First work in an auxiliary tile of fixed side $l$ in lattice units, large compared to all offsets. Take the translations with full lists in this tile. Root all faces by coordinate paths to the tile corner using the original links. Denote these rooted vectors by $Y$. Their joint law converges in all polynomial moments to the corresponding $\mathcal Z$ law, by the local limit. Let $T$ be a tensor monomial in the list entries, including all color indices at once, of degree $k$. Its Gaussian expectation $M_T$ is invariant under simultaneous color rotation on all factors by the covariance of the Gaussian. Let $T_l$ be the average of this tensor over the indicated translations in the tile, normalized by the number of translations used. For the rooted data,
$$
       \lim_{l\to\infty}\lim_{b\to\infty}
                        \mathbb E\|T_l(Y)-M_T\|^2=0 .                \tag{2}
$$
Indeed for fixed $l$ the inner limit is exactly the Gaussian mean-square error. The Fourier entries of the two-form projection are bounded, so the covariance between any two fixed entries of $\mathcal Z$ tends to zero under a spatial separation tending to infinity, also if only $d=3$ axes are used. This follows by trigonometric polynomial approximation in $L^1$ of the symbol. In the Gaussian pairing formula for the centered tensor covariance every term has a pairing between the two lists. The covariance therefore tends to zero at large separation and is uniformly bounded. The fraction of pairs of translations at any bounded separation goes to zero as $l\to\infty$, proving (2).

Partition the full cube into these fixed tiles plus terminal strips. At fixed $l$ the root transport **in the selected gauge** on any such tile differs from identity uniformly by $o_{\Pr}(1)$, by the first line of (1) of the gauge construction. Thus all the $Z$ entries on a tile can be replaced by the same rotation of their $Y$ entries at a cost bounded by $o_{\Pr}(1)$ times a fixed sum of products of their norms. Those products have bounded moments of every fixed order, uniformly in position, by the [face estimate](WILSON_FACE_LAPLACE_ORDER.md#1-bound). The error estimate uses only the maximum discrepancy truncated at two, so it holds in mean after averaging over tiles, by Cauchy. The rotation of the whole tensor does not change its distance from $M_T$.

The translations lost at seams and outer strips have fraction at most $C_P(1/l+l/m)$, where the constant depends only on the finite list. Their mean cost is bounded by a constant times that fraction by the same moment estimate. Replacing $\phi$ by a constant on each tile has vanishing mean cost for fixed $l$ by uniform continuity. By translation invariance of the **original** Wilson law all rooted tile errors in (2) have the same mean square. The triangle inequality followed by (2), first sending $b$ and then $l$ to infinity, proves (1) for tensor monomials and hence polynomials.

## 3. Use with other tests

For a countable list of polynomials one may take simultaneous convergence of (1) on a countable dense family of continuous tests along a further subsequence almost surely. Include squared entries to bound each average of absolute values and extend to all continuous tests. Including larger even powers gives uniform bounds for any prescribed finite set of moment exponents along that subsequence. In particular, with the cell representation, weak convergence against $L^q$ tests for $q>1$ follows by density when the conjugate moment bound is included. This argument uses ordinary empirical averages and no assertion of independence between growing sets.
