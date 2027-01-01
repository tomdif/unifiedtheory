# Sparse erasures and the probability of a large sum of block prices

28 December 2026 · Analytic argument for review · [Even case](WILSON_FLUX_GAP.md) · [Open cube estimate](WILSON_BOUNDARY_COOLING.md) · [Application](WILSON_CRITICAL_BLOCK_PRICES.md)

## 1. Erasure on arbitrary periodic rectangles

Consider the homogeneous $SU(2)$ Wilson measure on a four-dimensional rectangular torus with all periods at least three. Write $Z$ for the integral relative to probability Haar with negative exponent $\beta$ times the sum of the unscaled half-trace prices. Deleting any $j$ prescribed faces gives
$$
                         Z_{\rm del}/Z\le (2+\beta)^{C j}.           \tag{1}
$$
Here is the reflection argument, including an odd-period detail. Divide each price equally over its four incident four-cells and erase the entire contribution of every cell touching a deleted face. This can only increase the integral and marks at most $4j$ cells. For any such binary marking $A$ write $Z_A$ for the integral, $n$ for the number of cells and
$$
                         B_A=Z_A/Z^{1-|A|/n}.
$$
The two constant patterns have $B_A=1$.

In any given axis, reflect about a vertex plane perpendicular to that axis. For even period use the opposite vertex plane as the second cut. For odd period the opposite cut passes through the middle of a layer of four-cells. The two new patterns $A_+,A_-$ duplicate one half each by reflection, keeping that middle layer unchanged in the odd case. The sum of the two mark counts is $2|A|$. We have
$$
                           Z_A^2\le Z_{A_+} Z_{A_-}.                 \tag{2}
$$
For a vertex cut one shares the tangential links in the plane and uses ordinary Cauchy–Schwarz. The cell convention makes the two half integrands transform by reflection. For clarity on an odd period, the unchanged middle layer defines a positive semidefinite kernel between its two boundary slice fields $X,Y$. Its spatial plaquettes give identical multiplication factors on both sides because each cell has matching lower and upper spatial faces. The crossing plaquettes have scalar nonnegative coefficients that may depend on the transverse position and direction. In temporal gauge their kernel is a product over slots $e$ of
$\exp(-b_e|X_e-Y_e|^2/2)$ with $b_e\ge0$, positive semidefinite by the exponential series of the Euclidean inner product. This product commutes with simultaneous site gauge rotations. Integrating the intervening time links is composition with the orthogonal projection onto gauge invariants, which preserves positivity since it commutes with the product. Multiplying by the identical real spatial factors on the two sides preserves positivity as well. Integrate each half up to its middle-layer boundary conditional on the shared vertex plane. Cauchy–Schwarz for this positive kernel and integration over that plane give (2). The middle layer is mapped to itself with each cell at the same transverse location.

Consequently $B_A^2\le B_{A_+}B_{A_-}$. Among maximizers choose one minimizing the number of disagreeing nearest-neighbor cell pairs. If there is such a pair, choose its separating vertex plane. Both reflected patterns must be maximizers. The average number of disagreements decreases strictly, since at that cut adjacent layers now match. At the opposite vertex cut disagreements disappear too, or at the fixed middle layer the two interfaces retain their count on average. All other terms retain their average, including transverse pairs. This contradiction shows the maximum is one. Finally $Z\ge(2+\beta)^{-Cn}$ by the small cap restriction, proving (1).

## 2. Local sums with the original Wilson law

Let $0<d<1/4$, $t=\lfloor\beta^d\rfloor$. Partition each coordinate circle into consecutive intervals of $t$ to $2t$ sites and take their products, or use cubes of exactly $t$ sites in a designated region. We use the latter option locally, with the following convention for arbitrary periods. For each term under study one may tile the **whole cover** by cubes of $t$ sites and use only a local region where the map to the torus is injective. For simultaneous tests at all roots it is convenient instead to partition each circle into intervals of length $t$ and $t+1$ whenever the period is at least $t^2$. The remainder on division by $t$ can be assigned to distinct intervals. The resulting tiles have sides in $\{t,t+1\}$. All estimates of [the open gauge chart](WILSON_OPEN_CUBE_GAUGE.md) and [the block moment](WILSON_BOUNDARY_COOLING.md) hold unchanged in constants on these tiles. For (2) of the gauge chart use the corresponding reflected rectangular periods of bounded aspect ratio, with the same dyadic kernel count and Poincaré bound. For the induction first prove the cube case, then add at most four single layers to the largest contained cube and apply the same contraction once. All remaining estimates use only the volume, boundary counts and the uniform linear bounds.

Assign a mark of strength $P_t$ to the center of each tile, and one of strength $S_p=1-\operatorname{Re}U_p$ at the base of each plaquette not entirely inside one tile. Distances to the center use the geometric center of the sites. Let $Z_L$ be the sum of strengths in a Euclidean ball of radius $L\ge t$ around any prescribed point. Assume the shortest period is greater than $10(L+10t)$ and the prescribed tiling has sides $t$ or $t+1$. Then with fixed $\lambda_0>0$,
$$
       \log\mathbb E_{\rm torus}e^{\lambda_0\beta Z_L}
                        \le C(L^4/t)\log(2+\beta).                  \tag{3}
$$
Indeed there are at most $C(L/t)^4$ included tiles. Delete all noninternal faces touching links of those tiles. This takes at most $C L^4/t$ deletions and frees their link arrays as independent open measures. All deleted factors were bounded by one. Apply (1) and the open exponential moment to estimate the integral with just the tile marks. There are at most $C L^4/t$ further marks for noninternal plaquettes in the ball, by counting the faces at seams. Apply (1) directly to the exponential of $\beta$ times their sum. Cauchy–Schwarz at half the smaller Laplace parameter proves (3).

In particular if $L$ is a fixed multiple of $\beta^u$ with $4u-1<d<u$, then $L^4\log(2+\beta)/t=o(\beta)$. For any fixed $B>0$ some fixed $K_B$ gives
$$
                          \Pr(Z_L>K_B)\le e^{-B\beta}.              \tag{4}
$$
This compares the **ordinary torus law** to the open integrals. It makes no conditional independence assertion for the original tiles.
