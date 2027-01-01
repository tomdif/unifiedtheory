# How well can the full exterior predict a local time difference?

26 December 2026 (New York) · Proof for review · [Area estimate S17](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/local.md) · [Stationary tail D36](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/thermo/static.md) · [Chessboard estimate](WILSON_VOLUME_PRODUCT_COUNTS.md) · [Window criterion](WILSON_WINDOW_VARIANCE.md)

## 1. A quantitative bound without selecting a tail

On the ordinary four-dimensional Wilson cubes let $P$ be the physical side and $D$ the number of ticks per unit. Use the same coefficients and ordered limits as in [the product estimate](WILSON_VOLUME_PRODUCT_COUNTS.md). We take its analytic inputs, including the uniform one-reference pressure hypothesis and estimates for diagonal displacements. For the **full** exterior take in addition only the forward estimate of S17 at physical separation one. These are substantive hypotheses on the chosen history. The time-slab version below needs no S17.

For a real bounded local reading $|F|\le1$ in a fixed physical box of radius $w$, use
$$
          G=2^{-8}(1-U_0^2)^8F
$$
with $U_0$ translation by one physical time unit. The readings can vary with both cutoffs. Let $\mathcal E_s$ be the sigma field of **all** links with starting point outside the cube of radius $s$ about the indicated origin of the reading, in physical maximum distance. Then
$$
 \boxed{\displaystyle
  \limsup_{P\to\infty}\limsup_{D\to\infty}\sup_F
            \|\mathbb E(G\mid\mathcal E_s)\|_2^2
                            \le C_w/s\qquad(s\ge 1).}              \tag{1}
$$
This is a bound in the actual finite laws before the ordered upper limits. It controls exterior predictors with arbitrary support and arbitrarily large alphabets. No fixed-grid convergence or identification of a limiting sigma field is needed. In particular any sequence of test variables of bounded $L^2$ norm that becomes measurable outside every fixed physical box has vanishing pairing with $G$ in the ordered limits. A static phase label can survive this statement.

## 2. A weighted four-dimensional generating function

We give details of the upgrade from the two-row argument to a full four-dimensional grid. Use a large fixed base spacing $H=H_w$ and a fixed dyadic truncation $R$. On each axis put
$$
           m=4R\lceil P/(4RH)\rceil,\qquad
           L=256\lfloor PD/(256m)\rfloor .
$$
Use centers of $L$-tick cells within a middle half-grid on all four axes. For distinct positions $i$ let $G_i$ be the translates of $G$. Denote the maximum distance of cell indices by $d_{ij}$. For a set $S$ of distinct marks let $r_i$ be the largest dyadic integer no larger than $\min(R,\min_{j\in S\setminus\{i\}}d_{ij})$ with the second minimum infinite for a singleton. At fixed $P,R$ with $P$ sufficiently large in terms of $R,H$,
$$
      \limsup_D\left|\mathbb E\prod_{i\in S}G_i\right|
                    \le \prod_{i\in S} C r_i^{-\beta},
           \qquad \beta=8(31/32)^4>4 .                            \tag{2}
$$
Indeed apply [the subdivision argument](WILSON_LOCAL_PRESSURE.md#3-products-on-one-spatial-layer) with the [eighth difference singleton bound (4)](WILSON_VOLUME_PRODUCT_COUNTS.md#2-the-size-of-a-repeated-singleton). In more detail, use a nested grid whose origin is shifted by independent uniform whole cells modulo $R$ in the four directions. All occupied cells are away from the seam by at least $2R$ cells. The row comparison D35 on the occupied coarse rows has surplus $PD-mL=O_{P,R}(1)$ ticks and a positive fraction of empty rows on each axis. Its normalization cost is $\exp(o_D(1))$ as in that argument. On the exact $mL$ cube, subdividing a repeated parent into sixteen children costs the product of the sixteen child seminorms, because the parent root cancels the copy counts. The cell of side $r_iL$ containing $i$ contains no other mark. These singleton cells are disjoint by nesting.

If the mark is at least $r_iL/64$ from each wall of its cell, the repeated row displacements leave room to put each copy at the prescribed interior fractions in shorter cells of side $r_iL/128$. The shorter row comparisons have exact clocks and the eighth difference costs $C r_i^{-8}$. The exponential in the singleton bound stays bounded independently of $R$ once $P$ is sufficiently large for that fixed $R$. Otherwise use the bound one. In each direction at least $31/32$ of the half-integer offsets are good, counting also the small dyadic sizes directly. The geometric mean over grid origins proves (2). The argument uses a single factor per position and permits all four coordinates to vary. There is no extra power from a repeated time row.

For any chosen subset of grid positions with $N$ points and any real coefficients $|t_i|\le t_0$ for a fixed sufficiently small $t_0>0$, (2) implies
$$
 \log\mathbb E\exp\Big(\sum_i t_iG_i\Big)
       \le C\sum_i t_i^2+C R^{-\beta}\sum_i |t_i|+o_D(1).          \tag{3}
$$
At fixed geometry the error is uniform in the coefficients and readings. To prove this, use $e^{t_iG_i}\le1+t_iG_i+2t_i^2$ for $|t_i|\le1$ and nonnegativity of the right side. Factor out $\prod_i(1+2t_i^2)$ and expand with coefficients $b_i=t_i/(1+2t_i^2)$. There are finitely many subsets at this stage, so absolute moment bounds (2) give a uniform additive $o_D(1)$ in the sum. Its positive majorant includes the empty term one.

In each subset draw one outgoing edge to a nearest point when its distance is below $R$, breaking ties deterministically. A vertex with no outgoing edge is isolated because all distances from it are at least $R$. Its charge is $C |b_i|R^{-\beta}$. Each other component has a spanning tree. Drop all factors of distance except those for one edge per tree edge. Up to the factor $(2^\beta C)^l$ at size $l\ge2$, the resulting charge is at most
$$
              \prod_i|b_i|\prod_{ij\ {\rm tree}} d_{ij}^{-\beta}.
$$
Sum over all trees to dominate this deterministic choice. Dropping disjointness **between** components bounds the total by the exponential of the sum of individual component charges. For the connected size-$l$ sum label the vertices and divide by $l!$. Keep the coefficients on one fixed edge of each tree and bound the others by $t_0$. Bound the product on the chosen edge by the half sum of the two squares. Summing out the remaining locations from the leaves towards the retained square costs at most
$$
          K^{l-1},\qquad
          K=\sum_{z\in\mathbb Z^4\setminus0}\|z\|_\infty^{-\beta}<\infty .
$$
The tree count is at most $l^{l-1}$ by orienting towards the first vertex and listing the parent of each other vertex. Thus the sum is at most
$$
   \frac{l^{l-1}}{l!}(2^\beta C)^l K^{l-1} t_0^{l-2}\sum_i t_i^2 .
$$
This is summable for small fixed $t_0$ since $l!\ge(l/e)^l$. This proves (3), including arbitrary weights, with constants independent of the grid cardinality.

## 3. Conditional means and surface information

Let $Z$ be any other record and write $m_i(Z)=\mathbb E(G_i\mid Z)$. In the relative entropy between the joint law and the product of its marginals, test with $\sum_i t_i(Z)G_i$ **conditionally on $Z$**, using (3) for the unconditional $G$-vector at each deterministic coefficient list. With $t_i(Z)=\alpha m_i(Z)$ and $0<\alpha\le t_0$ chosen so $C\alpha\le1/2$, this gives
$$
    \sum_i\|m_i\|_2^2
       \le C' I((G_i)_i;Z)+C'N R^{-2\beta}+o_D(1).                \tag{4}
$$
Indeed $\alpha\mathbb E m_i^2-C\alpha^2\mathbb E m_i^2\ge(\alpha/2)\mathbb E m_i^2$ and the linear term from the truncation is absorbed by the square and a constant times $R^{-2\beta}$. This is an ordinary entropy variational inequality applied under the conditional law. It requires no chessboard bound for a conditional measure.

Take $s$ sufficiently large. Use at least $c_w s^4$ centers inside a physical cube of radius $s/4$ with each support inside radius $s/3$, and put $Z$ equal to the exterior of the concentric cube of radius $s/3+1$. The first inequality of S17 gives
$$
                     I((G_i)_i;Z)\le C(1+s)^3 .
$$
For each center, its exterior of radius $s$ is contained in this common exterior. Hence each squared prediction norm in (4) is at least the left-hand prediction norm of (1) before taking limits, by projection and translation invariance. Divide by $N$, take the ordered upper limits and then send $R$ to infinity at fixed $s$. This proves (1), adjusting the constant on bounded radii. Uniformity for cutoff-dependent maximizers follows by applying the estimates to any such sequence of readings. The relative placement and grid count need only hold eventually at fixed $s,R$.

## 4. Two temporal ends without a local exterior estimate

Let $\mathcal T_s$ be the record of **all** links at times of circular distance greater than $s$ from the center. With $Y_P(u)$ the log of the full trace in Perron units at physical time $u$, put
$$
               p(u)=\limsup_P\limsup_D P^{-3}Y_P(u).
$$
At sufficiently large even integer $s$ the following variant of (1) holds using only the pressure and chessboard hypotheses:
$$
 \boxed{\displaystyle
 \limsup_P\limsup_D\sup_F
       \|\mathbb E(G\mid\mathcal T_s)\|_2^2
                      \le C_w\,p(s/2)/s .}                          \tag{5}
$$
For this application take the central time interval of radius $s/4$ and the middle half-grid in space. Allowing for supports there are $N\ge c_w s P^3$ translates for which the inner strip fits in radius $s/4$, with the centers within $s/5$. Take $Z$ to be the outer time strip from distance $3s/4$ around the far side of the circle, with all spatial positions. Each translated $\mathcal T_s$ is contained in $Z$. Rounding the endpoints to ticks including cut links leaves both gaps at least $3s/8$ for sufficiently fine mesh. Apply [GBR873](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/swarm/transfer/strip_clock.md#1-setup-and-statement) with two strips, $\theta=1/2$ and $v=\lceil 3sD/8\rceil$ ticks, using the slack in the gaps. With this choice the spectral clock is at least $sD/2$. It follows by monotonicity that $I((G_i)_i;Z)\le3 Y_P(s/2)$. Equation (4) with the same order of limits proves (5).

In particular the right-hand side tends to zero even under only a fixed-time upper bound for $p$ at large clocks. The two ends are observed jointly. Applying separate bounds to each end would miss information recoverable only from their combination.

## 5. What the estimate does and does not remove

Let $\mathcal P_W$ be conditional expectation given the exterior of a physical window $W$. For a sequence of real tests $h$ of bounded $L^2$ norm, suppose that for every fixed large radius $s$,
$$
       \limsup_{\rm ordered}\|h-\mathcal P_{W_s} h\|_2=0
$$
where $W_s$ is a cube or a full spatial time slab of that radius. Then $\limsup_{\rm ordered}|\langle h,G\rangle|=0$ by Cauchy–Schwarz and (1) or (5), first fixing $s$ and then increasing it. An additional limit after the ordered limits is allowed if the preceding norm hypothesis holds in that order for each fixed $s$.

It is important here to test every fixed finite window. A mode invariant under small updates in the limit need not be invariant under an update of an entire larger window merely because the finite-cutoff chain is irreducible. The [window variance argument](WILSON_WINDOW_VARIANCE.md) addresses this distinction. Equations (1) and (5) alone yield a vanishing bound, with no positive exponential rate asserted.

