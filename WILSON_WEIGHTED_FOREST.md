# A dimension saving on every high-spin plaquette

24 December 2026 AST · Fixed-spacing proof for review · [Local Haar tensors](WILSON_VERTEX_MOMENTS.md) · [Route C Wave 27](mass_gap_swarm_20261221/route_c_crossover/WAVE27_PILLAR4_CHARACTER_1AXIS_DECIMATION_AND_SPINFOAM_075.md) · [Rational verifier](scripts/wilson_weighted_forest.py) · [Integer output](data/wilson_weighted_forest.json)

## 1. Result and replay

Use the spin graph, pure prices and tensor contraction of [the local proof](WILSON_VERTEX_MOMENTS.md#1-from-links-to-a-graph-on-at-most-eight-vertices). For a face of spin $k/2$, write $d=k+1$. The face prices and the prices at lattice links incident to at least one high face ($k\ge2$) may be taken to be
$$
 \boxed{\begin{aligned}
   w_1&=c_1,\quad
   w_2=\sum_{k\ge2,\ k\ {\rm even}}c_k(d/2)^3(3/d)^{7/6},
   \quad w_3=\sum_{k\ge3,\ k\ {\rm odd}}c_k(d/2)^3(3/d)^{7/6},\\
   g_{\rm high}(j)&=\exp(D_j/500),\qquad
    (D_1,\ldots,D_6)=(-361,-207,-44,128,377,599).
 \end{aligned}}                                                    \tag{1}
$$
Here $j$ is the degree at the link. Degree one is excluded by Haar integration. The factor $(3/d)^{7/6}$ is at most one, with strict gain starting at spin $3/2$. All changes are simultaneous.

Wave 27's tree contraction is valid with a parity clarification in §2. The initial Wave 27 wording claimed componentwise minimality. Its revised §1.2 now acknowledges the smaller vector here. The new vector decreases five entries and leaves one unchanged. Section 4 checks **both** vectors on the same full set of inequalities without using any extra admissibility restrictions. The saved ratios bound the 48th power.

For the end-to-end comparison I regenerated the two Wave 27 endpoint inputs using the local [vertex implementation](scripts/wilson_vertex_closure.py), with the original Wave 27 prices, no dimension saving, and zero high bonus. I ran fresh builds of Route C's [integer prefix program](mass_gap_swarm_20261221/route_c_crossover/dag_qkraft_int128.c). These runs reproduced
$$
 \begin{array}{c|r|r|r}
 &N_{\rm active}&N_{\rm pruned}& N_F\\ \hline
 K_{0.732}&21865095266231&14568735628582&36803064511261\\
 W_{0.490}&11925832725774&21625179362573&33808047755017
 \end{array}
$$
at scale $2^{50}$, depth 14 and the published parameters. These are separate from the new price proof. The [scope of the spectral conclusion](WILSON_WAVE26C_AUDIT.md#5-temporal-wrapping-and-the-entire-finite-spatial-spectrum) uses periodic spatial tori and the state obtained from periodic limits. Extending it to a different boundary condition needs a corresponding transfer argument.

## 2. The tree contraction and its parity

Let $\Gamma$ be the local graph on the eight incident lattice links, and write $I(\Gamma)$ for the integral of the corner characters. The nonnegative character coefficient proof of [the local argument](WILSON_VERTEX_MOMENTS.md#2-collapsing-the-unbounded-labels) gives $I(\Gamma)\le I(\Gamma/e)/d_e$ for a nonloop edge. A high block is a nonsingleton connected component of the high edges. Call it a tree block when the **available** internal graph induced by its nodes in $K_{2,2,2,2}$ is a tree. Necessarily all these available edges are high and present. Contract the high blocks to get a multigraph $G$ of fundamental edges between blocks, after removing loops. Work separately in each connected component of $G$. In a component with a tree block, contract one of the tree block's high edges last, called $e$.

At that last contraction the other remaining nonloop edges are all fundamental. Remove $e$ temporarily and hold its endpoint ratio fixed at $x$. The integral $M(x)$ is central with nonnegative character coefficients, by restoring each possible label. At a traceless group element $x$ the two fixed unit vectors in the sphere representation may be taken to be the first two coordinate vectors in $\mathbb R^4$. Replace each other Haar vector by a standard Gaussian. The removed radial factors are strictly positive. Expanding each fundamental character into twice the dot product leaves a sum of products of Gaussian monomial moments with nonnegative coefficients, so $M(x)\ge0$.

For **every** character the difference of its value at the identity and at $x$ is nonnegative, and for spin one the difference is four. Thus the spin-one coefficient is at most $M(1)/4$. No elimination of half-integer coefficients is needed. In fact these coefficients can occur if the last edge had half-integer spin. For example a two-edge fundamental path in parallel with the missing edge produces a multiple of the fundamental character. For dimension $d_e=3$ the improved contraction therefore supplies an extra $\sqrt3/2$ in the vertex norm. For $d_e\ge4$ the standard contraction already saves $3/d_e$ in that norm after the usual face charge. We account for this saving only once below.

## 3. Choosing the forest by dimension

Before contracting, assign to each high edge the weight $\ell_e=\log(d_e/3)\ge0$. In a block which is not a tree block choose a maximum-weight spanning tree by decreasing weight. At each threshold $t>0$, the selected edges above $t$ span the components of the edges above $t$. On $j$ nodes the maximal available edge counts for $1\le j\le8$ are
$$
                         0,\ 1,\ 3,\ 6,\ 9,\ 13,\ 18,\ 24.
$$
Each is at most $(24/7)(j-1)$ by direct count. Consequently at least a $7/24$ fraction of the threshold edges are selected. Integrating over $t$ gives
$$
              \sum_{e\in{\rm tree}}\ell_e
                        \ge(7/24)\sum_{e\in{\rm block}}\ell_e .
$$
Relative to the old worst dimension three on the tree, each selected edge saves $3/d_e$ after the old price $(d_e/2)^{3/4}$ at this vertex. This pays $(3/d_e)^{7/24}$ on **all** high edges in these blocks.

In a tree block the fraction is one. On an edge used for §2 the remaining fraction $17/24$ is more than $1/2$. Thus at $d_e\ge4$ we have $(3/d_e)^{17/24}\le\sqrt3/2$. At $d_e=3$ the separate Gaussian contraction supplies this factor. It follows that each component containing a tree block still has one full extra $\sqrt3/2$, in addition to the uniform dimension price. Four corners per plaquette give exactly (1).

## 4. Finite arithmetic

With $f$ forest edges, $J$ internal edges, $m$ external edges and $c$ components with a tree block, the remaining inequality is
$$
 \frac{2^{(3J+m)/4}}{3^f}(\sqrt3/2)^c\sqrt{I(G)}
 \ \le\
   \exp\!\left(\sum_{\rm high\ nodes} D_j/1000\right)
                       \prod_{\rm singletons}\sqrt{g_j}.
$$
As in the local proof, fill out the available internal edge count after contraction. This keeps the tree classification fixed. A missing internal edge raises the right exponent by at most $502/1000$, less than $(3/4)\log 2$ on the left. The inequality uses $\log2>2(1/3+1/81)$, from the positive odd series for twice the hyperbolic arctangent.

The verifier counts all 56 partition classes, 131072 pure and 115298 mixed quotient graphs. The histogram at $c=0,1,2,3,4$ is $(141318,103093,1891,66,2)$. The proof uses the rational [Wick recursion](scripts/wilson_vertex_moments.py) and groups equal internal degree lists and external degree totals only **after** taking the maximum left ratio to pure prices. There are 1805 mixed profiles. For the exponential of the high-node price in the 48th power, take the odd Taylor polynomial of order 59 at $48\sum D_j/32000$, check positivity, raise to power 32 and round down on a grid of step $2^{-320}$. The largest mixed ratio is at most $0.971940106980$. The pure cases are unchanged.

~~~sh
python3 -B scripts/wilson_weighted_forest.py --write
~~~

The high tail sums in [the row generator](scripts/wilson_frontier_rows.py) can keep exponent $7/6$ exactly in ball arithmetic. The extra dimension factor is decreasing, so the old geometric tail ratios still dominate. This calculation concerns a uniform local estimate. An infrared gap at any specified coupling also needs the global surface estimate.

