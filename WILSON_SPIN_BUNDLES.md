# Fusing parallel spin labels on a tree cut

24 December 2026 AST · Local proof for review · [Vertex tensors](WILSON_VERTEX_MOMENTS.md) · [Dimension weights](WILSON_WEIGHTED_FOREST.md) · [Rational check](scripts/wilson_spin_bundles.py) · [Results](data/wilson_spin_bundles.json)

## 1. Estimate

At a lattice vertex use the graph on at most eight directions of [the local tensor bound](WILSON_VERTEX_MOMENTS.md#1-from-links-to-a-graph-on-at-most-eight-vertices). Keep the pure prices and the three plaquette prices of [the maximum-weight forest](WILSON_WEIGHTED_FOREST.md#1-result-and-replay), including the factor $(3/d)^{7/6}$ on high plaquettes of dimension $d\ge3$. The price per **link** incident to one or more high plaquettes can be decreased to
$$
 g_{\rm high}(u)=\exp(D_u/500),\qquad
 (D_2,D_3,D_4,D_5,D_6)=(-212,-72,105,301,521).                     \tag{1}
$$
Here $u$ is the total occupied degree. At one end of a link the price is the square root. Degree one vanishes. The preceding vector was $(-207,-44,128,377,599)$. The bound is simultaneous in all five degrees, independent of any coupling. It is one ingredient for a fixed-spacing surface expansion.

Use $X_d$ for the character of dimension $d$, so $X_1=1$ and $X_2$ is fundamental. A high block is a nonsingleton connected component of the edges with $d\ge3$. Use the same spanning trees of these blocks as in the dimension argument. The order of contraction within each tree can be chosen after selecting it.

## 2. Fusing all labels between two groups

At a contraction, let $D\ge3$ be the selected tree-edge dimension. Suppose there are $k$ active edges between its two current endpoints, including the selected edge. Remove all $k$ and integrate the rest of the graph with the endpoint ratio fixed at $g$. As in [the nonnegative coefficient proof](WILSON_VERTEX_MOMENTS.md#2-collapsing-the-unbounded-labels), the resulting central polynomial $M$ has nonnegative character coefficients. Restoring some factors preserves this property by tensor decomposition. The ordinary contraction bound for the integral is
$$
                     M(1)\prod_{i=2}^k d_i/D.
$$
In this formula and below the group identity is written $1$. For a single term $X_l$ of the residual polynomial and two remaining extra factors $X_b,X_c$, the ratio to the ordinary contraction bound is
$$
                \frac{D\, [X_D](X_b X_c X_l)}{bcl}.
$$
Hence every upper bound on these ratios holds after summing the polynomial. This follows directly by multiplication by the nonnegative denominators. The zero polynomial gives zero.

**Three or more edges.** Take $b,c\ge2$, $l\ge1$, and sort these three dimensions as $x\le y\le z$. The multiplicity $N=[X_D](X_xX_yX_z)$ is the size of the intersection of the dimension lists for $X_xX_y$ and $X_DX_z$. The list for $X_aX_b$ runs from $|a-b|+1$ to $a+b-1$ in steps of two, by multiplication of the finite geometric sums for the diagonal characters. When $N>0$, the intersection has width at least $2(N-1)$, so $N\le x$ and $D+2N\le x+y+z$. Consequently
$$
 DN\le N(x+y+z-2N)\le x(y+z-N)\le x(y+z-1).
$$
The middle difference is $(x-N)(y+z-2N)$. Since $y,z\ge2$, $(y+z-1)/(yz)\le3/4$. For $y,z\ge3$ the bound improves to $5/9$.

**Four or more edges.** Take any three extra factors. If two are high, the last bound already gives $5/9\le9/16$. Otherwise two are fundamental. For the other dimension $b\ge2$ and residual label $l\ge1$ let $S$ be the dimension list of $X_bX_l$. Since $D\ge3$, the multiplicity is
$$
 N={\bf1}_{D-2\in S}+2{\bf1}_{D\in S}+{\bf1}_{D+2\in S}.
$$
We need $DN/(4bl)\le9/16$. For $l=1$ the ratio is at most $1/2$ by considering $D=b$ and $D=b\pm2$. For $b,l\ge2$ and $D>b+l-1$ a nonzero term has $N=1$, $D=b+l+1$, which suffices. Otherwise, if $N\le3$ use $3(b+l-1)/(4bl)\le9/16$. If $N=4$, then $b,l\ge3$ and $D\le b+l-3$, so the ratio is at most $1/3$.

**Two edges, one fundamental.** For a nonzero term $X_D$ of $X_2 X_l$ one needs $l\ge2$ and $D\le l+1$. Thus $D/(2l)\le3/4$.

All the factors here apply to the **squared** vertex norm. In particular one can use a factor $(3/4)^{[k\ge3]+[k\ge4]}$ without any comparison of $D$ with the other dimensions.

## 3. How many factors can be used

For a high block on $n$ nodes let $J$ be its available internal edge count in $K_{2,2,2,2}$, and $j$ its actual count, including the internal fundamental edges. Grow the selected spanning tree from one node, adding one new node by its tree edge at each step. Write $k_i$ for the number of active contacts from this node to the $i$ nodes already merged. Then
$$
 1\le k_i\le\min(i,6),\qquad \sum_{i=1}^{n-1}k_i=j,\qquad
 \#\{i:k_i<i\}\ge {n\choose2}-J .
$$
Each opposite pair precludes one contact at its later node, and the later nodes are distinct. Minimize the sum of the two indicators of §2 over these integer lists.

There is a second order available. Delete each tree edge in turn and count the active edges crossing its cut. The sum of these counts is at least $(n-1)+2(j-n+1)$, because every other edge of this simple graph has tree distance at least two. If $2(j-n+1)>n-1$, some cut has at least three edges. Collapse each side of that cut first and use the selected cut edge last. This guarantees at least one factor. Take the larger of this bound and the growth bound.

One further case guarantees a factor. Suppose $n\le7$, $j=J>n-1$, and the number of odd entries in the actual **total** degree list differs from the number of odd entries in the available internal degree list. Then some node has an odd number of external fundamental contacts. At least one internal edge has even dimension, since changing the sign of that node's Haar variable otherwise negates the integrand. A zero integral already satisfies the estimate.

* If an internal fundamental edge occurs, it joins two groups at some contraction together with a high tree edge. Section 2 gives the factor.
* Otherwise some high edge has dimension at least four. At every nonempty dimension threshold up to $\log(4/3)$, the selected tree has at least $17/24$ more threshold edges than the required fraction $7/24$ of all threshold edges, in this block. Indeed the minimum of $24(s-1)-7m$ over available $m$ on $s=2,\ldots,7$ nodes is respectively $17,27,30,33,29,18$. Apply this separately to each nontrivial threshold component. Integration as in [the dimension argument](WILSON_WEIGHTED_FOREST.md#3-choosing-the-forest-by-dimension) leaves a factor at most $(3/4)^{17/24}$ in the norm, sufficient for $3/4$ in its square.

Again take a maximum with the earlier counts. This case excludes tree blocks, which have $J=n-1$ and use a separate estimate.

## 4. Sharing a fixed Haar variable

First collapse all high blocks other than tree blocks. Let $G$ be the graph of fundamental contacts between blocks after all high blocks would be collapsed. A tree block has a tree as its **available** internal graph. Thus every internal contact is a high tree edge. In each connected component containing a tree block, delay one edge of one such block until last. The [traceless-element argument](WILSON_WEIGHTED_FOREST.md#2-the-tree-contraction-and-its-parity) supplies a factor $3/4$ in the squared norm after the dimension charge.

This is still possible per component of $G\setminus v$ for any one node $v$ which is not a tree block. Fix the Haar variable at $v$. Each remaining component integrates separately, including all its edges to $v$. Each integral is independent of the fixed value by simultaneous right multiplication. This also applies when the chosen tree blocks have not yet been collapsed. We may therefore integrate a separate copy of $v$ in each component, use its own last edge, and multiply. Maximize the number $c$ of components containing a tree block over these choices and no deletion.

There is an exact improvement for a two-node block of quotient degree four. At either end of its single high edge at least two fundamental contacts are necessary by the tensor product rule, so there are exactly two on each side. The high edge must have dimension three. If this is the final edge in its component, the residual polynomial at the split is $M=aX_1+bX_3$ by $X_2^2=X_1+X_3$ at either endpoint. If $I$ is the collapsed integral and $I_0$ the integral with the endpoints separate and no high edge, then $I=a+3b$, $I_0=a$. The actual contraction ratio to $I/3$ is
$$
                           3b/I=1-I_0/I.
$$
Use the minimum $I_0$ over all three unordered splits into pairs. Both moments are computed by the same rational sphere recursion. The ratio is at most $3/4$ since $M$ at a traceless point is $a-b\ge0$. The check chooses just **one** best such block, replacing one of the $c$ factors. That block belongs to a counted component under every allowed deletion. Other components contribute the same multiplicative factors to both moments and cancel in their ratio.

## 5. Finite coverage

For each partition and each even-degree quotient graph, keep the maximum ratio after division by the same pure prices as before. A degree-two pure node is allowed a flat pair only if its two destination blocks contain opposite directions. Edges carry multiplicities up to the number of available pairs. Parity at node zero is automatic after enforcing it on the other nodes. An independent sign sum checks the count for every partition.

For a high block let $d$ be its sorted available internal degree list, $t$ its quotient degree and $m_B$ the number of edges to each other block $B$. Put
$$
             E=\min\Big(5,\ \sum_B\min(|B|,m_B)\Big).
$$
Each node has an internal high edge and at most one edge to each particular original node of $B$. Thus $E$ bounds its external count. The sorted total degrees $v$ satisfy
$$
 2\le v_i\le6,\qquad \sum_i v_i=2j+t,\qquad d_i-(J-j)\le v_i\le d_i+E.
$$
The inequalities hold before sorting in corresponding order, hence also after sorting. For $n=2$ require $v_i\ge3$ by the two-node argument. These are necessary conditions, so retaining all such lists is safe.

The first grouping records $(d,t,E)$ for every block, keeping the largest left ratio for that record. The base ratio is computed at $J$ as in [the rational calculation](WILSON_WEIGHTED_FOREST.md#4-finite-arithmetic), with §4 applied. For each retained list and actual $j$, multiply the 48th power of that ratio by
$$
                   2^{-36(J-j)}(3/4)^{24s}
$$
where $s$ is the guaranteed count from §3. This restores the actual internal edge count exactly. Group again by the joint list of high-node degrees and compare with $\exp(48\sum_i D_{v_i}/1000)$ using the downward rational exponential bound of the earlier calculation.

There are 56 partition classes, 131072 pure and 115298 mixed quotient graphs, 3937 distinct nonzero mixed profiles in the first grouping and 664 lists in the last. The largest mixed 48th-power ratio is at most $0.954494047242$. The pure bounds are unchanged.

~~~sh
python3 -B scripts/wilson_spin_bundles.py --write
~~~

The [Lean checks](UnifiedTheory/Audit/WilsonSpinBundles.lean) with [axiom replay](scripts/CheckWilsonSpinBundles.lean) cover the scalar multiplicity bounds, the cut sum implication, the small-block dimension slack and several normalization identities. The graph search, character argument and contraction procedure are separate from these checks.

