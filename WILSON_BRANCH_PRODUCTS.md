# Products with branching components on the spatial six-cube

26 December 2026 (New York) · Proof for review · [Verifier](scripts/wilson_branch_products.py) · [Record](data/wilson_branch_products.json) · [Scalar checks](UnifiedTheory/Audit/WilsonBranchProducts.lean)

## 1. What is left in this test

For the isotropic $SU(2)$ Wilson lattice at $b=1.020$, consider electric degree vectors on $6^3$. Use connectivity by vertices. **It suffices to consider vectors having at least one connected component with both**

* a site of strand valence at least four, and
* total strand degree at least twenty in that component alone.

Let $B_{\ge20}$ bound the raw uncentered trace of the still uncharged directions in this class, summed over all fluxes. It is safe to bound the full raw trace on these vectors. I obtain
$$
 \boxed{B_{\ge20}(|k|<200)\le .01067\quad\Longrightarrow\quad
    U(4;6^3)<.01030\quad\Longrightarrow\quad
    g_{\rm lattice}\ge .0102.}                                      \tag{1}
$$
Here $|k|$ is the **total** degree of the vector. A normalized bound $.00638$ in units of $\lambda$ suffices. The trace hypothesis is **open**. The [period comparison](WILSON_WINDING_MOMENTS.md#7-six-cube-propagation-and-an-endpoint-detail) concerns a fixed coupling on spatial sides at least six. Physical units and continuum existence require further estimates.

The first improvement from the [partial link estimate](WILSON_EDGE_REMOVALS.md) is a charge of $.013400$ in the neutral sector and $.000908$ in all other sectors combined, in normalized units, for products with small branching components. The union costs at most $.014257$. The second improvement is one more step of the [link detour calculation](WILSON_LINK_DETOURS.md), verified separately in §6.

## 2. Covering the directions

A branching component means one having a site of strand valence at least four. All other components in an admissible nonzero degree vector are simple fundamental polygons. For the latter statement a single doubled link at a valence-two site gives zero local invariant space. Work in components since Haar spaces on vertex-disjoint components factor.

Remove isolated fundamental squares. On every branching component of degree eight through eighteen use the full invariant space, with the following choice of basis at a single four-valent site with all other sites ordinary and all links fundamental. If one lobe is a square $p$ and the other is $Q$, use
$$
       X_p X_Q,\qquad
       \frac{2}{\sqrt3}\operatorname{Tr}(U'_p U_Q) ,
$$
where prime removes the scalar part. These are the [two orthonormal directions](WILSON_BRANCH_TRACE.md#51-a-single-four-valent-vertex). When both are squares the second uses two traceless factors since the first already has zero trace. For the **product** direction remove the square, leaving either the simple polygon $Q$ or no component when both are squares. Keep the removed squares in a spectator set. The remaining components are still vertex-disjoint. Each spectator avoids the links of all the remaining components and of all other spectators. It can share a vertex.

Here is a more explicit accounting of this operation. Charge each tensor product of basis elements according to its remaining components and its set of spectator faces. Distinct original degrees prescribe distinct link multiplicities. Within a given degree the spectator list and remaining factors determine the original feature, since at the removed one-vertex joins the choice was the product. A pair of touching squares here has a unique decomposition into simple cycles. The list is therefore needed only once for each choice of remaining directions. At a traceless direction alone one can use its own estimate or enlarge the bound to the full invariant space. For multiple components make such enlargements before the angular square bound. They are positive sums of extra columns.

* With **no** branching left, the simple polygon calculations already include the result. In the affected supports every additional touching square has just one join to its own polygon or to another spectator square. A simple cycle cannot change lobes there. Thus there is no ambiguity about which product decomposition is required. In particular at two sixes the [six-link calculation](WILSON_SIX_PAIRS.md) includes the full space on the sixes times the prescribed squares.
* With just **one** component left, if branching, use the previous [connected calculation](WILSON_EDGE_REMOVALS.md), or its earlier feature families. The extra squares removed from other components are vertex-disjoint from this component. For example at eight the doubled square is in the higher-representation family, the doubled hinge in the [shared-edge estimate](WILSON_EIGENVALUE_BUDGET.md#3-a-shared-edge-costs-very-little-extra), and the second touching-square direction in the single replacements. At degree twelve the marked two-six supports have their full space included. The connected estimates with alternative bases use the same compatible-square extensions as in [the accounting for chains](WILSON_BRANCH_TRACE.md#52-two-four-valent-vertices-and-fundamental-links). Extra spectator pairs with one vertex in common remain unaltered products in these extensions. In a single-replacement estimate the changed pair is distinguished, so different changed pairs have their separate terms.
* With **at least two** components left, including at least one branching component, pay the new price below. This includes the degree-eight components and the connected two-six components even when the component by itself would have been covered. No subtraction of previously covered directions from this new bound is necessary.

Equivalently these are inequalities of positive sums before the final eigenvalue comparison. Where a previous choice overlaps the new upper sum, charge the entire new space as above. This argument uses the full tilted bounds with spectator products. It does not assert the old estimate for a single component times squares covers that component times an arbitrary extra hexagon.

[Wave 130 §4](mass_gap_swarm_20261221/route_e_redteam/AUDIT_WAVE130_OPENAI_228_MH1H_MH4I_AND_BRANCH_PRODUCTS.md) also identified the cost of the degree-eight components. Here the doubled hinge is charged by the two-path inequality with the true maximum twelve for its squared feature. A low price for the two *centered* paths in a shared-edge calculation alone would omit the linear part of the feature. We use no estimate of $.0005$ for the uncentered hinges.

## 3. One dilation row and a price for all contacts

Fix one dilation row on the whole collection. On a branching component use the [partial integral and doubled-path formulas](WILSON_EDGE_REMOVALS.md#2-the-partial-integral) with the following conventions.

1. At degrees at most sixteen try the two recorded subsets and the full set. Use full activation at eighteen. At every degree include the whole-space pairing estimate. At an adjoint square the squared trace may instead be bounded by nine times its radial price. At a joined pair of squares the second direction can use the price $\tfrac{16}3D^2 B$ with both square faces deleted. This follows from $|\operatorname{Tr}(U'_p U'_q)|\le2|U'_p||U'_q|$ and the [two deletions](WILSON_BRANCH_TRACE.md#4-removing-an-outer-square-in-the-traceless-channel).
2. Use the one-square traceless alternative for a single join and the full doubled-path alternatives. On a three-cycle chain pay for the **whole space**. In particular do not reuse savings for directions available when that chain was the only component.
3. An individual component price excludes the common factor $\rho=1.080704/.967086$. Choose the compatible tilt only after taking the union. The factor $\rho$ is charged once per collection, independently of its size. Each deleted square has its own divisor $1+4u^6$ already included in $D$.

For simple polygons use the two-channel estimate of [the polygon insertion calculation](WILSON_POLYGON_INSERTIONS.md). Denote by $F$ an upper bound on both $f$ of the branching row and the squares of all consecutive angular ratios for the simple row. With the geometric majorant for long insertions take $F=1.122$ at row 30. A face meeting two different components can only have two opposite occupied sides. If both are active it adds one double contact. A branching side pays at most $f^{1/2}$ and a simple side at most $F^{1/2}$. A cross face touching an inactive side needs no charge. The price for a whole collection with $C$ cross faces is at most
$$
                     \rho F^C \prod_i v_i ,                          \tag{2}
$$
where $v_i$ are the isolated component prices on that row. This remains valid with mixed harmonic choices on deleted squares. The radial estimates use the same contact envelope at every harmonic. All the square deletions are within individual components. For several such deletions the same Cauchy–Schwarz estimate applies to a tuple of harmonic labels.

To see why the product is justified despite the interactions, apply the common spatial split and radial replacement of [the dilation](WILSON_LINK_DILATION.md#3-decoupling-all-active-links). The squared feature bound on one layer factors algebraically across components. The private temporal Gaussian integrations can be performed for every routing on every component. The remaining spatial Gaussian on a two-link face occurs in at most two of the link factors even across components. The same Cauchy–Schwarz step therefore gives the product with the actual contact degrees. The pressure comparison uses their joint face counts. It is this argument which gives (2), without probabilistic independence of the components.

## 4. The insertion estimate

Write $s$ for the number of old vertices, $J$ for the number of old faces containing just one occupied edge, and $j$ for the analogous number on the incoming component. These are counts on the **original** link sets. For a branching bin with $n$ strands, $m_i$ sites visited $i$ times and $a_i$ links used $i$ times,
$$
 s=n-\sum_{i\ge2}(i-1)m_i,\qquad
 J=4\left(n-\sum_{i\ge2}(i-1)a_i\right)-2n_2-3n_3-4n_4 .
$$
A uniform bound for any old union is $J\le4s$. Indeed if the axis counts at an occupied vertex are $a,b,c\in\{0,1,2\}$, then $2(a+b+c)\le4+ab+bc+ca$. The last three terms count corners. Summing gives $4|E|\le4s+T$ with $T$ the occupied corner count. A face contributes at most $2,3,4$ corners at the respective occupancies. Subtract these terms in the formula for $J$.

Use the [secant and incidence argument](WILSON_POLYGON_INSERTIONS.md#2-a-short-polygon-in-an-occupied-torus). For $M=\min(J,j)$ insertion relative to the component price costs at most
$$
          1-s/216+\frac{Jj}{2592}\frac{F^M-1}{M} ,                 \tag{3}
$$
omitting the second term for $M=0$. Only vertex disjointness and the opposite-incidence rule enter. Prices can be transported to every rotated and translated copy and averaged if there are ties. The insertion bound is uniform in the previous history. The bins used here are indexed by vertex count, single-face count, nonzero winding flag and branching flag. All four indices are invariant under the cubic group. Since a nonzero winding is kept as a flag only, we allow two or more such components to give **either** total flux class.

For two short components, insert the smaller vertex count last with the exact $J$ of the first. Divide by two for identical bins and take the cheapest common row per bin pair. For three or more short components, insert by decreasing vertex count. For a fixed row use $J\le4s$ in (3). Divide by the insertion number among the components of the same vertex count since they are counted in all orders. Keep the total vertex count, number of components, number of winding flags capped at two and whether any branching component has occurred. Take the minimum of the resulting bounds at each final state. Replacing $J$ by $4s$ is allowed by monotonicity of the secant slope.

For any long simple polygon use the [chord recurrence with old vertices](WILSON_POLYGON_INSERTIONS.md#3-long-polygons-have-a-uniform-insertion-bound). If $k$ edges join the new polygon to old vertices then $C\le k$ for its added cross count, even if the old vertices have high degree. Indeed each cross face uses two such edges, each used at most twice because at its **new** endpoint just two polygon edges are available. All old vertices are excluded for this insertion. The geometric argument and both initial inequalities are unchanged.

At row 30 let $a,b$ be the short sums containing at least one branching component with respectively no winding and some winding. Include single branching components here. Take $x,y$ to be the all-flux and neutral long insertion estimates before $\rho$. For one long polygon the additional cost before $\rho$ is at most $ay+bx$ for total neutrality, $(a+b)x$ without restriction. For two or more use $(a+b)x^2/(2-x)$ since $j!\ge2^{j-1}$ for $j\ge1$. This accounts for all collections of small branching components and arbitrary simple polygons.

## 5. Numerical charges

With the common factor included, the following are upper bounds in units of $10^{-12}$. Short here means degree at most eighteen per component. The third column of figures enters the neutral and nonzero upper bounds, but just once in the union.

| Short collection | No wind | One wind | At least two winds |
|---|---:|---:|---:|
| Branch and simple | 10232122147 | 551163140 | 11108125 |
| Two branching | 1255003901 | 64143640 | 1353538 |
| Three or more components including branching | 1862560361 | 204657948 | 10707937 |

The extra long-polygon charges are at most 26830740 in the same units for neutral and 63913612 for all. Combining them gives the three bounds in §1. The verifier uses 673 bins of components, 160- and 256-bit interval evaluations of the branching prices with upward rounding to $10^{-15}$, and integer upper arithmetic for insertion on a $10^{-60}$ mesh. In the final comparison put
$$
  x=.003045/3,\qquad
  y=.004484+.000908=.005392,\qquad
  D=.00146+.003352+.007614+.020470+.007968+.013400 .
$$
With $m=.12831$ and the [previous coefficients](WILSON_EDGE_REMOVALS.md#5-arithmetic), replace the large parenthesis there by $D+(.00905+.000876)/1.67219$. The resulting right side is still less than $.01030$. Thus the seven-step variant alone allows $.00905$ raw for the remaining class.

## 6. An eighth step

Apply [the same detour estimate](WILSON_LINK_DETOURS.md#5-integrating-the-history) at depth eight. There are 7646741157 visits at maximum depth, with undefined-behavior checks enabled. The [matrix and vector](data/wilson_link_detours_eight.json) give
$$
        \langle h,K_0 h\rangle\le .0111671112\,z \le .01120\,z .
$$
Keep the same eight square caps and parameters of [the unused-side comparison](WILSON_UNUSED_SIDES.md#5-one-sufficient-remainder-for-all-the-selected-graphs). Take
$$
       (p,q,r,t_Y,m)=(.000579,.005800,.002005,.010376,.12718).
$$
Insert $K_0,J_0,Y_0$ after degrees two, three and four respectively. Use slope $.15$ beyond degree eight. The verifier checks increasing square slopes through 648, the insertion positions and both cubic conditions at the thirteen vertices. The final two allowance fields in the detour record refer to the original component charges before the two latest changes. For the new charges the slope check is $2(x+y)+.000454+.012/1.67219<m$. Under the hypothesis of (1) failure would imply
$$
\begin{aligned}
 .01030\le{}&p\cdot.191773+q\cdot.034859+(m-q)\cdot.007890\\
       &+r\cdot.04667+(m-r)\cdot.005960+t_Y\cdot.012044+(m-t_Y)\cdot.002065\\
       &+m\left(D+\frac{.01067+.000876}{1.67219}\right)
        +3x^2+2xy+y^2<.01030 .
\end{aligned}
$$

~~~sh
python3 -B scripts/wilson_branch_products.py
python3 -B scripts/wilson_link_detours.py --eight
~~~

The component calculation was run using the saved enumeration streams of the earlier checks. The standalone program regenerates the enumerations. The Lean checks cover the corner count inequality, scalar estimates, the matrix rows, cubic vertices and final arithmetic. The analytic arguments, graph enumeration and interval replays are outside those checks.
