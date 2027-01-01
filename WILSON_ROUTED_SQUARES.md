# Removing four-step circuits before the trace bound

26 December 2026 (New York) · Proof for review · [Verifier](scripts/wilson_routed_squares.py) · [Record](data/wilson_routed_squares.json) · [Finite algebra](UnifiedTheory/Audit/WilsonRoutedSquares.lean)

## 1. The resulting test

Use the four-dimensional Wilson $SU(2)$ model at $b=1.020$ and a spatial torus $6^3$. We refine the [adjoint calculation](WILSON_ADJOINT_DETOURS.md). At a prescribed list of link multiplicities $k$, also specify pairings of labelled strand ends at each vertex. This gives a positive decomposition of the trace. Remove every four-step circuit whose four links are each used just once in the list. The removed squares can touch other circuits at **any number of vertices**. Call the remaining degree vector $j$, with $N=\sum_e j_e$. These removals leave no further such circuit since all removed links were singles.

Use $R[L,M)$ for the following sum in units of $\lambda=\ell_0^2/Z_2$. In each degree vector $j$ with $L\le N<M$, require a connected component of degree at least 22 which has a site with at least four strand ends. Include the pairings with **no** removable circuit. Multiply by compatible square products as in §2, allowing all subsets off the occupied links. Take the diagonal trace on these weighted columns, without centering. In the notation of [the compressed transfer](WILSON_EIGENVALUE_BUDGET.md#2-scaling-the-actual-compression), a function $F$ with coefficient $d$ contributes $d\langle F,T_\mu F\rangle/\ell_0^2$. The new sufficient test is
$$
 \boxed{R[22,70)\le .01802
          \quad\Longrightarrow\quad U(4;6^3)<.01030
          \quad\Longrightarrow\quad g_{\rm lattice}\ge .0102.}                 \tag{1}
$$
Other choices include $R[22,60)\le .01679$ or $R[22,44)\le .00265$. Each displayed remainder hypothesis is **open**. The estimate on $N\ge70$ used in (1) covers arbitrarily large degrees. It does not require a cutoff on the original degrees. The final implication is the [period comparison](WILSON_WINDING_MOMENTS.md#7-six-cube-propagation-and-an-endpoint-detail) on spatial periods at least six. This would be a result at fixed lattice spacing. The continuum problem remains open.

## 2. Extracting the squares in a positive decomposition

Write $m_v$ for half the number of ends and $D(m)=2^m/(m+1)!$. For each $k$ of even strand valence at every vertex, use the [Haar pairing identity](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/fourlink/path.md#2-vertex-integrals-and-a-positive-bound) **before** Jensen's inequality. On $2m$ ends the singlet projection is the sum of the outer products of the unnormalized alternating pair tensors divided by $(m+1)!$. This follows by integrating a quaternion with two independent standard complex Gaussian coordinates. Wick pairing gives the alternating tensors and the radial moment is $(m+1)!$. Embed a link of degree $k_e$ by the symmetric power in $k_e$ copies of the fundamental. In a pairing $\pi$ let $F_{k,\pi}$ be the scalar contraction with the embedded link matrices, including their symmetrizers. Use the alternating tensors with entries $0,\pm1$. Omit pairings joining ends from the same link, which vanish by symmetry. Odd valences have no invariant vectors.

For any real linear reading $B$ on the features in this degree, the sum of the squared readings on a Haar orthonormal basis is
$$
  \prod_e (k_e+1) \prod_v\frac1{(m_v+1)!}
                         \sum_\pi B(F_{k,\pi})^2 .                         \tag{2}
$$
Indeed the full evaluation tensor has the link factors $\sqrt{k_e+1}$ by Schur orthogonality. Project the tensor of readings at the vertices by the Haar formula. This proves (2) also for readings after the square root of the transfer and a common projection. Multiply (2) by the electric price $\prod_e c_{k_e}(b)$ with $c_i=I_{i+1}/I_1$.

All four-step cyclically nonreversing words are elementary squares on this torus. If $S_0$ is the set of removed squares, then up to sign
$$
                 F_{k,\pi}=X_{S_0} F_{j,\pi'},\qquad
                 X_S=\prod_{p\in S}\operatorname{Tr}U_p .
$$
There is no nontrivial symmetrizer on the removed links. For prescribed $j,\pi',S_0$ the old $k,\pi$ are determined. Distinct words in $S_0$ avoid each other's links and all links of $j$. The price for this term relative to (2) on $j,\pi'$ is
$$
           w^{|S_0|}\prod_v\frac{D(m_v(j)+q_v^0)}{D(m_v(j))},
       \qquad w=c_1(b)^4,\qquad q_v^0=|\{p\in S_0:v\in p\}|.             \tag{3}
$$
Here the factors of two from the deleted links have been distributed over visits. Each quotient is at most one.

If $j$ contains a branching component of degree at least 22, stop here. Bound the quotients by one. In $R$ take the prefactor of (2) on $j$ times its electric price, with each indicated square of a reading replaced in trace by the diagonal form on $F_{j,\pi'}X_S$ with weight $w^{|S|}$. The enlarged $S$ ranges over all subsets of faces avoiding the links of $j$. Such enlargements are positive, including when the faces of $S$ overlap. This describes exactly the $R$ of §1. It is also valid to use the smaller sum over link-disjoint $S$. The estimates below allow the larger one.

## 3. Avoiding duplicate charges on small components

There is an issue with simply bounding the quotients in (3) by one on **all** components. Some of the [existing charges](WILSON_BRANCH_PRODUCTS.md#2-covering-the-directions) use a second way of moving squares into the products. We prove that their original allowances still suffice. In this section all branching components of $j$ have degree at most 20. There is no bound on simple polygon lengths other than the torus geometry.

At a join of two simple lobes with four fundamental ends, let $P$ be the orthogonal product channel joining each lobe to itself, and $Q=I-P$ the remaining channel. These are the [trace product and traceless directions](WILSON_BRANCH_TRACE.md#51-a-single-four-valent-vertex). In the local Haar frame the direct matching contributes $(2/3)P$. Indeed its tensor has squared norm four and the divisor is $3!=6$. The other two matchings together contribute $(1/3)P+Q$. We call the latter choice crossed. The calculation acts independently at each join, as the Haar feature space is isometric to the tensor product of its local invariant spaces. These identities hold after any common reading. On the configurations where we use them, the restriction against removable circuits depends only on direct versus crossed at each join. Every elementary square there is a lobe in a unique decomposition into simple cycles and occurs as a separate circuit exactly when all its joins are direct.

Use the following deterministic splitting of the residual frame.

* On a single four-valent join of simple lobes with all other sites ordinary and with at least one lobe a square, split into $P,Q$. In $P$ move each square lobe to the spectators. In $Q$ keep the direction. Apply this rule separately on all such components.
* If the remaining graph is just a three-cycle chain at degree 12 or 14 in [the chain estimate](WILSON_BRANCH_TRACE.md#52-two-four-valent-vertices-and-fundamental-links), use $P,Q$ independently at the two joins. Move every square with product channel at all its joins. At degree 12 this leaves the empty graph, a touching pair in $Q$, or the double replacement. At 14 it leaves a hexagon, a square and hexagon joined in $Q$, the double replacement, or the single replacement of two squares still multiplied by a hexagon. The last case is the separate term of (5) in that estimate. Keep the hexagon with this pair. On a chain in a mixed collection the original mixed estimate pays for the full space.
* All other components can use their entire local spaces. Restrictions on those frames only remove positive summands. In particular a simple isolated fundamental square cannot occur at this stage.

Denote the squares moved by this splitting by $S_1$, write $K$ for the final graph and $S=S_0\cup S_1$. Call a join **marked** if it involves a member of $S_1$ and was crossed. Each square of $S_1$ must occur at a mark. Otherwise it would already have been removed in §2. At a mark record the square in $S_1$ meeting the remaining graph, or the unordered pair in $S_1$ meeting one another there.

Fix $K,S$. The marks identify $S_1$ by union, hence also $S_0$ and $j$. At a site let $m=m_v(K)$ and let $q,r$ count the squares through it in $S,S_1$ respectively. The old coefficient from (3) is $D(m+q)/D(m+r)$. At a join of a second-stage square we have $(m,r)=(1,1)$ or $(0,2)$. Its product channel has weight $2/3$ if direct and $1/3$ if crossed. Therefore relative to $D(m+q)/D(m)$ this costs one if direct and $1/2$ at a mark. Elsewhere either $r=0$ or $(m,r)=(0,1)$, giving the same formula with no mark. The product directions are unit tensor products of the remaining features and the square traces. This uses disjoint **links**, even when the factors have common vertices.

For fixed marks the choices at joins involving $S_1$ are prescribed. On all remaining joins one may sum the compatible direct and crossed contributions, retaining only the orthogonal channels charged at that final graph. Their sum is dominated by the projection on those channels, by the local frame identities. There is no residual multiplicity of a channel here. Knowing the old graph, moved lobes, and remaining channel choices determines the splitting, and the unspecified matching choices are being summed as one frame. This also applies to the chain when one outer square has been moved and the other join is retained in $Q$.

The total coefficient relative to the old price for $K$ with $w^{|S|}$ is thus bounded by a product over sites of
$$
 \frac{D(m+q)}{D(m)}
 \left(1+\frac12\left(\mathbf1_{m=1}q+\mathbf1_{m=0}\binom q2\right)\right)
 \ \le\ 1.                                                            \tag{4}
$$
Indeed at most one mark occurs at a site. We enlarged to all independent choices of the recorded singleton or pair. For $m=0$ the values at $q=0,1,2,3$ are $1,1,1,5/6$, and for $m=1$ they are $1,1,2/3,1/3$. At $m\ge2$ use monotonicity. There are only six incident links so $q\le3$. Crucially (4) pays also for the terms with no second stage.


Here is how to apply the existing bounds following (4). They bound the **expanded positive families**, so they do not require the new representation to be a basis.

1. With only simple polygons left, use the [individual polygons](WILSON_CHORD_WALKS.md), [pairs of sixes](WILSON_SIX_PAIRS.md) and [polygon products](WILSON_POLYGON_INSERTIONS.md). The empty graph uses all square subsets. Each single polygon allows all subsets avoiding its links. A connected pair of sixes selected in the connected census is covered by the full invariant space on the pair with those same products. If several pair labels are possible take one. The estimate summed over labels already includes it. For non-touching pairs with the empty coordinate retained, the full rotation includes every subset off the pair.
2. For one branching component the [degree-eight computation](WILSON_EIGENVALUE_BUDGET.md#3-a-shared-edge-costs-very-little-extra) includes the touching direction for each of the 6480 pairs with every required $S$. A doubled hinge has a unique central link and two defining faces $p,q$. Its extra square column has $p,q$ as the unique pair sharing a link and so is still used at most once. The accompanying hexagon with the same $S$ is available, with ordinary Young comparison on a hexagon where no hinge is included. The higher spin square also admits every such product. Use the [degree-ten](WILSON_ADJOINT_DETOURS.md) and [remaining connected](WILSON_SHORTEST_RETURNS.md) estimates at higher degrees. Their special bases need only the retained directions described above. When a full-space cost is smaller, it bounds the retained subspace as well. All of these estimates take compatible square subsets on the entire torus.
3. In the mixed estimates the only other overlapping square allocation needed is the [polygon times a hinge](WILSON_SHORTEST_RETURNS.md#5-multiplying-a-simple-polygon-by-a-rung). Its column has a distinguished polygon and a subset with a unique shared-link pair, which again determines the source. All other mixed charges allow arbitrary compatible $S$ by positive subset enlargement. In applying the paid bounds on larger ordinary components, the restriction to the $Q$ channel, where used, can only lower a full-space bound.

These uses never require a second copy of a column at the same base and subset. The extra terms used in an enlargement are actual upper bounds even if there is another label for the same link support. Square factors do not change the winding parity.

## 4. A local estimate for the remaining pairings

For a given $j$ in §1 the restricted version of [the pairing inequality](WILSON_BRANCH_TRACE.md#3-bounding-a-routing) applies. In the Jensen step the permutations of repeated strands leave the restriction invariant. Indeed no link of multiplicity greater than one can belong to a removable circuit. Such circuits are determined solely by matches between single ends. Thus we can use the sum over just the specified pairings in that inequality.

Use the [Gaussian dilation](WILSON_LINK_DILATION.md) with $\ell=1.015$, as in [Route D, Hunt 4J §2](mass_gap_swarm_20261221/route_d_rg_bridge/MECHANISM_HUNT4J_3D_K0_CRUSH_AND_OMEGA_CLOSE.md). Take
$$
 \begin{gathered}
 W=.149742245,\quad f=1.058137965,\quad t=.967413,\\
 a=1.064844,\quad \beta=1.090420,\quad e_*=1.246,\quad s=1.0006 .
 \end{gathered}
$$
The price before $\rho=1.080704/.967086$ per list has factors $W^N f^{n_2}g^{n_3}h^{n_4}$, $D(m_v)$ per vertex, and $(1+3t^{s(L)})$ per circuit, where $s(L)$ counts its singly occupied traversals. Here $n_i$ counts faces meeting $i$ distinct links of $j$. Use the [positive walk expansion](WILSON_OCCUPIED_TAIL.md#2-positive-walk-bound) to express this as a sum over ordered lists of $b'$ rooted oriented cyclically nonreversing closed words. Divide by $b'!\prod_L (2|L|)$ and multiply by $\prod_i j_i!$ for labellings on links $i$. This argument uses labelled strands before removing the roots, so periodic words also have the correct weights.

Replace each angular factor by $(1+3t^{|L|})t^{s(L)-|L|}$. The remaining link multiplier, including the factorial just obtained and this angular loss, is one at $k=j_i=1$ and for $k\ge2$ at most
$$
 \eta(k)=\frac{(k+1)!\,c_k(b)}{(2Wt)^k}
        \max_{0\le d\le4}\frac{\exp(A_0+d\Delta)}{f^{d/2}}\,D_k^{\rm rad}
   \ \le\ e_*^{k-1}.                                                   \tag{5}
$$
Here $A_0,\Delta$ and $D_k^{\rm rad}$ are the partition exponents and squared radial suprema from §§4–5 of the dilation. For $k\ge3$ use the geometric majorant $x r^k$ there. The verifier checks $\eta(2)<1.234$, $\eta(3)<1.497$ with this choice and growth at most $br/(4Wt)<1.246$ from three on, by the positive Bessel series. It also checks the angular prices $a_d\le W f^{d/2}, b_d\le tW f^{d/2}$ and
$$
                    g\le f^{3/2}a^2,\qquad h\le f^2 a^4\beta.
$$
The spatial and temporal envelope parameters are included in the verifier. In particular it reruns the interpolation checks, including the tails, at this dilation.

Let $E$ count distinct occupied links. Counting their four incident faces gives
$$
       f^{n_2}g^{n_3}h^{n_4}\le f^{2E}a^{2n_3+4n_4}\beta^{n_4}.
$$
Charge $a$ for each corner of a three- or four-side face. At a site of $d$ distinct links with $c$ perpendicular pairs this uses at most $c$ powers. The following table gives upper exponents $p$ of $\beta$ using those $c$ powers.

| Distinct links $d$ | Corners $c$ | Full face charge $p$ |
|---:|---:|---:|
| 2 straight | 0 | 0 |
| 2 turning | 1 | $1/4$ if $m\ge2$, otherwise 0 |
| 3 | 2 or 3 | 1 |
| 4 | 4 or 5 | $5/3$ |
| 5 | 8 | $8/3$ |
| 6 | 12 | 4 |

For completeness, a full face with all vertices of degree two is an entire component, uniformly multiply occupied because the two incident multiplicities must agree and a single traversal would be removable. For other full faces split the unit equally among vertices with $d\ge3$. Use the argument of Route D. At the given vertex enumerate subsets of its perpendicular pairs as full faces. If one link belongs to two of these, its other endpoint has at least three distinct links. So for a pair $i,j$ its share is at most $(1+b_i+b_j)^{-1}$ where $b_i$ indicates that link $i$ belongs to at least two. Summing and checking all subsets gives the table except at $d=4$.

To obtain the improvement at four, the only subsets giving more than $5/3$ are **two disjoint pairs**. If either square has another high vertex the total share is at most $3/2$. Otherwise all the other vertices of both squares have degree two. At the join every corner between the two squares then has just two sides occupied on that face. In fact the continuation at either neighboring vertex is already prescribed by its own square. Thus $c-2$ corner powers are unused, and $\beta^{1/3}\le a^{c-2}$ covers the difference.

Write $u_v$ for the number of turns made at the vertex by the pairing. For $m=1$ the site costs at most $Wf^2a$ at a turn and $Wf^2s$ for a straight pass. For $m\ge2$ use
$$
 D(m) f^{d-2m} a^{c-u_v}s^{u_v-m}\beta^p\,e_*^{m-d/2}
 \ \le\ \begin{cases}
 .83^{m-1}&d<2m,\\
 1&d=2m .
 \end{cases}                                                         \tag{6}
$$
The exponent of $e_*$ splits (5) equally over endpoints. To check (6), take $u_v=0$ except for the following lower bounds. At $(d,m)=(3,2)$ at least $c-1$ turns occur. At $(4,2)$ with $c=5$ there must be a turn. At $(5,3)$ there is a singly represented axis and hence a turn. Use twelfth powers and rational arithmetic for $2\le m\le99$. Above this the ratio on increasing $m$ is $2e_*/((m+2) f^2s)<.83$.

Consequently a word of length $l$ and $T$ turns may be charged
$$
               (1+3t^l) w_s^{l-T} w_t^T,\qquad
               w_s=.167761,\quad w_t=.178532 ,                            \tag{7}
$$
with the list divisors as before. Moreover we may charge a discount $q=.83$ per extra visit at a site with a repeated link. No independence of the words is assumed.


## 5. Counting the attached squares

The point of (2)–(4) is that **every four-step word still in the list shares a link with another word**. This includes arbitrary higher link multiplicities. Each square has eight rooted oriented descriptions cancelling its own divisor. Set
$$
                 z_4=(1+3t^4)w_t^4,\qquad r_4=q^2 z_4 .
$$
Call all words of length at least six long. Temporarily distinguish all occurrences by labels, including identical squares. Connect a pair involving a square when the two share a link. Grow a breadth-first forest from all long words. In a component without long words, take the least square label as root. Such a component has at least two squares. Each square other than a root shares a link with its parent. On exposing the words in this order both endpoints are old and have a repeated link. Each such child therefore earns a factor $q^2$ in (6), also for siblings using the same link.

A square is in the closed link neighborhood of at most 13 squares including itself, since each of four links has three other incident squares. For a square which has a parent, at most nine choices remain for each of its children. All four possibilities through one shared link with the parent would already be at a smaller distance. For a long root of length $l$ with $T$ turns at most $4l-T$ distinct squares touch its links. To see this, keep each occurrence of an edge in each incident face separately. For a fixed face join occurrences consecutive around the word when they make a corner of that face. These graphs are unions of paths, unless the whole word lies in one square. In that exception the cyclic nonreversal forces repeated turns around the same square. The path argument can lose one in the exceptional case, but each individual edge is then repeated and the other incident faces give more than one duplicate among unjoined occurrences. Thus in total the $4l$ incidences lose at least $T$ to duplication. Explicitly in the exception there are 13 choices and $4l-T=3l\ge24$.

For $k\ge1$ labelled child vertices in a tree with first choices bounded by $p$ and subsequent choices by nine, the bound including all labelled trees is
$$
                 A(p,k)=p(p+9k)^{k-1},\qquad A(p,0)=1.
$$
In the Prüfer sequence the number of occurrences of the root is its degree minus one, while every other occurrence counts a child of its letter. Multiply by $p$ and sum independent letter weights over the $k-1$ positions. This counts an upper bound even if different trees represent the same list.

Let $B_n$ record the groups of total degree $n$ in the forest, with eight entries for the possible winding parities. Represent parity by the lifted displacement divided by six modulo two. Add the following.

* For $j\ge2$ free squares in a connected group, add $648 z_4 r_4^{j-1} A(13,j-1)/j!$ to the neutral entry at $4j$.
* For each rooted directed long word with the price (7) divided by $2l$, add this price times $r_4^k A(4l-T,k)/k!$ at $l+4k$ in the word's parity. Bound $A(4l-T,k)$ by its secant between $T=0,l$. The polynomial has nonnegative coefficients in the first argument and is convex there. Cyclic rotation of the words makes the $T/l$ coefficient sum exactly the contribution with a turn at the last transition. Use the complementary straight sum for the other endpoint. This identity applies after summing over start arcs, since root and orientation are still recorded.

In the second item the verifier fixes the initial arc to be in the first positive direction at zero and multiplies by 1296. This works with the **number** of nonzero parity coordinates fixed, by cubic symmetry. Divide among parities of this size equally. Use a torus of side twelve to calculate the sums, wrapping at multiples of twelve even for self-intersections. The parity sectors summed together agree with a second calculation directly on the six-torus. At unit weights all integers agree with the [quadratic recurrence](WILSON_OCCUPIED_TAIL.md#6-checks-and-entire-tail) for nonreversing walks.

Combine the groups by exponentiation, with convolution $\star$ under bitwise exclusive-or. Thus $E_0$ is a unit mass at zero and
$$
                 n E_n=\sum_{h=1}^n h B_h\star E_{n-h}.
$$
Indeed the unordered division of the distinct labels into groups cancels the original factorial up to the factorial of the groups and the within-group divisors. In a group with a long root its choice cancels the corresponding factor leaving $1/k!$. In a free group its first label was prescribed. All weights are positive. The verifier stores upper bounds on $B_n,E_n$ in units $10^{-24}$ and rounds upwards at the contributions and recurrence. Entries in the record are for one sector of each size. Only even lengths occur.

## 6. Infinite part and test

Here are details for the part above degree 298. Take $z=1.075$, $Y=.004$. The series for a subtree beginning at a child square evaluated at $z$ is bounded by $Y$. Indeed its iteration from zero has update $r_4 z^4\exp(9Y)$ bounded by $Y$ using $\exp(u)\le 1/(1-u)$ for $0\le u<1$. Overcount by allowing the root of a free group to be distinguished arbitrarily. Those groups cost at most
$$
             648 z_4 z^4\,13Y/(1-13Y) < .175 .
$$
For all groups with a long root use $4l$ initial choices and set $r=5w_t z/(1-4Y)<.975213$. With $C_l$ the directed nonreversing trace count, the bound is
$$
              \sum_{l\ge6}\frac{C_l}{5^l}
                       \frac{(1+3t^l)r^l}{2l}.
$$
Through 40 this is less than $2.705$, and above it less than $.313$, using $C_l/5^l\le 2+1296(4/5)^{42}$ on even $l\ge42$. The exponent is less than four. Hence the sum from degree 300 on is bounded before $\rho$ by $3^4/z^{300}<3.1\cdot10^{-8}$. This bound also covers the secant enlargement since it used the larger endpoint throughout.

For a cutoff $L$ write $b_i$ for the normalized bound from $L$ on for **one sector** of $i$ odd axes. We allow all remaining words, dropping the requirement of a large branching component for this upper bound. Some results, rounded upwards in the four columns, are as follows. The allowances in the last column use the unrounded entries in the record, rounded down there to billionths.

| $L$ | $b_0$ | $b_1$ | $b_2$ | $b_3$ | Sufficient upper bound on $R[22,L)$ |
|---:|---:|---:|---:|---:|---:|
| 44 | .013482722 | .006902688 | .003728901 | .002141037 | .00265 |
| 50 | .005853520 | .003466234 | .002133787 | .001369435 | .01177 |
| 60 | .001495646 | .001064525 | .000773975 | .000574959 | .01679 |
| 64 | .000876507 | .000659985 | .000505149 | .000392985 | .01749 |
| 70 | .000398285 | .000321378 | .000262128 | .000216068 | .01802 |
| 80 | .000110426 | .000096760 | .000085212 | .000075410 | .01834 |

To see the criterion, retain the [adjoint cubic comparison](WILSON_ADJOINT_DETOURS.md#6-resulting-comparison) with $m=.131970$, $x=.003045/3$, $y=.005565$. The square, polygon and branching estimates in its table still apply by §3. We have replaced the old raw tail from degree 200 as well, so may use $.01847<.01795+.000876/1.67219$ as the total normalized allowance. The nonzero sectors each have squared norm bounded by the square of the trace. There are three one-axis sectors of known cost $x$ each. The other previously charged nonzero terms total at most $y$, except for the higher-spin allowance included in the linear charge. Thus with $B=\max_{i>0}b_i$ the increase over the old $3x^2+2xy+y^2$ is bounded by
$$
                   6xb_1+2yB+3b_1^2+3b_2^2+b_3^2 .
$$
For any proposed allowance $A$ in the last column, $2(x+y+B)+.000454+A<m$. This pays for higher spins and all further nonzero-sector contributions at slope $m$ as in [the flux argument](WILSON_EIGENVALUE_BUDGET.md#6-a-cubic-inequality-and-the-flux-split). The remaining arithmetic is
$$
       m(A+b_0)+6xb_1+2yB+3b_1^2+3b_2^2+b_3^2 < .01847\,m .
$$
This proves the sufficient tests.

~~~sh
python3 -B scripts/wilson_routed_squares.py
~~~

The dilation rows are checked at both 160 and 256 bits. The [Lean checks](UnifiedTheory/Audit/WilsonRoutedSquares.lean) include (4) and its finite product, the secant power inequality and scalar arithmetic for (1). The projection, geometry, counting and numerical verification remain separate arguments.

