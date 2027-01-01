# Joint information across a Wilson slab with shared spatial walls

[Local cut estimates](WILSON_CUT_LOCALITY.md) · [Refined chart](WILSON_REFINED_CHART.md) · [Complete-cut formula](WILSON_AVERAGE_CUT.md#1-what-to-measure) · [Finite checks](scripts/wilson_joint_cut.py) · [Record](data/wilson_joint_cut.json)

In the [first tiling estimate](WILSON_CUT_LOCALITY.md#6-a-full-cut-and-separated-receivers), a box of side $L$ paid for order $L^2$ independent locations near its spatial walls. Here we reveal alternating strips in each spatial direction. The strips revealed first extend a little farther in time and in any still padded direction. When we reveal a gap, both of its new walls are known. A reflection of the **unexplained additive curl** through the known walls removes the area cost. Each final box costs $O(\log^4 L)$ nats, even if the observation extends up to all six spatial walls.

## 1. Result and scope

Use the ordinary periodic isotropic four-dimensional $SU(2)$ Wilson law with coefficient $b$ multiplying $1-\operatorname{Re}U_f$ for each unoriented plaquette, product probability Haar on positive links, and all four periods at least $b$. Write $n_1,n_2,n_3$ for the spatial periods, $V=n_1 n_2 n_3$ and use ticks throughout. For sufficiently large integer $L$ assume
$$
      L^{10}/b\le\varepsilon^2,\qquad b\le L^{20},
      \qquad \lambda=L^5/\sqrt b
$$
with a sufficiently small absolute $\varepsilon$. Let $A$ consist of **all links** in the closed slab $[-L,L]$ with full spatial periods. Write $F$ for all links outside the interior of the larger slab $[-65L,65L]$, including the spatial links on its two end cuts. An interior edge has at least one strictly interior endpoint. Then
$$
             \boxed{\displaystyle I(A;F)
                       \le C\,\frac{V}{L^3}\log^4 L .}             \tag{1}
$$
This also bounds $I(A;B\mid D)$ for any two records $B,D$ of $F$, by the chain rule. At $L=\lfloor c_0 b^{1/10}\rfloor$ with small fixed $c_0>0$, the two complete opposite spatial cuts $X,Y$ of an even time period satisfy
$$
    -2\log\|M_{XY}\|_4\le I(X;Y)\le C V b^{-3/10}\log^4 b .       \tag{2}
$$
Here $M$ has kernel the pointwise square root of the joint density, the norm is Schatten, and the first inequality follows by [testing against marginal square roots](WILSON_AVERAGE_CUT.md#1-what-to-measure). The hypotheses on $L$ hold eventually for this choice.

The new estimate concerns local conditional information, including the full slab and its exterior. For just a long-clock thermal trace on even spatial cubes, [the thermal comparison (1)](WILSON_LARGE_VOLUME_THERMAL.md#1-claims-for-review) gives a stronger power of $b$ under its assumptions. The right side in (2) is still extensive. It supplies no bounded physical-size cost or mass gap.

## 2. A local estimate with prescribed walls

Let $Q$ be an embedded coordinate box with four edge lengths in $[L,800L]$. In some subset of the spatial axes prescribe the two opposite boundary faces of $Q$. Write $H$ for the raw links lying on these prescribed walls, including the time links there, and $F_Q$ for all links outside the interior of $Q$. In the other axes, including time, leave an interval of at least $L$ ticks between each end of the observation and the corresponding wall. More precisely let $T$ be a subrectangle spanning $Q$ in the prescribed axes and having that padding in the others. Denote the links contained in it by $A_T$.

For **any** history $D$ determined by $F_Q$ from which $H$ is known,
$$
             I(A_T;F_Q\mid D)\le C\log^4 L .                      \tag{3}
$$
We prove more. There is a code $J$ determined by $F_Q$ with
$$
 \log|\operatorname{range}J|\le C\log^4 L,\qquad
 I(A_T;F_Q\mid D,J)\le C e_L,\qquad
 e_L=\begin{cases}
    (\lambda\log L)^2+L^{-12},&\lambda\log L\le1,\\
    \log L,&\lambda\log L>1 .
 \end{cases}                                                       \tag{4}
$$
These are averaged conditional informations in the original Wilson law. There is no uniform assertion for every fixed assignment of the wall links. Adding the entropy of $J$ proves (3). We first show how (3) gives (1).

## 3. Revealing alternate strips

A parent domain has $d$ still periodic spatial axes. Each bounded axis is either prescribed with the observation spanning the whole interval, or padded with the observation at least $r_d=4^d L$ from both ends. Time is always padded. Its history comprises exterior links or their functions and determines every prescribed wall. The receiver consists of exterior data. At the root use the two slabs in §1, with $d=3$ and empty history.

Split one periodic axis into consecutive closed intervals with common endpoints, alternating first intervals and gaps, each of length between $4r_d$ and $8r_d$. This is possible by taking $2\lfloor n_i/(8r_d)\rfloor$ intervals of nearly equal integer lengths. The periods are sufficiently large. All observations below contain the links with both endpoints in their stated regions.

* For each first interval use a domain enlarged by $r_d$ at each end of that interval. Keep the other parent domain intervals. Observe the first interval itself, **enlarging the parent observation by $r_d/2$ at both ends in every previously padded axis**. Keep prescribed and periodic axes unchanged. In this child the split axis is padded, and all padded margins are at least $r_{d-1}$. Observe these first records successively. Each earlier first record lies outside the new interior because the intervening gap is at least $4r_d$.
* For each gap use the gap itself as the new domain interval. In previously padded axes take as domain the enlarged observation intervals just used in the first records. Keep the prescribed and periodic axes unchanged. Observe the gap with the original parent observation intervals in the other directions. The split axis is now prescribed. Both its full walls are known from the adjacent first records, including all tangential links out to the new domain ends. Previously prescribed walls remain known on restriction. Earlier records only meet this child on its boundary or outside it, and the padded margins are at least $r_{d-1}$.

The union of these child observations contains the parent observation. In particular a unit link across an interval endpoint lies in one of the two closed intervals. The original receiver and history are exterior to each child. Enlarge the observed record, apply the entropy chain rule in the above order and then apply the same argument to each conditional information, keeping the preceding **child records** as history. When recursing on an individual term, its further enlargements are local to that bound. They are never added to the history of a sibling.

After three splits the domains are boxes as in §2. Indeed the new interval lengths are at most $10r_3$, the original time length is $130L$, and any later narrowing of a padded axis still leaves at least $L$ of padding on both sides. Prescribed intervals have length at least $4L$. There are at most $CV/L^3$ leaves by the interval counts. Applying (3) proves (1).

More precisely, at each leaf with inherited history $D_i$ the chain rule allows the payment $I(J_i;F\mid D_i)$ plus a residual at most $C e_L$ by (4). Thus the sum of residuals is at most $C(V/L^3)e_L$. This uses a separate conditional comparison at each leaf. It does **not** claim small information given the simultaneous collection of all codes. The latter conditioning can reveal interior data from a different leaf.

## 4. Rectangular charts and the choice of frame

We supply the details of the local proof. Write $W$ for all boundary links of $Q$. The conditional law of the interior given $F_Q$ depends only on $W$, since a plaquette touching an interior edge lies in $Q$. We use the scaled logs $U_e=\exp(x_e/\sqrt b)$ after setting a boundary tree and an interior forest to identity, as in [the affine chart (3)](WILSON_HARMONIC_TAIL.md#3-the-uniform-chart-and-the-conditional-integral),
$$
       x=x_*+Yz,\qquad dx=r+z,\qquad r\perp\mathcal D,\quad
       z\in\mathcal D .
$$
Here $d$ is the additive curl, $\mathcal D$ the curls of zero-boundary arrays with all three colors, and $Y$ the zero-boundary primitive vanishing on the forest. The reference $\gamma$ is standard Gaussian on $\mathcal D$. The boundary frame acts by $U_{vw}\mapsto g_v U_{vw} g_w^{-1}$. Undoing the gauge uses $g_v^{-1}$ at the tail and $g_w$ at the head. At strictly interior vertices the $g_v$ used to undo the gauge are independent Haar, independent of the gauge-fixed field.

**Boundary tree.** List all eight facets by opposite pairs with the prescribed pairs first. Assign each boundary vertex to its first incident facet. Each part is a rectangular grid in that facet, excluding the endpoints along the earlier pairs of axes. Put a coordinate tree on each part, and connect the trees by a spanning tree of their adjacency graph using one joining edge per tree adjacency. The graph is connected since the boundary is connected. A root path consists of a bounded number of monotone pieces. On each prescribed part only one frame value is needed in addition to $H$ to determine the frames everywhere in that part. Indeed all internal tree links of this part belong to $H$. There are at most six such values.

**Interior forest.** With prescribed walls use vertical descent along one prescribed axis from every strictly interior vertex to the lower wall. Without prescribed walls use time as height and the [patch forest](WILSON_CUT_LOCALITY.md#2-tree-for-a-large-cut-patch) at the bottom height of $T$, on its full spatial base. Thus all vertices of $T$ are joined inside $T$ by vertical columns and its bottom coordinate tree. In both cases
$$
 \|\operatorname{row}_e Y\|\le C\sqrt L,\qquad
 \|Y\|_{\rm HS}\le CL^{5/2},\qquad \|Y\|_{\rm op}\le CL^2 .         \tag{5}
$$
The first bound and its group version follow by [loop contraction (2)](WILSON_HARMONIC_TAIL.md#2-a-tree-estimate-with-a-square-root-loss). That argument allows a bounded number of monotone pieces. For clarity on rectangles, interpolate to a uniform random vertex by flooring the same fractional contraction with the longest side as the step count. Successive displacements are at most one per coordinate. The probability for the image of one vertex to hit a bounded neighborhood at step $k$ is at most $C(1+k)^{-4}$ by bounded aspect. Only $C(1+k)$ vertices of the tree word are within the possible displacement of that neighborhood. The expected square multiplicity therefore has sup norm $C(1+k)^{-3}$ and total sum $CL$, giving a summable $\ell^2$ cost $C\sqrt L(1+k)^{-3/2}$. Counting rows gives the Hilbert–Schmidt bound. For the operator bound the unmodified forest uses vertical partial sums except on $O(L^3)$ rows. For the patch modification, horizontal entries above the base use additional sums on the bottom coordinate tree. The row and column absolute sums for these face sums are $CL,CL^3$ as in [the cut estimate (3)](WILSON_CUT_LOCALITY.md#2-tree-for-a-large-cut-patch). The remaining $O(L^3)$ exceptional rows, including column interfaces, cost at most $CL^2$ by their row norms.

**Chart estimates.** Outside boundary data of probability $e^{-cL^2}$ or less, we have
$$
 \|r\|\le CL^{3/2},\qquad \|x_*\|_\infty\le CL^{3/2}.
$$
At such regular boundaries the ball $\mathcal B=\{\|z\|\le K_0 L^2\}$ has omitted conditional probability at most $e^{-cL^4}$ for a suitable fixed $K_0$. The retained normalized density $p_W$ against $\gamma$ satisfies
$$
                         D_{\rm KL}(p_W\gamma\|\gamma)\le C e_L . \tag{6}
$$
Here and below a constant $c>0$ in a tail may decrease. We detail the passage from the [cut proof §3](WILSON_CUT_LOCALITY.md#3-boundary-events-and-the-normalized-chart-cost) to these rectangles.

1. If the side lengths are $q_i$ and $v_Q=\prod q_i$, there are $\sum_i q_i\prod_{j\ne i}(q_j-1)-\prod_i(q_i-1)=3v_Q+O(L^3)$ free edges. All forests give the same additive Jacobian by the integer changes with integer inverses between forest coordinates. The [Dirichlet integral bounds (4)](WILSON_HARMONIC_TAIL.md#3-the-uniform-chart-and-the-conditional-integral) still follow by integrating the top strip toward a transverse wall and then the other transverse links downward in height. Each free link supplies a factor at most $Ct^{-3/2}$ at coefficient $t/2$, independently of the interval lengths. The Gaussian lower bound uses a product of unit balls.
2. The [relative Taylor and integral estimates (5)–(9)](WILSON_REFINED_CHART.md#3-relative-chart-error-and-the-boundary-energy-tail) use the row estimate, $O(L^4)$ links and those Dirichlet bounds. Their balls and energy cutoffs may be enlarged by fixed aspect constants. The marked cell count becomes at most $\prod_i(q_i+2)=v_Q+O(L^3)$. With the same rectangular ambient pressure estimate used in [the cut proof](WILSON_CUT_LOCALITY.md#3-boundary-events-and-the-normalized-chart-cost), the leading term $(9/2)v_Q\log2$ cancels the free-edge contribution. This gives $\mathbb E e^{b B(W)/4}\le e^{CL^3}$ for the minimum price $B(W)$, and the first bound on $r$ follows as in the refined (11). In splitting off large $b B(W)$ use a fixed threshold larger than $100v_Q$ so that the minimum alone covers the free-edge term.
3. The [preliminary second-moment argument](WILSON_REFINED_CHART.md#4-a-first-concentration-bound-for-good-boundaries) and its row tail (16) require only (5)'s row and counting bounds. Place $Q$ in the middle half of a cube of side $4096L$. In that cube close its edge words using the smaller tree. They have length $O(L)$ and require $O(L^2)$ swaps. The larger deterministic curl is $O(L^{-1/2})$ on them, and the random circulation rows have norm $O(\sqrt L)$ by regauging in $Q$. Thus the [smaller-frame sup argument](WILSON_CUT_LOCALITY.md#3-boundary-events-and-the-normalized-chart-cost) gives the stated bound on $x_*$ except with probability $e^{-cL^2}$. Take $\varepsilon$ small enough for all these fixed sizes.
4. Finally the normalized tilt calculation [there, equation (5)](WILSON_CUT_LOCALITY.md#3-boundary-events-and-the-normalized-chart-cost) uses exactly (5) and the two regular bounds. In particular the derivative of the face remainder in $z$ at zero has operator norm at most $C L^{3/2} L^2/\sqrt b=C\lambda/L^{3/2}$, so its transpose times $r$ costs at most $C\lambda$. The centered quadratic costs $O(\lambda/L)$ in fixed Gaussian moment norms and the remaining random error costs $O(\lambda\log L)$ with the exponential bound there. This gives (6) before any projection to observed links.

## 5. Predicting the additive field through prescribed walls

Include in $J$ the regularity flag and, on regular data, the frames of the prescribed part roots to chord precision $\rho=L^{-60}$. A finite sphere net costs $O(\log L)$ per root. Using $H$ and the internal tree links propagates the same precision to every vertex on a prescribed wall by isometry. Consequently all transformed prescribed wall logs can be computed to error $C\sqrt b\,\rho\le CL^{-50}$, since their unscaled values are in a small principal chart.

Let $a$ be the actual scaled boundary logs on prescribed wall links, zero on other edges. With $\Pi$ the orthogonal projection to $\mathcal D$ put
$$
                 r_0=(1-\Pi)d a,\qquad h=r-r_0 .
$$
The decoder computes $r_0$ to Euclidean error at most $CL^{3/2}L^{-50}$ using the approximate logs and bounded incidence. Both $r$ and $r_0$ are closed on three-cells, and their codifferential vanishes on interior edges by orthogonality. On every square contained in a prescribed wall, $h$ is zero since zero-boundary curls vanish there. Its norm throughout $Q$ is at most $CL^3$ by (6)'s regular bounds and counting the boundary links.

Reflect $h$ across each prescribed wall by **minus the pullback** of the coordinate reflection, with the usual orientation of cochains. Tangential faces extend oddly and normal faces evenly. The extensions agree on the walls by the zero tangential values. Reflections in distinct axes commute. Extend by one reflected box length at each prescribed end. Every three-cell off the other walls remains closed since it belongs to a reflected copy. The codifferential still vanishes away from the other walls. Indeed for edges off the reflection planes this follows in a copy, and for an edge lying in a reflection plane the incident face sum is odd under that reflection, fixing the edge with its orientation. This argument also works at intersections. An edge normal to a wall with one endpoint there uses its original incident faces in the same copy unless it lies in another plane.

By the [component Laplacian identity](WILSON_HARMONIC_TAIL.md#6-harmonicity-and-a-localized-gaussian-translation) each scalar component is harmonic in a neighborhood of $T$ of thickness at least $L/2$ for large $L$. Its extended norm is still at most $CL^3$. Hence its values on $T$ have a sup norm net of precision $L^{-24}$ with log cardinality at most $C\log^4 L$. Here are details retaining this fourth power for a four-dimensional observation.

Cover $T$ by a bounded number of grid boxes of side $\lfloor\eta L\rfloor$ with $\eta$ sufficiently small. In each take $m=\lceil C_1\log L\rceil$ and expand the positive unit shifts from the lower corner by $1+D_i$, stopping at $m$ differences. From the [nested gradient bound and shift expansion](WILSON_CUT_LOCALITY.md#4-describing-the-harmonic-shift-on-the-cut), any product of $m$ differences is bounded by $(Cm/L)^m CL^3$. This uses $m$ nested interior boxes with margins comparable to $L/m$ inside the reflected neighborhood. The remainder has at most $\binom{4\lfloor\eta L\rfloor}{m}$ terms, so costs at most $L^{-26}$ after choosing $\eta$ and then $C_1$. All retained coefficients are linear combinations of values in the small grid $[0,m]^4$ based at the corner. Those values are determined linearly by their boundary values since a harmonic function with zero boundary vanishes by the maximum principle. Hence the approximants occupy a linear subspace of dimension at most $C m^3$, counting all boxes, orientations and colors. They have sup norm at most $CL^3$. Packing disjoint half-radius balls in this norm gives the claimed net. Include a nearest index in $J$. Adding the decoded $r_0$ now predicts $r$ on $T$ with sup error at most $CL^{-24}$.

**Recovering the links.** Without prescribed walls, every target link is closed by its tree paths within $T$ and its additive value is a sum of at most $CL^2$ target face circulations by path sorting. With prescribed walls, use the vertical direction of the forest, numbered 1, of length $q$. Write $t$ for that coordinate just here, and $j$ for a transverse direction. The horizontal logs at $t=0,q$ are known to wall precision. For $0\le t<q-1$ the vertical logs are zero on interior columns and known on the prescribed boundary columns. On the target,
$$
    x_{*,j}(t+1)-x_{*,j}(t)=r_{1j}(t)+D_j x_{*,1}(t).
$$
Thus all intermediate horizontal entries are predicted by partial sums. Summing the same identity over all heights gives every transverse difference of $k=x_{*,1}(q-1)$ from the two end values, the curl sums and the known lower vertical entries. Record one value of $k$ to precision $L^{-24}$ at a fixed transverse target vertex, costing $O(\log L)$ by the sup bound. The transverse target grid is connected and has diameter $O(L)$, so paths recover all $k$ with error at most $CL^{-22}$. Every sum stays inside $T$ since the entire vertical interval is observed.

In both cases we have predictions $x_J$ of $x_*$ on all **interior** target links from $J,H$ with error at most $CL^{-22}$ per link, setting forest entries exactly to zero. Extend the difference $x_*-x_J$ on those links by zero to the box, giving $u_0$. It vanishes on the forest and boundary. For $v=du_0$,
$$
                    Yv=u_0,\qquad \|v\|\le CL^{-20}.             \tag{7}
$$
This uses $O(L^4)$ links. All codes can use fixed finite nets and first-index tie choices.

## 6. Comparing the actual conditional laws

Target links on $\partial Q$ are known from $H$. Retain just the interior target links as output. At fixed $W$ denote their actual conditional law by $P$. For a regular code let the reference law generate the scaled logs $x_J+(YZ)|_T$ on these links for $Z\sim\gamma$, exponentiate after division by $\sqrt b$ and undo the gauge. Use independent Haar frames at strictly interior vertices and the decoded frames on the prescribed walls. No other boundary vertices are needed. Mix this reference with weight $e^{-L}$ of product Haar, giving $R_{H,J}$. For irregular boundaries use pure Haar.

First let $P'$ use the actual conditional gauge-fixed variables but undo their gauge with the decoded frames instead of the exact boundary frames. On the normalized retained chart, $P'$ is obtained by the reference output kernel with input $z+v$ for $z\sim p_W\gamma$ by (7). Before the small Haar mixture its divergence against the reference is bounded by
$$
 D_{\rm KL}(p_W\gamma\|\gamma)+\langle v,\mathbb E z\rangle+\tfrac12\|v\|^2
                          \le C e_L .
$$
Indeed $\|\mathbb E z\|\le\sqrt{2D_{\rm KL}(p_W\gamma\|\gamma)}$ by the Gaussian exponential test, and relative entropy contracts under the output kernel. Mixing costs at most $-\log(1-e^{-L})$.

At every exterior assignment the actual raw output has density at most $e^{CbL^4}$ against product Haar by bounded plaquette prices on incident faces, even conditional on every other link. The same holds after deterministic endpoint rotations. The discarded component of mass $p$ in $P'$ thus contributes by convexity at most $p(CbL^4+L)+p\log(1/p)$ to the divergence against the mixed law. Set $p=1$ on irregular boundaries. Its expectation is at most $e^{-cL^2}$ by §4, so concavity and $b\le L^{20}$ absorb all these costs in $C e_L$.

Finally $P'$ differs from $P$ only by deterministic rotations on the observed links at boundary endpoints of chord at most $\rho$. They preserve product Haar. Rotating these output links alone while holding every other link fixed changes the action by at most $\delta=CbL^4\rho\le CL^{-36}$ by telescoping plaquette products. Integration therefore gives $e^{-\delta}\le dP/dP'\le e^\delta$. For $R=R_{H,J}$,
$$
 D_{\rm KL}(P\|R)\le \delta+e^\delta D_{\rm KL}(P'\|R)
                               +(e^\delta-e^{-\delta})/e .
$$
Split $\log(dP'/dR)$ by sign and use $\int(\log(dP'/dR))_-\,dP'\le 1/e$. This step controls the unknown frame angles without revealing exact continuous rotations for free.

We have proved $\mathbb E D_{\rm KL}(P\|R_{H,J})\le C e_L$. The reference is known from $D,J$ and $P$ is the conditional law given $F_Q$. The divergence chain rule proves (4). Exceptional events at different leaves were estimated under the original law separately, with no union bound over a large spatial volume and no independence assumption on the histories. This completes the joint estimate.

## 7. Finite checks

Run `python3 -B scripts/wilson_joint_cut.py` to reproduce the [record](data/wilson_joint_cut.json). The strip test uses integer intervals with unequal lengths and wraparound. It checks 960 final boxes across all eight choices of prescribed axis pairs, the inclusion of required walls in earlier records, and the exclusion of earlier records from the new interiors. The reflection test checks the two cochain equations and the component Laplacian on explicit integer fields at walls and intersections. It does not test the analytic chart estimates or evaluate Wilson mutual information.
