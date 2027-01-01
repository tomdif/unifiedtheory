# A two-direction bound for closed surfaces in four dimensions

25 December 2026 AST · Proof for review · [Exact calculation](scripts/wilson_sliced_circuits.py) · [Data](data/wilson_sliced_circuits.json) · [Finite inequalities in Lean](UnifiedTheory/Audit/WilsonSlicedCircuits.lean)

## 1. Statement

Use the square faces of the four-dimensional cubic lattice, either infinite or with any subset of directions periodic of lengths at least 129. An **even** finite set of faces has even degree at each link. A **circuit** is a nonempty even set with no proper nonempty even subset. A circuit may intersect itself, may wrap, and need not be orientable. Write $n$ for its area and $h_j$ for the number of links of degree $j$. For any fixed face $p$,

$$
 \boxed{\displaystyle
 \sum_{C\ \mathrm{circuit},\ p\in C}
      3^{h_4(C)/4}15^{h_6(C)/4}\,(0.26046)^{n(C)} < 0.0465.}         \tag{1}
$$

In particular the upper exponential rate of unweighted rooted circuit counts is at most $1/0.26046 < 3.840$. This concerns circuits. The collection of arbitrary edge-connected even sets is larger.

For the fundamental term of the normalized $SU(2)$ Wilson expansion put $u=I_2(b)/I_1(b)$, with $u(0)=0$, and
$$
 z_1(C)=(2u)^{n(C)}\int \prod_{p\in C}\operatorname{Tr} U_p\ dU .
$$
The trace has value two at the identity. Take the graph $H$ of links of degree four or six and minimize over its spanning forests $T$,
$$
 R(C)=\min_T 2^{\#\{e\in H\setminus T:\deg_C(e)=4\}}
                 5^{\#\{e\in H\setminus T:\deg_C(e)=6\}} .
$$
A forest spans each component. The following absolute estimate is separate from the counting,
$$
                  |z_1(C)|\le 4 R(C)u^{n(C)}.                      \tag{2}
$$
Thus for the class $\mathcal D$ with $R(C)\le 3^{h_4/4}15^{h_6/4}$, including every circuit without intersections and all with $H$ a forest or a union of unicyclic components and trees,
$$
 \sum_{C\in\mathcal D,\ p\in C} t^{n(C)}|z_1(C)| < 0.186
 \qquad (tu\le 0.26046).                                         \tag{3}
$$
For the unicyclic claim, remove a degree-four link of the circuit on $H$ if there is one, otherwise a degree-six link. Every cycle on $H$ has at least four links. For graphs with more cycles the displayed numerical condition is the test to use.

| Upper bound on Wilson $b$ | Allowed $t$ in (3) |
|---:|---:|
| 1.012 | 1.072 |
| 1.020 | 1.064 |
| 1.050 | 1.036 |
| 1.080 | 1.010 |
| 1.090 | 1.002 |
| 1.092 | 1.0003 |

The Bessel function series gives the endpoints. Monotonicity follows by differentiating the tilted mean of the real part of a unit quaternion. The tilt is $e^{b\,\mathrm{Re}\,q}$ and the derivative is a variance.

**Scope.** This addresses the counting issue in [Route A, Mechanism 1D §2.3](mass_gap_swarm_20261221/route_a_pressure/MECHANISM_HUNT1D_NORMALIZED_TWO_TICK_OMEGA_STAR.md). One family of parallel slices leaves an arbitrary spatial closed surface undetermined. A second family leaves a two-dimensional filling problem that can be estimated even on a torus. The factors in (1) come from counting independent choices of pairings in the first family. Bounds (1)–(3) alone give no Wilson gap. The unhandled weights include intersections outside $\mathcal D$, unions of circuits and higher representations, and a bound on the full connected expansion is needed.

## 2. Two kinds of transverse walk

Fix an ordering of the axes, written $1,2,3,4$. Give faces the following prices.

| Type | Planes | Price |
|---|---|---:|
| $X$ | $12,13,14$ | $x=0.194$ |
| $Y$ | $23,24$ | $y=0.2776$ |
| $Z$ | $34$ | $z=0.555$ |

Temporarily decorate a circuit with a pairing of all incident faces at each link parallel to axis 1. The pairs at different links can be chosen independently. Between two consecutive axis-1 slices the $X$ faces are edges of a cubic graph with coordinates $2,3,4$. The decoration splits them into closed trails without repeated edges. To expose a specified new $X$ face, expose its whole trail starting with the face in a prescribed transverse orientation. The ordered trail records the pairing, including the last-to-first transition. It may visit vertices more than once. There is no multiplicity for the choice of its starting end.

Let $P_d(s)$ bound the sum of prices of nonempty cyclically nonbacktracking closed walks in $d$ transverse dimensions starting with one specified oriented edge. Each step costs $s$. We use
$$
 P_3(x)\le A=0.0154,\qquad P_2(y)<0.019222.                        \tag{4}
$$
See §6 for rigorous tails. The first bound pays for each new $X$ trail, even with all earlier decisions fixed. Deleting restrictions on reuse only enlarges each row sum.

Call a link pending when its already exposed degree is odd. There are never pending links in direction 1 at a decision boundary. If no direction-2 link is pending, the total price to activate a specified $Y$ face and perform the following initial exploration is bounded by
$$
                P_2(y)+\frac{2A y}{1-3y}< B=0.07055.              \tag{5}
$$
In a fixed axis-2 interval the $Y$ faces are edges in coordinates $3,4$. Start along the specified edge in a fixed orientation. Until returning to the start, its moving end is pending, even if an intermediate vertex was visited more than once. Either return to the start along distinct edges, making a cyclically nonbacktracking walk, or stop at the first activation of an $X$ trail. An end offers at most three more $Y$ edges and two $X$ slots. The second term in (5) sums the latter possibility after every positive length. The other end may still be pending. The regular procedure in §3 handles whatever remains.

In all decisions choose among eligible faces of the target by a fixed priority, with any priority rules below taking precedence. Reusing an exposed face is forbidden. We can record exclusions whenever a priority decision implies absence. All descriptions are for an encoding of a given decorated circuit. To bound the number of such encodings one can allow paths in the decision tree that will never extend to a target.


## 3. Resolve pending direction-2 links first

Whenever one is pending we use the following order, starting afresh after each row. Each decision exposes a new $Y$ face at cost $y$ or an entire $X$ trail at aggregate cost $A$.

* If a pending link has at least one incident $Y$ slot already exposed or excluded, use that link. Total price at most $2A+3y$.
* Otherwise every pending link here has exactly one exposed $12$ face, since its only other possibilities are the second $12$ face and the four free $Y$ slots. If two pending links share a free $Y$ face, choose such a pair $e,f$. At $e$ test the shared face first. Its selection costs $y$. An $X$ activation costs at most $A$, after which this row ends. If one of the other three $Y$ faces is selected, $f$ stays pending with the shared slot excluded. Resolve $f$ next at cost at most $A+3y$. There is just one face shared by $e,f$.
* If no such pair exists, choose any pending link here. Each $Y$ choice makes its other direction-2 link pending, with a used $Y$ slot. Resolve this new link immediately.

The respective bounds are
$$
 2A+3y=0.8636,\quad A+y+3y(A+3y)=0.99938096,\quad
 A+4y(2A+3y)=0.97434144.                                         \tag{6}
$$
In particular, using the separate exits for the second and third cases avoids having to pay $4y+A$ for each initial choice.

## 4. Resolve the remaining planar ambiguity

Now assume there is at least one pending link and none in the first two directions. At any pending link in directions 3 or 4 we give priority to an unexposed $X$ or $Y$ face of the target. The total activation price is at most
$$
                 q=2(A+B)=0.1719.                                \tag{7}
$$
Any such activation ends the current row, even if it creates direction-2 work. If there is no such face in the target, exactly one of the two adjacent $Z$ slots must be newly selected, since the exposed parity is odd. In particular, if both were available, the other is now excluded. A link with at most one available $Z$ slot is called forced. Its row costs at most $q+z$. Prefer a forced pending link whenever there is one.

Otherwise choose any pending link $e$. For each of the two possible planar choices inspect the state after that choice. A planar choice changes no direction-2 parity.

1. If each branch has a forced pending link, process one in each branch. Total cost at most $q+2z(q+z)$.
2. If selecting the cell $a$ on one side leaves no forced pending link, then the other three edges of $a$ were all pending before the decision. Indeed after selecting $a$ each has at most one available planar slot, so each must now be even. Selecting the cell on the opposite side instead excludes $a$ and leaves all three of those links pending and forced. Process these three links until the first nonplanar activation, or all three if there is none. A planar continuation there is outside $a$ and cannot touch another one of those three links. This uses only the local geometry of a unit square. The two branches together cost at most $q+z+z(q+z(q+z(q+z)))$.

The resulting three bounds are $0.7269,\ 0.978759,\ 0.9995203692375$. This local rule uses no preferred inside of a contour. In particular, it covers noncontractible boundaries and selection of the complement of a small planar region.

## 5. Why this proves the counting bound

Start with the fixed face, using §2 for $X$ or $Y$, and a single face for $Z$. Each subsequent row applies under its stated starting conditions and its cost is the product of all new face prices in the row. No decorated $X$ trail is partly exposed at a row boundary. At every odd link of the prefix, evenness of the target provides a legal new face. Every completed row introduces at least one face. Once all parities are even, the nonempty exposed set is the whole target by minimality. Every direction-1 pairing has been recorded. Distinct decorated circuits therefore have distinct completed descriptions, none of which continues another completed description.

On truncating by target area the decision tree has finite depth. Its sum of leaf weights after the first row is bounded by one, by backward induction and the row bounds. Increase the truncation to infinity. Writing $m_j(C)$ for the number of independent pairing choices along direction $j$, this proves for order $\sigma$
$$
 \sum_{C\ni p} m_{\sigma(1)}(C)\, x^{n_X}y^{n_Y}z^{n_Z}
       \ \le\ A,\ B,\ \text{or }z
$$
according as the root is of type $X,Y,Z$. Here and in this sum the targets are circuits. Take the geometric mean over the 24 orders using Hölder on the **same** rooted set. For each face the frequencies are $1/2,1/3,1/6$. Every direction is first one quarter of the time. The product of the four $m_j$ is $3^{h_4}15^{h_6}$. Finally
$$
 (0.26046)^6 < x^3 y^2 z,\qquad A^3 B^2 z < (0.0465)^6.
$$
This proves (1).


## 6. Reproducing (4)

For $D=2d$, use the adjacency variable $\ell$ and the linear functional $L(\ell^m)$ equal to the ordinary number of returns to zero in $m$ steps in $\mathbb Z^d$. Its value follows by conditioning on the number of steps along the last axis. Set
$$
 C_0=2,\quad C_1=\ell,\quad C_m=\ell C_{m-1}-(D-1)C_{m-2}.
$$
For $1\le m\le 2k$ the fixed-first-edge count is
$$
             \frac{L(C_m)+(D-2){\bf1}_{2\mid m}}{D}.               \tag{8}
$$
To see this, on a large regular torus use the oriented incidence matrices $S,T$ with a one in the starting and ending row of each directed edge and let $J$ reverse edges. The nonbacktracking transition is $T^\top S-J$. Factor $I+tJ$ in its characteristic determinant and use $\det(I-PQ)=\det(I-QP)$ and $(I+tJ)^{-1}=(I-tJ)/(1-t^2)$. With $V$ sites and adjacency matrix $M$ the determinant is
$$
 \det(I-t(T^\top S-J))
   =(1-t^2)^{(d-1)V}\det(I-tM+(D-1)t^2 I).
$$
Expand the negative logarithm by powers of $t$, divide traces by $V$, and fix the starting direction by symmetry. The two roots for each adjacency eigenvalue give $C_m$. For the counts in (8) every return lifts to the infinite lattice because each period exceeds $2k$. This also gives equality among starting directions for rectangular periods in the indicated range.

For a uniform upper bound on longer walks use ordinary nonbacktracking polynomials $D_1=\ell$, $D_2=\ell^2-D$ with the same recurrence from degree three on. They count walks between specified endpoints by subtracting immediate reversals. The squared $\ell^2$ norm of the length-$k$ count vector is $L(D_k^2)$. This holds on the actual lattice, since the paired paths have total length $2k$. A final segment of $2k$ steps between specified endpoints has at most that many possibilities, by splitting in half, dropping the joint constraint and applying Cauchy–Schwarz. For longer total lengths first pay for the fixed initial edge, then at most $D-1$ per step before that final segment. Thus the tail above $2k$ costs at most
$$
                       \frac{L(D_k^2)s^{2k+1}}{1-(D-1)s}.
$$

| $d$ | $s$ | $k$ | Through $2k$, rounded up | Tail, rounded up |
|---:|---:|---:|---:|---:|
| 3 | .194 | 64 | .015317784877 | .000046513821 |
| 2 | .2776 | 32 | .019221135466 | .000000120176 |

## 7. The integral at intersections

Fix the links of a spanning forest $T$ of $H$ to identity by a gauge transformation. To justify the deletion, condition on their original values, construct the transformation from a root in each tree, and use bi-invariance and independence of all the other Haar variables. Each face becomes a polygon on its remaining sides, possibly with one or two sides. No face vanishes completely because its four distinct links form a cycle. The mod-two incidence equations on the remaining links still imply the deleted equations. In fact the boundary of any subset satisfying the remaining equations is an even graph contained in a forest and hence empty.

At a remaining link of degree $2m$, the Haar moment of $2m$ entries in a common orientation is
$$
 \int\prod_{i=1}^{2m} U_{a_i b_i}\,dU =
 \frac{1}{(m+1)!}\sum_\pi
    \prod_{\{i,j\}\in\pi} J_{a_i a_j}J_{b_i b_j},
 \qquad J=\begin{pmatrix}0&1\\-1&0\end{pmatrix}.                  \tag{9}
$$
Use $i<j$ within each pair. For a quaternion with independent standard real Gaussian components the entry covariance without conjugation is $2J_{ac}J_{bd}$. Wick contraction and division by the radial moment $2^m(m+1)!$ give (9). Inverted factors may be expressed by $U^{-1}=J U^\top J^{-1}$. Consequently a pairing identifies endpoints of the two sides, with a signed orthogonal factor at each end.

For fixed pairings glue the polygons by the paired sides. Count a separate vertex for each cycle of the corner identifications, even at coincident lattice points. This gives a closed surface with vertex links circles. It is connected since the faces of any one component are even on the remaining links and therefore also on the deleted ones. A circuit has no proper such subset. Writing $F=n$, $E=\sum_{e\notin T}m_e$ over used edges, and $V$ for the number of vertex cycles, one has $V-E+F\le2$. For instance this follows by mod-two homology, with one top-dimensional cycle and one component.

Each vertex cycle contributes the trace of a product of signed orthogonal two-by-two matrices of modulus at most two. Thus before summing over pairings the bound is
$$
    (2u)^F2^V \prod_{e\notin T}\frac1{(m_e+1)!}
 \ \le\ 4u^F\prod_{e\notin T}\frac{2^{m_e}}{(m_e+1)!}.
$$
After the sum the link factors are $2^m(2m-1)!!/(m+1)!=1,2,5$ for $m=1,2,3$. Minimizing proves (2). For an even set without minimality one may replace 4 by $4^a$ where $a$ is the maximum size of a partition of the faces into nonempty even subsets. This follows by applying the Euler bound component by component. It does not supply the needed sum over such partitions.

## 8. Replay and limits

~~~sh
python3 -B scripts/wilson_sliced_circuits.py
lake env lean scripts/CheckWilsonSlicedCircuits.lean
~~~

The first command checks the stored data using integers and fractions, with separate path recursions through degree 12 for (8) and through degree 8 for the squared norms. The [Lean replay](scripts/CheckWilsonSlicedCircuits.lean) assumes the local module has been built. It checks the scalar row, tail splitting, averaging constants and selected finite inequalities. Coverage of the traversal and the integration argument are mathematical proofs for review. A rooted exponential count by itself does not imply the smallness condition on the sum of incompatible polymers.

