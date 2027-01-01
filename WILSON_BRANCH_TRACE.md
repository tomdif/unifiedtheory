# A trace bound for connected branching supports

26 December 2026 (New York) · Proof for review · [C++ count](scripts/wilson_branch_trace.cpp) · [Interval verifier](scripts/wilson_branch_trace.py) · [Record](data/wilson_branch_trace.json) · [Finite algebra](UnifiedTheory/Audit/WilsonBranchTrace.lean)

## 1. Scope

Consider the spatial $6^3$ Wilson $SU(2)$ transfer at $b=1.020$. Retain the directions from [the mixed staple test](WILSON_STAPLE_PRODUCTS.md). In any electric degree vector remove the connected components that are individual fundamental squares. Connectivity here and below is by **vertices**. If the remaining graph is connected, has a vertex of strand valence greater than two and has total strand degree at most 18, account for **all the remaining invariant directions**. The degree cutoff here is after the removals. Isolated squares are included to arbitrary compatible multiplicity.

This calculation concerns part of the uncentered trace used by the previous test. It leaves larger graphs and combinations of several components. All costs called normalized are divided by $\lambda=\ell_0^2/Z_2$ as in [the normalization calculation](WILSON_DRESSED_UNITS.md). No division by $1.67219$ should be applied a second time to such costs.

## 2. Counting at a repeated vertex

Use the integer electric degrees $k_e$ on distinct links, $n=\sum_e k_e$, $m_v=\tfrac12\sum_{e\ni v}k_e$. A nonzero invariant requires integer $m_v$ and no multiplicity greater than $m_v$ at a vertex. Label all traversals of each link. A routing pairs the ends at each vertex with ends from other links. Such pairings exist at each vertex by successively pairing ends of two links with the largest remaining counts. Write $E$ for the number of routings with one circuit.

Connectedness gives $E>0$. Whenever two different circuits meet, take one pair of each there. There are two ways to join across the pairs. At least one avoids pairing ends of the same link, because the two ends in each old pair have different link names. This merges the circuits, and one can continue until just one remains.

Enumerate cyclically nonreversing directed closed walks of length $n$, starting at the origin and visiting the origin again strictly before the last step. The three coordinate axes are introduced in order and with their positive sign first. Restore signs and permutations with multiplicities $6,24,48$ for one, two or three axes. The number of odd seam crossings is invariant under this reduction, counting parity in each direction. The return test uses torus distance and at least four steps between visits to the same point. Record $A=\sum_{v:m_v>1} m_v$. Every walk gets the factor
$$
                 \frac{216\prod_e k_e!}{2 A E}.                     \tag{1}
$$
Indeed with labelled traversals, each one-circuit routing admits $2A$ choices of oriented starting strand at a repeated vertex. Every ordinary directed sequence admits $\prod_e k_e!$ distinct labellings. Restoring the origin on all 216 sites counts precisely the rooted sequences. This argument includes periodic words and supports fixed by lattice symmetries.

On each walk the program enumerates **all** routings by matching the first free end. For a routing $\pi$, let $s(L)$ count traversals of singly occupied links in a circuit $L$. The code records the sorted multiset of $s(L)$ and the number $E$ from the same enumeration. Thus (1) times the accumulated histogram counts each labelled routing of each degree vector once. In the single-circuit bin divide again by $E$ to count degree vectors. The factors are rational until the sums are tested to be integral.

As cross-checks, degree eight gives 648 doubled squares, 3888 pairs of adjacent faces with a doubled hinge, and 6480 pairs of squares touching at one vertex. These are covered by [the eigenvalue calculation](WILSON_EIGENVALUE_BUDGET.md#3-a-shared-edge-costs-very-little-extra), also with isolated square components. At degree twelve, mark a support when a routing consists of two circuits with six singly occupied links each. They are simple by the minimum length between visits. Counting the marked *routings* gives 592920 pairs meeting at one vertex and 70632 at two, agreeing with [the six-link count](WILSON_SIX_PAIRS.md#2-enumeration-and-the-full-invariant-trace). There are 657072 distinct connected degree vectors so marked. With isolated squares appended the full space on the pair times those square traces still contains every previous selection. The isolated components have one-dimensional invariant spaces and no six-link simple circuit can use them. We omit the marked supports entirely in this calculation.

## 3. Bounding a routing

Use the [positive vertex bound](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/fourlink/path.md#2-vertex-integrals-and-a-positive-bound) and the notation of [the spatial-link dilation](WILSON_LINK_DILATION.md). For each dilation row take $f,g,h$ as there. Slightly enlarge $W$, then choose $t<1$ so that the angular prices for $i=0,\ldots,4$ satisfy
$$
          a_i\le W f^{i/2},\qquad b_i\le t W f^{i/2}.
$$
Write $A_0=q_T+8q_1,\ \Delta=q_2-2q_1$, and let $D_j$ be the radial supremum bounds for $j>1$ from §5 of the dilation. Set
$$
 R_1=1,\quad R_j=\frac{c_j(b)}{W^j}\max_{0\le i\le4}
      \frac{e^{A_0+i\Delta}D_j}{f^{i/2}}\quad (j=2,3,4),\qquad
 B=W^n f^{n_2}g^{n_3}h^{n_4}\prod_e R_{k_e} .
$$
Unoccupied links are omitted. Here $n_i$ counts faces with $i$ distinct occupied sides. Both $m_v$ and $k_e$ are at most four, since the $n\le18$ traversals can visit a vertex at most four times. The bound for the whole invariant space before the common factor $1.080704/.967086$ is
$$
 B\,\prod_v\frac{2^{m_v}}{(m_v+1)!}
       \prod_e\frac{k_e+1}{2^{k_e}}
       \sum_\pi\prod_{L\in\pi}(1+3t^{s(L)}).                       \tag{2}
$$

To justify (2), smooth all occupied links on both layers. Use the square inequality on the two real vectors of smoothed features. On the resulting single layer, apply the vertex bound at the field directions. The vertex symmetrizers can be removed by Jensen and relabelling even for a repeated link. Keep the resulting squared fundamental traces. At repeated links charge $D_j$ and keep the unitary directions fixed during the angular estimates on singly occupied links. Each squared trace equals $1+\chi_2$ on its word. The private temporal Gaussians at its singly occupied links can be integrated as in §6 of the dilation. Their second-representation matrices contribute the $b_i$ bound after spatial Cauchy–Schwarz, with factor three per trace, and their scalar terms the $a_i$ bound. Each such link occurs in exactly one of the words. Any shared spatial Gaussian still occurs in at most two of the functions after the temporal integrations. This proves (2) including words with $s(L)=0$.

A single row is used for a whole bin of degree vectors with the same $n,n_i$, flux count, edge- and vertex-multiplicity counts, $E$ and six-pair flag. Minimize the **sum** over the bin among the eight row estimates. The remaining sections give alternative costs for entire bins.


## 4. Removing an outer square in the traceless channel

For a unit quaternion $U$ write $U=xI+i\vec u\cdot\vec\sigma$ and $U'=U-xI$. Then $|U'|=|\vec u|$ in quaternion norm. Suppose a square $p$ has four singly occupied links, appears through the single traceless matrix $U_p'$ in the feature, and none of its links occurs elsewhere in that expression. Other occupied links can meet it in the spatial interactions. We can remove $p$ from both layers. On the numerator keep $U'_p v(U_p)$ with $v=e^{bX/2}/(2I_1(b)/b)$, $X=\operatorname{Tr}U$. The partition ratio, including compatible square products, costs at most $1.080704/(.967086 c)$, $c=1+4u^6$, in normalized units. This follows by first adding the missing extra factors off the deletion via the positive subset expansion in the two identical deleted layers, and then applying [the joint comparison](WILSON_MAGNETIC_HEXAGONS.md#3-deletions-in-different-planes). With $d$ such square deletions the divisor is $c^d$. This comparison precedes any increase in the remaining couplings.

Use [the traceless path expansion](WILSON_RECTANGLE_PATHS.md#2-a-matrix-expansion-before-taking-absolute-values). Its constant term vanishes. In harmonic $j\ge1$, the quaternion norm of the output on an input unitary of size $j+1$ is at most
$$
       A_j=(j+1)\sqrt{j(j+2)/12}\,(c_{j-1}(b)-c_{j+1}(b)).
$$
This is the second channel there times $\sqrt{(j+1)/2}$ for the input and output norms. All four sides now have the same harmonic $j$. Smooth **all** the occupied links including these sides in the law with $p$ deleted. Keep the harmonic sum inside each smoothed layer before using the square inequality. The partition increase uses the same formulas as before on remaining faces, since their moment bounds allow missing interactions. Its price lacks the factor $e^{8q_1} h$ in $B$ per deletion, as $n_4$ has dropped by one and the four sides each have one fewer spatial interaction. More precisely, the original exponent is bounded using $h^{n_4}$, while the new one uses $h^{n_4-1}$.

Write
$$
 L_1=1,\qquad L_j=\frac{uD_j}{W}\max_{0\le i\le4}
                     \frac{e^{A_0+i\Delta}}{f^{i/2}}\quad(j\ge2),\qquad
 D=\frac{e^{-8q_1}}{c h}\left(\sum_{j\ge1} A_j L_j^2\right)^2.      \tag{3}
$$
Relative to $B$, each such outer square costs at most $D$ for the squared norm of its traceless matrix. In fact after smoothing, the quaternion norm is at most the sum over $j$ of $A_j$ times the four radial factors for harmonic $j$. In a squared term the radial integral at each of its four links costs at most $L_j$ times the fundamental price, with the electric factor still $u$. For $j=1$ use the scalar angular estimate. For two different indices use Cauchy–Schwarz in the positive integral after bounding the rest by its nonnegative angular estimate. This gives the geometric mean of the two corresponding square terms. The bound is the product of (3) for several such squares by the same argument with the tuple of indices. This proof uses no independence between the exterior fields of the different squares.

For $j\ge14$ the geometric bound in §5 of the dilation gives $L_j\le1$. Bound $A_j$ by $(j+1)^2(b/2)^{j-1}/j!$ and take twice the first omitted term. The resulting $D$ ranges from less than $.808$ at dilation $1.020$ to less than $.142$ at $1.060$.

For later use let $C_j=1+3t^j$. A trace of a product with $j$ singly occupied links, each appearing once, costs $C_j$ beyond $B$ after squaring, even with fixed quaternion matrices of norm at most one interspersed in it. Factor out their norms, leaving unitary matrices. They may depend on the fields on other links. The angular argument integrates just the private temporal Gaussians on those $j$ links, with all spatial Gaussians and the other fields fixed until that integration is complete. Then use the norm bounds and spatial Cauchy–Schwarz as above.

## 5. Alternative invariant bases

### 5.1. A single four-valent vertex

Suppose all links are fundamental and just one vertex has $m_v=2$, with the others ordinary. The graph is two simple loops joined at that vertex. When one of them is a square $p$, the other is a polygon $Q$ of length $n-4$. For $n>8$ the unique product of their traces has already been selected. In fact a simple cycle cannot switch between components of the graph with the joining vertex removed. There are two invariant directions, the product and
$$
      \Psi=\frac{2}{\sqrt3}\operatorname{Tr}(U_p' Q).
$$
These are orthonormal by Haar integration, since $\int |U_p'|^2=3/4$, and $\int U_p'\operatorname{Tr}U_p=0$. In this formula $Q$ also denotes the ordered holonomy. By §4 the charge for $\Psi$ relative to $B$ is at most
$$
                         \tfrac43 D C_{n-4}.                       \tag{4}
$$
For this estimate include all products of $\Psi$ with disjoint-link fundamental squares, paying the common normalization once as in §4. In particular this same charge covers the single replacements used below when attaching another square at a second vertex. Each use there is a different product on a different enlarged support or a different choice of the distinguished pair. We keep just one such direction per prescribed choice.

### 5.2. Two four-valent vertices and fundamental links

For two such vertices with all other vertices ordinary, suppress the degree-two sites. Either four paths join the two vertices, or there is one loop at each and two paths joining them. In the first case $E=6$ since the two matchings of four paths must differ. In the second $E=4$ since each of the two loops must be joined to the central cycle, in either orientation. The latter case consists of three simple cycles in a chain. At $n=12$ these are three squares and at $n=14$ two squares and a hexagon. They have a unique decomposition into simple cycles.

Write $U,V$ for the outer loops and $A,B'$ for the two parts of the middle cycle, traversed in order, starting at the attachment of $U$. The following four directions are orthonormal:
$$
\begin{aligned}
    &\operatorname{Tr}(U)\operatorname{Tr}(AB')\operatorname{Tr}(V),\\
    &\tfrac2{\sqrt3}\operatorname{Tr}(U'AB')\operatorname{Tr}(V),\qquad
      \tfrac2{\sqrt3}\operatorname{Tr}(U)\operatorname{Tr}(A V' B'),\\
    &\tfrac43\operatorname{Tr}(U'A V' B').
\end{aligned}
$$
For the norms integrate one middle path first, and for orthogonality integrate the outer loop on which the choices differ. The invariant dimension is four. At $n=12$ the product and both single replacements are included in [the touching-square estimate](WILSON_EIGENVALUE_BUDGET.md#4-other-additions-in-the-third-row). The last direction costs at most $\tfrac{16}9D^2 C_4$ relative to $B$.

At $n=14$ the product has already been included. A single replacement involving the hexagon is covered by (4) with its extra square. A single replacement of two squares multiplied by a hexagon, if needed, costs at most $\tfrac{16}3 D^2 C_6$, using $\operatorname{Tr}(U'V)=\operatorname{Tr}(U'V')$ and $|\operatorname{Tr}(U'V')|\le2|U'||V'|$. For the double replacement at least one outer loop is a square. Delete one such square and keep the norm of the other traceless part at most one at the field directions. The middle path length is at least four, so use $\tfrac{16}9 D C_4$. The resulting additional bound is
$$
                 \tfrac{16}9(D C_4+3D^2 C_6).                    \tag{5}
$$

For precision about the accounting in (4), one may reserve its right hand side independently of the full-space comparison for the two-loop support. If taking a minimum with (2) there, apply (2) with its own entire square tilt, which bounds the sum for that subspace multiplied by **all** compatible products as well. Each preassigned two-loop support occurs just once in the sum, so all the needed spectator sets are included. In (5) the costs are only for the directions left over, and may again be bounded by the corresponding full-space costs. The positive trace inequalities do not require orthogonality between the additional terms used to make upper bounds.


### 5.3. One doubled link and two trivalent sites

Suppose the degree vector has just one doubled link $e$, with $m=2$ at its two endpoints and $m=1$ everywhere else. At either endpoint there are two other links, each fundamental. The two continuations are either separate loops connected by $e$, or two paths from one endpoint to the other. The local space at each endpoint has dimension one by the symmetric square decomposition. Here $E=4$ for the two loops and $E=2$ for the two paths. There are two bijections from the two labelled copies of $e$ to the two fundamental links at each end. In the first geometry they always make one circuit. In the second they do so only for the two crossed continuations.

In the first case with loops $U,V$ and transport $H$ on $e$ the unit feature is $\tfrac2{\sqrt3}\operatorname{Tr}(U'H V'H^*)$. Its Haar norm follows from the same integral as in (4), and the conjugation is purely adjoint. If both loops are squares, its cost relative to $B$ is at most $\tfrac{16}3D^2$. For just one square use $\tfrac43 D C_{n-6}$, and with neither use $\tfrac{16}3$. The smoothed degree-two link acts by a rotation and its radial price is already in $R_2$.

In the second case orient both paths and $e$ in the same direction. Close the paths by $H^*$ to obtain $U,V$ and put $x=\tau(U)$, $y=\tau(V)$. The unique unit feature is
$$
           \frac2{\sqrt3}(3xy-\vec u\cdot\vec v).
$$
See [the shared edge identity](WILSON_EIGENVALUE_BUDGET.md#3-a-shared-edge-costs-very-little-extra). The following is another derivation of the $1,2,2,7$ estimate also in [Route C MH3L §2.2](mass_gap_swarm_20261221/route_c_crossover/MECHANISM_HUNT3L_CLOSE_OMEGA_STAR.md).

Condition on the spatial Gaussians and the restored links as in [the angular proof](WILSON_LINK_DILATION.md#6-retaining-the-angular-information-for-a-simple-polygon). Include the field direction at $e$ among the conditioning data. At each path link, after temporal Gaussian averaging with the squared radial factor, the scalar and degree-two multipliers are nonnegative and the latter is at most the former. For the **exact** radial weight this follows by conditioning on the Gaussian radius, since the extra multiplier is $c_2$ of a nonnegative argument. For a whole path these multipliers multiply, with the matrix at degree two evaluated on the product of the mean directions. Thus on polynomials homogeneous quadratic in the unit quaternion the averaging is its scalar mass times a mixture of Haar and a point evaluation. These polynomials have only the constant and degree-two harmonics. The weight of the point is the ratio of the two multipliers, with zero mass terms dropped.

Let the two point weights be $\xi,\eta$. The squared feature averaged at Haar on both paths is 1. With Haar on just one it is at most 3, since the average over $V$ is $(1+8x^2)/3$. With both points fixed it is at most 12 by the operator norm of $\operatorname{diag}(3,-1,-1,-1)$. The mixture costs at most
$$
       (1-\xi)(1-\eta)+3(\xi+\eta-2\xi\eta)+12\xi\eta
         =1+2\xi+2\eta+7\xi\eta .
$$
All coefficients in this final expression are nonnegative. After restoring the scalar masses, the separate $a_i,b_i$ bounds and spatial Cauchy–Schwarz give a price relative to $B$ at most $1+2t^a+2t^{n-2-a}+7t^{n-2}$, with $a$ the shorter path length. If a square is present then $a=3$, otherwise $a\ge5$. There is no other cycle of length four since the two paths together have length at least eight. The expression is largest at the smallest allowed $a$ by convexity and symmetry.


## 6. Sum through eighteen and resulting sufficient condition

Here are the charged degree vectors after setting aside the eight-link and six-pair supports. The last columns are upper bounds in units of $10^{-12}$ **before** the common factor $1.080704/.967086$. A count in the odd column includes all nonzero flux vectors.

| $n$ | Neutral vectors | Vectors with odd flux | Neutral bound | Odd bound |
|---|---:|---:|---:|---:|
| 10 | 256608 | 5184 | 10179361687 | 56116175 |
| 12 | 4192452 | 445824 | 4912238512 | 128549082 |
| 14 | 88337304 | 25160544 | 3771330561 | 245124221 |
| 16 | 1628077968 | 909956592 | 2584716910 | 287466713 |
| 18 | 30423362400 | 27985549356 | 1304121912 | 264853293 |
| Sum of bounds | | | **22751769582** | **982109484** |

For example at ten, 127008 of these vectors have a single four-valent site and need one additional invariant direction. Another 2592 have two such sites, all fundamental edges and dimension four. There are 41472 bridges, 72576 graphs with a one-link doubled path between two other paths, and 18144 with longer doubled paths. **Counting clarification, 26 December.** The number of directions charged is $269568$, in agreement with Route C. The number previously unselected is $266976$, in agreement with [Route A MH1H §3.2](mass_gap_swarm_20261221/route_a_pressure/MECHANISM_HUNT1H_OMEGA_STAR_CLOSURE.md). In fact the 2592 supports with two four-valent sites are the three-staple books, consisting of one link and three of its four detours around a square. These $648\binom43$ examples are distinct since the two four-valent sites determine the central link. A product of one square and a simple hexagon is already selected on each support by the [joint list](WILSON_JOINT_POLYGONS.md#1-which-electric-features-have-been-included). Each needs three additional directions. Formula (2) pays for all four, as a safe upper bound. The original text called the larger count the number remaining. This change leaves the estimates unchanged. The bounds on the 41472 bridges and on the 124416 neutral single-vertex replacements, after the common factor, are respectively below $.000208$ and $.002680$. The table does not add any separate estimate for those same graphs.

The common factor gives **$.025425$ neutral and $.001098$ in the other sectors** in normalized trace. Denote the new uncharged raw trace by $B_{\rm branch}$. It is enough that
$$
 \boxed{ B_{\rm branch}(|k|<200)\le .00153\quad\Longrightarrow\quad
         U(4;6^3)<.01030\quad\Longrightarrow\quad g_{\rm lattice}\ge .0102 .}
$$
Indeed use the same prices as [the mixed staple calculation](WILSON_STAPLE_PRODUCTS.md#5-revising-the-cubic-comparison), adding $.025425$ to the normalized neutral trace and raising $y$ to $.003408$ in the flux term. The slope check is $2(.003045/3+.003408)+.000454+.00241/1.67219<.14998$. Under the displayed hypothesis, failure would imply
$$
\begin{aligned}
 .01030\le{}&.004811\cdot.191773+.000477\cdot.039705+(.14998-.000477)\cdot.009019\\
  &+.014935\cdot.04667+(.14998-.014935)\cdot.005960\\
  &+.028394\cdot.012044+(.14998-.028394)\cdot.002065\\
  &+.14998\left(.00146+.003352+.007614+.025425+
                        \frac{.00153+.000876}{1.67219}\right)\\
  &+3(.003045/3)^2+2(.003045/3)\cdot.003408+.003408^2 < .01030 .
\end{aligned}
$$
The new hypothesis is open. In particular even [the separated six-by-eight sum in Route C](mass_gap_swarm_20261221/route_c_crossover/MECHANISM_HUNT3L_CLOSE_OMEGA_STAR.md) has an upper bound larger than this allowance after normalization. The shared-vertex six-by-eight cases already occur at $n=14$ here. This is a sufficient comparison on a fixed lattice.

~~~sh
python3 -B scripts/wilson_branch_trace.py
~~~

The enumeration represents 4963359030 walks at degree 18 rooted at a repeated vertex, in addition to the shorter lengths. It reduces to 119383 entries over 24637 bins for all six lengths. The interval calculations agree at 160 and 256 bits. The Lean checks cover finite scalar implications, the mixture, some sums and the final comparison. They leave the integrals, walk enumeration and interval calculations as external arguments.
