# Sharp energy cost of fixing a grid in four dimensions

23 December 2026 · Research proof for review · [Sparse grid test](WILSON_CLAMPED_GRID.md) · [Coulomb estimate on an open cube](WILSON_CUBE_COULOMB.md)

## 1. Claim

Use a periodic four-dimensional $SU(2)$ lattice, with each period an integer multiple of $m\ge2$ and at least $4m$. Grid nodes are sites with all coordinates divisible by $m$. The grid $\mathcal G$ consists of the straight paths of length $m$ joining neighboring nodes, including their vertices. Put
$$
 E=\sum_p |1-U_p|^2,\qquad L=\sum_{e\in\mathcal G}|1-U_e|^2,\qquad
 F=\sum_{\text{grid paths }P}|1-U(P)|^2 .
$$
Count each positive cell once. The norm is unit quaternion chord. There is an absolute $C$ such that
$$
 \begin{aligned}
 \inf_{g=1\ {\rm on\ }\mathcal G}
         \sum_{xy}|g_x-U_{xy}g_y|^2 &\le C m^3(E+L),\\
 \inf_{g=1\ {\rm at\ nodes}}
         \sum_{xy}|g_x-U_{xy}g_y|^2 &\le C(m^3 E+m^2 F).                 \tag{1}
 \end{aligned}
$$
The bounds also hold locally on each half-open cell of side $m$, summing over edges starting there and using the right hand energies on a fixed enlargement by $O(m)$, with a **single** gauge for all cells in each assertion. All estimates include arbitrarily rough fields. The first bound with $L=0$ has optimal order $m^3$ even at arbitrarily small amplitude. The power $m^2$ multiplying $F$ in the second is also optimal.

Consequently the bottom of the flat plaquette Hessian on the orthogonal gauge slice with grid links fixed has order $m^{-3}$. The slice uses variations vanishing on the grid links, orthogonal to gradients of vertex functions vanishing on grid vertices. Fixing the products alone has the same effect on the quotient by the extra internal gauge freedoms when the norm is minimized with the appropriate constraints. See §6 for the precise estimates.

## 2. What an open cube controls on a line

Write $E_Q$ for the face sum on an open cube $Q$ of side $s$. If $E_Q\le\epsilon$ with an absolute sufficiently small $\epsilon$, the [open cube theorem, §§1–3](WILSON_CUBE_COULOMB.md) provides a gauge $g$ with log links $A_e$ satisfying
$$
 \|A\|_4^2+\|\nabla A\|_2^2+s^{-2}\|A\|_2^2\le C E_Q.                   \tag{2}
$$
Here the middle term sums differences of links of a common orientation wherever defined. The estimate follows from the divergence condition, the first-difference identity there and the small-action result. One may assign $g=1$ at a chosen vertex by right multiplication.

For a scalar $f$ on any transverse three-cube of side $s$ and any vertex $z$,
$$
          |f(z)|^2\le C\big(\|Df\|_2^2+s^{-3}\|f\|_2^2\big).
$$
Indeed compare its value with averages on nested cubes of doubling sizes through the entire cube. At size $r$ the change of averages is at most $C r^{-3/2}$ times the norm after subtracting the mean on the larger cube. By the coordinate path Poincaré estimate this is at most $C r^{-1/2}\|Df\|_2$, summable on dyadic scales. The last scale may be shorter than a doubling. Thus on **any** axial line in $Q$, summing the preceding bound in the line direction for that link component,
$$
                 \sum_{e\ {\rm along\ line}} |A_e|^2\le C E_Q .          \tag{3}
$$
The power gain here uses the three transverse dimensions.

## 3. Local frames and their agreement

For each grid node $i$ use the lifted open cube $Q_i=i+[-2m,2m]^4$. If a boundary is identified in the torus, use the field pulled back from the torus, counting repetitions. Only the middle portions of these frames will be used. Set $E_i=E_{Q_i}$, $L_i$ the grid-link energy in this cube, $B_i=E_i+L_i$. Call it regular if $E_i\le\epsilon$. For each regular cube use the gauge $g_i$ of (2) with $g_i(i)=1$.

Suppose $i,j$ are regular and differ by at most $m$ in each coordinate, using appropriate lifts. On $R=i+[-m,m]^4\subset Q_i\cap Q_j$ one has
$$
              \sup_{z\in R}|g_i(z)-g_j(z)|
                          \le C\sqrt{m(B_i+B_j)} .                    \tag{4}
$$
Indeed follow a grid path from $j$ to $i$ of length at most $4m$ using at most four straight segments. On it $|g_j(x)-g_j(y)|\le |A_{j,xy}|+|1-U_{xy}|$. By (3) and Cauchy the change from the value one at $j$ costs $C\sqrt{m B_j}$. For the relative frame $k=g_i^{-1}g_j$, each difference has norm at most $|A_{i,xy}|+|A_{j,xy}|$. The four-dimensional telescoping estimate of [the open cube theorem, (3)](WILSON_CUBE_COULOMB.md#2-estimates-for-linear-fields) now bounds its oscillation in $R$ by $C\log(2m)(\sqrt{E_i}+\sqrt{E_j})$. Use $\log(2m)\le C\sqrt m$. The same path argument starting at $i$ shows that $|g_i(z)-1|\le C\sqrt{m B_i}$ on the grid within $R$.

Partition vertices into half-open cells $i+\{0,\ldots,m-1\}^4$. Call a cell exceptional if at least one of its 16 corner cubes is irregular. Defer these cells to §5. Use the usual multilinear nonnegative weights
$$
        \theta_i(x)=\prod_{\mu=1}^4(1-|x_\mu-i_\mu|/m)_+
$$
periodized over node lifts. Their sum is one and their nearest-neighbor changes are bounded by $C/m$. At a nonexceptional vertex all positive weights come from regular cubes. For neighboring nonexceptional vertices $x,y$, the union $I$ of the active nodes has bounded size and all pairs differ by at most $m$ in each coordinate. Both vertices lie in the radius-$m$ cube around each of these nodes. These facts follow from the strict inequality $|x_\mu-i_\mu|<m$ for a nonzero factor and the integer spacing of the nodes.

## 4. Interpolation on the unit three-sphere

For a regular cube with $m B_i\le c_0$ put $R_i=1$. For all other regular cubes take independent Haar unit quaternions $R_i$. Choose $c_0>0$ small enough that the deterministic frames at a common vertex with positive weights are within $1/8$ of each other by (4). On nonexceptional vertices put
$$
        h(x)=\sum_i\theta_i(x)g_i(x)R_i,\qquad G(x)=h(x)/|h(x)|.
$$
Then $\mathbb E |h(x)|^{-2}\le C$ uniformly. If the total weight on random frames is at most $1/4$, alignment of the other frames gives a deterministic positive lower bound. Otherwise a random frame has weight at least $1/64$. Condition on all others. For uniform $u\in S^3$ the integral of $|a+u|^{-2}$ is bounded uniformly in $a\in\mathbb R^4$. For $1/2\le|a|\le2$ use $|a+u|^2=(1-|a|)^2+2|a|(1-\cos\theta)$ and the angular density proportional to $\sin^2\theta$. Other radii are immediate. This proves the assertion after scaling and shows almost sure nonvanishing at every vertex.

For adjacent nonexceptional vertices we have deterministically
$$
 |h(x)-U_{xy}h(y)|^2\le
       C\sum_{i\in I}|A_{i,xy}|^2+\frac C m\sum_{i\in I} B_i .         \tag{5}
$$
In the difference, first transport every frame with its weight held fixed. This costs the first term. The changes of weights sum to zero. Subtract a common frame in these terms. When all $R_i=1$ use (4). If any is random then $m\sum_{i\in I} B_i>c_0$, so even the trivial difference bound two is at most $C\sqrt{m\sum_{i\in I} B_i}$. Use the $C/m$ bound for each weight change and square. This proves (5). Normalization increases the chord by at most the factor $2/|h(x)|$. Since the right hand side of (5) is deterministic the expected normalized squared chord satisfies the same bound with another absolute constant.

Summing over the links of a cell, (2) gives $C m^2\sum E_i$ for the first term, and the $O(m^4)$ occurrences of the second give $C m^3\sum B_i$, all on a fixed enlargement. Now change $G$ to one on the grid. At a grid vertex the squared change is bounded by $C m\sum B_i$ using §3 when all terms are deterministic, and by the same bound with a larger constant if any is random. This follows also from $|h/|h|-1|\le2|h-1|$. There are $O(m)$ grid vertices per cell and bounded degree, so these changes cost at most $C m^2\sum B_i$ per cell.

A simultaneous deterministic choice is possible. Regard each cell's sum over outgoing edges with both endpoints nonexceptional as a nonnegative cost. Each depends on at most a fixed number of random rotations, and each rotation affects at most a fixed number $K$ of cells. Choose the rotations successively. For each affected cost its conditional expectation averaged over the next rotation equals its present conditional expectation. By Markov and a union bound one can keep all affected expectations within a factor $2K$ of their previous bounds. Zero expectations stay zero almost surely. Exclude the null set of choices violating almost sure nonvanishing at any remaining vertex as well. Each cost incurs this factor only a bounded number of times. This proves the local assertion on these links.

## 5. Arbitrary curvature in the exceptional cells

Each exceptional cell has at least $\epsilon$ face energy in a fixed enlargement. Pay the trivial cost four on all edges crossing its boundary, at most $C m^3$, and at all edges incident to grid vertices there, at most $C m$. It remains to select frames for the interior.

Here are details for all $m$. Enclose the cell in a cube of $s$ vertices per axis, $s$ the least power of two at least $m$, with the same lower corner. If its face energy is small use (2) there. Otherwise bisect in all four directions into disjoint cubes of half as many vertices, paying the trivial bound on the $O(s^3)$ crossing links. Continue on each remaining cube until regular or a singleton. At side $r$ the sum of all costs for bisections is at most $C r^3/\epsilon$ times the energy of the enclosing cube, by disjointness on this scale. The geometric sum is $O(m^3)$ times that energy. The regular terminal cubes have disjoint internal faces, so (2) costs at most $C m^2$ times the same energy. Restrict back to the original cell and set the grid frames equal to one. This proves the first assertion of (1) simultaneously on every cell.

For the second assertion, by a gauge equal to one at nodes, distribute each product evenly over its $m$ links by a shortest $m$th root. The path interiors are disjoint so this is possible for all paths at once. Then $L\le(\pi^2/4m)F$ by the chord versus angle comparison, also locally on a fixed enlargement. Apply the first assertion and compose the gauges.

## 6. Matching obstructions and the flat Hessian

Orient axis one and let $n_1$ be its period. For $0<\beta n_1\le1$ take every link in that direction equal to $\exp(\beta T)$ for a fixed unit imaginary quaternion $T$, **except** the grid lines where it is one. Take the other links equal to one. Along each off-grid parallel circle the product is $\exp(n_1\beta T)$, with chord unchanged by gauge transformation. By telescoping and Cauchy the squared chords on that circle sum to at least $c n_1\beta^2$. With $V$ sites the total is at least $c V(1-m^{-3})\beta^2$ under every gauge. Exactly $6V/m^3$ positive faces have nontrivial chord, each at most $\beta$. Thus the required constant is at least $c'(m^3-1)$ even for $L=0$.

If instead every parallel link is $\exp(\beta T)$, then $E=0$, the same lower bound holds on all circles, and $F\le (V/m^4)(m\beta)^2$. This proves the second sharp power.

To linearize the upper bound take $U_e=\exp(\beta a_e)$, $a_e=0$ on the grid, and let $\beta\downarrow0$ at fixed periods. The optimizing gauges in the first bound approach one at rate $O_{\rm torus}(\beta)$ along paths from the grid, by (1) and telescoping. Pass to a subsequence of their log fields divided by $\beta$. This yields
$$
         \inf_{\phi=0\ {\rm on\ grid}}\|a+D\phi\|_2^2
                       \le C m^3\|da\|_2^2 .                           \tag{6}
$$
The earlier example has zero ordinary divergence, giving Rayleigh quotient $6/(m^3-1)$ on the orthogonal slice itself. For variations with zero grid path sums the second bound similarly gives (6) with the infimum over potentials vanishing only at nodes, and the same example applies. Thus the loss is present even with the optimal gauge quotient. A fixed-forest coordinate system may lose more.

This controls the deterministic energy and the scale of the quadratic inverse. It does not bound the nonlinear periodic pressure difference at the growing spacings required in [the sparse grid test](WILSON_CLAMPED_GRID.md).

