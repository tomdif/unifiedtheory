# Gauge orientations cannot contain a defect below one on the Wilson walls

27 December 2026 (New York) · Finite proof for review · [Wall geometry](WILSON_CELL_WALL_REDUCTION.md) · [Covered sweeps](WILSON_WALL_COVER.md) · [Short loops](WILSON_WALL_LOOP_RECORDS.md)

Use the wall law, updates $J=\sum_i(1-P_i)$, and outer wall $Z$ of [the cell calculation](WILSON_CELL_WALL_REDUCTION.md). The gauge action at vertices sends $U_{xy}$ to $g_x U_{xy}g_y^{-1}$. All spaces here are finite products of compact metrizable spaces and all readings are Borel. For $0<\gamma\le1$ write
$$
            d(f)=\gamma\langle f,J f\rangle-\|J f\|^2 .
$$
Then
$$
     \boxed{\displaystyle
       \sup_{|f|\le1} d(f)
              =\sup_{\substack{|f|\le1\\f\ \rm gauge\ invariant}} d(f).}
                                                                    \tag{1}
$$
The statement concerns the supremum, not the claim that ordinary averaging over all gauge transformations improves every test.

## 1. Interior vertices

For each interior vertex $x$ of the wall graph let $G_x$ average the gauge action at $x$ against probability Haar. The $G_x$ are commuting orthogonal projections. Each $P_i$ commutes with all gauge actions because the conditioning sigma field is gauge stable and the law is invariant. The same is true conditional on $Z$ for the interior actions.

At every such $x$ there exists a box $B_i$ strictly containing the vertex. Since the endpoints of its faces are integral in ticks, **every incident wall edge** has midpoint strictly inside this box. Hence $P_i$ takes values invariant under $G_x$ and annihilates the complement of $G_x$. Decompose into the joint subspaces of the $G_x$. On each with at least one noninvariant vertex, $J\ge1$ because one of the residuals is identity there. All subspaces reduce $J$. Therefore replacing $f$ by the average under every interior vertex preserves its bound and can only increase $d(f)$. This argument works on each fixed outer fiber.

## 2. The outer boundary as a parameter

The graph $Z$ is connected and a generic boundary configuration has stabilizer precisely the two constant central gauges. Indeed take a boundary vertex and two based elementary plaquettes in a boundary three-face. Their imaginary quaternion vectors are nonparallel almost surely under product Haar, using a private edge of each square. This also holds under the true marginal, which is absolutely continuous at each finite cutoff. A stabilizer must commute at the root with both plaquettes and hence be central there. Transport along any boundary tree proves the assertion at the other vertices.

Use a measurable representative $z_*$ for each generic boundary orbit. For example make all tree links one and orient the first two nonparallel imaginary plaquette vectors by Gram–Schmidt, lifting the resulting rotation to a unit quaternion measurably. The remaining global central sign acts trivially on the boundary. At a representative the conditional law of the interior walls is the Wilson kernel with that boundary. It is equivariant under gauges on the boundary as well as those at interior vertices. An exterior gauge taking $z_*$ to $z$ is applied to the attached links also, extending by identity at interior vertices. The two extensions given by the sign ambiguity induce the same action on interior-invariant readings because a constant central gauge on all vertices acts trivially.

Given the orbit, $z$ has the distribution of $g z_*$ with $g$ Haar on the boundary group. This follows from the gauge invariance of the true marginal by integrating the action. Suppose $f$ is already interior-invariant. Freeze $g$ as a parameter, and on each representative evaluate $f$ after applying $g$ to the full wall links. Extend this reading to that entire orbit by first bringing the boundary to the representative. The result $f_g$ is fully gauge invariant, independent of the sign choice just discussed. It can be defined as zero off the generic set. Since the updates fix $Z$ and the conditional Wilson kernels are equivariant, one has
$$
                          \int d(f_g)\,dg=d(f).
$$
Thus the supremum on invariant readings is at least $d(f)$. Together with §1 this proves (1). In particular one need not impose a test uniformly at prescribed exceptional boundary values.

## 3. Conditional expectations on three graphs

For each $i$ use the three graphs $Z\subseteq W\setminus M_i\subseteq W$. On the fully invariant subspace the projection $P_i$ is the prediction from the gauge orbit of $W\setminus M_i$. In fact the conditional expectation of an invariant function onto this graph has an invariant version, by averaging on its vertices. Gauge transformations on those vertices extend to gauges on the whole graph.

For the two inner graphs the complement of the open box consists of wall edges and their incident vertices. On a cell of the fine cubical subdivision, membership in this complement is constant in its relative interior. Equivalently discard all edges with midpoints strictly inside. No additional half-edge or attached representation at the cut needs to be observed. [The loop reconstruction](WILSON_WALL_LOOP_RECORDS.md) applies to each of the three graphs.

The conclusion removes a real class of possible slow variables unconditionally at finite lattice spacing. Nothing so far gives coercivity on invariant functions of the plaquettes and their relative orientations. Those are precisely the inputs retained in the remaining estimate.
