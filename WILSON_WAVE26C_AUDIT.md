# Two corrections to Route C, and a way to read off the lattice spectrum

24 December 2026. Local audit for review. References are to
[Wave 25C](mass_gap_swarm_20261221/route_c_crossover/WAVE25_PILLAR4_DEGREE_SPLIT_SPINFOAM_AND_HEAT_KERNEL_0642.md),
[Wave 26C](mass_gap_swarm_20261221/route_c_crossover/WAVE26_PILLAR4_SPINFOAM_PAST_0642_AND_1AXIS_DECIMATION.md)
and [the Route E report](mass_gap_swarm_20261221/route_e_redteam/AUDIT_WAVE26C_SPINFOAM_PAST_0642.md).
The [pair calculation](WILSON_SPINFOAM_PAIRS.md) uses the corrected argument.

## 1. The edge count

The inference about the four transverse graphs in Wave 26C §2.1 is false.
Inside the unit four-cube take the boundary of the 123 cube at coordinate
$4=0$ and the boundary of the 124 cube at coordinate $3=0$. Remove the
shared 12 square from both. The union has ten plaquettes, every edge
has degree two, and the edge counts in the four directions are
$6,6,4,4$. It is connected through edges. All four spans are one.
The cross section perpendicular to direction 3 is a single square.
This disproves the intermediate bound 24. The needed lower bound **20**
is sharp even in this case.

Here is a replacement proof. For any nonempty finite edge-connected set
of plaquettes with at least two plaquettes at each support edge, the graph
in each occupied transverse slab has minimum degree two. Vertices are
parallel support edges crossing the slab, graph edges are plaquettes
crossing it. The graph has at least four vertices and four edges by
girth. If the span along an axis is $T\ge1$, count crossing edges
and, in each occupied slab, the distinct bottom transverse edges of
its crossing plaquettes. Include also the top transverse edges of the
last slab. This gives $8T+4$. In particular $T\ge2$ suffices.

If all spans are at most one, fewer than three directions are impossible.
In three directions a single square forces the entire unit cube boundary.
For four directions, form a graph on the four axes by joining $i,j$ when
some $ij$ square occurs. Its minimum degree is at least two because the
transverse graph $G_i\subset Q_3$ at $i$ contains a cycle. For each
direction of degree three, $G_i$ uses all three transverse directions and
has at least six vertices. A four-cycle lies in a face, and five vertices
with minimum degree two would contain $K_{2,3}$, impossible since two
distinct cube vertices have at most two common neighbors.

If two or more directions have degree three we have $6+6+4+4$.
The number of degree-three directions is even. The only remaining axis
graph is a four-cycle. Each $G_i$ then consists of one or both complete
squares in the two allowed directions, with the remaining coordinate
fixed on each square. Two squares already give $8+4+4+4$. If all
four graphs are single squares take adjacent axes $i,j$ with other
neighbors $k,l$, respectively. These are distinct. The $ij$ plaquettes
in $G_i$ occur at both levels of $k$ while those in $G_j$ are all at
one level of $k$, a contradiction. No spin parity was used.

For a torus with sides at least 30 any connected support with fewer than
20 edges lifts to the cover, since any noncontractible cycle uses at
least 30 edges. For the clamped bounds on larger supports in the
enumeration it is only the **prefix** that must lift.

## 2. Numerical replay and the direction of rounding

A fresh build of the integer engine with warnings as errors and a replay
of all four Wave 26C Python blocks agreed with the stored JSON after
removing runtime fields. The six Lean deductions in CheckWave26Algebra
also checked. This verifies reproducibility. The edge argument above is
one reason to check the mathematics separately.

With $\mu=N_F/2^{50}$ the quantity certified by these particular integers
is $8\log(\lambda/(1+\mu))$. The following endpoints enclose that number.
They do **not** enclose the true spectral gap from above.

| Law | $b$ | $\lambda$ | $N_F$ | lower | upper |
|---|---:|---:|---:|---:|---:|
| HK | .642 | 411/400 | 28591912136230 | .016408295122 | .016408295123 |
| HK | .649 | 1009/1000 | 9810399496919 | .002272789641 | .002272789642 |
| Wilson | .353 | 503/500 | 6199903255078 | .003924459244 | .003924459245 |

In particular the .649 row does not establish $\ge .002273$ by itself.
The .642 row does establish $\ge .016408$. One can also use the .648
witness for all smaller couplings and retain $\ge .0251146$ on its domain.
[The script](scripts/wilson_spinfoam_pairs.py) checks all 14 rows and the
20-edge example. The output in [the data file](data/wilson_spinfoam_pairs.json)
uses outward integer rounding in units of $10^{-12}$.

The heat-kernel convention is $c_k=\exp(-k(k+2)/(2b))$. Complex analyticity
at $b=0$ would be too strong. The natural expansion variable there is
$q=\exp(-1/(2b))$. A Wilson coupling obtained by matching $c_1$ has
different higher coefficients and requires its own certificate. A number
quoted for an abelian model has no role in this proof.

## 3. Removing a parity restriction on the periods

In (1.2) of Wave 25C put absolute values inside the sum over intertwiner
indices. Each summation variable occurs in exactly two distinct factors,
one at each endpoint of its link. Apply Cauchy–Schwarz in just this variable
with all other variables fixed. Replace each of the two factors by the
square root of the sum of its squared modulus in this variable. Repeat
for every variable. The result is the product of the full vertex
$\ell^2$ norms, exactly (1.3), on any loopless graph. This argument works
also when two factors share more than one variable. All local vertex links
are the same for the large odd periods as for the even ones. Thus large
odd spatial periods are allowed as well. Nothing here asserts the same
numerical test on small tori.

## 4. Absolute clusters with one specified link

Let the hard-core objects $P$ be nonempty edge-connected plaquette sets
with weight $w(P)$ after integration, support the **links** they use,
$E(P)$ the support size. Two objects conflict if they share a link,
including copies of the same object. Suppose uniformly in the torus and
the specified link $e$ that
\[
 \sum_{P\ni e}|w(P)|\lambda^{E(P)}\le\mu<\lambda-1,
 \qquad \alpha=\log\frac{\lambda}{1+\mu}.
 \tag{1}
\]
The finite partition function, with constant plaquette coefficients
removed, is the hard-core sum by expanding in the selected nonconstant
plaquettes and integrating independent link variables. A degree-one link
kills a term by Haar integration.

For clarity here is a direct cluster bound. In the formal log of the
partition function the coefficient for a labelled ordered list of $n$
objects is $1/n!$ times the alternating sum over connected spanning
subgraphs of its conflict graph. This follows by expanding the pair
factors $1-1_{\rm conflict}$ and decomposing graphs into connected
components. Root a connected graph at label one, record its distance
levels, and choose as parent the smallest adjacent label at the preceding
level. For a fixed resulting tree the optional edges in the conflict graph
are exactly the same-level edges and those to a preceding level with label
larger than the chosen parent. All subsets of them give the same tree.
Thus the sum cancels unless in particular all siblings are mutually
compatible. Its absolute value is at most the number of rooted spanning
trees with that property.

Give a vertex $P$ the absolute weight $v(P)=|w(P)|e^{\alpha E(P)}$.
For fixed root $P$ the sum over labelled trees with compatible siblings,
weighted by $1/(n-1)!$, is at most $|w(P)|\lambda^{E(P)}$.
Indeed truncate the height and argue by induction. Splitting off the
unordered children gives the usual $1/j!$ for $j$ ordered child subtrees
by partitioning the remaining labels and choosing their roots. Assign
each child the first link it shares with $P$ in a fixed ordering.
The assignments are injective among siblings, so the sum over the
children and their descendants is at most
$\prod_{e\in P}(1+\sum_{R\ni e}|w(R)|\lambda^{E(R)})\le(1+\mu)^{E(P)}$.
Multiply by $v(P)$ and pass to the limit. Marking any one object through
a given link costs at most a factor $n$, changing $1/n!$ to
$1/(n-1)!$ after relabelling. Hence all absolute **log** terms whose union
uses this link, weighted by $e^{\alpha\sum E(P)}$, sum to at most $\mu$.
This also justifies the formal log by absolute convergence, first scaling
all activities near zero and then continuing to one.

## 5. Temporal wrapping and the entire finite spatial spectrum

Fix a finite spatial torus $X$ with $|X|$ sites. Assume (1) at this $X$
for all large time periods. Write $Z_t$ for the periodic partition function
at time period $t$. For a cluster on a temporal circle count the distinct
time slabs crossed by its plaquettes. For **each** crossed slab the transverse
graph of at least one object supplies four crossing links and four
distinct bottom spatial links. The sets counted for different slabs are
disjoint. Thus if $t$ slabs are crossed the sum of support sizes is at
least $8t$, including for a cluster covering a whole circle.

All terms crossing fewer than $t$ slabs in $\log Z_t$ cancel against
the corresponding terms of $\frac12\log Z_{2t}$. Indeed a cluster is
connected, so its time projection is a point or an interval of consecutive
slabs unless it covers the circle. Normalize its initial slice to zero,
cutting at a missing slab. Both circles have identical lists of these
normalized clusters with span below $t$, including the same link
identifications, weights and conflicts. There are respectively $t$ and
$2t$ choices of initial slice. This works even at span $t-1$. The
constant plaquette normalization cancels as well. Summing the estimate
of §4 over the $4t|X|$ or $8t|X|$ possible links gives
\[
 |2\log Z_t-\log Z_{2t}|\le16t|X|\,\mu e^{-8\alpha t}.       \tag{2}
\]

For the Wilson or heat-kernel law $Z_t=\operatorname{Tr}T_X^t$.
Indeed the time links integrate the projection to the gauge invariant
subspace. The one-step operator there is convolution by the product
of temporal plaquette kernels between two multiplications by the square
root of the spatial weight. It is positive by the nonnegative character
coefficients and has a continuous strictly positive kernel after gauge
averaging. Compactness, finiteness of the trace for powers $\ge2$,
and simplicity of the top eigenvalue follow on a finite lattice.
At zero coupling only the top eigenvalue remains.
With $z(t)=\operatorname{Tr}(T_X/\|T_X\|)^t$ we have $z(2t)\le z(t)$.
Therefore
\[
 0\le \log z(t)\le 2\log Z_t-\log Z_{2t}.
\]
For any other eigenvalue ratio $r$ we have $r^t\le z(t)-1$. Take
$t$-th roots in (2) after exponentiating, at fixed $X$. This gives
$r\le e^{-8\alpha}$ with the same rate for every allowed $X$. It avoids
having to prove a source expansion to test whether an excitation overlaps
a chosen plaquette observable.

For the vacuum on an infinite cylinder this spectral estimate bounds
connected correlations of any fixed bounded local gauge-invariant
observables separated by $s$ empty transfer steps by
$\|A\|_\infty\|B\|_\infty e^{-8\alpha s}$, by conditioning on the facing
slices in the stationary ground-state Markov chain. The same bound passes
to thermodynamic limits along such cylinders. Reflection positivity
passes to the limit on cylinder functions. The bound on a dense set of
local vectors projects out spectrum above $e^{-8\alpha}$ off the vacuum
in the reconstructed lattice space, by the even moments of each vector.
This argument concerns the periodic-limit state. It does not require
uniqueness for every choice of spatial boundary data or prove an
all-order complex source theorem. The spacing is fixed throughout.
