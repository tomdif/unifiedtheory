# A single rational check of the local spin estimates

24 December 2026. Independent proof and verifier for review. The prices
are those of Route C [Wave 25](mass_gap_swarm_20261221/route_c_crossover/WAVE25_PILLAR4_DEGREE_SPLIT_SPINFOAM_AND_HEAT_KERNEL_0642.md)
and [Wave 26](mass_gap_swarm_20261221/route_c_crossover/WAVE26_PILLAR4_SPINFOAM_PAST_0642_AND_1AXIS_DECIMATION.md).
They supply the local input to [vertex closure](WILSON_VERTEX_CLOSURE.md).
The [new verifier](scripts/wilson_vertex_moments.py) uses only the Python
standard library. It imports no swarm code and reads no saved tables.
[All partition counts and inequalities](data/wilson_vertex_moments.json)
are reproducible with

~~~sh
python3 -B scripts/wilson_vertex_moments.py
~~~

## 1. From links to a graph on at most eight vertices

Label each active face $p$ by an integer $k_p\ge1$, with representation
of spin $k_p/2$ and dimension $d_p=k_p+1$. Integrate the product
$\prod_p d_p\chi_{k_p/2}(U_p)$ over independent Haar links. Resolve
each trace into matrix entries. The link integral is the orthogonal
projector onto the invariant subspace of the tensor product of the
incident representations with duals for reverse traversals. Indeed the
Haar average of a unitary representation is self-adjoint and fixes
exactly its invariant vectors. A reversed matrix entry is a conjugate
entry with the two indices swapped.

Insert an orthonormal basis resolution of each projector. This writes
the integral divided by $\prod_p d_p$ as a contraction of vertex tensors.
At each vertex a basis vector or its conjugate arrives for each incident
link, with one index for each face on that link. Contract the two indices
at each face corner to obtain the vertex tensor as a function of the
incident basis labels. The only variables shared between vertex tensors
are the basis labels, each occurring twice. Successive Cauchy–Schwarz in
these individual labels bounds the absolute contraction by the product
of vertex Hilbert norms. It requires no partition into two colors.

At $v$ form the graph $\Gamma$ with nodes the incident links and edges
the active face corners. It is a subgraph of $K_{2,2,2,2}$, pairing
opposite directions. Its edge labels are the corresponding face spins.
In the squared norm, summing the basis vector times its conjugate at
each node restores the projector. Write each such projector as a Haar
integral, orienting incident links away from $v$. At a corner the two
occurrences have opposite traversal, so the matrix contraction is
$\sum_{a,b}D^k_{ab}(x_i)\overline{D^k_{ab}(x_j)}
=\chi_{k/2}(x_i x_j^{-1})$, or its conjugate, which has the same value.
Consequently the factor assigned to the vertex is
\[
 V(\Gamma)=\prod_{q\in E(\Gamma)} d_q^{1/4}\sqrt{I(\Gamma)},\qquad
 I(\Gamma)=\int\prod_{q=ij}\chi_{k_q/2}(x_i x_j^{-1})\,\prod_i dx_i .
 \tag{1}
\]
This proves $I\ge0$ for any such labelled graph, also after identifications
that create parallel edges. For an arbitrary multigraph the same proof
starts with the contraction of the invariant projectors at its nodes
against the pairwise index contractions. Loops evaluate at the identity.

The desired upper bound on $V$ uses the following prices. Write $d$
for a node's total degree and $h$ for the number of incident **high**
edges (labels $k\ge2$). A pure node costs $\sqrt{g_d}$, where
\[
 g_{2,\mathrm{flat}}=1,\quad g_{2,\mathrm{bent}}=2^{1/6},\quad
 g_4=2(73/324)^{1/6},\quad g_6=2^{3/2}(581761/746496)^{1/8}.
\]
At degree zero take one. Flat means the two neighbors are opposite.
Odd pure degree gives zero by changing the sign of that Haar variable.
At a high node the price is $\exp((D_d+h-1)/100)$, where
$(D_1,\ldots,D_6)=(-10,-2,1,16,38,61)$.
Each high edge of dimension $d_q$ separately costs
$(d_q/2)^{3/4}e^{-2/100}$. Multiplying over all lattice vertices squares
each node price and takes the fourth power of each face price.

## 2. Collapsing the unbounded labels

For a nonloop edge $q=ij$, omit that edge in the integrand of (1) and
integrate the remaining factors at fixed $g=x_i x_j^{-1}$. The result
$M(g)$ is central and has a finite character expansion, since products
of matrix coefficients belong to finite tensor products. Its coefficients
are the integrals (1) with the different labels restored at $q$, by
orthogonality and reality of the characters. They are all nonnegative.
Evaluating at the identity therefore gives
\[
                d_q I(\Gamma)\le M(1)=I(\Gamma/q).
\]
Take a spanning tree in each nonsingleton high component. The trees
form a forest with $f$ edges in $r$ nonsingleton blocks, using $f+r$
nodes. Contract their edges successively. Each tree edge then costs
$d_q^{-1/4}$ in (1). Every other internal edge, high or fundamental,
becomes a loop and costs $d_q^{3/4}$. The $m$ edges between blocks
are fundamental. Denote their quotient multigraph by $G$.

Divide by the proposed high-edge prices. For every forest edge
the dimension ratio is $2^{3/4}/d_q\le 2^{3/4}/3$. Every other
internal edge costs $2^{3/4}$ after the same division. If $H$ is
the number of high edges, the high-node and high-edge exponential
terms in the proposed bound have combined exponent
\[
  \frac{\sum_{i\text{ high}} D_{d_i}+\sum_{i\text{ high}}(h_i-1)-2H}{100}
       =\frac{\sum_{i\text{ high}} D_{d_i}-f-r}{100}.
\]
Thus for $J$ internal edges it suffices to check
\[
 \frac{2^{(3J+m)/4}}{3^f}\sqrt{I(G)}
 \le
 \exp\left(\frac{\sum_{i\text{ high}}D_{d_i}-f-r}{100}\right)
                      \prod_{\rm singletons}\sqrt{g_{d_i}} .       \tag{2}
\]
This eliminates every large label **uniformly**. A missing internal
edge can be added to the count, raising the log of the left side by
$(3/4)\log 2$ and the exponent on the right by at most $46/100$.
The former is larger since $\log 2>2/3$. Hence use all available
internal edges. The calculation is an upper bound after contraction,
so no admissibility of this enlarged assignment is required.

## 3. Enumerating quotient graphs

Partition the eight signed directions into the high components and
the remaining singletons. A block can be connected unless it consists
of just two opposite directions. The verifier generates all 4140
partitions and checks that the signed permutations give a disjoint
cover of the 3411 allowed ones. There are 55 nontrivial representatives
and one all-singleton representative.

Between blocks $i,j$ allow multiplicities from zero to $c_{ij}$, the
number of nonopposite original pairs. Require every quotient degree
even, by the Haar sign test. The enumeration chooses rows in reverse
order with the degree parity at the current node fixed by previously
chosen incident edges. An independent check of the number of rows of
the completed enumeration in each class is the parity projector
\[
 2^{-n}\sum_{\sigma\in\{-1,1\}^n}\prod_{i<j}
               \sum_{a=0}^{c_{ij}}(\sigma_i\sigma_j)^a ,
\]
where $n=8-f$. No multiplicity factor is needed in (2), which is an
inequality for each individual graph.

At a degree-two singleton allow the smaller flat price whenever the
two target blocks, with repetitions, can be the images of some opposite
pair of directions. This is a necessary test for flatness. At a
nonsingleton block, let $s_i$ be each member's internal degree after
including all internal edges. For total external degree $t$ use
\[
 \min_{\sum t_i=t,\ 0\le t_i\le6-s_i}\sum_i D_{s_i+t_i}.
\]
The script computes these minima by adding one member at a time,
taking the minimum of the previous value plus $D_{s_i+t_i}$ for each
legal $t_i$. The independent minima at different blocks may be
incompatible, which only lowers the right side. Call the sum of the
minima minus $f+r$ the integer $b'$.

## 4. One exact integration recurrence

Identify $SU(2)$ with the unit sphere in $\mathbb R^4$. A fundamental
edge contributes $2x_i\cdot x_j$. At a vertex of degree $2s$ use
a standard four-dimensional Gaussian in polar coordinates and the
radial moment $2^s(s+1)!$. The Gaussian moment pairs its $2s$ slots.
For each pairing remove the vertex and reconnect each paired pair of
neighbors. A repeated neighbor gives factor two and no new edge.
The remaining pairs give new fundamental edges including multiplicities.
Sum the resulting graph integrals and divide by $(s+1)!$.
Indeed the numerator $2^{2s}$ at the original slots leaves $2^s$
after radial division, one factor of two for each substituted pair.
For two vertices with $2s$ edges the result is the Catalan number
$(2s)!/[s!(s+1)!]$, also obtained by integrating the first coordinate
of the uniform sphere. The same recurrence handles all sizes, including
$I(K_4\text{ with each edge doubled})=121/36$.

Raise (2) to power 48. With $n_b,n_4,n_6$ counting bent degree-two,
degree-four and degree-six singletons, the resulting rational test is
\[
 \frac{2^{12(3J+m)-4n_b-24n_4-36n_6}I(G)^{24}}{3^{48f}}
 \left(\frac{324}{73}\right)^{4n_4}
 \left(\frac{746496}{581761}\right)^{3n_6}
 \le \exp(48 b'/100).                                            \tag{3}
\]
For the right side evaluate the Taylor polynomial of degree 79 at
$3b'/100$, verify positivity, raise to power 16 and round down to
a multiple of $2^{-192}$. The remainder before taking powers has
the sign of $x^{80}$ by Taylor's theorem. The comparison uses only
integers. At $b'=0$ the lower bound is exactly one, allowing equality.

| Forest size | quotient graphs over representatives | upper bound for the ratio in (3) |
|---:|---:|---:|
| 0 | 131072 | 1 |
| 1 | 41472 | .947239 |
| 2 | 47604 | .897262 |
| 3 | 19230 | .007527 |
| 4 | 6210 | .014384 |
| 5 | 732 | .027487 |
| 6 | 49 | .074202 |
| 7 | 1 | .519669 |

There are 7230 distinct tuples in the final comparisons. All mixed
inequalities are strict. This checks the local spin input separately
from the spatial counting argument. It makes no assumption about a
critical coupling or the continuum dynamics.
