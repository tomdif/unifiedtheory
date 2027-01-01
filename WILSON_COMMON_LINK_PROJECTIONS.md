# What the moment rows force on a pair of links

29 December 2026 · Finite inequalities for review · [Original moment rows](WILSON_QUANTITATIVE_MOMENT_ROWS.md) · [Main bound](WILSON_LINK_ROW_COERCIVITY.md)

## 1. A local quantity with no cutoff parameter

On a periodic four-dimensional lattice with periods at least ten use one representative per geometric link. Use any strictly positive probability density with plaquette interactions relative to product Haar. Take the equilibrium $L^2$ space, $Q_i$ identity minus conditional expectation omitting link $i$, $a_i=Q_i h$, and $E=\sum_i\|a_i\|^2$ for a real reading $h\in L^2$. Let $i\sim j$ mean distinct links on one square, and $i\sim_o j$ opposite links of one square. Write $d_{ij}$ for displacement of midpoints from $i$ to $j$ in ticks, choosing shortest components. Define
$$
 \begin{aligned}
 b_i&=a_i+\sum_{j\sim_o i} Q_i a_j,\qquad
 v_i=\sum_{j\sim i} d_{ij}Q_i a_j,\\
 N_4&=\sum_{\substack{0<|d_{ij}|\le4\\ i\not\sim j}}\|Q_i Q_j h\|^2,\qquad
 B=\sum_i(\|b_i\|^2+\|v_i\|^2)+N_4 .
 \end{aligned}                                                       \tag{1}
$$
Use ordered pairs, including consecutive collinear ones in $N_4$. Noncofacial distinct links have commuting projections. Only the opposite row and the first moment row occur in (1).

For any set $S$ of links let $J_S$ be orthogonal projection onto $\bigcap_{i\in S}\operatorname{ran}Q_i$. Write $J_{ij}$ for $J_{\{i,j\}}$. This is defined even if the links interact. For each $i\in S$ we have $Q_i J_S=J_S Q_i=J_S$. In particular
$$
               \|J_S a_k\|\le\|Q_i Q_k h\| .
$$
For two noninteracting links $J_{ij}=Q_i Q_j$.

**Claim.** With an absolute constant, independent of the density and of the periods,
$$
                      \sum_{i\sim j}\|J_{ij}h\|^2\le C B .          \tag{2}
$$
For opposite $i,j$ put $J=J_{ij}$. Project $b_i$ by $J$. The two terms at $i,j$ give $2Jh$. Each of the other five opposite neighbors of $i$ is noncofacial with $j$ and within distance two of it. This proves the opposite part after squaring and summing.

## 2. A corner of a square

For perpendicular $i,j$ at the same vertex orient both outward there. Call their directions $u,w$, signed unit coordinate vectors. Let $m$ be the parallel translate of $i$ by $w$, and $l$ the translate of $j$ by $u$. With $J=J_{ij}$ put
$$
                       x=Jh,\quad y=J a_m,\quad z=J a_l.
$$
Then
$$
      J b_i=x+y+e_1,\quad J b_j=x+z+e_2,\quad
      J(w\cdot v_i)=\tfrac12 x+y+\tfrac12 z+e_3 .                   \tag{3}
$$
In the first line of the calculation, only $m$ of the opposite neighbors of $i$ is cofacial with $j$. The assertion for $l$ is its reflection. In the moment, only the two faces using $i$ in the $u,w$ plane can contribute. The face on the $w$ side gives the three terms displayed, with distances measured from midpoints. All three links other than $i$ on the $-w$ face are noncofacial with $j$, including the collinear continuation of $j$.

Thus each error is bounded by a sum of at most five norms from $N_4$ before squaring. The combination
$$
     (x+y)+\tfrac12(x+z)-(\tfrac12 x+y+\tfrac12 z)=x
$$
isolates the desired component. Squaring and summing proves (2) since all incidences come from a fixed neighborhood of bounded size.

The result charges only the joint component of an interacting pair. For instance $J_{ij}$ kills a sum of a function missing $i$ and one missing $j$. A product of the two conditional residuals need not do so. [Small commutators](WILSON_COMMUTATOR_STEPS.md) will detect this joint component using gauge invariance.

[Checks](scripts/wilson_link_row_checks.py) · [Record](data/wilson_link_row_checks.json) · [Scalar deductions](UnifiedTheory/Audit/WilsonLinkRowBounds.lean)
