# Contact costs for disjoint polygon components

26 December 2026 (New York) · Proof for review · [Integer verifier](scripts/wilson_polygon_insertions.py) · [Record](data/wilson_polygon_insertions.json) · [Scalar checks](UnifiedTheory/Audit/WilsonPolygonInsertions.lean)

## 1. A bound uniform in the number of components

At Wilson $SU(2)$ coefficient $b=1.020$ on $6^3$, take the [staple product comparison](WILSON_STAPLE_PRODUCTS.md). Add the following family, with arbitrary compatible fundamental square products.

* Take at least two **vertex-disjoint simple fundamental polygons** of lengths at least six. Omit just the list of two sixes, already in the [six-link pairs](WILSON_SIX_PAIRS.md).
* Each choice of these polygons gives one unit Haar feature, the product of their fundamental traces. As before, on a new degree vector choose one such product times disjoint-link square factors. Keep previous choices first. The estimate pays for every choice, even the ones discarded.

This includes the whole invariant space when all nonsquare components are such polygons, all remaining components are simple fundamental squares, and the degree has not already been covered. At every occupied vertex in that case there are just two fundamental links. Components with branching can have additional directions.

The new trace in units of $\lambda$ is below **$.007968$ for neutral flux**, **$.001384$ for the nonzero sectors combined**, and **$.009218$ for their union**. In particular the cost is finite with no length cutoff below the geometric maximum of 216. A complementary raw uncentered trace bound $B_{\rm polygons}(|k|<200)\le.03070$ would now suffice. This estimate is open.

Two issues arise with the exponential of individual loop weights in [Wave 128 §4.1](mass_gap_swarm_20261221/route_e_redteam/AUDIT_WAVE128_OPENAI_224_225_AND_BSIMPLE_ENDGAME.md). The dilation estimate uses one row on a union. Also two simple cycles with no shared vertices can meet opposite sides of a square. For example two straight windings one lattice unit apart in a perpendicular coordinate have zero internal double contacts and **six** joint double contacts. Every edge has its double-contact degree raised from zero to one. The costs from the individual angular rows do not account for this change. The exponential calculation alone therefore does not establish its $.008362$ estimate. The following argument pays for the change. It does not rule out a better bound by other means.

## 2. A short polygon in an occupied torus

Write $\rho=1.080704/.967086$. Apply [the angular proof](WILSON_SIX_PAIRS.md#2-enumeration-and-the-full-invariant-trace) on every polygon in a collection at once. There is only one pairing and the common factor $\rho$ is used once. In a fixed row the standalone price before $\rho$ is
$$
 v(L)=g^{n_3}\left(\prod_{e\in L}a_{d(e)}+3\prod_{e\in L}b_{d(e)}\right)
$$
with internal contacts measured on $L$. All angular table entries here are the verified upper bounds. Take $f$ at least one and at least the squared ratio of any consecutive entries of either channel. A square meeting two different polygons uses exactly one edge from each, in opposite positions. Such a contact raises two degrees by one and costs at most $f$. No face of type three or four is created. The price of a collection with $c$ cross contacts is thus at most
$$
                 \rho f^c\prod_L v(L).                            \tag{1}
$$

Suppose the old set occupies $s$ vertices. Let $J$ bound the number of faces meeting exactly one old edge. Let the new polygon have $j$ such faces, so $j=4n-2n_2-3n_3$. Translate and apply a signed permutation of axes to the new polygon uniformly. Let $D$ denote disjointness of the two vertex sets, and $C$ the new cross count on $D$, zero otherwise. Then
$$
 \Pr(D)\le1-s/216,\quad
 0\le C\le M=\min(j,J),\quad
 \mathbb E C\le\frac{jJ}{2592}.
$$
Indeed one specified vertex must avoid the old vertices. A new cross contact requires a singly occupied face of each set and a specific edge on each. The symmetry group is transitive on the $4\cdot648$ incidences of one face and one of its edges. For each old incidence the new one must be its opposite in the same face. Dropping the other disjointness requirements gives the claimed expectation.

By the secant bound for $f^C$, the mean insertion price relative to $v(L)$ is at most
$$
   K_f(s,J,j)=1-s/216+\frac{jJ}{2592}\frac{f^M-1}{M}.            \tag{2}
$$
Use zero for the last term at $M=0$. This inequality holds for every old configuration. Averaging over signed permutations is legitimate within any class invariant under that action, including the class of nonzero winding without specifying its axis.

Use the [short census](WILSON_CHORD_WALKS.md#4-exact-short-lengths-and-replay) through length 18. Aggregate $v$ by length, $j$, and the boolean of nontrivial flux. For two polygons choose the longer first, taking its exact singly occupied count for $J$. Divide by two if both bins are identical. Take the cheapest common row for the two bins. For six by eight use the exact joint histogram instead. In addition to the closing lifts at length eight, include six steps in one direction with an opposite transverse pair separated by between one and five of those steps, up to cyclic order and signed axes. These exhaust simple nonzero windings, since a reversing step on the winding axis alone is impossible. There are 6480 winding polygons among 51192 at length eight. Fix a representative of each of the four six-link shapes and use the orbit size as multiplicity. Among pairs in which both fluxes vanish, **168881760** have no joint face and **17112384** more have disjoint vertices and at least one joint face. Their respective charges are below $.003562540$ and $.000431116$.

For three or more short polygons process lengths in descending order. Keep the total occupied size, number of cycles and number of nonzero winds capped at two. At each insertion use (2) with $J=4s$, multiply by the bin weight and divide by the index of this cycle among all insertions of the same length. Indeed every permutation at each length is counted and the product in (1) is order independent. The upper recurrence is applied to those ordered sums. Minimize over rows **after** the summation within each final state. This uses no exchange of an upper bound and a subtraction.


## 3. Long polygons have a uniform insertion bound

If there is at least one polygon of length at least 20, use row 30 throughout. For the short polygons in this calculation also use its [common envelope](WILSON_CHORD_WALKS.md#2-charging-contacts-to-a-forbidden-step)
$$
 A=.129457,\quad B=.121614,\quad F=1.122,\quad V=1.154,\qquad
 v_*(L)=(A^n+3B^n)F^{n_2}g^{n_3}.
$$
Use (2) with $F$ on this envelope. The consecutive-ratio test is unnecessary for this choice because the same geometric envelope is applied to every edge on the **final** union.

Insert the long polygons after all the short ones. Let $k$ count lattice edges joining the new polygon vertices to old vertices. Every cross face counted by $C$ uses two such edges. Each joining edge occurs at most twice, since at the new end only two polygon edges are available for the perpendicular side. Hence $C\le k$. Write $C_i$ for internal chords, $T$ for turns and $U$ for cyclic triples of the form $(a,b,-a)$. By the internal chord inequality the new weight is at most
$$
          (A^n+3B^n)F^{T+C_i+k}V^U .
$$
Charge each joining edge at its new end. This works also when the old set has several components.

In [the return recurrence](WILSON_CHORD_WALKS.md#3-a-return-estimate-retaining-the-endpoint), an occupied old neighbor excludes a departure exactly as an earlier vertex of the same polygon does. At every step governed by the sorted maximum it therefore suffices to use that same maximum. At the last vertex the predecessor and closing step are both required, so at most four charged neighbors remain. Two initial cases require separate checks.

1. With $r$ occupied neighbors at the origin, $(6-r)F^r\le6$. The upper bound after choosing the first direction will be rotation invariant.
2. At the next vertex suppose the unavailable neighbors, apart from the predecessor, include $a$ of the one straight option and $b$ of the four turns. For each length and for both endpoint systems the integer recurrence outputs obey
$$
    F^{a+b}\big((1-a)R_s+(4-b)F R_t\big)\le R_s+4F R_t .
$$
The verifier checks all $2\cdot5\cdot99\cdot2=1980$ inequalities on the actual rounded upper bounds.

Consequently the sum for one further long polygon in any history is at most the original all-flux tail divided by $\rho$, denoted $x$. For neutral insertions alone use $y$, the original neutral tail divided by $\rho$. The conversion by $216\cdot6/(2n)$ still applies, since every admissible polygon has all of its directed starts available.

Let $a$ bound the nonempty short collections with all windings trivial, and $b$ those with any nontrivial winding, before $\rho$, using $v_*$ and (2). Here include single short loops and pairs of sixes, since a long polygon is about to be appended. For exactly one long polygon, neutral total flux costs at most $ay+bx$ and unrestricted flux at most $(a+b)x$. For two or more, include also the empty short collection. The price before $\rho$ is at most
$$
 (1+a+b)\sum_{i\ge2}\frac{x^i}{i!}\le(1+a+b)\frac{x^2}{2-x}.
$$
Indeed each long order is counted and $i!\ge 2^{i-1}$ for $i\ge1$. A uniform bound after **every** prior history is what permits this exponential estimate with contacts.

## 4. Numerical and operator comparisons

These are upper bounds in units $10^{-12}$ after the common $\rho$. The first three rows concern collections with no long cycle. Two or more nonzero windings can cancel, so that column enters each sector estimate, and only once in the joint estimate.

| Family | No nonzero winding | Exactly one | At least two |
|---|---:|---:|---:|
| Six by eight | 3993655609 | 217872930 | 627058 |
| Other pairs except six by six | 2002994766 | 702073230 | 22604261 |
| At least three short polygons | 1837432294 | 193106268 | 10083472 |

The long additions are at most 100438525 neutral and 236947577 unrestricted in the same units. The resulting bounds are 7967835985 neutral, 1383314796 for nontrivial sectors and 9217397465 for all sectors.

For the conditional test of §1 set $x_0=.003045/3,\ y_0=.00231+.001384$ in the [staple calculation](WILSON_STAPLE_PRODUCTS.md#5-revising-the-cubic-comparison). The slope inequality holds with the same $.05$ allowance. A failure with $B_{\rm polygons}(<200)\le.03070$ would imply
$$
\begin{aligned}
 .01030\le{}&.004811\cdot.191773+.000477\cdot.039705+(.14998-.000477)\cdot.009019\\
 &+.014935\cdot.04667+(.14998-.014935)\cdot.005960\\
 &+.028394\cdot.012044+(.14998-.028394)\cdot.002065\\
 &+.14998\left(.00146+.003352+.007614+.007968+\frac{.03070+.000876}{1.67219}\right)\\
 &+3x_0^2+2x_0y_0+y_0^2<.01030 .
\end{aligned}
$$
The resulting conditional conclusion is $U(4;6^3)<.01030$ and [lattice gap at least $.0102$](WILSON_WINDING_MOMENTS.md#7-six-cube-propagation-and-an-endpoint-detail). Here $B_{\rm polygons}$ still includes the additional directions estimated in the [branch calculation](WILSON_BRANCH_TRACE.md). That calculation alone charges $.025425$ of normalized neutral trace, exceeding $.03070/1.67219$. Combining the two upper bounds as they stand does not close the test.

~~~sh
python3 -B scripts/wilson_polygon_insertions.py
~~~

The verifier reruns the short census and return bounds with the original 160- and 256-bit checks. The additional calculations use integers scaled by $10^{60}$ with upward division and rational arithmetic. The Lean module covers scalar implications including the secant sum, vertices of the first step, sector sums and comparison. The graph geometry, angular estimates and numerical enumeration remain separate.

