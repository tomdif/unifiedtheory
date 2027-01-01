# Exact two-copy exchange with a sampled output

27 December 2026 · Proof for review · [Density construction](WILSON_PATCHED_PRECISION.md) · [Earlier exchange](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/exchange.md) · [Short distances](WILSON_SHORT_CONDITIONAL.md)

## 1. A long-distance estimate

Use the [sampled stack](WILSON_UNRESTRICTED_MARKS.md) and condition on $D=(V,U_F)$ for **any fixed list** of integrated free links $F$. All links here are on the simultaneous tree section. Denote the resulting posterior on the remaining links by $\nu_D$. Subscripts $A,B$ denote restrictions by final cells, omitting links already in $D$. Use total variation in the convention $\sup_E|\mu(E)-\mu'(E)|$. For disjoint sets $A,B$ at distance $s$, the estimate proved below is
$$
 \begin{aligned}
  \mathbb E_D\|(\nu_D)_{A,B}-(\nu_D)_A\otimes(\nu_D)_B\|_{\rm TV}
          &\le C |A|e^{-s/P}
                     &&\text{if }s\ge 40l,\qquad l=\lceil P_1\log b\rceil . \tag{1}
 \end{aligned}
$$
$P_1$ is the polynomial of [the density construction](WILSON_PATCHED_PRECISION.md#4-exact-decomposition-of-the-density), enlarged to cover its read radii, $P$ may be larger and $b$ is above a sufficiently large polynomial in $N$. No volume or cardinality of $B$ is hidden in this estimate. In §4 we also compare **different data**. The shorter-distance argument in the next note removes the lower bound on $s$.

## 2. A graph that permits exchanges

Draw two independent copies given $D$ and pass to the $Z$ variables of [the exact density (6)](WILSON_PATCHED_PRECISION.md#4-exact-decomposition-of-the-density). Take the union of flags of the two copies at each cell. This union is invariant under independently choosing, at each cell, whether to exchange its entire group of $Z$ variables. The prescribed raw coordinates and output are identical. The product of one-coordinate factors in the two densities is invariant too.

Take a ball $B_l(a)$ for each grouped factor $g_a$. If the ball meets a flag, connect the whole ball and keep the two-copy factor unchanged. For every other ball write its two-copy factor as a sum of nonnegative weights
$$
     g_a(Z^1)g_a(Z^2)= e^{-2u}+
         \left[g_a(Z^1)g_a(Z^2)-e^{-2u}\right],\qquad u=b^{-1/5}.
$$
This uses (7) of the density construction. Draw an open or closed indicator with these relative probabilities, declaring the bracket open, independently between balls conditional on the arrays. The probability of an open indicator is at most $1-e^{-4u}\le4u$. Connect each entire open ball and retain that summand. A closed ball has a constant weight. Balls are connected as sets of cells including any empty sites. Call the resulting graph $\mathcal G$.

**Invariance.** Any union of connected components chosen as a function of the graph and the data can be exchanged exactly. Indeed flag decisions are unchanged, and opened or forced two-copy weights include only terms that undergo a whole exchange or none. The closed terms are constants because the indicators are kept in the augmented weight. This argument uses the probabilities of the indicators, not merely the fact that the probability of an opening is small. The product domain for $Z$ is invariant. Principal-ball restrictions on the original logarithms were included in $g_a$. Thus on each graph and flag piece the transformation is a coordinate permutation with Jacobian of absolute value one and an involution. This proves invariance of the augmented law.

For (1) exchange every component meeting the $l$-neighborhood of $A$. By (3) of the density construction, the readings on $A$ in the two original arrays now exchange. The readings on $B$ remain fixed unless some such component also reaches the $l$-neighborhood of $B$. Before exchange, $(U_A^2,U_B^1)$ has the product law conditionally on the data. Afterwards $(U_A^1,U_B^1)$ has the original joint law, with equality of the two pairs on success. The probability of the connection therefore bounds the conditional TV.

## 3. The connection count

Cover all the connected balls by balls of radius $3l$ around the following centers:
* owners of primitive marks in either sampled array,
* anchors of the additional open indicators.

Indeed a forced ball touches a flag which in the original arrays has a primitive witness at distance at most $l$. Its farthest point is within $3l$ of that witness. The primitive marks are used only for this bound, not to decide what to exchange.

For any $j$ distinct centers, the probability **averaged over the two copies and data** that they all occur is at most $b^{-j/8}$ after increasing the polynomial lower bound on $b$. To see this, assign each center to one of the three possibilities. For the open indicators condition on all original variables, with an opening counted only if it is additional. This gives $(4b^{-1/5})^{j_o}$. For the remaining two lists use Cauchy–Schwarz and [the primitive estimate](WILSON_UNRESTRICTED_MARKS.md#4-a-local-implication-in-free-coordinates) in each true marginal. They cost at most $(P e^{-a b^{1/50}})^{(j_1+j_2)/2}$. No independence between the two original arrays after averaging $D$ is asserted. Sum over the assignments. The indicated powers absorb $3^j$ and all polynomial factors.

If a component joins the given two neighborhoods, a chain of distinct centers begins within $4l$ of $A$, takes steps of at most $6l$, and ends within $4l$ of $B$. The ball intersections may be counted in the periodic maximum metric. Even if repetitions occurred in a walk, remove cycles in the graph of covering balls. The number of centers must be at least $s/(12l)$ when $s\ge40l$. The number of possible lists of length $j$ is bounded by $|A|(C l^4)^j$. Therefore the failure probability is at most
$$
 |A|\sum_{j\ge s/(12l)}(C l^4 b^{-1/8})^j
      \le 2|A|\exp\!\left(-\frac{s\log b}{192l}\right)
      \le 2|A|e^{-s/P}.                                              \tag{2}
$$
Here $C l^4 b^{-1/8}\le b^{-1/16}$, again available by a polynomial threshold. This cancellation of the $\log b$ in the radius is useful.

## 4. Conditional laws with different data

Let $D,D'$ have **any coupling of their true marginals**, with the same pinned list. Suppose they agree on every recorded link in the distance-$s$ neighborhood of $A$. Then
$$
     \mathbb E\|(\nu_D)_A-(\nu_{D'})_A\|_{\rm TV}
                         \le 2 |A| e^{-s/P}\quad(s\ge 100l),         \tag{3}
$$
enlarging $P$ if needed. More generally one can insert the indicator of this agreement on the left for a coupling without sure agreement.

For the proof draw independent conditional copies given the two data. Freeze the cells outside the agreement region and within $4l$ of its complement. Any linear coefficient or grouped weight whose data might differ reads only variables in this frozen set, by the construction with radius $l$. Such a term can be kept unchanged, with all of its variables frozen. Use the graph on the other terms with common data. For flags of a common term use the union of its two sets of flagged cells, with data-only flag tests included in the read radius. All quantities that depend only on the two data, including both linear-change determinants, stay fixed. Exchange components touching $A^{+l}$ unless they meet the frozen set. The same weight-preserving involution now couples the two $A$ marginals on the event that none of those components is frozen. The failure event implies a chain as in §3, with distance at least $s-4l$ to the target. The three center bounds use only the individual unconditioned marginals and the conditional indicator probabilities, so still apply with the agreement indicator. This proves (3).

In particular one may draw two data lists independently outside the common neighborhood conditionally on its contents. Convexity then bounds the mean TV loss from replacing the full posterior on $A$ by its conditional law from just those nearby data. For $s$ smaller than $100l$ the argument in this section alone gives only the trivial upper bound.

