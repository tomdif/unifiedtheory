# Local conditional sampling after arbitrary earlier seed observations

27 December 2026 (New York) · Argument for review · [All levels](WILSON_LOCAL_POSTERIOR_CIRCUIT.md) · [The volume comparison](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/volume.md)

## 1. The conditioning that can be added

Use the actual history and one-step hypotheses of [the arbitrary-volume comparison](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/volume.md#1-an-exact-local-comparison-of-the-two-copy-weights), including the exact tails, finite-range coordinate formula and stated mark estimates. At step $i$ put $V=U_{i-1}$, $b=b_i$. In the posterior for $U_i$ use the sampled variables $Z_x$ grouped by sites of the $i-1$ grid. They are the **transformed coordinates** $v$, frames and tags used in [the exchange](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/exchange.md#2-a-pair-exchange), before any interaction indicators are introduced. Deterministic reconstruction of $U_i$ and the step tags from $(V,Z)$ uses a finite radius $\mathcal L_b$ about the appropriate projected site. We do not use locality of the inverse transformation from $U_i$ to $v$.

Fix arbitrary disjoint deterministic sets of sites $A,F$. Earlier observations are all $Z_F$. Write $A[d]$ for the distance-$d$ enlargement in the coarser grid, with incident edges included for $V$. Then
$$
 \boxed{\begin{aligned}
 &\mathbb E\big\|\mathcal L(Z_A\mid V,Z_F)
          -\mathcal L(Z_A\mid V|_{A[d]}, Z_{F\cap A[d]})\big\|_{\rm TV}\\
 &\hspace{27mm}\le C |A| \exp(-c d/b^{80})
                       \qquad(d\ge1).
 \end{aligned}}                                                    \tag{1}
$$
Constants are independent of the set $F$, volume, and level in the large-$b$ range, under the calendar conditions there. As usual TV is the supremum over events. This is **averaged in the actual law**, including the pins themselves. It is essential that the earlier observations are the variables that are permuted. The proof would not apply verbatim to an arbitrary list of earlier fine link values.

## 2. Exchange conditional on the shared variables

Let $J=(V|_{A[d]},Z_{F\cap A[d]})$. Sample the true pair $(V,Z)$ and a replica $(V',Z')$ independently given $J$. Both copies have the correct unconditional marginal. In the joint law of $(V,Z_F,Z_A)$ replace $Z_A$ by $Z'_A$. The TV cost of this replacement is exactly the left side of (1), by disintegration.

For the exchange, hold the coarse fields, the shared seed values and all of $Z_F,Z'_F$ fixed. Conditional on those values the two remaining samples are independent, each with the true posterior density in its free seed variables and a normalizing factor depending only on the held data. This follows by disintegration of the product-reference representation at fixed coarse field. Use versions on full-measure sets only. In particular no lower bound on a conditioning probability for the given pins is being imposed.

Introduce the same pair of interaction indicators as in the volume comparison and start components at all sites of $A$. Take the identity on failure, meaning that one of these components reaches distance $d/2$ or farther from $A$. On success exchange the two seed arrays on the components touching $A$, along with the indicator pairs required there. Include the deterministic halos of all coarse reads in the graph balls, as in [the crossing calculation](../yang_mills_mass_gap/circle/plaquette_gap_20261211/physical/transfer/animals.md#2-a-graph-that-can-include-bounded-interactions). For isolated sites also include the one-site mark and reconstruction reads by demanding $d>10\mathcal L_b$ here. The complementary bounded range of $d$ follows trivially by adjusting $C$ in (1).

Every moved member of $F$ has equal values in the two copies. All other members of $F$ stay in place. On the free coordinates the map on each success piece is still an ordinary coordinate permutation. The pair of full conditional normalizers is unchanged. Every exchanged factor sees agreement of its required coarse data. An absent pair of ordinary indicators contributes a constant, a present pair moves as a whole or stays in place, and every exceptional factor is accounted for by the unchanged union marks and their exceptional balls. This is precisely the exact two-weight comparison in §1 of the volume argument, with the permutations on the pinned coordinates acting trivially. In particular no Jacobian of a conditioning surface in the original links needs to be estimated.

The augmented law is therefore preserved and the desired replacement is exact except on failure. After averaging, the failure probability is at most $C|A|\exp(-c d/b^{80})$ by (V12). In using (V9)–(V12) only the **unconditional** single-copy marginals are required. For example a prescribed list of union marks can be split into one list per copy and bounded using Cauchy–Schwarz on the two events, followed by a sum over the two-way choices. The original mark powers allow this loss. Conditioning both samples on every held value in the probability estimate would be unjustified. This proves (1).

## 3. Sixteen sampling stages for one step

Here is a local version on any finite unwrapped region. Use an integer $d$ sufficiently large compared with $\mathcal L_b$. Partition the coarser grid there into cells of side $2d$ sites. Color by the four parities of the cell index. Sites of distinct same-color cells have distance at least $2d+1$. For a prescribed list of sites $B$, sample the intersections of the cells with $B$ in color order. Within a color, sample independently. For a nonempty intersection $A$, use the true conditional kernel for its seeds given the coarse edges on $A[d]$ and the already sampled lower-color seeds in $A[d]$.

The joint cost in TV, keeping $V$, is at most
$$
                       C |B| e^{-c d/b^{80}}.                     \tag{2}
$$
Indeed linearly order the cells within each color and use the chain rule. Apply (1) with $F$ the entire earlier list in that order. No earlier same-color cell is read by the new kernel. The TV distances add with the **true** earlier law by replacing factors from last to first and using contraction through the remaining probability kernels. This also shows why independent uniforms for each cell are valid even though the true conditionals do not generally factor by color. All spaces here are standard Borel, and the kernels can be implemented by measurable functions of their arguments and a private uniform seed. Versions off the true conditioning support may be chosen arbitrarily.

One can take $B$ to be the reconstruction read set of any wanted fine restriction, with any finite enlargement. At most sixteen cell dependencies are followed backward in generating an output, each costing at most $2d+d+2$ grid units including edges. Thus a radius $100d$ about the projected output suffices for its $V$ reads and for the centers of all uniforms used. Only regions small enough to have no wrap identifications among these cells are used below. One can also use cyclic partitions of each axis into an even number of intervals with lengths between $2d$ and $4d$ when the period is sufficiently large. With this convention the same radius holds since $16(4d+d+2)+\mathcal L_b+3<100d$ eventually.

The construction is conditional on the same analytic inputs as (1). Specifying an exact kernel by disintegration does not furnish an efficient numerical algorithm to compute it.
