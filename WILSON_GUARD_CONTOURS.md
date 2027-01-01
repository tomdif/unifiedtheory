# A periodic contour estimate for the auxiliary gauge action

27 December 2026 (New York) · Companion proof for review · [Action and torus comparison](WILSON_GUARD_COUNTEREXAMPLE.md)

## 1. A cost per edge for every cut

Use one $zt$ plane of the **reference** law in [§3](WILSON_GUARD_COUNTEREXAMPLE.md#3-comparing-the-full-plaquette-scalar-law-with-independent-planes). Its variables have base law $\rho$ at each vertex and nearest-neighbor weight
$$
     1+\lambda \sigma_i\sigma_j a_i a_j,\qquad
       a_i=|\tanh(2^{200}X_i)|,\quad\sigma_i=\operatorname{sign}X_i,
                    \qquad \lambda=1-2^{-14}.
$$
The base signs are uniform independent signs conditionally on magnitudes. The actual magnitudes are not independent. Write $F$ for any edge cut, meaning the boundary of a set of vertices. The claim is
$$
        \Pr(\sigma_i\ne\sigma_j\text{ on all }ij\in F)
                             \le (1/2048)^{|F|}.                   \tag{1}
$$
For fixed magnitudes flip all the spins of the vertex set. This injects the event into the configuration space, changing only the bonds of $F$. Its probability conditional on all magnitudes is thus at most
$$
                   \prod_{ij\in F}\frac{1-\lambda a_i a_j}
                                                  {1+\lambda a_i a_j}.
$$

Call a vertex bad when $|X_i|<2^{-180}$. At all others $a_i\ge1-2^{-14}$, by $1-\tanh x\le2e^{-2x}$ for $x>0$. A factor with both endpoints good is bounded by $q=1/4096$ since $1-(1-2^{-14})^3<q$. All other factors are at most one. By the elementary four-neighbor conditional bound $h\le2^{60}$ in the companion proof, the probability of being bad given all other scalars is at most $2^{60}2^{-179}\le2^{-52}=:\delta$. Consequently the probability that every vertex of a specified list of $j$ distinct vertices is bad is at most $\delta^j$, by successive conditioning.

If $N$ is the number of bad vertices incident to $F$, bound the conditional product by $q^{|F|}q^{-4N}$. Expanding the factors $1+(q^{-4}-1)\mathbf1_{\rm bad}$ over at most $2|F|$ vertices and taking expectations bounds the desired probability by
$$
              \left[q(1+\delta q^{-4})^2\right]^{|F|}
                               \le (1/2048)^{|F|}.
$$
This proves (1) without conditioning on a favorable event of probability tending to zero in a growing box.

## 2. Winding contours and large contractible contours

Draw dual edges where neighboring signs differ. The resulting even graph splits into simple cycles with disjoint edges, by successively removing simple cycles. Choose any deterministic rule. The mod-two winding of the full collection is zero, since the edges are a cut. Conversely an edge-disjoint union of closed dual cycles with combined zero mod-two winding is a cut: assign signs to primal vertices by the parity of crossings along a path from a fixed vertex. The count is path independent since it vanishes on elementary squares and the two generating loops of the torus. To see these suffice, slide coordinate steps past each other at the cost of elementary squares, cancel inverse steps and reduce the two remaining full windings modulo two.

Separate cycles of length at least $r/2$. Every smaller cycle lifts to a closed cycle in the plane and has zero winding. If any large cycle has zero mod-two winding it alone is a cut. Otherwise among the nonzero classes there must be two equal ones or all three distinct ones, since their sum is zero in the group of order four. Hence the presence of a large cycle supplies a cut comprising between one and three large edge-disjoint cycles. This avoids applying a single-contour flip to a winding curve that does not separate the torus.

There are at most $r^2 4^\ell$ choices for a specified length $\ell$ by rooting and taking unit steps. Apply (1) and sum over the possible cut lists. The probability of any large cycle is bounded by
$$
   b+b^2+b^3,\qquad b=r^2\sum_{\ell\ge r/2}512^{-\ell}
                                      \le2r^2\,512^{-r/2}.         \tag{2}
$$
For the upper count one may ignore disjointness after charging (1) on the actual edge-disjoint lists.

## 3. Small cycles on one row

For each small cycle take its planar interior using the lift and project back. The two coordinate extents are at most half its length, so the disk is unambiguously embedded. The indicator of its interior on primal sites changes exactly along bonds crossed by the cycle. This also follows by counting parity along a ray in the planar lift from outside the bounding rectangle. If only small cycles occur, the product of all their interior sign flips agrees with the sign configuration up to a single global sign, since every bond difference agrees and the torus is connected. Nesting causes no problem. A cycle of length $\ell$ covers at most $\ell$ primal vertices in a fixed row.

Fix a time $t$. Let $L_t$ be the sum of lengths of the small cycles in the decomposition whose interiors contain some primal site on row $t$. Even if large cycles occur we have
$$
       \mathbb E e^{L_t}
           \le\exp\left[r\sum_{\ell\ge4}
                       (2\ell+2)(4e/2048)^\ell\right]\le e^{r/100}.
                                                                    \tag{3}
$$
Indeed the number of such possible cycles of length $\ell$ is at most $r(2\ell+2)4^\ell$ by starting within $\ell+1$ of the row. Expand the product of $1+(e^\ell-1)$ over the selected cycles as a sum over subfamilies. A subfamily that can occur has disjoint edges and is a cut, so its probability by (1) is at most $(1/2048)^{\sum\ell}$. Extend the resulting upper sum to all subsets of candidates, and use $1+x\le e^x$. The last numerical inequality follows even using $4e/2048<1/100$ in the geometric series and its derivative.

If $L_t<r/2$ and all cycles are small then a strict majority of the row agrees with the global sign. By (2), (3) and Markov's inequality the probability of a disagreement between the two row majorities is at most
$$
                       b+b^2+b^3+2e^{-.49r}.
$$
The estimate includes ties as possible failures. This is the bound used for the product reading in [§4](WILSON_GUARD_COUNTEREXAMPLE.md#4-spatially-invariant-bits).
