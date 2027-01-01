# Comparing a joint observation in a long torus with independent cubes

28 December 2026 · Finite Wilson inequalities · [Geometry](WILSON_BULK_REFLECTION_COUPLING.md) · [Ordinary traces](WILSON_SEPARATED_RING_INFORMATION.md) · [Restoring the exterior](WILSON_COLLAR_DECORATION.md)

## 1. Cutting more than one interval at once

Use the Perron-normalized circle notation of [the ring estimate](WILSON_SEPARATED_RING_INFORMATION.md#1-a-product-upper-measure). Here all $s_i$ are positive. Let $F$ be any measurable function of the interval paths, $0\le F\le1$. Replace the occupied intervals by the first parts of **independent** ordinary rings of lengths $2s_i$ with unchanged transverse section and bare coefficient. Write $\nu$ for this law restricted to the observed intervals. Then
$$
               \mu F\le
              \frac{\prod_i [Z(2s_i) Z(2g_i)]^{1/2}}{Z(L)}
                            (\nu F^2)^{1/2}.                         \tag{1}
$$
Indeed, given the endpoints the intervals have independent Wilson bridge laws in both experiments. Write $f$ for the expectation of $F$ in their product. In the endpoint Haar integral apply Cauchy–Schwarz between
$$
                  f\prod_i K^{s_i}(a_i,b_i),\qquad
                    \prod_i K^{g_i}(b_i,a_{i+1}) .
$$
The squared integral norm of the second is $\prod_i Z(2g_i)$. That of the first is $\prod_i Z(2s_i)$ times the expectation of $f^2$ under the new rings, by kernel symmetry. Apply conditional Jensen. This proof works for any number of initially independent circles with one joint mark, using all the endpoints together and the product of their respective factors. In particular the exponent $1/2$ need be paid only once. All axial path weights include the internal normal links.

## 2. Shorten time, then space, then time

Use the parameters of [bulk matching](WILSON_BULK_REFLECTION_COUPLING.md#1-arrangement). At one fixed time center consider $j\le C_0(w+1)$ blocks extending around both short axes. Each has closed side $1/2$ in both time and $y$, the same time center, and their $y$ centers have cyclic separation at least 1. Include exactly the links internal to these closed blocks, including the tangential links at their faces. Use aligned integer endpoints. Let $\rho$ be the joint law of the blocks, and let $\sigma$ be the law of the same blocks from $j$ independent ordinary periodic unit four-cubes with the same bare coefficient, orientations and ticks per unit. Then for all sufficiently fine compatible meshes
$$
              \boxed{\displaystyle
                     \rho F\le e^{A}(\sigma F)^{1/8},
                   \qquad 0\le F\le1,\qquad A=o(B) .}             \tag{2}
$$
The cost is independent of the mark. It suffices that the unit cube and the rectangles use the same Wilson **fine** law. No blocking or sampled history is required in this comparison.

Take $H=2^{\lceil(\log_2 B)/2\rceil}$.
* First read along time with a single occupied interval of length $H/2$ centered at the given time and shorten its circle to length $H$. Both traces in (1) have clocks at least $H$ and aspect $B$.
* Read the new law along $y$ with $j$ occupied intervals of length $1/2$, now retaining the whole shortened time axis in each. Every gap has length at least $1/2$. The aspect is $H$ and all clocks used in the numerator are at least 1. This gives $j$ independent tori with $y$ period 1.
* In these tori simultaneously shorten time from $H$ to 1 with one occupied interval of length $1/2$ per torus. The aspect is 1 and the clocks are at least 1.

At each use pass to the weaker bound with $F^2$ replaced by $F$ and bound the denominator from below by 1. By [the trace estimates](WILSON_SEPARATED_RING_INFORMATION.md#2-unconditional-information) the sum of the log costs, even before the intervening powers, is at most
$$
               C_1 P[1+\log H+B/H+j(1+H)+j]=o(B).
$$
In fact $w P=O(Q^{d+10})=o(\sqrt B)$. All comparisons concern only finite lists of fixed periods at each choice of the parameters. Enlarging the list for the different centers introduces no new factor into (2). One may perform the same operation at either end of the coupling. We do not compare joint marginals of overlapping blocks by this estimate.

## 3. A likelihood consequence

The finite Wilson block densities against their common link Haar measure are positive. Set $L=d\rho/d\sigma$. For any $h>0$,
$$
   \rho\{L<e^{-h}\}\le e^{-h},\qquad
   \rho\{L>e^h\}\le e^{A-h/8}.
$$
For the second bound apply (2) to the event, whose $\sigma$ mass is at most $e^{-h}$. Thus even under a biased marginal bounded by $e^m$ times the original rectangle, both tails can be removed at small cost for $h=32(m+B)$ at large $Q$. The lower cutoff has a separate purpose on the return from the cubes.

