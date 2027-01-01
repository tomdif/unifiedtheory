# Holding links fixed in the branching trace

26 December 2026 (New York) · Proof for review · [Verifier](scripts/wilson_edge_removals.py) · [Extra counts](scripts/wilson_edge_removals.hpp) · [Record](data/wilson_edge_removals.json) · [Scalar checks](UnifiedTheory/Audit/WilsonEdgeRemovals.lean)

## 1. New allowance for the uncharged classes

This uses the [seven-step calculation](WILSON_LINK_DETOURS.md#7-seven-step-result-and-comparison) for Wilson $SU(2)$ at $b=1.020$ on $6^3$. For exactly its selected electric features,
$$
 \boxed{B_{\rm mixed}(|k|<200)\le .03160\quad\Longrightarrow\quad
        U(4;6^3)<.01030\quad\Longrightarrow\quad
        g_{\rm lattice}\ge .0102.}
$$
Here $B_{\rm mixed}$ is still a raw trace, and a bound of $.01889$ after normalization by $\lambda$ also suffices. Both hypotheses are open. The period extension is to spatial sides at least six at this one coupling. The continuum limit remains open.

Only the [connected branching estimate](WILSON_BRANCH_TRACE.md) changes. Reprice the selected directions at degrees ten through sixteen and retain the degree-eighteen estimate. The resulting **normalized** costs through eighteen are $.020470$ in zero flux and $.000790$ for all other fluxes. Previously they were $.025425$ and $.001098$. The improvement uses two observations. Holding an expensive link fixed in the integral can avoid the cost of decoupling a crowded face. And a whole path of degree-two links can act as one rotation between its endpoints after radial integration.

## 2. The partial integral

Keep the notation $u,c_j,W,f,g,h,t,R_j,D,B,C_a=1+3t^a$ of [the connected estimate](WILSON_BRANCH_TRACE.md#3-bounding-a-routing). Let $k_e$ be the degree of link $e$ and $n=\sum_e k_e$. Choose a subset $F$ of the occupied links to integrate on both layers. Hold the others fixed, as in [the marked polygon estimate](WILSON_MARKED_FACES.md#1-scope-and-order-of-integration). The choice is made before integration, independently of the fields. Denote the number of fixed links of degree $j$ by $a_j$. Count faces with exactly $j$ links of $F$ by $n'_j$.

The whole-space pairing bound (2) from the connected estimate holds with the **original** routing counts and exponents $s(L)$, replacing the common price $B$ by
$$
 B_F=W^{\,n-\sum j a_j} f^{n'_2}g^{n'_3}h^{n'_4}
        \prod_{e\in F}R_{k_e}\,
        \left(\frac{4u}{1+3t}\right)^{a_1}
        \prod_{j=2}^4 c_j(b)^{a_j}.                                \tag{1}
$$
The common factor $\rho=1.080704/.967086$ for adding compatible square products still applies just once.

Indeed the conditional Gaussian integration on $F$ leaves the other matrices unitary in their original representations. Each factor on a face in the extra tilt still avoids every integrated spatial link. The vertex estimate is pointwise in the directions after smoothing. At a fixed link of degree greater than one pay its exact electric factor. There was no private temporal integration of a degree-one matrix on that link in the routing bound. At a fixed link of degree one pay $u$ and drop one factor of $t$ from the second harmonic of the circuit that uses it. For $0\le x\le1$,
$$
               1+3x\le\frac{4}{1+3t}(1+3tx).
$$
This proves (1) even when a circuit loses all its integrated singles. Holding a link fixed here leaves it present in the invariant tensor. It changes neither that tensor nor the compatibility requirement on spectator squares.

## 3. A doubled path of arbitrary length

Suppose the only degrees are one and two, there are $i>0$ doubled links, exactly $i+1$ sites with strand valence four and no higher sites. The doubled subgraph is a union of chains and cycles, since no vertex can have more than two incident doubled links. A doubled cycle would constitute the whole connected graph and have the same number of doubled links and four-valent sites. Each chain uses one more four-valent site than its length. Therefore there is one doubled path, with only ordinary sites off this path.

At its interior sites there is a unique normalized invariant between the two copies of the degree-two representation up to sign. Composition along the path gives the representation of the product $H$ of its link directions. In particular the unit feature from [the single-link calculation](WILSON_BRANCH_TRACE.md#53-one-doubled-link-and-two-trivalent-sites) applies with this product in place of the single link. The product is Haar under product Haar for the norm calculation. The individual radial and electric factors are still charged link by link.

At each site of the doubled path two matchings are allowed. With separate outer loops at the endpoints all $2^{i+1}$ choices give one circuit. With two fundamental paths joining the endpoints, exactly half do. Changing the matching at one endpoint switches the one-circuit and two-circuit cases. In the latter geometry the two-circuit routings all have the two original fundamental lengths $a,b'$ as their counts of single traversals. Thus the routing histogram itself supplies the exact lengths, including bins containing several different splits. The number of one-circuit routings is $E=2^i$.

In this geometry one can use instead of the whole-space price
$$
       B_F(1+2t^a+2t^{b'}+7t^{a+b'}).                              \tag{2}
$$
For the full active set this is the [two-path mixture](WILSON_BRANCH_TRACE.md#53-one-doubled-link-and-two-trivalent-sites), also used by [Route C, Hunt 3L](mass_gap_swarm_20261221/route_c_crossover/MECHANISM_HUNT3L_CLOSE_OMEGA_STAR.md). The values with zero, one and two fixed endpoints of the mixture are bounded by $1,3,12$. For a lost active single use $(1+3t)(A+B)\le4(A+tB)$ when $0\le B\le3A$. Here $A=1+2y$, $B=x(2+7y)$ and $0\le x,y\le1$. This proves the same compensation as in (1). The doubled path may have any subset of its links held fixed.

For separate loops use also the old full-activation alternatives multiplied by $B$. Two square loops cost $\tfrac{16}3 D^2$, one square costs $\tfrac43 D C_{n-2i-4}$ and neither costs $\tfrac{16}3$. All simple cycles are in one of these two loops because the connecting path consists of bridges. Thus $n_4$ gives the number of squares. The alternatives for [one four-valent vertex and for chains](WILSON_BRANCH_TRACE.md#5-alternative-invariant-bases) are left unchanged and used only with full activation.

## 4. Counting

The optional switch WILSON_EDGE_REMOVALS in [the connected counter](scripts/wilson_branch_trace.cpp) records two further choices of $F$. For each, start with the occupied set. Score each member by adding a reward for every incident face with current count two, three or four, then subtract a penalty for its degree. Hold the member with highest strictly positive score fixed and repeat until there is no positive score.

| Choice | Rewards | Penalties for degrees one through four |
|---|---|---|
| 1 | 1525, 4297, 6940 | 7500, 12700, 18500, 24200 |
| 2 | 2337, 6670, 11172 | 8600, 14600, 21700, 28600 |

These integers choose the subsets only. All estimates use actual incidences. The code recomputes the incidences by a different loop after each choice. The verifier also sums the refined bins back to the original statistics, checking all degree and flux counts.

A choice can break ties by traversal order. So count the number of contributions in a refined bin as a **rational weight**. As in [the original labeling argument](WILSON_BRANCH_TRACE.md#2-counting-at-a-repeated-vertex), each directed sequence after restoring axis symmetry receives $216\prod k_e!/(2 A E)$, where $A$ is the total number of visits at repeated sites. This is a weighted average of valid bounds for the same invariant space, allowing the active set to vary across the sequences. Within a bin take the lesser of the whole-space and special estimates, and of the three active sets and eight dilation rows. All individual results of this minimization are upper bounds for the entire contribution in that bin.

The 96404 entries through sixteen group into 32506 bins. The old degree-eighteen row is included below. Units are $10^{-15}$ before the common $\rho$.

| Degree | Neutral | Other fluxes |
|---:|---:|---:|
| 10 | 8542228962818 | 36575587319 |
| 12 | 4113418595252 | 90764087738 |
| 14 | 2689892294271 | 155425133563 |
| 16 | 1667413566808 | 158963347612 |
| 18 | 1304121912000 | 264853293000 |

The new rows agree at 160 and 256 bits. Compiling the census with undefined-behavior checking yields the same rows as the ordinary build.

## 5. Arithmetic

Keep the seven-step test with $m=.12831$ and $x=.003045/3$, using $y=.00231+.000790+.001384=.004484$. The derivative check is $2(x+y)+.000454+.033/1.67219<m$. Under the hypothesis failure would imply
$$
\begin{aligned}
 .01030\le{}&.000549\cdot.191773+.006569\cdot.034859+(m-.006569)\cdot.007890\\
       &+.002349\cdot.04667+(m-.002349)\cdot.005960\\
       &+.011239\cdot.012044+(m-.011239)\cdot.002065\\
       &+m\left(.00146+.003352+.007614+.020470+.007968+
                        \frac{.03160+.000876}{1.67219}\right)
        +3x^2+2xy+y^2 <.01030 .
\end{aligned}
$$
The scalar checks cover the angular comparisons, labeling factor and final arithmetic. They take the group integrals, census and interval calculations as separate inputs.

~~~sh
python3 -B scripts/wilson_edge_removals.py
~~~
