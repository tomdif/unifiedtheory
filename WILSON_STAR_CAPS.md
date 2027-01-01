# Bounds from disjoint groups of unfinished links

24 December 2026 AST · Fixed lattice spacing, computer-assisted argument for review · [Spin contractions](WILSON_SPIN_BUNDLES.md) · [Earlier continuation proof](WILSON_FRONTIER.md) · [Main check](scripts/wilson_star_caps.py) · [Small reference calculation](scripts/wilson_star_cap_checks.py)

## 1. Setting

Take the ordinary isotropic four-dimensional $SU(2)$ transfer on all gauge-invariant states, with a periodic spatial torus of three sides at least **52** ticks. Use normalized plaquette densities $\sum_{k\ge0}(k+1)c_k\chi_{k/2}$, with $c_0=1$ and
$$
 c_k^{\rm HK}=\exp[-k(k+2)/(2b)],\qquad
 c_k^{\rm W}=I_{k+1}(b)/I_1(b)
$$
for $b>0$, extended by continuity at zero. All bounds here are in lattice units. The method controls full surfaces on arbitrarily large tori. Only their first 24 decisions enter the large computation.

This uses two distinct improvements to the [previous bound](WILSON_FRONTIER.md). The first is a lower cost for links meeting high labels, by [fusing parallel spin labels](WILSON_SPIN_BUNDLES.md). The second uses several disjoint groups of links at once to bound a continuation. For the latter, the decisions and remaining slots on each link of a group matter, including forbiddances on the inactive links. A local sum may be stopped adaptively. This step only decreases existing upper bounds.

## 2. Prices and the uniform continuation estimate

Keep the [three face prices](WILSON_WEIGHTED_FOREST.md#1-result-and-replay) $w_1,w_2,w_3$ for the fundamental, even high and odd high labels. Use the pure prices of [the link proof](WILSON_SPINFOAM_PAIRS.md) and replace the price at every link of total degree $d$ incident to any high label by
$$
                   g(d,h')=\exp(D_d/500),\quad
        (D_2,\ldots,D_6)=(-212,-72,105,301,521).
$$
At a move with $u$ old active slots, $h$ old high slots, $i,j,k$ new slots of types 1,2,3 respectively and $d=u+i+j+k$, charge
$$
         v=\lambda\,g(d,h+j+k) w_1^i w_2^j w_3^k
                   a^{3i-(u-h)}z^{3(j+k)-h}.                       \tag{1}
$$
For pure $g(2,0)$ distinguish coplanar opposite slots from bent pairs as before. A link is processed exactly once, when it is the root or has an active slot. Processing decides every remaining incident plaquette, including assigning zero to unused slots. Enforce $d\ge2$, even parity of odd labels and matching types in degree two. These conditions omit only zero contributions. Once processed, the link is called finalized. The other active links form a queue.

For the sum of products of (1) from a nonempty prefix to completion we first verify the bound $\tau^q$ for $q$ queued links. All parameters in the next table are in thousandths.

| law | $1000b$ | $1000a$ | $1000z$ | $1000\lambda$ | $1000\tau$ |
|---|---:|---:|---:|---:|---:|
| heat kernel | 780 | 1196 | 1256 | 1030 | 966 |
| Wilson | 570 | 1206 | 1207 | 1030 | 998 |

The uniform check repeats [§§2–3 of the earlier proof](WILSON_FRONTIER.md#2-the-continuation-inequality) with these parameters. The hypotheses for resetting labels still hold, in particular $z\ge a$ and the mixed price at fixed total degree does not depend on the positive high count. This is an induction on the remaining links. One ordinary row suffices whenever present. If all rows are exceptional, a vertex with active contact between a finalized link and a queued one exists. Of the 1418 classes of such a vertex, any passing one suffices. When all contacts fail, the only classes needing the joint test here are 1108 and 1374 for the heat kernel. These are the same classes as in the earlier proof, so the identical choice of central link and enumeration of the other end apply. A job-independent [orbit check](scripts/wilson_link_ends.py) for the no-contact relaxation uses 55,962 labelled graphs and 1,356 representatives. All sums entering the local tests use upward integer prices.

At a queued link $e$, let $U_e$ be the maximum of the single-move row sums over all possible future states as enlarged in [§4 of the earlier proof](WILSON_FRONTIER.md#4-paying-for-all-unfinished-branches). Keep
$$
          C_e=\min(U_e,\tau),\qquad
               \text{continuation}\le\prod_{e\ {\rm queued}} C_e.   \tag{2}
$$
Indeed process the links with $U_e<\tau$ first, then apply the uniform bound to the rest including any new links. In particular a subset of the original links may use their original caps after other decisions, provided they are still queued. For such a link its new possible future states are a subset of the old ones. Only a zero or new active slot can have been added. Discarding the caps of new links costs nothing since they are at most one. For a partially explored local star in §3 one may always forget flatness and use the bent price in (2). The bent price is the greater one. Denote this relaxed cap by $\bar C$.

## 3. A single group

Call a link open if it has at least one undecided incident plaquette, whether it has been activated or not. At a vertex $x$ incident to a finalized link form a graph with the open links there as nodes and the undecided plaquettes through $x$ as edges. Each such plaquette contains exactly two incident links. This graph has at most seven nodes and six neighbors per node. Store the old active and high counts $u,h$ and old odd parity $p$ at each node. If its graph degree is $c$, its number of forbidden slots is $6-u-c$.

An active node of degree zero appearing later in the recursion is removed at cost $\bar C$. An isolated inactive node costs one. For the nonisolated nodes let $I$ be the product of their active $\bar C$'s. If there is no active node the remaining cost is one. Otherwise pick an active node $e$ and compute the lesser of $I$ and
$$
                \sum_{\omega} v_e^{\rm bent}(\omega)
                                      V(G_{e,\omega}).             \tag{3}
$$
Here $V$ includes isolated factors. Enumerate all words of length $c$ on the four choices, with the local degree and parity rules in (1). Use the bent upper price for a pure pair. In the child delete $e$ and its incident edges, update the counts and parities on the corresponding neighbors and recurse. Each step removes a node, so this ends. Do not discard a newly isolated active neighbor. Its charge is still due. The local choice in the program is first by fewest available slots, then by the encoded active state and then by direction.

**Justification.** Along any local path, the decision at $e$ fixes precisely the open plaquettes represented by its incident edges. The other two links of each such plaquette are exterior to the star. No decision has processed those links. Choices invalidated by external data may be included for an upper bound. At a stopping position, process no further links yet, reserving (2) for all the queued links left. Each remaining active incident link is then covered by its $\bar C$ in the current graph. Originally queued exterior links can still use their original caps. Newly activated exterior links can use one. This proves the stopping bound on every path, including the isolated factors. Backwards induction gives (3). The choice to expand or stop may depend on the local history, since the factors $a,z$ in (1) telescope over every complete surface regardless of processing order.

## 4. Several groups and rounding

Choose centers whose graphs have disjoint open links and disjoint undecided plaquettes. Adjacent centers conflict exactly when their joining link is open. Face-diagonal centers conflict exactly when the square between them is undecided. Other distinct centers cannot conflict. In particular if an exterior link changed by a move were in another chosen graph, the plaquette causing that change would be shared. Thus no such link belongs to another graph. An exterior link can still be affected from more than one group.

Run the chosen local decisions successively, keeping track of exterior activations. On each resulting path **use (2) once** at the end. Accumulated bounds at stopped graphs then apply to disjoint subsets of the queue. On the exterior use one cap per original queued link even if several graph decisions touched it, and at most one for each new exterior link. Saturated links already in the original queue also keep their own caps. The same argument by induction as in §3 now gives
$$
 \text{continuation}\le
          \left(\prod_{x\ \rm chosen} V(G_x)\right)
           \prod_{\substack{e\ {\rm originally\ queued}\\
                         e\ {\rm outside\ chosen\ graphs}}} C_e .  \tag{4}
$$
This needs no probabilistic independence of the chosen stars. The factorization in the upper bound comes from their separate sets of decisions and a common final estimate.

Let $S=2^{55}$. Use the [Arb table generator](scripts/wilson_frontier_rows.py) at 192 bits, with the new vector of §2. Store upward price numerators at scale $S$ and use $\lceil ab/S\rceil$ for nonnegative products, except when forming a lower denominator as follows. For a graph $G_x$ take $P_x$ to be the exact product of the **stored** individual caps divided by their scales, over its original active nodes, using the actual flat flags. Let $L_x$ be a lower numerator for $P_x$ obtained by multiplying and rounding **down** at every step. With $V_x$ the upward numerator from (3), skip the candidate when $L_x=0$ or $V_x\ge L_x$. Otherwise put
$$
                    R_x=\lceil V_x S/L_x\rceil .
$$
Then $R_x/S\le1$ and $V_x/S\le (R_x/S)P_x$. An upper numerator for the whole product in (2) can therefore be multiplied upwards by these ratios for any disjoint chosen set. The inequality follows by substitution into (4), independent of errors in the stored individual prices. Rounding the denominator upwards in this operation would be unsafe.

The program tries every endpoint of a finalized link and greedily accepts compatible improvements by increasing ratio, breaking ties by the center index. At a descendant prefix each finalized edge must be marked saturated. The program adds the count of its newly decided slots to the stored forbidden count for the duration of the recursive call, then undoes the change. All other edges retain their actual data.

## 5. Traversal and memory checks

Use the [earlier traversal](WILSON_FRONTIER.md#4-paying-for-all-unfinished-branches) through depth $D=24$. At a prefix use the better of the improved product bound and the sum of the child bounds. At the empty root only the latter bound is available. All active and forbidden slots remain at distance at most $D+1$ in each coordinate from the starting vertex, including the vertex inspections. At periods at least $2D+4=52$ there is no local identification. As before, root orbit grouping needs symmetry only in these finite data. Beyond the prefix every estimate uses the original periodic graph. A leaf with empty queue pays its full price.

Each child initially has the direct cap (2). At the depth or price cutoff, siblings are grouped as in the earlier proof. One may retain the parent ratios for every selected graph with center outside the endpoints of the current link and the other vertices of all its open plaquettes. These graphs have unchanged data at every such child and are still compatible. This is exactly the common multiplier applied to the grouped sum. No branch is omitted at a cutoff. Early termination upon reaching the product bound uses that bound alone. The grouped accumulator uses at most 4096 products of numerators below $4S$ and at most $S$ respectively. Even adding $S$ for rounding stays below $2^{125}$. The narrower sums use checked additions. The unsigned wrap in the hash calculation has no role in the prices.

For caching (3), first remove isolated nodes, retaining their product separately. Order the rest as in §3 with inactive nodes last. Put
$$
                 b(u,h,p)=u^2+\begin{cases}
                     0&h=0,\\
                     2h-1+p&h>0 .
                          \end{cases}
$$
Here $u\le5$, $h\le u$, $p\in\{0,1\}$ and $p=u\bmod 2$ when $h=0$. Thus each block of codes is exactly $[u^2,(u+1)^2-1]$. Each of seven possible nodes uses six bits. Twenty-one more bits encode the strict lower adjacency triangle. For a nonempty reduced graph the largest index is present in some adjacency bit, so even trailing code-zero nodes are recovered. The key is injective on these ordered data. Different graphs related by relabelling may share a key when they have the same ordered representation. A cached upper bound remains valid by using its processing order under the relabelling. A hash collision with a different full key is a miss.


## 6. Results and spectral conclusion

The [saved certificate](data/wilson_star_caps.json) gives the following upper bounds. Single and joint tests are divided by their corresponding allowances. For class 1108 there are six joint pairings and for 1374 there are 2460. The ordinary column is a cost, compared directly with $\tau$.

| law | ordinary | single passing ratio | joint ratio 1108 | joint ratio 1374 |
|---|---:|---:|---:|---:|
| heat kernel | 0.964849953235 | 0.958123782002 | 0.932753489237 | 0.933397377825 |
| Wilson | 0.997636843536 | 0.987912408066 | all single tests pass | all single tests pass |

For the rooted sum over all nonempty link-connected supports containing a specified link, tilted by $\lambda$ per active link, let $\mu=N/S$ be the upper bound at the root including completed cubes. The cutoff column gives the threshold numerator at scale $S$ for grouping small children.

| law | cutoff | prefix nodes | grouped children | $N$ | $\mu$ at most |
|---|---:|---:|---:|---:|---:|
| heat kernel | 18014398 | 149,243,619 | 3,662,401,902 | 878183078897860 | 0.024374476851 |
| Wilson | 14411518 | 324,556,635 | 4,653,523,291 | 970249501326834 | 0.026929833401 |

Both have $\mu<0.030=\lambda-1$. The prices are monotone in the plaquette coefficients. Use their monotonicity over each interval as in the [link proof](WILSON_SPINFOAM_PAIRS.md). The [cluster estimate](WILSON_WAVE26C_AUDIT.md#4-absolute-clusters-with-one-specified-link) and [winding count](WILSON_WAVE26C_AUDIT.md#5-temporal-wrapping-and-the-entire-finite-spatial-spectrum) give, at every fixed spatial torus $X$ of the indicated size and sufficiently large integer clock $t$,
$$
 0\le \log\operatorname{Tr}(T/\|T\|)^t
               \le16t |X|\mu\,e^{-g t},\qquad
                    g=8\log\frac{1.030}{1+\mu}.
$$
As $t\to\infty$, the right side tends to zero. Thus the top is simple and the sum of the remaining normalized powers is at most twice the right side eventually. Taking $t$-th roots bounds each positive excited eigenvalue ratio by $e^{-g}$. The resulting candidate bounds, rounded down, are

| model | whole interval of $b$ | lower bound per tick |
|---|---:|---:|
| heat kernel | $[0,0.780]$ | **0.043813139413** |
| Wilson | $[0,0.570]$ | **0.023881564300** |

As in the winding argument, bounded local observables inherit the exponential bound in thermodynamic limits taken from the periodic cylinders. All these estimates concern fixed lattice spacing. They give no uniform estimate as $b\to\infty$ and do not construct the continuum theory.

## 7. Verification

The [production check](scripts/wilson_star_caps.py) runs the rational local spin check, verifies both the one-vertex and two-end comparisons when needed, compiles [the C++17 program](scripts/wilson_star_caps.cpp), builds the price tables and checks the two final rates with Arb. The [second calculation](scripts/wilson_star_cap_checks.py) shares the price system and uses explicit integer coordinate tuples, sets of incident squares and uncompressed local graph keys. For both laws and both depth and traversal controls, the C++ and Python calculations agree at every entry of the seven-column table at each depth and in the terminal numerators. The four controls cover 9,887 visited nodes. The C++ controls were run with address and undefined-behavior sanitizers. See [their record](data/wilson_star_cap_checks.json).

~~~sh
python3 -B scripts/wilson_star_cap_checks.py --sanitize
python3 -B scripts/wilson_star_caps.py
~~~

These commands require python-flint, a C++17 compiler supporting unsigned 128-bit integers and assertions enabled. The second check is much longer. The source and input hashes in the main record identify the computation. The small reference checks do not independently enumerate the full tree. The [Lean file](UnifiedTheory/Audit/WilsonStarCaps.lean) treats the finite cap arithmetic, the state codes, substitution of disjoint products and conversion of the supplied numerators into rates. The graph enumeration, analytic price bounds and cluster argument require separate verification.

