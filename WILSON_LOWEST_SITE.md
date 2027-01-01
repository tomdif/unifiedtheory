# Charging each surface at its least site

24 December 2026 AST · Fixed-spacing proof for review · [Local improvement](WILSON_OPEN_BENDS.md) · [Continuation method](WILSON_STAR_CAPS.md) · [Driver](scripts/wilson_lowest_site.py) · [Exact totals](data/wilson_lowest_site.json)

## 1. Result

Use the four-dimensional isotropic $SU(2)$ action with normalized single-plaquette density $\sum_{k\ge0}(k+1)c_k\chi_{k/2}$ on a periodic spatial torus. For the heat kernel $c_k=\exp[-k(k+2)/(2b)]$. For Wilson $c_k=I_{k+1}(b)/I_1(b)$. At zero use the continuous extension. The following lower bounds are on the gap in negative log transfer ratios per lattice step, on the **entire gauge-invariant spectrum**, for spatial sides **all at least** the indicated size. They also give decay in periodic-cylinder thermodynamic limits.

| minimum side | heat kernel $0\le b\le0.822$ | Wilson $0\le b\le0.610$ |
|---:|---:|---:|
| 52 | 0.007028421441 | 0.009540610617 |
| 64 | 0.025713024718 | 0.028422291476 |
| 96 | 0.051653482905 | 0.055504695162 |
| 128 | 0.063002408115 | 0.068183580852 |
| 256 | 0.072785353763 | 0.081917596854 |
| 512 | **0.073041178873** | **0.082995420042** |

The earlier [disjoint groups proof](WILSON_STAR_CAPS.md) reached 0.780 and 0.570. The main change here is that for small surfaces we can choose a favorable starting site. This would ordinarily lose a factor equal to the support size. A change of the exponential weight pays for that factor. Large surfaces have a separate estimate which permits winding and makes no choice of a least site on the torus.

## 2. The change of starting point

Use the [positive surface sum](WILSON_SPINFOAM_PAIRS.md), [high-spin prices](WILSON_SPIN_BUNDLES.md) and [missing triangles](WILSON_OPEN_BENDS.md). Write $W(P)$ for the resulting nonnegative upper weight of a plaquette set with its three-valued nonzero labels, before the tilt. Here and below one can keep only the open-bend savings for fundamental pairs. Include the restrictions on parity, minimum degree two and equality of types at degree two. Also discard a labelling if the corner graph at any site has a bridge. Its Haar integral vanishes. Indeed rotate all group variables of one side of the cut by a common right multiplier. Only one corner character changes and integrating the multiplier kills it. This applies before any contraction. Grouping labels and then summing gives an upper bound for the absolute polymer weight. Use the endpoint coefficients throughout the interval by the monotonicity in [the pair calculation](WILSON_SPINFOAM_PAIRS.md).

Let $n=n(P)$ count occupied lattice links. Write $L$ for the larger tilt used in the enumeration, $\lambda$ for the smaller one used in the cluster bound, $1<\lambda<L$, and $q=\lambda/L$. Let $m$ be a lower bound on **all four** torus periods. The time period can ultimately be taken arbitrarily large.

**Lifting.** If $n<8m$, no axis can have all its slabs occupied. In a crossed slab the graph of crossing links joined by plaquettes has minimum degree at least two, hence at least four vertices and four edges. The slab uses at least four crossing links and four distinct spatial links at its bottom. Different slabs in this direction charge disjoint links. This is the [winding count](WILSON_WAVE26C_AUDIT.md#5-temporal-wrapping-and-the-entire-finite-spatial-spectrum) with this axis as time. Every occupied link lies on a face. Cutting at an empty slab in each direction lifts the connected surface to the ordinary lattice. The lift is unique up to translation, since all link displacements along paths are specified. Its span in each direction is at most $\lfloor n/8\rfloor<m$. The same span bound holds for any finite connected surface on the cover, by the same slab proof. Therefore every permutation of such a shape projects injectively to every torus under consideration. Unoccupied edges between extreme sites do not enter the graph. Translating the unique lift to its lexicographically least site gives a unique anchored shape. A nonzero torus translation fixing the projection would lift to a translation fixing a finite nonempty set after adjustment by periods, which is impossible.

**Return to a specified link.** Fix any axis $i$ and one positive link in that direction. For one translation class of a small surface there are exactly $n_i(P)$ translates using the link, where $n_i$ counts links in this direction. Sum over the small anchored shapes, with weights $W(P)\lambda^n$. The four directional sums are equal by permuting coordinates on the cover and reanchoring. This argument also works for unequal periods. Thus the specified-link sum from small shapes is
$$
                  \sum_{P\ {\rm small,anchored}}\frac{n}{4}\,W(P)\lambda^n.       \tag{1}
$$

At the least site only positive directions can occur. Let $h(P)$ be the number of occupied directions there. The corner graph is simple, nonempty and has minimum nonzero degree at least two, so $3\le h(P)\le4$. Suppose we have upper bounds
$$
 A\ge \sum_{P\ {\rm small,anchored}}h(P)W(P)L^n,\qquad
 U\ge \sum_{P\ni e}W(P)L^n .
$$
The second sum is over the original unrestricted torus. To obtain the first upper bound we add four separate calculations with a specified positive link from the origin and no negative sites. An anchored shape occurs in precisely $h(P)$ of them.

**Cubes.** The four positive elementary cubes through the origin with all labels fundamental have $n=12$ and $h=3$. Each has six faces and twelve bent pairs with triangles at both ends, so its upper weight is $4c_1^6$. Their contribution to the first sum at tilt $L$ is $C=48 c_1^6 L^{12}$. This identity is about the positive counting weights and does not require a lower bound on any integrated amplitude.

Let
$$
 k=\left\lceil\frac{\lambda}{L-\lambda}\right\rceil,\qquad p=kq^k.
$$
The difference of consecutive terms of $nq^n$ is $q^n(q-n(1-q))$, so $p$ is its maximum. On all remaining small shapes apply $nq^n/4\le p h(P)/12$. For $n\ge8m$ use $q^n\le q^{8m}$. This proves the specified-link bound
$$
 \boxed{\displaystyle
 \sum_{P\ni e} W(P)\lambda^n
       \le \frac{p}{12}(A-C)+q^{12}C+q^{8m}U .}                         \tag{2}
$$
The $C$ coefficient on the right is nonpositive. A lower rounding of $C$ is therefore safe. The unrestricted calculation need not sort the surfaces by size.

## 3. Uniform cost of the remaining links

Keep the prices $w_1,w_2,w_3$, the pair flatness rule and the high prices with $D_2,\ldots,D_6=(-212,-72,105,301,521)$ of [the star proof](WILSON_STAR_CAPS.md#2-prices-and-the-uniform-continuation-estimate). At a move on a link with $u$ old slots occupied, $h$ of them high, adding $i,j,k'$ fundamental, even high and odd high faces respectively, the cost before any open-bend discounts is
$$
 Lg(u+i+j+k',h+j+k')w_1^i w_2^j w_3^{k'}
                      a^{3i-(u-h)}z^{3(j+k')-h}.                      \tag{3}
$$
As each new face becomes old at three other links the factors $a,z$ cancel. In the two calculations use

| law | $1000b$ | $1000a$ | $1000z$ | $1000L$ | $\tau$ |
|---|---:|---:|---:|---:|---:|
| heat kernel | 822 | 1193 | 1199 | 1020 | 1 |
| Wilson | 610 | 1216 | 1216 | 1019 | 1 |

The uniform cost from any nonempty prefix is at most **one**, proved by induction on the number of remaining links. One can always omit any as yet unclaimed discounts. An ordinary queued link is processed alone with sum of (3) less than one. If none is ordinary, a vertex with an active contact between a finalized and a queued link exists, by considering a plaquette that activated a queued link.

Let $f$ count forbidden slots and $p'$ the parity of old odd labels. For the heat kernel use [the same ordinary cases as before](WILSON_FRONTIER.md#2-the-continuation-inequality). The exceptions are $f\le1$ and either one old fundamental or $u=2,p'=0$. For Wilson the exceptional list is larger. It requires $f\le1$ and $u\le2$. At $u=1$ allow an old fundamental and also, only for $f=0$, an even high label. At $u=2$ allow $p'=0$ and also, only for $f=0$, $p'=1$.

### 3.1. Parity at the vertex

Write $S,T,H$ for the finalized directions, the queued directions, and the graph of old contacts within $T$ respectively. As in [the vertex enumeration](WILSON_VERTEX_CLOSURE.md#3-all-possible-data-at-the-chosen-vertex) there are at most four members of $S$. Each member of $T$ has at most two active and one forbidden slots, and at most one opposite in $S$. The number of contacts from $T$ to $S$ is at least two by the bridge restriction. At $i\in T$ that number is $u_i-\deg_H(i)$. In the enumeration it may range from $\max(0,c_i-1)$ through $\min(2,c_i)$ for $c_i$ available directions in $S$.

The sum of the old parities on $T$ is even. An old $T$-$T$ edge counts twice and the sum of odd crossings from $S$ is even by parity at its finalized members. In the heat case $p'_i=u_i\bmod 2$ at every member. For Wilson allow a change from this parity at any subset of members with $c_i=u_i-\deg_H(i)$, imposing the even sum. This includes all true changes since only links with $f=0$ can change. Additional forbidden slots away from $S$ may be forgotten. This leaves all real choices in the sum with zeros in those positions.

For every unchanged parity, reset old labels to fundamentals as in [the earlier reset](WILSON_VERTEX_CLOSURE.md#4-forgetting-incoming-high-labels). A changed single is an even high. A changed pair is charged as one fundamental and one even high. Indeed the pair had at least one high label and $z\ge a$. Dropping one old high while keeping the other can only increase the move price, since the high price depends just on the final degree. The parity constraint excludes final degree two at a changed pair. If a reset removes all old high labels at a pair and there are no new high ones, use the larger of the bent pure price and the high price times $(a/z)^h$ for $h=1,2$. This is exactly the reset table of the link-end check. The local program uses byte codes $65,2$ for unchanged singles and pairs and $9,74$ for changed ones.

There are 1,418 heat cases. For Wilson there are 2,334 classes before the parity choice. Of them 2,294 admit a choice, giving 14,322 classes after the choice. An independent enumeration fixes the two subsets without symmetry reduction, then assigns total degrees and crossing counts and counts graphs with the residual degree sequence by deleting the first vertex. When $r>0$ nodes can change parity there are $2^{r-1}$ choices. When $r=0$ check parity directly. This gives 663,936 labelled patterns before parity and 4,700,100 after it. The program checks the corresponding orbit totals separately for each pair $(|S|,|T|)$.

### 3.2. Two incoming singles and the joint test

One refinement to the cost of processing all active directions at a vertex is needed. Suppose $S=\{s\}$, $T$ consists of two links, $H$ is empty and both old labels are fundamental. Process the two links in $T$ first. If one still has only the old slot and adds a single fundamental to a direction $j$ outside $T$, the plaquette $sj$ is absent since $s$ was finalized. For $j$ opposite $s$ use the flat price, a multiplier $2^{-1/6}$ on the bent price. Otherwise apply the [open-bend bound](WILSON_OPEN_BENDS.md) at this end, a multiplier $2^{-1/12}$. The old single really is fundamental since the ordinary test already removed single high labels of odd parity. No multiplier is needed at any other move. The two upward numerators at scale $2^{50}$ are 1003062783760422 and 1062708000719465.

If any contact passes, processing all its active directions by the [local recursion](WILSON_VERTEX_CLOSURE.md) costs at most one. For the heat kernel the only failures are classes 1108 and 1374 of [the previous two-end proof](WILSON_FRONTIER.md#3-the-conditional-two-end-calculation). In the Wilson list the sole failure is class 1786, the same geometry as 1108, with unchanged parity. Thus the same conditional test applies. In the triangle geometry the $T$-$T$ plaquette was introduced by one of its other links, so choose a member of $T$ with an active contact at its other end on that plaquette. In particular the Wilson joint test **never needs** a no-contact partner of unknown parity. In the second heat geometry use the sole member of $T$ and include the no-contact orbits. The actual joint calculation uses no new discounts. An opposite end with a passing star would already have settled the induction.

All move and local product roundings are upward. The ordinary column uses $10^{12}$, the single column $2^{50}$, and the maximum joint ratio $10^{12}$.

| law | ordinary maximum | largest passing single | joint pairings | maximum joint |
|---|---:|---:|---:|---:|
| heat kernel | 997961117024 | 1122544596646653 | 6 and 2460 | 985206092243 |
| Wilson | 998741356813 | 1117076573325382 | 2 | 907461545678 |

Each is below the corresponding denominator. This completes the uniform estimate. In particular, with $\tau=1$ the earlier [future caps and disjoint star bounds](WILSON_STAR_CAPS.md#3-a-single-group) apply. The large prefix searches themselves do not need to track missing triangles.

## 4. Starting at the least site

For the four anchored calculations, choose an auxiliary torus so large that every small anchored shape in §2 embeds in a central patch. Forbid all links based at negative sites in lexicographic order in a sufficiently large neighborhood of the origin. Here a link is based at the starting point of its positive orientation. Each forbidden link is treated as finalized with all its incident plaquettes zero. It costs one, carries no active labels and has no effect on telescoping. In the neighborhood this forbids exactly the faces whose lexicographically least vertex is negative, since the base of a positively oriented elementary square is its least vertex. An active surface can never cross a forbidden link. The argument for the continuation estimate in §3 still applies. A nonempty queue arose from a real activation at a processed link. The additional finalized links create no active contacts. They can be included in $S$ and the crossing parity argument unchanged.

The bound at the first link is the sum over words in three slots on distinct positive axes. In particular two occupied slots always form a bend. No permutations or sign changes are used to identify these words. Subsequent moves use exactly [the earlier prefix calculation](WILSON_STAR_CAPS.md#4-several-groups-and-rounding). The program preloads the root word list at its unique key $(0,3,0)$. Each later processed link has nonzero old count. In the explicit search only endpoints of real processed links are centers for disjoint groups. Forbidden links also count towards the ordering score.

The initial negative region in the code need only agree with the auxiliary boundary where the finite calculation reads it. After $d$ decisions all touched link endpoints are within lattice distance $d+1$ of the origin, by induction on adding a square at a known link. A star reads incident links and squares there, at most two more steps. The initialization extends to distance $D+5$ at depth $D=24$. The artificial torus may be arbitrarily larger. There is no need to impose a lexicographic half-space globally on the original torus. For the unrestricted $U$ calculation on that torus the original period requirement $2D+4=52$ remains in force.

The integer scale is $B=2^{55}$. The two cutoff numerators for $A$ and $U$ are 4503599 and 9007199254. The uniform cap is exactly $B/B$. The driver uses the original Arb prices and rounds the **future** upper bounds down to $B$ only when they would exceed this proven cap. Move prices are never capped.

| law | first direction 0 | 1 | 2 | 3 | $A$ numerator | $U$ numerator |
|---|---:|---:|---:|---:|---:|---:|
| heat kernel | 17982576883138 | 16658620065089 | 15916346093061 | 15497296518269 | 66054839559557 | 28902791164014056 |
| Wilson | 11607318858646 | 10773155333936 | 10299335237710 | 10028883665240 | 42708693095532 | 24076410705221516 |

The four anchored runs visited 17,154,029 heat nodes and 13,361,467 Wilson nodes. The unrestricted runs visited 5,088,034 and 4,933,466. Using these numerators and an Arb lower enclosure of $C$ gives the following inputs to (2), in millionths.

| law | $A$ upper | $C$ lower | $U$ upper |
|---|---:|---:|---:|
| heat kernel | 1834 | 1070 | 803000 |
| Wilson | 1186 | 690 | 669000 |

## 5. From the finite checks to the spectrum

Apply (2) at the values below. Each $\mu$ column is an **upper** numerator at scale $10^{12}$. All comparisons in this table use integers.

| $m$ | heat $10^4\lambda$ | $k$ | heat $\mu$ | Wilson $10^4\lambda$ | $k$ | Wilson $\mu$ |
|---:|---:|---:|---:|---:|---:|---:|
| 52 | 10056 | 70 | 4716915343 | 10050 | 72 | 3802175040 |
| 64 | 10077 | 82 | 4466319855 | 10071 | 85 | 3528333466 |
| 96 | 10110 | 113 | 4493296965 | 10104 | 118 | 3413991767 |
| 128 | 10127 | 139 | 4755963502 | 10121 | 147 | 3510528535 |
| 256 | 10149 | 199 | 5708082867 | 10146 | 231 | 4263720975 |
| 512 | 10150 | 203 | 5775013175 | 10150 | 254 | 4524295799 |

In every case $\mu<\lambda-1$. By [the absolute cluster and winding proof](WILSON_WAVE26C_AUDIT.md#4-absolute-clusters-with-one-specified-link), for all sufficiently large time periods $t$ at fixed spatial torus $X$,
$$
 0\le\log\operatorname{Tr}(T/\|T\|)^t\le16t |X|\mu\,e^{-gt},\qquad
 g=8\log\frac{\lambda}{1+\mu}\ge
        \frac{16(\lambda-1-\mu)}{\lambda+1+\mu}.
$$
The last inequality follows from $\log((1+x)/(1-x))\ge 2x$ for $0\le x<1$. The normalized top is simple since the trace tends to one. Taking $t$-th roots after removing its contribution bounds every positive excited transfer ratio by $e^{-g}$. The bound passes to bounded local observables in periodic-cylinder limits. It gives no positive uniform estimate as the bare parameter tends to infinity. The continuum limit needs further arguments.

## 6. Reproduction and scope

~~~sh
python3 -B scripts/wilson_open_bends.py
python3 -B scripts/wilson_lowest_site_checks.py --sanitize --write
python3 -B scripts/wilson_lowest_site.py --write
~~~

Use python-flint and C++17 with unsigned 128-bit integers and assertions enabled. The [C++ file](scripts/wilson_lowest_site.cpp) has two builds. The local build imports the previous vertex solver, and the other includes the previous star engine up to its main function. [The full replay](data/wilson_lowest_site.json) includes source hashes and per-depth totals. An [independent small calculation](scripts/wilson_lowest_site_checks.py) uses integer coordinate tuples, explicit square dictionaries and unpacked graph keys. It agrees on all seven per-depth integers and the returned numerators in [16 controls](data/wilson_lowest_site_checks.json), covering 4,035 visited nodes, with address and undefined-behavior sanitizers on the C++ side. It shares the analytic price system. It does not independently repeat the full search.

The [26 Lean lemmas](UnifiedTheory/Audit/WilsonLowestSite.lean) with [axiom checks](scripts/CheckWilsonLowestSite.lean) include the peak of $nq^n$, the directional averaging and cube comparisons, the integer conversions for all twelve entries and the final log inequality. They take the counting and cube totals as inputs. Graph enumeration, the lifting argument, Haar analysis and the application to transfer operators are mathematical and computational obligations outside that file.
