# Resolving the two ends of an unfinished link

24 December 2026 AST · Computer-assisted fixed-spacing argument for review · [High-spin prices](WILSON_WEIGHTED_FOREST.md) · [One vertex](WILSON_VERTEX_CLOSURE.md) · [Spectral argument](WILSON_WAVE26C_AUDIT.md) · [Driver](scripts/wilson_frontier.py) · [Certificate](data/wilson_frontier.json)

## 1. Scope and numbers

On a periodic spatial torus with all three sides at least **48** in lattice units, consider the complete gauge-invariant transfer spectrum of the ordinary isotropic four-dimensional $SU(2)$ model. The following are candidate lower bounds for the gap in negative log transfer ratios per tick. They use the absolute surface expansion, and pass to a state obtained from periodic cylinders by a thermodynamic limit. They do not address the removal of the cutoff.

| Plaquette coefficients multiplying $(k+1)\chi_{k/2}$ | interval | gap at least |
|---|---:|---:|
| $e^{-k(k+2)/(2b)}$ | $0\le b\le0.750$ | $0.049184014274$ |
| $I_{k+1}(b)/I_1(b)$ | $0\le b\le0.500$ | $0.014137308277$ |

The first ingredient is a saving on high-spin labels in [the dimension calculation](WILSON_WEIGHTED_FOREST.md). The second is a conditional count at **both** ends of an edge. These help in different cases. The Wilson row already passes the one-vertex comparison with the new prices. In the heat-kernel row two of the 1418 local classes fail. There the adjacent end supplies the needed improvement.

## 2. The continuation inequality

Use [the face assignment](WILSON_SPINFOAM_PAIRS.md#2-the-positive-counting-problem) and the pure link prices there, with (1) of the dimension calculation for the mixed links and high faces. At tilt $L$ use
$$
 L\, g(d,h') w_1^i w_2^j w_3^k\,
                a^{3i-(u-h)}z^{3(j+k)-h} .                         \tag{1}
$$
As before $u,h$ count old active and high faces, $i,j,k$ count newly inserted faces of the three types, $d=u+i+j+k$, $h'=h+j+k$. At a finalized link require $d\ge2$, even number of odd faces, and at degree two agreement of the two types. This only drops zero integrals. Products over the whole surface have no $a,z$ factors, since each face is new at one link and old at three. Thus any deterministic processing order on the remaining queued links gives the same relative weight per completion. In particular the order may depend on decisions already taken.

Use the following constants in thousandths. There is no second tilt here, $L=\lambda$.

| law | $1000a$ | $1000z$ | $1000L$ | $1000\tau$ |
|---|---:|---:|---:|---:|
| heat kernel | 1245 | 1315 | 1033 | 878 |
| Wilson | 1251 | 1254 | 1033 | 895 |

**Claim.** At a nonempty prefix, if $q$ activated links remain in the queue, the sum of the products of (1) over all its completions is at most $\tau^q$. At a complete leaf the empty product is one.

Induct on the number of links still available for processing in the finite torus. An ordinary row uses the same definition as [the one-vertex proof](WILSON_VERTEX_CLOSURE.md#2-a-cost-for-every-unfinished-link). A row with $f$ forbidden slots is exceptional only for $f\le1$ and either $u=1,h=0$ or $u=2$ and old odd parity zero. All ordinary rows sum to at most $0.870187019863$ and $0.893658411408$, respectively, below $\tau$. One ordinary step therefore works by induction. Otherwise all rows are exceptional. Take any vertex with an active contact between a finalized and a queued link. Such a vertex exists on a face that gave a queued link to the prefix, since that face has a finalized edge as well.

Write $S,T$ for the finalized and queued directions there. The active graph among $T$ is $H$. The [admissibility and orbit proof](WILSON_VERTEX_CLOSURE.md#3-all-possible-data-at-the-chosen-vertex) gives 398720 labelled patterns and 1418 representatives. The same reset works here because the high price is independent of its positive high count and $z\ge a$. Cost all old labels as fundamental and use the larger of the pure bent price and the compensated high prices at initially pure even exits, as in [the reset argument](WILSON_VERTEX_CLOSURE.md#4-forgetting-incoming-high-labels). In particular a mixed old pair with odd parity zero is relaxed to two old fundamental labels. A single old slot always had a fundamental label. Resetting at both ends of a shared link is done just once in (1).

If any contact vertex passes the one-vertex test, process there. The largest ratio to $\tau^{|T|}$ among the passing classes is at most $0.989194111000$ in the first case and $0.983271044646$ in the second. Suppose **all** contact vertices fail. For the heat kernel the only possibilities, up to symmetry, are
$$
 \begin{array}{c|c|c|c|c}
 \text{index}& S&T&H&(u_i)_{i\in T}\\ \hline
 1108&\{0\}&\{2,4\}&\{24\}&(2,2)\\
 1374&\{0,2\}&\{4\}&\varnothing&(2)
 \end{array}
$$
Here $24$ denotes the edge joining 2 and 4 and opposite directions are paired consecutively from zero. The numbers are zero-based in the sorted list.

## 3. The conditional two-end calculation

Fix a failing vertex $v$. In the first class the already assigned face between the two queued links must have been introduced by one of its two other edges. Pick as $e$ a member of $T$ whose far endpoint $w$ touches such a finalized edge along that face. The opposite endpoint then has an active contact on this face. The check includes either possible choice. In the second class use the sole member of $T$.

Before processing $e$, describe the star at $w$. If it has an active contact it too is in one of the failing classes. Otherwise there is no active face from a queued link to a finalized link in that star. In this last case erase the finalized directions from the constraints, treating them as inactive directions, and retain just the graph of active faces between queued links. Each of its nonisolated nodes has degree one or two by exceptionality. Erasing these restrictions is safe for an upper bound. Every actual completion has zero in the extra slots. A formerly finalized direction cannot actually be activated by any choice along a valid path.

Align the common direction at both ends with label 0 in their own frames, pointing along $e$ from that end. The remaining six orthogonal directions label the same six faces. To match the two frames use all 48 signed permutations of these directions. The old active slots have to agree. A slot known forbidden in either frame cannot be chosen and the union of the known forbidden slots has size at most one. For index 1108 also require the indicated active contact at $w$. At either end, the number of active neighbors in $S$ on the central link is determined by $u_e-\deg_H(e)$. Test every placement among the adjacent finalized directions.

For an allowed word $\omega$ on the remaining central faces, pay (1) once, denoting it $v_e(\omega)$. At either end $x$ let $m_x$ be the number of old queued links there **apart from $e$**. Let $r_x(\omega)$ count the newly activated incident links at that end. Let $A_x(\omega)$ be the total cost of continuing to process all queued links incident to $x$ until none remains there. Include links that become activated during this continuation. This is exactly the vertex recursion after the central decision. Set
$$
            B_x(\omega)=
       \min\{\tau^{r_x(\omega)}, A_x(\omega)/\tau^{m_x}\}.
$$
The first option leaves that end untouched, so the inductive bound includes its $m_x+r_x$ queued links. The second clears that end. After $e$ is finalized the two remaining stars have disjoint links and disjoint undecided plaquettes. Indeed any elementary square containing both adjacent vertices has $e$ on its boundary. In particular a decision at one star cannot change a link incident to the other. New queued links elsewhere can only help the inductive estimate. These statements justify using either option separately at the two ends and multiplying the results. The claimed bound follows if
$$
      \sum_\omega v_e(\omega)B_v(\omega) B_w(\omega)\le\tau,       \tag{2}
$$
since the remaining power is $\tau^{q-1}$. The choice to process either end is a function of the central word alone.

The [Python comparison](scripts/wilson_link_ends.py) generates all 55962 graphs in the no-contact relaxation with the distinguished node active, or 1356 classes under the 48-element group. Each node in increasing order chooses enough later neighbors for total degree at most two, with the initial node required to choose at least one. It verifies the orbit count against the full enumeration. In the contact case every member of $T$ is tried as the distinguished edge. The [conditional recursion](scripts/wilson_link_ends.cpp) uses the same integer prices as the single-vertex program and evaluates the two processing orders for each end. The larger numerator is used. At denominator $2^{50}$, both alternatives for $B$ are rounded up **before** taking the minimum. Python sums the integer triple products at denominator $2^{150}$. The two central prices have to agree in each summand.

| starting index | compatible pairs checked | maximum of left side of (2) divided by $\tau$, at most |
|---|---:|---:|
| 1108 | 6 | 0.950030384218 |
| 1374 | 2460 | 0.950765165774 |

The result completes the induction on the continuation sum. It does not bound the initial choice at a completely empty configuration.


## 4. Paying for all unfinished branches

For an edge with active and forbidden counts $(u,f)$, high count $h$, odd parity $p$ and flat flag $r$, upper bound a single move by the sum of (1) over words on its remaining slots. In a pure degree-two move from one old face, at most four continuations are bent. Use all four if available and one flat if there are five. For an old pair use the actual flag. Other decisions use the degree and count data alone. Define $U_e$ as the maximum of the resulting sums over
$$
    u'\ge u,\quad f'\ge f,\quad h\le h'\le h+u'-u ,
   \qquad (h',p',r')=(h,p,r)\quad\text{if }u'=u.
$$
This includes every possible later state while the edge stays queued. Set $C_e=\min(U_e,\tau)$. At a prefix the completion sum is at most
$$
                              \prod_{e\in Q} C_e.                  \tag{3}
$$
Indeed first process the old queued edges with $U_e<\tau$ at their individual prices. No other queued edge has been finalized. Apply §2 after these steps and discard the extra powers of $\tau$ from new links. This proof permits zero $U_e$. There is no lower edge-count assumption.

The [prefix calculation](scripts/wilson_frontier.cpp) uses the following deterministic traversal. Choose a specified root link. At the first decision combine all words in the orbit under permutations of the three perpendicular directions and independent interchanges of their signs. The sum of the first costs multiplies the continuation in one representative. Only the **finite prefix** through depth 22 needs these symmetries. If periods differ, each orientation still has exactly the same local moves and upper bounds through this depth after relabelling axes. In each direction the explored region lies within distance $D+1$ of the starting vertex after $D$ steps. At periods at least $2D+4$ the local labels agree with the infinite lattice. The bound for subsequent completions applies on the original torus. Thus different periods need not have a global rotation interchanging the axes.

Thereafter choose the link with the fewest undecided incident faces. In the production order next prefer the larger number of finalized incident links at the busier endpoint, then at the other endpoint, then the larger active count, with a fixed coordinate tie break. The traversal needs only its current path. It uses no hash merging of different surface prefixes after the root.

Each open face of a selected link has three other unfinished links. For two different face slots the two triples are disjoint. Therefore for each of the four possible labels at one slot one can calculate the three resulting caps in (3) **before** considering the combination with the other slots. Include cap one at every link that stays inactive. The product for all untouched queued links is common to every choice. For a full word let $v$ be this common factor times the product of the appropriate slot factors. Thus $v$ is a valid completion bound at the child.

* A finished support has no pending links and contributes the prefix cost.
* At depth 22 or when the child prefix cost times $v$ is at most $18014398/2^{55}$, use this upper bound. No such branch is omitted. The calculation groups the costs of these siblings before multiplying by the parent prefix cost.
* On other branches repeat the calculation. At any nonempty prefix take the smaller of the bound by (3) and the sum of child upper bounds. The summation can stop when the partial sum already reaches (3), in which case (3) alone suffices.

The [table generator](scripts/wilson_frontier_rows.py) uses 192-bit Arb. The step prices include the tilt and are rounded up at scale $2^{55}$. A nonnegative product of stored values $x,y$ uses $\lceil xy/2^{55}\rceil$. In the grouped sum, before the rounding, there are at most 4096 terms each with first factor below $4\cdot 2^{55}$ and second factor at most $2^{55}$. Their sum fits in 128 bits. The precomputed star prices use the separate scale $2^{50}$. All builds require assertions.

## 5. Endpoint results and the gap

The new traversal includes completed cubes in its sum. There is no separate addition or subtraction for them. Writing $N$ for the final upper numerator and $\mu=N/2^{55}$, the results are

| case | nodes processed | $N$ | $\mu$ at most |
|---|---:|---:|---:|
| heat kernel | 51,389,142 | 960837462275695 | 0.026668596839 |
| Wilson | 43,785,689 | 1123238534536404 | 0.031176132080 |

Both are below $0.033=\lambda-1$. The coefficient monotonicity and edge-connected decomposition in [the link proof](WILSON_SPINFOAM_PAIRS.md) therefore supply the rooted, tilted bound over both complete coupling intervals. Apply the [absolute cluster estimate](WILSON_WAVE26C_AUDIT.md#4-absolute-clusters-with-one-specified-link) and [time-wrapping argument](WILSON_WAVE26C_AUDIT.md#5-temporal-wrapping-and-the-entire-finite-spatial-spectrum). For each fixed spatial torus and all large enough clocks $t$ they give
$$
 0\le \log\operatorname{Tr}(T/\|T\|)^t
       \le16t|X|\mu\, \exp[-8t\log(\lambda/(1+\mu))].
$$
Taking $t$-th roots of the excited trace bounds every nonvacuum eigenvalue ratio by $(1+\mu)^8/\lambda^8$. This proves the rates in §1 with downward rounding. The passage to the periodic-limit state uses the bounded local correlation argument there. A different boundary law needs its own justification.

The following runs the high-spin rational check, the two local orders, the joint tests and the two complete prefix calculations. It requires Python with python-flint and a C++17 compiler supporting unsigned integers of width 128.

~~~sh
python3 -B scripts/wilson_frontier.py --write
~~~

The [saved results](data/wilson_frontier.json) include integer totals by depth and hashes of the price inputs. The test at $0.760$ for the heat kernel passed a local comparison but the full sum with the separate parameters tested exceeded its allowance. Failure of an upper-bound test does not imply gap closure.

## 6. Separate checks

A [dictionary-based traversal](scripts/wilson_frontier_checks.py) uses explicit four-dimensional coordinates and square labels. It reconstructs the queue and incident faces at each recursive call. It shares the analytic prices and rounding order, so this is a check on the combinatorics and implementation of the prefix recursion. At depths 7 and 13 with coarser cutoffs, all four numerators and all seven columns at each depth matched the C++ program with address and undefined-behavior sanitizers enabled. The four runs in the [record](data/wilson_frontier_checks.json) visit 9144 nodes. The depth-22 certificate above was also reproduced by the full driver from fresh builds.

~~~sh
python3 -B scripts/wilson_frontier_checks.py --sanitize
~~~

The [Lean file](UnifiedTheory/Audit/WilsonFrontier.lean) has 18 finite checks and an [axiom replay](scripts/CheckWilsonFrontier.lean). Both downward-rounded gap rates are checked directly from the stated integer numerators via three terms of the odd logarithm series. The proof also checks the component size inequality, the tree reserve, bounds for two conditional costs and the accumulator size. The graph enumeration, C++ program and analytic transfer argument are outside the Lean file.
