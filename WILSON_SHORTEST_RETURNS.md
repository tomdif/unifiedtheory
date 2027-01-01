# Shortest returns and the shared link in a product of two components

26 December 2026 (New York) · Proof for review · [Enumerator](scripts/wilson_shortest_returns.cpp) · [Verifier](scripts/wilson_shortest_returns.py) · [Record](data/wilson_shortest_returns.json) · [Scalar checks](UnifiedTheory/Audit/WilsonShortestReturns.lean)

## 1. Result for a spatial six-cube

For $SU(2)$ at Wilson coefficient $b=1.020$, let $B_{\ge22}$ bound the uncentered raw trace in $A=H^2/Z_2$ of the remaining directions on degree vectors having **a connected component with at least 22 strands and a site of valence at least four**. One may use the entire raw trace on these vectors. The cutoff in the following hypothesis applies to the **total** electric degree.
$$
 \boxed{B_{\ge22}(|k|<200)\le .01465\quad\Longrightarrow\quad
        U(4;6^3)<.01030\quad\Longrightarrow\quad g_{\rm lattice}\ge .0102.}
$$
In units of $\lambda$ the sufficient allowance is $.00876$. The trace bound is **open**. The second implication is the [period estimate](WILSON_WINDING_MOMENTS.md#7-six-cube-propagation-and-an-endpoint-detail) for spatial sides at least six at this one coupling. It leaves the physical gap and the continuum construction open.

Two changes relative to the [previous calculation](WILSON_BRANCH_PRODUCTS.md) permit the increase from $.00638$ and cover degree twenty. The first computes the full routing sum there. The second bounds the product of a rung and a simple polygon using an extra column in the square expansion of the polygon.

## 2. Counting the graphs and all their routings

As in [the first connected count](WILSON_BRANCH_TRACE.md#2-counting-at-a-repeated-vertex), pair strand ends at each vertex, forbidding a pair of ends with the same underlying link. A connected admissible support admits a single tour. For clarity, start with any such pairing. Two circuits meeting at a vertex can be joined by one of the two switches between their paired ends there. If both switches were forbidden one of the two original pairs would have equal link names. Continue until just one circuit remains. Write $E$ for the number of **labelled** pairings giving one tour.

In a cyclically nonreversing directed traversal, consider the positive cyclic gaps between consecutive occurrences of each repeated vertex. Let $D$ be the minimum of these gaps, $s$ the total number of gaps of length $D$. On the side-six torus $D$ is even, $4\le D\le n/2$, and reversing direction preserves the multiset. Start only at the initial position of a gap of length $D$ in the chosen orientation. Each labelled one-tour pairing now has $2s$ directed starts. Thus for each accepted word rooted at zero with first uses of axes positive and in order, include the weight
$$
                \frac{108\,M\prod_e k_e!}{sE}                         \tag{1}
$$
both for the count of supports and multiplying its entire routing polynomial. Here $M$ is $6,24,48$ for one, two, three axes. Indeed the starting vertex contributes 216 and the assignment of strand labels to occurrences contributes $\prod k_e!$. The cancellation of $s$ is done **for each labelled pairing**. The shortest return and tie count can change between Euler tours of a single graph. Formula (1) also handles periodic direction sequences.

The first $D$ steps return to zero. Each partial traversal rejects gaps shorter than $D$ and prunes by the shortest periodic distance to zero for either the first or the last return. The last step counts the closing gap to zero. At other vertices the remaining wrap gaps of length at most $D$ must end at positions $1,\ldots,D-1$ of the list. Check these against the last occurrence. Summing $M A/s$, for $A$ the number of visits at repeated sites, recovers the old count of directed words per origin starting at a repeated site. Summing $M n/s$ gives the corresponding count allowing any start on the nonsimple words. Subtracting 216 times that number from the [directed return count](WILSON_OCCUPIED_TAIL.md#6-checks-and-entire-tail) and dividing by $2n$ gives the simple polygon count.

The routing polynomial counts every pairing by the sorted list of numbers of singly occupied links in its circuits. It depends only on the equality pattern of visited sites. A cache hit requires the entire pattern to agree. Each ordinary site receives its own fresh label when the cache entry is computed. Endpoint pairs uniquely name undirected links here. Start each successive circuit with the least unused strand in its fixed orientation. At the current end, close to the initial end if allowed or take any still unused strand incident at that vertex with a different link name from the incoming one. The first choice is available even if the circuit could continue. Unused copies of a link can be represented by one choice multiplied by the number of copies, by permutation symmetry of the remaining labels. This gives all pairings once and also gives $E$ in the coefficient for a single circuit.

## 3. Exact recovery and numerical checks

In a bin fixed by the support, the sums of (1) and of (1) times any routing coefficient are integers. Each term is rounded **down** on a mesh of $2^{-40}$ and the final value rounded **up** to an integer. The downward error for one coefficient is less than one because the number of accepted words is less than $2^{40}$. The code combines all occurrences of a coefficient within a word before rounding and verifies the recovery error. The score used to select a deletion below has an invariant tie rule. This matters for integrality.

| Degree | Accepted words after symmetry | Old rooted count per origin | Simple polygons |
|---:|---:|---:|---:|
| 14 | 65,379 | 7,677,000 | 244,551,312 |
| 16 | 1,551,986 | 194,007,696 | 4,701,755,808 |
| 18 | 35,917,858 | 4,963,359,030 | 91,842,519,600 |
| 20 | 896,359,965 | 128,230,581,120 | 1,798,167,762,000 |

Through eighteen the verifier also groups the two censuses using the common statistics and compares all 92,478 support and pairing counts. At degree twenty the numbers of connected branching degree vectors with zero through three odd axes are respectively
$$
 577943213400,\qquad 668887206264,\qquad117262202472,\qquad253379664.
$$

For the integer ranges at $n\le22$, each vertex is visited at most five times and so each link is traversed at most five times. At most eleven sites and eleven links can have multiplicity at least two. There are at most 44 double-contact faces, 29 triple-contact faces and 22 full faces. The polynomial uses at most five digits in base 32. For fixed total multiplicity the number of matchings at all sites is at most $945^4\cdot3$ by increasing successive ratios of the odd double factorials up to $9!!$. Similarly $\prod k_e!\le120^4\cdot2$. These bounds cover the 64-bit factors and the 128-bit scaled numerator in (1) times a coefficient. The accumulators have explicit overflow checks. The hash uses unsigned wraparound only for choosing a cache slot.


## 4. Prices at the two largest degrees

Use the [partial integration formula](WILSON_EDGE_REMOVALS.md#2-the-partial-integral). For one fixed dilation row, any whole-space routing coefficient has the same prefactor as in [the pairing estimate](WILSON_BRANCH_TRACE.md#3-bounding-a-routing), extended to five visits with $2^5/6!$ and to five traversals with $6/2^5$. For the radial contribution take $R_5=(4/5)R_4$ as an upper price. The [higher radial bound](WILSON_LINK_DILATION.md#5-radial-and-repeat-estimates) used for $R_4$ has a decreasing geometric factor. The ratio of the successive electric weights is at most $b/12$ by the Bessel series, and $W>.112$. Thus the new upper price suffices.

Use full activation or hold one link fixed. For a degree $j$ link with $a,b',e$ incident faces of types two, three, four take the score
$$
     1525a+4297b'+6940e-P_j,\qquad P=(7500,12700,18500,24200,29900).
$$
Choose the largest positive score, breaking ties by the smallest $j+8a+64b'+512e$. The effect on the product of face prices is $f^{-a}(f/g)^{b'}(g/h)^e$. Cancel the active link price and replace it by $4u/(1+3t)$ if $j=1$, or $c_j(b)$ otherwise. This operation uses the same rounded link price in the original product and in the divisor. Both prices bound the full invariant space, so one may take the smaller in each bin.

With the eight rows and upward rounding the resulting bounds before $\rho=1.080704/.967086$ are

| Degree | Neutral | Other fluxes |
|---:|---:|---:|
| 18 | .001021029 | .000244663 |
| 20 | .000496881 | .000171754 |

No savings from a special basis are taken at these degrees. Keep the earlier [degree ten through sixteen prices](WILSON_EDGE_REMOVALS.md#4-counting). For the additional single connected components through twenty, with all compatible square products, this gives normalized upper bounds **$.020708$ and $.000959$**, respectively. As before these charges supplement the earlier treatment of the eight-strand directions and the two six-cycles.

## 5. Multiplying a simple polygon by a rung

After the [previous peeling convention](WILSON_BRANCH_PRODUCTS.md#2-covering-the-directions), restrict this change to exactly two remaining components. One is a simple fundamental polygon $Q$ of length six through eighteen, the other the degree-eight rung along the common link of squares $p,q$. Let $S$ be the spectators. Use $u=c_1(b), v=c_2(b)$ and the [three-path formula](WILSON_EIGENVALUE_BUDGET.md#3-a-shared-edge-costs-very-little-extra). Write $X=X_p X_q$, $r=2\operatorname{Im}U\cdot\operatorname{Im}V$ for the two holonomies through the common link. With $\chi$ the boundary of the two squares, the Haar unit rung has feature
$$
     \Psi=(2X-\chi)/\sqrt3=(3X/2-r)/\sqrt3 .
$$
The following inequality holds for readings by **any** real linear functional. Apply it after multiplying by $\chi_Q X_S$ and applying the same projection and transfer to each term. With $a=u^2$ and $\Delta=4a-3v>0$, and using the letters $X,r$ now for the two readings,
$$
 aX^2+\frac{4av}{3\Delta}r^2-\frac v3(3X/2-r)^2
                =\frac{(\Delta X+2vr)^2}{4\Delta}\ge0.                 \tag{2}
$$

The common weight outside (2) includes $u^6$ on the six outer links of the rung, $u^{|Q|}$ on the polygon and $w^{|S|}$ on the spectators, where $w=u^4$. Thus the first term $aX^2$ has precisely the weight for $Q$ with the additional subset $S\cup\{p,q\}$ because $a u^6=w^2$. This subset was already available.

* The allowed square set for $Q$ consists of **all** faces avoiding its links. In the [orbit calculation](WILSON_LOOP_ORBITS.md#2-geometry), the [simple cycle estimate](WILSON_CHORD_WALKS.md#2-charging-contacts-to-a-forbidden-step) and the short winding estimate there, all subsets are included in the rotation or the positive tilt. At the [planar and bent hexagons](WILSON_JOINT_POLYGONS.md#3-linear-and-residual-operators) the linear enlargement includes all subsets off the two defining faces and the residual tilt all subsets off the boundary. For the present extra subset one uses the ordinary Young bound on the boundary reading, without a companion rung on that boundary. This is the unpaired case of the [joint comparison](WILSON_EIGENVALUE_BUDGET.md#3-a-shared-edge-costs-very-little-extra).
* The subset does not label an edge-disjoint square product since $p,q$ share a link. They are its **unique** pair sharing a link. The spectators have disjoint links and avoid the whole rung. The label of the polygon and the subset therefore recover the rung, the spectators and the intended reading, including when a spectator touches $Q$ at a vertex. The allocation does not consume a pure square column of the separate comparison for an isolated rung. The column used here has a distinguished polygon $Q$.

It remains to charge the second term of (2). Keep the common link fixed, integrate all six outer links, and use $|r|\le2$ on their field directions. This works because $r$ is separately linear on those six variables. The squared reading after the transfer is bounded by the two-layer diagonal form as in the [dilation calculation](WILSON_LINK_DILATION.md#3-decoupling-all-active-links). The radial coefficient on each outer link is bounded by $W f^{i/2}$, where $i$ counts double contacts. There are two triple contacts and $q'=0$ or $2$ internal double contacts according as the pair is planar or bent. Its replacement cost before the common $\rho$ and the contacts with $Q$ is at most
$$
      \frac{16av}{3(4a-3v)} W^6 f^{q'}g^2
        < .110854\,W^6 f^{q'}g^2 .                                  \tag{3}
$$
There are 1296 and 2592 choices. The polygon keeps its own two angular channels since the private temporal variables on its links are disjoint. For the incidence estimate one can still count the original seven-link support of the rung, with six sites and $20-2q'$ single faces. A cross contact with an inactive side adds no extra cost. A face with an active and an inactive rung side cannot meet $Q$ since $Q$ avoids the vertices of the rung.

## 6. The combined comparison

Use the [insertion formulas](WILSON_BRANCH_PRODUCTS.md#4-the-insertion-estimate) with short branching components through degree twenty and short simple polygons through eighteen. Replace the rung price only in the short branching times simple pair row. In all other rows, including the long simple polygon insertion, charge the entire rung as before. The verifier removes the exact computed summands from the upper sum before inserting (3), then repeats the common-row minimization. It never subtracts an upper bound from the actual trace.

| Short collection | Zero winding components | One | At least two |
|---|---:|---:|---:|
| Branch and simple | 7574467428 | 518404186 | 13716919 |
| Both branching | 1261995930 | 78322236 | 2306632 |
| Three or more, with branching | 1871744256 | 220712828 | 13105563 |

Units are $10^{-12}$ after $\rho$. The first entry was 10227914157 before (2) at the new degree cutoff. Add the last column to both upper bounds. Long insertions contribute at most 27396413 neutral and 64721971 unrestricted. This gives **$.010765$ neutral and $.000912$ nonneutral** for the mixed terms.

Keep the [eight-step cubic comparison](WILSON_BRANCH_PRODUCTS.md#6-an-eighth-step) with $m=.12718$ and the same vertices. The new values are
$$
 x=.003045/3,\qquad y=.00231+.000959+.001384+.000912=.005565,\qquad
 D=.00146+.003352+.007614+.020708+.007968+.010765=.051867.
$$
We have $2(x+y)+.000454+.016/1.67219<m$. Under the hypothesis in §1 a failure would give
$$
\begin{aligned}
 .01030\le{}&.000579\cdot.191773+.005800\cdot.034859+(m-.005800)\cdot.007890\\
 &+.002005\cdot.04667+(m-.002005)\cdot.005960+
     .010376\cdot.012044+(m-.010376)\cdot.002065\\
 &+m\left(D+\frac{.01465+.000876}{1.67219}\right)+3x^2+2xy+y^2<.01030 .
\end{aligned}
$$
Here $.000876$ is the [raw tail from total degree 200 on](WILSON_OCCUPIED_TAIL.md).

~~~sh
python3 -B scripts/wilson_shortest_returns.py
~~~

The replay regenerates the earlier streams too. For the development run those streams were reused, and the degree-twenty count used an unbounded cache with full key comparison. The distributed program caps the cache and uses exact keys on every lookup. The interval results agree at 160 and 256 bits. The Lean part checks the scalar recoupling inequality, multiplicity and rounding implications and the final arithmetic. The enumeration, geometric coverage and analytic input estimates require separate review.

