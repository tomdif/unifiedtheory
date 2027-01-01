# A chord estimate for every simple polygon on the six-cube

25 December 2026 (New York) · Proof for review · [Integer enumeration and recurrence](scripts/wilson_chord_walks.cpp) · [Interval verifier](scripts/wilson_chord_walks.py) · [Record](data/wilson_chord_walks.json) · [Algebra](UnifiedTheory/Audit/WilsonChordWalks.lean)

## 1. A smaller complement

Use the [six-link pair test](WILSON_SIX_PAIRS.md) at Wilson $SU(2)$ coefficient $b=1.020$ on the spatial $6^3$ torus. In addition to its retained directions, select **all simple fundamental polygons** with products of fundamental squares on disjoint links. Again take one product per new support, with previous choices first. For the resulting complementary raw, uncentered trace $B_{\rm simple}$ in $A=H^2/Z_2$,
$$
 \boxed{ B_{\rm simple}(|k|<200)\le.01544\quad\Longrightarrow\quad
       U(4;6^3)<.01030\quad\Longrightarrow\quad g_{\rm lattice}\ge .0102 .}
$$
The first hypothesis remains **open**. The last step is [the six-cube period argument](WILSON_WINDING_MOMENTS.md#7-six-cube-propagation-and-an-endpoint-detail). The complement still includes additional invariant directions, higher spins and other combinations of cycles. For instance if an occupied graph consists of one simple polygon and vertex-disjoint isolated fundamental squares, its invariant space in fundamental degree is one-dimensional and is covered here. Merely edge-disjoint factors can admit other directions.

## 2. Charging contacts to a forbidden step

Let $\gamma$ be a simple polygon of length $n\ge6$ with $T$ turns. A chord is an unused lattice link between two polygon vertices. Let $C$ count chords. Count spatial faces meeting $j$ links by $n_j$. There is no face of type 4. Let $P$ count faces with just two opposite links and let $U$ count cyclic triples of steps of the form $(a,b,-a)$. A face with three links gives exactly such a triple, since at each internal corner the two links are consecutive. Thus $U=n_3$, and counting turns gives
$$
      n_2+2n_3=T+P .
$$
A face counted by $P$ uses two chords. A triple uses one. Each chord is used this way at most twice. In fact the perpendicular sides of the face must come from a common signed offset of the two endpoints, and there are at most two polygon edges at either endpoint. This argument also works on wrapping cycles. Hence
$$
       2P+n_3\le 2C,\qquad 2n_2+5n_3\le 2(T+C).                \tag{1}
$$

Apply [the angular estimate](WILSON_LINK_DILATION.md#2-a-first-application) with row 30. Put
$$
    A=.129457,\quad B=.121614,\quad F=1.122,\qquad V=1.154 .
$$
The five angular entries in the two channels satisfy $a_i\le A F^{i/2},\ b_i\le B F^{i/2}$ and $g^2\le F^5 V^2$. Since $\sum d(e)=2n_2$, (1) gives a bound for this polygon, **including arbitrary compatible square products**, in units of $\lambda$:
$$
 \frac{1.080704}{.967086}
       \left[1+3(B/A)^n\right] A^n F^{T+C}V^U .                 \tag{2}
$$
The absence of repeated vertices is essential to (1). The bound is not used for nonsimple walks.

Write the vertices in traversal order, starting at zero with a fixed first edge. At a vertex other than the initial and final vertices, let $c$ be the number of previously visited neighbors other than the immediate predecessor. Every such neighbor gives a chord and rules out one of the five nonreversing departures. At the final vertex the origin is used to close the polygon. There are then at most four chords to earlier vertices. Charging chords at their later ends counts each exactly once.

## 3. A return estimate retaining the endpoint

For all fluxes take positions modulo 6. For zero center flux take positions modulo 12 with target zero. Every return in the latter system has even winding in every axis, and the avoidance checks in either system use projection modulo 6. By symmetry take the first direction $+1$ and second either $+1$ or $+2$ with multiplicities 1 and 4. The first three vertices are now known.

Use the current position, previous two directions $p,d$ in chronological order and a flag indicating whether the previous three steps were a triple. At two steps set the flag false. For a proposed next direction $e\ne-d$ the local weight is
$$
       A F^{[d\ne e]} V^{[p=-e]} .
$$
The next state uses $d,e$ and flag $[p=-e]$. With at least two steps remaining exclude returns to any of the first three vertices. Also exclude $e=-p$ if the flag is set, since it would return to the vertex three steps back. At the last step require the true target, no reversal against the initial direction and no flag violation. Include $F^4$ for the possible final chords, one more turn test and both triple tests crossing the start.

To propagate any nonterminal state multiply each possible continuation bound by its turn and triple factors and sort the results in decreasing order $y_1,\ldots,y_b$. Use
$$
           A\max_{1\le l\le b} F^{5-l}\sum_{j=1}^l y_j,           \tag{3}
$$
with zero for an empty list. For any actual history there are $5-c$ remaining unoccupied neighbors, all among the candidates. Taking $l=5-c$ bounds their sum with the exact chord multiplier. When no step is possible the required bound is zero. This proves (3) by induction, without assuming an independent distribution of forbidden neighbors. It is important to maximize the **product** in (3), since using all the candidates could undercharge chords.

The C++ verifier stores upper bounds in units $2^{-39}$ and uses numerators over $10^6$ for each turn and triple factor together. In (3) round $AF^c$ upwards on a mesh of $2^{-32}$. Each partial sum fits in 64 bits since $5\cdot2^{39}\cdot1122\cdot1154<2^{64}$. Form the final product in unsigned 128-bit arithmetic and round upwards. The terminal calculation rounds up at each multiplication and the program checks the stored state bound never exceeds one. The state uses distinct parity layers at successive steps. Only the layer of the correct parity is read.

If the two initial values at $n-2$ remaining steps are $R_s,R_t$, multiply
$$
 \frac{648}{n} A^2(R_s+4F R_t)
$$
by the prefactor and square bracket in (2). Indeed there are $216\cdot6$ choices of starting point and first direction, and each polygon has $2n$ directed starts. The maximum simple length is 216. Summing lengths 20 through 216 gives **$.000364437$ for neutral and $.000915917$ for all fluxes**. The latter may also bound the nonneutral terms alone.

## 4. Exact short lengths and replay

Through length 18 enumerate all step sequences fixing the first occurrence of each axis to be positive and choosing new axes in their natural order. A sequence on $k$ axes carries $2^k\,3!/(3-k)!$ distinct signed renamings. Exclude earlier vertices except the start for closure, and prune when the shortest periodic distance to the start exceeds the steps remaining. Toggle a parity bit for the corresponding axis at each seam crossing. For each closure count the faces and the number of edges of each double-contact degree directly. Independently check $U=n_3$. Multiply rooted counts by $216/(2n)$, checking divisibility in every histogram bin.

These counts agree with the short lengths of [Wave 126 §2](mass_gap_swarm_20261221/route_e_redteam/AUDIT_WAVE126_RIGOROUS_221_CLOSURE_AND_NGAMMA.md) through 14. In particular the length-ten neutral upper bound used here is $.005501489$, retaining digits that matter when adding multiple costs.

| Length | Neutral count | Count with nontrivial flux | Neutral upper trace |
|---:|---:|---:|---:|
| 10 | 520,992 | 246,240 | .005501489 |
| 12 | 6,858,864 | 6,340,464 | .001290570 |
| 14 | 97,768,944 | 146,782,368 | .000334998 |
| 16 | 1,477,393,344 | 3,224,362,464 | .000093665 |
| 18 | 23,330,338,416 | 68,512,181,184 | .000027700 |

For each short histogram bin take the cheapest of the eight angular rows with the actual degrees. Verify that the two recurrence bounds in §3 also dominate the corresponding short sums at lengths 6 through 18. For neutral lengths 10 through 18 the aggregate is below $.007249$. With the longer tail use $.007614$ for all new neutral simple loops and all their compatible square products. For the known winding allowance at lengths 6, 8 and 10 one can replace $.004532$ by $.003045$, using the same angular estimate and the same feature list. The nonneutral cost at 12 through 18 is below $.001250$.

## 5. Combining the charges

Keep all prices and vertices of [the pair calculation](WILSON_SIX_PAIRS.md#5-cubic-test), in particular $m=.16888$. With $x=.003045/3$ for each known one-axis sector and $y=.001250+.000916+.000144$ for **all** additional charged winding sectors, use $3x^2+2xy+y^2$ as the squared sum bound. This includes the cross term even if all new contributions were in a single one-axis sector. The remaining nontrivial-sector traces cost at most $m$ per unit since $2(x+y)+.000454+.017/1.67219<m$. The assumed failure would now imply
$$
\begin{aligned}
 .01030\le {}&.011025\cdot.191773+.000507\cdot.043084+(m-.000507)\cdot.009815\\
 &+.02348\cdot.04667+(m-.02348)\cdot.005960\\
 &+.04410\cdot.012044+(m-.04410)\cdot.002065\\
 &+m\left(.00146+.003352+.007614+\frac{.01544+.000876}{1.67219}\right)
   +3x^2+2xy+y^2<.01030 .
\end{aligned}
$$
The high-degree electric bound $.000876$ is unchanged. A product with squares can have degree above the polygon's length. Counting some of those products also in the high-degree estimate is safe by positivity.

~~~sh
python3 -B scripts/wilson_chord_walks.py
~~~

The checker compiles with undefined-behavior checks and runs both enumeration and the integer upper recurrence. The angular and price checks are at 160 and 256 bits and agree. The Lean checks cover the scalar chord inequality, some integer bounds and sums and the last comparison. They take the geometric and analytic inputs separately. Nothing here asserts a continuum mass gap.

