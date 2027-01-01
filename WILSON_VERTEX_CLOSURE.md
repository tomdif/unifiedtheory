# Closing a vertex in the four-dimensional plaquette expansion

24 December 2026. Computer-assisted lattice argument for review.
[Local spin input](mass_gap_swarm_20261221/route_c_crossover/WAVE26_PILLAR4_SPINFOAM_PAST_0642_AND_1AXIS_DECIMATION.md)
· [Link prices and queue](WILSON_SPINFOAM_PAIRS.md) · [Edge floor and spectral proof](WILSON_WAVE26C_AUDIT.md)
· [Verifier](scripts/wilson_vertex_closure.py) · [Vertex recursion](scripts/wilson_vertex_closure.cpp)
· [Integer results](data/wilson_vertex_closure.json).

## 1. Statement

Assuming the Wave 25–26 spin-amplitude bounds specified in
[§2 of the link argument](WILSON_SPINFOAM_PAIRS.md#2-the-positive-counting-problem),
the following is a proof of two bounds in **lattice units** for the gap
in the full gauge-invariant spectrum, including the nontrivial electric
sectors. Take periodic spatial sides at least 30. The rates also hold
for the infinite-volume state obtained by taking periodic cylinders
to the thermodynamic limit.

| Four-dimensional $SU(2)$ plaquette law | interval | lower bound |
|---|---:|---:|
| Heat kernel, $c_k=\exp[-k(k+2)/(2b)]$ | $0\le b\le 0.720$ | $0.0588934$ |
| Wilson, $c_k=I_{k+1}(b)/I_1(b)$ | $0\le b\le 0.450$ | $0.0968935$ |

The intervals follow from positivity and coefficient monotonicity
in the counting bound. The exact small-box transfer comparison is a
different method, with a larger Wilson interval. The purpose here is
to improve the direct expansion in connected surfaces. Neither
interval contains the weak-coupling limit.

## 2. A cost for every unfinished link

Use the face and link weights, types, closure constraints and queue
of the [link proof](WILSON_SPINFOAM_PAIRS.md). A finalized link has
decided all its incident faces. Each active plaquette has at least one
finalized link. At the next link write $u,f,h,p$ for the current
active, forbidden and high counts and the active odd parity. A word
on the $6-u-f$ free slots adds $i$ fundamental, $j$ high even and
$l$ high odd faces, with $k=i+j+l$. Its cost is
\[
 L\,g(u+k,h+j+l)\,w_1^i w_2^j w_3^l\,
                 a^{3i-(u-h)}z^{3(j+l)-h}.                       \tag{1}
\]
Enforce degree at least two, even final parity, and the degree-two
type restriction. For ordinary row bounds we may relax that last
restriction if both faces were already present. A valid full
assignment has the same relative weight for any continuation order.

In both calculations use
\[
  a=1.250,\qquad z=1.300,\qquad L=1.030,\qquad
  \lambda=1.029,\qquad \tau=0.880 .
\]
For a prefix after the root with $q$ links in the queue we claim
\[
 \boxed{\displaystyle
   \sum_{\rm completions}\ \prod_{\rm further\ steps} v_L
                        \ \le\ \tau^q .}                          \tag{2}
\]
Here $v_L$ is (1) and the sum need only include assignments meeting
all the stated closure constraints. Extra invalid branches can be
discarded. In particular a large unfinished queue itself supplies
a saving. This is stronger than the constant one used in the pair
argument.

Call a row exceptional if $f\le1$ and either

* $u=1,h=0$, or
* $u=2,p=0$, allowing high labels.

The sum of (1) in every other row is at most
$0.879393143731<\tau$ in both calculations. The verifier enumerates
all words, counting as many bends as possible at a pure degree-two
exit. If an ordinary link exists, process it. The remaining queue
has at least $q-1$ links.

Otherwise choose a vertex $v$ where a finalized link and a queued
link meet in an active face. This is possible since a face supplying
a queued link also contains a finalized link. Along that face's four
boundary links some two consecutive statuses must differ. At $v$
process **all** queued incident links, including those activated there
in the process. An outgoing step can only decide faces through $v$.
Each such face has exactly two links at $v$. Processing at $v$ ends
in at most seven steps because one incident link was already finalized.
No queued link outside $v$ is finalized in this block. If $m$ queued
links were present there to start with, at least $q-m$ remain in the
whole queue. The local estimate proved below is
\[
               \sum_{\rm block\ exits}\prod v_L\le\tau^m .        \tag{3}
\]
Thus the weighted sum of $\tau^{q'}$ over exits of either kind of
block is at most $\tau^q$. Induct on the number of blocks, counting
completed leaves with $\tau^0=1$. Passing to all finite completed
leaves proves (2). No implication about an individual intermediate
level of the block is used.

## 3. All possible data at the chosen vertex

Represent the eight incident links by signed directions $0,\ldots,7$,
paired as $0,1$ through $6,7$. Two different directions are adjacent
if they are not opposite. Each adjacency represents a unique plaquette
corner. Denote the already finalized set by $S$, the initially queued
set by $T$ and the other directions by $U$. Here $m=|T|\ge1$. Let $H$
be the graph of already active faces between elements of $T$. Write
$u_i$ for the initial degree of $i\in T$. All active faces at the vertex
are between members of $S\cup T$.

For each $i\in T$ put $M_i=|\{j\in S:j\sim i\}|$ and
$c_i=u_i-\deg_H(i)$. Necessary conditions are
\[
  u_i\in\{1,2\},\quad
  \max(0,M_i-1)\le c_i\le\min(2,M_i),\quad
  0<\sum_{i\in T}c_i\equiv 0\pmod 2.                              \tag{4}
\]
Indeed every adjacency to $S$ is decided, with at most one forbidden
by exceptionality. The odd-face boundary at a vertex has even parity,
since each odd face through it contributes two incidences. The finalized
links contribute even parity individually. In $T$ the active odd parity
is $u_i\bmod 2$ by the exceptional row definition. The internal $H$
contribution counts twice. At least one $S,T$ contact is active by
the choice of $v$. Also $|S|-1\le M_i\le3$, so $1\le |S|\le4$.

Only $S,T,H,(u_i)$ are needed. We do not specify which neighbors in
$S$ contribute those $c_i$ active faces. For an upper bound give
every remaining adjacency outside $S$ and $H$ a free slot. This drops
some exclusions. Every actual block exit is still represented, by
choosing zero on the extra slots. The new order may be chosen on the
enlarged data and used on the actual prefix. All completions of the
latter remain possible.

There are **398720** labelled patterns satisfying (4) and **1418**
classes under signed permutations. The verifier constructs representatives
by taking the lexicographic minimum successively of $S,T,(c_i),H$
under the successive stabilizers. Independently it counts all three-color
assignments to $S,T,U$, all choices $(u_i,c_i)$ in (4), then graphs
on $T$ with prescribed degrees $u_i-c_i$. This last calculation
chooses the neighbors of the first remaining node and recurses on the
residual degrees. The counts agree with the sums of the orbit sizes
$384/|\operatorname{Stab}|$ separately for every $|S|,|T|$.
Allowing patterns in which some finalized degree would have been
too small is harmless.

## 4. Forgetting incoming high labels

At each $i\in T$ enter $u_i$ old fundamental labels for the purpose
of the block calculation. At $u_i=1$ the actual label was fundamental.
At $u_i=2$ denote the number of old high labels by $r\in\{0,1,2\}$.
The parity is unchanged. New labels retain their actual types.
At the eventual processing of this link let $d$ be its final degree and
$h$ the high count in the reset calculation, including its new labels.
Relative to (1) the actual cancellation powers supply an extra factor
$(a/z)^r$. When $h>0$ the required link price is bounded by the
reset one since
\[
              (a/z)^r g(d,h+r)=g(d,h)(e^{.02}a/z)^r\le g(d,h).
\]
For $h=0$ replace the pure price for even $d$ by
\[
 g^*(d,0)=\max\{g(d,0),\, (a/z)g(d,1),\, (a/z)^2g(d,2)\},
 \tag{5}
\]
taking the bent price at degree two irrespective of geometry. This
also covers the new incident links from $U$. The old label reset
only concerns counts in (1). No previously paid face factor is altered.
The price change is charged **once** at each link.

A degree-two exit with one high and one fundamental is discarded even
if both faces are already known at that step. This is safe in the reset
calculation. If two labels were present at the start and could have
been reset, degree two means both labels in the calculation are old
and fundamental. In all other degree-two cases involving a high
label, neither initial label could have been reset. Two high labels
need equal parity, which means equal type. Thus decisions do not
depend on whether the second label was inserted at an earlier move.
The procedure overcounts actual assignments by relaxing the magnitude
of high spins within a type, already accounted for by the face sums.

## 5. Recursion and numerical inequalities

The vertex recursion retains the unprocessed mask, the original free
graph, and a byte per remaining node with active count, high count and
parity. At a node with positive active count take the remaining neighbors
in the original free graph that are still unprocessed. These are exactly
its free slots. For each word meeting the constraints, multiply by
(1) with (5), delete the processed node and update the counts and
parities of its chosen neighbors. No other incident link is affected.
If all remaining active counts vanish, return one. Inactive components
that might join the global surface later are left to subsequent blocks.

In a byte the counts occupy three bits each. A remaining free slot
implies both counts are at most five, so the increment $1$ or $1+8$
cannot overflow either field. Updates to odd parity use exclusive-or.
Every multiplication of price numerators uses
$\lceil xy/2^{50}\rceil$ in unsigned 128-bit arithmetic with input
and output caps $2^{62}$. Input prices are ceilings checked with Arb
at 192 bits. Sums are checked before the next addition.
The two orders respectively choose fewest free slots with largest
active count and smallest index as tie breakers, and fewest free slots
with largest index as tie breaker. Both must pass. Their maximum
absolute discrepancies after upward rounding are $78/2^{50}$ and
$69/2^{50}$ for the heat kernel and Wilson.

| Endpoint | largest ordinary row at most | maximum of (3) divided by $\tau^m$ at most |
|---|---:|---:|
| HK .720 | .879393143731 | .972484615383 |
| W .450 | .879393143731 | .932152103311 |

The two orders use 89151333 and 55749077 word transitions per endpoint.
The maximum heat-kernel ratio occurs for one finalized direction and
two queued perpendicular directions forming the other two corners
of a triangle in the vertex graph. For Wilson it occurs with two
finalized directions and just one queued direction of degree two.

## 6. Full surfaces and the gap

Use $U(e)$ from [§4 of the pair proof](WILSON_SPINFOAM_PAIRS.md#4-paying-for-a-pruned-prefix),
the maximum single-step cost at tilt $\lambda$ over the monotone
superset of possible future states of a queued link. These single steps
use the original prices. If $D$ links have been finalized and $E_0$
is a lower bound on the final number of links, replace the former
continuation bound by
\[
 H=\prod_{e\in Q}\min(U(e),\tau\beta)\,
           \beta^{(E_0-D-q)_+},\qquad \beta=\lambda/L.              \tag{6}
\]
To prove it, first process the $m'$ original queued links whose
$U(e)<\tau\beta$, at their individual prices. The other original
links remain queued. Apply (2) at the resulting prefix, for at most
$\tau^{q-m'}$. Every counted completion still has at least
$\max(q-m',E_0-D-m')$ further steps, giving that many factors of
$\beta$ on reducing the tilt. This proves (6), including the case
of a terminal prefix.

Use the [Wave 26C integer DAG](mass_gap_swarm_20261221/route_c_crossover/dag_qkraft_int128.c)
with (6) at every stopping and pruning decision. As in the pair
calculation add the exact cube series with its certified tail.
The noncube floor is 20 by the [geometry correction](WILSON_WAVE26C_AUDIT.md).
The heat-kernel calculation uses depth 13 with at most 110000 expanded
states per layer. Wilson uses depth 12 with at most 80000.
The resulting bounds use the following integer numerators.

| Endpoint | $N_F$ | $\mu=N_F/2^{50}$ at most | $\lambda-1$ |
|---|---:|---:|---:|
| HK .720 | 24153527876803 | .021452643 | .029 |
| W .450 | 18703709136189 | .016612231 | .029 |

The rooted sum is at most $\mu$ at tilt $\lambda$. Apply
[the tilted cluster and wrapping argument](WILSON_WAVE26C_AUDIT.md#4-absolute-clusters-with-one-specified-link)
to get a gap of at least $8\log(\lambda/(1+\mu))$. This argument
uses the original lattice transfer for the final spectral deduction.
The combinatorial convergence proof only uses connected surfaces.

## Reproduction

From the project root, using python-flint and compilers for C11 and C++17,
run

~~~sh
python3 -B scripts/wilson_vertex_closure.py --local
python3 -B scripts/wilson_vertex_closure.py
~~~

The first command checks the orbit counts and both vertex recursions.
The second includes the full prefix sums. The JSON reports the normalized
row bounds rounded up and the rates rounded down in units of $10^{-12}$.
No Monte Carlo inputs enter. Verification of these finite inequalities
leaves the analytic spin-amplitude and cluster arguments to mathematical
review.

## Independent checks

[One Wick recurrence](WILSON_VERTEX_MOMENTS.md) now gives a separate
proof and exact integer check of the local prices used in §1, for every
spin. The [Lean module](UnifiedTheory/Audit/WilsonVertexClosure.lean)
checks the abstract block induction including passage to the supremum
over finite depths, the remaining tilt exponent, the deduction of the
eigenvalue bound from even clocks, and both numerical rate roundings.
[The axiom check](scripts/CheckWilsonVertexClosure.lean) reports only
the usual three axioms. The identification of the particular transitions
with plaquette surfaces, the combinatorial computations, integration
and the wrapping bound remain outside the Lean result.
