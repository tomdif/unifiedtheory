# Missing triangles in the local spin graph

24 December 2026 AST · Local estimate for review · [Haar tensor](WILSON_VERTEX_MOMENTS.md) · [High spins](WILSON_SPIN_BUNDLES.md) · [Direction check](scripts/wilson_open_bends.py) · [Lean arithmetic](UnifiedTheory/Audit/WilsonOpenBends.lean)

## 1. Result

Use the graph $\Gamma\subset K_{2,2,2,2}$ at a lattice site. A node is an incident link, opposite links form a part of size two, and the edges are the occupied plaquettes through the site. An **open bend** is a node $i$ with exactly two neighbors $a,b$ in distinct parts and with the edge $ab$ absent. Both neighbors are in parts other than that of $i$. Thus the plaquettes at $i$ meet in different planes and the third plaquette that would close a triangle at this end of the link is unoccupied.

Start with the product bound for
$$
 V(\Gamma)=\prod_{q\in E(\Gamma)}d_q^{1/4}\sqrt{I(\Gamma)},\qquad
 I(\Gamma)=\int\prod_{q=uv}X_{d_q}(x_u x_v^{-1})\prod_u dx_u
$$
from the [spin bundle estimate](WILSON_SPIN_BUNDLES.md). Here $X_d$ is the character of the $d$-dimensional irreducible representation of $SU(2)$. The factors in the bound are per node and per edge at this site. A high edge of dimension $d\ge3$ costs
$w(d)=(d/2)^{3/4}(3/d)^{7/24}$ and a fundamental edge costs $w(2)=1$. A high degree-two node costs $e^{-212/1000}$, independent of flatness. A fundamental pair costs $1$ if flat and $2^{1/12}$ otherwise.

**Claim.** At *every* open bend simultaneously multiply its node price by

| incident dimensions | multiplier |
|---|---:|
| both 2 | $2^{-1/12}$ |
| both equal to a common $d\ge3$ | $2^{-1/8}$ |

Unequal dimensions at a degree-two node give zero. These multipliers apply separately at the two ends of each lattice link. In particular a bent fundamental pair costs just one at an end with no closing plaquette. For a coplanar pair keep the old price.

## 2. Proof

Write $r=2^{1/24}$. Integrating at an open bend with matching labels gives
$$
 \int X_d(x_a x_i^{-1}) X_d(x_i x_b^{-1})\,dx_i=d^{-1}X_d(x_a x_b^{-1})
$$
by Haar orthogonality. Real characters allow either orientation. Replace the two edges by a single edge of dimension $d$ joining $a,b$ and isolate $i$. The new graph $\Gamma'$ is still simple and respects the same four opposite pairs. Exactly one edge factor disappears. Consequently
$$
 V(\Gamma)=d^{-1/4}V(\Gamma').
$$
The two retained endpoints keep their degrees and multisets of incident dimensions. Every other surviving node keeps even its neighbor set.

Use induction on the number of nonisolated nodes, eliminating a **high** open bend whenever one is available. The base case with no open bend is the previous bound. For nonzero integrals all pairs match in both graphs.

Let $m$ be the original number of common neighbors of $a,b$, including $i$. Since $a,b$ are in distinct parts, $1\le m\le4$. Away from $a,b$ only the $m-1$ other common neighbors can gain a triangle, and hence a price increase. At the endpoints only degree-two nodes can increase their price. For $m\le2$ this gives at most three increases. For $m\ge3$ both endpoints have degree at least three, again leaving at most three. The count allows a change of flatness at either endpoint.

* At a fundamental elimination no high open bend remains in the original graph. High prices on surviving nodes therefore cannot rise. A fundamental node price increases by a factor of at most $r^2$. The product of all increases is at most $r^6=2^{1/4}$. This cancels $d^{-1/4}$ exactly. The removed node after discount costs one and $w(2)=1$.
* At a high elimination each increase is at most $r^3$, including a possible loss of a high discount. The product of increases is bounded by $r^9$. The removed node after discount and the removed edge together cost $e^{-212/1000}r^{-3}w(d)$. It suffices to show
  $$
  d^{-1/4} r^{12}\le e^{-212/1000} w(d).
  $$
  The left side to the fourth power is $4/d$. For the right side use $e^{-212/1000}\ge(1-106/1000)^2\ge799/1000$ and
  $w(d)^4=(3/2)^3(d/3)^{11/6}$. Then $3(799/1000)^4(3/2)^3>4$.

In either case the inductive price on $\Gamma'$ times $d^{-1/4}$ is covered by the proposed price on $\Gamma$. No independence of different eliminations is required.

For a check on the fundamental multiplier, take the cycle of length four on four different axes. It has four open bends, $I=2^{-2}$ by repeated convolution and $V=1$. The new bound is exact, so there is no room to decrease the uniform fundamental factor further in this pricing scheme.

## 3. Partial information in a surface count

A finalized degree-two link has fixed neighbors in the graph at either end. When the closing plaquette is already forbidden the discount can be taken immediately. When it is still undecided, record the discount against its future rejection. Distinct link ends can make requests on the same plaquette. Rejection earns the product of these requests, activation earns none. Missing requests may always be dropped. A bound on all completions can ignore all outstanding requests, since their factors are at most one. This procedure never assumes that an undecided face is absent.

At scale $2^{55}$ upward numerators are $34006656023022863$ for the fundamental and $33038552538190365$ for a high pair. Run

~~~sh
python3 -B scripts/wilson_open_bends.py
~~~

The [integer record](data/wilson_open_bends.json) counts 96 choices of center and unordered arms, with $16^2$ pairs of incident edge sets each. Of the 24,576 possibilities just 672 reach the upper count of three potential increases. The [Lean file](UnifiedTheory/Audit/WilsonOpenBends.lean) checks the arithmetic, the counting implication and the induction conditional on a local reduction. It does not formalize Haar orthogonality or the graph interpretation. This result concerns the local tensor and does not by itself establish a new range of couplings.
