# Two queued links can pay for one another

24 December 2026. New fixed-spacing argument for review, building on Route C
[Wave 25](mass_gap_swarm_20261221/route_c_crossover/WAVE25_PILLAR4_DEGREE_SPLIT_SPINFOAM_AND_HEAT_KERNEL_0642.md)
and [Wave 26](mass_gap_swarm_20261221/route_c_crossover/WAVE26_PILLAR4_SPINFOAM_PAST_0642_AND_1AXIS_DECIMATION.md).
For the edge floor, scope and spectral step see the
[separate audit](WILSON_WAVE26C_AUDIT.md). All coupling conventions here
are the ones in those notes.

## 1. Claim and dependencies

Subject to the local spin-amplitude inequalities of Waves 25–26 and the
finite computations below, the following bounds hold on spatial tori
with all sides at least 30 and pass to the infinite-volume lattice
state obtained from periodic cylinders. The unit of time is one
lattice step.

| Four-dimensional $SU(2)$ measure | interval | lower bound for the gap |
|---|---:|---:|
| Heat kernel $c_k=e^{-k(k+2)/(2b)}$ | $0\le b\le .665$ | $.0421844$ |
| Wilson $c_k=I_{k+1}(b)/I_1(b)$ | $0\le b\le .380$ | $.0391429$ |

Haar measure is understood at zero. These are **strong-coupling lattice**
statements. They do not use an Abelian critical coupling, a match of
lowest Fourier coefficients, a flow from weak coupling or a continuum
limit. The tests are sufficient, so neither endpoint identifies a
transition.

The coefficients multiply $(k+1)\chi_{k/2}$ in the plaquette density
with its constant term normalized to one. Both sequences are increasing
in $b$ for $k>0$. For Wilson write $c_k$ as the product of
$I_{n+1}/I_n$ for $n=1,\ldots,k$. Each such ratio is the derivative
of $\log(b^{-n}I_n(b))$, whose second derivative is a variance under the
exponential tilt of $(1-x^2)^{n-1/2}\,dx$ on $[-1,1]$. Thus endpoint
certificates dominate the entire intervals.

## 2. The positive counting problem

The rooted sum $F(\lambda)$ is the sum over **edge-connected** closed
plaquette supports containing a specified link of the absolute integrated
activity times $\lambda^E$, where $E$ counts distinct links. Closed
means every link used has degree at least two. Split nonzero labels $k$
into types $1$, $2$ (even $k\ge2$) and $3$ (odd $k\ge3$). Types 2 and 3
are called high. Set
\[
 w_1=c_1,\qquad
 w_j=\sum_{k\text{ of type }j} ((k+1)/2)^3 e^{-8/100}c_k
 \quad(j=2,3).
\]
At a link of degree $d$ with $h$ high labels the price is
\[
 g(d,h)=\exp(2(b_d+(h-1)/100)),\quad h\ge1,\qquad
 (100 b_1,\ldots,100 b_6)=(-10,-2,1,16,38,61).
\]
For pure links take $g=1$ at a flat pair, $2^{1/6}$ at a bend,
$2(73/324)^{1/6}$ at degree four and
$2^{3/2}(581761/746496)^{1/8}$ at degree six.

The local input is precisely (1.7) of Wave 25C and the mixed estimate
(1.6) of Wave 26C. After grouping labels they bound the absolute sum
by the product of these face and link prices. Odd labels occur an even
number of times at every link, and at degree two both labels must agree
by orthogonality. Relax the latter to agreement of type, optionally
omitting the test if both faces were already introduced. These
relaxations only increase the sum. A unit cube is treated separately.
Its six labels are identical. The Haar integral of a closed cube with
the face dimensions included is $(k+1)^2$ by successive face gluing
(or use the two-index orthogonality at all 12 links and count the
eight free vertex indices). Twelve cubes use the root, so their exact
contribution is
$12\lambda^{12}\sum_{k\ge1}(k+1)^2c_k^6$.

Begin at the specified link. At each link processed decide all its free
incident plaquettes, either excluding each or assigning it a nonzero
type. Finalize this link. The queue contains all unfinalized links
incident to an active plaquette. Every full assignment is generated once
under any deterministic choice of the next link, since discovery cannot
stop short of an edge-connected completion. Every prefix can change
the future choice rule.

Write $s=(u,f,h,p,r)$ for the counts of already active, excluded and
high incident faces, the parity of active odd labels, and a bit for a
flat pair when $u=2,h=0$ (zero otherwise). Let the choices among
$n=6-u-f$ free slots add $i,j,l$ of types $1,2,3$. Set $k=i+j+l$.
At tilt $L$ charge the step
\[
 v_L=L\,g(u+k,h+j+l)\ w_1^i w_2^j w_3^l\
 a^{3i-(u-h)} z^{3(j+l)-h}.                                      \tag{1}
\]
For a pure pair use the actual flat or bent price. Require $u+k\ge2$,
$p+i+l$ even and the degree-two rule. The powers of $a,z$ telescope
because each face is introduced once with exponent three and is already
present at its other three links. More generally the partial product
has exactly the still-unfinalized incidence powers. Thus **the relative
weight of a fixed completion of a fixed prefix is independent of all
future processing choices**.

Let $R_s$ be the sum of (1) over all slot words. At $u=1,h=0$, count
the first $\min(n,4)$ slots as bends and a possible fifth as flat on
a degree-two exit. This upper bounds any orientation, and gives exact
multiplicities when $f=0$. At $u=2$ with two high or mixed faces already
present we may use only parity for the no-addition exit.

## 3. An adaptive continuation estimate

Use the two exceptional states
\[
 A=(1,0,0,1,0),\qquad B=(2,0,0,0,0)
\]
(the latter is bent). Let $D$ be the maximum $R_s$ off these two
states, $A_f$ the maximum for $u=1,h=0,f\ge1$, and $A_h$ the maximum
for $u=h=1$. All three will be below one, although $R_A,R_B$ exceed one.

### A common free plaquette

Two distinct queued links in a common free plaquette have just that
one plaquette in common. If the first is of type $s$ and the second
of type $t\in\{A,B\}$, process them consecutively. For $t=(u,0,0,p,0)$
define the four costs according to the decision on that plaquette
\[
 C_0=R_{u,1,0,p,0},\qquad
 C_1=\begin{cases}
 \max(R_B,R_{2,0,0,0,1}) & t=A,\\
 R_{3,0,0,1,0}&t=B,
 \end{cases}
 \quad
 C_2=R_{u+1,0,1,p,0},\qquad C_3=R_{u+1,0,1,1-p,0}.
\]
If $x$ is the word chosen at the first link, an upper bound for this
ordered pair is
\[
 P_{s,t}=\max_{1\le i\le6-u_s}\sum_x v_L(s,x)\, C_{x_i}(t).
\]
The maximum accounts for the relative orientation including a possible
flat continuation. Write $AA=P_{A,A}$, $BB=P_{B,B}$ and
$AB=\min(P_{A,B},P_{B,A})$, using the less costly order.

### When no two queued links share a free plaquette

Suppose the queue is nonempty and consists entirely of $A,B$ links.
If an $A$ exists choose it as $e$, otherwise choose any $B$. Every new
plaquette of $e$ gives three fresh links. Indeed, a finalized one would
already have decided that plaquette and a queued one would give a free
pair. Distinct new plaquettes through $e$ have no further link in common.
At any fresh link the new active count is one. If a high face was added,
process a fresh link on it for cost at most $A_h$.

Suppose instead that all additions are fundamental.

* If $e$ was $A$, then at either endpoint there is another $A$ link
  $f$. The mod-two boundary of the active odd plaquettes has even
  incidence at every vertex. Finalized links and queued $B$ links have
  even parity. The link $f$ is collinear with $e$ or the two links
  lie in the unique active face of $e$, since a perpendicular pair at
  this vertex would otherwise have a free or excluded common plaquette.
  Both have zero exclusions. If any new face makes a bend with the old
  one, take its fresh link $h'$ incident to this endpoint. It is
  perpendicular to $f$ in either case. The link $f$ remains $A$.
  The face between $h'$ and $f$ is free since $f$ had no exclusions,
  $h'$ was fresh and that face does not contain $e$. If $h'$ has an
  exclusion, process just $h'$ for at most $A_f$. Otherwise process
  the free $AA$ pair. If the only addition is flat, stop the block
  after $e$.
* If all links were $B$, two perpendicular links at an endpoint of
  $e$ are supplied by its two old faces. Any new face gives a fresh
  link $h'$ there perpendicular to at least one of these old links $f$.
  If $f$ is finalized the face between $h'$ and $f$ was excluded, as
  $h'$ was fresh. Otherwise $f$ is still $B$ and this face is free.
  Hence process $h'$ for at most $A_f$ if it has an exclusion, or
  process the free $AB$ pair. With no addition stop after $e$.

Let $J_A,J_B$ be the resulting weighted sums over the first link.
Specifically multiply (1) by $A_h$ on an addition of any high type.
Otherwise multiply by $\max(A_f,AA)$ on a bent addition from $A$ and
by $\max(A_f,AB)$ on any nonempty addition from $B$. Use one in the
remaining cases.

### Why the test suffices

If
\[
 \max(D,AA,AB,BB,J_A,J_B)\le1,                                   \tag{2}
\]
then from every noninitial prefix the sum of all relative completion
weights at tilt $L$ is at most one. When an ordinary row is available
process it. In a queue of exceptional rows use a free pair if present
and otherwise the preceding construction. Thus in at most three steps
the block has total outgoing relative weight at most one. Terminal
branches count with factor one. Induction on truncated block depth
bounds the total weight of completed leaves by one, and monotone
convergence gives the claim. No bound on the total mass of an
*intermediate* level inside a block is needed.

## 4. Paying for a pruned prefix

At the smaller tilt $\lambda<L$ put $\beta=\lambda/L$.
For each link of the present queue take $U(e)$ to be the largest
single-step row at tilt $\lambda$ over the following superset of its
future states. From $(u,f,h,p,r)$ allow $(i,j,k,m,t)$ with $i\ge u$,
$j\ge f$, $h\le k\le h+i-u$ and when $i=u$ preserve $(h,p,r)$.
These conditions are necessary since already decided faces do not
change. Let $D_0$ count finalized links, $q$ be the queue size and
$E_0$ be a lower bound on the final support size. For a noncube
completion one can use 20 by the [corrected proof](WILSON_WAVE26C_AUDIT.md).
Using 12 for a prefix still compatible with a cube is harmless.

The following bound holds for the remaining sum of relative weights
of noncube completions:
\[
 H=\prod_{e\in Q}\min(U(e),\beta)\,
           \beta^{(E_0-D_0-q)_+}.                              \tag{3}
\]
Indeed first process just those $m$ present links for which
$U(e)<\beta$, in a fixed order. They are not lost as the queue evolves.
Each costs at most its own $U(e)$, regardless of previous choices.
From there every contributing completion uses at least
$\max(q-m,E_0-D_0-m)$ more links. Switch to tilt $L$, apply (2), and
put back at most $\beta$ per remaining step. This also works if the
remaining queue is empty, since a leaf below the required size is
discarded. Multiplying gives (3). It would be incorrect to assume
the single-row inequality at $L$ on the two exceptional states.

### Finite computation

[The verifier](scripts/wilson_spinfoam_pairs.py) enumerates slot words
directly, computes (2) using Arb, and supplies the caps and extra powers
in (3) to the unchanged [Route C integer engine](mass_gap_swarm_20261221/route_c_crossover/dag_qkraft_int128.c).
The coefficient routines include the $k\ge26$ tails. For example
for Wilson, termwise comparison of the positive Bessel series gives
$I_{n+1}(b)/I_n(b)\le b/(2(n+1))$ and bounds the same-parity tails
by geometric sums. Each input ceiling at scale $2^{50}$ is checked
against the ball before use. All powers and endpoint parameters are
formed from integers. None of the displayed rounded decimals feeds
the test.

| $b$ | $a$ | $z$ | $L$ | $\lambda$ | $D$ upper | $AA$ | $AB$ | $BB$ | $J_A$ | $J_B$ |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| HK .665 | 1.242 | 1.255 | 1.028 | 1.027 | .984917 | .941393 | .883771 | .906151 | .992758 | .996107 |
| W .380 | 1.266 | 1.256 | 1.023 | 1.022 | .997153 | .942657 | .887970 | .924534 | .973094 | .988050 |

The engine expands depth at most 13, retaining at most 160000 states
for further expansion per layer. The charge for every prefix not
expanded is its accumulated weight times (3). The cube charge is
included explicitly even if a compatible prefix was pruned. Costs
are nonnegative so this potential overcount is safe. Sorting or
dropping a state **without** the charge would not be safe.

Each expanded rooted prefix lives in a local coordinate chart. The
first star extends at most one on either side of the root, and each
new star can enlarge the coordinate interval by at most one at
each end. Through depth 13 the explored region is injective on periods
at least 30, including the local incidences needed to read out (3).
An equivalent bound uses the box of finalized links, whose span starts
at one and rises by at most one per added link, with the remaining
decided faces at distance at most one. The canonicalization by signed
axis permutations and translations can thus be used even on a
**rectangular** torus. It prescribes the same local decisions in
the different charts, and charges each unexpanded copy the same local
upper bound. The true global completion sums need not be invariant
under permuting unequal periods. Integer multiplication rounds up,
merged prefix weights add, and the code checks equality of the
integer (3) on a merge. No actual noncube leaf occurs by depth 13.

| Endpoint | $N_F$ | $F(\lambda)\le N_F/2^{50}\le$ | $\lambda-1$ | $8\log(\lambda/(1+N_F/2^{50}))\ge$ |
|---|---:|---:|---:|---:|
| HK .665 | 24318115722922 | .021598825593 | .027 | .042184438297 |
| W .380 | 19153479705944 | .017011707337 | .022 | .039142905137 |

The [cluster and spectral argument](WILSON_WAVE26C_AUDIT.md#4-absolute-clusters-with-one-specified-link)
now applies. To reproduce, from the repository root with python-flint
and a C11 compiler run

~~~sh
python3 -B scripts/wilson_spinfoam_pairs.py --local
python3 -B scripts/wilson_spinfoam_pairs.py
~~~

The [saved output](data/wilson_spinfoam_pairs.json) includes input hashes
and the split into pruned and live contributions. The second command
recompiles in a temporary directory. These are computer-assisted
inequalities, not a formalization of the spin-foam or spectral proof.
