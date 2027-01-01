# Many products of bounded differences on a Wilson time circle

27 December 2026 (New York) · Proof for review · [Single readings](WILSON_DIFFERENCE_FRAME.md) · [Use for counting singular values](WILSON_CUT_MULTIPLICITY.md)

## 1. Statement

Take a Wilson time circle of even integral physical length $P=2M$, $D$ ticks per physical unit, in the ordinary periodic law. The spatial torus can be arbitrary. Let $Q$ be the ordinary positive transfer divided by its Perron root, $T=PD$ and $z(u)=\operatorname{Tr}Q^u$ in ticks. Only the following fixed-volume assumption is used:
$$
              \limsup_{D\to\infty} z(T/2)<\infty                     \tag{1}
$$
for each sufficiently large fixed $P$. For the actual four-cubes this follows from the first input in [the cut law argument](WILSON_MUTUAL_CUT_LAWS.md#1-statement). No bound on the growth of the right side with $P$ is required. The purpose of (1) here is just to handle rounding of widths by one tick.

Write $\tau$ for translation by **two physical units** in time. Let $F$ be a real reading of modulus at most one supported on a time interval of width $W$ in physical units. It may use all spatial links in the interval and depend on $P,D$. Fix $k\ge1$ and an integer $q>2k$. Write
$$
            g_j=\tau^j(1-\tau)^q F,\qquad j\in\mathbb Z/M .
$$
Take ordered $k$-tuples $I$ whose entries are pairwise at circular distance at least $\sqrt M$ in this last group, and set $G_I=\prod_{i\in I}g_i$. If $K$ is their full Gram matrix in the ordinary $L^2$ probability space, then
$$
             \limsup_{P\to\infty}\limsup_{D\to\infty}
                           \|K\|_{\rm op}\le C_{k,q,W}<\infty .      \tag{2}
$$
For example, applying any orthogonal projection of rank $a$ to **all** these products gives a sum of squared lengths at most $a\|K\|_{\rm op}$. The size of the index set is asymptotic to $M^k$. No factorization of correlations of separated time intervals is assumed.

## 2. Varying one of several insertions

The auxiliary estimate is uniform in the positions and the readings. Suppose at most $2k$ readings, of modulus at most one, each lie in a time interval of width at most $W_0$ for a fixed $W_0\ge1$. Assume the intervals form two lists with distances within either list going to infinity as $P$ increases. Suppose one distinguished reading can be moved forward and backward by $h$ physical units with a fixed amount of room to spare from all the other intervals. We will use this with at least $100(W_0+1)$ spare on each side. In the expectation replace its translation by a complex displacement $u$, $|\Re u|\le h$, by varying the two adjacent free powers by $\pm Du$. Then
$$
                     \sup_{|\Re u|\le h}|f(u)|\le 1+o_{D;P}(1),      \tag{3}
$$
where $f$ is the resulting normalized trace. The bound is independent of $h$ and of all the insertion locations allowed here. The error tends to zero at fixed sufficiently large $P$. We give details since taking absolute values of a many-state spectral expansion need not give such a bound.

Group any two within $10(W_0+1)$ of one another into one insertion, using their product. For large $P$ a cluster has at most two members, and different clusters have free gaps of at least $10(W_0+1)$ before any padding. Work on a lift of their circular order. Each cluster of interval length $l$ can be realized by an insertion kernel of integer length $l'$ ticks (allow extra ticks at the endpoints) dominated in modulus by $Q^{l'}$. This follows by integrating the internal links against the positive weight. One can use the unprojected spatial link Hilbert space with the physical gauge averaging in unmarked steps. It also follows by conditioning on the two bounding spatial cuts. This domination uses probability normalization for the entire trace and the same Perron factors for marked and unmarked steps.

For precision in the padding, for each cluster choose an even integer $p\ge2$ so
$$
           l'/D\le P/p\le l'/D+1 .
$$
For fixed $k,W_0$ and sufficiently large $P$ this is possible by rounding $T/l'$ down to an even integer, using $l'/D$ bounded and padding any zero lengths first. Extend by ordinary unmarked steps to $b=\lfloor T/p\rfloor$ ticks. The Schatten $p$ norm of the resulting operator $A$ satisfies
$$
              \|A\|_p^p=\operatorname{Tr}(A^* A)^{p/2}
                             \le z(pb).
$$
The inequality is entrywise domination in the cycle integral. Since $T-p<pb\le T$, log convexity and (1) give $z(pb)\le z(T)(1+o_{D;P}(1))$. One can take the ratio at most $\max(1,z(T/2))^{2p/T}$ because $z(T)\ge1$.

For all remaining free powers with real parts $a$ in ticks we have $\|Q^{a+iv}\|_{T/a}=z(T)^{a/T}$, omitting the zero spectrum. All $a$ are strictly positive and the trace is holomorphic in the open strip, by spectral calculus on the positive free lengths. The reciprocal exponents of the insertions and the free powers sum to
$$
                 1+\sum_{\rm clusters}(1/p-b/T)\ge1 .
$$
Increase exponents to make the sum exactly one, which only decreases norms. Apply Schatten Hölder and divide by $z(T)$. The extra power of $z(T)$ is at most $2k/T$, giving (3). Changes of real position used below are integral numbers of ticks, where this formula agrees exactly with the desired expectation.

## 3. Counting partners

Fix a row $I$ and an allowed column $J$. Set
$$
                  d=\max_{i\in I}\min_{j\in J}|i-j|_{\rm circ},
              \qquad l=\min(d,\sqrt M).
$$
Choose a maximizing $i$. If $l$ exceeds a fixed constant depending on $W,q$, the factor $g_i$ is separated from all other factors. Keep all their differences in the other readings, normalizing each by $2^q$. Use (3) with $W_0\ge W+2q+2$ and $h=l$ for the underlying $F$ at $i$. Indeed the anchor spacing in physical units is at least $2l$ and moving by $l$ leaves the required spare room. By Cauchy's derivative estimate on disks of radius $l/2$ at $0\le u\le2q$, and the iterated fundamental theorem of calculus for the step-two difference,
$$
  |\langle G_I,G_J\rangle|
     \le 2^{q(2k-1)}\,2^q q!(2/l)^q\,(1+o_{D;P}(1)).
$$
At smaller $l$ use $2^{2kq}$. Thus after the fixed-$P$ upper limit the entries are bounded by $C(1+l)^{-q}$.

If $d<\sqrt M/3$, the $k$ disjoint neighborhoods of radius $d$ about $I$ must each contain a separate entry of $J$. The number of choices for $d\le r$ in this range is at most $k!(2r+1)^k$. Sum the entry bound over dyadic ranges to get a bounded contribution. For $d\ge\sqrt M/3$ use at most $M^k$ columns, costing $O(M^{k-q/2})$. The absolute row sums bound the operator norm. This proves (2).

Only the fixed-width, fixed-order version is asserted. In particular $k$ is chosen before the limits. The same argument with any fixed even shift works when its translates are cyclically spaced at that interval, with the constants adjusted.

