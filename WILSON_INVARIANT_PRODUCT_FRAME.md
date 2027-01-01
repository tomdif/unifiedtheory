# Products of local differences after averaging over translations

30 December 2026 (New York) · Analytic proof for review · [Progress](WILSON_MASS_GAP_PROGRESS.md) · [One-axis products](WILSON_TIME_PRODUCTS.md) · [Single-reading frame](WILSON_DIFFERENCE_FRAME.md) · [Use for slow modes](WILSON_INVARIANT_SLOW_COUNT.md)

## 1. Three estimates needed for counting

Use ordinary periodic four-dimensional $SU(2)$ Wilson cubes of integral physical side $P$ and mesh $1/d$. Assume $P$ even. For the positive Wilson transfer $Q$ in Perron units, $T=Pd$ and $z(u)=\operatorname{Tr}Q^u$, use
$$
                 \log z(T/2)=o_P(d)                               \tag{1}
$$
at each sufficiently large fixed $P$. The [fixed-volume trace bound](WILSON_TIME_PRODUCTS.md#1-statement) is more than is needed. Section 2 gives a divisibility alternative. No uniform growth restriction in $P$ is imposed. Mesh upper limits precede large volume.

Take the grid of unit translations $\Gamma=(\mathbb Z/P)^4$, $V=|\Gamma|=P^4$. The same proof allows spacing two on all axes, with $V=(P/2)^4$, writing grid coordinates in those units. Choose an even $k\ge4$ and an integer $q>8k$. For real $|F|\le1$ supported in a fixed physical box let
$$
       G=\prod_{\mu=0}^3 \left(\frac{1-\tau_\mu}{2}\right)^q F ,
     \qquad G_I=\prod_{i=1}^k\tau_{x_i}G,\qquad I=(x_1,\ldots,x_k)\in\Gamma^k .
$$
Here $\tau_\mu$ is a translation by one grid spacing on axis $\mu$. A tuple is good if on **each** coordinate circle the $k$ projected centers have pairwise distances at least $\sqrt P$ in grid units. Otherwise it is bad. Let $\Pi_0$ average over $\Gamma$ and let $\Pi$ average over any finite group of measure-preserving transformations including $\Gamma$. Write $Z_I=\sqrt V\,\Pi G_I$.

The bounds below hold with constants depending only on the fixed support bound, $k,q$ and spacing, uniformly through the indicated limits. The first is an operator norm bound on the unprojected Gram matrix for good tuples. The second controls the cost of removing bad tuples **after** amplification by $\sqrt V$. The third permits bounded truncations.
$$
 \boxed{\begin{split}
  \big\|(\langle G_I,G_J\rangle)_{I,J\ {\rm good}}\big\|_{\rm op}&\le C,\\
  V^{-k}\sum_{I\ {\rm bad}}\|Z_I\|^2&\le C P^{-1/2},\\
                     \sup_{I\ {\rm good}}\mathbb E|Z_I|^4&\le C .
 \end{split}}                                                       \tag{2}
$$
Precisely, take a mesh upper limit at each sufficiently large fixed $P$ on each left side, also allowing the readings to depend on the cutoffs. The last two estimates also give $V^{-k}\sum_I\|Z_I\|^2\le C'$.

## 2. A single isolated coordinate

For a product of at most $4k$ translated copies of $G$, suppose one occurrence has its center at circle distance at least $l$ from every other occurrence **in one coordinate**. We use
$$
        \left|\mathbb E\prod_j \tau_{x_j}G\right|\le C(1+l)^{-q}    \tag{3}
$$
in mesh upper limit. Repeated occurrences count separately. The proof can treat the distinguished coordinate as time by hypercubic symmetry. The other marks may form arbitrary clusters.

Here are details extending the [one-variable displacement argument](WILSON_TIME_PRODUCTS.md#2-varying-one-of-several-insertions). Keep the other three differences on the distinguished insertion, but leave its time difference to be taken at the end. All insertions have modulus at most one and lie in intervals of some fixed width $W$ after padding by free ticks. Merge intervals with gaps below $10(W+1)$ physical units until there is none. Each resulting cluster has bounded width depending only on $k,W$. A cluster is represented by a kernel dominated pointwise in modulus by $Q^b$ for its length $b$ ticks, by integrating the bounded insertion in the positive Wilson path integral. The distinguished insertion stays separate at large $l$. Moving it by up to $l/2$ physical units in either direction then leaves room for the following padding. For bounded $l$ enlarge the constant in (3).

For each cluster of length $b$ choose an even integer $p$ with $b/d\le P/p\le b/d+1$. Such an integer exists for sufficiently large $P$ by rounding down $Pd/b$ to an even integer. Extend the cluster by ordinary steps to $b'=\lfloor T/p\rfloor$ ticks. Its Schatten $p$ norm is at most $z(pb')^{1/p}$ by expanding the trace of the integer power of the product with its adjoint and using kernel domination. Since $T-p<pb'\le T$, log convexity gives $z(pb')\le z(T) z(T/2)^{2p/T}$, using $z(T)\ge1$. Each free factor with real length $a>0$ ticks and imaginary displacement has Schatten $T/a$ norm $z(T)^{a/T}$. The reciprocal exponents sum to $1+\sum(1/p-b'/T)\ge1$, at most $1+4k/T$. Increase exponents to make the sum one, decreasing the norms. Trace Hölder and division by $z(T)$ give a bound $1+o_{d;P}(1)$ by (1).

This proves a uniform bound in the complex strip $|\Re u|\le l/2$ for the displaced trace, with the adjacent free exponents varied by $\pm du$. Use the spectral powers on positive eigenvalues, zero on the kernel, holomorphic where all free real parts are positive. At integral tick translations the expression is the required correlation. Apply the Cauchy derivative bound on disks of radius $l/4$ at all displacements between zero and $q$ grid steps, enlarging the threshold for $l$ if needed. Integrate over the $q$ steps of the difference to get (3).

**Divisibility alternative.** If $d$ is eventually divisible by each fixed power of two at every fixed period, use exact padding instead of (1). Begin with disjoint intervals of positive widths after merging overlaps. While a gap is less than four times the larger of its neighboring widths, merge those two intervals. With fewer than $4k$ merges all resulting widths remain bounded by a constant depending only on $k,W$, even if this constant is large. The isolated interval is untouched for $l$ sufficiently large and the two adjacent gaps remain ample under its displacement. Now choose $p$ a power of two with $b/d\le P/p<2b/d$. At fixed $P$ these $p$ are bounded by padding the starting widths to at least one physical unit. Then $T/p$ is integral eventually. All padded lengths are exact, all trace factors cancel without any use of (1), and the argument gives (3).

## 3. Unprojected Gram matrix

Fix good $I$. For good $J=(y_b)$ put $D=\max_{a,\mu}\min_b |x_{a,\mu}-y_{b,\mu}|$ in circular grid distance. The maximizing occurrence is isolated by at least $\min(D,\sqrt P)$ in its chosen axis. For $D\le l<\sqrt P/3$, every axis must have a different partner in $J$ for each entry of $I$ on that axis. There are at most $(k!)^4(2l+1)^{4k}$ choices of $J$, allowing different matchings on the four axes. Sum (3) in dyadic ranges of $D$. For $D\ge\sqrt P/3$ the crude count $V^k$ costs $O(P^{4k-q/2})$. The absolute row sums are bounded because $q>8k$. Symmetry gives the first bound in (2).

## 4. The exceptional tuples

The estimate $\#\{I\ {\rm bad}\}=O(V^k P^{-1/2})$ alone loses a factor $V$ after the normalization. Instead use $\Pi=\Pi\Pi_0$ to bound the left side by
$$
           V^{-k}\sum_{I\ {\rm bad}}\sum_{h\in\Gamma}
                          |\mathbb E G_I\,\tau_h G_I| .             \tag{4}
$$
For the combined list of $2k$ occurrences let $D$ be the maximum over occurrences and axes of the distance to the nearest **other occurrence** in that coordinate. By (3) each summand is bounded by $C(1+D)^{-q}$. Count configurations with $D\le l$, $1\le l\le P$.

If every $|h_\mu|\le l$, the number of choices is at most $C(1+l)^4 V^k P^{-1/2}$ by the elementary count of bad tuples. Otherwise consider an axis with $|h_\mu|>l$. In this axis put an edge between two different indices of the original tuple when some occurrences from their two copies are within $l$. Every vertex has a neighbor, since the other copy of its own index is more than $l$ away. There are at most $k/2$ connected components. For fixed $h_\mu$, choose a spanning forest, one root position per component, and then each child within $l$ of the parent shifted by one of $0,\pm h_\mu$. There are only constantly many forests at fixed $k$. Including $h_\mu$ there are at most
$$
                  C P^{1+k/2}(1+l)^k
$$
choices on this axis. This saves at least one power of $P$ compared to $P^k$ since $k\ge4$. Other axes cost at most $C P^k(1+l)^k$ apiece by the same count or the small-shift count. Thus the second case has at most $C V^k P^{-1}(1+l)^{4k}$ choices. Summing dyadically in (4) proves the second bound of (2). This is where the restriction $k\ge4$ enters.

## 5. Fourth moments of the normalized averages

Conditional Jensen reduces to $\Pi_0$. For good $I$ expand the fourth moment, bounded above by
$$
      V^{-2}\sum_{h_1,\ldots,h_4\in\Gamma}
                      \left|\mathbb E\prod_{b=1}^4\tau_{h_b}G_I\right|.
$$
Again take $D$ to be the maximum nearest-other distance over all occurrences and axes. If $D\le l<\sqrt P/2$, each occurrence must have a partner in another translate on each axis. For that axis connect two of the four translation labels when any occurrences from them are within $l$. There are at most two components. Once a root per component is chosen, each child has at most $k^2(2l+1)$ positions from the possible coordinate offsets inside $I$. The count is bounded by $C P^2(1+l)^3$ per axis, hence $C V^2(1+l)^{12}$ in all. For $D\ge\sqrt P/2$ the crude contribution after normalization is $O(P^{8-q/2})$. Summing (3) proves the last claim.

In particular for any projection $A$ of rank $m$, including one depending on the cutoff,
$$
          V^{-k}\sum_{I\ {\rm good}}\|A Z_I\|^2
                       \le C m/V^{k-1}.                             \tag{5}
$$
Indeed the good synthesis map has squared norm bounded by the first line of (2) before $\Pi$ and the factor $\sqrt V$. Apply the adjoint of the normalized synthesis to an orthonormal basis of the range of $A$. Equations (2) and (5) are independent of any stochastic dynamics.
