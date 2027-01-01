# Removing high total plaquette prices from an entire Wilson time slab

[Four cut tests](WILSON_BUFFER_GAP.md) · [Simultaneous defect estimate](WILSON_RG_EXIT_AUDIT.md) · [Three periods](WILSON_PRESSURE_EXIT.md) · [Arithmetic](scripts/wilson_slab_truncation.py) · [Record](data/wilson_slab_truncation.json)

## 1. A bound on the part of the transfer that can carry a low-energy signal

Write $d_p=1-\operatorname{Re}U_p$ for plaquette price with the quaternion real part, and $b$ for the isotropic Wilson coefficient. Two plaquettes are neighbors if they share a link. Work with probability Haar, all sectors, and the positive symmetric transfer $P$ in units of its Perron eigenvalue. On a spatial cube of even side $n$, take a slab of $s$ ticks. Include **every temporal plaquette in the slab and every spatial plaquette strictly between the end cuts**. Boundary spatial actions still enter the transfer as usual, with half weight at each end.

For $H,C>0$, restrict the $s$-step path integral to histories satisfying
$$
             \sum_{p\in F}d_p\le H+\frac Cb |F|
         \quad\text{for every connected nonempty set }F
                 \text{ of included plaquettes}.                       \tag{1}
$$
Denote its operator by $G_s$ with the **same normalization** as $P^s$. It is symmetric, with nonnegative kernel. We need no positive-semidefinite assumption on $G_s$.

For an explicit physical application let $D$ be ticks per physical unit, $n\asymp D$, $s=O(D)$, $\log b=o(n)$, and assume
$$
                 \liminf\frac b{\log D}\ge \xi=\frac{11}{3\pi^2}.
$$
This is a lower slope assumption on the actual coefficients. For each of these choices the estimate is uniform in unit input and output states as $D$ grows.

| $H$ | $C$ | $\|P^s-G_s\|$ for sufficiently large $D$ |
|---:|---:|---:|
| 11 | 9 | $\le D^{-0.022}$ |
| 10.78 | 11 | $\le D^{-0.00097}$ |

The exponents are conservative and the onset can be extremely late. The statement controls a full time interval including plaquettes of every orientation. Prices inside $F$ can be uneven. For example in the second row a connected set of 345 included plaquettes all with $d_p\ge1/32$ eventually violates (1), since $345/32>10.78$. Removing such sets alone is a weaker restriction. Smaller defects with high combined price also enter (1).

For any unit state with spectral support in $-D\log P\le E$, the unrestricted diagonal matrix element at time $s$ is at least $e^{-Es/D}$. The contribution from histories violating (1) is at most $e^{Es/D}\|P^s-G_s\|$ **relative to this lower bound**, even for states depending on the cutoff. Thus no bounded-energy state can rely on a nonvanishing contribution from those histories at fixed physical time. The argument does not control all remaining histories.

## 2. Counting simultaneously, without independence

Use the [marked-face inequality and its rectangular extension](WILSON_RG_EXIT_AUDIT.md#61-long-tori). Let $\ell\ge6$ be the largest even integer at most the shortest period of a four-torus with $V$ sites. Given $b\ge1$ and $0<\lambda<1$, put
$$
 A=\tfrac34\log\frac{6b}{\lambda b+1/4}
 -\tfrac12\log(1-1/(8b))+\frac{85}{\ell}
 \left[\tfrac32\log(6b)+\tfrac12\log(\pi/2)-\log(1-1/(8b))\right].
$$
Changing the couplings on any set $F$ to $\lambda b$ gives
$\log\mathbb E\exp((1-\lambda)b\sum_F d_p)\le |F|A$.
In particular for **any disjoint** nonempty sets $F_1,\ldots,F_j$, the probability all $j$ violate (1) is at most
$$
                 e^{-j(1-\lambda)bH}
                 \prod_{i=1}^j e^{[A-(1-\lambda)C]|F_i|}.        \tag{2}
$$
There is no independence or separation requirement beyond having distinct faces in the sum.

Each face has at most 20 neighbors, five other faces at each of its four links. Put
$$
     y=\frac1{18}(18/19)^{19},\qquad A-(1-\lambda)C\le\log y .    \tag{3}
$$
The sum of $y^{|F|}$ over connected face sets containing a specified root is at most $19/324$. Indeed choose a rooted spanning tree of each set using a fixed order and lift it to the tree of nonbacktracking walks. Its image determines the set. The available branch series is bounded by iterating $B\mapsto y(1+B)^{19}$ from zero. It stays at most $1/18$, and $y(1+1/18)^{20}=19/324$ for the root.

Consequently the probability of **any** violation on an ordinary torus is at most
$$
               \Delta_V=6V(19/324)e^{-(1-\lambda)bH}.             \tag{4}
$$
More generally if $j$ disjoint collections each contain at most $M$ faces and we require a violation within each collection, the bound is $[M(19/324)e^{-(1-\lambda)bH}]^j$. Sum (2) over one witness and one root in each collection and use (3) separately in the resulting product of sums.

## 3. From repeated slab events to operator norm

Let $B_s=P^s-G_s$. It is self-adjoint by time reversal since the included face set is symmetric under that reflection. Its kernel is bounded by the unrestricted kernel, hence it is Hilbert–Schmidt. Glue $2j$ copies in a ring of period $2js\ge n$. All $2j$ sets of included plaquettes are disjoint. Spatial plaquettes on their common walls were deliberately left out. Each collection has at most $6n^3s$ members. Ordinary cyclic integration gives
$$
 \|B_s\|^{2j}
 \le \operatorname{Tr} B_s^{2j}
 =\operatorname{Tr} P^{2js}\,
          \mathbb P(\text{every slab contains a violation})
 \le\operatorname{Tr} P^{2js}
    [6n^3s(19/324)e^{-(1-\lambda)bH}]^{2j}.
$$
Here $\ell=n$ is fixed in (3). The normalized trace tends to one at fixed spatial volume. Taking the root and sending $j$ to infinity gives the finite bound
$$
                 \boxed{\|P^s-G_s\|
                 \le 6n^3s(19/324)e^{-(1-\lambda)bH}.}            \tag{5}
$$
The same estimate holds if only some of the violations are removed, even asymmetrically. The absolute kernel error is then dominated by $B_s$, so apply its norm to the absolute values of the two test functions.

For the two rows use $\lambda=1/64,1/1024$, respectively. Since $A\le(3/4)\log(6/\lambda)+o(1)$, condition (3) holds eventually. The [interval checks](data/wilson_slab_truncation.json) give margins above $0.47$ in (3) in the limit, and lower bounds $0.022767619,0.000977628$ on $(1-\lambda)H\xi-4$. This proves §1. The strict gap in those exponents permits the lower limit in the slope. At a different lower slope use (3) and $(1-\lambda)H\xi>4$ directly.

On a rectangular torus of fixed physical sides, (4) also bounds errors in bounded correlations and log partitions. For the latter the bound is $-\log(1-\Delta_V)$ once $\Delta_V<1$. Thus at each fixed shape the [three-clock log ratio](WILSON_PRESSURE_EXIT.md) can be evaluated with (1) imposed on the full torus, with zero change in its mesh limit.

### 3.1 Two periodic integrals that bound the retained spectrum

The [sharp transfer of truncated purity](WILSON_PURITY_ANGLE.md) combines the relative bound below with the numerator comparison in Gemini's Wave 11 Theorem 11B to reach a criterion for larger boxes.

Let $\epsilon$ be the right side of (5). The calculation before (5) also gives a relative error in every even Schatten norm,
$$
       \|P^s-G_s\|_{2j}\le\epsilon\|P^s\|_{2j}.
$$
For a specific $j$ use (3) with $\ell=\min(n,2js)\ge6$. In particular the relative Hilbert–Schmidt error tends to zero at the same rates when $s\asymp D$.

For $m=2,4$ let $Z_m^G$ be the ordinary Wilson integral at period $ms$ with (1) imposed **separately inside each of the $m$ slabs**, using exactly the boundary convention of §1. The following [purity](WILSON_PURITY_RESPONSE.md) requires no vacuum normalization,
$$
        p=\frac{Z_4^G}{(Z_2^G)^2}
         =\frac{\operatorname{Tr} G_s^4}{(\operatorname{Tr}G_s^2)^2}.
$$
Let $q$ be the second eigenvalue of $P$, counted with multiplicity. For every $0<r<1$,
$$
       \boxed{\quad p\ge\frac{1+r^4}{(1+r^2)^2}
                  \quad\Longrightarrow\quad q^s\le r+\epsilon .\quad}   \tag{6}
$$
In particular $p\ge17/25$ and $\epsilon<1/2$ give a lattice gap at least $s^{-1}\log(1/(1/2+\epsilon))$.

To prove (6), list the squared singular values $a_1\ge a_2\ge\cdots$ of $G_s$, padding with zeros. Their sum is finite and positive. The purity is $\sum a_i^2/(\sum a_i)^2$, since $G_s$ is self-adjoint. Adding smaller terms after the first two cannot increase this ratio. Indeed, if the current sum and sum of squares are $A,B$, a new term $x$ satisfies $xA\le B$, giving $(B+x^2)/(A+x)^2\le B/A^2$. Thus
$$
       p\le \frac{1+z^2}{(1+z)^2},\qquad z=a_2/a_1.
$$
The right side is decreasing on $[0,1]$. The hypothesis implies $z\le r^2$. Kernel domination gives $\sqrt{a_1}\le\|P^s\|=1$. On the orthogonal complement of the first right singular vector we therefore have $\|P^s f\|\le(\sqrt{a_2}+\epsilon)\|f\|$. Min–max proves (6).

This test can use longer physical times in larger boxes. For example, let $L>1$ be the physical side in fixed units and $s/D\to c\log L$ for a fixed $c>0$ at each fixed $L$. If $\liminf_{D\to\infty}p\ge(1+L^{-4h})/(1+L^{-2h})^2$ for some $h>0$ at every sufficiently large $L$, then $\liminf_{D\to\infty}(-D\log q)\ge h/c$ on those boxes. Apply (6) with $r$ slightly above $L^{-h}$ and then decrease it to $L^{-h}$. This is a sufficient estimate for the finite-volume levels with the mesh limit taken first. Establishing that purity bound and passing to a nontrivial continuum field remain open.

## 4. Combining this with the four open-box tests

There is freedom to change the Wilson law when testing for a physical gap. Let $R_D\ge1$ be an integer with $R_D=o(D)$. Multiply the Wilson density on a periodic reference by **any product of strictly positive local factors at most one** satisfying both of the following.

* Every factor is one on histories satisfying (1) everywhere.
* Every factor uses only links whose base vertices have coordinate spans at most $R_D$ in a local lift. Assign every positive link to its initial vertex.

For example, penalize each violating connected face set of diameter at most $R_D-2$ by a factor as small as desired. The full product may be arbitrarily small, with a positive lower bound allowed to depend on the finite lattice. The number of factors is finite at fixed lattice. We can also use a positive factor based on the entire local array of violations in a box. We do not require that the modified measure have a positive time transfer.

Indeed the product $W\in[0,1]$ is one outside an event of probability at most (4). The rejection sampler accepting with probability $W$ shows that the total variation change is at most $\Delta_V$. Thus for a pair of real readings of absolute value at most one the covariance changes by at most $6\Delta_V$. This tends to zero at each fixed physical volume. It is important to pass to the mesh limit before sending the physical volume to infinity.

Here are the precise shapes needed for the [block calculation](WILSON_BUFFER_GAP.md). Use cell lengths in $[d,2d]$ with $d\asymp D$ and $d>4R_D+4$. For a cell rectangle $\prod [l_i,r_i)$ take as free all links based in $\prod[l_i+R_D,r_i-R_D)$. At any one split the union of the two consecutive two-cell free sets is the three-cell free set. The $k$ such sets cover their $(k+1)$-cell parent. Sets separated by two starting cells in at least one axis have no common action term since their closest base coordinates differ by at least $2R_D+1$. The outside dependence of each update stays in its untrimmed rectangle. This also holds for the original plaquettes with range one.

On each of the four types of open three-cell rectangles of that argument, use as $X,Y$ the two exclusive ends of the adjacent free sets. Equivalently retain the $R_D$ innermost layers of each exclusive end. These are separators because a factor spans at most $R_D$ and the overlap has length at least $d-2R_D$. Test their maximal correlation at each exterior for the **modified** law. The same angle, overlap and ordered-sweep proof gives its covariance bound (5) in the [buffer argument](WILSON_BUFFER_GAP.md#4-transfer-and-physical-rate), using base times and the maximum cell length. One tick of extra support at either end for a change from midpoint to base times has zero physical cost. Only the covariance conclusion is used here.

Transfer that bound back to the original bounded readings with the $6\Delta_V$ error. For a fixed approximation and fixed volume let the cutoff grow first. Reflection positivity and the field passage then use the original Wilson law. In particular the physical rate $0.006/U$ follows if the $k=64$ tests pass with maximum cell width at most $UD$. This gives a concrete use for the probability estimate even if rare exteriors make a direct local test difficult.

**The remaining step** is to bound these correlations for some such choice of action, or to control the retained transfer or the pressure differences directly. The price bound alone permits long, smooth collective modes. A dominant eigenvalue near one for $G_s$ follows already from (5). A uniform upper bound strictly below one on its second singular value has not been proved.

Run `python3 -B scripts/wilson_slab_truncation.py` to reproduce the arithmetic, finite incidence checks and 18,563 tests of (6) on sample spectra. These samples check the algebra and contain no Wilson spectrum data. The [Lean audit](scripts/CheckWilsonSlabTruncation.lean) checks [the tree recurrence, the even-power implication given the moment bound and comparisons for unit states](UnifiedTheory/Audit/WilsonSlabTruncation.lean). The marked-face, transfer-integral and field identifications are analytic arguments for review.
