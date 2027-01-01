# Simultaneous plaquette estimates in all orientations

26 December 2026 · Proof for review · [Route A's proposed threshold](mass_gap_swarm_20261221/route_a_pressure/MECHANISM_HUNT1AG_PEIERLS_CRUSH_AND_CORE_ANALYSIS.md) · [Earlier single-face reflection](WILSON_STRONG_EXTENSION.md#1-a-lower-bound-from-a-spatial-reflection)

## 1. Result

Use the ordinary periodic Wilson measure with probability Haar on $SU(2)$, $\tau=\operatorname{Tr}/2$, $w_b(U)=\exp(b\tau(U))$, $b>0$. A face means one elementary plaquette, counted once. The following bound holds on **every rectangular torus** of integer side lengths at least three, in any dimension at least two. Let $D$ be any set of distinct faces, including contacts along edges, and write $\theta_p=\arccos\tau(U_p)$. Then
$$
 \boxed{\displaystyle
     \Pr_b\{\theta_p\ge\pi/2\text{ for all }p\in D\}
                   \le \left(\frac b{\sinh b}\right)^{|D|}.}           \tag{1}
$$
A simpler estimate has $1/Z_1(b)$ in place of $b/\sinh b$, where $Z_1(b)=2I_1(b)/b$. The latter comes from deleting the indicated faces. We will also give estimates at other angles. All bounds apply to any periodic infinite-volume limit. The result is about specified events. No stochastic domination conditional on the other faces is asserted.

In four dimensions (1) excludes infinite edge-connected components of such faces for **every $b\ge5.014$**. It also gives exponential decay in the number of faces of rooted edge-connected animals summed with their joint probabilities at $b\ge6.2$. These numbers can be improved. None of these statements entails a gauge-invariant mass gap. The same operator argument applies to compact abelian groups with positive Wilson multipliers.

There is a logical issue in using the one-face value $19q<1$ in MH1AG-1A of the first link to assert non-percolation. A path can use all six orientations. The explicit estimate in MH1AG-1B gives $q^{\lceil n/6\rceil}$ on such paths. With the stated $q=0.051243$ at $b=8$ that exponent would give a base $19q^{1/6}>1$ in a non-backtracking union bound. Even the smaller branching factor 15 below does not suffice with that cost. A simultaneous estimate is needed. We bypass both of those estimates, including the pressure approximations.

## 2. Removing faces through one family of cuts

Here is a more general statement. Replace the weight at each face $p\in D$ by a continuous nonnegative central inversion-invariant function $v_p$. Define the scalar convolution multipliers of a central function $v$ by
$$
       a_n(v)=\frac1{n+1}\int v(g)\chi_n(g)\,dg,\qquad
       R_p=\sup_{n\ge0}\frac{|a_n(v_p)|}{a_n(w_b)}                 \tag{2}
$$
where $\chi_n$ is the character of dimension $n+1$. Assume $R_p<\infty$. The denominators are $2I_{n+1}(b)/b>0$ by the sine character formula. With all unmarked faces unchanged, the ratio of partition functions satisfies
$$
                     Z(v_D)/Z(w_b)\ \le\ \prod_{p\in D}R_p .         \tag{3}
$$
Only nonnegativity **as a function** is required at the marked faces. Negative Fourier coefficients are allowed. In particular (3) can be used when $v_p$ majorizes $w_b$ times a nonnegative local event or test. Distinct tests are allowed, even on parallel adjacent faces.

Choose a coordinate as time, of period $N$. On the Hilbert space of all spatial links of a slice with product Haar, let $K$ be the tensor product of the spatial-link convolutions with $w_b$, composed with the orthogonal projection onto site gauge invariants. This is the transfer without the spatial multiplication. Integrating the time links of a strip indeed gives that projection, since at each spatial site the time link gauges one end of the strip. Every central link convolution commutes with left and right translations separately. The tensor product therefore commutes with the projection. $K$ is positive and trace class by the positive summable character expansion. All operators here are at finite volume.

On the strip from $j$ to $j+1$ let $D_j^\times$ denote the marks containing time and let $D_j^\parallel$ be the marks wholly within slice $j$. Replacing the appropriate link convolutions gives exactly
$$
          K_j=K^{1/2} A_j K^{1/2},\qquad
            \|A_j\|\le\prod_{p\in D_j^\times}R_p.                    \tag{4}
$$
In the link Fourier basis take the tensor product of the diagonal ratios from (2), with identity at unmarked links. This definition is bounded and commutes with gauge averaging. It works on the full space including the kernel of the projection. There is no loss at any shared site.

Let $M_j$ be multiplication by the product of the spatial weights in slice $j$, with that slice's replacements. Put $B_j=K^{1/2}M_j K^{1/2}$. This is positive trace class. By trace cyclicity and Schatten Hölder, assigning exponent $N$ to each $B_j$ and infinity to each $A_j$,
$$
  Z(v_D)=\operatorname{Tr}\prod_{j=0}^{N-1} B_j A_j
        \le \left(\prod_{p\in D^\times}R_p\right)
                  \prod_{j=0}^{N-1}(\operatorname{Tr}B_j^N)^{1/N}.  \tag{5}
$$
The last trace is the original torus with all time-containing faces ordinary, and with only the spatial marks of slice $j$ copied at **each** time. Divide by the ordinary partition function, unchanged in every factor. Induct on the number of coordinate directions that occur among marks. In every copy the chosen direction has disappeared from the marked orientations. The induction bound in that copy is $\prod_{p\in D_j^\parallel}R_p^N$, exactly cancelling the root. The empty list has ratio one. This proves (3). It is unnecessary to delete one face at a time from a measure already missing other faces, which could destroy the reflection symmetry of a single-face proof.

The proof uses any compact group with central positive-type ordinary densities and scalar Fourier ratios, with conjugate characters in (2). Zero denominators are allowed if the corresponding replacement numerator vanishes, taking ratio zero there. It also permits a different ordinary density for each orientation, uniform under translations. A change to nonuniform ordinary couplings could invalidate the identification of the denominator in (5).

## 3. A positive majorant at a general angle

A constant replacement by $e^{b\cos\delta}$ gives the deletion cost $e^{b\cos\delta}/Z_1(b)$ for $\theta\ge\delta$. More generally let $\sigma_\phi$ be the uniform probability on the conjugacy class at angle $\phi$. The convolution $w_b*\sigma_\phi$ has multiplier ratios of magnitude at most one. In unit quaternion notation, with $x=\cos\theta$, it has value
$$
       e^{b x\cos\phi}\,\mathrm{shc}\big(b\sin\phi\sqrt{1-x^2}\big),
          \qquad \mathrm{shc}(t)=\sinh(t)/t,\quad \mathrm{shc}(0)=1 .
$$
Indeed the dot product with a uniform unit vector on the two-sphere is uniform on $[-1,1]$. The log ratio to $w_b$ is concave in $x$ on $[-1,1]$. By the Euler product for $\sinh$ it is the sum of a linear function and the concave functions
$\log(1+c_n(1-x^2))$, $c_n=(b\sin\phi/(n\pi))^2$, $n\ge1$.
Hence the minimum on $[-1,\cos\delta]$ is attained at an endpoint. For $\phi=\delta$ the endpoint $x=\cos\delta$ gives a ratio no larger than the one at $-1$, since $\mathrm{shc}(t)\le e^t$ for $t\ge0$. A sufficient factor per specified face is thus
$$
     q_b(\delta)=\min\left\{1,\ \frac{e^{b\cos\delta}}{Z_1(b)},\
          \frac{2b\sin^2\delta}{1-e^{-2b\sin^2\delta}}
                         e^{-b(1-\cos\delta)}\right\}.              \tag{6}
$$
Take the continuous extension at the endpoints. Multiplying the convolution by the last factor produces a nonnegative central majorant of $w_b{\bf1}_{\theta\ge\delta}$. It has ratio (2) equal to that factor because the trivial representation attains it. At $\delta=\pi/2$ this proves (1). For that case one can avoid the product formula altogether. With $x\le0$ use $\sqrt{1-x^2}\ge1+x$ and $0\le(\log\mathrm{shc})'\le1$ on the positive half-line.

Another consequence of (3) controls the sum of the local actions on a prescribed set. For $0\le s_p\le b$,
$$
   {\bf E}\exp\left(\sum_{p\in D}s_p(1-\tau_p)\right)
      \le\prod_{p\in D}\frac{e^{s_p} Z_1(b-s_p)}{Z_1(b)}.           \tag{7}
$$
Indeed $I_{n+1}(t)/I_1(t)$ is nondecreasing in $t>0$. To see this, telescope into consecutive ratios $I_{j+1}/I_j$, each the logarithmic derivative of $t^{-j} I_j(t)$, a positive constant times the Laplace transform of $(1-x^2)^{j-1/2}dx$ on $[-1,1]$. Thus (2) for $e^{s_p} w_{b-s_p}$ is attained at the trivial representation. This proves (7), including the deletion endpoint by continuity. In particular these exponential moments are bounded by the ones for corresponding independent one-face variables.

## 4. Paths and animals in four dimensions

Take the graph of plaquettes joined by a common lattice edge. Every vertex has degree at most 20. Each of the four edges is incident to five other plaquettes. An induced path with at least two vertices can continue in at most 15 ways. The edge shared with the previous plaquette cannot be used again, since that would revisit or be adjacent to that previous vertex. The analogous graph of plaquettes joined by a common lattice vertex has degree at most $4(24-1)-4\cdot5=72$, with at most $72-23=49$ continuations. Here the five neighbors through each edge were initially counted twice. These counts hold on the indicated tori, including side three, or on the infinite lattice.

If $\Delta$ is the degree bound and $k$ the continuation bound, the probability of an occupied path from a specified plaquette to graph distance at least $l\ge1$ is at most
$$
                           \Delta q^2(kq)^{l-1},                    \tag{8}
$$
where $q$ is any common factor as in (1) or (6). Indeed the shortest occupied path is induced, and we retain $l$ steps. Infinite components would give these paths for every $l$. Take the countable union over roots in the infinite lattice.

For the stronger sum over all connected sets of $m$ occupied plaquettes containing a given plaquette, a sufficient condition for exponential decay is
$$
             q\, k\big(k/(k-1)\big)^{k-1}<1.                       \tag{9}
$$
Explore the set breadth first, querying all neighbors in a fixed order when a plaquette is processed. For a nonroot plaquette reached through a given lattice edge or vertex, all neighbors through that same incident object have already been queried or discovered while processing its parent. There are at most $k$ new queries. Thus one can encode the animal by a binary string of length $\Delta+k(m-1)$ with $m-1$ ones, recording replies on unqueried neighbors and padding with zeros after termination. It decodes uniquely. Bound the binomial coefficient by evaluating $(1+z)^{\Delta+k(m-1)}z^{1-m}$ at $z=1/(k-1)$ and apply the joint estimate to each set.

For instance at $\delta=\pi/2$ the function $b/\sinh b$ decreases, and the following are sufficient lower endpoints, valid for all larger $b$ as well.
 
| Adjacency | $\Delta$ | $k$ | No percolation by (8) | Summable animals by (9) |
|---|---:|---:|---:|---:|
| edge | 20 | 15 | 5.014 | 6.2 |
| vertex | 72 | 49 | 6.5 | 7.61 |

All four checks follow already by replacing $\sinh b$ by its Taylor polynomial through degree 25 from below. At $b=8$ the simultaneous factor $8/\sinh(8)<0.005368$ also meets (9) for both adjacencies. Weak convergence to a periodic limit preserves the event bounds. At fixed $b$ the law of a specified link given the others has a bounded density relative to Haar, uniformly in volume, so the equality threshold has probability zero also in any limit. Alternatively apply open-set bounds with a slightly reduced angle.

The implications stop at the geometry of the indicated defects. Neither disappearance of those components nor summability of their probabilities estimates the correlations on their complement.


## 5. Checks and refinements

[The exact checker](scripts/wilson_mixed_face_products.py) verifies the four endpoints and the estimate at eight by rational arithmetic. It also tests the general product inequality on small nonabelian examples, using the group $S_3$ with ordinary weights $(47,4,2)$ on the identity, transpositions and three-cycles. The alternative weights are convolution with the transposition class and a constant equal to the trivial coefficient. All three choices have ratio (2) equal to one. The calculation sums after tree gauge fixing on multigraphs of sizes $2\times1\times1$ and $3\times1\times1$, including loop links along the single-site directions. There are 20,412 combinations of the three choices over the faces. This is a finite algebra test with degenerate short periods, separate from the $SU(2)$ proof. [Saved results](data/wilson_mixed_face_products.json).

[The angular witnesses](WILSON_ANGULAR_FACE_TAILS.md) improve the simultaneous bound, lowering the sufficient edge non-percolation threshold to $4.39$ and the sufficient edge animal threshold to $5.60$.

[Lean scalar induction and endpoint checks](UnifiedTheory/Audit/WilsonMixedFaceProducts.lean) · [Axiom audit](scripts/CheckWilsonMixedFaceProducts.lean). Eleven declarations check the abstract induction for (5), elementary algebra and numerical comparisons after clearing Taylor denominators. They do not formalize the Wilson transfer or the combinatorial encoding.
