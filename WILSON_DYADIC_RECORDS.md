# Comparing Wilson records by doubling a spatial averaging length

30 December 2026 (New York) · Conditional proof for review · [Boundary estimate](WILSON_BOUNDARY_RECORD_GAIN.md) · [Clock differences](WILSON_CLOCK_DIFFERENCES.md) · [Shorter lists](WILSON_SPATIAL_TOKENS.md) · [Probability test](WILSON_LATE_RECORD_BOUND.md) · [Checks](scripts/check_wilson_dyadic_records.py) · [Record](data/wilson_dyadic_records.json) · [Lean](UnifiedTheory/Audit/WilsonDyadicRecords.lean)

## 1. Range and hypotheses

Use the [ordinary periodic four-dimensional $SU(2)$ experiment and assumptions](WILSON_BOUNDARY_RECORD_GAIN.md#1-statement). Keep $128\mid N$, spatial lengths $2N$, time lengths $N,N^2$ and the same bare $b\asymp\log N$ as on the actual fixed reference. For the two uniform slabs put $s=2\lceil128\log N\rceil+1$. For a single directed step in each slab put $s=1$. Let $V=(2N)^3s$. The signs have conditional mean half the sampled real quaternion coordinate. Write $p_j,r_j$ for the two lists of designs and answers through $j$ rounds on the short and long rings and $v_j$ for the product of the long marginals. Each list has $j$ trials.

In particular retain the bounded earlier traces, ordinary and diagonal transfer comparisons, the fixed-reference one-cut event assumption and the small signed plaquette source bound about the reference mean with quadratic coefficient $C b^{-\gamma}$, $0\le\gamma\le2$. Bounded scalar curvature on a fixed reference interval suffices for $\gamma=0$ under the other inputs there. Use the [sharper source hypotheses](WILSON_SMALL_PLAQUETTE_SOURCES.md#3-arbitrary-weak-sources-on-the-two-rectangles) for $\gamma=2$. All constants may depend on the fixed reference index.

Put $L_b=\log(2+b)$. Under these assumptions,
$$
 \boxed{\begin{gathered}
 j=o\left(V^{7/8}N^{1/72}\,
                 b^{(7\gamma-2)/72} L_b^{-7/72} s^{-1/36}\right)
                       \quad\Longrightarrow\\
      D(r_j\Vert p_j)+D(r_j\Vert v_j)=o(1),\qquad
                    1-\mathcal A(p_j,v_j)=o(1).
 \end{gathered}}                                                     \tag{1}
$$
For either design the conclusion applies to $j=O(N^\alpha)$ for every fixed $\alpha<95/36$. This increases the previous power [below $179/68$](WILSON_BOUNDARY_RECORD_GAIN.md#range-of-powers). For the uniform slabs even $j=\lfloor N^{95/36}\rfloor$ qualifies at $\gamma=0$. For the single-step design at that exact power the displayed logarithms matter.

The proof has two changes. It keeps the joint response of two cyclic components of total size nine. It also uses second differences of **averages** at successive scales. The cost of doubling the width of the reading is offset by the squared norm of the other, independently sampled average. We will need only the ordinary clock bound for these differences on the auxiliary cube.

## 2. Box size and nine-trial groups

Set
$$
       \lambda=j/V,\quad P_8=V\lambda^8,\quad
       q=L_b/b^\gamma,\qquad
       H=\left(\frac{N q^2}{b^2s^2}\right)^{1/9},
       \qquad \ell=\lceil H\rceil .                                \tag{2}
$$
The hypothesis of (1) is $P_8 q/H=o(1)$. The balancing identity is
$$
      \frac{P_8^2 b^2 s^2 H^7}{N}
                     =\left(\frac{P_8 q}{H}\right)^2.               \tag{3}
$$
In particular $\ell=N^{1/9+o(1)}$, $\lambda\le N^{-13/36+o(1)}$. All powers of $b$ below are $N^{o(1)}$.

Use the [cell interiors and common time shift (3)–(4)](WILSON_BOUNDARY_RECORD_GAIN.md#2-a-finite-boundary-estimate-and-a-time-shift) with this $\ell$. Thus we fix the exterior $\mathcal E$ of separated interiors in spatial cells of side between $\ell$ and $2\ell$, with time length $4\ell$ about each slab. This is done before drawing any design. Conditional on the exterior the interiors are independent in the original raw Wilson measure. Independently rotate all vertices before observation as in [the grouping proof](WILSON_SQUARE_OVERLAP.md#2-an-exterior-independent-of-the-sampling-design). A cyclic component of at most eight trials can use only its assigned cell interior and the exterior, since the spatial erosion is 32. Tree responses are constant. Group cyclic components in each cell of each slab, and discard designs only in the following cases.

| Event | Probability bound up to a constant | Upper power of $N$ up to $o(1)$ |
| --- | --- | ---: |
| One connected component of size at least nine | $V\lambda^9$ | $-1/4$ |
| Two cyclic components in a group of combined size at least ten, each of size at most eight | $V\lambda^{10}\ell^3s$ | $-5/18$ |
| Three or more cyclic components in a group, of individual sizes at most eight | $V\lambda^{12}\ell^6s^2$ | $-2/3$ |

For the first event keep a connected subset of nine trials. For the others choose the indicated two or three components. Each root after the first has $O(\ell^3s)$ possible positions and each cyclic component uses at least four trials. The label counts are as in [the placement proof](WILSON_BOUNDARY_RECORD_GAIN.md#3-grouping-and-the-four-trial-estimate). The sum of the three bounds tends to zero. In contrast $V\lambda^9\ell^3s$ can have positive power $1/12$, so use the exact **pair** law also for sizes four and five.

With one component of size at most seven keep its affine response in square and six-cycle features. For a single component of size eight or a pair of total size eight or nine use its complete response probability vector after integrating the site rotations at fixed raw field. Each entry $F$ takes values in $[4^{-9},1]$. In the pair case it is the product of the two orbit probabilities at their specified offset. The projection of that product is required. We include translated copies at all designated spatial roots for each type. There are
$$
                         T\le C\ell^3s                              \tag{4}
$$
types, counting offsets, patterns and the individual response entries. Each fits within $O(\ell)$ of its root. Common centers are constructed in §3.

Let $G$ be each raw feature minus its center, and $\widehat G=\mathbb E[G\mid\mathcal E]$. Draw two independent exteriors of any one of the three priors, using primes for the second copy. We will condition them on good events of probability tending to one, independent of the design. This leaves the interior kernels unchanged. By [the Gram comparison (4)–(6)](WILSON_SPARSE_RECORD_COMPARISON.md#2-a-comparison-of-signed-differences-of-mixtures), the squared density difference from the common product of centered group probabilities is bounded by
$$
         \mathbb E e^{H_4+H_6+H_*}-1,\qquad
         H_d=C_d\lambda^d\langle\widehat G_d,\widehat G'_d\rangle,
         \qquad H_*=C_*\lambda^8\langle\widehat G,\widehat G'\rangle ,
                                                                    \tag{5}
$$
where $d=4,6$ and the unindexed arrays contain the $T$ types of (4). The inner products sum over the complete indicated layers, in both slabs, across their respective types. For a fixed nine-trial type the placement factor $C\lambda^9$ is bounded by $C\lambda^8$ **at the nonnegative squared moment stage** of the Gram proof. No pointwise comparison of signed terms is needed. The constants stay uniform since the groups have bounded size and their response centers are bounded away from zero.

For the square term take a slowly diverging $A$ and include $\|\widehat G_4\|^2\le A V L_b/\ell$ among the good conditions by the boundary estimate. For $|t|\le b$ the calculation [in (7)](WILSON_BOUNDARY_RECORD_GAIN.md#3-grouping-and-the-four-trial-estimate) gives
$$
             \log\mathbb E e^{tH_4}\le C+C t^2 A P_8 q/\ell .         \tag{6}
$$
For the six-cycle term take $R=\lfloor N^{23/24}\rfloor$ in [the estimate of §5 there](WILSON_BOUNDARY_RECORD_GAIN.md#5-six-cycle-terms). The line still has length $o(N)$ at fixed spacing 32. The quadratic and averaged product costs $b^{O(1)}\lambda^{12}V\ell R$ and $b^{O(1)}\lambda^6 V\ell/R$ have respective powers at most $-19/72$ and $-1/72$, up to $o(1)$. Thus $\mathbb E e^{b|H_6|}=O(1)$ on the good sets. The remaining argument treats $H_*$.

## 3. A single good event over all scales

Take the first spatial axis $e$, an even $B\asymp\ell$ with large fixed constant, and auxiliary cube side $N'$ rounded up from $N$ to a multiple of $4B$. Let $n=N'/B$. The [larger-grid estimates (8)–(9)](WILSON_BOUNDARY_RECORD_GAIN.md#4-line-estimates-on-the-larger-grid) apply. Indeed every raw entry is bounded by one and fits in the prescribed $B/8$ padding in all the clocks. Its being a probability of nine trials is immaterial. Choose $B$ so large that translated copies of a mark along $e$ at grid spacing $B$ cannot touch the same cell interior within the lines used here. On the reference cube use the simultaneous centering argument there, with all entries of a probability vector taken from the same draw of the spatial averages. Thus their centers sum to one and are at least $4^{-9}$. At each specified local box the Euclidean error of the vector of spatial means relative to those centers is $O_{\Pr}(T/n)$ on the test geometries. This is one tightness estimate at fixed reference, without a growing union over the $T$ types.

For each type define the triangular average and its projection by
$$
     A_m G_x=m^{-2}\sum_{u,v=0}^{m-1}G_{x+(u-v)Be},\qquad
            U_m=A_m\widehat G,\qquad m=1,2,4,\ldots,M,             \tag{7}
$$
where $M=2^{\lfloor (\log_2 N)/2\rfloor}$. We have $MB=o(N)$, so all shifts fit in the local comparison strips. The arrays $U_m$ include all designated roots. For any slowly diverging $A$, we may require
$$
               \mathcal S(U)=\sum_{m}m\|U_m\|_2^2
                                      \le A b V T                  \tag{8}
$$
with probability tending to one. Here and below $\sum_m$ runs over powers of two. We verify this in three steps.

1. On the auxiliary cube compare each raw average to the local spatial mean at one fixed time in the same box. Formula (7) is an average of $m$ ordinary lines of length $m$ with shifted starts. Jensen and the line estimate give a mean square bound $C(1/m+B^2/n)$ at every root, where $M B^2/n\le N^{-1/6+o(1)}$. Sum with weights $m$ over every type, root and scale within each of a bounded number of local boxes. The expectation per box is $O(bVT)$. Apply Markov, then transfer this event by the [strip comparison](WILSON_PLAQUETTE_SOURCE_ENTROPY.md#6-a-reference-cube-of-a-different-size). The marked widths including shifts are at most $N/2$. Reduce the long time direction first in estimating moments on the long geometry.
2. On each test geometry insert the common centers in place of the local means. The additional weighted square sum is $O_{\Pr}(MV(T/n)^2)=o_{\Pr}(VT)$ since $MT/n^2\le N^{1/2+5/9-2+o(1)}$. Only finitely many local vector events are needed.
3. Compare each projected average with its raw counterpart on the same field. The residuals $G-\widehat G$ have conditional mean zero given the exterior. Distinct positions on a line use disjoint families of interiors by the choice of $B$ and $MB=o(N)$. Their conditional covariances vanish. For an ordinary average of $m$ positions the expected additional square is $O(1/m)$ and Jensen gives the same for (7). Sum and use Markov directly on the test geometry.

The squared triangle inequality and enlargement of constants give (8). In particular we sum the errors **before** any probability comparison, and impose (8) on the exterior alone.

## 4. One comparison at each doubling

For $m<M$ split both index intervals in $A_{2m}$ into halves. With $h=mB$ this gives
$$
 A_m-A_{2m}=D_h A_m,\qquad
                  D_h=(2-\tau_h-\tau_{-h})/4 .
$$
Consequently
$$
 \begin{aligned}
 \langle\widehat G,\widehat G'\rangle
  ={}&\langle U_M,U'_M\rangle\\
    &+\sum_{m<M}\left(
       \langle U_m-U_{2m},U'_m\rangle
            +\langle U_{2m},U'_m-U'_{2m}\rangle\right).
 \end{aligned}                                                       \tag{9}
$$
The terminal product in $bH_*$ is bounded in modulus by $C A b^2 P_8 T/M$ on the good sets, which tends to zero for slowly growing $A$ since $P_8 T/M\le N^{-1/18+o(1)}$.

**A deterministic source.** For an array $c$ over the designated roots and types we have on either rectangle, or the appropriate independent pair of rectangles,
$$
       \log\mathbb E\exp\langle c,D_h A_m G\rangle
                  \le C+C\,mB\,\frac{TV}{N}\|c\|_2^2 .             \tag{10}
$$
Here $T\,V$ in the fraction means $T$ times $V$. To see this, partition the roots by slab and by a bounded number of spatial boxes of side $N/16$. Apply Hölder to the exponential and the strip comparison used above within each box. The strips fit since $2MB+O(B)=o(N)$. This takes us to the auxiliary cube at a bounded log cost and bounded multipliers on $c$. On the cube apply [the finite clock estimate (1)](WILSON_CLOCK_DIFFERENCES.md#1-a-finite-bound) with $F_a=A_m F_x$, using the corresponding **uncentered** raw mark. A constant is killed by $D_h$. The support is within $(m-1)B+B/8\le h$ of the specified layer, and $z(N'/2)/z(N')$ is bounded by the central pressure input. At most $C TV/N$ indices occur at each value of the first coordinate. All the types can be combined within the same clock blocks. This proves (10) with constants independent of $m$ and $T$.

**Applying (10) to the two copies.** Write $S_1,S_2$ for the sums of the first and second difference terms in (9), without the terminal product. For $S_1$ freeze the second good exterior. For $S_2$ freeze the first. In each case drop good conditioning on the integrated exterior at cost at most two, and apply Jensen to the entire sum, replacing the projected differences by the raw ones. This works because the common exterior was chosen independently of the observations and each sum is linear in its differences with the other copy frozen. Use Hölder over the $J=\log_2 M=O(b)$ scales after this replacement. Let $W_m=U'_m$ in the first case and $W_m=U_{2m}$ in the second. With either sign of $t$, (10) gives for $i=1,2$
$$
 \begin{aligned}
  \log\mathbb E \exp(t C_*\lambda^8 S_i)
    &\le C+C t^2 J\lambda^{16}\frac{B TV}{N}
                       \sum_{m<M}m\|W_m\|_2^2\\
    &\le C+C t^2 A b^2\,\frac{P_8^2 B T^2}{N}\\
    &\le C+C' t^2 A\, (P_8 q/H)^2 .                               \tag{11}
 \end{aligned}
$$
The first right side pertains to the fixed good copy. The last two bounds are uniform in that copy by (8), (4) and (3). The factor $J$ in the first line arises from $J^2$ in the enlarged quadratic cost and $1/J$ in the log average. The estimate needs the weighted sum (8) of **all** the frozen norms.

## 5. Returning to the records

Choose $4\le t\le b$ and $A$ tending to infinity so slowly that $t^2 A P_8 q/H$ stays bounded and all polynomial savings above still hold. The square term (6), the six-cycle bound, and both estimates in (11) are then bounded in exponential moment at multiplier $t$. The terminal term tends uniformly to zero even at multiplier $b$. By Hölder on these four terms with the remaining factor one, the expectation in (5) is at most $e^{o(1)}C^{1/t}$. Its excess over one tends to zero. Remove the good conditioning and discarded designs at vanishing TV cost, and use [the likelihood moments of the actual lists](WILSON_SPARSE_SLAB_SIGNS.md#6-keeping-rare-likelihoods-under-control) to convert TV convergence to the two stated divergences as in [the boundary comparison](WILSON_BOUNDARY_RECORD_GAIN.md#7-conclusion-and-the-missing-bound). This proves (1).

For the [one-step experiment](WILSON_ONE_STEP_SIGN_RECORD.md#1-the-shorter-experiment) take $s=1$ and, for example, $j=\lfloor N^{95/36}/L_b\rfloor$ if $\gamma=2$. With just $\gamma=0$ one may use $j=\lfloor N^{95/36}/b^{1/24}\rfloor$. Keep these observations in the later forecasts. With the original $n_*=O(N^3\log N)$ total rounds per list or either [shorter count](WILSON_SPATIAL_TOKENS.md#5-the-remaining-interval-in-the-physical-test) in its place, a sufficient remaining target at one fixed physical length is
$$
        \limsup_{\rm mesh}\mathbb E_J
                       \left[1-\prod_{2j<t\le 2n_*}a_t\right]
                                       \le0.04540 .                 \tag{12}
$$
Here $J$ in the expectation denotes the [sequential geometric-mean law](WILSON_BOUNDARY_RECORD_GAIN.md#two-choices-of-remaining-interval) and $a_t$ the conditional sign affinity. Require the same allowance at each sufficiently large fixed reference index. Under the [sector and reconstruction inputs](WILSON_SHIFTED_SECTORS.md#5-what-this-changes-for-the-sign-test) it would give selected mass at least $0.02726/P$ at physical length $P$. This is still an open estimate. The prefix is a vanishing fraction of $n_*$ and (1) gives no bound of the required size at positive observation density. The continuum construction remains separate.

## 6. Verification

~~~sh
OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 -B -W error scripts/check_wilson_dyadic_records.py | diff -u data/wilson_dyadic_records.json -
OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 -B -W error scripts/check_wilson_dyadic_records.py --lean
~~~

The exact replay checks 5,024 shift identities, 628 telescoping products, 605 balance identities, six log powers and the exponents in the exceptional-design, terminal and six-cycle bounds. The Lean audit adds 18 deductions and the combined replay checks 318 in twenty files. This verification concerns finite calculations. The Wilson transfer, placement and limiting arguments require separate review.
