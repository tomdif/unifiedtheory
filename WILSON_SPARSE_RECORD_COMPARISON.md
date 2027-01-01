# Comparing sparse Wilson records through the first eight-trial components

30 December 2026 (New York) · Proof for review · [Previous range](WILSON_LOOP_CONCENTRATION.md) · [Small sources](WILSON_SMALL_PLAQUETTE_SOURCES.md) · [Box conditioning](WILSON_SQUARE_OVERLAP.md) · [Power gain](WILSON_BOUNDARY_RECORD_GAIN.md) · [Checks](scripts/check_wilson_sparse_record_comparison.py) · [Record](data/wilson_sparse_record_comparison.json) · [Lean](UnifiedTheory/Audit/WilsonSparseRecordComparison.lean)

## 1. Statement and hypotheses

Use the [two lists in the Wilson experiment](WILSON_SPARSE_SLAB_SIGNS.md#1-result-and-assumptions). Keep all sectors of the ordinary isotropic $SU(2)$ integral at one bare coefficient $b\asymp\log N$. The spatial sides are $2N$, the short and long time periods are $N,N^2$. Each trial selects a uniform link and real quaternion coordinate with replacement, then gives an independent sign of mean half that coordinate conditional on the field. Include all indices. Write $p_j,r_j$ for the short and long joint laws at $j$ trials per list, $v_j$ for independent long marginals. Two choices of design will be used.

* For the original slabs of width $2\lceil128\log N\rceil$, put $V=(2N)^3(2\lceil128\log N\rceil+1)$.
* For [one step in each slab](WILSON_ONE_STEP_SIGN_RECORD.md#1-the-shorter-experiment), put $V=(2N)^3$. All estimates use spatial translations at each fixed time placement.

For convenience take $128\mid N$ so a grid of spacing 32 has a multiple of four points per side on the auxiliary cube. One may round the test size to these multiples at fixed physical length. No rounding of an actual reference side or change of its bare coefficient is required. Assume the following at each fixed reference index.

1. Use the [transfer, pressure and one-cut assumptions 1–3](WILSON_LOOP_CONCENTRATION.md#1-result-and-inputs). Use the high difference and row comparisons for bounded marks of fixed support, with the same ordinary and diagonal clocks as there. The actual reference cube has even side $n_0$ with $N\le n_0\le C_{\rm ref}N$.
2. For the larger range use [the small-source estimate (5)](WILSON_SMALL_PLAQUETTE_SOURCES.md#3-arbitrary-weak-sources-on-the-two-rectangles), in particular the stronger reference curvature hypothesis there. Write $w$ for its common plaquette center.

Under these inputs we obtain
$$
 \boxed{\displaystyle
   j=o(V^{7/8}b^{1/2})\quad\Longrightarrow\quad
          D(r_j\Vert p_j)+D(r_j\Vert v_j)=o(1),\qquad
                        1-\mathcal A(p_j,v_j)=o(1).}              \tag{1}
$$
There is also an implication under weaker scalar curvature. If the log source bound for unscaled plaquettes at all sufficiently small strengths is $C+C b^{-\gamma}\sum t_f^2$, $0\le\gamma\le2$, replace $1/2$ in (1) by $(2+\gamma)/8$. For example the same proof of the small-source result gives $\gamma=1$ for curvature $O(1/b)$ on a fixed reference interval. The previous exponent was $1/4$ for bounded curvature.

With a further conditional expectation estimate, [box conditioning](WILSON_SQUARE_OVERLAP.md) extends (1) to
$$
                    j=o\big(V^{7/8}b^{7/8}\big).      \tag{2}
$$
Sections 2–6 prove (1). For (2) we will keep some pairs of squares together even when their vertices are disjoint.

Throughout write $\lambda=j/V$. In the range of (1),
$$
     V\lambda^9=o(1),\qquad V\lambda^8\le b^4,\qquad
     \lambda^6\le V^{-3/4} b^3,\qquad
     \alpha=\sqrt V\lambda^4/b^2=o(1).                             \tag{3}
$$
All polynomial factors in $b$ are $N^{o(1)}$. The constants below can depend on the reference index.

## 2. A comparison of signed differences of mixtures

Group trials by their connected components, joining two tested links if they share a vertex. Multiple occurrences are allowed. Discard designs containing a component of nine or more trials, at TV cost $O(V\lambda^9)$ by [the connected set count](WILSON_SPARSE_SLAB_SIGNS.md#4-averaging-over-a-randomly-placed-square). Equivalently use the same fixed output law on those designs for both mixtures. A forest component carries no invariant information. Conditional on the orbit, integrate over fresh independent Haar site gauges. Distinct components then have independent responses at fixed design.

Use these features of the remaining cyclic components.

* A square contributes $G_f=W_f-w$.
* A simple six-cycle contributes $G_x=F_x-z_{N,i}$ with the three centers of [the concentration argument](WILSON_LOOP_CONCENTRATION.md#4-replacing-the-three-random-centers). Up to seven trials the entire response formula is affine in these and the square features by [the parity and chord calculation](WILSON_SIX_LINK_LABELS.md#2-a-list-of-all-possible-signals-through-seven-trials).
* For each pattern with eight trials take its whole response probability vector $P_x(U)$, integrated over the vertex rotations, as a finite list of bounded local gauge-invariant marks. Its deterministic center is the average of this vector over $q^3$ roots in the three spatial directions, $q=N/16$, followed by taking a median under the reference law in each coordinate. Normalize the list of medians to sum to one. Write $G_x$ for the entries after subtracting that center. Section 3 justifies this choice.

The constant terms of the first two types are obtained by inserting $w,z_N$ in the affine response. Denote the constant probabilities in each component by $q_c(s)$. All are eventually bounded below by an absolute positive constant. For the first two types use convergence of the centers to one, the flat probability lower bound $4^{-7}$ and the finite number of patterns. For eight trials each probability is at least $4^{-8}$ before centering. Normalization preserves a fixed lower bound. For each component its likelihood relative to the constant law has the form
$$
       1+\sum_{a\in I_c} h_{ca}(s)\,G_a(U),\qquad
               \sum_s q_c(s) h_{ca}(s)=0 .                          \tag{4}
$$
Coefficients are uniformly bounded. In the eight-trial case one can take $h_{ca}(s)=\mathbf1_{s=a}/q_c(a)-1$ since the deviations sum to zero. Both genuine lists may be represented on a common array of features with a separate index for each slab. For $v_j$ draw two fields. The prior can also be conditioned on a gauge-invariant event independent of the design.

Let $\sigma$ be the signed difference of two laws of such arrays. Use the product of the $q_c$ at each design as the reference probability and include the common design law. Then the squared $L^2$ norm of the difference of record densities is bounded by
$$
 \boxed{\displaystyle
      \iint\exp\left[\sum_{d=4,6,8} H_d(U,U')\right]\,
                             d\sigma(U)d\sigma(U'),\qquad
      H_d=C_d\lambda^d \sum_{a\in I_d}G_a(U)G_a(U').}              \tag{5}
$$
Here $I_d$ contains all features of that type over complete spatial layers of the two slabs, with a bounded enlargement. Each orientation or pattern is included a bounded number of times. We can always enlarge to complete layers or use one common constant $C_d$ for a type. The expression in (5) can be signed inside the integral.

**Proof of (5).** Expand the two likelihood products using (4) and average against the reference answers. Terms with different subsets of active components vanish by the zero means. For a fixed common subset the contribution is the square of the tensor of signed feature moments in the product of the component Gram matrices $\mathbb E_{q_c} h_c h_c^\top$. Each matrix is positive and bounded above by a fixed multiple of the identity in quadratic form. The tensor product has the corresponding product bound, by diagonalizing the separate matrices. This leaves only **nonnegative squared moments** $\big(\int\prod_i G_{a_i}\,d\sigma\big)^2$. No upper bound on a signed cross term by enlarging its coefficient is used.

Order a subset of $k$ components and divide by $k!$. For a component of $m$ trials carrying the chosen feature $a$ there are boundedly many patterns and anchor placements at that feature. For specified distinct trial labels in the relevant list their joint positional probability is at most $(C/V)^m$. Summing disjoint label choices costs at most $j^m$ for each such component. Drop outsider and nonintersection conditions only now. Since $d\le m\le8$ and $\lambda\le1$, the cost is at most $C_d\lambda^d$ per chosen feature. This count works also in the thin design because no placement probability uses a time translation. Extend the sum to every ordered tuple of features, with repetitions and all $k$. The resulting series is exactly (5) by expansion of the exponential. The arrays are bounded and finite at each mesh, so the series is absolutely convergent. This proves the comparison.

In particular compare a law $\mu$ to the point mass at the zero array. The latter gives the common product of the constant probabilities conditional on the design. The bound (5) then becomes
$$
             \mathbb E_{\mu\otimes\mu}\exp(H_4+H_6+H_8)-1 .        \tag{6}
$$
We will allow a constant multiplicative loss in an exponential bound at a growing multiple of each $H_d$, then return to (6) by Hölder.

## 3. Centers for fixed local marks with time extent

Here $F$ can be any one of the eight-trial probabilities. It has absolute value at most one and fits within eight ticks of its chosen root in each coordinate. Use spacing $B=32$, $n=N/B$ on the auxiliary $N^4$ cube. The support lies inside the padded row in the [nonconstant-mode proof](WILSON_PLAQUETTE_SOURCE_ENTROPY.md#the-nonconstant-modes). With the same transfer inputs, its proof gives
$$
        \mathbb E|\widehat F(p)|^2
             \le C/\max_i|\sin(p_i/2)|^2,\quad p\ne0              \tag{7}
$$
on each grid coset with unitary coefficients. Indeed the full-tick high difference estimate there uses only the fixed support and the supremum bound, with a larger fixed separation for the padding. The difference of step 32 telescopes in steps of two. The reflection parities fit inside the 32-tick row, $4\mid n$, and the positive and negative row comparisons with angles $\pi/2,\pi$ are unchanged. This usage of the high difference argument is an analytic input. There is no $b^{-2}$ gain needed in (7).

For the spatial mean $C_t$ of this mark over $q^3$ roots at time $t$, (7) gives $\mathbb E|C_t-C_0|^2\le C/N^2$ at all lags divisible by $B$. Use the [axial sum (4)](WILSON_LOOP_CONCENTRATION.md#2-a-spatial-average-moves-little-in-time), separating the spatial cosets. The [strip inequality (5)](WILSON_LOOP_CONCENTRATION.md#3-from-increments-to-concentration) therefore gives tightness of $N(C_t-C_0)$ on the actual reference at $t=B$ and $t=N/4$. If tightness around the median fails at scale $1/N$, use the [averaged threshold argument (8)](WILSON_LOOP_CONCENTRATION.md#3-from-increments-to-concentration) on the **sum** of the two disagreement probabilities. This gives a sequence of tests $A_t$ on the shifted marks, with probabilities bounded away from zero and one, whose disagreements with $A_0$ at both lags tend to zero.

These tests can involve several cuts. To reduce back to one cut take a strip of fixed even width $w_*$ containing the two supports at times $0,B$, with a cut between them. Put $s=(n_0-w_*)/2$ and $f(x)=\sqrt{Q^{2s}(x,x)}$ on the reference cut space, using its own transfer. Relative to the ordinary unnormalized strip integral, the actual closing weight is $Q^{2s}(x,y)$ and is at most $f(x)f(y)$. The difference of the two masses is at most
$$
            z(2s)-z(n_0)\le Cw_*/n_0 .
$$
Indeed the product mass is $\langle f,Q^{w_*}f\rangle\le z(2s)$ and the true mass is $z(n_0)\ge1$. Use convexity of the trace and its bounded earlier value. After normalization the TV distance tends to zero. With the product closing weight the two tests are conditionally independent given the intervening cut. For conditional success probabilities $u,v$, the error of predicting the first by the more likely bit is $\min(u,1-u)\le u(1-v)+v(1-u)$. Thus a one-cut test predicts $A_0$ with $o(1)$ error also in the original ring. Translate this same test by $N/4$. The two one-cut decisions disagree with probability $o(1)$, so by [discrete concavity (7)](WILSON_LOOP_CONCENTRATION.md#3-from-increments-to-concentration) they do so at the reference half period. This contradicts assumption 1.

Consequently $C_0$ is tight about its reference median at scale $1/N$. For a response vector, the sum of the medians differs from one by $O(1/N)$ since the sum of the averages is one, and the number of entries is fixed. Normalization changes each center by at most $O(1/N)$. The mean on a four-dimensional box of side $q$ has the same tightness on the auxiliary cube, by transferring a single spatial mean and grouping times by their $B$ residues as in [the proof of (9)](WILSON_LOOP_CONCENTRATION.md#4-replacing-the-three-random-centers).

We record a line estimate that also applies to the six-cycle features. Write $G$ for the difference from the chosen center. On $N^4$ subtract the **random** full translation mean first. For $m$ terms at spacing $B d$ in any axis, with $1\le |d|m<n$,
$$
  \mathbb E\left|m^{-1}\sum_{i=1}^m (F_{x+Bdi e}-M_F)\right|^2
                                  \le C(1/m+1/N).                 \tag{8}
$$
The distinct grid sites have Fourier multiplier of squared sum $n/m$ by Parseval, independently of the stride. For nonzero transverse triples sum (7) in shells at fixed axial frequency to get $O(n^3)$. The zero transverse triple costs $O(n^2)$ after summation excluding frequency zero. This gives (8) relative to the grid mean. For the comparison to the full mean use the same [summable second differences for unit translates of the grid](WILSON_PLAQUETTE_SOURCE_ENTROPY.md#the-nonconstant-modes), with 32 in place of eight. A $q$-box average differs from $M_F$ by $O(N^{-1/2})$ in $L^2$ by averaging (8) along one axis. Thus comparisons with the local box mean have the right side of (8) up to constants.

Whenever used below, sum such squared errors over roots in a bounded number of $q$-boxes covering the required layers. For each box compare with its own mean and apply Markov on $N^4$, then transfer the exceptional event separately by the strip inequality. All stencils have diameter $o(N)$. Finally replace the box mean by its deterministic center using the tightness just proved, or the earlier stronger six-cycle result. This procedure only transports **local** events. A sum over many strides or lengths is formed before Markov, so no growing union bound on transported probabilities is taken.

## 4. Six-cycles in the two-copy integral

Take $R=\lfloor N^{7/8}\rfloor$. For each fixed six-cycle choose an absent axis $e$. Write $L G_x=R^{-1}\sum_{i=1}^R G_{x+iBe}$ and let $D$ be restriction to the designated layers for this type. Regard $D$ also as a diagonal indicator on all roots. With probability tending to one,
$$
            \|D L G\|_2^2\le bV/R .                               \tag{9}
$$
This follows by (8) and the local-box procedure. For $e$ spatial, also impose
$$
       \frac1R\sum_{m=1}^R
           \sum_{x\in D}\left|\sum_{i=0}^{m-1}G_{x-iBe}\right|^2
                                      \le b V R .                  \tag{10}
$$
Indeed the expectation with local box center costs $O(VR)$ by (8). Replacing the local center costs $O_{\Pr}(V R^2/N^2)$, and $D$ is invariant under these spatial translations. The constants in these good events can be increased by fixed factors.

For each type split the inner product in (5) into
$$
 \langle(I-L)G,D G'\rangle+
 \langle D L G,(I-L)G'\rangle+
 \langle L G,D L G'\rangle .                                      \tag{11}
$$
The last term is bounded by $bV/R$ on the good sets. For the first freeze $G'$ and telescope the difference against $D G'$. The weights on the differences of step $B$ have the form $R^{-1}\sum_{m=1}^R\sum_{i=0}^{m-1}(D G')_{x-iBe}$. For a spatial axis their squared sum is at most $bVR$ by (10) and Jensen. For a time axis the weights have modulus $O(1+\log N)$ because only that many layers are occupied on each line. They are supported on $O((2N)^3(R+\log N))$ roots, so the squared sum is at most $C b^2 V R$ in either design. For the second term freeze $G$. The elementary translation bound $R^2\|D L G\|_2^2$ suffices by (9). Expanding each step $B$ into unit steps costs a fixed factor.

Apply the [transverse exponential estimate](WILSON_TRANSVERSE_FACE_BOUND.md#1-finite-result) for the six-link word along the absent axis. Its proof is unchanged for six distinct links by [the unbiased extension argument](WILSON_PLAQUETTE_SOURCE_ENTROPY.md#5-an-estimate-for-lines-of-a-longer-loop). It holds on the full rectangle with no additive constant. With either sign and coefficient $b^2\lambda^6$ times any fixed constant the first two terms cost at most $C b^5\lambda^{12}VR=o(1)$ in log moment. Here $\lambda^{12}VR\le b^{O(1)}R/\sqrt V$. For the last term the absolute exponent is $O(b^3\lambda^6 V/R)=o(1)$. Condition both fields on any of the joint good sets of probability tending to one used here. In the two frozen estimates one can drop the conditioning of the integrated field at a bounded multiplicative cost. Hölder over the fixed list of terms now gives
$$
                       \mathbb E e^{b^2|H_6|}=O(1).               \tag{12}
$$
The gain from $R^2$ to $R$ in the first term uses the **independent second field**. A bound for arbitrary deterministic weights of the same norm would lose that gain.

## 5. Eight trials with no absent axis

These components can involve all four axes. We need an exponential estimate only at very small weights, since $V\lambda^8\le b^5$. For one of the bounded marks of §3 choose the first **spatial** axis $e$, take $R_0=\lfloor N^{1/4}\rfloor$, $k=\lceil b^{20}\rceil$ and define
$$
 \begin{aligned}
     P_x&=\frac1{R_0}\sum_{d=1}^{R_0}\sum_{i=-k}^k
       \frac{(-1)^i\binom{2k}{k+i}}{\binom{2k}k}\,G_{x+iB d e},\\
     A_x&=G_x-P_x .
 \end{aligned}                                                     \tag{13}
$$
The $i=0$ term cancels in $A$. The coefficients in $P$ sum to zero and have absolute sum $4^k/\binom{2k}k\le 2\sqrt k$ by induction using the successive ratios. In particular $\|P\|_\infty\le C\sqrt k$. In $A$ only line averages of length $R_0$ with nonzero strides up to $k$ remain. By (8) and weighted Cauchy–Schwarz the squared cost relative to a local box mean summed over the roots in $D$ has expectation at most $C k V/R_0$ on $N^4$. The local-box procedure after (8) gives, with probability tending to one,
$$
                    \sum_{x\in D}|A_x|^2\le V N^{-1/8}.            \tag{14}
$$
The additional cost of the deterministic center is $O_{\Pr}(k V/N^2)$. In particular $\lambda^8|\langle A,D G'\rangle|\le C b^5 N^{-1/16}$.

### A finite translation estimate with many marks

On the auxiliary cube suppose $|c_x|\le C b^6/V$ on at most $CV$ of the designated roots, with at most $CV/N$ roots at each value of their first spatial coordinate. In this statement one can use any subset of that regular array. We claim
$$
                      \mathbb E\exp\left(\sum_x c_x P_x\right)
                                             \le 1+o(1)           \tag{15}
$$
uniformly over those weights. In particular there is no assumption of factorization between distant marks. Use a fixed orientation at a time.

Expand the exponential through degree $M=\lfloor b^{18}\rfloor$. The absolute size of its exponent is at most $C b^6\sqrt k=O(b^{16})$, so the sum of the absolute Taylor bounds above $M$ tends to zero, by $m!\ge(m/e)^m$. In a term of degree $1\le m\le M$ call a root isolated if its first coordinate is at periodic distance more than $r=\lfloor N^{1/2}\rfloor$ from all other first coordinates. The singleton is isolated. The support of each $P_x$ has width $O(kB R_0)=o(r)$ in this clock.

If one root is isolated, hold the other $m-1$ marks fixed. Translate the underlying mark $F$ at the isolated root by $z$ ticks in this axis in the correlation. The resulting function at integer displacements extends to a holomorphic function on $|z|<r/3$ of modulus at most
$$
                            C(C\sqrt k)^{m-1}.                     \tag{16}
$$
Here are the operator details. Enclose each mark in a strip along the clock and merge intersecting strips. Their total width is $O(M(kB R_0+1))=o(N)$. Use the ordinary transfer in Perron units with the action split symmetrically. Each strip kernel is bounded in modulus by its unmarked kernel times the product of the sup norms of the marks inside. Hence its operator norm has that same product bound. The isolated mark has sup norm at most one, since the constant part cancels from (13). The two adjacent free gaps have lengths at least $r-o(r)$. Change their lengths by $+z,-z$ respectively. For a singleton split the closing free region at an extra fixed unmarked cut opposite the mark. Both real parts stay positive and their sum is unchanged. Define complex powers by the positive spectrum, assigning zero to null modes. In positive real gaps these are holomorphic, with Schatten norms determined by the real parts. If the total free length is $l\ge N/2$, use Hölder with exponent $l/u$ for each gap of real part $u$ and operator norm for each marked block. The free factors cost exactly $z_c(l)\le z_c(N/2)=O(1)$, and the original normalizing trace is at least one. This proves (16) with no bound on the trace at the shorter isolation length.

Each signed binomial stencil in (13) is an order-$2k$ difference of step $Bd$, centered at zero, up to its sign and divisor. Its displacements lie in $|z|\le r/12$ for large $N$. Cauchy's estimate and $2k$ integrations over step intervals therefore bound the absolute correlation for this term of the expansion by
$$
               C(C\sqrt k)^{m-1}\left(C k B R_0/r\right)^{2k}.    \tag{17}
$$
The central binomial divisor can be dropped here. This is uniform over the steps of the isolated mark. Summing all isolated terms costs at most $C\exp(C b^{16})(C k B R_0/r)^{2k}=o(1)$.

For the remaining tuples draw an edge from each root to some other index with first coordinate at distance at most $r$. Every connected group has size at least two. For a fixed choice of arrows there are at most $m/2$ groups. Keep a spanning tree in each. A root has at most $CV$ choices and a child has at most $CV(2r+1)/N$ choices, including coincidences. Thus for $m\ge2$ the total contribution in absolute value is at most
$$
        \frac{m^m}{m!}\,(C b^6\sqrt k)^m
                         \left((2r+1)/N\right)^{m/2}.
$$
Its sum tends to zero. This proves (15).

For a rectangular slab split the source into a bounded number of groups of roots in $q$-boxes. The stencils fit with room in width $N/2$ in all directions. Hölder and the [strip inequality (5)](WILSON_LOOP_CONCENTRATION.md#3-from-increments-to-concentration) reduce each group to (15), with a bounded increase of the weights and a bounded multiplicative constant. This makes the cost $O(1)$ on the rectangle. The geometry may include the long period since time is reduced first. Freeze the second field and use $c_x=\pm C b\lambda^8 G'_x$ on $D$. For $G'$ bounded these coefficients qualify, including the constant enlargement from Hölder over types. Together with (14), dropping good-set conditioning of the integrated field as in §4, this gives
$$
                          \mathbb E e^{b|H_8|}=O(1).               \tag{18}
$$

## 6. Reduction to the square comparison

First use the full small-source hypothesis. Choose a joint good event on each field, independent of design, containing the restrictions (9), (10), (14) for each necessary type. Also impose
$$
            \sum_{f\in I_4} X_f^2\le L V,\qquad X_f=b(W_f-w).     \tag{19}
$$
Let $L\to\infty$ slowly enough that $L\alpha^2\to0$. This event has probability tending to one by the [single-face moment](WILSON_FACE_LAPLACE_ORDER.md#1-bound) and the same reference estimate for $1-w$. Conditioning the true records costs $o(1)$ in TV.

The square part of (5) is $H_4=C_4\alpha\sum_f X_f X'_f/\sqrt V$. At any multiple $|t|\le b$ of this term, freezing $X'$ on the good set gives by (5) of [the source estimate](WILSON_SMALL_PLAQUETTE_SOURCES.md#3-arbitrary-weak-sources-on-the-two-rectangles)
$$
                  \mathbb E e^{tH_4}\le C\exp(C t^2 L\alpha^2).
                                                                    \tag{20}
$$
Indeed the actual weights on $X$ are at most $C|t|\alpha b/\sqrt V$ since $|X'_f|\le2b$, so the smallness condition holds. The constant accounts for conditioning. Choose $3\le t\le b$ tending to infinity sufficiently slowly with $t^2 L\alpha^2\le1$. By (12), (18), (20) and Hölder with the remaining factor one, the expectation in (6) is at most $C^{1/t}=1+o(1)$. Thus the squared density difference tends to zero and each of the three laws is close to the common law in TV. For the $\gamma$ variant the quadratic cost in (20) becomes $C t^2 L V\lambda^8/b^{2+\gamma}$, which is still $o(1)$ for slowly growing $L,t$ in the stated range. The smallness requirement on the unscaled weights holds by the power of $V$. The other estimates are unchanged.

The [uniform likelihood moments (12)–(13)](WILSON_SPARSE_SLAB_SIGNS.md#6-keeping-rare-likelihoods-under-control) for the original lists convert the TV comparisons to $D(r_j\Vert p_j)+D(r_j\Vert v_j)=o(1)$. The affinity deficit is bounded by TV. This step concerns the true records after restoring rare designs and removing all conditioning.

The early records can still be used for prediction. The [loss on the remaining trials](WILSON_LOOP_CONCENTRATION.md#consequence-for-the-remaining-estimate) needs a separate upper bound.

## 7. Verification

~~~sh
OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 -B -W error scripts/check_wilson_sparse_record_comparison.py | diff -u data/wilson_sparse_record_comparison.json -
OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 -B -W error scripts/check_wilson_sparse_record_comparison.py --lean
~~~

Twelve exact finite mixture comparisons enumerate repeated designs and compare squared density differences with the expansion through the maximum possible number of occupied sites. There are 624 stencil moment checks and 1,089 tests of the conditional prediction inequality. The Lean check includes eleven deductions in this file. The checks do not verify the analytic transfer, moment or limiting arguments.
