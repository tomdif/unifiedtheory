# A longer initial interval for two Wilson sign lists

30 December 2026 (New York) · Proof for review · [The test](WILSON_VARIATIONAL_SIGN_TEST.md#6-a-shorter-experiment-and-a-bound-on-both-ends-of-the-sum) · [Transverse differences](WILSON_TRANSVERSE_FACE_BOUND.md) · [First loops](WILSON_FIRST_BINARY_LOOPS.md) · [Checks](scripts/check_wilson_sparse_slab_signs.py) · [Record](data/wilson_sparse_slab_signs.json) · [Lean](UnifiedTheory/Audit/WilsonSparseSlabSigns.lean)

## 1. Result and assumptions

Use the fixed-strength experiment of [the two-period test §6](WILSON_VARIATIONAL_SIGN_TEST.md#6-a-shorter-experiment-and-a-bound-on-both-ends-of-the-sum). On the ordinary $SU(2)$ Wilson rectangle, the spatial periods are $2N$, the short and long time periods are $N,L=N^2$ and the bare coefficient $b\asymp\log N$ is identical. Take $4\mid N$. With $m=N/2$ and $h=\lceil128\log N\rceil\le N/32$, the two slabs are $[0,2h]$ and $[m-2h,m]$. Each has
$$
       V=(2N)^3(2h+1)\quad\text{vertices},\qquad
       M=(2N)^3(8h+3)\quad\text{positive links}.
$$
Each trial picks a uniform link and a uniform real quaternion coordinate independently with replacement, reporting a private sign of mean half the coordinate. Let $p_j,r_j$ denote the joint lists of $j$ trials per slab on the short and long clocks. Let $v_j$ be the product of the two long marginals. The laws include designs. Write
$$
             \mathcal C_{L,j}=D(r_j\Vert p_j)+D(r_j\Vert v_j).
$$

Here are the two additional finite-volume inputs for the improvement. All bounds are at the actual coefficient through refinement.

* On the $N^4$ cube, for each face orientation the covariance matrix of its half-traces has operator norm bounded by $B=O(1)$. In fact only the variance bound $B/R^2$ for averages over transverse squares of the size used below is needed. One sufficient condition is bounded scalar susceptibility and bounded rectangular ratios $H$ by [the Fourier comparison (9)](WILSON_ORIENTATION_CURVATURE.md#4-a-bound-on-all-four-dimensional-fourier-modes). For $B=O(b^{-2})$ use the stronger hypotheses of [the marked estimate](WILSON_MARKED_RECTANGLES.md#1-finite-estimate) with scalar susceptibility of that order.
* Write $z_c(t)=\operatorname{Tr}Q_c^t$ with $Q_c$ the positive transfer in Perron units with spectator periods $c$. Assume $z_c(N)=O(1)$ for all triples with entries $N$ or $2N$, and $z_{(2N)^3}(N/4)=O(1)$, where $(2N)^3$ here denotes the triple. These are rough bounds independent of any small trace target. In the period comparisons the long axis is shortened first.

With these inputs the claim is
$$
 \boxed{\displaystyle
    j_1=\lfloor V^{5/6} b^{1/6}\rfloor,\qquad
             \mathcal C_{L,j_1}=o(1).}                              \tag{1}
$$
With the sharper covariance input $B=O(b^{-2})$ this holds for **every** $j=o(V^{5/6} b^{1/3})$. The [weaker scalar alternative](#weaker-input-for-the-transverse-averages) also gives this longer interval using the project's marked Fourier estimates and allowing scalar susceptibility as large as $O(N^3/b^{5/3})$. These are conditional claims. No covariance theorem at a separately tuned coefficient is invoked. The earlier $O((1+b)^{-1})$ bound through $j_*=\lfloor4M V^{-1/4}(1+b)^{1/4}\rfloor$ needs neither input.

Here $j_1/j_*=\Theta(N^{1/4})$. In particular $j_1$ lies beyond the range where small total information about the entire orbit was used. The proof treats the many four- and five-trial components through their individual prediction errors. It first proves convergence in total variation, then controls large density ratios separately.

## 2. Moving an average from the cube

Write $w$ for the mean of a face on the $N^4$ cube. By symmetry this is common to all faces. Let $\bar W_f$ be the average on the $R$ by $R$ square in the two directions transverse to $f$, with positive offsets starting at zero. Use $1\le R=o(N)$. Let $\mathcal F$ consist of all faces wholly within either of the two slabs. For $a\to\infty$ define
$$
         G=\left\{\sum_{f\in\mathcal F}|\bar W_f-w|^2
                                     \le a VB/R^2\right\}.          \tag{2}
$$
We may enlarge $B$ to a positive upper bound. We claim that $G$ has probability tending to one under each of the three field priors for $p_j,r_j,v_j$. For $v_j$ use independent long fields and take the faces in each slab from its own field.

A useful finite comparison changes a single period $T\ge N$ to $N$ with the other periods fixed. For an event $E$ supported on a strip of length $l\le N/2$ let $J_E$ denote the unclosed insertion on the strip, including the two half-weights. It has nonnegative kernel bounded pointwise by $Q^l$. For $l\ge1$,
$$
 \|J_E\|_{\rm HS}^2\le \operatorname{Tr}(J_E Q^l).
$$
To use the shorter period $N$, enlarge the strip to exactly $l=N/2$ with no extra tests. Cauchy–Schwarz now gives
$$
  \Pr_T(E)\le \frac{\sqrt{z_c(N)z_c(2T-N)}}{z_c(T)}
                    \sqrt{\Pr_N(E)}\le z_c(N)\sqrt{\Pr_N(E)} .      \tag{3}
$$
There is no stationarity approximation on the long clock.

Partition the face bases of each slab into a bounded number of groups, using intervals of length at most $N/8$ in each spatial direction, splitting by orientation as necessary. For large $N$ the faces of each group and every square used for its averages fit in a box of width at most $N/2$ in each direction, also for the time offsets. Translate each comparison separately. An event that one group's sum exceeds the threshold in (2) divided by the number of groups has probability $O(1/a)$ on the cube by the covariance input and Markov's inequality. Apply (3) in at most four axes, first shortening time if needed in the direction from the original law to the cube. The accompanying spectator periods for each comparison are $N$ or $2N$. The union bound gives $\Pr(G^c)\le C a^{-1/16}$. This avoids any claim of an $L^2$ comparison of the whole large rectangle to the smaller one.

## 3. The response of a component with at most five trials

In each slab, join trial positions whose links have a common endpoint, counting repetitions. Conditional on an orbit, independent Haar rotations at vertices generate the conditional field. Components of the sign lists are therefore independent given the orbit and design. This remains true under conditioning on $G$, which is gauge invariant. On a tree, independent Haar tree links give a common response law, also with repeated probes.

The only cyclic simple supports through five trials contain a single four-edge square. Indeed a graph with these local sizes cannot wind. It is bipartite, its shortest cycle has length four, and adding a fifth distinct edge cannot close a second cycle of this square. For fixed component pattern, indices and sign outcome $s$, the conditional probability is exactly
$$
                         q_s(W_f)=A_s+B_s W_f .                      \tag{4}
$$
To see this, expand the product of the sign factors. A subset of the trial occurrences can survive only if every vertex has even degree in that subset, by the central sign flip at that vertex. A subset with a doubled edge alone is a tree-link moment. For a square with a pendant edge the latter cannot enter. For a square with one doubled edge, each four-edge circuit uses exactly one of its occurrences. Terms using both copies and other distinct edges cannot satisfy the parity rule. The remaining square moments are linear in $W_f$ by [the exact Haar calculation (4)](WILSON_FIRST_BINARY_LOOPS.md#2-integrating-out-the-vertex-frames). This covers different coordinates on a repeated link.

The values $q_s(u)$ are at least $4^{-5}$ for every $u\in[-1,1]$ because every sign factor has probability at least $1/4$ and each half-trace value is realizable. There are at most 32 outcomes. Thus for a universal $C$,
$$
                   D(q(u)\Vert q(w))\le C|u-w|^2                     \tag{5}
$$
by chi-squared comparison. Given earlier components, the next component law is exactly $q(\mathbb E[W_f\mid\text{earlier data}])$, by (4). No independence of the plaquettes themselves is asserted.

## 4. Averaging over a randomly placed square

Let $\lambda=j/V$ and $K=V\lambda^4$. We only use $\lambda=o(1)$. For a given design let $k$ be the number, in both slabs together, of cyclic components with four or five trials. Then
$$
                 \mathbb E k\le C K,\qquad
                 \mathbb E k^2\le C(K+K^2).                        \tag{6}
$$
The expected number of size-$s$ components in either slab is at most $C V(C'\lambda)^s/s^2$ for $s\ge2$, by the [spanning tree count](WILSON_PAIRED_SLAB_INFORMATION.md#3-removing-the-early-rows-and-columns) with no thinning. For distinct components count two trees on disjoint sets of trial positions. The two connectedness events use independent indices, and dropping all nonintersection conditions only increases the bound. This bounds the second factorial moment by $CK^2$.

Define one common reference law of the complete records. Keep the design. Given it, draw all component responses independently using the tree law on trees, $q(w)$ on the $k$ small cyclic components and the orbit law of all identity links with fresh vertex rotations on every larger cyclic component. The choice is made separately within each slab, so the reference is a product.

First replace only the larger cyclic responses in the actual law by those of this reference. The divergence of the original law from the modified one is at most
$$
                         C V\lambda^6/b^2.                          \tag{7}
$$
Indeed keep the field when comparing, then drop it by data processing. A size-$s$ component for $6\le s<N$ costs at most $C s^{12}/b^2$ in mean divergence to the identity law by the [tree rotation and chord estimate](WILSON_PAIRED_SLAB_INFORMATION.md#3-removing-the-early-rows-and-columns). For $s\ge N$ use $s\log 3$. The design is independent of the field. Summing the component counts proves (7), including the exponential tail at $N$. This step is before conditioning on $G$.

Now condition the field in the modified experiment on $G$. The change in total variation is at most $\Pr(G^c)$. Fix the design and reveal the $k$ informative components in order of their smallest trial labels, with a fixed convention between slabs. For any prefix let $\nu$ be the field posterior, and $\mu$ the original field prior **before** conditioning. At each such prefix, averaging over the answers under the conditioned law,
$$
        \mathbb E D(\nu\Vert\mu)
           \le \log(1/\mu(G))+C k/b^2 .                            \tag{8}
$$
In fact the average divergence splits into the initial conditioning cost and the mutual information of the field **orbit** with the answers. Here the posterior is taken from the response channels after integrating the site rotations. It has density depending only on the orbit, and may be lifted by an independent Haar choice of representative. This is essential for (8). The information is bounded by the expected divergence to the product of the prefix laws $q(1)$. Apply (5) and the [rectangular face second moment](WILSON_FACE_LAPLACE_ORDER.md#1-bound) at each location, with at most a factor $1/\mu(G)\le2$ from conditioning. No previous answer has been fixed adversarially in this bound.

**Why the current location can be averaged.** Hold fixed all component labels, their relative link positions and directions, the coordinate choices, and every placement except the translation of the current component. Within the slab the remaining placements are uniform among admissible translations. This follows from the constant probability of each ordered design. There are at least $cV$ options. The bounded time extent excludes $O(V/h)$ positions, and each of the other $O(j)$ vertices excludes at most a fixed number. Excluding common vertices preserves all component labels. The count is uniform since $j/V\to0$. Each location of the current square comes from at most a constant number of translations. The ordering never uses its absolute position.

For fixed earlier answers their probability and the posterior $\nu$ do not change along these placements. Integrating out the as yet unobserved components contributes one at each orbit. Thus (5) bounds the mean divergence for the next component by
$$
              \frac{C}{V}\sum_{f\in\mathcal F}|\mathbb E_\nu W_f-w|^2.
$$
The estimates are per component. They do not treat successive locations as independent after conditioning on the designs.

By [the entropy and transverse average estimate (6)](WILSON_TRANSVERSE_FACE_BOUND.md#4-from-entropy-to-a-local-average) and (2), this last expression is at most
$$
              C\left(\frac{R^2}{bV}D(\nu\Vert\mu)
                                          +\frac{aB}{R^2}\right).
$$
Sum the chain rule costs, use (8) with $\log(1/\mu(G))\le1$ and then (6). The divergence of each conditioned modified law from the common reference is at most
$$
             C\left(\frac{R^2 K}{b V}
                 +\frac{R^2(K+K^2)}{b^3 V}
                 +\frac{a B K}{R^2}\right).                       \tag{9}
$$
This argument works for the short prior, the long prior and the product of the separate long priors.

## 5. Checking the powers

Use counting TV normalized to be at most one. By Pinsker and the triangle inequality, the distance to the common reference is bounded by the sum of $\Pr(G^c)$ and the square roots of the bounds (7) and (9). Take integer parts on radii.

* For (1) use $R=\lfloor V^{1/6}b^{1/2}\rfloor$ and $a=b^{1/6}$. Then $K\le V^{1/3}b^{2/3}$. The bound (7) is $O(b^{-1})$. In (9) the first term is $O(V^{-1/3}b^{2/3})$, the quadratic term is $O(b^{-2/3})$ and the last term is $O(b^{-1/6})$ even with $B=O(1)$.
* For $B=O(b^{-2})$ and $j=o(V^{5/6} b^{1/3})$ take $R=\lfloor V^{1/6}\rfloor$ and $a=b^{1/3}$. Now $K\le V^{1/3}b^{4/3}$ eventually, (7) is $o(1)$ and (9) is $O(b^{-1/3}+V^{-1/3}b^{1/3})$.

In both cases $R=o(N)$. This proves that all three laws approach each other in TV. It already suffices to remove the early loss in the bounded product test, since $1-\mathcal A(p_j,v_j)\le{\rm TV}(p_j,v_j)$. To remove the early part of the genuine relative entropy sum too, we next check uniform integrability.

### Weaker input for the transverse averages

There is an alternative to either full covariance assumption in §1. Use [the cube estimate (9)](WILSON_ORIENTATION_CURVATURE.md#4-a-bound-on-all-four-dimensional-fourier-modes) with [the marked improvement](WILSON_MARKED_RECTANGLES.md#1-finite-estimate) and bounded rectangular ratios $H$. At the zero mode the estimate uses the scalar susceptibility
$$
            \chi_N=N^{-4}\operatorname{Var}\sum_f W_f
$$
on the auxiliary cube. The improved conclusion for every $j=o(V^{5/6}b^{1/3})$ already follows if
$$
               \chi_N=O(N^3/b^{5/3}).                            \tag{10}
$$
This permits growth almost as large as a spatial volume. The rough trace inputs of §1 are still needed. The proof below only uses the cited nonzero-mode bound $C/(b^2 s(p)^2)$ for the variance of a unitary Fourier coefficient of one face orientation, where $s(p)=\max_i|\sin(p_i/2)|$, and $C(\chi_N+b^{-2})$ at zero.

Write $p=(u,v)$ for the two transverse and two remaining frequencies. The transverse average has multiplier $A_R(u)$ with $|A_R|\le1$ and $N^{-2}\sum_u |A_R(u)|^2=R^{-2}$ by Parseval. Distinct Fourier modes are orthogonal by translations. For each $u$, sum over $v\ne0$ by integer maximum-radius shells in centered representatives. At radius $l$ there are at most $8l$ terms and $s(p)\ge2l/N$. Thus $N^{-2}\sum_{v\ne0}s(p)^{-2}\le C\log N$. For $v=0,u\ne0$ the identical shell bound in $u$ costs at most $C(\log N)/N^2$ after the full normalization. Consequently
$$
 \operatorname{Var}_{N^4}\bar W_f\le
       C\left(\frac{\log N}{b^2 R^2}+\frac{\chi_N+b^{-2}}{N^4}\right).
                                                                    \tag{11}
$$
The nonzero-mode term avoids multiplying every frequency by the worst scalar susceptibility.

Use $R=\lfloor V^{1/6}b^{1/6}\rfloor$ and $K_0=V^{1/3}b^{4/3}\asymp N b^{5/3}$. Under (10) the right side of (11) is $O(1/K_0)$. Replace $B/R^2$ throughout (2) and (9) by $C/K_0$. With $K=o(K_0)$ choose $a\to\infty$ slowly enough that $aK/K_0\to0$, for example $a=\sqrt{K_0/(1+K)}$. The quadratic term in (9) is $O((K/K_0)^2)$, the linear terms vanish and (7) is $o(1)$. This proves the same TV statement and hence the same entropy conclusion by §6.

For comparison, the set where $\chi_N>N^3/b^{5/3}$ inside any window $c\log N\le b\le C_0\log N$ has Lebesgue measure $O((\log N)^{5/3}/N^3)$. Indeed $\chi_N$ is the derivative of $N^{-4}\mathbb E\sum_f W_f$, whose range has length at most 12. This last measure statement only concerns the scalar input. It does not exclude an exceptional prescribed coefficient or supply the trace hypotheses.

## 6. Keeping rare likelihoods under control

For the rest of the proof use $K_s$ for the kernel of $Q^s$ on the spatial $2N$ cube and $z(s)$ for its trace. Let $r,p,v$ denote the three laws at any prefix length. We prove bounds uniform in that length.

For the full strip of length $m$, the ratio of the long to short densities is $(z(N)/z(L))K_{L-m}(x,y)/K_m(x,y)$ at strip endpoints $x,y$. Integrating its square against the short law cancels both short kernels. Passing through the common record channel gives
$$
          \mathbb E_p (r/p)^2
              \le z(N)z(2L-N)/z(L)^2=O(1).                        \tag{12}
$$
This is the [two-period comparison](WILSON_RECORD_UPPER.md#1-a-finite-comparison-for-one-strip). Its use here is possible because the two lists fit in the same half-period strip.

For the product comparison introduce two auxiliary slab laws. Write $t=2h$, $g=m-2t$, $d=L-m$ and let $x,y,u,w'$ be the successive boundary cuts of the two slabs. Write $d\omega_t$ for the unnormalized integral on a slab including its boundary cut measures, with kernel $K_t$ after integrating its interior. Relative to $d\omega_t(x,y)d\omega_t(u,w')$ the long joint density is
$$
                 K_g(y,u)K_d(w',x)/z(L).
$$
Set $f(x)=\sqrt{K_d(x,x)}$, $H=Q^t f$ and $Z_*=\int H^2\le z(d)$. Use the two densities
$$
             f(x)H(y)/Z_*,\qquad H(u)f(w')/Z_*
$$
relative to the respective slab integrals. They are normalized by symmetry of $Q$. All quantities are positive on the finite regulator. By $K_d(w',x)^2\le f(w')^2 f(x)^2$, the integral of the squared long joint density divided by this product is at most
$$
              \frac{Z_*^2}{z(L)^2}\int K_g(y,u)^2\,dy\,du
                =\frac{Z_*^2 z(2g)}{z(L)^2}.
$$
Indeed integration of $f(x)/H(y)$ in the first slab at fixed $y$ gives one, and likewise for $w'$ at fixed $u$ in the second. The factors $H$ handle the internal slab widths. The bound is uniform because $2g\ge3N/4$ and $d\ge N$.

Let $s_A,s_B$ be the images of these two auxiliary laws under the record channels. Conditional Jensen preserves the square bound for $r/(s_A s_B)$ under $s_A s_B$. Since $v=r_A r_B$, Hölder under $r$ gives
$$
 \mathbb E_r(r/v)^{1/3}
   \le \left(\mathbb E_r\frac{r}{s_A s_B}\right)^{1/3}
        \left(\mathbb E_{r_A}\frac{s_A}{r_A}\right)^{1/3}
        \left(\mathbb E_{r_B}\frac{s_B}{r_B}\right)^{1/3}
   \le \left(\frac{Z_*^2 z(2g)}{z(L)^2}\right)^{1/3}.             \tag{13}
$$
In particular, the last bound uses a fractional moment relative to the actual marginal product even if the auxiliary marginals differ from it.

For $q=p$ or $v$, let $u=r/q$. Equations (12) and (13) bound $\mathbb E_q u^{4/3}$ uniformly. By §5, $\mathbb E_q|u-1|\to0$. To pass to entropy, on $0\le u\le A$ the function $|u\log u|$ is bounded by $C_A|u-1|$, with $0\log 0=0$. On $u>A>1$ use $u^{4/3}\sup_{s>A}(\log s)/s^{1/3}$. First take the mesh limit, then $A\to\infty$. Thus $D(r\Vert q)\to0$ for both comparisons. This proves (1) and its sharper version.

## 7. What remains in the mass test

Keep the generated history law $J$ from [the fixed-strength test](WILSON_VARIATIONAL_SIGN_TEST.md#6-a-shorter-experiment-and-a-bound-on-both-ends-of-the-sum) with alternating lists and separate long-ring predictions. The answer to each trial is drawn from the normalized geometric mean of the two sign laws. The number $a_t\in[0,1]$ is their affinity before trial $t$. Use all previous signs for conditioning. With $n_*=\lceil 2^{22}(1+b)4M\rceil$, replace the charged loss by
$$
       B_1=\mathbb E_J\left[1-\prod_{2j_1<t\le 2n_*} a_t\right].
$$
The difference from the untruncated expectation lies between zero and $1-\mathcal A(p_{j_1},v_{j_1})=o(1)$ by the prefix product identity. For genuine long-ring data the sum of the two conditional divergences through $j_1$ is exactly $\mathcal C_{L,j_1}=o(1)$. Thus either of the following **open estimates** would still suffice at one admissible physical size under the inputs above.

* The upper limit of $B_1$ is at most $0.04082$.
* The upper limit of the [genuine squared prediction sum](WILSON_VARIATIONAL_SIGN_TEST.md#5-a-version-evaluated-only-on-genuine-wilson-samples) with strength $1/2$, alternating lists and $2j_1<t\le2n_*$ is at most $1/16$.

With the earlier transfer, common-coefficient and reconstruction hypotheses, either would imply selected mass at least $0.01645/P$. The first bound on $j_1$ changes the lower endpoint from order $N^{9/4}\log N$ to order $N^{5/2}\log N$. The upper endpoint is still of order $N^3(\log N)^2$. Neither the trace comparison nor the estimates here control the required constant in this remaining range. They supply no continuum construction.

For the next range, [the three six-link averages](WILSON_SIX_LINK_LABELS.md) give a necessary and sufficient condition for omitting the cost through $\lfloor V^{7/8}\rfloor$ rounds, under the additional inputs there. The [fixed-period argument](WILSON_LOOP_CONCENTRATION.md) gives that concentration under additional hypotheses and extends the range with the stronger pressure bound.

## 8. Verification

The [finite replay](scripts/check_wilson_sparse_slab_signs.py) checks 576 outcome probabilities and 288 affine identities, including repeated links with equal and unequal coordinate choices. The signed quaternion units integrate the required Haar moments exactly because each site occurs at most three times in those patterns. It checks both likelihood comparisons on 72 two-state geometries with 1,152 boundary configurations, 36 transverse Fourier sums and the exponent balances. The [Lean audit](scripts/CheckWilsonSparseSlabSigns.lean) covers 16 finite deductions. The combined replay checks 124 deductions across eight files. The analytic bounds on the Wilson law, the inputs in §1 and the physical limits are outside the formal checks.

~~~sh
OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 -B -W error scripts/check_wilson_sparse_slab_signs.py | diff -u data/wilson_sparse_slab_signs.json -
OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 -B -W error scripts/check_wilson_sparse_slab_signs.py --lean
~~~
