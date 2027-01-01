# Reading two distant Wilson slabs with weak signs

30 December 2026 (New York) · Proof for review · [Why change the cost](WILSON_GAUGE_PROBE_COST.md) · [Heat comparison](WILSON_TWO_HEAT_TIMES.md) · [Rectangle test](WILSON_RANDOM_LINK_INFORMATION.md) · [Checks](scripts/check_wilson_paired_slab_information.py) · [Record](data/wilson_paired_slab_information.json) · [Lean](UnifiedTheory/Audit/WilsonPairedSlabInformation.lean)

**Follow-up.** Moving the slabs just inside one half-period gives a [direct test of the thermal trace](WILSON_VARIATIONAL_SIGN_TEST.md). Its [fixed-strength version](WILSON_VARIATIONAL_SIGN_TEST.md#6-a-shorter-experiment-and-a-bound-on-both-ends-of-the-sum) needs a factor of order $\log N$ fewer signs.

## 1. One average that retains the physical information

Use the ordinary four-dimensional periodic $SU(2)$ Wilson law with time length $N$ divisible by four, three spatial periods $2N$, coefficient $b$ multiplying the plaquette half-trace, and $b\asymp\log N$ in the refining application. Keep all sectors. Let $X,X'$ be the complete spatial cuts at times $0,N/2$. Write $Q$ for the spatial transfer in Perron units and $Y(t)=\log{\rm Tr}\,Q^t$. Information is in nats.

Take the two slabs of all links with both endpoints within time distance $h=\lceil128\log N\rceil$ of the respective cuts. Assume $h<N/16$ and $N$ large. Write
$$
  V=(2N)^3(2h+1),\quad M=(2N)^3(8h+3),\quad d_s=4M,\quad
  \rho=(4+\log N)^{-1/2},\qquad
  n=\lceil 2^{20}(1+b)d_s/\rho^2\rceil .
$$
Here $V$ counts sites and $M$ counts positive links in one slab. At each trial in a slab draw a uniform real coordinate of one of its unit quaternions, with replacement, and report a sign of mean $\rho$ times that coordinate. Conditional on the original field the two experiments use independent randomness, also across trials. Write $A_i,B_j$ for the two lists of indices and answers through $i,j$ trials respectively. All signs refer to the same original field.

For a fixed $0\le i,j<n$ choose fresh, independent uniform coordinate indices $e,f$ in the respective slabs. Define
$$
 C_{ij}(e,f)={\rm Cov}(U_e,U_f\mid A_i,B_j,e,f),\qquad
 \mathcal R[l,n)=\rho^4\sum_{l\le i,j<n}\mathbb E C_{ij}(e,f)^2 ,
$$
where $U_e,U_f$ are real field coordinates. Equivalently choose $i,j$ independently uniformly among $l,\ldots,n-1$ and multiply the mean square by $\rho^4(n-l)^2$. There is no supremum over directions, observation sequences or observables. The two lists cover only the indicated thin slabs. This differs from [the two-heat-time formula](WILSON_TWO_HEAT_TIMES.md#1-an-exact-mean-square-with-no-optimal-predictor-to-choose) in using finite binary records and ordinary coordinate covariances.

Set $l=\lfloor d_s V^{-1/4}(1+b)^{1/4}/\rho^2\rfloor$. The bounds proved below are
$$
 \boxed{\displaystyle
 I(X;X')-O((1+b)^{-1})-o(1)
 \ \le\ \frac{\mathcal R[l,n)}{2(1-\rho^2)^2},
 \qquad
 \frac{\mathcal R[l,n)}2
       \le I(X;X')+\frac{32h}N\,Y(N/4).}                            \tag{1}
$$
The first $o(1)$ is a polynomially small terminal error. No earlier trace bound is needed on that side. Consequently if $Y(N/4)$ stays bounded, then
$$
                \mathcal R[l,n)=2 I(X;X')+o(1).                    \tag{2}
$$
Under that assumption this proves the root mean square is $O(1/(V(1+b)))$, or $O(N^{-3}(\log N)^{-2})$ for the chosen scales. A small constant is still needed. In particular, a sufficient **open estimate** at one fixed admissible physical length, with the common-coefficient and uniformity conditions in §6, is
$$
                      \boxed{\limsup_{\rm mesh}\mathcal R[l,n)
                                      \le 1/6.}                     \tag{3}
$$
The reason for the number is $\exp(1/12)-1<0.08698$. The target permits positive information in the continuum. It avoids [the excess cost of the operator bound](WILSON_GAUGE_PROBE_COST.md#1-correction-to-the-fixed-margin-proposal).

## 2. Two applications of the chain rule

For independent next indices, conditioning on the two histories and these indices, let $S,T$ be the two new signs. The conditional covariance is $\rho^2 C_{ij}(e,f)$. Expanding first in the first record and then in the second gives exactly
$$
       I(A_n;B_n)=\sum_{0\le i,j<n}
               I(S_{i+1};T_{j+1}\mid A_i,B_j,e_{i+1},f_{j+1}).
$$
The next indices are independent of the field, each other and the preceding histories. The same identity holds for any rectangle of prefix lengths starting at zero.

For any joint law of two signs with individual and conditional means in $[-\rho,\rho]$, use the convex negative entropy
$$
   F(x)=\tfrac{1+x}{2}\log\tfrac{1+x}{2}+
         \tfrac{1-x}{2}\log\tfrac{1-x}{2},\qquad F''(x)=1/(1-x^2).
$$
Then $I(S;T)=\mathbb E F(\mathbb E[S\mid T])-F(\mathbb E S)$. Since a function of $T$ is affine on its two values,
$$
 {\rm Var}(\mathbb E[S\mid T])=\frac{{\rm Cov}(S,T)^2}{1-(\mathbb E T)^2}.
$$
The required mean bounds hold for these new signs even after observing the other one, by conditional independence given the field. Taylor's formula proves
$$
 \frac12\rho^4\mathbb E C_{ij}^2
   \le I(S_{i+1};T_{j+1}\mid A_i,B_j,e_{i+1},f_{j+1})
   \le \frac{\rho^4}{2(1-\rho^2)^2}\mathbb E C_{ij}^2 .             \tag{4}
$$
This is a positive double sum. The total of the terms outside $[l,n)^2$ is bounded by $I(A_l;B_n)+I(A_n;B_l)$, charging the overlap twice. The weak amplitude makes both constants in (4) asymptotically equal.

## 3. Removing the early rows and columns

Let $O$ be the whole gauge orbit. Conditional on $O$, independent Haar rotations at the vertices generate a representative of the field. The two slabs have disjoint vertex sets. Thus their lists are conditionally independent given $O$, and $I(A_l;B_n)\le I(A_l;O)$. We show for $x=l\rho^2/V$ sufficiently small and $b\le N$ that
$$
                I(A_l;O)\le C V x^4/(1+b)^2 .                      \tag{5}
$$
The same applies to $B_l$, including against the *entire* opposite record. At the chosen $l$ this costs $O((1+b)^{-1})$.

### Thinning a weak sign for information bounds

First condition on the design. Make a sign $D$ of mean $U_e/2$ given the field, and pass it through independent sign noise of mean $a=2\rho$. The result is the required sign. For any message and any other evidence, provided the added noise is independent of all these and $D$, the conditional information of this result about the message is at most $a^2$ times the conditional information of $D$. In fact $x\mapsto a^2F(x)-F(ax)$ is convex since $F''(x)\ge F''(ax)$ on $[-1,1]$ in the interior. Apply Jensen to the conditional mean of $D$ given message and evidence, averaging out the message. Endpoints follow by continuity.

Replace this noisy sign by $D$ with probability $a^2$ and by an erasure otherwise, revealing the independent erasure flag. This can only increase the information of the entire list about $O$, by conditioning on the other entries. Repeat one coordinate at a time, using private coins. The surviving design is an independent thinning with probability $p=4\rho^2$, and the retained signs have means $U_e/2$. The flags and indices alone carry no orbit information.

### Counting the retained components

Here are details of the [dilute information argument](WILSON_DILUTE_INFORMATION.md#2-why-a-short-connected-component-costs-two-inverse-powers) on the rectangle with this thinning. Join retained trial positions when their positive links share a vertex, allowing repetitions. For $k\ge2$ the expected count of components of $k$ trials is at most
$$
         \binom lk p^k k^{k-2}(16/M)^{k-1}
                           \le C V(C' x)^k/k^2 .
$$
Expose a labelled spanning tree of the positions starting at its root. At most 16 of the $M$ links can meet any previous parent link. Use $M$ between $3V$ and $4V$ and $k!\ge(k/e)^k$. The signs on distinct components are independent conditional on the orbit and design, so their separate informations give an upper bound by entropy subadditivity. A component supported on a tree has independent Haar tree links conditional on the orbit, hence carries zero orbit information even with repeated probes. A cycle requires at least four trials.

For a component with $k<N$ rotate the field to identity on a spanning tree. Each off-tree chord from identity is bounded by the sum of at most $k^2$ plaquette chords by filling its fundamental cycle with adjacent coordinate swaps. No such cycle winds. The fourth moment of a chord is $O((1+b)^{-2})$ by [the rectangular face bound](WILSON_FACE_LAPLACE_ORDER.md#1-bound), so the sum $D$ of the $k$ link chords with multiplicities satisfies $\mathbb E D^4\le C k^{12}/(1+b)^2$ by the $L^4$ triangle inequality.

Compare the sign likelihood averaged over independent vertex rotations with the same likelihood at identity links. Before rotation averaging the ratio is a product of $1+t_i$ with $|t_i|$ at most the corresponding link chord, and absolute log ratio at most $D$. In the average weighted by the identity likelihood, common right multiplication of all site rotations leaves that weight invariant. Thus the linear term replaces each link deviation $v-1$ by $\operatorname{Re}v-1=-|v-1|^2/2$. Its magnitude after summation is at most $D^2/2$. For $D\le1$ the higher terms cost at most $e^D-1-D\le D^2$. The divergence is at most the chi-squared divergence, hence at most $4D^4$. For $D>1$ the log bound gives divergence at most $D\le D^4$. Expected divergence to this fixed reference bounds the information. For $k\ge N$ use $k\log 2$. Summation from $k=4$ proves (5), since for $C'x\le1/2$ the tail starting at $N$ absorbs the factor $(1+b)^2$. The design and thinning are independent of the original field throughout.

## 4. Screening by observations in just one slab

Let $E$ denote all links outside the first slab and use the first record alone. Write $\Delta$ for the mean TV between the conditional law of $X,E$ given $A_n$ and the product of its conditional marginals. We claim
$$
               \Delta\le C N^3 2^{-h}.                             \tag{6}
$$
The same estimate holds for the second slab. Here is the localization of [the paired binary proof](WILSON_BINARY_POSTERIOR.md#3-the-two-copy-cancellation) needed since the outside has **no observations**.

Take two independent posterior copies given $A_n$. In the slab estimate each coordinate by its empirical sign mean divided by $\rho$, with zero for missing counts. Let $\delta^2=1/(512(1+b))$. If a link estimate differs from its true unit quaternion by more than $\delta/2$, one of the four coordinates errs by more than $\delta/4$. Given field and indices a specified coordinate with count $m$ has failure probability at most $2\exp(-m\rho^2\delta^2/32)$ by the independent bounded signs. This includes zero counts. For $q$ distinct prescribed links, select a coordinate at each and average their joint estimate over the multinomial counts. Using $1-e^{-v}\ge v/2$ for $0\le v\le1$ gives at most
$$
    \left[8\exp\{-n\rho^2\delta^2/(64d_s)\}\right]^q
$$
for all to fail in a single copy, including the coordinate choices. Mark a slab link if the copies differ by more than $\delta$. Each such mark requires failure in one copy. Split witnesses between the two, use Cauchy–Schwarz and sum the assignments. The probability of marks on all $q$ links is at most $p_*^q$ with
$$
     p_*=2\sqrt8\exp\{-n\rho^2\delta^2/(128d_s)\}
                     \le2\sqrt8 e^{-16}<10^{-6}.
$$
The single-copy calculations use the original joint law of field and observations.

Treat every exterior link as marked deterministically. Include the entire star of any mark, consisting of that link and all links sharing a face with it, as a clique. On every face without marks the paired action log has oscillation at most $4b(6(\delta/2)^2+(\delta/2)^4)\le7/512$ under exchanges of the two copies on subsets of the face. Indeed expand the two products about their arithmetic midpoints. Only the terms of even degree in the half differences remain. Split each such face weight into its minimum over exchanges and the nonnegative difference from that minimum. Join the four links in the second case. Conditional on the pair these choices are independent with probabilities at most $7/512$ for the joining case. Every remaining face containing a mark is already included in a star. The paired single-link likelihoods are invariant. Exchanging copies on all components meeting $X$ when none meet $E$ preserves the augmented measure by this expansion. On that event it switches the copy at $X$ and fixes the other record $E$, proving that $\Delta$ is bounded by the connection probability.

Use link midpoint time distance. Each step through a face costs at most one tick and each star step at most two. A star centered outside can first be used only after reaching distance at least $h-1$ from the central cut. Take a shortest chain to the outside and stop just before any such star. This leaves at least $(h-1)/2$ paid steps, including when no exterior star is needed. Each designated clique occurs at most once on a shortest chain. Summing the costs of next vertices and witnesses gives at most
$$
                19\cdot18\,p_*+6\cdot3\,(7/512)<1/4.
$$
The factors for marks use their joint estimate, and the bound on the other choices is conditional on both copies. Summing the resulting geometric series from the $3(2N)^3$ central links gives (6).

**Converting the error into information.** Conditional on the record and on all links except $X$, the density of $X$ is the single-cut likelihood times the exponential of the incident Wilson action, normalized. Use the likelihood times Haar, normalized, as a common reference for fixed record. With $q_X=3(2N)^3$ there are at most $6 q_X$ incident faces. The density relative to this reference lies between $e^{-12b q_X}$ and $e^{12b q_X}$. Mixtures preserve these two bounds, in particular when retaining only $E$ or nothing further. Thus the log likelihood ratio between the conditional joint law and its conditional product has absolute value at most $24 b q_X$. For two laws $P,Q$ with absolute log ratio bounded by $K$,
$$
 D(P\Vert Q)\le D(P\Vert Q)+D(Q\Vert P)
                    \le 2K\,{\rm TV}(P,Q).
$$
Consequently $I(X;E\mid A_n)\le48 b q_X\Delta$. This comparison uses the full cut likelihood in the common reference, so even an extreme set of observed counts is allowed.

Two chain rules and data processing now give
$$
 \begin{aligned}
 I(X;X')&\le I(A_n;B_n)+I(X;X'\mid A_n)+I(A_n;X'\mid B_n)\\
         &\le I(A_n;B_n)+O(bN^6 2^{-h}).
 \end{aligned}                                                       \tag{7}
$$
The first conditional term uses the exterior of the first slab. For the second use the exterior of the second slab, which generates $A_n$ with independent coins. This proves the lower comparison of (1) by (4) and (5).

## 5. How much extra information is in the slabs

Use $m=N/2$ and, with $K_j$ the kernel of $Q^j$, write $H_j=\mathbb E\log K_j(X_0,X_j)$ in the period-$N$ ring, including the diagonal for $j=N$. Let $F,G$ denote the complete fields in the two slabs. The cyclic kernel formula gives
$$
 \begin{aligned}
 I(F;G)&=Y(N)+2H_{m-2h}-2H_{N-2h},\\
 I(X;X')&=Y(N)+2H_m-2H_N .
 \end{aligned}                                                       \tag{8}
$$
For the first identity each unobserved gap has length $m-2h$. In each marginal the complementary arc has length $N-2h$. The two internal slab weights cancel in the density ratio, including the half weights at the endpoints. The second identity uses zero-width slabs.

Here is the finite difference argument from [the transfer estimate (4)](WILSON_THERMAL_BOUND.md#6-consequence-for-the-weak-coupling-test). The values $d_j=H_j-H_{j+1}$ are nonincreasing. Indeed $H_j-2H_{j+1}+H_{j+2}$ is the conditional information of $X_1,X_{j+1}$ given the two outer cuts $X_0,X_{j+2}$ by the bridge formula, also at $j=N-2$ where the outer cuts coincide. Moreover for $1\le j<N$,
$$
              0\le H_j-H_N\le Y(j)-Y(N).
$$
For the lower bound compare the actual conditional law at lag $N-j$ to the Perron transition at that lag. Their average divergence equals $H_j-H_N$ since the two log Perron eigenfunction terms cancel by stationarity. For the upper bound use $K_j(x,y)\le\sqrt{K_j(x,x)K_j(y,y)}$ and nonnegative divergence of the actual cut density from the normalized $j$-diagonal. In particular $d_{N-1}\ge0$.

By data processing and (8), with $m-2h-N/4\ge N/8$,
$$
 \begin{aligned}
 I(A_n;B_n)-I(X;X') &\le I(F;G)-I(X;X')\\
     &\le4h\,d_{m-2h}
      \le\frac{4h[Y(N/4)-Y(N)]}{m-2h-N/4}
      \le 32h\,Y(N/4)/N .
 \end{aligned}
$$
This proves the upper comparison of (1). Also $I(X;X')\le2Y(m)-Y(N)$ by (8). In particular
$$
  2(1-\rho^2)^2\big(I(X;X')-O((1+b)^{-1}+b N^6 2^{-h})\big)
   \le\mathcal R[l,n)\le 2 I(X;X')+64hY(N/4)/N .                     \tag{9}
$$
So under a bounded rough trace the squared cost has an additive $O(1/\log N)$ calibration error. This controls the size of the entire intermediate sum, including data of small probability. The constant issue in (3) remains.

## 6. The conditional mass implication

For the two exact opposite cuts the square root of the joint density is $K_m/\sqrt{{\rm Tr}\,Q^N}$. Its pairing with the two unit square roots of the marginal densities is at most $e^{-Y(N)/2}$ by the operator norm. Jensen's inequality bounds the same affinity below by $e^{-I(X;X')/2}$. Consequently
$$
       Y(N)\le I(X;X')\le \frac{\mathcal R[l,n)}{2(1-\rho^2)^2}
                                      +O((1+b)^{-1}+bN^6 2^{-h}).
$$
If (3) holds, $\limsup_{\rm mesh}Y(N)\le1/12$. Since $e^{1/12}-1<0.08698$, the last $r_0=2$ row of [the half-shift implication](WILSON_HALF_SHIFT_AMPLIFICATION.md#1-one-ordinary-trace-at-one-length) with $s_0=2N,a_0=N$ applies eventually. Under that result the gap per fine tick is at least $0.03290/(2N)$ for all spatial rectangles with sides at least $2N$ at the same bare coefficient, with its stated thermal trace estimate for long clocks.

Fix one admissible $P$ with $N/D\to P$ for $D$ ticks per physical unit. Use the coefficient of each actual large reference volume on the $N$ by $(2N)^3$ rectangle, with the same reference and refinement quantifiers as in [the one-size test](WILSON_ONE_CUBE_SEED.md#5-scope-of-a-physical-conclusion). The estimate (3) is required on these families. With the half-shift calculation and [the reconstruction hypotheses](WILSON_LOCAL_TO_SELECTED.md#1-statement), this gives a selected mass at least $0.01645/P$. Indeed for a bounded reading of fixed physical width the long reflected clock is the reference period minus twice its width. At sufficiently large reference sides this is at least $2^{16}(2N)$ and the spatial periods are at most twice that clock. Apply the excited trace bound there as in [the signed spectral estimate](WILSON_ENTROPY_SEED.md#signed-spectral-mass), testing compact bands strictly below the stated floor.

An alternative smaller target $\limsup\mathcal R[l,n)\le 1/16$ gives $\limsup Y(N)\le 1/32$. The log purity loss $2Y(N)-Y(2N)$ on the spatial $2N$ cube is then at most $1/16$ in upper limit. Since $e^{-1/16}>0.9369$, [the entropy implication](WILSON_ENTROPY_SEED.md#1-results) gives selected mass at least $1/(60P)$ under its hypotheses without the half-shift improvement.

The only use of a bounded $Y(N/4)$ is to control the excess in the reverse comparison and obtain (2) and the stated order of the mean square. The forward test does not assume that bound. Neither the small constant (3) nor a continuum construction is proved here.

## 7. Verification

The [finite checks](scripts/check_wilson_paired_slab_information.py) sum 12,288 pairs of completed sign lists and 5,292 conditional information terms. Direct information and the chain rule sum agree to within $10^{-32}$. They also check 672 thinning cases and 18 periodic two-state slab laws. The [Lean audit](scripts/CheckWilsonPairedSlabInformation.lean) covers 16 scalar and finite-sum deductions. The slab screening proof, transfer identities, uniformity and limits require mathematical review. A [four-copy test](WILSON_CYCLIC_SIGN_TEST.md) uses the same records and replaces the small information target by a sufficient bound on the probability of a large prediction cost.

~~~sh
OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 -B -W error scripts/check_wilson_paired_slab_information.py | diff -u data/wilson_paired_slab_information.json -
OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 -B -W error scripts/check_wilson_paired_slab_information.py --lean
~~~
