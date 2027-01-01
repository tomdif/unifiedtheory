# Two sign lists and a bounded test of the Wilson thermal trace

30 December 2026 (New York) · Proof for review · [Slab screening](WILSON_PAIRED_SLAB_INFORMATION.md) · [Two periods](WILSON_RECORD_UPPER.md) · [Cyclic test](WILSON_CYCLIC_SIGN_TEST.md) · [Probability test](WILSON_LATE_RECORD_BOUND.md) · [Finite checks](scripts/check_wilson_variational_sign_test.py) · [Record](data/wilson_variational_sign_test.json) · [Lean](UnifiedTheory/Audit/WilsonVariationalSignTest.lean)

**Uniform slab version.** [The fixed-strength test in §6](#6-a-shorter-experiment-and-a-bound-on-both-ends-of-the-sum) uses $O(N^3(\log N)^2)$ observations in each of two slabs. It removes the early cost and bounds the information left after the last round. The required constant in between is open.

**Later improvement.** Under the additional cube covariance and rough trace inputs, [the sparse slab estimate](WILSON_SPARSE_SLAB_SIGNS.md) allows §6 to omit the cost of a factor of order $N^{1/4}$ more initial rounds. Both the bounded loss and the sum of divergences admit this change. The first part of §6 below retains the shorter estimate with fewer assumptions.

**Further conditional test.** [Three spatial loop averages](WILSON_SIX_LINK_LABELS.md) characterize vanishing initial cost through $\lfloor V^{7/8}\rfloor$ under the indicated transfer, pressure and trace assumptions. [The normal mixture formula](WILSON_SIX_LINK_LABELS.md#9-consequences-for-the-proof) also allows positive initial loss. With additional fixed-period input the [one-slice concentration estimate](WILSON_LOOP_CONCENTRATION.md#3-from-increments-to-concentration) follows. The later loss bound remains open.

**Directed version.** The [one-step test](WILSON_ONE_STEP_SIGN_RECORD.md) uses $O(N^3\log N)$ directed measurements per slab and admits a [common conditional simulation](WILSON_SLAB_REGENERATION.md) for the full slab fields. The [joint sector calculation](WILSON_SHIFTED_SECTORS.md#5-what-this-changes-for-the-sign-test) allows $.04540$ for the exact affinity deficit in that test.

## 1. The experiment and the open estimate

Use the ordinary periodic $SU(2)$ Wilson rectangle with spatial sides $2N$, time period $N$ divisible by four and coefficient $b\asymp\log N$. Write $Y(j)=\log z(j)$ with $z(j)={\rm Tr}\,Q^j$ for the positive transfer in Perron units on this spatial cube, with all sectors included. Use [the sign lists and parameters](WILSON_PAIRED_SLAB_INFORMATION.md#1-one-average-that-retains-the-physical-information) including $h=\lceil128\log N\rceil$, $\rho=(4+\log N)^{-1/2}$ and $n=\lceil 2^{20}(1+b)d_s/\rho^2\rceil$, $d_s=4(2N)^3(8h+3)$. Take $h\le N/32$. There are two changes.

* Put $m=N/2$. Use the slabs $[0,2h]$ and $[m-2h,m]$ including their boundary cuts. The center separation is $d=m-2h$. The facing edges are separated by $g=m-4h$.
* Use **all** the trials. Read the first list $A$ and then the second list $B$. Every index is uniform and independent of preceding data. A sign has conditional mean $\rho U_e$ given its queried real link coordinate $U_e$.

Let $p$ denote the joint law of the two lists on this short ring. Choose any two separate prediction rules for the lists, using only the history of their own list and the fresh index. Each predicts a coordinate in $[-1,1]$. Together with uniform indices and signs of mean $\rho$ times the predictions these rules define a product law $v=v_A\otimes v_B$. A useful explicit choice uses the same spatial cube and coefficient with **time period $L=N^2$**. For each list separately use the conditional field mean on that longer ring, ignoring the other list. This only specifies predictions at finite mesh, with no physical limit on the auxiliary long ring required.

Generate a new history, using the usual fresh indices. At trial $t$ let $u_t$ be the conditional field mean on the short ring given the whole history so far and the next index, and $v_t$ the separate prediction. Sample the next sign $s=\pm1$ with probability proportional to
$$
           \sqrt{(1+s\rho u_t)(1+s\rho v_t)} .
$$
These are two computable weights at the current prefix. Denote the resulting law by $J$. The forecasts are evaluated on **this same prefix**. Define
$$
       T=\frac{\rho^2}{4}\sum_{t=1}^{2n}(u_t-v_t)^2,\qquad
       B_J=\mathbb E_J[1-e^{-T/2}] .
$$
The loss is bounded by one on every history. The forward implication below works with **any** such separate rules, including the short-ring marginals. With those marginal rules only the second list contributes.

A sufficient **open estimate** under the physical and common-coefficient quantifiers in [the slab result §6](WILSON_PAIRED_SLAB_INFORMATION.md#6-the-conditional-mass-implication) at one fixed admissible length $P$ is
$$
                   \boxed{\limsup_{\rm mesh} B_J\le0.04082.}       \tag{1}
$$
For example $\limsup_{\rm mesh}\Pr_J(T>1/65)\le1/30$ would suffice, since $1-e^{-T/2}\le T/2$ and $1/30+(29/30)/130<0.04082$. The sampling law and cost differ from [the four-copy test](WILSON_CYCLIC_SIGN_TEST.md). No implication between their tail bounds is assumed.

For the explicit longer-period predictions and bounded $Y(N/4)$ the estimate below gives
$$
          \boxed{B_J=1-z(N)^{-1/2}+O(1/\log N).}                  \tag{2}
$$
Thus the statistic measures just the trace needed in the amplification argument. The forward implication from (1) requires no bound on $Y(N/4)$. The approximation (2) alone gives no useful upper bound on the trace.

## 2. Pointwise comparison along the generated history

Write $\mathcal A=\sum_{a,b}\sqrt{p(a,b)v_A(a)v_B(b)}$ for affinity. At a prefix with its next index let $a_t$ be the sum of the two weights in §1 divided by two. The common index law cancels and the normalized sign channel is exactly the one in §1. Multiplication of conditional probabilities gives
$$
                    \mathcal A=\mathbb E_J\prod_{t=1}^{2n} a_t .
$$
Put $x_t=\rho^2(u_t-v_t)^2/4\le\rho^2$. By [the sign inequality (5)](WILSON_CYCLIC_SIGN_TEST.md#3-a-positive-sum-of-coordinate-prediction-errors),
$$
   x_t\le 2(1-a_t)\le x_t/(1-\rho^2),\qquad
   x_t\le-2\log a_t\le k x_t,\qquad k=(1-3\rho^2/2)^{-1}.
$$
Indeed $-\log a_t\le(1-a_t)/a_t$ and $(1-\rho^2)a_t\ge1-3\rho^2/2$. Hence
$$
   \mathbb E_J e^{-kT/2}\le\mathcal A\le1-B_J
                   \le\mathcal A+(k-1).                             \tag{3}
$$
The last inequality follows from $e^{-x}-e^{-kx}\le(k-1)xe^{-x}\le k-1$ for $x\ge0$. This has no error growing with the number of observations. The exact bounded loss $1-\prod_t a_t$ can also replace $1-e^{-T/2}$ throughout, removing the $k-1$ error.

## 3. From a product comparison to the short trace

For the short-ring law $p$, decode each central cut from its own list using its posterior. This is a separate random map on each side. The [screening proof](WILSON_PAIRED_SLAB_INFORMATION.md#4-screening-by-observations-in-just-one-slab) uses only the location of the exterior of a single slab. Thus the mean conditional TV error is still $\Delta\le CN^3 2^{-h}$ per side. The two slabs are disjoint and the other record is generated by exterior links and independent seeds. As in [the two-decoder proof](WILSON_CYCLIC_SIGN_TEST.md#2-what-the-assignment-measures), the joint output law is within $2\Delta$ in TV of the exact two cuts.

Apply those same maps to $v$. Its output remains a product, with marginal square root densities $f_1,f_2$ of unit norm relative to spatial Haar. Passing through the maps increases affinity by Cauchy–Schwarz. Replacing the decoded short-ring law by the exact cuts moves its square root by at most $2\sqrt\Delta$ in $L^2$. The exact cut density is $K_d(x,y)K_{N-d}(x,y)/z(N)$, where $K_j$ is the kernel of $Q^j$. Even at unequal arc lengths,
$$
 \left(\int f_1(x)\sqrt{K_d(x,y)K_{N-d}(x,y)}\,f_2(y)\,dx\,dy\right)^2
 \le \langle f_1,Q^d f_2\rangle\langle f_1,Q^{N-d} f_2\rangle\le1 .
$$
Use Cauchy–Schwarz with the nonnegative weight $f_1(x)f_2(y)$, then the two operator norms. Consequently
$$
               1-B_J\le z(N)^{-1/2}+2\sqrt\Delta+k-1 .             \tag{4}
$$
No comparison of neighboring-clock traces was needed for this direction.

If (1) holds, the lower limit of $z(N)^{-1/2}$ is at least $1-0.04082$. Since $(1-0.04082)^2(1+0.08698)>1$, eventually $z(N)-1<0.08698$. With [the half-period amplification](WILSON_HALF_SHIFT_AMPLIFICATION.md#1-one-ordinary-trace-at-one-length) at $s_0=2N,a_0=N$ and [the stated transfer to the selected theory](WILSON_PAIRED_SLAB_INFORMATION.md#6-the-conditional-mass-implication), the conditional lower bound on the selected mass is $0.01645/P$.

## 4. Why the longer-period choice is accurate

Take any integer $L\ge2N$. Let $r$ denote the true joint list law in period $L$ and set $v=r_A\otimes r_B$. Put
$$
 \mathcal C_L=D(r\Vert p)+I_r(A;B),\qquad
 E_L=\left(\frac{32h}{N}+\frac{2N}{L}\right)Y(N/4).
$$
Jensen's inequality under $r$ applied to $\log(\sqrt{pv}/r)$ gives $-2\log\mathcal A\le\mathcal C_L$. All record probabilities are positive. We show the finite bounds
$$
 \boxed{\displaystyle
        e^{-(Y(N)+E_L)/2}\le e^{-\mathcal C_L/2}\le\mathcal A
                      \le z(N)^{-1/2}+2\sqrt\Delta .}              \tag{5}
$$
The right side was proved in §3. For the left side use the elapsed time **from the beginning of the first slab to the end of the second**, precisely $m$. This placement keeps both lists inside the strip used by [the two-period identity](WILSON_RECORD_UPPER.md#1-a-finite-comparison-for-one-strip).

Write $H_j=\mathbb E_L\log K_j(X_0,X_j)$ in the longer ring. The law of the strip $[0,m]$ has the same conditional bridge given its endpoints in each period. The ratio of the long density to the short density is $z(N)K_{L-m}(X_0,X_m)/(z(L)K_m(X_0,X_m))$. Data processing to the lists gives
$$
       D(r\Vert p)\le Y(N)-Y(L)+H_{L-m}-H_m .
$$
In the long ring the gaps between the complete slabs $F,G$ have lengths $g$ and $L-m$. In each separate marginal the omitted arc has length $L-2h$. Multiplying their kernel weights as in [the slab identity (8)](WILSON_PAIRED_SLAB_INFORMATION.md#5-how-much-extra-information-is-in-the-slabs),
$$
       I_r(A;B)\le I_L(F;G)=Y(L)+H_g+H_{L-m}-2H_{L-2h}.
$$
Adding cancels $Y(L)$ exactly. The excess over $Y(N)$ is bounded by
$$
                 (H_g-H_m)+2(H_{L-m}-H_{L-2h}).
$$
The differences $H_j-H_{j+1}$ are nonnegative and nonincreasing, with $H_{N/4}-H_L\le Y(N/4)$ by [the bridge calculation](WILSON_PAIRED_SLAB_INFORMATION.md#5-how-much-extra-information-is-in-the-slabs). At $g$ the difference is at most $8Y(N/4)/N$ since $g-N/4\ge N/8$. At $L-m$ it is at most $2Y(N/4)/L$ since $L-m-N/4\ge L/2$. Summing over the two displacements gives $E_L$. This proves (5).

For $L=N^2$ and bounded $Y(N/4)$ the excess is $O((\log N)/N)$. Combining (3) and (5) proves (2), and for the exact product loss the error improves to $O((\log N)/N+\sqrt\Delta)$. This comparison also explains why one can optimize the separate rules. No product choice can exceed the affinity ceiling in (5), and the longer-period marginals attain it up to a vanishing additive error under the stated bound.

## 5. A version evaluated only on genuine Wilson samples

The law $J$ is synthetic. There is also a positive sum using only joint histories drawn from the long ring. On those histories let $w_t$ be the long-ring conditional field prediction given the entire prefix and the fresh index. Keep $u_t$ from the short ring and $v_t$ from the separate long-ring marginals. Put
$$
 \mathcal D_L=\frac{\rho^2}{2}\sum_{t=1}^{2n}\mathbb E_r
             \left[(w_t-u_t)^2+(w_t-v_t)^2\right].
$$
The second difference is zero throughout list $A$. The chain rule for $D(r\Vert p)+D(r\Vert v)$ compares two pairs of binary forecasts at each step, with the index laws cancelling. For sign means $x,y\in[-\rho,\rho]$ their divergence is the first-order Taylor remainder at $y$ of the [negative binary entropy](WILSON_PAIRED_SLAB_INFORMATION.md#2-two-applications-of-the-chain-rule), with second derivative between one and $(1-\rho^2)^{-1}$. Hence
$$
       \mathcal D_L\le\mathcal C_L\le\mathcal D_L/(1-\rho^2).
$$
With (5) this gives $\mathcal D_{N^2}=Y(N)+O(1/\log N)$ for bounded $Y(N/4)$. Even without that assumption, $\limsup\mathcal D_L\le1/12$ suffices for the same conditional mass result, since $e^{1/12}-1<0.08698$. This follows directly from (5) and the upper bound on $\mathcal C_L$.

The open step is a Wilson-specific upper bound, for instance (1) or this last bound on $\mathcal D_L$. Neither a finite sign identity nor boundedness of the earlier trace supplies the required constant. No nontrivial continuum limit has been constructed here.

## 6. A shorter experiment and a bound on both ends of the sum

Use fixed strength $\rho=1/2$ and interleave the two lists in rounds, one trial from each. Each list then needs only
$$
     n_*=\lceil2^{22}(1+b)d_s\rceil=O(N^3(\log N)^2)
$$
trials for [the screening proof](WILSON_PAIRED_SLAB_INFORMATION.md#4-screening-by-observations-in-just-one-slab). Indeed that proof uses $n\rho^2/d_s\ge 2^{20}(1+b)$. The law of the completed genuine lists is independent of the order of revelation. Use $L=N^2$ and its marginal prediction rules. In (3) the exact product identity still holds for the new order and strength, and (5) is unchanged. The $k-1$ approximation in (3) no longer vanishes, so retain the exact product.

Put $V=(2N)^3(2h+1)$ and $j_*=\lfloor d_s V^{-1/4}(1+b)^{1/4}\rfloor$. Run the whole experiment, retaining all earlier results for the forecasts. Charge only the subsequent rounds. With $a_t$ as in §2, put
$$
     B_*=\mathbb E_J\left[1-\prod_{2j_*<t\le 2n_*} a_t\right].
$$
A sufficient **open estimate** is
$$
                    \boxed{\limsup_{\rm mesh} B_*\le0.04082 .}    \tag{6}
$$
The same conclusion follows if the sum of $x_t$ over that window exceeds $1/104$ with upper limiting probability at most $1/30$ under $J$. Indeed $k=8/5$ and $k/104=1/65$ in §2. The calibration at bounded $Y(N/4)$ is $B_*=1-z(N)^{-1/2}+O(1/\log N)$. To justify these claims we bound the omitted part under the actual Wilson hypotheses.

### The early rounds

For any number of rounds $j$, let $p_j,r_j,v_j$ denote the corresponding record laws of §4 with the new sign strength, and $\mathcal C_{L,j}=D(r_j\Vert p_j)+D(r_j\Vert v_j)$. For $j/V$ sufficiently small and $b\le N$,
$$
                \mathcal C_{L,j}\le C V(j/V)^4/(1+b)^2.            \tag{7}
$$
Here the comparison includes the change of period. In particular the cost through $j_*$ is $O((1+b)^{-1})$.

Condition on both designs and couple the orbits of two candidate laws by independent draws. Relative entropy is jointly convex, by the log-sum inequality, so it suffices to bound the average divergence of the two conditional response laws. Conditional on each orbit the signs are generated by independent Haar rotations at vertices and private coins. The same construction works for the independent marginal law using independent orbits in the two slabs. Since the slabs have disjoint vertices, these conditional response laws factor over components of sampled links joined when they share a vertex. A forest has the same response law at both periods, including repeated measurements.

For a component of $k<N$ trials, rotate each representative separately to identity on a spanning tree. Let $D_1,D_2$ be the sums of its link distances from identity, with repetitions, in the resulting gauges. Use as reference the response law at all identity links with fresh site rotations. The [tree and chord calculation](WILSON_PAIRED_SLAB_INFORMATION.md#3-removing-the-early-rows-and-columns) gives $\mathbb E D_i^4\le C k^{12}/(1+b)^2$ from [the Wilson face moment](WILSON_FACE_LAPLACE_ORDER.md#1-bound) on each rectangle. For each sign outcome, the two density ratios $a,b'$ relative to the reference satisfy $|\log a|\le D_1$, $|\log b'|\le D_2$. When both sums are at most one, the cancellation of the linear rotation term there gives $|a-1|\le 2D_1^2$, $|b'-1|\le 2D_2^2$. Thus
$$
            (a-b')^2/b'\le 8e(D_1^4+D_2^4).
$$
This bounds the component divergence by integrating the chi-squared estimate. When either sum exceeds one, the log ratio bound gives at most $D_1+D_2\le2(D_1^4+D_2^4)$. For $k\ge N$ the sign probability bounds give $k\log 3$ directly.

In each slab the expected number of size-$k$ components is at most $C V(C'j/V)^k/k^2$ for $k\ge2$ by the same spanning tree count without thinning. Sum from $k=4$, the smallest possible cycle, absorbing the exponential tail from $N$ as in the slab calculation. This proves (7) for each divergence and hence their sum. More generally the early cost vanishes for $j=o(V^{3/4}\sqrt{1+b})$ in the refining regime.

Write $a_{\rm early},a_{\rm late}$ for the two consecutive products of sign affinities. The normalized sign rule up to $2j_*$ is the rule for the prefix experiment, because future responses integrate to one under each input law. Consequently
$$
 \begin{aligned}
  0\le(1-\mathcal A)-B_*&=\mathbb E_J[(1-a_{\rm early})a_{\rm late}]\\
        &\le 1-\mathcal A(p_{j_*},v_{j_*})
           \le \mathcal C_{L,j_*}/2 .
 \end{aligned}
$$
Use Jensen as in §4 and $1-e^{-x}\le x$. This proves the implication from (6) by the right side of (5), and the claimed calibration by both sides. The early bound uses no earlier trace hypothesis.

### The remaining cost after the terminal round

For any finite $M\ge n_*$ the full-strip bound of §4 gives $\mathcal C_{L,M}\le Y(N)+E_L$. The decoder at $n_*$ and (5) give the lower bound $\mathcal C_{L,n_*}\ge Y(N)-2\log(1+2e^{Y(N)/2}\sqrt\Delta)$. By the chain rule,
$$
  0\le\mathcal C_{L,M}-\mathcal C_{L,n_*}
       \le E_L+2\log(1+2e^{Y(N)/2}\sqrt\Delta).
$$
Thus at bounded $Y(N/4)$ even arbitrarily many additional observations have vanishing total expected divergence, uniformly in $M$. Together with (7) this confines the contribution of order one to the specified window. It leaves its value open.

For an alternative using genuine long-ring histories, use $\mathcal D_L$ of §5 with the new order and strength, summing only over $2j_*<t\le2n_*$. An upper limit of $1/16$ for this restricted sum suffices. The Taylor comparison now costs $4/3$, so this gives an upper limit of $1/12$ for $\mathcal C_{L,n_*}$ after adding the vanishing early part. This implication also needs no earlier trace bound.

## 7. Verification

The [finite replay](scripts/check_wilson_variational_sign_test.py) uses two-state symmetric transfers with two different nonuniform Perron vectors. In 24 geometries it sums the four slab boundaries directly and checks the cancellation, remainder and exact-cut affinity. It separately uses noisy central spins to test the normalized sign rule on 96 trees with 15,360 leaves, in both block and alternating orders. The two evaluations of affinity and the strip identity agree to within $10^{-34}$. These are tests of finite identities with small transfers. They supply no Wilson tail estimate.

The [Lean audit](scripts/CheckWilsonVariationalSignTest.lean) checks 19 algebraic and logarithmic deductions. The combined replay covers 95 deductions in six files. The operator, probability, Wilson screening and continuum arguments still require review.

~~~sh
OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 -B -W error scripts/check_wilson_variational_sign_test.py | diff -u data/wilson_variational_sign_test.json -
OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 -B -W error scripts/check_wilson_variational_sign_test.py --lean
~~~
