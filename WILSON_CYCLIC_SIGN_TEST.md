# A fixed probability test using four Wilson samples

30 December 2026 (New York) · Proof for review · [Slab experiment](WILSON_PAIRED_SLAB_INFORMATION.md) · [Earlier two-way assignment](WILSON_LINK_REVEAL.md#11-stop-when-the-pins-are-distinguishable) · [Spectrum of two bands](WILSON_BAND_SPECTRUM.md) · [Checks](scripts/check_wilson_cyclic_sign_test.py) · [Record](data/wilson_cyclic_sign_test.json) · [Lean](UnifiedTheory/Audit/WilsonCyclicSignTest.lean)

**Follow-up.** [The two-period experiment](WILSON_VARIATIONAL_SIGN_TEST.md#6-a-shorter-experiment-and-a-bound-on-both-ends-of-the-sum) uses just two lists, fixed-strength signs and a separate prediction rule for each list. Its open loss estimate has a different sampling law.

## 1. The open estimate

Use the original Wilson $N$ by $(2N)^3$ rectangle and the [two independent weak sign lists](WILSON_PAIRED_SLAB_INFORMATION.md#1-one-average-that-retains-the-physical-information) with all the parameters there. In brief, the lists $A,B$ concern thin time slabs centered at $0,N/2$ respectively, $n$ is the length of each, and a sign on coordinate $e$ has conditional mean $\rho U_e$ with $\rho=(4+\log N)^{-1/2}$. Take $q$ independent pairs of lists from independent rings. The two hypotheses with equal prior probability are

* the original assignment, in which $A^i$ is paired with $B^i$,
* the cyclic assignment, in which $A^i$ is paired with $B^{i+1}$, indices modulo $q$.

Show all the $B$ lists. Show the $A$ trials one at a time in rounds, one trial per copy per round. Each new index is shown before its sign. Write $\pi_t$ for the current probability of the first hypothesis just before sign $t+1$, $W_t=2\sqrt{\pi_t(1-\pi_t)}$, and $m_t^+,m_t^-$ for the two conditional predictions of the next **field coordinate** under the respective hypotheses. They are ordinary one-ring conditional means, using the same $A$ prefix and queried coordinate, paired with either the first or second candidate $B$ list. The new index has the same law under both hypotheses. It has no effect on $\pi_t$. With $l$ as in the slab test define
$$
     T_q=\frac{\rho^2}{8}\sum_{ql\le t<qn}
                          W_t(m_t^+-m_t^-)^2 .
$$
All probabilities and means of this statistic are under the fair mixture, including the random designs. The posterior odds start at one and are multiplied at each sign $S$ by $(1+S\rho m_t^+)/(1+S\rho m_t^-)$. Thus neither the full-record likelihood nor a normalization of two different Wilson volumes is required to specify the statistic.

A sufficient **open** Wilson bound, on the common coefficients at one fixed physical size and through refinement as in [the slab test §6](WILSON_PAIRED_SLAB_INFORMATION.md#6-the-conditional-mass-implication), is
$$
        \boxed{\displaystyle
          \limsup_{\rm mesh}\Pr(T_4>1/4)\le 1/30 .}                \tag{1}
$$
A different sufficient bound is
$$
        \boxed{\displaystyle
          \limsup_{\rm mesh}\mathbb E T_4\le0.2836 .}             \tag{2}
$$
The fixed tolerance in (1) comes from a bound on the **remaining expected cost at a stopping time**. This avoids asking for a probability decaying with the mesh. An unconditional finite result is $\mathbb E T_q\le1$ for every $q$ and $\Pr(T_q>L)\le2e^{-L/2}$. These do not reach (1) or (2). The implication from either target uses the project's half-shift and reconstruction results, and would give a selected physical gap of at least $0.01645/P$. No nontrivial continuum construction is supplied by this criterion.

## 2. What the assignment measures

For a pair law $p$ write $M_p$ for the operator whose kernel is the pointwise square root of the joint density relative to a product reference. Its squared singular values $w_i$ sum to one. Put
$$
      F_q(p)=\operatorname{Tr}[(M_p M_p^*)^q]=\sum_i w_i^q .
$$
The affinity of the two assignments is exactly $F_q(p)$. Indeed integrating the geometric mean of their densities gives
$$
      \int\prod_{i=1}^q
              \sqrt{p(a_i,b_i)p(a_i,b_{i+1})}\,d\mathbf a\,d\mathbf b ,
$$
the cyclic trace. This generalizes [the two-way identity](WILSON_KLEIN_AFFINITY.md#2-conditioning-on-the-complete-walls). For the original opposite cuts $X,X'$ the root kernel is $Q^{N/2}/\sqrt{z(N)}$, where $Q$ is the Perron-normalized positive transfer and $z(j)={\rm Tr}(Q^j)$. Hence
$$
             F_q(X,X')=z(qN)/z(N)^q.                               \tag{3}
$$
A separate channel on each side increases affinity by conditional Cauchy–Schwarz. If a pair law changes by at most $\eta$ in TV, each assignment law changes by at most $q\eta$ by product telescoping. The square root vectors then move by at most $\sqrt{2q\eta}$ in norm, so $F_q$ changes by at most $2\sqrt{2q\eta}$.

Let $p_n$ be the joint law of $A_n,B_n$. Decode each middle cut by its posterior using only its own list, independently. The joint law of the two outputs is within $2\Delta$ in TV of the exact cuts, with $\Delta\le C N^3 2^{-h}$ from [the slab screening estimate (6)](WILSON_PAIRED_SLAB_INFORMATION.md#4-screening-by-observations-in-just-one-slab). To see this, first replace the first cut by the decoder given its own list, retaining both lists and the other cut. This costs at most $\Delta$ because the exterior generates the entire other side including its independent coins. In the resulting law the marginal of both lists and the second cut is unchanged. Replace that cut as well, with the same bound by data processing. Thus
$$
                F_q(X,X')\ge F_q(p_n)-4\sqrt{q\Delta}.             \tag{4}
$$
This direction needs no earlier trace.

There is also a reverse estimate. From the exact cuts sample the full slabs separately according to the law of each slab given its own cut. The divergence of the actual pair of slabs from this constructed pair is exactly $I(F;G)-I(X;X')$ by expanding the log ratio, since $F,G$ contain their respective middle cuts. This is at most $32hY(N/4)/N$ by [the slab displacement calculation](WILSON_PAIRED_SLAB_INFORMATION.md#5-how-much-extra-information-is-in-the-slabs). The squared root distance is at most the divergence by Jensen. On $q$ copies the divergence is $q$ times the original one, also after permuting the second entries. Passing to the sign records can only reduce the root distance. Hence
$$
       F_q(p_n)\ge F_q(X,X')-2\sqrt{32q hY(N/4)/N}.
$$
In particular for every fixed $q$ the two assignment affinities agree up to $o(1)$ under the bounded rough earlier trace.

## 3. A positive sum of coordinate prediction errors

The distribution of all $B$ lists is the same under either hypothesis. Under the fair mixture the expected value of $W_t$ is the current affinity, by Bayes' rule. Given the prefix and next index, the two candidate sign laws have means $u=\rho m_t^+$ and $v=\rho m_t^-$. Their affinity is
$$
       a_t=\tfrac12\big(\sqrt{(1+u)(1+v)}+
                              \sqrt{(1-u)(1-v)}\big).
$$
One step of Bayes' rule gives $\mathbb E[W_{t+1}\mid\mathcal F_t]=W_t a_t$, with $\mathcal F_t$ containing the next index. Use $W_{qn}$ for the final posterior overlap. Put $c_t=W_t(1-a_t)$. Then
$$
  \frac{(u-v)^2}{8}\le 1-a_t\le
                             \frac{(u-v)^2}{8(1-\rho^2)} .         \tag{5}
$$
Indeed the square-root vector of the two probabilities is a unit vector whose angle varies by half the change of $\arcsin u$. The upper bound follows from $1-\cos x\le x^2/2$ and the derivative of $\arcsin$. For the lower bound, TV is $|u-v|/2$ and is at most $\sqrt{2(1-a_t)}$ by Cauchy–Schwarz on the difference of squares.

Write $C_q=\sum_{ql\le t<qn}c_t$. Pointwise $(1-\rho^2)C_q\le T_q\le C_q$. Summing the conditional increments,
$$
       \mathbb E C_q=F_q(A_l,B_n)-F_q(p_n).
$$
The initial loss is small. For any pair law with information $I$, testing $M_p$ on the two square roots of its marginal densities gives norm at least $e^{-I/2}$ by Jensen. Thus $F_q\ge e^{-qI}$. Here $I(A_l;B_n)\le C/(1+b)$ by [the early-row calculation (5)](WILSON_PAIRED_SLAB_INFORMATION.md#3-removing-the-early-rows-and-columns). Therefore
$$
  1-F_q(X,X')\le\frac{\mathbb E T_q}{1-\rho^2}
                    +O(q/(1+b))+4\sqrt{q\Delta}.                   \tag{6}
$$
This holds at finite mesh with the stated asymptotic early estimate. With bounded $Y(N/4)$ and fixed $q$, the reverse estimate gives
$$
             \mathbb E T_q=1-z(qN)/z(N)^q+o(1).
$$
Thus the mean statistic measures the deficit of an actual thermal power sum. Even without a rough trace, $\mathbb E T_q\le1-F_q(p_n)\le1$.

## 4. Why a fixed probability is enough

At every stopping time $\sigma$ between $ql$ and $qn$ the remaining conditional expected sum of $c_t$ from $\sigma$ onward is
$$
                 W_\sigma-\mathbb E[W_{qn}\mid\mathcal F_\sigma]
                      \le W_\sigma\le1 .
$$
This follows by summing bounded conditional increments. The same upper bound of one holds for the remaining terms of $T_q$. Each summand $v_t$ is known **before** sign $t+1$ arrives, since the index is already shown. Stop immediately before the first term that would make the running sum exceed $L\ge0$. If there is no such term take $\sigma=qn$. This is a stopping time and $\{\sigma<qn\}=\{T_q>L\}$. The sum before $\sigma$ costs at most $\min(L,T_q)$. The remaining expected sum including the crossing term is at most one on an early stop. Thus
$$
       \boxed{\mathbb E T_q\le\mathbb E\min(L,T_q)+\Pr(T_q>L)
                                   \le L+\Pr(T_q>L).}              \tag{7}
$$
In particular (1) implies (2) since $1/4+1/30=17/60<0.2836$. The proof uses the fair posterior at the stop. Replacing the overlap weights by one could give a large unpaid cost on a small fraction of histories.

For a further uniform check, the nonnegative summands $v_t$ of $T_q$ are $\mathcal F_t$-measurable. For each $j\ge1$ the expected sum of $v_{i_1}\cdots v_{i_j}$ over $ql\le i_1\le\cdots\le i_j<qn$ is at most one. Condition on $\mathcal F_{i_{j-1}}$ for the innermost sum, using the remaining-cost estimate **including** the current term, and iterate. Hence $\mathbb E T_q^j\le j!$ and $\mathbb E e^{T_q/2}\le2$. The absolute tail estimate in §1 follows.

## 5. Why four copies and this threshold

Put $s=1/(1+0.08698)$. If a probability list has largest entry $p_0\le s$, then for $q\ge2$ its $q$th power sum is at most $s^q+(1-s)^q$. If $p_0\ge1/2$, merge all other entries and use monotonicity on $[1/2,1]$. Otherwise the sum is at most $2^{1-q}$ by bounding each $p_i^{q-1}$ separately. For $q=4$,
$$
      s^4+(1-s)^4 < 1-0.2836 < e^{-1/3}.
$$
Under (2), equation (6) puts the lower limiting fourth power sum of the exact cuts at least at $1-0.2836$. Thus eventually $1/z(N)>s$, giving $z(N)-1<0.08698$. This proves the claimed implication by [the rectangle criterion](WILSON_PAIRED_SLAB_INFORMATION.md#6-the-conditional-mass-implication).

The earlier small-constant estimate $\limsup\mathcal R[l,n)\le1/6$ implies (2) by $F_4(p_n)\ge e^{-4I(A_n;B_n)}$ and (4)–(5) of the slab calculation. Indeed its upper limit for the information is $1/12$. For $q=2,3$ the corresponding bound $e^{-q/12}$ is below $s^q+(1-s)^q$. Four is the first integer for which this comparison has slack. A bound on the **mean** alone need not yield (1).

In general proof of $\limsup\mathbb E T_q<1-s^q-(1-s)^q$ at any fixed integer $q\ge2$ suffices. Conversely, under the bounded rough trace, if $\limsup z(N)<1+0.08698$ then some fixed $q$ achieves that strict inequality. Indeed $1/z(N)\ge s+\eta$ eventually for some $\eta>0$, and $(s+\eta)^q>s^q+(1-s)^q$ for large fixed $q$. This explains the calibration without claiming that these criteria settle the existence or size of the gap.

## 6. Verification

The [finite check](scripts/check_wilson_cyclic_sign_test.py) uses a pair of correlated binary spins, with one spin observed and repeated noisy signs of the other. Across 18 choices of laws, copy counts and windows, 28,032 histories include 9,152 crossings. The terminal mean overlap and cumulative expected loss agree with the independent two-by-two Gram calculation within $10^{-34}$. The script checks (5), both parts of (7), the exponential moment and the thresholds. The [Lean audit](scripts/CheckWilsonCyclicSignTest.lean) covers 16 algebraic and finite-sum steps. The combined replay checks 76 deductions including the earlier probe and slab files. The measure arguments, Wilson estimate, transfer results and continuum hypotheses fall outside these checks.

~~~sh
OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 -B -W error scripts/check_wilson_cyclic_sign_test.py | diff -u data/wilson_cyclic_sign_test.json -
OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 -B -W error scripts/check_wilson_cyclic_sign_test.py --lean
~~~
