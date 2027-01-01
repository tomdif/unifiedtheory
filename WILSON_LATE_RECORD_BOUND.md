# Reading the Wilson thermal trace along a genuine sign history

30 December 2026 (New York) · Conditional proof for review · [Shorter lists](WILSON_SPATIAL_TOKENS.md) · [Early rounds](WILSON_DYADIC_RECORDS.md) · [Two-period calculation](WILSON_RECORD_UPPER.md) · [Plaquette test](WILSON_SEAM_CONTRAST.md) · [Checks](scripts/check_wilson_late_record_bound.py) · [Record](data/wilson_late_record_bound.json) · [Lean](UnifiedTheory/Audit/WilsonLateRecordBound.lean)

For a deterministic alternative, [place the two marked steps exactly half a period apart](WILSON_SEAM_CONTRAST.md#2-opposite-empty-records-give-a-one-sided-estimate) and use the empty labels in the ideal count experiment. The resulting upper bound can be written as a signed integral of the mean of a plaquette on two families of single boxes.

## 1. A probability test for the missing estimate

Take the [one-step experiments](WILSON_SPATIAL_TOKENS.md#1-same-observations-shorter-lists) with two lists of independent uniform coordinate designs and signs of mean half the coordinate, given the field. Keep all sectors of the ordinary isotropic four-dimensional $SU(2)$ Wilson law. Spatial sides are $2N$, the time periods are $N$ and $L=N^2$, and the two observed steps are $[0,1]$ and $[N/2-1,N/2]$. Use the same $b$ throughout. Write $z(t)$ for the spatial transfer trace at time $t$ in Perron units, $Y(t)=\log z(t)$. Take $4\mid N$, $N\ge16$. For the limiting claims assume $b\asymp\log N$ and $Y(N/4)=O(1)$ at each fixed reference index. Constants may depend on that index.

**Sample the two lists together on the actual long ring.** Read one trial from each list in alternation. At trial $i$ let $p_i(\sigma),r_i(\sigma),v_i(\sigma)$ be the predicted probabilities of its sign given the next index. Use the short and long rings with the whole history for $p_i,r_i$ respectively, and the long ring with this list's history alone for $v_i$. For the observed signs $\sigma_i$ put
$$
          S_t=\prod_{i=1}^t
           \frac{r_i(\sigma_i)^2}{p_i(\sigma_i)v_i(\sigma_i)},
                    \qquad S_0=1 .                                \tag{1}
$$
Each factor uses three binary forecasts before the actual sign is revealed. No partition ratio is required to define this product. The common uniform index probabilities cancel. A round comprises two trials, and
$$
       n=\lceil 28(2N)^3(768b+84\log N)\rceil,\qquad t_0=2n .      \tag{2}
$$
We may continue the observations indefinitely on the same two steps.

With probability under the genuine long joint law $r$ we obtain
$$
 \boxed{\displaystyle
    \Pr_r\!\left\{\sup_{t\ge t_0}
       \left|\left(\frac{z(N)}{S_t}\right)^{1/4}-1\right|
                                      >d\right\}
          \le\frac{\Delta_N}{d^2},\qquad
              \Delta_N=O(1/N),\quad d>0 .}                         \tag{3}
$$
The bound for the event that the threshold is reached at **some finite time** also holds with a non-strict comparison. In particular $S_{t_0}-z(N)=O_{\Pr}(N^{-1/2})$. This yields a sufficient open test at one fixed physical length $P$,
$$
     \boxed{\displaystyle
        N\,\Pr_r\{S_{2n}\le 1.09738\}
                       \longrightarrow\infty .}                    \tag{4}
$$
The probability may tend to zero. An occurrence at any later observed trial, with the entire product retained, also suffices if the probability of occurrence satisfies (4). Section 4 gives a test using only the product after the early rounds. **No lower bound of the size required in (4) is proved here.**

## 2. The two estimates that give the rate

Write $p^t,r^t,v^t$ for the three record laws through trial $t$ including the designs. Thus $v^t$ is the law with independent long fields for the two lists. The product in (1) is exactly $(r^t)^2/(p^t v^t)$ evaluated at the realized prefix. All probabilities on the common support are positive. Let $\tau$ be any bounded stopping time of the observations with $\tau\ge t_0$. Retain the stopping time and the whole prefix up to it. The likelihood identity holds for these laws $p^\tau,r^\tau,v^\tau$ on stopped records, since each admissible stopped prefix has its usual cylinder probability. Use
$$
   A_\tau=\sum\sqrt{p^\tau v^\tau},\qquad
   C_\tau=D(r^\tau\Vert p^\tau)+D(r^\tau\Vert v^\tau).
$$

**First bound.** The stopped record is a channel of the complete fields on the two steps, the same channel for all three priors. By data processing and [the full-step entropy estimate (10)](WILSON_ONE_STEP_SIGN_RECORD.md#5-what-can-be-removed-at-the-upper-endpoint),
$$
          C_\tau\le Y(N)+E_N,\qquad
              E_N=(16/N+2N/L)\,Y(N/4).                            \tag{5}
$$
The stopped law $v^\tau$ need not factor between lists. The product prior is used before this common channel.

**Second bound.** Use [the count algorithm with the shorter list](WILSON_SPATIAL_TOKENS.md#4-queue-sizes-with-stopping) on the deterministic first $n$ rounds, and give an exhausted queue a **separate erasure symbol** on its own list. The failure probability per list is at most $\epsilon=224/N$, uniformly in the raw field. We sharpen the square-root error in the earlier affinity ceiling to
$$
                         A_\tau^2\le z(N)^{-1}+2\epsilon .           \tag{6}
$$
Indeed we can forget the later trials and then use these independent randomized maps. Both operations can only increase affinity. On the long-product side the mapped law is a product. Let $u$ be its probability that neither side erased. Conditioned on both succeeding, if $u>0$ it is still a product because success is local to each list. On the short side the subprobability of successful label pairs is pointwise dominated by the unlimited count law by the common coupling. Hence the good portion contributes at most $\sqrt{u/z(N)}$ by [the operator ceiling](WILSON_SPATIAL_TOKENS.md#3-exact-separation-with-unlimited-queues). The rest contributes at most $\sqrt{2\epsilon(1-u)}$ by Cauchy–Schwarz. Apply the same inequality to the two terms together to get (6), including $u=0,1$. No assumption about the law of the short labels conditional on success is made. The erasure symbol is used only by the proof of the bound. The sampled signs in (1) are left untouched.

## 3. Concentration including stopping

Put $X_t=(z(N)/S_t)^{1/4}$. Under $r$ the following two identities hold exactly,
$$
       \mathbb E_r X_\tau^2=\sqrt{z(N)}A_\tau,\qquad
       \mathbb E_r\log X_\tau=\frac{Y(N)-C_\tau}{4}.               \tag{7}
$$
The scalar inequality $(x-1)^2\le x^2-1-2\log x$ follows from $\log x\le x-1$ for $x>0$. By (5)–(7),
$$
   \mathbb E_r(X_\tau-1)^2
        \le \sqrt{1+2z(N)\epsilon}-1+E_N/2
        \le z(N)\epsilon+E_N/2=:\Delta_N .                        \tag{8}
$$
The earlier trace bound gives $\Delta_N=O(1/N)$. Use the first threshold crossing of $|X_t-1|\ge d$ from $t_0$ through a fixed horizon, taking the last trial on failure. Markov on (8), then monotone convergence of the crossing events, proves (3). On $|X_t-1|\le 1/2$ the derivative of $x^{-4}$ is bounded by an absolute constant. This gives the asserted additive rate since $z(N)=O(1)$.

There is also a one-sided statement from the start,
$$
       \Pr_r\{\exists t\ge0:\ X_t\le1-d\}
                                  \le\Delta_N/d^2\qquad(0<d<1).    \tag{9}
$$
Indeed the conditional expectation of $X_{t+1}^2/X_t^2$ for a prescribed next index is the affinity of the short and separate binary forecasts. It is at most one, also after averaging over that index. Thus $X_t$ is a nonnegative supermartingale by Jensen. Stop at the first downward crossing before a deterministic horizon $T\ge t_0$, or at $T$ on failure. On a stopped prefix that crossed, $\mathbb E_r[X_T\mid\mathcal F_{\rm stop}]\le1-d$. Conditional Jensen gives expected terminal square error at least $d^2$ there. Use (8) at $T$ and let $T$ grow. This protects against an early overestimate of the trace. An early underestimate can be large since $S_0=1$.

## 4. Consequences for the mass test

Fix the reference index through refinement. If $z(N)\ge1.097382$, any event $S_t\le1.09738$ has $X_t>1+4\cdot10^{-7}$ since
$$
                1.09738(1+4\cdot10^{-7})^4<1.097382 .
$$
Thus on any subsequence violating the desired trace threshold, the probability in (4) is $O(1/N)$ by (3), even with the later crossing option. This proves that (4) implies $z(N)<1.097382$ eventually. The constants from this particular numerical margin are large. The criterion is asymptotic. More generally one may use any fixed number strictly below the desired threshold, with its own margin.

### A suffix criterion with all earlier observations retained

For $128\mid N$ use the [additional sparse-record hypotheses](WILSON_DYADIC_RECORDS.md#1-range-and-hypotheses), for example $\gamma=0$, and take
$$
              j=\lfloor N^{95/36}/b^{1/24}\rfloor,\qquad
                        R=S_{2n}/S_{2j}.
$$
By the early comparison $r^{2j}$ approaches $p^{2j}$ and $v^{2j}$ in TV. Hence $S_{2j}\to1$ in $r$-probability. In fact the two absolute errors of $p^{2j}/r^{2j}$ and $v^{2j}/r^{2j}$ from one have expectations equal to twice the respective TV distances. All $2j$ observations remain in the predictions used for $R$.

One sufficient open condition on this suffix alone is
$$
                   \liminf_{\rm mesh}
                \Pr_r\{R\le1.09738\}>0 .                           \tag{10}
$$
Indeed intersect the event with $S_{2j}\le1+10^{-6}$ at loss $o(1)$. The resulting product is still strictly below the threshold since
$$
              1.09738(1+10^{-6})(1+10^{-7})^4<1.097382 .
$$
The same argument allows vanishing probabilities if for some fixed $\delta>0$ a fraction at least $\delta$ of the early histories have conditional probability at least $a_N$ of $R\le1.09738$, with $N a_N\to\infty$. The fraction also satisfying the prefix cutoff is at least $\delta-o(1)$, and the joint success probability is then at least $(\delta-o(1))a_N$. Without that intersection or a quantitative prefix rate one cannot simply replace $S_{2n}$ in (4) by $R$ and retain the same rare-event conclusion.

### Physical quantifiers

The finite sufficient test asks for (4) or (10) at one physical length $N/D\to P>0$, on the common coefficients for every sufficiently large fixed reference index. The mesh limit comes first. With the [sector comparison and selection inputs](WILSON_SHIFTED_SECTORS.md#5-what-this-changes-for-the-sign-test), the resulting upper bound on $z(N)$ would give selected mass at least $0.02726/P$. Replacing $1.09738$ by $1.09719$ in either test gives the stronger threshold $1.09720$ since $1.09719(1+10^{-6})^5<1.09720$, and hence the conditional rate $0.08376/P$.

The point of the test is that it uses genuine histories and a probability of small realized ratios. Individual factors can be above or below one. Proving concentration around the unknown trace is not an upper estimate on that trace. In particular these results leave the probability bound for Wilson, the history inputs and the continuum construction open.

## 5. Verification

~~~sh
OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 -B -W error scripts/check_wilson_late_record_bound.py | diff -u data/wilson_late_record_bound.json -
OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 -B -W error scripts/check_wilson_late_record_bound.py --lean
~~~

The finite replay tests 36 reversible two-state rings with noisy readings, independent erasures and final exact readings. It checks 3,852 prefix likelihood identities, 180 stopped comparisons and three rational thresholds. The histories and thresholds use exact fractions. Trace-log and square-root comparisons use floating point arithmetic with tolerance $10^{-12}$. Lean checks thirteen finite deductions here including the integrated square bound, the erasure comparison, a conditional stopped deficit and the thresholds. The combined Lean 4.28.0 replay checks 349 named deductions in 22 files. The probability and transfer arguments require separate review.
