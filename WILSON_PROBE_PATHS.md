# A variance bound along one sequence of Wilson probes

30 December 2026 (New York) · Proof for review · [The bare obstruction](WILSON_STAPLE_SIGN.md) · [Fixed resolution](WILSON_ORBIT_PATCH.md) · [Distant bands](WILSON_REMOTE_PROBES.md) · [Lean deductions](UnifiedTheory/Audit/WilsonProbePaths.lean) · [Checks](scripts/check_wilson_probe_paths.py) · [Record](data/wilson_probe_paths.json)

**Follow-up.** The [typical-history proof](WILSON_TYPICAL_ORBIT.md) rules out (10) for the orbit matrix at growing bare coefficient and in the indicated sufficiently large fixed-level regime. The [paired calculation](WILSON_PAIRED_PROBE_DECAY.md) brings forward the terminal time for the bare distant-band test with wider cut spacing.

**Constraint at fixed physical size.** For a nontrivial selected theory under the common-coefficient, rough trace and reconstruction assumptions, the fixed-power saving in the bare case of (10) is [too strong](WILSON_PROBE_SCALE.md#4-why-the-order-of-limits-matters). The [site calculation](WILSON_GAUGE_PROBE_COST.md) modifies the reciprocal sign estimate below and rules out even the later fixed-margin proposal for the unweighted cost. The [cyclic test](WILSON_CYCLIC_SIGN_TEST.md) uses direct differences of predictions.

## 1. Result

Sample $n$ independent uniform indices $I_j$ in $\{1,\ldots,d\}$. Conditional on a common random vector $Y\in[-1,1]^d$ and the indices, the answers are independent signs of conditional means $Y_{I_j}/2$. The indices are independent of the field. Write $L_j$ for the prefix including both indices and answers. Let $A,B$ be any two readings of the field and $O$ a record from which both can be recovered. The application uses the orbits of two parity lists of time bands and the full gauge orbit.

Take **any event $G$ determined by the indices alone**, of probability $p>0$. All covariances below are calculated in the ordinary experiment. Use either of the following matrices.

* For the orbit version put $Z_{j,e}=\mathbb E[Y_e\mid L_j,O]$ for every $e$.
* For the distant-band version assign $H_e=A$ or $B$ deterministically to each coordinate, and put $Z_{j,e}=\mathbb E[Y_e\mid L_j,H_e]$. In the application choose the farther parity.

Define a cost on a **single nested sequence** of observations,
$$
 \lambda_j=\|\operatorname{Cov}(Z_j\mid L_j)\|_{\rm op},\qquad
 S_n=\sum_{j=0}^{n-1}\log(1+\lambda_j/(3d)),\qquad
 \beta=\Pr(G\cap\{S_n>s\}),\qquad s\ge0.
$$
Let $|f(A,B)|\le1$ be real. Write
$$
 R_0=\mathbb E\operatorname{Var}(f\mid A)+
         \mathbb E\operatorname{Var}(f\mid B),
$$
and let $\epsilon_n$ bound the mean TV between the joint law of $(A,B)$ given $L_n$ and the product of its conditional marginals. Then
$$
 \boxed{\displaystyle
    c\,p^2 e^{-s}\operatorname{Var} f
           \le R_0+\beta+12\epsilon_n,\qquad
    c=\begin{cases}1&\text{orbit},\\1/8&\text{distant bands}.\end{cases}} \tag{1}
$$
For the orbit version the stronger inequality
$$
        p^2 e^{-s}\operatorname{Var} f\le
                \mathbb E\operatorname{Var}(f\mid L_n)+\beta        \tag{2}
$$
holds for any $|f(O)|\le1$, without the two readings or terminal comparison.

The cost of a discarded set of **designs** is multiplicative through $p^2$. There is no additive $\Pr(G^c)$ term. Rare **answers** on retained designs still enter $\beta$. This distinction is important at the very small error tolerances used in the application. The proof works without independence of any of the successive $\lambda_j$.

## 2. One observation with a future design constraint

Use the filtration of prefixes and the random variables
$$
  p_j=\Pr(G\mid L_j),\quad V_j=\operatorname{Var}(f\mid L_j),
  \quad W_j=p_j^2 V_j.
$$
In particular $p_0=p$, $p_n=\mathbf1_G$. Conditional on the current prefix, $p_{j+1}$ is a function $p'_e$ of the next **index only**, with uniform average $p_j$. Indeed all future indices are independent of the current field and answers.

Fix a prefix. Put $V=V_j$, $m_e=\mathbb E[Y_e\mid L_j]$, $c_e=\operatorname{Cov}(Y_e,f\mid L_j)$, $D_e=4-m_e^2$. If $V=0$ the following inequalities are immediate. Otherwise the [binary variance identity](WILSON_NOISY_BANDS.md#2-an-exact-variance-calculation-for-one-trial) gives
$$
   \mathbb E[V_{j+1}\mid L_j,I_{j+1}=e]=V(1-z_e),
                   \qquad z_e=\frac{c_e^2}{VD_e}.
$$
By Cauchy–Schwarz $c_e^2/V\le1-m_e^2$. In particular $z_e<1$ and
$$
        \frac1{1-z_e}
            =1+\frac{c_e^2/V}{4-m_e^2-c_e^2/V}
            \le1+\frac{c_e^2}{3V}.
$$
Write $\langle\cdot\rangle_e$ for the uniform index average. Applying Cauchy–Schwarz to $p'_e\sqrt{1-z_e}$ and $(1-z_e)^{-1/2}$ proves
$$
 \begin{aligned}
 W_j&\le \mathbb E[W_{j+1}\mid L_j]\,\langle(1-z_e)^{-1}\rangle_e\\
    &\le \left(1+\frac{\sum_e c_e^2}{3dV}\right)
                                \mathbb E[W_{j+1}\mid L_j].          \tag{3}
 \end{aligned}
$$
This reciprocal estimate allows the next index distribution under $G$ to be very uneven, including zeros. The formula would in general be wrong if $p'_e$ also depended on the answer.

In the orbit case $c_e=\operatorname{Cov}(Z_{j,e},f\mid L_j)$ by conditioning on $O$. In either case the vector of these latter covariances has squared norm at most $\lambda_j V$, by scalar Cauchy–Schwarz in each unit direction. Thus for the orbit case
$$
           W_j\le(1+a_j)\mathbb E[W_{j+1}\mid L_j],
                          \qquad a_j=\lambda_j/(3d).              \tag{4}
$$

## 3. A bounded stopping rule

Let $q_0=1$, $q_{j+1}=q_j(1+a_j)$, $Q=e^s$. Stop **before** an update would exceed $Q$, at the first $j<n$ with $q_{j+1}>Q$, or at $\tau=n$ if none exists. This is a stopping time since $a_j$ is already known. We have $q_\tau\le Q$ and $\{\tau<n\}=\{S_n>s\}$. In particular
$$
    \mathbb E[\mathbf1_{\tau<n} W_\tau]\le
    \mathbb E[\mathbf1_{\tau<n} p_\tau]
                         =\Pr(G,\tau<n)=\beta .                    \tag{5}
$$
This uses $V_\tau\le1$ and the definition of the conditional probability at a bounded stopping time. From (4), summing conditional increments until $\tau$ gives
$$
       p^2\operatorname{Var} f \le \mathbb E[q_\tau W_\tau]
                 \le Q\big(\beta+\mathbb E V_n\big).
$$
This proves (2). For (1), write $R_j$ for the random sum of the two expected residual variances **at prefix $L_j$**,
$$
 R_j=\sum_{H=A,B}\mathbb E[\operatorname{Var}(f\mid L_j,H)\mid L_j]
$$
with both terms counted even if the two readings coincide. Conditional product variance and the [three TV comparisons](WILSON_REMOTE_PROBES.md#3-keeping-the-coefficient-in-the-exponent) give $V_n\le R_n+12\Delta_n$, where $\Delta_n$ is the terminal conditional TV in the definition of $\epsilon_n$. Here $R_j$ is a nonnegative supermartingale by adding an observation. Consequently
$$
                  \mathbb E W_\tau\le\beta+\mathbb E R_\tau+12\epsilon_n.
                                                                    \tag{6}
$$
This proves the orbit assertion in (1).

## 4. When the predictor uses only the far parity

Let $h_j=R_j-\mathbb E[R_{j+1}\mid L_j]\ge0$. In (3) decompose the vector of covariances entry by entry as
$$
   c_e=\operatorname{Cov}(Z_{j,e},f\mid L_j)+b_e,\qquad
   b_e=\mathbb E[\operatorname{Cov}(Y_e,f\mid L_j,H_e)\mid L_j].
$$
By Jensen and the one-bit identity with the corresponding reading known,
$$
               \frac1d\sum_e b_e^2\le 4 h_j .
$$
Indeed the denominators in that identity are at most four. Enlarge each of the two groups of indices to the full list, as in [the local variance calculation](WILSON_REMOTE_PROBES.md#2-conditional-variance-pays-for-the-local-part-once). With $b'_j=4h_j/3$, the triangle inequality bounds the fraction in (3) by $(\sqrt{a_j}+\sqrt{b'_j/V_j})^2$. This implies
$$
   W_j\le (1+a_j)\mathbb E[W_{j+1}\mid L_j]
                  +2\sqrt{a_j W_j b'_j}+b'_j.                    \tag{7}
$$
If the conditional expectation is at least $W_j$ this is immediate. Otherwise use $W_j=p_j^2 V_j$ in place of that expectation in just the two extra terms and $0\le p_j\le1$. The formula also holds at $V_j=0$.

Here the cost is random. We need an estimate that does not charge a separate worst prefix at every time. Put
$$
        F=\sup_{\sigma\le\tau}\mathbb E[q_\sigma W_\sigma],
            \qquad H=\mathbb E\sum_{j<\tau}b'_j
                     =\tfrac43(R_0-\mathbb E R_\tau),
$$
where the supremum is over stopping times. Then
$$
         \mathbb E\sum_{j<\tau}(q_{j+1}-q_j)q_j W_j
                                         \le (Q-1)F .             \tag{8}
$$
For $1\le z<Q$ take the first $j<\tau$ with $q_{j+1}>z$, using $\tau$ if there is none. This is a stopping time since each next multiplier is already known. On the interval $q_j\le z<q_{j+1}$ for $j<\tau$ its value is $j$, apart from empty intervals. Integrate the bound $F$ on its expected stopped value over $z$. Nonnegative contributions at $\tau$ may be dropped. This proves (8).

From any stopping time $\sigma\le\tau$, sum (7) after multiplication by $q_j$ from $\sigma$ through $\tau-1$ in expectation. The event $\{\sigma\le j<\tau\}$ is known at step $j$. The mixed term costs at most $2\sqrt{(Q-1)F H}$ by Cauchy–Schwarz and (8), since $q_j^2a_j=(q_{j+1}-q_j)q_j$. Taking the supremum and using (6) gives
$$
 \begin{aligned}
 F&\le Q(\mathbb E W_\tau+H)+2\sqrt{(Q-1)FH}
       \le X+2\sqrt{F X},\\
 X&=Q(\tfrac43 R_0+\beta+12\epsilon_n).
 \end{aligned}
$$
Indeed $H\le X/Q$ and $\mathbb E R_\tau+H\le(4/3)R_0$. Thus $F\le(1+\sqrt2)^2 X\le6X$. Taking $\sigma=0$ gives $p^2\operatorname{Var}f\le F$. This proves (1) for the more distant predictor.

## 5. A high probability design event that deletes the exhibited patches

For any deterministic family of $N_*$ lists of $m$ distinct coordinates, with $m$ possibly different on each list, require the following throughout the experiment. If $jm/d\ge (4+\xi)\log r$, at least one coordinate of this list has already been visited. Here $\xi>0$ is fixed. For each list only the **first** qualifying time matters. If that time is in range, the chance of no visit then is
$$
             (1-m/d)^j\le\exp(-jm/d)\le r^{-4-\xi}.
$$
Hence
$$
                     p\ge1-N_*r^{-4-\xi}.                         \tag{9}
$$
One may take $N_*=r^{4+o(1)}$. For example take the real coordinates on all translated boundaries in [the bare segment proof](WILSON_STAPLE_SIGN.md#2-design-and-probability), [the earlier raw proof](WILSON_BALANCED_PATCH.md) and [the fixed-level proof](WILSON_ORBIT_PATCH.md), with side or length at most $(\log r)^2$ and the fixed finite choices of axes. In the fixed-level proof omit the reserved link in the list. The number of lists meets this bound, and orientations do not change real coordinates.

* In the bare proof all $m$ real coordinates are unvisited on the constructed prefixes and $mt=(\alpha+o(1))\log r$, $\alpha>4$. Choose $0<\xi<\alpha-4$.
* In the fixed-level proof the same is true of $m-1$ coordinates, with $(m-1)t=((1-\eta)132+o(1))\log r$ for its small fixed $\eta$. This again allows fixed $\xi>0$.

Thus (9) excludes all these particular records at **every** prefix with $p=1-o(1)$. In fact one may use $\xi=1/\sqrt{\log r}$ for the listed polylogarithmic sizes, covering each fixed $\alpha>4$ eventually. This argument does not exclude other mechanisms, smaller patches or even different answers on better covered patches. It explains the value of a multiplicative design cost. For example a loss of order $r^{-1/2}$ in design probability can be absorbed into $p^2$, whereas an additive allowance of that size would spoil the intended application.

## 6. What remains for the mass estimate

The earlier [upper-tail test](WILSON_REMOTE_PROBES.md#4-use-on-time-bands-and-what-is-missing) used $C_\theta=d^{-1}\sum_j U_\theta(\lambda_j)$. It implies $\Pr(S_n>C_\theta/3)\le\theta$. Indeed on any event of probability at least $\theta$ the mean of each $\lambda_j$ is at most $U_\theta(\lambda_j)$, and $\log(1+x)\le x$. The new test allows the costly records to occur at different times and uses just one probability on complete paths. Its stopping time can be evaluated from prefixes. All terminal estimates refer to the original experiment, including the designs discarded by $G$.

Use the band assignments and hypotheses of [the distant-parity proof](WILSON_REMOTE_PROBES.md#4-use-on-time-bands-and-what-is-missing). For either matrix in (1) take $G$ as in §5 and any fixed $0<\zeta<6$. It suffices to show
$$
 \boxed{\displaystyle
  \Pr\!\left(G,\ \sum_{j<n}\log(1+\lambda_j/(3d))
                        >(2-\zeta/3)\log r\right)
           \ \le\
           \begin{cases}
            r^{-2} & \text{bare},\\
            r^{-132}&\text{fixed sampled level}.
           \end{cases}}                                             \tag{10}
$$
Use $n=\lceil65536bd\rceil$ on the bare lattice and $n=M$ at fixed level. The rate in [heat propagation](WILSON_GUARD_PROPAGATION.md#1-a-variance-test-with-an-absolute-allowance) is now $\gamma=c p^2 r^{-2+\zeta/3}$ with allowance $(\beta+12\epsilon_n)/\gamma$. In the bare limit at fixed physical size it dominates $256u^2/k^2$ and the allowance tends to zero. At fixed sampled level the same dominance holds and the allowance is $o(P^{-128})$. These claims use the spacings, endpoint estimates and scale choices in [the original application](WILSON_NOISY_BANDS.md#5-two-routes-back-to-the-physical-test) with [the shortened bare endpoint](WILSON_DENSE_PROBE_TAILS.md#5-use-in-the-variance-argument). The conditional selected mass conclusion under the same physical and reconstruction assumptions is unchanged.

**Status of (10).** The orbit version fails in the regimes above. The distant version is open. For the bare problem the [earlier endpoint and remaining interval (11)](WILSON_PAIRED_PROBE_DECAY.md#the-remaining-interval-with-a-fixed-amount-of-slack) use wider cut spacing. The exclusions in (9) alone give no upper bound on the random sum there. The estimates for the sampled law also depend on the history hypotheses already specified. No continuum construction or mass gap is claimed.

## 7. Checks and an excluded extension

The [exact replay](scripts/check_wilson_probe_paths.py) and [record](data/wilson_probe_paths.json) use three correlated two-sign laws with four different rules on five index choices. They check 4,092 weighted steps and 96 stopping tests, 24 of which stop early on some retained paths and reach the end on others. The tests calculate the supremum in (8) by backward induction, check the crossing sum separately and compare the probability in (5) with enumeration at full depth. They use the absolute row sum as a rational predictable upper bound on the eigenvalue. A second enumeration checks the first-visit argument on 16,384 index strings.

Here is why an unrestricted rule on **answers** is excluded from (3). Take one coordinate $Y=f=\pm1$ with $\Pr(Y=1)=99/100$. Keep the path if the one answer is positive. Then $p=149/200$, $V=99/2500$, $\lambda=V$ and $\Pr(Y=1\mid +)=297/298$. The claimed orbit step would compare
$$
 p^2 V=\frac{2197899}{100000000}
       \quad\text{with}\quad
 (1+V/3)\,p\operatorname{Var}(Y\mid +)=\frac{5049}{500000}
$$
as an upper bound on the first quantity. The inequality is reversed. This example does not affect the stopping rule, which pays for unsuccessful histories through (5).

The [Lean file](UnifiedTheory/Audit/WilsonProbePaths.lean) with its [axiom audit](scripts/CheckWilsonProbePaths.lean) checks 12 deductions, including the reciprocal bound, finite weighted Cauchy–Schwarz, the mixed term, the scalar bound on $F$ and the missed-coordinate log estimate. The probability arguments and Wilson application remain outside the formal proof. The combined command also replays the two earlier audits.

~~~sh
OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 -B -W error scripts/check_wilson_probe_paths.py | diff -u data/wilson_probe_paths.json -
OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 -B -W error scripts/check_wilson_probe_paths.py --lean
~~~
