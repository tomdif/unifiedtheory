# Charging only the information from distant time bands

30 December 2026 (New York) · Proof for review · [Why the raw bound fails](WILSON_BALANCED_PATCH.md) · [Earlier probe criterion](WILSON_NOISY_BANDS.md) · [Heat propagation](WILSON_GUARD_PROPAGATION.md) · [Lean](UnifiedTheory/Audit/WilsonProbeTails.lean)

**A separation at fixed resolution.** The [local reconstruction argument](WILSON_ORBIT_PATCH.md#6-a-separation-from-prediction-by-distant-bands) gives a regime with a large eigenvalue even after gauge averaging. Equation (13) there shows that on some of the very same records the distant-band matrix below has norm tending to zero.

The [bare construction](WILSON_STAPLE_SIGN.md) also rules out the earlier orbit bound at growing $b$. The [new variance estimate](WILSON_PROBE_PATHS.md) works with either matrix, prices designs through a multiplicative factor and uses one tail probability on complete histories. Its distant-band version controls the mixed term by stopping at successive values of a random product.

**Earlier bare endpoint.** The [midpoint argument](WILSON_PAIRED_PROBE_DECAY.md) gives a sufficient terminal comparison from $K\sqrt{b\log b}$ observations per coordinate on wider cut spacings. On those same cuts it bounds the late part of the distant sum in a regime where the [typical orbit sum](WILSON_TYPICAL_ORBIT.md) is large.

**Constraint on distant probes.** Under the stated hypotheses, [the power saving](WILSON_PROBE_SCALE.md) and [the fixed margin](WILSON_GAUGE_PROBE_COST.md) would each exclude a nontrivial selected theory at fixed physical size. The [gauge change](WILSON_GAUGE_PROBE_DECAY.md) proposes an earlier terminal comparison on wider cuts. The [four-copy experiment](WILSON_CYCLIC_SIGN_TEST.md) uses a separate argument.

## 1. A variance inequality

Use the [binary link experiment](WILSON_NOISY_BANDS.md#2-an-exact-variance-calculation-for-one-trial) with $d$ real coordinates, signs of conditional mean $Y_e/2$, uniform random coordinate $e$ and prefixes $L_j$. Fix two field records $A,B$. For the application these are the gauge orbits of the even and odd lists of time bands. Partition the coordinates into two sets before sampling. If the coordinate is nearer the even list, put $H_e=B$, and otherwise put $H_e=A$. Ties may be resolved arbitrarily. Any deterministic assignment works in this section.

For each $j$ form a random vector with **two different conditioning lists** across its coordinates,
$$
       Z_{j,e}=\mathbb E[Y_e\mid L_j,H_e],\qquad
       K_j=\operatorname{Cov}(Z_j,Z_j\mid L_j).
$$
All predictions are evaluated on the same field and record. For $\theta\in(0,1]$ let $U_\theta$ be the mean on the largest probability mass $\theta$, splitting ties. Put
$$
    C^{\rm far}_\theta[i,n)
       =\frac1d\sum_{j=i}^{n-1}U_\theta(\|K_j\|_{\rm op}).
$$
Let $\epsilon_n$ bound the expected TV between the joint conditional law of $(A,B)$ given $L_n$ and the product of its conditional marginals. For any $|f(A,B)|\le1$ write
$$
   v_j=\mathbb E\operatorname{Var}(f\mid L_j),\qquad
   R_j=\mathbb E\operatorname{Var}(f\mid L_j,A)
                +\mathbb E\operatorname{Var}(f\mid L_j,B).
$$
Then
$$
 \boxed{\displaystyle
    \frac4{25}\exp(-C^{\rm far}_\theta[i,n)/3)\,v_i
                                \le R_i+\theta+12\epsilon_n .}       \tag{1}
$$
Thus all the local conditional variance losses together cost at most the initial two conditional variances, apart from a fixed numerical factor for combining the two contributions. There is no sum of local operator norms. This matters for the [balanced patches](WILSON_BALANCED_PATCH.md), where large eigenvalues are compatible with zero information on the orbit.

## 2. Conditional variance pays for the local part once

Fix $L_j$. Write $m_e=\mathbb E[Y_e\mid L_j]$ and $D_e=4-m_e^2$. By total covariance
$$
 \operatorname{Cov}(Y_e,f\mid L_j)
   = \operatorname{Cov}(Z_{j,e},f\mid L_j)
       +\mathbb E[c_{e,H_e}\mid L_j],\qquad
 c_{e,H}=\operatorname{Cov}(Y_e,f\mid L_j,H).
$$
For $D_{e,H}=4-\mathbb E[Y_e\mid L_j,H]^2$ we have $\mathbb E[D_{e,H}\mid L_j]\le D_e$. Weighted Cauchy–Schwarz gives
$$
 \frac{\mathbb E[c_{e,H}\mid L_j]^2}{D_e}
                   \le\mathbb E[c_{e,H}^2/D_{e,H}\mid L_j].
$$
Sum this with factor $1/d$ and average. For each group, enlarge the sum to all coordinates. The [one-bit identity](WILSON_NOISY_BANDS.md#2-an-exact-variance-calculation-for-one-trial) applied with $H$ already known gives the bound
$$
              h_j=R_j-R_{j+1}\ge0
$$
on the total squared contribution from the second term. The next index remains uniform even with these extra records, and the sign channel given the field is unchanged.

For the first term use $\mathbb E[Z_{j,e}\mid L_j]=m_e$ and $\operatorname{Var}(Z_{j,e}\mid L_j)\le1-m_e^2$. Thus [the normalized covariance bound (9)](WILSON_RARE_PROBES.md#6-the-remaining-interval) holds for $K_j$. For $v_j\ge\theta$, averaging against $\operatorname{Var}(f\mid L_j)/v_j$ and applying concavity as there gives squared contribution at most $l_j v_j$, where
$$
        u_j=U_\theta(\|K_j\|_{\rm op}),\qquad
        l_j=\frac{u_j}{3d+u_j}.
$$
We have $u_j\le d/4$ by the trace bound, since the sum of the conditional coordinate second moments is at most $\sum_e\mathbb E[Y_e^2\mid L_j]=d/4$, even with the different conditioning lists. Thus $l_j\le1/13$. Taking the triangle inequality in the weighted squared norm of the exact one-bit identity proves
$$
       v_j-v_{j+1}\le\left(\sqrt{l_j v_j}+\sqrt{h_j}\right)^2
                                             \qquad(v_j\ge\theta).  \tag{2}
$$
It would generally be incorrect to discard the mixed term.

## 3. Keeping the coefficient in the exponent

Stop at the first $m\in[i,n]$ with $v_m<\theta$, or at $n$ if there is none. For $j$ from $i$ through $m$ put
$$
   q_i=1,\qquad q_{j+1}=\frac{q_j}{1-l_j},\qquad
   F=\max_{i\le j\le m} q_j v_j,\qquad
   H=R_i-R_m=\sum_{j=i}^{m-1}h_j .
$$
Choose a maximizing index. Sum (2) from that index to $m-1$ after moving the term $l_j v_j$ to the left and multiplying by $q_{j+1}$. This gives
$$
 \begin{aligned}
 F&\le q_m(v_m+H)+2\sqrt F
                 \sum_{j=i}^{m-1}\sqrt{(q_{j+1}^2 l_j/q_j) h_j}\\
  &\le q_m(v_m+H)+2\sqrt{\tfrac{13}{12} F q_m H}.
 \end{aligned}
$$
Indeed $q_{j+1}^2l_j/q_j=(q_{j+1}-q_j)/(1-l_j)\le (13/12)(q_{j+1}-q_j)$, so the last step is Cauchy–Schwarz and a telescoping sum.

At $m=n$, product variance for the two variables and comparison in TV give $v_n\le R_n+12\epsilon_n$. For the product law this follows by orthogonality of the two centered single-variable projections. For each of the three variances the error is at most four times TV, by taking the infimum of a squared prediction loss in $[0,4]$. At an earlier stop use $v_m<\theta$. Hence
$$
    v_m+H\le R_i+\theta+12\epsilon_n,\qquad
    F\le X+2\sqrt{(13/12)FX},\quad X=q_m(R_i+\theta+12\epsilon_n).
$$
This implies $F\le25X/4$, since for $F>25X/4$ division by $F$ bounds one by less than $4/25+(4/5)\sqrt{13/12}<1$. Now $v_i\le F$ and $q_m=\prod_{j=i}^{m-1}(1+u_j/(3d))\le\exp(C^{\rm far}_\theta[i,n)/3)$. This proves (1), including a stop at $i$.

## 4. Use on time bands and what is missing

Take the bands of [the noisy-band application](WILSON_NOISY_BANDS.md#5-two-routes-back-to-the-physical-test) with $A,B$ the orbits of the even and odd sublists. The two sublists have disjoint vertex supports and can be rotated independently by vertex gauges. Thus any invariant reading of the bands is a function of $(A,B)$. In the unobserved measure its conditional expectations given either full sublist are invariant and hence functions of that sublist's orbit. So $R_0$ on these readings is exactly the [two-parity form of heat propagation](WILSON_GUARD_PROPAGATION.md#1-a-variance-test-with-an-absolute-allowance). The evolution stays in this invariant space. The separation and error hypotheses for the propagation proof still refer to the original bands.

Each coordinate can be assigned to the more distant parity. The prediction uses only bands at time distance at least half a minimum spacing of centers less the half-width, up to one tick of rounding. For the terminal TV one can separate the entire odd union against the even union in a single comparison, then pass to orbits by data processing. In the bare case take $n=M_*=\lceil 65536 b d\rceil$ and [the high-density estimate](WILSON_DENSE_PROBE_TAILS.md#5-use-in-the-variance-argument). In the sampled case use the original $n=M$ and sampled terminal hypotheses.

For each parity group of coordinates the corresponding diagonal block of $K_j$ is bounded in positive order by the same block of $\Sigma_j^{\rm inv}$, since $H_e$ is common in the group and is a function of the full orbit. Cross blocks need not obey an order comparison. Applying $(x+y)^2\le2x^2+2y^2$ to the two groups shows $\|K_j\|\le2\|\Sigma_j^{\rm inv}\|$. In particular the small initial costs in the [sparse argument](WILSON_RARE_PROBES.md) can be used. Each patch direction of [the obstruction](WILSON_BALANCED_PATCH.md#6-what-survives-on-the-invariant-space) is killed exactly since every coordinate on the patch boundary has $Z_{j,e}=0$.

With $i=0$ use $\gamma=(4/25)\exp(-C^{\rm far}_\theta[0,n)/3)$ and variance allowance $(\theta+12\epsilon_n)/\gamma$ in the heat proof. For example, at fixed resolution this gives a sufficient condition
$$
                   C^{\rm far}_{r^{-132}}[0,M)
                                  \le (6-\zeta)\log r               \tag{3}
$$
with any fixed $0<\zeta<6$, under the same size, sampling and physical assumptions. For large $r$ the fixed factor $4/25$ is absorbed by the power slack. On the bare lattice use the sufficient mesh bound (11) of the sparse argument with $C^{\rm far}_{r^{-2}}[0,M_*)$ on the left and $-3\log((25/4)\cdot256\cdot1024^2 u^2)$ on the right. This gives the same conditional implication for selected mass. For a split at $i>0$ one can also use (10) there up to $i$, $R_i\le R_0$ and (1) afterwards.

This is an alternative test. The supremum in (3) still depends on records before the terminal time. We have not proved (3). The argument shows why the cost of large eigenvalues due solely to local sign choices can be irrelevant for propagating a physical reading.
