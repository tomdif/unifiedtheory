# Joint gradient and variance estimates at all earlier sampled scales

27 December 2026 · Proof for review · [Local variation through prefixes](WILSON_OUTPUT_VARIATION_COSTS.md) · [Variance and gradient comparisons](WILSON_LOCAL_POSTERIOR_VARIANCE.md)

## 1. Statement

Use the ordinary Wilson stack with precision 12 at each scale, common bare $b$, $N=2^s$, and any rectangular fine periods divisible by $N$. Let $f(U^0)$ be a smooth gauge-invariant reading and $H_j=\mathbb E[f\mid U^j]$, $0\le j\le s$, so $H_0=f$. Use the [compatible metrics](WILSON_SUCCESSIVE_GRADIENT_COSTS.md#1-statement-including-a-bounded-reading-version) and define
$$
  E_j=4^{-j}\mathfrak E_j(H_j),\qquad
  D_j=4^{-j}\mathfrak D_j(H_j)/80,\qquad
  L_j=\mathbb E\operatorname{Var}(H_j\mid U^{j+1})\quad(j<s).
$$
Write $V_P=\mathcal V_{0,P}^{(8)}(f)$ for the [initial exterior error](WILSON_OUTPUT_VARIATION_COSTS.md#1-result) in level-$s$ cells. There is a polynomial $P=C N^a$ such that for $b\ge P$,
$$
 \boxed{\begin{aligned}
 \max_{0\le j\le s}\left(E_j+\sum_{k=1}^j D_k\right)
                        &\le (1+P/b)E_0+e^{-b/P}V_P,\\
           b\sum_{j=0}^{s-1}4^{-j} L_j&\le P E_0+e^{-b/P} V_P .
 \end{aligned}}                                                       \tag{1}
$$
Here $\sum_{j=0}^{r-1}L_j=\operatorname{Var}(f)-\operatorname{Var}(H_r)$ for each $1\le r\le s$. Thus (1) controls the variances removed at the individual observations, with the gradient gain summed over the whole sequence and the error depending on the original reading only.

## 2. Proof

The observation history is Markov in the increasing level direction. In particular $\mathbb E[H_j\mid U^{j+1}]=H_{j+1}$, proving the variance identity. Smoothness at each positive level follows by differentiation in the last output of the corresponding prefix, whose normalized likelihood is strictly positive and smooth there. For the simultaneous claims use [the local alternatives (1) and (3)](WILSON_LOCAL_POSTERIOR_VARIANCE.md) on the prefixes through levels $j+1$ with input $H_j$. These are estimates for true marginal inputs. By uniform equivalence of the metrics,
$$
 \begin{aligned}
   E_{j+1}+D_{j+1}&\le(1+P_1/b)E_j+e^{-b/P_1} A_j ,\\
            4^{-j} L_j&\le(P_1/b)E_j+e^{-b/P_1} A_j ,
 \end{aligned}
$$
where $A_j$ is the level-$j$ fourth-moment variation in level-$(j+1)$ cells with polynomial radius parameter. One polynomial $P_1$ covers the different thresholds and coefficients by monotonicity. From [the prefix estimate (1) and unit conversion](WILSON_OUTPUT_VARIATION_COSTS.md#3-applying-the-coupling-to-a-conditional-expectation),
$$
                                \sum_j A_j\le P_2 V_{P_2} .
$$
Unroll the first recurrence through step $r$. Every $D_k$ with $1\le k\le r$ on the left has coefficient $(1+P_1/b)^{r-k}\ge1$. On the right the largest amplification is at most $e^{sP_1/b}\le 1+2sP_1/b$ for sufficiently large polynomial threshold. This proves the first estimate. Apply the resulting bound on every $E_j$ in the second recurrence, multiply by $b$ and sum. All polynomial factors in front of an exponential are absorbed by increasing $P$, proving (1).

## 3. Scope for a refining family

The elementary [oscillation bounds (6)](WILSON_LOCAL_READING_ERRORS.md#4-simple-deterministic-bounds) work unchanged for the eighth moment. For example, consider a sequence with $b\to\infty$, $P/b\to0$, $\operatorname{Var}(f)=1$, $N^2 P E_0/b\to0$ and $N^2 e^{-b/P} V_P/b\to0$. Then
$$
       0\le 1-\operatorname{Var}(H_s)
                  \le N^2(P E_0+e^{-b/P}V_P)/b\longrightarrow 0.
$$
In particular **all** intermediate readings retain their variance. This result permits low-gradient states to survive the entire controlled range. Even a perfect removal of the two residuals in (1) would still require a quantitative estimate on the last marginal for a gap argument. No such estimate is asserted here. In physical units a length $2^s$ bounded by a fixed power of $b$ is still microscopic along a logarithmic bare calendar.
