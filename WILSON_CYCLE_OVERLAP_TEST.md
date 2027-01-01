# An exact covariance test for disclosure at the cycle threshold

29 December 2026 · Proof for review · [Critical graph law](WILSON_CRITICAL_SUM_CYCLES.md) · [Physical application](WILSON_WEIGHTED_RECORD_GRAPHS.md)

## 1. A matrix on one field

Under the hypotheses of [the critical graph calculation](WILSON_CRITICAL_SUM_CYCLES.md#1-the-shortest-cycles-determine-the-experiment), take independent fields $X,Y$ of the same invariant law $\mu$. Let
$$
          U(X)=\big(\sqrt t\,\chi(X_C)\big)_{C\in\mathcal C},
      \qquad \lambda=\|\operatorname{Cov}_\mu U\|_{\rm op},\qquad
                     t=2^{-gm}.
$$
Only the shortest cycles enter. In particular $\|U\|^2\le4t|\mathcal C|=O(1)$. Record the half-sums $S$ and write $B_f=|f(X)-f(Y)|/\sqrt2$. The following properties of a sequence are equivalent.

1. $\lambda\to0$.
2. Uniformly over square-integrable invariant real readings $B(X,Y)$ of variance at most one, $\operatorname{Var}(\mathbb E[B\mid S])\to0$. The invariance is under separate vertex gauges in the two copies.
3. Uniformly over invariant real $f$ with $|f|\le1$, $\operatorname{Var}(\mathbb E[B_f\mid S])\to0$.

A sufficient condition for 1 is
$$
             t^2\sum_{C,C'}\operatorname{Cov}_\mu
                        (\chi(X_C),\chi(X_{C'}))^2\to0.             \tag{1}
$$
In fact this is equivalent, since the covariance is positive semidefinite with bounded trace and the left side is its squared Hilbert–Schmidt norm. A vanishing **average** of the single-loop variances suffices but is stronger in general. The statement may also be used at fixed shared data, with estimates uniform in their law.

## 2. Sufficiency for arbitrary square-integrable readings

Let $h=(X,Y)$ and $k$ be an independent draw of the pair. Insert the independent gauge rotations, preserving the joint law of $B$ and the record. In the notation of [the critical law](WILSON_CRITICAL_SUM_CYCLES.md) we have $z(h)=U(X)+U(Y)$, with covariance $C$ of operator norm $2\lambda$ and bounded trace. Write $a=\mathbb E z(h)$. Then
$$
        \mathbb E\big(\langle z(h),z(k)\rangle-\|a\|^2\big)^2
                 =2\langle a,Ca\rangle+\operatorname{Tr}(C^2)
                 \le C_0\lambda.                                  \tag{2}
$$
This follows by centering the independent vectors. All inner products are bounded. The kernel $G(h,k)=\int p_hp_k\,dP$ therefore differs in $L^2(\mu^{\otimes4})$ from the constant $\exp(\|a\|^2)$ by $O(\sqrt\lambda)+o(1)$ by (1) of the critical law.

After centering $B$ let $q=\mathbb E_h[B(h)p_h]$, $\bar p=\mathbb E_h p_h$. The disclosed variance is $\int_{\bar p>0} q^2/\bar p\,dP$. By Cauchy–Schwarz on pairs,
$$
             \int q^2\,dP
                 =\mathbb E_{h,k}B(h)B(k)G(h,k)
                 \le [O(\sqrt\lambda)+o(1)]\operatorname{Var} B .
$$
The constant drops out. To control the denominator, for fixed $\delta>0$ let $D=\{\bar p<\delta\}$. Then
$$
      P(D)\le2\sup_h P\{p_h<2\delta\},\qquad
      \int_{D\cap\{\bar p>0\}}q^2/\bar p\,dP
          \le\mathbb E_h B(h)^2\int_D p_h\,dP
          \le C\sqrt{P(D)}\,\operatorname{Var} B.                  \tag{3}
$$
For the first inequality, on $D$ at least half the prior mass has density below $2\delta$. For the second, use the weighted Cauchy–Schwarz inequality and the uniform second moment. By (2) of the critical law, the upper limit of the probability on the right of the first inequality tends to zero as $\delta\downarrow0$ uniformly, since the linear terms have bounded variance. On $D^c$ divide the previous estimate by $\delta$. This proves 1 implies 2 with no bound on the amplitude needed. Property 2 implies 3 as $\operatorname{Var} B_f\le \operatorname{Var} f$.

For the integrated version, at random shared data $I$ let $\lambda_I$ be conditional. If $\mathbb E\lambda_I\to0$ and $|f|\le1$, the bounds above imply
$\mathbb E\operatorname{Var}(\mathbb E[B_f\mid S,I]\mid I)=o(1)$, also with any bounded nonnegative weight depending on $I$. The constants only require the fixed degree, girth lower bound and bound on $Nt$.

## 3. Necessity even for magnitudes

Suppose $\lambda\ge c>0$ along a subsequence. Choose a unit eigenvector $v$ of the covariance for $\lambda$. Since the variance of $U_C$ is at most $4t$, the eigenvector equation and Cauchy–Schwarz give
$$
                   |v_C|\le2\sqrt{t/\lambda}.
$$
Let $F(X)=\langle v,U(X)\rangle$. It is invariant and uniformly bounded by a fixed $K\ge1$. Its laws have a weakly convergent subsequence with limit of variance at least $c$. Denote two independent draws of the limiting variable by $R,R'$. Use $f=F/K$ and the statistic $T$ in (6) of [the critical calculation](WILSON_CRITICAL_SUM_CYCLES.md#4-normal-fluctuations-and-affinity). For each real $u$,
$$
   \operatorname{Cov}(B_f,e^{iuT})\ \longrightarrow\
       \frac{e^{-u^2/2}}{\sqrt2 K}
             \operatorname{Cov}(|R-R'|,e^{iu(R+R')}),               \tag{4}
$$
where covariance is taken bilinearly. Uniformity in that formula permits integration over the pair. The right side cannot vanish at every $u$. Otherwise the conditional expectation of $|R-R'|$ given $R+R'$ is constant by uniqueness of Fourier transforms of finite measures on a compact interval. Equivalently, differentiate at zero and approximate continuous functions by polynomials. The constant would be positive by nonzero variance. But if $a$ is the essential supremum of $R$, the event $R+R'>2a-\epsilon$ has positive probability for every $\epsilon>0$ and there $|R-R'|\le\epsilon$. This is impossible. For some $u$ the absolute covariance in (4) stays bounded below, and so does the disclosed variance by Cauchy–Schwarz. This contradicts 3.

The proof uses the bounded range of $F$. For a centered normal variable on the entire real line, its sum with an independent copy can be independent of their absolute difference. Such a case cannot arise here with a nonvanishing variance and bounded $Nt$.
