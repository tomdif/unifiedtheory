# When can two agreeing answers be predicted from the common record?

27 December 2026 (New York) · Finite inequality and conditional application for review · [Prediction test](WILSON_SECOND_READING.md) · [Different alternating-cut test](WILSON_GUARD_AGREEMENT.md) · [Sharp conductance inequality](https://doi.org/10.1214/ECP.v12-1269)

## 1. A test using only three bits

Use the four cuts $(U,X,Y,W)$ of [the prediction argument](WILSON_SECOND_READING.md). Let $I=(U,W)$ denote the record known to both readers. The first also reads $X$ and the second also reads $Y$. Take $0<\phi<1$. The proposed hypothesis, with nonnegative error $\delta$, is this.

For every pair of binary decisions $E=E(X,I)$ and $F=F(Y,I)$, there is a binary decision $C=C(I)$ satisfying
$$
     \boxed{\displaystyle
           \phi\big(\Pr(E\ne C)+\Pr(F\ne C)\big)
                           \le \Pr(E\ne F)+\delta .}               \tag{1}
$$
Every probability is an ordinary expectation in the original law. It is enough to test separately gauge-invariant functions of the cuts for application to gauge-invariant prediction. One may work on cut orbit spaces throughout. The prime difficulty is the quantifier over all two readers at once for a given error.

Write $\rho=\sqrt{1-\phi^2}$. We will prove that for every $|A(X,I)|\le1$,
$$
       \mathbb E\operatorname{Var}(A\mid Y,I)\ \ge\
         \phi^2\,\mathbb E\operatorname{Var}(A\mid I)
                           -\frac{32\phi}{1-\phi^2}\delta.          \tag{2}
$$
The loss in the fraction is just a square. The right side can use the actual variance even when bits with small unconditional probabilities are poorly predicted. We allow errors in the law as a whole and do not take a supremum of ratios over exceptional pin pairs.

For the Wilson problem fix $a,\ell$, and impose (1) on each geometry with $j$ fixed, with $\delta$ tending to zero in ordered upper limit. Under the [local reconstruction hypotheses](WILSON_LOCAL_TO_SELECTED.md#1-statement), the strict condition
$$
                        \phi>1/\sqrt{a+1}                          \tag{3}
$$
then suffices for a physical gap with the rate (3) of [the prediction argument](WILSON_SECOND_READING.md#1-a-sufficient-inequality-linear-in-the-four-cut-law) at $c=\phi^2$. For example take $a=100$ and $\phi=1/10$. If the disagreement is one part in a thousand then the sum of errors from a common decision can be as large as one part in a hundred, plus the vanishing term. At $a=10^4$ the allowed factor is 100. These are sufficient inequalities, **open** for the refining Wilson measures.

## 2. Conditional level sets with an integrated error

For a given pair of decisions put $m=(\Pr(E=1\mid I)+\Pr(F=1\mid I))/2$. The infimum of the sum of common-decision errors is $2\mathbb E\min(m,1-m)$, attained by deciding whether $m>1/2$. In particular (1) implies
$$
               \Pr(E\ne F)\ge 2\phi\,\mathbb E m-\delta
                                 \qquad(m\le1/2\text{ a.s.}).      \tag{4}
$$
Take the disjoint union of the two readers' spaces with half of each marginal. A sample pair $(Z,Z')$ is the two actual readers in a uniformly chosen order, so both have this mixture law and the common $I$ is the same. The following is a direct version of the [sharp Cheeger calculation](https://doi.org/10.1214/ECP.v12-1269) with conditional centering.

Take $0\le G\le4$ on the union supported on at most half the mixture given $I$, almost surely. Write $v=\mathbb E G(Z)^2$ and $w=\mathbb E[G(Z)G(Z')]$. Apply (4) to the two restrictions of $\{G^2>t\}$ and integrate $0<t<16$. This gives
$$
  2\phi v-16\delta\le\mathbb E|G(Z)^2-G(Z')^2|
      \le \sqrt{(2v-2w)(2v+2w)} .
$$
Since $\rho^2+\phi^2=1$, we have
$$
        \rho w+\phi(\phi v-8\delta)
              \le \rho w+\phi\sqrt{v^2-w^2}\le v .
$$
Thus $w\le\rho v+8\phi\delta/\rho$. No lower bound on the variance is needed.

Now take any signed function $H$ with $|H|\le2$, centered on the union given $I$. Subtract a conditional median $M=M(I)$ and apply that estimate to both positive and negative parts of $H-M$. A measurable median is obtained by using quantiles of the conditional distribution, equivalently rational thresholds. The two parts have disjoint supports and all cross terms in their signed product are nonpositive. Adding gives
$$
      \mathbb E[H(Z)H(Z')]+\mathbb E M^2
            \le \rho(\mathbb E H(Z)^2+\mathbb E M^2)
                       +16\phi\delta/\rho.
$$
The median terms can be discarded together.

Use $A_0=A-\mathbb E[A\mid I]$, $B_0=\mathbb E[A_0\mid I,Y]$, and take $H=\rho A_0$ on the first reader and $H=B_0$ on the second. The last inequality becomes
$$
     \rho\|B_0\|_2^2
        \le\frac{\rho}{2}\big(\rho^2\|A_0\|_2^2+\|B_0\|_2^2\big)
               +16\phi\delta/\rho .
$$
This proves (2) by subtracting the predicted variance from $\|A_0\|_2^2$. For the gauge version, the conditional mean of an invariant reading at gauge-related raw pins can be chosen invariant by averaging. Consequently the conditional means used here agree with those on orbit spaces.

## 3. Two variations

In the application one needs (2) only on $A=A(X,W)$. Thus the left decision in (1) can be restricted to a threshold on a score $A(X,W)$ with a pin-dependent threshold and a choice of upper or lower tail. In the proof the threshold includes both the conditional mean and the conditional median, while the score itself is unchanged.

Conversely (2) with coefficient $c$ and error $e$ for **all** $A=A(X,I)$ implies (1) with $\phi=c/(4+c)$ and $\delta=4e/(4+c)$. In fact apply (2) to $\mathbf1_E$. The prediction error using $(Y,I)$ is at most $q=\Pr(E\ne F)$. A majority decision $C(I)$ for $E$ has error at most twice $\mathbb E\operatorname{Var}(\mathbf1_E\mid I)$, at most $2(q+e)/c$. Add the error for $F$ by the triangle inequality to obtain the claim. The two conversions give different constants. Sharpness of the **variance** threshold does not assert sharpness of (3) for binary tests.

