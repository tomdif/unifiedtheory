# Round gradients with an exponentially small residual

27 December 2026 · Proof for review · [Earlier gradient theorem](WILSON_GRADIENT_INVERSE_COST.md) · [Four-dimensional form](WILSON_FOUR_DIMENSIONAL_FORM.md) · [Local reading estimates](WILSON_LOCAL_READING_ERRORS.md)

## 1. Statement

Use the ordinary $SU(2)$ Wilson stack with $J\ge1$ successive normalized scale-two observations as in [the inverse-cost estimate](WILSON_GRADIENT_INVERSE_COST.md#1-result), common bare coefficient $b$, either $\alpha=12$ or $\alpha=12.015/\sqrt{1+0.05^2}$, $N=2^J$. Assume all fine periods are divisible by $N$ and at least $\sqrt b$. For smooth gauge-invariant $f$ of the original field alone, $H=\mathbb E[f\mid V]$ at the actual final field, write
$$
   \mathcal E_q(f)=\sum_e\|\,|\nabla_e f|\,\|_q^2,\quad
   \mathcal E(f)=\mathcal E_2(f),\quad
   \mathcal A(H)=\mathbb E\left(\|\nabla_V H\|^2+
                              \tfrac1{4000}\|D_V\nabla_V H\|^2\right).
$$
These use round metrics. Let $\mathcal V_{0,P}(f)$ be [the sum of local fourth-moment errors (1)](WILSON_LOCAL_READING_ERRORS.md#1-actual-probabilities-and-local-variation). For some polynomial $P=C N^a$ and $b\ge P$, we have
$$
  \boxed{\displaystyle
    \mathcal A(H)\le (N^2+P/b)\mathcal E(f)
         + e^{-b/P}\min\{\mathcal E_{2(P+1)}(f),\ \mathcal V_{0,P}(f)\}.}
                                                                         \tag{1}
$$
In particular one may replace the minimum by $\sum_e(\delta_e f)^2$ or by the number of final cells meeting the support times $(\operatorname{osc} f)^2$ after increasing $P$, by [the elementary bounds (6)](WILSON_LOCAL_READING_ERRORS.md#4-simple-deterministic-bounds). The estimate allows arbitrary periods meeting the size and divisibility assumptions, without curvature restrictions on the sampled data.

## 2. Conditional estimate on the lifting matrix

In the notation of [the inverse-cost proof §§2–3](WILSON_GRADIENT_INVERSE_COST.md#2-the-deterministic-matrix-to-expand), use $h$ for the finest full gradient in the simultaneous section, $M_0$ for the adjusted stationary lift and $M=A+G_U T[V]+B$ for the adjusted regular velocity at the sampled field. Gauge invariance and the compact continuity equation give
$$
                w=\nabla H=\mathbb E[M^*h\mid V]+\mathcal Y .
$$
Use the same matrix
$$
                 R=N^{-2}M_0^* M_0+D_V^*D_V/2000+C[V]^*C[V]-I.
$$
The verification of its two Taylor hypotheses in that proof is unchanged, including the flat identity and the periodization with all images. Apply [the four-dimensional form (4)](WILSON_FOUR_DIMENSIONAL_FORM.md#3-general-localized-covariant-matrices) with allowance $1/4000$ and $L=\lfloor\sqrt b/P_0\rfloor\ge\sqrt b/(2P_0)$ by enlarging the threshold. Discard the positive $C[V]$ square. The deterministic diagonal cost is at most $P/b$, and now the exceptional contribution has expectation at most $P e^{-b/P}$ per site.

Use [the conditional Gram replacement in §3](WILSON_GRADIENT_INVERSE_COST.md#3-averaging-before-taking-the-norm) without any change. There the additional deterministic cost is $P/b$ and the added terms are an exponentially decaying convolution of indicators with expectation at most $e^{-b/P}$. Thus with $Z=D_V^*D_V/4000$,
$$
 \begin{aligned}
        N^{-2}\mathbb E[\|M a\|^2\mid V]
          &\le\langle a,(I-Z)a\rangle+(P_1/b)\|a\|^2+
                                           \sum_v q_v |a_v|^2,\\
          0\le q_v&\le P_1,\qquad \mathbb E q_v\le e^{-b/P_1}.
 \end{aligned}                                                          \tag{2}
$$
We need only the first moment of these new weights. In particular no assertion about joint tails of the posterior Gram corrections is needed.

## 3. Duality with the true output derivative

Put $a=(I+Z)w$, $T=\langle w,a\rangle$ and $\tau=(4P_1+2)/b\le1$. Then $\|a\|^2\le2T$ since $\|D_V^*D_V\|\le16$. Also $\langle a,(I-Z)a\rangle\le T$ since $(1+z)^2(1-z)\le1+z$ for $z\ge0$. From the representation of $w$ and Young's inequality,
$$
 2(1+\tau)T
   \le (1+\tau)^2 N^2\mathbb E[\|h\|^2\mid V]
      +N^{-2}\mathbb E[\|M a\|^2\mid V]+2(1+\tau)\langle a,\mathcal Y\rangle.
$$
Substitute (2), move the terms in $T$ to the left and use the spare $\tau T$ on the cross term. This gives
$$
     T\le (N^2+P/b)\mathbb E[\|h\|^2\mid V]+
                           \sum_v q_v|a_v|^2+C b\|\mathcal Y\|^2 .     \tag{3}
$$
The numerical bounds are uniform since $(1+\tau)^2N^2\le N^2+P/b$ and $2\tau-2P_1/b\ge\tau$.

For the local version, [the exchange bounds (2)](WILSON_LOCAL_READING_ERRORS.md#1-actual-probabilities-and-local-variation) give
$$
   \sum_v\|\,|a_v|\,\|_3^2\le P b^2\mathcal V_{0,P}(f),\qquad
                \mathbb E\|\mathcal Y\|^2\le e^{-b/P}\mathcal V_{0,P}(f).
$$
Indeed $I+Z$ has uniformly bounded finite stencil. Use $\mathbb E q_v |a_v|^2\le\|q_v\|_3\|\,|a_v|\,\|_3^2$, with $\|q_v\|_3\le P_1^{2/3} e^{-b/(3P_1)}$. Take expectation in (3) and absorb polynomial prefactors into the exponential.

For the gradient version use [the residual inequality (3)](WILSON_POSTERIOR_CONTINUITY.md#1-statement) and Hölder, giving $\mathbb E\|\mathcal Y\|^2\le e^{-b/P}\mathcal E_{2(P+1)}(f)$. To pay the $q_v$ terms use the deterministic exponential envelope on $M$ from [the regular velocity estimate](WILSON_GRADIENT_INVERSE_COST.md#3-averaging-before-taking-the-norm). Namely
$$
     |a_v|^2\le P\sum_e e^{-d(v,e)/P}\mathbb E[|h_e|^2\mid V]
                         +P\sum_u e^{-d(v,u)/P}|\mathcal Y_u|^2 .
$$
Multiply by $q_v$, take expectation using Cauchy for the first part and the deterministic bound for the second, then sum over $v$. The shell sums are polynomial and $\mathcal E_4\le\mathcal E_{2(P+1)}$. Increase $P$ to cover both bounds. Since $\mathbb E T=\mathcal A(H)$ this proves (1).

This calculation strengthens the earlier rare term $e^{-\sqrt b/P}\mathcal E_4$ to the exponential rate in $b$ at fixed depth. The coefficient of the ordinary energy still has an unsigned $P/b$ correction. The estimates do not control a sequence with $J$ proportional to $b$, nor do they supply a final infrared gap.
