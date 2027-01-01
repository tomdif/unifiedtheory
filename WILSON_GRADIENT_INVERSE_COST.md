# An inverse-coupling error in the squared gradient estimate

27 December 2026 · Proof for review · [Previous estimate](WILSON_GRADIENT_SCALING.md) · [Signed Taylor estimate](WILSON_SPECTATOR_DETOURS.md#3-general-covariant-taylor-forms) · [Conditional variance](WILSON_SHARP_POSTERIOR_GAP.md)

## 1. Result

Use the ordinary four-dimensional $SU(2)$ Wilson measure $\mu_b$, the $J\ge1$ [normalized isotropic scale-two observations](WILSON_PINNED_ENERGY.md#1-model-and-conclusion) at the same bare $b$ and $N=2^J$. Use periodic rectangles with all fine periods divisible by $N$ and at least $\sqrt b$. Let $f$ be smooth and gauge invariant on the original links and $H(V)=\mathbb E[f\mid V]$ on the final output. Use $g_e=|\nabla_e f|$, $\mathcal E(f)=\sum_e\mathbb E_{\mu_b}g_e^2$, $\mathcal E_q(f)=\sum_e\|g_e\|_{L^q(\mu_b)}^2$. Put
$$
      \mathcal A(H)=\mathbb E\left(\|\nabla_V H\|^2+
                           \tfrac1{4000}\|D_V\nabla_V H\|^2\right),
$$
where $D_V$ is the [covariant difference](WILSON_COVARIANT_VELOCITY.md#2-substituting-parallel-transports) in the terminal frames. The gradients use the unit round metric.

There is a polynomial $P=C N^a$ such that for $b\ge P$ one has
$$
 \boxed{\displaystyle
      \mathcal A(H)\le (N^2+P/b)\,\mathcal E(f)
                   +e^{-\sqrt b/P}\mathcal E_4(f)
                   +e^{-b/P}\mathcal E_{2(P+1)}(f) .}                 \tag{1}
$$
The constants are uniform in the periods and in $f$. No assumption on the realized observations or curvatures is required. A tradeoff, for integers $1\le L\le\sqrt b/P_0$, is
$$
     \mathcal A(H)\le (N^2+P/L^2)\mathcal E(f)
                +P e^{-b/(P L)}\mathcal E_4(f)
                +e^{-b/P}\mathcal E_{2(P+1)}(f)                      \tag{2}
$$
where $P_0$ is a fixed polynomial. Increase the threshold polynomial on $b$ to permit $L=\lfloor\sqrt b/P_0\rfloor\ge\sqrt b/(2P_0)$ in (2), then absorb polynomial prefactors in exponential rates to get (1). These are early-scale estimates with no assertion of a sign for the correction to $N^2$.

## 2. The deterministic matrix to expand

Work in the simultaneous tree section with no extra retained links. Use the full finest gradient $h$ of $f$ including tree entries, whose individual magnitudes are unchanged in the section. Use $A(V)$ for the derivative of the stationary center $Z^0(V)$ on the finest links and $B$ for the finest regular correction of [the posterior continuity equation](WILSON_POSTERIOR_CONTINUITY.md#1-statement). Both have zero tree entries. Write $G_U$ for the [infinitesimal gauge map](WILSON_COVARIANT_VELOCITY.md#1-conventions) on the realized finest field, and $G_Z$ for that map at $Z^0$. Use the [longitudinal adjustment $T$](WILSON_FILTERED_LIFT.md) and [positive factor $C$](WILSON_MATRIX_ENERGY_LIFT.md), with the [transport substitution](WILSON_COVARIANT_VELOCITY.md#2-substituting-parallel-transports) on all cover images. Put
$$
          M=A+G_U T[V]+B,\qquad M_0=A+G_Z T[V].
$$
As $G_U^* h=0$, the continuity equation and [its summed residual estimate](WILSON_GRADIENT_SCALING.md#2-deterministic-regular-term) give
$$
     \nabla_V H=u+\mathcal Y,\qquad
     u=\mathbb E[M^* h\mid V],\qquad
       \mathbb E|\mathcal Y|^2\le e^{-b/P}\mathcal E_{2(P+1)}(f).      \tag{3}
$$
Only the **realized** gauge map cancels in this identity.

Consider the final matrix
$$
          R=N^{-2}M_0^*M_0+D_V^*D_V/2000+C[V]^* C[V]-I .
$$
It obeys the [covariant Taylor hypotheses](WILSON_COVARIANT_TAYLOR_FORM.md#1-reduction-to-a-signed-first-variation). Here are the verifications.

* At identity $M_0$ is the exact filtered flat convolution, since the freely moving center has the unfiltered derivative at identity and $G_Z$ is the flat gauge map there. Thus $R(1)=0$ as a matrix by [the local factorization (1)](WILSON_MATRIX_ENERGY_LIFT.md#1-why-a-positive-factor-is-needed) periodized to these periods.
* The center and its derivative are covariant under final translations and rotations, taking lower rotations constant on the final cells. They repeat on repeated fields and perturbations by uniqueness with the [cover cutoff convention](WILSON_COVARIANT_VELOCITY.md#3-the-actual-stationary-derivative). The same assertions hold for $T[V]$, $C[V]$, $D_V$, since paths transform at their two endpoints and the periodization keeps all images. Adjoints also repeat. Indeed on a larger repetition the matrices commute with the subgroup of translations by smaller periods, so do their adjoints. For repeated tests divide inner products by the number of copies to identify the smaller adjoint. These facts give the required properties for products.
* Through two derivatives the center factors use at most three derivatives of $Z$ from [the stationary estimates](WILSON_PROTECTED_STACK.md#2-coercivity-and-a-smooth-center). For each convolution a derivative inserts a bounded operator at a visited edge. The first and second derivatives cost at most a quadratic polynomial of the cover path length, including repeated visits. The exponential locality pays for this and leaves exponential decay in the diameter of the endpoints and derivative sites. In products the joint diameter is at most the sum of those for the factors with shared indices. Reserve part of the exponent to sum over those indices, with polynomial costs by shell counting. This proves the two derivative bounds also for $R$.

Apply [the signed Taylor estimate (4)](WILSON_SPECTATOR_DETOURS.md#3-general-covariant-taylor-forms) with allowance $1/4000$. Drop the positive $C$ term to obtain
$$
 N^{-2}\|M_0 a\|^2\le\|a\|^2-\|D_V a\|^2/4000+
                                \sum_v (P/L^2+W_v)|a_v|^2,           \tag{4}
$$
where $0\le W_v\le P$ and $\mathbb E W_v\le P e^{-b/(P L)}$. Throughout, an increase in a polynomial multiplying an error is allowed. The length constant $P_0$ is fixed after selecting the allowances.

## 3. Averaging before taking the norm

In (4) we may replace $\|M_0 a\|^2$ by $\mathbb E[\|M a\|^2\mid V]$ with the same form of errors, simultaneously for all $a$. To check this write $\Delta=M-M_0=B+(G_U-G_Z)T[V]$. The estimates of [the regular Gram calculation (1)](WILSON_TRANSPORT_EXPANSION.md#1-one-extra-power-after-averaging) hold for $\Delta$,
$$
    |\mathbb E[\Delta_{ev}\mid V]|+
     \mathbb E[|\Delta_{ev}|^2\mid V]
               \le P e^{-d(e,v)/P}\big(b^{-1}+J_e(V)\big),
                \qquad \Pr(J_e=1)\le e^{-b/P}.                       \tag{5}
$$
Indeed the part added to $B$ uses the difference of two adjoints at the single link $e$, times a deterministic localized row. At a tree link the difference vanishes. Otherwise, when $J_e=0$, Taylor-expand the smooth adjoint in the cut log at that link, using the conditional **signed** first moment $O(P/b)$ and second moment $O(P/b)$ in the cited calculation, with the exponentially small probability of leaving the inner chart. The uniform bound suffices for $J_e=1$. This gives (5). The matrices $M,M_0$ themselves have deterministic entry bounds $P e^{-d(e,v)/P}$.

Expand $M^*M$ at fixed $V$. The two cross terms use the first bound in (5), the quadratic one uses conditional Cauchy at each row of $\Delta$. In the resulting absolute form use $2|a_v||a_w|\le |a_v|^2+|a_w|^2$ and sum one of the exponentials. The additional weights are bounded by
$$
                    P/b+P\sum_e e^{-d(e,v)/P} J_e .
$$
These are of the permitted form, since $L\le\sqrt b$ and the sum has polynomial deterministic bound and exponentially small first moment. This proves the replacement. Averaging after estimating the absolute size of the fluctuation in the cross terms would lose the power of $b$ in (5).

## 4. Dual estimate on gradients

Let $Z_1=D_V^*D_V/4000$, $H_V=I+Z_1$, $a=H_V u$ with $u$ from (3). The conditional version of (4) gives
$$
 \begin{aligned}
 2\langle u,H_Vu\rangle
  &\le N^2\mathbb E[|h|^2\mid V]+N^{-2}\mathbb E[|M a|^2\mid V]\\
  &\le N^2\mathbb E[|h|^2\mid V]+\langle u,H_V u\rangle+
                              \sum_v(P/L^2+W_v)|a_v|^2 .
 \end{aligned}
$$
Use $(1+z)^2(1-z)\le 1+z$ on the nonnegative spectrum of $Z_1$. The weights can now be pushed to the finest gradients. Specifically
$$
             |a_v|^2\le P\sum_e e^{-d(e,v)/P}
                                           \mathbb E[|h_e|^2\mid V]
$$
by the deterministic localization of $H_V M^*$ and Cauchy. Thus after expectation the last error is bounded by
$$
              (P/L^2)\mathcal E(f)+
                      P e^{-b/(P L)}\mathcal E_4(f)
$$
by shell summation and Cauchy with $\|W_v\|_2\le(\|W_v\|_\infty\mathbb E W_v)^{1/2}$. This use of an entrywise estimate is confined to the error.

Finally use (3) in the $H_V$ norm with squared triangle factors $1+1/b$ and $1+b$. Its operator norm is at most $1+16/4000$. The leading extra $N^2/b$ is absorbed in $P/L^2$, and a factor linear in $b$ is absorbed by decreasing the last exponential rate. This proves (2) and hence (1).

For fixed $J$ and families with the two higher-norm ratios to $\mathcal E(f)$ growing at most polynomially in $b$, (1) gives leading squared amplification at most $N^2+O_J(1/b)$. The result compares an original Wilson input with its actual output. Applying it to that output as a *new Wilson input* would require another theorem. In particular $P$ can grow as a power of $2^J$ and the full continuum range of depths is still outside this proof.

