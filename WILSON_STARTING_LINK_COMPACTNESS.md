# Compactness and variance for starting-link updates

28 December 2026 (New York) · Proof for review · [The Schur bound](WILSON_SHELL_SCHUR_BOUND.md) · [Heat transfer](WILSON_STARTING_HEAT_LIMIT.md)

## 1. Result

Use [the starting-link geometry](WILSON_STARTING_LINK_SHELL.md), including the optional subset $U'=F_-\cup T'$, $T'\subset T$. Write $P_{U'}$ for conditional expectation off $U'$ and put
$$
      \mathcal D_{U'}(g)=\frac{m^2}{b}\mathbb E|\nabla_{U'}g|^2 .
$$
Take real $|g|\le1$ smooth in $U'$ and invariant at the sites of $I_-$. They can depend arbitrarily on the exterior $Y_0$ of $U'$. Then
$$
   \boxed{\displaystyle
        V_{U'}(g)=\|g-P_{U'}g\|_2^2\le
                         C\mathcal D_{U'}(g)+O(B^{-\infty}).}         \tag{1}
$$
Moreover, for the same finite list $f^{(N)}$ of normalized **outer** readings as in [the touching-box approximation](WILSON_MODE_COMPACTNESS.md#1-a-conditional-compactness-estimate), there are functions $G_{Y_0}$ bounded by one and Lipschitz with constant $C N$ such that
$$
       \|g-G_{Y_0}(f^{(N)})\|_2^2
               \le \frac C{N^2}\mathcal D_{U'}(g)+o_N(1).            \tag{2}
$$
The error tends to zero for fixed $N$, uniformly in $g$. The constants in these estimates are independent of the chosen subset of the tangential layer.

## 2. Posterior estimates

Use the good exteriors, joint law and observation of [the starting-link construction](WILSON_STARTING_LINK_OBSERVATION.md#2-one-observation-and-a-joint-convex-set). Write $g_0(X,R)$ for the representative reading, $\bar g(z,R)$ for its posterior mean, and
$$
           A_{Y_0}=\mathbb E_*(|\nabla_X g_0|^2+|\nabla_R g_0|^2).
$$
At fixed $(z,R)$ the posterior on $X$ is as in [the touching proof §2](WILSON_MODE_COMPACTNESS.md#2-the-auxiliary-observation). Hence
$$
       \mathbb E_*|g_0-\bar g|^2\le C\kappa^{-1} A_{Y_0},
                \qquad \mathbb E_*|\nabla_z\bar g|^2\le C A_{Y_0}.
$$
For $\nabla_R\bar g$ differentiate at fixed $z$. Along $r$ the derivative is the posterior expectation of $\partial_r g_0$ minus the posterior covariance of $g_0$ with
$$
                      \langle q_r,X\rangle+W_R[r]
$$
since the other terms of the differentiated potential depend only on $(z,R)$. This random score has standard deviation at most $C\|r\|$. In fact
$$
    \langle q_r,(\Delta+\kappa)^{-1} q_r\rangle\le\|d_T r\|^2
$$
by $q_r=d_1^*d_T r$ and $\|d_1(\Delta+\kappa)^{-1/2}\|\le1$ on $\mathcal H$. Use posterior Poincaré and [the bound for $W_R$](WILSON_SHELL_SCHUR_BOUND.md#3-cancellation-in-the-interior-and-control-on-the-layer). Cauchy in each **unit direction**, then taking the supremum before integrating, gives
$$
                     \mathbb E_*|\nabla_R\bar g|^2
                                   \le C\kappa^{-1} A_{Y_0}.
$$
There is no factor equal to the number of layer links.

Set $Z=J^{1/2}z$, with $J=\kappa\Delta(\Delta+\kappa)^{-1}$, using the inner relative operator. No centering is needed for this choice. By [the Schur comparison (1)–(2)](WILSON_SHELL_SCHUR_BOUND.md#1-a-comparison-form-including-the-pins), in $(Z,R)$ the marginal negative log Hessian is at least a fixed positive multiple of identity on the convex domain. The [convex variance inequality](WILSON_CONVEX_QUADRATIC_SCORES.md#1-variance-inequalities) and $J^{-1}=\Delta^{-1}+\kappa^{-1}$ bound $\operatorname{Var}_*\bar g$ by $C(m^2+\kappa^{-1})A_{Y_0}$. Add the posterior cost, use [the gradient comparison (4)](WILSON_STARTING_LINK_OBSERVATION.md#2-one-observation-and-a-joint-convex-set) and discard the exceptional mass for the bounded reading. This proves (1), since $\kappa^{-1}\ll m^2$.

## 3. A finite observation in inner coordinates

Let $P$ now select the inner modes with $|q|\le N$, oriented in the same colors as at the shared upper corner with the outer cube. The boundary construction keeps precisely that corner frame. Repeat the argument with an additional observation $y=PZ+G/N$ for independent standard normal $G$. In $(Z,R)$ the new conditional Hessian is at least $c\,1+N^2(P^*P\oplus0)$. As in [the low observation proof](WILSON_MODE_COMPACTNESS.md#2-the-auxiliary-observation), the conditional variance of $\bar g$ integrated in $y$ is bounded by
$$
         C(m^2/N^2+\kappa^{-1}) A_{Y_0}.
$$
Indeed on $PZ$ the variance inequality gains $N^{-2}$, on its complement in $Z$ the norm of $J^{-1}$ is at most $C(m^2/N^2+\kappa^{-1})$, and on $R$ the derivative cost itself is $C\kappa^{-1} A_{Y_0}$. Convolving the conditional mean with the observation noise gives a function $H_{Y_0}(PZ)$ bounded by one, of Lipschitz constant at most $N$, with the same estimate for the squared approximation error by Jensen. Adding the posterior error and averaging over good exteriors gives the right side of (2) with $H_{Y_0}(PZ)$ as approximant on the restricted joint law. It remains to identify its arguments.

## 4. Returning to the common outer basis

Let
$$
            L_a=\chi(X)\sqrt{\lambda_{-,a}}\,\langle a_-,X\rangle
$$
on the inner chart, where $a_-$ is the normalized inner mode at side $m-1$, $\lambda_{-,a}$ its eigenvalue and $\chi$ the [smooth inner cutoff](WILSON_CONDITIONAL_SLOW_READINGS.md#1-definition). Use zero outside the chart. It depends on $F_-$ and the exterior of $U'$, with no dependence on the free tangential variables $R$ since the boundary frames are fixed at that exterior. This use of the chart does not require membership of $R$ in its log domain. The chart for $X$ alone is well-defined by the relative gauge uniqueness. Use zero at unsuccessful exteriors. All these readings and gradients have polynomial bounds.

For every fixed list of modes, writing $L$ for the vector, the mean square difference of $L$ from $PZ$ under the restricted joint law, averaged over good exteriors, tends to zero. Indeed use $z=X+\kappa^{-1/2}\xi$ before restriction. For each mode the noise contribution to $PZ$ has second moment at most $C_N/(m^2\kappa)$ before the observation cut. The factor on $\sqrt{\lambda_{-,a}}\langle a_-,X\rangle$ is $(\kappa/(\lambda_{-,a}+\kappa))^{1/2}$, differing from one by $O_N(1/(m^2\kappa))$. Even the crude size bound $C_N m M$ for this coordinate suffices. The cutoff failures have negligible probability by [the entry estimate](WILSON_STARTING_LINK_SHELL.md#2-boundary-frames-depending-only-on-the-exterior-of-u). The discarded probability in the integrals and the normalization use only the averaged and conditional bounds of the joint law.

We also have
$$
                     \|\nabla_{U'}(L_a-f_a)\|_2=o_N(B/m).
$$
On $F_-$ use [the relative gradient comparison](WILSON_RELATIVE_GAUGE_RESPONSE.md#2-low-direction-estimate) for the uncentered inner coordinate and for the outer mode. The matching in [the common corner proof](WILSON_BARE_OVERLAP_TEST.md#2-inner-frames-and-the-missing-layer) applies, with identity rotation at that corner. It uses only small segment logs in both frames. The translated inner and restricted outer trig lists differ by $o_N(1)$ in counting norm, by continuity of the finite-frequency sine and cosine factors and the polarization rotations. The factors in their gradient estimates have ratio tending to one. On $T'$ only the outer gradient remains and its leading normalized list has squared mass $O_N(m^{-1})$ there by the entry bound $C_N m^{-2}$ on at most $C m^3$ links. Use polynomial bounds on exceptional events.

Apply (1) by polynomial rescaling to get
$$
           \|L-f^{(N)}-b(Y_0)\|_2=o_N(1),
                          \qquad b(Y_0)=P_{U'}(L-f^{(N)}).
$$
Translate the arguments of $H_{Y_0}$ by $b(Y_0)$ to define $G_{Y_0}$. The preceding estimates, fixed Lipschitz bound and removal of the product and observation restrictions for bounded readings prove (2). No uniform bound on the shift $b(Y_0)$ is needed. In particular the [finite dictionary argument](WILSON_MODE_COMPACTNESS.md#4-a-fixed-dictionary) applies verbatim to $G_{Y_0}$ using the second moments of the outer readings. It applies to the positive-time heat of arbitrary bounded $I_-$-invariant inputs since the scaled heat energy bound uses only the spectral theorem.

