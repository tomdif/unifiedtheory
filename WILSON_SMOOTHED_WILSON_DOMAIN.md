# A convex set of typical Wilson observations

27 December 2026 (New York) · Proof for review · [Observation formula](WILSON_MASSIVE_CONDITIONAL_CENTER.md) · [Posterior comparison](WILSON_PINNED_WILSON_MOMENTS.md)

## 1. The observation domain

Use [the same parameters](WILSON_RELATIVE_COULOMB_OPERATORS.md#1-notation-and-boundary-conditions) including $\epsilon=B^{-1/500}$, $M=B^{1/5000}$, $\kappa=B^{-1/50}$ and $N=\lfloor B^{1/20}\rfloor$. At a successful exterior $Y$, define the following set in the space $\mathcal H$ of observations:
$$
   \mathcal Z_Y=\left\{z:\ u=C_\kappa(\kappa z-q_\partial),\quad
                  [u]_\beta\le M/8,\quad
                 \|{\bf1}_{E_{3N}^c}u\|_\infty\le \epsilon\right\}.     \tag{1}
$$
The conditions are convex in $z$. The set has nonempty interior since $u$ is an affine bijective coordinate on $\mathcal H$ and zero is an interior center. It is compact since the segment norm controls the supremum and the dimension is finite.

When the original sample belongs to $\mathscr A$ in [the section construction](WILSON_RELATIVE_GAUGE_JACOBIAN.md#1-exact-restriction-of-the-conditional-law), draw the independent observation of [the Gaussian construction](WILSON_MASSIVE_CONDITIONAL_CENTER.md#1-two-conditional-variables). Then
$$
       \boxed{\displaystyle
          \Pr(\mathscr A^c)+\Pr(\mathscr A,\ z\notin\mathcal Z_Y)
                                                =O(B^{-\infty}).}    \tag{2}
$$
Both probabilities use the original exterior distribution. There is no conditioning on a typicality event before specifying the exterior measure.

For proof first restrict to $[X]_\beta\le C_* A\log(2m)$ using (1) of the section construction. By [the deterministic bounds (4)–(5)](WILSON_MASSIVE_CONDITIONAL_CENTER.md#2-contribution-of-the-interior-sample) the sample and boundary parts of the center in total then have segment norm at most $C A\log(2m)=o(M)$ and supremum outside the strip at most
$$
                        C\kappa^{3/16} A\log(2m)+O(B^{-1})
                                                 =o(\epsilon).
$$
For the remaining noise $\sqrt\kappa\, C_\kappa\xi$, its covariance satisfies $\kappa C_\kappa^2\preceq C_\kappa$. Thus for any straight segment of length $r$ the component sum has variance at most $C r$ by [the line variance estimate](WILSON_RELATIVE_COULOMB_OPERATORS.md#2-kernels-and-line-norm). The noise at any one coordinate has variance at most $C\kappa\log(2m)$ by (7) there. A Gaussian tail bound gives both the remaining segment allowance and the supremum allowance, with failure smaller than every inverse power, since $2\beta>1$, $M$ grows as a power and $\epsilon^2/(\kappa\log(2m))$ grows at least as a power. There are only polynomially many coordinates and segments. This proves (2).

## 2. A variance reduction with its exact error convention

Let $\mu_Y$ be the law on the section at the given exterior, normalized on $\mathscr A$, and let $\rho_Y$ be the corresponding marginal law of $z$. Let $\mu_z$ denote the full posterior (2) of the Gaussian construction, still on $\mathcal D$. The notation suppresses any other exterior parameters of the reading. Suppose $|f|\le1$ is invariant at $I$ and $f_Y$ denotes its expression on the section. It is evaluated in the original configuration by undoing the chosen boundary change of frames, with any interior representative. Set $g_Y(z)=\mathbb E_{\mu_z} f_Y$. Let $\alpha$ be the conditional probability of $\mathscr A$ at the given exterior, setting it to zero at a failed choice. Then
$$
 \begin{aligned}
   \mathbb E\,\operatorname{Var}(f\mid F^c)
   \ \le\ O(B^{-\infty})+\mathbb E_{\mathrm{ext}}\alpha\bigg[&
       \int_{\mathcal Z_Y}\operatorname{Var}_{\mu_z}(f_Y)\,d\rho_Y(z)\\
           &+\rho_Y(\mathcal Z_Y)\,
             \operatorname{Var}_{\rho_Y(\cdot\mid\mathcal Z_Y)}(g_Y)\bigg].
 \end{aligned}                                                        \tag{3}
$$
For a conditional variance split into the set $\mathscr A$ and its complement, taking the conditional mean on the set as trial constant, the error is at most $4(1-\alpha)$. On the set, use total variance under the observation with no restriction and then use the same trial-constant argument on $\mathcal Z_Y$ for the variance of $g_Y$. Dropping the complementary conditional variance integral costs at most $\rho_Y(\mathcal Z_Y^c)$. These errors after weighting and averaging obey (2). Formula (3) leaves the posterior measure itself unaltered at every $z\in\mathcal Z_Y$.

An energy estimate in the scaled coordinates transfers in the other direction. For $f$ smooth in the free links,
$$
 \begin{aligned}
   \mathbb E_{\mathrm{ext}}\alpha\int_{\mathcal Z_Y}
         \mathbb E_{\mu_z}|\nabla_{\mathcal H} f_Y|^2\,d\rho_Y
             &\le \mathbb E_{\mathrm{ext}}\alpha\int
                                        |\nabla_{\mathcal H} f_Y|^2\,d\mu_Y\\
             &\le h^2\mathbb E|\nabla_F f|^2 .                       \tag{4}
 \end{aligned}
$$
The first inequality removes a restriction on a nonnegative integral. For the second, the map from $X$ to the representative has differential bounded by $h$ since the exponential differential has norm at most one. Gauge invariance at $I$ makes the full gradient norm invariant there and the fixed exterior change is an isometry. No derivative of any exterior dependence occurs in (4).

