# Uniform posterior moment estimates on the Wilson section

27 December 2026 (New York) · Proof for review · [Centers and observation law](WILSON_MASSIVE_CONDITIONAL_CENTER.md) · [Marginal Hessian](WILSON_SMOOTHED_WILSON_HESSIAN.md)

## 1. Small Hessian perturbation

Use all parameters of [the relative operators](WILSON_RELATIVE_COULOMB_OPERATORS.md) and any successful exterior with $[Y]_\beta\le C A$. Let $z$ range over [the convex region $\mathcal Z_Y$](WILSON_SMOOTHED_WILSON_DOMAIN.md#1-the-observation-domain), $u=C_\kappa(\kappa z-q_\partial)$. On $\mathcal H$ consider for $0\le t\le1$
$$
       d\mu_t(X)\propto {\bf1}_{\mathcal D}(X)
            \exp\!\left(-\tfrac12\langle X-u,H_\kappa(X-u)\rangle
                           -t W(X)\right)dX,\qquad H_\kappa=\Delta+\kappa .
$$
At $t=1$ this is the actual posterior of [the observation formula (2)](WILSON_MASSIVE_CONDITIONAL_CENTER.md#1-two-conditional-variables), denoted by $\mu_z$ there. We use $C_\kappa$ as inverse of $H_\kappa$ on $\mathcal H$, extended by zero off it.

For ambient free-coordinate derivatives the nonlinear term has the bounds
$$
             \|\nabla W\|_\infty\le C h M^2,\qquad
               \|W''\|_{\rm op}\le C h M                              \tag{1}
$$
on the domain, where $W''$ can also be restricted to $\mathcal H$. Use the action minus the full curl quadratic on the ambient space and the actual volume factor. The price of each face has Taylor expansion starting with half the squared curl of the unscaled logs, with all higher derivatives bounded on this fixed local chart. Every link meets a bounded number of faces, so after the scaling $h^{-2}$ the nonlinear first derivatives cost $C h M^2$ per coordinate and each row sum of nonlinear second derivatives costs $C h M$. Use [the volume bounds (3)](WILSON_RELATIVE_GAUGE_JACOBIAN.md#2-uniform-derivative-bounds) for the remaining terms. No small estimate on the total nonlinear action is asserted.

Thus for $d_B=C h M/\kappa=O(B^{-9/10})$ with sufficiently large absolute constant, the Hessian of the potential of $\mu_t$ lies between $(1-d_B)H_\kappa$ and $(1+d_B)H_\kappa$ on $\mathcal H$. In particular [the convex variance and linear tail bounds](WILSON_CONVEX_QUADRATIC_SCORES.md) hold uniformly with $\alpha=1-d_B$ and $C=C_\kappa$ on that space.

## 2. The mean stays away from the boundary of the section

Write $\bar X_t=\mathbb E_{\mu_t}X$. Uniformly in all parameters above,
$$
 \boxed{\displaystyle
        \|\bar X_t-u\|_\infty\le C h M^2 \kappa^{-1}\log(2m)+O(B^{-\infty}),
       \quad
       \Pr_{\mu_t}([X]_\beta>3M/4)=O(B^{-\infty}).}                    \tag{2}
$$
At $t=0$ start with the unrestricted Gaussian of center $u$ and covariance $C_\kappa$. Since $[u]_\beta\le M/8$ and segment sums have variance at most $C r$ on length $r$, restriction to $\mathcal D$ removes at most $O(B^{-\infty})$ probability by Gaussian tails and a union bound. It changes each mean by $O(B^{-\infty})$ by the diagonal variance bound and Cauchy. Thus $[\bar X_0]_\beta<M/4$ for large $B$.

Suppose $[\bar X_t]_\beta\le M/2$. The same union bound using [the linear tail inequality (2)](WILSON_CONVEX_QUADRATIC_SCORES.md#2-linear-and-quadratic-tests) around this mean proves the probability estimate in (2). For integration by parts choose a smooth cutoff $\chi$ on the subspace equal to one for $[X]_\beta\le3M/4$, zero for $[X]_\beta\ge7M/8$, between zero and one. A product of scalar cutoffs of the squared segment magnitudes divided by $M^2 r^{2\beta}$ suffices. Its gradient is bounded by a fixed polynomial in $B$ since there are only polynomially many segments and all entries on the support are bounded by $M$.

Integrate a constant direction derivative of $\chi$ against the smooth interior density, then remove $\chi$ using the probability estimate. The mean of the score differs from zero by $O(B^{-\infty})$ in norm. Indeed all scores on the domain have polynomial size by (1), the linear term and the dimension bound. Multiplying by $C_\kappa$ gives
$$
       \bar X_t-u=-t C_\kappa\mathbb E_{\mu_t}\nabla W+
                                                        O(B^{-\infty}).
$$
Use $\|C_\kappa\|_{\infty\to\infty}\le C\kappa^{-1}\log(2m)$ from the projection bound and scalar geometric expansion to obtain (2). In particular
$$
       [\bar X_t-u]_\beta\le l^{1-\beta}\|\bar X_t-u\|_\infty=o(1)
$$
since $l=m+1\le 2 B^{1+1/2000}$. This improves the assumed bound to $[\bar X_t]_\beta<M/4$. Continuity in $t$ on the compact integration domain proves the estimate on the full interval. In particular the posterior mean is bounded by $2\epsilon$ off $E_{3N}$ and by $M$ everywhere, for sufficiently large $B$.

## 3. Covariance precision

Uniformly for the same parameters,
$$
   (1-C' B^{-9/10})C_\kappa\preceq\operatorname{Cov}_{\mu_t}(X)
                       \preceq(1+C' B^{-9/10})C_\kappa .             \tag{3}
$$
The upper bound is immediate from convexity. For the lower bound take $b_0\in\mathcal H$ with $\langle b_0,C_\kappa b_0\rangle=1$, and $v=C_\kappa b_0$. Then $\|b_0\|$ and $\|v\|$ are polynomially bounded uniformly. Write $U_t$ for the smooth part of the negative log density. Integrate derivatives in direction $v$ of $\chi\langle b_0,X-\bar X_t\rangle$ and of $\chi\,\partial_v U_t$ against $\mu_t$. Removing the cutoff costs $O(B^{-\infty})$ uniformly as in §2, giving
$$
 \begin{aligned}
   \mathbb E_{\mu_t}\langle b_0,X-\bar X_t\rangle\,\partial_v U_t
                         &=1+O(B^{-\infty}),\\
   \mathbb E_{\mu_t}(\partial_v U_t)^2
      &=\mathbb E_{\mu_t}\partial_v^2 U_t+O(B^{-\infty})
                              \le 1+d_B+O(B^{-\infty}).
 \end{aligned}
$$
Cauchy proves the lower bound. It follows also that every single covariance entry differs from its Gaussian value by $O(B^{-9/10})$ by the bounded diagonal of $C_\kappa$. These comparisons are uniform on the entire convex $z$-domain. They do not require that its particular point be likely.

