# Centered nonlinear Wilson curvature in relative frames

28 December 2026 (New York) · Proof for review · [Conditional mode basis](WILSON_CONDITIONAL_MAXWELL_MODES.md) · [Limit](WILSON_CONDITIONAL_MAXWELL_LIMIT.md)

## 1. A comparison for smeared faces

Use [the conditional projection setting](WILSON_LOG_PROJECTION_LAW.md), including the same exteriors of overwhelming probability. On success of the relative section, take the plaquettes in that representative with fixed tangential boundary logs $Y$ and free logs $X$, all scaled by $B=\sqrt b$. Set
$$
     \mathcal F_p=B\operatorname{Im} P_p(\exp(hX),\exp(hY)),
                                       \qquad h=B^{-1},
$$
and use zero on failure. Keep the faces meeting a free edge. For a face test $a$ of norm at most one, write $\tau(a)$ for its norm on the strip within $5N+5$ steps of any boundary plane, using the base vertex. Use $N=\lfloor B^{1/20}\rfloor$, $M=B^{1/5000}$, $\epsilon=B^{-1/500}$ and $\kappa=B^{-1/50}$. Then at each such exterior
$$
 \boxed{\begin{aligned}
  \left\|\left\langle a,\mathcal F-\mathbb E_F\mathcal F
                         -d_1(X-\mathbb E_F X)\right\rangle\right\|_{L^2_F}
    &\le C h M\kappa^{-1/2}\\
    &\quad+C m h\left(\epsilon+M\tau(a)+h M^2/\kappa\right)
                                                    +O(B^{-\infty}).
 \end{aligned}}                                                       \tag{1}
$$
Here $L^2_F$ uses just the conditional distribution given the exterior. The test may be chosen from that exterior. In particular if $\|a\|_\infty\le C_0 l^{-2}$, $l=m+1$, the right side is at most $C_1 B^{-3/2000}$ by $\tau(a)\le C_2\sqrt{N/m}$ and $hm\le B^{1/2000}$. No estimate for an uncentered curvature mean is involved.

## 2. Posterior comparison

Use the [restricted joint law](WILSON_POSTERIOR_MEAN_RESPONSE.md#1-exteriors-and-a-restricted-joint-law). On this law define
$$
          f(X)=\langle a,\mathcal F-d_1X-d_\partial Y\rangle .
$$
The last term is a fixed exterior constant. By expanding the face products,
$$
     \nabla f(X)=h\,\nabla\langle a,Q(X,Y)\rangle+e(X),\qquad
                     \|e(X)\|\le C h^2 M^2 ,
$$
where $Q$ is the quadratic list of ordered crosses in [the plaquette expansion](WILSON_RELATIVE_CUBIC_BOUNDS.md#2-moving-a-difference-in-the-cubic-term). Indeed the linear terms are the two curls and the remaining gradient after these displayed terms costs $C h^2 M^2$ per face before multiplication by its test entry. Sum squares using bounded local incidence. The ambient free derivatives are used here, with orthogonal projection for the subspace gradient.

Since $\|\nabla f\|\le C h M$, [posterior convexity](WILSON_PINNED_WILSON_MOMENTS.md#1-small-hessian-perturbation) gives at fixed $z\in\mathcal Z_Y$
$$
        \operatorname{Var}_{\mu_z}(f)\le C h^2 M^2/\kappa,\qquad
       \|\mathbb E_{\mu_z}\nabla f\|
                 \le C h(\epsilon+M\tau(a)+h M^2).                   \tag{2}
$$
For the second inequality the leading derivative is linear in $(X,Y)$ so insert the posterior mean. It is at most $2\epsilon$ off the $3N$ strip and at most $C M$ everywhere by [the mean estimate §2](WILSON_PINNED_WILSON_MOMENTS.md#2-the-mean-stays-away-from-the-boundary-of-the-section). This is the reason for using the strip norm of the test.

## 3. Derivative of the posterior average

Write $g(z)=\mathbb E_{\mu_z}f$. Differentiate the Gaussian observation and integrate by parts in the section, using the cutoff in the posterior mean estimate, to obtain
$$
 \begin{aligned}
       \nabla_z g
         &=\kappa\operatorname{Cov}_{\mu_z}(X,f)\\
         &=\kappa C_\kappa
                 \big(\mathbb E_{\mu_z}\nabla f-
                          \operatorname{Cov}_{\mu_z}(\nabla W,f)\big)
                                                   +O(B^{-\infty}).
 \end{aligned}
$$
In the second line pair the posterior score $(\Delta+\kappa)(X-u)+\nabla W$ with $f-g(z)$ on the subspace. All terms are polynomially bounded on the section and $\mu_z$ gives negligible mass to the cutoff change. The extension of $C_\kappa$ by zero incorporates projection. By [the nonlinear Hessian bound (1)](WILSON_PINNED_WILSON_MOMENTS.md#1-small-hessian-perturbation), $\|W''\|_{\rm op}\le C h M$. Apply posterior Poincaré to every unit direction of $\nabla W$ and use (2) with Cauchy, giving
$$
    \|\operatorname{Cov}_{\mu_z}(\nabla W,f)\|\le C h^2 M^2/\kappa.
$$
Since $\kappa C_\kappa$ is a contraction, (2) gives $\|\nabla_z g\|\le C h(\epsilon+M\tau(a)+h M^2/\kappa)+O(B^{-\infty})$.

The restricted observation marginal has Poincaré constant at most $C m^2$ by [the convexity comparison](WILSON_SMOOTHED_WILSON_CONVEXITY.md#2-variance-for-the-auxiliary-marginal). Use this for $g$ and add the posterior variance in (2). This proves (1) on the restricted joint law. Remove the restrictions by [the exterior estimate (1)](WILSON_POSTERIOR_MEAN_RESPONSE.md#1-exteriors-and-a-restricted-joint-law), since the entire face and link lists and their zero extensions have polynomially bounded norms. Only normalized centered quantities have been compared.

