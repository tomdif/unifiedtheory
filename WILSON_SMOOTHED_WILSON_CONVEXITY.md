# Convexity of the noisy Wilson coordinates at increasing box sizes

27 December 2026 (New York) · Proof for review · [Trace evaluation](WILSON_FLAT_LOOP_DETERMINANT.md) · [Conditional variance](WILSON_CONDITIONAL_WILSON_VARIANCE.md)

## 1. Lower bound on the observation domain

Use the [relative parameters](WILSON_RELATIVE_COULOMB_OPERATORS.md) and observation law at a successful exterior, with $z\in\mathcal Z_Y$ of [the observation domain (1)](WILSON_SMOOTHED_WILSON_DOMAIN.md#1-the-observation-domain). Let $\Psi$ be minus the log density of $z$ for the full restricted section law. Put
$$
 \lambda_m=12\sin^2\!\left(\frac{\pi}{2(m+1)}\right),
       \qquad \lambda_*=\frac{\kappa\,\lambda_m}{\kappa+\lambda_m}.
$$
Uniformly in these $z$ and the permitted exterior data,
$$
 \boxed{\displaystyle
        \Psi''(z)\succeq
            (1-C B^{-1/1000})\,\kappa\Delta C_\kappa
       \succeq (1-C B^{-1/1000})\,\lambda_*\,1_{\mathcal H} .}          \tag{1}
$$
Here $1_{\mathcal H}$ denotes the identity on the ordinary divergence-free space. The convex set concerns an **auxiliary observation** of gauge-fixed links. No such claim is made for the original action on general configurations.

Take $v\in\mathcal H$ and $a=\kappa C_\kappa v$. By [the one-loop lower bound (1)](WILSON_RELATIVE_VARIANCE_CORRECTION.md#1-statement) and [the cancellation with finite-size error](WILSON_FLAT_LOOP_DETERMINANT.md#3-removing-the-puncture),
$$
   \Psi''(z)[v,v]\ge |a|_1^2+\kappa^{-1}\|\Delta a\|^2
       -C\big(h\omega/m+h^2 B^{-1/250}+h^2 B^{-1/100}\big) E(a)
       -O(B^{-\infty})\|v\|^2 .
$$
Here $\omega=\epsilon+M\sqrt{N/m}+MR/m=O(B^{-1/500})$. By the relative sine bound, $\|a\|^2\le C m^2 |a|_1^2$, and so $E(a)\le C' m^2 |a|_1^2$. Since $h m\le B^{1/2000}$, the coefficient error relative to $|a|_1^2$ is at most
$$
         C\big(B^{1/2000-1/500}
              +B^{2/2000-1/250}+B^{2/2000-1/100}\big)
                                       \le C' B^{-1/1000}.
$$
By [the kinetic identity (2)](WILSON_SMOOTHED_WILSON_HESSIAN.md#1-exact-curvature-comparison-up-to-the-restriction-error), the positive sum is $\kappa\langle v,\Delta C_\kappa v\rangle$. The increasing multiplier $\kappa x/(\kappa+x)$ on $x\ge\lambda_m$ has minimum $\lambda_*\ge c m^{-2}$ for large $B$. Thus the remaining error is absorbed and (1) follows.

## 2. Variance for the auxiliary marginal

The set $\mathcal Z_Y$ is a compact convex body with nonempty interior. Applying [the convex variance bound (1)](WILSON_CONVEX_QUADRATIC_SCORES.md#1-variance-inequalities) after a constant linear change of variables gives for smooth $g$,
$$
  \operatorname{Var}_{\rho_Y(\cdot\mid\mathcal Z_Y)}g
        \le (1+C B^{-1/1000})
             \mathbb E_{\rho_Y(\cdot\mid\mathcal Z_Y)}
                       \|\nabla g\|^2_{(\kappa\Delta C_\kappa)^{-1}},
       \qquad
       (\kappa\Delta C_\kappa)^{-1}
                  =\Delta^{-1}+\kappa^{-1}1_{\mathcal H} .            \tag{2}
$$
All inverses here act on $\mathcal H$. In particular $\lambda_*^{-1}$ is an upper bound on this matrix norm. Smoothness of $\Psi$ on a neighborhood follows from convolution. The variance estimate at a fixed successful exterior is for the marginal restricted only after the convolution. The posterior from which it was derived is the unmodified conditional on $z$ within the section.

