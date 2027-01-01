# The one-loop lower bound for the smoothed Wilson density

27 December 2026 (New York) · Proof for review · [Marginal Hessian](WILSON_SMOOTHED_WILSON_HESSIAN.md) · [Trace comparison](WILSON_ONE_LOOP_BOX_TRACE.md)

## 1. Statement

Use [the Taylor and Hessian conventions](WILSON_SMOOTHED_WILSON_HESSIAN.md) and any successful exterior data and $z\in\mathcal Z_Y$. For $v\in\mathcal H$, $a=\kappa C_\kappa v$, $E(a)=\|a\|^2+m^2 |a|_1^2$ and $\omega$ of [the cubic bound (1)](WILSON_RELATIVE_CUBIC_BOUNDS.md#1-deterministic-bounds),
$$
 \boxed{\begin{aligned}
    \Psi''(z)[v,v]\ \ge\ &
       |a|_1^2+\kappa^{-1}\|\Delta a\|^2+h^2\mathcal Q_{\kappa,m}(a)\\
       &-C\big(h\omega/m+h^2 B^{-1/250}\big)E(a)
                             -O(B^{-\infty})\|v\|^2 .
 \end{aligned}}                                                       \tag{1}
$$
The quadratic form is
$$
       \mathcal Q_{\kappa,m}(a)=V''(0)[a,a]
            +\operatorname{Tr}(C_\kappa K_a)
            -\tfrac12\operatorname{Tr}(C_\kappa D_a C_\kappa D_a).
$$
In this note the name one-loop refers to these explicit traces. Inequality (1) is a uniform finite-size inequality, with errors to be compared to the full free kinetic energy. It uses no expansion of a total extensive exponential.

## 2. Expectation of the second derivative

Put $L=(\mathbb E_{\mu_z}X,Y)$ on $\Omega$. By [the posterior bounds (2)](WILSON_PINNED_WILSON_MOMENTS.md#2-the-mean-stays-away-from-the-boundary-of-the-section) it satisfies the hypotheses of [the cubic and quartic estimates](WILSON_RELATIVE_CUBIC_BOUNDS.md). Thus
$$
 \begin{aligned}
   \mathbb E W''[a,a]
    &=h T_3[L,a,a]+h^2\big(\tfrac12 T_4[L,L,a,a]
                 +\operatorname{Tr}(K_a\operatorname{Cov}(X))+V''(0)[a,a]\big)\\
    &\qquad +O(h^3 M^3+h^2 B^{-1/125})\|a\|^2 .
 \end{aligned}
$$
This is the exact second derivative of the cubic and quartic expectation terms with [the Taylor remainder bound (3)](WILSON_SMOOTHED_WILSON_HESSIAN.md#2-taylor-notation) and [the volume estimate (3)](WILSON_RELATIVE_GAUGE_JACOBIAN.md#2-uniform-derivative-bounds). By finite face incidence the absolute sum of the entries of $K_a$ is at most $C\|a\|^2$. Thus changing the covariance to $C_\kappa$ costs $O(B^{-9/10})\|a\|^2$ inside the parentheses by [the covariance bound (3)](WILSON_PINNED_WILSON_MOMENTS.md#3-covariance-precision). Removing the two terms containing $L$ costs at most $C(h\omega/m+h^2\omega^2) E(a)$. This proves the needed estimate for the expectation since $\omega^2=O(B^{-1/250})$.

## 3. An upper bound for the score variance

Use $Q=S_3'(X,Y)[a]$ and $J_a=W'(X)[a]-hQ$. The Hessian of $Q$ in $X$ is $D_a$, with $\|D_a\|_{\rm HS}\le C\|a\|$ by locality. Its gradient at the mean represents $T_3[L,a,\cdot]$. Hence [the quadratic variance inequality (3)](WILSON_CONVEX_QUADRATIC_SCORES.md#2-linear-and-quadratic-tests) with $\alpha=1-d_B$, $d_B=O(B^{-9/10})$, gives
$$
      \operatorname{Var}(Q)\le
       C\omega^2 E(a)+
          \frac1{2(1-d_B)^2}\operatorname{Tr}(C_\kappa D_a C_\kappa D_a).
$$
The trace is nonnegative and at most $C \kappa^{-2}\|a\|^2$ by the Hilbert–Schmidt bound. The cost of replacing $(1-d_B)^{-2}$ by one is at most $C B^{-9/10}\kappa^{-2}\|a\|^2$. In contrast, applying only the ordinary convex variance estimate to $Q$ would cost twice the trace contribution at leading order.

The remainder obeys
$$
         \operatorname{Var}(J_a)\le C\kappa^{-1}h^4 M^4\|a\|^2
$$
by the ordinary estimate and the second bound of the Taylor remainder (3). By Cauchy, including the mixed covariance with $hQ$ costs at most $C h^3 M^2\kappa^{-3/2}E(a)$. Consequently
$$
      \operatorname{Var}(W'[a])\le
           \tfrac{h^2}2\operatorname{Tr}(C_\kappa D_a C_\kappa D_a)
                                        + C h^2 B^{-1/250}E(a).
$$
All indicated powers use $M=B^{1/5000}$ and $\kappa=B^{-1/50}$. Use this last bound with §2 and [the smoothed formula (1)–(2)](WILSON_SMOOTHED_WILSON_HESSIAN.md#1-exact-curvature-comparison-up-to-the-restriction-error) to conclude (1).

