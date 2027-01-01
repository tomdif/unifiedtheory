# Separating mean and fluctuating gradients under convex conditioning

27 December 2026 (New York) · Proof for review · [Application to Wilson observations](WILSON_PINNED_WILSON_MOMENTS.md)

## 1. Variance inequalities

Let a finite-dimensional Euclidean space carry a probability with density proportional to $\mathbf 1_D e^{-U}$ for a compact convex set $D$ with nonempty interior and $U$ smooth near $D$. Suppose $\nabla^2 U\succeq \alpha C^{-1}$ on $D$, with $\alpha>0$ and $C$ a fixed positive definite matrix. Use $\|v\|_C^2=\langle v,C v\rangle$. Then every smooth real $f$ on a neighborhood satisfies
$$
 \boxed{\displaystyle
   \operatorname{Var}(f)
       \le \alpha^{-1}\|\mathbb E\nabla f\|_C^2
        +(2\alpha)^{-1}\mathbb E\|\nabla f-\mathbb E\nabla f\|_C^2 .}   \tag{1}
$$
In particular the ordinary upper bound is $\alpha^{-1}\mathbb E\|\nabla f\|_C^2$, and $\operatorname{Cov}(X)\preceq\alpha^{-1}C$ for the identity random vector $X$. The factor $1/2$ on the second part of (1) will be important for quadratic tests.

For proof rescale by $X=C^{1/2}y$ and take $C=1$. First suppose the boundary smooth. Solve $L q=f-\mathbb E f$ with $\partial_\nu q=0$ for $L=-\Delta+\nabla U\cdot\nabla$. The Neumann solvability and integrated formula used here are the Euclidean cases of [Kolesnikov and Milman, §2.4 and Theorem 1.1](https://arxiv.org/pdf/1310.2526). The boundary contribution to $\int(Lq)^2$ is the second fundamental form evaluated on the tangential gradient, with the sign making it nonnegative on convex sets. Thus
$$
       \operatorname{Var}(f)\ge
                \mathbb E\|\nabla^2 q\|_{\rm HS}^2+
                                    \alpha\mathbb E|\nabla q|^2 .
$$
Since the left side equals $\mathbb E\langle\nabla f,\nabla q\rangle$, Cauchy first gives the ordinary upper bound. Now apply this upper bound to each component of $\nabla q$ as a reading, with no boundary condition on the reading. The right side above is bounded below by
$$
      \alpha|\mathbb E\nabla q|^2
                  +2\alpha\mathbb E|\nabla q-\mathbb E\nabla q|^2 .
$$
Separate the means in the pairing with $\nabla f$ and use weighted Cauchy with these two weights. Its square is at most the right side of (1) times $\operatorname{Var}(f)$, which proves the estimate.

For a general convex body approximate from the interior by smooth convex bodies converging in volume. For example translate an interior point to zero, mollify the convex gauge of the body with mollifiers supported in radius $s$, add $s |x|^2$, and use the sublevel at $1-\sqrt{s}$. The gauge is Lipschitz by the inscribed ball, so these bodies lie inside for small $s$ and contain each fixed smaller concentric dilation eventually. Strict convexity and the low value at zero give smooth boundary. Dominated convergence on $D$ proves (1) on the limit. No uniform regularity constant for the approximants is used.

## 2. Linear and quadratic tests

The covariance bound holds also after a tilt by any linear functional, since the Hessian stays fixed. Integrate it twice for the log moment generating function along a direction $b_0$, with the linear term subtracted, to get
$$
   \Pr(|\langle b_0,X-\mathbb E X\rangle|\ge r)
                  \le2\exp\left(-\frac{\alpha r^2}{2\|b_0\|_C^2}\right)
                           \quad (b_0\ne0,\ r>0).                    \tag{2}
$$
For $Q$ a real quadratic polynomial with symmetric Hessian $D_Q$ and $m_0=\mathbb E X$, formula (1) gives
$$
  \operatorname{Var}(Q)\le
      \alpha^{-1}\|\nabla Q(m_0)\|_C^2+
      \frac1{2\alpha^2}\operatorname{Tr}(C D_Q C D_Q).               \tag{3}
$$
Indeed the centered gradient is $D_Q(X-m_0)$, so the covariance bound applies to the second part. The coefficient on the trace at $\alpha=1$ is exactly the centered Gaussian coefficient. When restricted to a linear subspace these formulas use its Euclidean gradients. Equivalently one can use the ambient derivatives and extend $C$ by zero on the orthogonal complement.

