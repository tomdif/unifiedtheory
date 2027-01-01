# A reverse bound for quadratic posterior scores

28 December 2026 (New York) · Proof for review · [Posterior bounds](WILSON_PINNED_WILSON_MOMENTS.md) · [Two-sided curvature](WILSON_TWO_SIDED_SMOOTHED_HESSIAN.md)

## 1. Estimate in centered coordinates

Use the [conditional log section and observations](WILSON_RELATIVE_COULOMB_GUIDE.md) with $B=\sqrt b$ and $B\le m\le B^{1+1/2000}$. At any successful exterior and any $z\in\mathcal Z_Y$ take the posterior $\mu_z$ on the section. All estimates in this note are uniform over these choices. Let $C=C_\kappa$ on $\mathcal H$ and use the coordinates
$$
      y=C^{-1/2}(X-\mathbb E_{\mu_z}X),\qquad
        d=B^{-9/10}.
$$
For a symmetric matrix $D$ and vector $g$ on $\mathcal H$,
$$
  \boxed{\displaystyle
    \operatorname{Var}_{\mu_z}(\tfrac12 y^*D y+g^* y)
       =\tfrac12\|D\|_{\rm HS}^2+|g|^2+
                          O(d)(\|D\|_{\rm HS}^2+|g|^2).}               \tag{1}
$$
All coordinates here are real. The earlier [convex test](WILSON_CONVEX_QUADRATIC_SCORES.md) supplies an upper bound. The lower bound uses the distance of the posterior from the boundary in the probability estimates.

In these coordinates write $U$ for the negative log density without the domain indicator, and $r=\nabla U-y$. By [the posterior estimate §§1–3](WILSON_PINNED_WILSON_MOMENTS.md),
$$
     \|\nabla r\|_{\rm op}\le C_0 d,\qquad
     \|\operatorname{Cov}(y)-1\|_{\rm op}\le C_0 d,\qquad
                  |\mathbb E r|=O(B^{-\infty}).
$$
Indeed the first two statements use the Hessian and covariance comparisons there. For the mean use $\mathbb E y=0$ and integrate by parts with the cutoff there. Under this coordinate change the operator norms, domain diameter, gradient of the cutoff and scores on the domain are polynomially bounded. In particular for a vector field $V$ on this centered set with it and its first derivatives polynomially bounded,
$$
      \mathbb E[V\cdot(y+r)]=\mathbb E\operatorname{div}V+O(B^{-\infty})
                                                                        \tag{2}
$$
by the same cutoff with the appropriate polynomial loss. The ordinary convex variance inequality gives $\|\operatorname{Cov}(r)\|_{\rm op}\le C_1 d^2$ by testing scalar components along arbitrary unit vectors.

## 2. Proof of the quadratic comparison

By homogeneity assume $\|D\|_{\rm HS}^2+|g|^2=1$. Write $Q=\tfrac12 y^*D y$ and $Q_0=Q-\mathbb E Q$. Then $\mathbb E|Dy|^2=\|D\|_{\rm HS}^2+O(d)$, so $\operatorname{Var}(Q)\le C_2$ by the ordinary convex variance bound. Moreover
$$
     \operatorname{Var}(r\cdot Dy)\le
           C_3\mathbb E\big[|(\nabla r)^* D y|^2+|D r|^2\big]
                                                   \le C_4 d^2 .
$$
For the second term use the covariance and mean bounds on $r$ and the Hilbert–Schmidt norm of $D$. This avoids a dimension factor multiplying $d^2$.

Apply (2) to $V=Q_0 D y$. The trace term in its divergence has zero expectation since $\mathbb E Q_0=0$. Thus
$$
       2\operatorname{Var}(Q)+\operatorname{Cov}(Q,r\cdot D y)
                           =\mathbb E|Dy|^2+O(B^{-\infty}).
$$
The covariance is $O(d)$ by Cauchy. Likewise (2) with $V=Q_0 g$ gives
$$
       \operatorname{Cov}(Q,g^* y)=-\operatorname{Cov}(Q,g^* r)
                                +O(B^{-\infty})=O(d)
$$
since $\mathbb E Dy=0$. The linear variance is $|g|^2+O(d)$ by the covariance estimate. This proves (1), including its two-sided error. The argument works even for an increasing number of nonzero eigenvalues of $D$.

