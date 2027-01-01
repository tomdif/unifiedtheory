# Differential of the relative frame on a low spatial mode

28 December 2026 (New York) · Proof for review · [Gauge differential](WILSON_RELATIVE_COULOMB_SLICE.md) · [Slow readings](WILSON_CONDITIONAL_SLOW_READINGS.md)

## 1. Restoring the section

Use [the relative linear notation](WILSON_RELATIVE_COULOMB_OPERATORS.md) and $h=B^{-1}$, $B\le m\le B^{1+1/2000}$. At fixed successful exterior take the representative $\exp(hX_e)$ of the free links in the relative section with $[X]_\beta\le 2M$. All estimates in this note are deterministic. The section is well-defined and smooth on its open enlargement by the [injectivity and gauge estimates](WILSON_RELATIVE_COULOMB_SLICE.md), using a slightly larger constant in the radius if necessary.

At this representative write $v$ for any free-link velocity in the initial vertex frames, using the curves $\exp(t v_e)\exp(h X_e)$. Let $\dot X$ denote the variation of the representative logs after restoring the linear constraint $d_0^*X=0$ by interior gauges. In the notation of [the gauge Jacobian §3](WILSON_RELATIVE_COULOMB_SLICE.md#3-gauge-jacobian),
$$
 \begin{aligned}
       \xi&=B\,\mathcal L(hX)^{-1}v,\\
       \theta&=\Delta_0^{-1/2}\mathcal M(hX)^{-1}
                                    \Delta_0^{-1/2}d_0^*\xi,\\
       \dot X&=\xi-T(hX)\theta .
 \end{aligned}                                                        \tag{1}
$$
Indeed $\xi$ is the uncorrected scaled log variation. Adding the velocity of an interior gauge action with parameter $h\theta$ subtracts $T(hX)\theta$ by its definition. Applying $d_0^*$ gives the unique equation solved in (1). In particular
$$
     \|\xi-B v\|\le C h M B\|v\|,\qquad
         \|d_0\theta\|\le C B\|v\|,\qquad
          \|\theta\|\le C m B\|v\|.
$$
Use the uniform inverse bound for $\mathcal M$, the isometry $d_0\Delta_0^{-1/2}$ and ordinary Dirichlet Poincaré. This also gives $\|\dot X\|\le C B(1+h M m)\|v\|$, a polynomial bound for arbitrary derivatives of readings of the coordinates at first order.

## 2. Low direction estimate

Write $|a|_1^2=\langle a,\Delta a\rangle$. For a unit vector $a\in\mathcal H$ with $|a|_1\le K/m$, $K$ fixed, the differential obeys
$$
   \boxed{\displaystyle
       |\langle a,\dot X\rangle-B\langle a,v\rangle|
                                      \le C_K B^{1-1/125}\|v\| .}    \tag{2}
$$
The estimate is relative to the factor $B$ in the log derivative. Apply (1) and use $d_0^*a=0$. The term of $T(hX)\theta$ that remains to first order is $h X_e\times(\theta_x+\theta_y)$ for $e=xy$, with a remainder bounded in norm by $C h^2 M^2\|d_0\theta\|$. Replacing $\theta_y$ by $\theta_x$ costs $C h M\|d_0\theta\|$. It suffices to bound the pairing of $X_e$ with the product of the entry of $a$ and a tail-site component of $\theta$.

Use the decomposition from [the form estimate (1)](WILSON_RELATIVE_COULOMB_SLICE.md#1-a-small-form-bound-for-the-link-list):
$$
       X=d_1^*d_1 L_N X+H^N X,\qquad
       \|d_1 L_N X\|_\infty\le C N M,\qquad
       \|H^N X\|_\infty\le C M N^{-3/16}.
$$
On each face, subtract the value of $\theta$ at its base in the curl of $\theta_x a_e$. The remaining terms consist of differences of $\theta$ times a free entry of $a$, and the removed term is the base value times the curl of $a$. This applies also to faces touching the boundary since $\theta$ is zero there and free lists have zero tangential extension. Consequently
$$
         \|d_1(\theta_x a_e)\|_{\ell^1}\le
           C(\|d_0\theta\|\|a\|+\|\theta\|\,|a|_1)
                              \le C_K\|d_0\theta\| .
$$
Use this estimate in the adjoint curl term, and Cauchy and $\|\theta\|\le C m\|d_0\theta\|$ for the smoothed term. The two costs with the factor $h$ are bounded by
$$
           C_K h M(N+m N^{-3/16})\|d_0\theta\|
                                        \le C_K' B^{-1/125}\|d_0\theta\|.
$$
This proves (2). The calculation at a representative applies at every point of its gauge orbit after transporting the input velocity by the fixed gauge carrying the point to that representative. It is an actual derivative of the invariant relative coordinates along the free variables, with no derivative in the exterior.

