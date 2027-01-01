# Uniform control of the nonlinear curvature remainder along the heat path

28 December 2026 (New York) · Proof for review · [Path estimates](WILSON_CONDITIONAL_PATH_BOUNDS.md) · [Joint limit](WILSON_CONDITIONAL_DYNAMIC_LIMIT.md)

## 1. Result

In the [relative field normalization](WILSON_CONDITIONAL_MAXWELL_LIMIT.md), take the stationary conditional diffusion $V_t$ of $\mathfrak L=(m^2/b)L_F$ at any good exterior. Let $A_B(t),F_B(t)$ use the same conditional centering as there and the outer cutoff $\chi$ of [the reading construction](WILSON_CONDITIONAL_SLOW_READINGS.md#1-definition), multiplying the centered lists before extension by zero. By [the trajectory estimate (3)](WILSON_CONDITIONAL_PATH_BOUNDS.md#2-persistence-of-the-section-for-the-trajectory) this change only affects an exceptional set of paths on fixed intervals, with probability $O(B^{-\infty})$.

Let $\mathcal D_B$ be the continuum-series map on this finite mode range taking the wedge product with $l\,s(q)$ on the $q$ coefficients, as in [the curl comparison](WILSON_CONDITIONAL_MAXWELL_LIMIT.md#2-proof). For every $u>2$, $T_0<\infty$,
$$
    \boxed{\displaystyle
        \mathbb E_F\sup_{0\le t\le T_0}
                  \|F_B(t)-\mathcal D_B A_B(t)\|_{-u,2}^2
                                      \le C_{u,T_0} B^{-3/2000}.}    \tag{1}
$$
Here $\mathbb E_F$ on paths includes the randomness of the stationary diffusion at that exterior.

## 2. Scalar estimates

Take any discrete normalized face mode $a$ including a color. Its sup norm is at most $4l^{-2}$. Write $Y_a$ for the corresponding coefficient of the remainder in (1) at a sample. Then for every fixed $p\ge2$,
$$
        \|Y_a\|_{L^p_F}\le C_p B^{-3/2000},\qquad
        \|\sqrt{\Gamma(Y_a,Y_a)}\|_{L^p_F}\le C_p B^{7/5000}.          \tag{2}
$$
For the first bound repeat [the curvature proof §§2–3](WILSON_RELATIVE_CURVATURE_FLUCTUATIONS.md#2-posterior-comparison) with the centered Lipschitz moment estimate in [the path proof §3](WILSON_CONDITIONAL_PATH_BOUNDS.md#3-moments-of-mode-readings). Concretely before the negligible cutoff and centering changes, subtract first the posterior mean. This costs $C_p h M\kappa^{-1/2}$ since the free log gradient of the tested remainder is at most $C h M$ on the section. The posterior mean as a function of $z$ has gradient bounded by
$$
          C h(\epsilon+ M\sqrt{N/m}+h M^2/\kappa)+O(B^{-\infty})
$$
by the same uniform derivative calculation. Its centered $L^p$ norm costs $C_p m$ times that bound by marginal Poincaré and the centered moment argument. All cutoffs or restrictions can be removed or restored in this estimate at $O(B^{-\infty})$ cost because the observables are polynomially bounded. This proves the first estimate in (2).

For the second estimate, transfer the uniform free log gradient bound $C h M$ to the free links by [the general bound following (1)](WILSON_RELATIVE_GAUGE_RESPONSE.md#1-restoring-the-section). Include the square root of the time scaling in $\Gamma$. This gives $C m h M (1+h M m)$, at most $C' B^{7/5000}$ since $hm\le B^{1/2000}$ and $M=B^{1/5000}$. Terms from differentiating the outer cutoff have negligible moments. This proves (2).

## 3. Interpolation in time

By [the stationary increment inequality (1)](WILSON_CONDITIONAL_PATH_BOUNDS.md#1-a-stationary-increment-estimate) and stationarity with (2), for any even $p\ge2$,
$$
 \begin{aligned}
    \|Y_a(V_t)-Y_a(V_s)\|_p
      &\le C_p\min\{B^{-3/2000},B^{7/5000}|t-s|^{1/2}\}\\
      &\le C_p B^{-3/4000}|t-s|^{1/8}.
 \end{aligned}
$$
Use powers $3/4,1/4$ in the interpolation, rounding the resulting exponent $-31/40000$ upwards. At $p=16$ the dyadic supremum estimate (2) of the same path note therefore bounds the expected squared time supremum of each mode by $C_{T_0} B^{-3/2000}$. Sum in the squared norm using $\sum_q(1+|q|^2)^{-u}<\infty$ in four dimensions. This proves (1).

