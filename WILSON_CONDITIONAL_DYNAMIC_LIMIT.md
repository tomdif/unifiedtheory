# A conditional free Maxwell diffusion limit on a growing bare Wilson cube

28 December 2026 (New York) · Proof for review · [Semigroup comparison](WILSON_CONDITIONAL_GAUSSIAN_DYNAMICS.md) · [Guide](WILSON_CONDITIONAL_DYNAMICS_GUIDE.md)

## 1. Path-space statement

Use the ordinary four-dimensional $SU(2)$ Wilson law with coefficient $b$, $B=\sqrt b\to\infty$, $B\le m\le B^{1+1/2000}$ and all periods greater than $400m$. At the [good exteriors](WILSON_POSTERIOR_MEAN_RESPONSE.md#1-exteriors-and-a-restricted-joint-law) of probability $1-O(B^{-\infty})$, run the stationary diffusion on all links touching the interior $m^4$ vertex cube, with fixed exterior. Write $A_B(t),F_B(t)$ for its conditionally centered and scaled relative potential and curvature on a cube of unit side as defined in [the path comparison](WILSON_CURVATURE_PATH_LIMIT.md#1-result), with smooth extension by cutoff. One unit of $t$ means $m^2/b$ units of free-link Langevin time in the unit three-sphere product metric.

For $s>1$, $u>2$ and $0<T_0<\infty$,
$$
  \boxed{\displaystyle
        (A_B,F_B)\Rightarrow(A_\infty,d A_\infty)
                  \quad\text{in } C([0,T_0];\mathcal H_{-s,1}
                                                  \oplus\mathcal H_{-u,2}) .} \tag{1}
$$
Use the [series spaces of the static result](WILSON_CONDITIONAL_MAXWELL_LIMIT.md#1-fields-and-topology). The potential $A_\infty$ has independent centered stationary Ornstein–Uhlenbeck coordinates in the continuum transverse basis including color, with covariance at times $t,t'$ in the coordinate of label $q$ given by
$$
                 \frac{\exp(-\pi^2 |q|^2 |t-t'|)}{\pi^2 |q|^2}.
$$
The limit holds along every sequence of allowed good exteriors, and thus also for the joint law with the conditional centering. The cutoff changes paths only with probability $O(B^{-\infty})$ by [the section persistence estimate (3)](WILSON_CONDITIONAL_PATH_BOUNDS.md#2-persistence-of-the-section-for-the-trajectory).

## 2. Fixed modes

For finitely many normalized readings $f_i$ of [the smooth mode construction](WILSON_CONDITIONAL_SLOW_READINGS.md), the [comparison (1)](WILSON_CONDITIONAL_GAUSSIAN_DYNAMICS.md#1-semigroup-estimate-uniform-in-time) implies convergence of every finite-time joint distribution to the corresponding independent Gaussian dynamics as $r_i=m^2 w_{q_i}$ tend to $\pi^2|q_i|^2$. To see this test products of smooth bounded functions with bounded first two derivatives at an increasing list of times. Starting at the last time, apply the Markov property to the actual process. Replace the resulting conditional heat of the last function by the Gaussian semigroup on the readings. Its $L^1$ error is bounded by the semigroup estimate times a constant for the other bounded factors by stationarity. The new function at the preceding time is the product of its original test with the Gaussian evolution of the later test. Its first two derivatives remain bounded since the Gaussian evolution contracts derivative norms. Iterate a fixed number of times. Use the initial Gaussian projection law and continuity in the rates for the last comparison. Real and imaginary parts of characteristic functions suffice.

For these modes, (1) of [the path estimates](WILSON_CONDITIONAL_PATH_BOUNDS.md#1-a-stationary-increment-estimate) and (1) of the smooth mode construction give $L^p$ increments bounded by $C_p|t-t'|^{1/2}$ for any fixed even $p$, uniformly along the sequence. The dyadic increment argument there implies tightness in continuous paths. Multiply the normalized mode by $1/(l\sqrt{w_q})$ with $l=m+1$ and use the direction rotation tending to identity as in [the continuum normalization](WILSON_CONDITIONAL_MAXWELL_MODES.md#2-a-continuum-normalization). This proves the claimed potential limit on any finite frequency set. On those frequencies the rescaled discrete curl tends to exterior differentiation on the series, and the actual centered curvature differs from that curl by a term tending to zero in mean square supremum by [the nonlinear path estimate (1)](WILSON_CURVATURE_PATH_LIMIT.md#1-result).

## 3. All frequencies and the limit process

For a potential coefficient $v_q$ use [the bounds (1) and (4)](WILSON_CONDITIONAL_PATH_BOUNDS.md), interpolating for any $0<\theta<1$. For any fixed even $p\ge2$,
$$
      \|v_q(t)-v_q(t')\|_p
          \le C_p\min(|q|^{-1},|q||t-t'|^{1/2})
          \le C_p |q|^{-1+2\theta}|t-t'|^{\theta/2}.
$$
Choose $\theta$ with $2\theta<\min(s-1,u-2)$ and $p>2/\theta$. By the dyadic estimate the $L^p$ norm of its time supremum is at most $C_{p,T_0}|q|^{-1+2\theta}$. For its rescaled discrete curl the bound is $C'_{p,T_0}|q|^{2\theta}$ since $l |s(q)|\le\pi |q|$. There are $O(r^3)$ modes in a shell $r\le |q|<r+1$. Thus the expected squared path norm of the tail above frequency $L$ for the potential and its discrete curl is bounded by
$$
        C_{p,T_0}\sum_{r\ge \lfloor L\rfloor}
                   \big(r^{1+4\theta-2s}+r^{3+4\theta-2u}\big)
                                               \longrightarrow0 .
$$
For the target series the stationary Gaussian formula gives an $L^p$ increment bound $C_p\min(|q|^{-1},|t-t'|^{1/2})$ by $1-e^{-x}\le\min(1,x)$. In particular it obeys the same bounds above, so the series and its derivative converge in mean square in the corresponding path spaces by the tail estimate and completeness. The finite-mode convergence now extends to the full paths by approximation with bounded Lipschitz tests and the same tail bounds. The uniform comparison to the actual curvature finishes (1).

All time rates in (1) refer to the added configuration diffusion parameter. The four arguments of the continuum fields are rescaled lattice coordinates inside a polynomially growing bare cube. This statement does not give the survival of a positive physical energy at macroscopic Euclidean time separation.

