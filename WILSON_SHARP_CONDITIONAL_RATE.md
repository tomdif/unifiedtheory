# Bounded readings at the first conditional Wilson diffusion rate

28 December 2026 (New York) · Proof for review · [Conditional heat](WILSON_CONDITIONAL_GAUSSIAN_DYNAMICS.md) · [Lower threshold](WILSON_CONDITIONAL_WILSON_MIXING.md)

## 1. Weight in a moving spectral window

Use the [conditional mode readings](WILSON_CONDITIONAL_SLOW_READINGS.md) on the same bare four-cubes, with $\mathfrak L=(m^2/b)L_F$ and $r_i=m^2\lambda_i\le K$. The conclusion holds for the joint spectral projections, or for the fiberwise projections at every good exterior. For $\delta=B^{-1/1000}$ take any $0<\eta_B\le 1$ with $\sqrt\delta/\eta_B\to0$. Write $I_i=[r_i-\eta_B,r_i+\eta_B]$. Then
$$
 \boxed{\displaystyle
       \|\mathbf 1_{I_i}(\mathfrak L)\operatorname{sgn}(f_i)\|_2^2
                                             \ge 2/\pi-o(1) .}        \tag{1}
$$
Use either convention for the sign at zero, taking only two values if desired. In particular take a lowest mode, for which $r_i=12 m^2\sin^2(\pi/(2(m+1)))=3\pi^2+O(1/m)$. A bounded reading places nonvanishing weight arbitrarily close to $3\pi^2$ in these units.

For proof [the semigroup estimate (2)](WILSON_CONDITIONAL_GAUSSIAN_DYNAMICS.md#3-correlations-of-the-modes-themselves) gives
$$
       \|(e^{-\mathfrak L}-e^{-r_i})f_i\|_2^2\le C_K\delta .
$$
For $x\ge0$ outside $I_i$ the absolute multiplier is at least $e^{-K}(1-e^{-\eta_B})\ge c_K\eta_B$. Thus $\|\mathbf1_{I_i^c}(\mathfrak L)f_i\|_2\le C_K\sqrt\delta/\eta_B=o(1)$. By the [distribution and moment estimates (1)](WILSON_CONDITIONAL_SLOW_READINGS.md#2-variances-distributions-and-gradients), $\|f_i\|_2\to1$ and $\mathbb E|f_i|\to\sqrt{2/\pi}$, using uniform integrability from the second moment. Pair the projected $f_i$ with the sign and use Cauchy and self-adjointness of the projection to prove (1).

## 2. Meaning of sharpness

For every fixed $0<\eta<3\pi^2$ the [earlier lower threshold](WILSON_CONDITIONAL_WILSON_MIXING.md#2-spectral-mass) gives
$$
       \sup_{|u|\le1,\ I\text{-invariant}}
          \|\mathbf1_{(0,3\pi^2-\eta]}(\mathfrak L)u\|_2^2=O(B^{-\infty})
$$
in the joint law. In combination with (1) this determines the bottom threshold for appreciable bounded-reading weight on the relative box. It allows positive spectral values lower down that are visible only at much smaller weight.

The leading coefficient in [the weak conditional variance bound](WILSON_CONDITIONAL_WILSON_VARIANCE.md) is also optimal in this setting, even if the proposed improved inequality only has an $o(1)$ error uniform on readings bounded by one. Indeed for a lowest mode take $u_T=T\tanh(f_i/T)$ for a fixed large $T$, and divide by $T$ when testing the proposed inequality. Its scaled energy before division is at most that of $f_i$, which tends to $3\pi^2$. The expected conditional variance before division tends to $\operatorname{Var}(T\tanh(G/T))$ with $G$ standard real normal by TV convergence at the good exteriors and boundedness at fixed $T$. This tends to one as $T\to\infty$ by dominated convergence. Thus a uniform improvement by a fixed factor would fail.

Both conclusions are about interior-gauge-invariant readings allowed to depend on the boundary and configuration diffusion at fixed exterior. They do not determine the spectrum for Euclidean time translations of the four-dimensional field.

