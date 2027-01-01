# Spectral and bulk consequences throughout the sublinear Wilson window

29 December 2026 · Deductions for review · [Products](WILSON_SUBLINEAR_PRODUCTS.md) · [Energy prediction](WILSON_SUBLINEAR_ACTION.md)

## 1. The entire mass measure at fixed subcritical powers

On the infinite lattice use the symmetric centered Wilson scalar $A_b$ of [the scalar construction](WILSON_POINT_MASS_PROFILE.md#1-a-nontrivial-point-limit) in any periodic Gibbs state. Take lattice distance $D=D(b)$ with
$$
       D\longrightarrow\infty,\qquad
       D\le C b^{1/2-\varepsilon}
       \quad\text{for some fixed }\ 0<\varepsilon<1/2.
$$
At coordinates $(E,p)=(D\lambda,Dq)$ for the lattice clock energy and principal spatial momentum, the positive spectral measures for $D^4 A_b$ converge after each fixed positive time tilt to the measure with the same tilt on
$$
 \boxed{\displaystyle
       d\nu=\frac{3m^5}{512\pi^5}\,dm\,\frac{d^3p}{E},
       \qquad E=\sqrt{m^2+|p|^2}.}                                  \tag{1}
$$
The two-point function at distinct points is $9/(\pi^4(t^2+|y|^2)^4)$. This extends the [cube-root result](WILSON_CUBE_ROOT_LIMIT.md#1-a-previously-undetermined-mass-measure) beyond the former three-eighths endpoint. To see this choose $0<\sigma<\min(2\varepsilon,1/4)$, $B=\sqrt b$ and $S=\lfloor B^{1-\sigma}\rfloor$, so $D/S\to0$. By [the separated estimate](WILSON_SUBLINEAR_PRODUCTS.md#1-multilinear-estimate) and the continuum curl limit, all offset terms have the same distinct-point limit as in the cube-root proof. The scaled invariant part costs $O((D/S)^8)$ by §2 below. The same proof using the joint lattice cone, control of tilted mass at a shorter positive time and Laplace–Fourier uniqueness gives (1), with normalization from [the explicit inversion](WILSON_NEUTRAL_SPECTRAL_WINDOW.md#3-checking-the-inversion).

For the time-even slice scalar and the spatial face of [the slice construction](WILSON_NEUTRAL_SPECTRAL_WINDOW.md#1-slice-and-slab-observables), [the two density formulas](WILSON_CUBE_ROOT_LIMIT.md#2-the-two-simpler-scalar-and-orientation-readings) likewise hold at all such $D$. With $s=E^2-|p|^2$, $z=p_1^2+p_2^2$ their limiting densities with respect to $dE\,d^3p$ are
$$
 \frac{3 s^2}{512\pi^5}\mathbf1_{E>|p|},\qquad
 \frac{s^2+sz+z^2}{2560\pi^5}\mathbf1_{E>|p|}.
$$
This includes stationary infinite time with finite even spatial periods at least $C_* S\log(2b)$ with the chosen larger $S$, using the spatial translation average for tightness as in the slice proof. For $\epsilon\downarrow0$ with $\epsilon S\to\infty$ the integrated lattice mass in $0<\lambda\le\epsilon$ is $(c_A/8!+o(1))\epsilon^8$, $c_{\rm sc}=9/\pi^4$, $c_{12}=3/(2\pi^4)$, by taking $D=1/\epsilon$ and using the boundary of zero limiting measure. This argument needs only $D=o(S)$ at the given $\sigma$. At fixed $\sigma$ and periods as stated, the channel infimum is $O(1/S)$ by the subsequence argument of the cube-root proof. On the infinite lattice this gives
$$
       \gamma_A(b)=o(b^{-1/2+\varepsilon})
                         \quad\text{for every fixed }\varepsilon>0 . \tag{2}
$$
One can also see (2) directly from positive limiting measure below every fixed nonzero energy at $D=b^{1/2-\varepsilon}$ for $0<\varepsilon<1/2$. These are upper bounds. A cut in the mass measure at much smaller lattice energies is consistent with (1)–(2).

## 2. Bulk covariances

Use [the action estimate (1)](WILSON_SUBLINEAR_ACTION.md#1-statement) and $S=\lfloor B^{1-\sigma}\rfloor$. In any whole-lattice periodic Gibbs state a common invariant covariance $a_b$ among the six orientations has $0\le a_b\le C S^{-8}$. For $m=1+|y|_\infty$ the bounds are
$$
 \begin{aligned}
 |\operatorname{Cov}(X_f(0),X_h(y))-a_b|
                         &\le C(m^{-8}+S^{-6}m^{-2}),\\
 |\operatorname{Cov}(F,\tau_y H)|&\le C(m^{-8}+S^{-4}m^{-4}).
 \end{aligned}                                                       \tag{3}
$$
In the second line $F,H$ are differences of cell averages of two orientations as in [the bulk proof](WILSON_BULK_NEUTRAL_DECAY.md#1-result).

Indeed the [finite-range remainder decomposition](WILSON_PREDICTION_REMAINDER.md#1-a-finite-range-part-and-a-prediction) now has predicted entries bounded by $C S^{-8}$ and the other part supported within $C_2 S$, bounded by $C m^{-8}$ using (1) of the action proof at the smaller radii. Its row comparison against the periodized squared-projection kernel is still $O(1/B)$ by using the sharper short-range formula for $m\le c B^{2/3}$ and the $m^{-8}$ tail above. These statements include the finite rectangles with sufficient period margin. The [clock interpolation and pointwise argument](WILSON_WIDE_CROSSING.md#2-long-distances) needs exactly these size-dependent inputs in the infinite lattice, so gives (3) together with positive low-energy bounds $C(\epsilon^8+S^{-6}\epsilon^2)$ and $C(\epsilon^8+S^{-4}\epsilon^4)$ respectively after removing the invariant sector. In particular for each $\eta>0$ the scalar correction in (3) is at most $C_\eta b^{-3+\eta}m^{-2}$ by taking $\sigma$ sufficiently small.

## 3. Pressure

With $a=9/2$, $c=6c_2$ and $f$ the thermodynamic pressure per site in the negative-price convention, the bounds for fixed $\sigma$ become
$$
 -f'_\pm(b)=a/b+c/b^2+O_\sigma(b^{-3+2\sigma}),\qquad
       f(b)=-a\log b+C_0+c/b+O_\sigma(b^{-2+2\sigma}).
$$
For the first use (1) of the action argument with $R=S$, divide by $b$, sum over six orientations, integrate finite-volume derivatives and use secants for the one-sided derivatives. Integrate the error for the second estimate. For every interval $J\subset[b/2,2b]$ integration by parts with the derivative error gives
$$
  \left|\int_J t^2\,df'(t)-\int_J(a+2c/t)\,dt\right|
                                    \le C_\sigma b^{-1+2\sigma}.
$$
The endpoint contributions use the one-sided bounds. By the $O(1/B)$ row comparison of §2, the lower measure bound $t^2\,df'(t)\ge (a-C b^{-1/2})dt$ holds as in [the pressure variation calculation](WILSON_WIDE_CROSSING.md#3-pressure-intervals). Thus
$$
      \|t^2\,df'(t)-a\,dt\|_{\rm TV(J)}
                 \le C_\sigma\big(b^{-1+2\sigma}+b^{-1/2}|J|\big).
$$
These interval estimates apply also at finite volume with the period assumptions holding throughout the interval. In particular for any $\gamma<1$ with $\gamma\ge0$ the mean variation per unit length on intervals of length $b^{-\gamma}$ tends to zero after choosing $2\sigma<1-\gamma$. No bound on a second derivative at every specified coupling follows from an interval estimate.

The results concern the ordinary Wilson ensemble and a range of distances controlled by a power of the inverse bare coupling. Construction of a nontrivial continuum theory at a physical scale and exclusion of all low positive spectral weight there are separate requirements.

