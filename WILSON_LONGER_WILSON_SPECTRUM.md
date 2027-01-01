# The scalar Wilson spectrum on distances below $b$ by any fixed power

29 December 2026 · Deductions for review · [Prices](WILSON_LONGER_ENERGY_PREDICTION.md) · [Reflection argument](WILSON_COLOR_GRAM_REFLECTION.md)

## 1. Products

Use the setting of [the prediction proof](WILSON_LONGER_ENERGY_PREDICTION.md#1-the-conditional-estimate), in particular the periodic Gibbs state on $\mathbb Z^4$, $0<\sigma<1/4$ and
$$
                     B=\sqrt b,\qquad S=B^{2-2\sigma}.
$$
Let $G$ be the transverse one-form Gaussian with kernel $C=P/\lambda$ in each of the three independent colors. The curl has covariance $\Pi=d C d^*$. Write $Q_f=\tfrac12|(dG)_f|^2$. Take a fixed list of $k\ge2$ faces in a box of diameter at most $S/8$, with $m$ one plus the shortest separation in maximum norm of any two bases in the list. Allow repeated faces. For information $\mathcal E$ exterior to a sufficiently large fixed multiple of the side $S$ enclosing the box, we obtain
$$
 \boxed{\displaystyle
 \left\|\mathbb E\left[\prod_i X_{f_i}^\circ\mid\mathcal E\right]
                       -\mathbb E_G\prod_i Q_{f_i}^\circ\right\|_p
     \le C_{p,k,\sigma} m^{-4k}\left((m/S)^2+B^{-\sigma/4}\right).}  \tag{1}
$$

To verify this extend [the smooth curl comparison to a free Gaussian](WILSON_BEYOND_ROOT_PRODUCTS.md#1-gaussian-comparison-for-smooth-curls) using $T=\log_2 S$. In that proof the variables $Z(M_s a)$ have bounded moments, with the gain $(r/2^s)^2$ for $2^s\ge r$, by (2) of [the new chart theorem](WILSON_EXTENDING_THE_CHARTS.md#1-statement-and-initial-size) and the same interchange of convolution order. The Gaussian moment bounds and the estimate $C D(u,r)$ for the absolute row sum of $Z\dot C_s$, $u=2^s$, are unchanged. For the weak replacement $F^{\rm ex}\mapsto F_s(Y_s)$ with $H_*=S$, [estimate (3)](WILSON_WEAK_FLOW_ITERATION.md#3-weak-estimate-with-a-specified-test-norm) gives integrated error at most
$$
       C_{p,\sigma}\log(2B) S^3(B^{-12}+B^{-2+2\omega} S^{-3})
                                                 =O(B^{-\sigma/4}).
$$
Indeed after division by $D(u,r)$ the row is bounded in all fixed moments. For the main force use $O_p(B^{-\sigma/4} u^{-3})$ and the uniform integral of $D(u,r)u^{-3}$. Thus the comparison for polynomials in normalized smoothed curls holds with error $C_p((r/S)^2+B^{-\sigma/4})$.

At bounded $m$ use $r=1$ and the local Taylor expansion, with the arbitrarily small sup exponent for the log. Otherwise take $r=c m$ so the separate prediction cubes are disjoint with separated collars. Apply [the replacement (1)](WILSON_LONGER_ENERGY_PREDICTION.md#1-the-conditional-estimate), the [two-frame bound (1)](WILSON_SMOOTH_CURL_COMPARISON.md#1-estimate) at exponent $\omega=\sigma/1000$, and the centered Gaussian pairing argument as in [the product proof](WILSON_BEYOND_ROOT_PRODUCTS.md#3-product-result). The conditional mean errors cost $C_p B^{-\sigma/4} r^{-4}$, the frame changes cost $C_p B^{-1+2\omega} r^{-4}$ per square, and the Gaussian cross pairings are unchanged by compact support. This gives (1) by the conditional independence of the separate interiors before the change of gauge. In particular for two faces the free term is $3\Pi_{fh}^2/2$.

## 2. Positive spectral weight and longer-distance bounds

The [spectral argument](WILSON_BEYOND_ROOT_SPECTRUM.md#1-positive-spectral-weight) now applies at every distance $D\to\infty$ with $D=o(S)$ at the indicated $\sigma$. In particular it applies to $D\le C b^{1-\varepsilon}$ for every fixed $0<\varepsilon<1$, by choosing $0<\sigma<\min(1/4,\varepsilon)$. For the [symmetric scalar](WILSON_POINT_MASS_PROFILE.md#1-a-nontrivial-point-limit), the positive joint measures for the observable scaled by $D^4$ in coordinates $(E,p)=(D\lambda,Dq)$ converge after every fixed positive time tilt to the tilt of
$$
           d\nu=\frac{3m^5\,dm}{512\pi^5}\frac{d^3p}{E},
                              \qquad E=\sqrt{|p|^2+m^2}.
$$
Here $m$ denotes mass. In fact (1) gives the same separate-point limit at each fixed nonzero separation in scaled coordinates. The invariant part after this scaling is $O((D/S)^8)$ as below. The earlier tilted measure argument and inversion require only these facts and the same clock assumptions. Since the limiting measure gives positive weight below any positive energy, the positive scalar threshold in lattice units satisfies
$$
               \gamma_A(b)=o(b^{-1+\varepsilon})
                             \qquad\text{for each fixed }\varepsilon>0 .
$$

For completeness, [the prediction decomposition](WILSON_PREDICTION_REMAINDER.md#1-a-finite-range-part-and-a-prediction) now has the prediction term bounded entrywise by $C_\sigma S^{-8}$ and the finite-range remainder by $C_\sigma r^{-8}$ at $r=1+|y|_\infty$. Use (1) of the new price estimate at radius $S$ and the smaller radii. Consequently the common invariant covariance $a_b$ satisfies $0\le a_b\le C_\sigma S^{-8}$. By [the two-clock density and pointwise argument](WILSON_WIDE_CROSSING.md#2-long-distances) we obtain
$$
     |\operatorname{Cov}(X_f(0),X_h(y))-a_b|
                                 \le C_\sigma(r^{-8}+S^{-6}r^{-2}),
$$
and $C_\sigma(r^{-8}+S^{-4}r^{-4})$ for differences of the four-cell orientation averages there. No exponential decay estimate follows from these bounds.

## 3. Thermodynamic pressure

For the negative-price pressure per site $f$ let $a=9/2$, $c=6c_2$, $k=6c_4$, $l=6c_6$. Then
$$
 \begin{aligned}
      -f'_\pm(b)&=a/b+c/b^2+k/b^3+l/b^4+O_\sigma(b^{-5+4\sigma}),\\
          f(b)&=-a\log b+C_0+c/b+k/(2b^2)+l/(3b^3)
                                             +O_\sigma(b^{-4+4\sigma}).
 \end{aligned}
$$
Here one must use the **infinite-volume** estimate (2) of the price proof. At any differentiability point of the convex pressure, the finite periodic pressure derivatives converge to the derivative by the two secant bounds. At fixed $b$ a subsequential local limit of the periodic measures is a periodic Gibbs state. The finite derivative is the sum of the negative means of the six unscaled face prices. Thus (2) applies to its limit. Approximate a general $b$ from either side by differentiability points, using convexity and uniform constants. This gives both one-sided estimates. Integrating gives the second line. In particular on any interval $I\subset[b/2,2b]$, integration by parts including the one-sided bounds at endpoints yields
$$
 \left|\int_I t^2\,df'(t)-
         \int_I (a+2c/t+3k/t^2+4l/t^3)\,dt\right|
                                          \le C_\sigma b^{-3+4\sigma}.
$$
This statement is about a signed integral over an interval. It does not estimate the pointwise second derivative at every $b$.

The power window here is still at short distance relative to an exponential number of lattice steps per physical unit. The positive lower edge of a putative interacting limit is unresolved.

