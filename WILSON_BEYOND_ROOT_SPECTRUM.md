# Spectral, bulk and pressure consequences at $S=b^{51/100}$

29 December 2026 · Deductions for review · [Products](WILSON_BEYOND_ROOT_PRODUCTS.md) · [Energy](WILSON_BEYOND_ROOT_PRICE.md)

## 1. Positive spectral weight

Let $B=\sqrt b$, $S=B^{51/50}$ and use a whole-lattice periodic Gibbs state. Consider the symmetric centered scalar $A_b$ of [the point-mass calculation](WILSON_POINT_MASS_PROFILE.md#1-a-nontrivial-point-limit), the sum over six orientations of the centered face energies averaged over the four incident faces of each orientation. Subtract its invariant sector. Given $D\to\infty$ and $D/S\to0$, the positive joint spectral measures of $D^4 A_b$ in variables $(E,p)=(D\lambda,Dq)$ for clock energy and principal spatial momentum converge with any fixed positive time tilt to the corresponding tilt of
$$
       \boxed{\displaystyle
           d\nu=\frac{3m^5\,dm}{512\pi^5}\frac{d^3p}{E},
                            \qquad E=\sqrt{|p|^2+m^2}.}              \tag{1}
$$
In particular this applies to $D=\sqrt b$. Indeed [the product comparison (3)](WILSON_BEYOND_ROOT_PRODUCTS.md#3-product-result) at separated points gives the limit $9/(\pi^4(t^2+|x|^2)^4)$ after scaling, by [the continuum projector calculation](WILSON_NEUTRAL_WINDOW_PRODUCTS.md#4-distinct-continuum-points). The invariant weight costs $O((D/S)^8)$ by §2 below. The Laplace and spatial Fourier uniqueness argument of [the preceding spectral window](WILSON_SUBLINEAR_SPECTRUM.md#1-the-entire-mass-measure-at-fixed-subcritical-powers) applies with the new $S$. In particular positive-time tails are controlled by the mass tilted at shorter positive time, with the joint cone controlling spatial escape. The inversion is [the explicit scalar inversion](WILSON_NEUTRAL_SPECTRAL_WINDOW.md#3-checking-the-inversion). Its marginal density is $9E^7/(7!\pi^4)$.

Writing $\gamma_A(b)$ for the infimum of the scalar's positive spectral support in lattice units, we obtain $\gamma_A(b)=O(1/S)$. Indeed if $S\gamma_A$ tends to infinity along a sequence, pass to an intermediate $D=o(S)$ with $D\to\infty$ and $D\gamma_A\to\infty$ (for example use $S/\sqrt{\min(S,S\gamma_A)}$). This contradicts (1) on a fixed positive energy interval. This is an **upper** bound. The limiting density concerns energies above the scale $1/S$ in lattice units. A much smaller positive lattice threshold and a threshold at zero both remain possible from this information.

## 2. Covariances

At $R=S$ and at the smaller radii, the conditional mean of $X_f^\circ$ beyond the fixed multiple of $R$ has size $O_p(R^{-4})$ by [the replacement (1)](WILSON_BEYOND_ROOT_PRICE.md#1-conditional-replacement) and [its smaller-radius version](WILSON_BEYOND_ROOT_PRODUCTS.md#2-smaller-conditional-replacements). Thus the [prediction decomposition](WILSON_PREDICTION_REMAINDER.md#1-a-finite-range-part-and-a-prediction) has the same properties with this $S$. The positive predicted covariance has entries at most $C S^{-8}$ and the remainder is supported within a fixed multiple of $S$ with entries at most $C r^{-8}$ at $r=1+|x|_\infty$. The row comparison of the remainder to the periodized kernel $3\Pi^2_{fh}/2$ (entrywise square) still costs $C g$ by using the sharper short-separation error through $c B^{2/3}$ in [the comparison proof](WILSON_WIDE_CROSSING.md#1-replacing-the-finite-range).

Apply [the two clock directions and return to points](WILSON_WIDE_CROSSING.md#2-long-distances) with these inputs. For the common invariant covariance $a_b$ of orientations we have $0\le a_b\le C S^{-8}$. In infinite volume
$$
       |\operatorname{Cov}(X_f(0),X_h(x))-a_b|
                         \le C(r^{-8}+S^{-6}r^{-2}).
$$
For the differences of four-cell orientation averages there the estimate is $C(r^{-8}+S^{-4}r^{-4})$. Here $S^{-6}=b^{-153/50}$ and $S^{-4}=b^{-51/25}$. These tails are polynomial.

## 3. Pressure through a further inverse power

With $a=9/2$, $c=6c_2$, $k=6c_4$, let $f$ be the pressure per site in the negative-price convention. By [the conditional estimate (2)](WILSON_BEYOND_ROOT_PRICE.md#3-an-additional-coefficient-of-the-ordinary-mean),
$$
 \begin{aligned}
     -f'_\pm(b)&=a/b+c/b^2+k/b^3+O(b^{-76/25}),\\
          f(b)&=-a\log b+C_0+c/b+k/(2b^2)+O(b^{-51/25}).
 \end{aligned}
$$
Use the finite-volume first derivative, divide the face estimate by $b$, sum over the six orientations and pass to one-sided derivatives by secants. The second line follows by integration. In particular on any interval $I\subset[b/2,2b]$,
$$
 \begin{aligned}
 \left|\int_I t^2\,df'(t)-\int_I(a+2c/t+3k/t^2)\,dt\right|
                      &\le C b^{-26/25},\\
 \|t^2\,df'(t)-a\,dt\|_{\rm TV(I)}
                      &\le C(b^{-26/25}+b^{-1/2}|I|).
 \end{aligned}
$$
Use integration by parts with the derivative error including one-sided endpoints in the first bound. For the second use the row comparison in §2 and [the pressure lower bound](WILSON_PREDICTION_REMAINDER.md#2-pressure-response) to control the negative variation. In particular the mean absolute deviation per unit length tends to zero on intervals of length $b^{-\gamma}$ for fixed $0\le\gamma<26/25$.

The estimates concern a weak-coupling window in the lattice model. They do not establish the existence of the interacting continuum theory at a fixed physical scale or a positive lower spectral edge there.

