# Long distances and pressure with side $b^{3/8}$

29 December 2026 · Deductions for review · [Local comparison](WILSON_EXTENDED_PRICE_WINDOW.md) · [Covariance decomposition](WILSON_PREDICTION_REMAINDER.md) · [Spectral consequences](WILSON_CUBE_ROOT_LIMIT.md)

## 1. Replacing the finite range

Use $B=\sqrt b$, $g=B^{-1}$, $S=\lfloor B^{3/4}\rfloor$ in the [covariance decomposition](WILSON_PREDICTION_REMAINDER.md#1-a-finite-range-part-and-a-prediction). With the corresponding larger prediction cubes **every bound of (1)–(2) there still holds**. Indeed [the wider conditional expansion (1)](WILSON_WIDE_CONDITIONAL_PRICE.md#1-result) gives conditional standard deviation at most $C S^{-4}$ for the prediction of $X_f=b(1-\operatorname{Re} U_f)$. Thus the predicted covariance has entries at most $C S^{-8}$ and is a positive kernel. The same conditional independence argument gives
$$
     C_X=D+C_Y,\qquad D_{fh}=0\quad (\operatorname{dist}(f,h)>C_2 S).
$$
For $d=1+\operatorname{dist}(f,h)\le C_2S$ the estimates at radius a small fixed fraction of $d$ give $D_{fh}=O(d^{-8})$, using single-face moments for bounded $d$. This applies on the indicated finite tori with margins and in periodic Gibbs states.

For the row error against $G_{fh}=\tfrac32\Pi_{fh}^2$ use [the earlier pair formula](WILSON_NEUTRAL_PAIR_WINDOW.md#1-what-is-obtained) through distance $c B^{2/3}$. Summing its errors $C g d^{-13/2}$ gives $O(g)$ in four dimensions. Beyond this distance the absolute $d^{-8}$ tails cost $O(B^{-8/3})$, also on a rectangle after periodizing the **square** of $\Pi$. Subtracting the predicted entries through $C_2S$ costs $O(S^{-4})$. Thus
$$
              \sup_f \sum_h |D_{fh}-G_{*,fh}|\le Cg ,
$$
where the star denotes periodization when appropriate. No row summation of the weaker small-distance part of the new comparison is necessary.

## 2. Long distances

In any whole-lattice periodic Gibbs state the common invariant covariance $a_b$ among the six orientations is bounded by $C S^{-8}=O(b^{-3})$. For $r=1+|x|_\infty$ we obtain
$$
 \boxed{\begin{aligned}
     |\operatorname{Cov}(X_f(0),X_h(x))-a_b|
                            &\le C(r^{-8}+b^{-9/4}r^{-2}),\\
     |\operatorname{Cov}(F,\tau_x H)|
                            &\le C(r^{-8}+b^{-3/2}r^{-4}).
 \end{aligned}}                                                     \tag{1}
$$
Here $F,H$ in the second line are differences of unit four-cell averages of two orientations, as in [the earlier bulk proof](WILSON_BULK_NEUTRAL_DECAY.md#1-result). The second line has no constant to subtract.

For precision, the [Fourier density proof](WILSON_BULK_NEUTRAL_RATES.md) uses only the decomposition with $C_Y$ positive, its entry bound, the finite range and $r^{-8}$ bound on $D$, and the axial and diagonal clock properties. To see the size dependence, the sixth derivatives of $\widehat D$ cost $C S^2$ by summing the sixth absolute moments. The dyadic difference estimate outside radius $C_2 S$ uses only the uniform entry bound $C S^{-8}$ there and reflection in the two types of directions. It gives $C S^{-4}$ for the prediction density at lattice frequency $s(p)=\max_j|\sin(p_j/2)|\gtrsim 1/S$. Interpolation in the clock angle with comparison angles of order $1/S$ therefore gives exactly the bounds $C(S^{-4}+S^{-6}s(p)^{-2})$ for each orientation and $C S^{-4}$ for cell differences. The common atom and the absence of other singular contributions use the same clock and symmetry arguments with these inputs.

The [return from averages to points](WILSON_BULK_NEUTRAL_DECAY.md#2-averaging-at-the-separation-scale) applies without further dependence on $b$. At $r$ larger than a fixed multiple of $S$ the smooth displacement averages of the two nonconstant kernels cost $C_\eta S^{-6}r^{-2}$ and $C_\eta S^{-4}r^{-4}$ respectively. The error in removing this average is at most $C\eta M(cr)$ for the corresponding supremum beyond $cr$, by the same reflected finite-difference estimate. Choose $\eta$ small and iterate to $O(S)$ as in that proof. This gives (1), and similarly the [low-energy bounds](WILSON_BULK_NEUTRAL_DECAY.md#4-low-positive-energies-in-an-infinite-volume-clock) become $C(\epsilon^8+b^{-9/4}\epsilon^2)$ and $C(\epsilon^8+b^{-3/2}\epsilon^4)$ on $[0,\epsilon]$ after removing the invariant sector.

## 3. Pressure intervals

With $a=9/2$, $c=6c_2$ and $f$ the pressure per site in the convention of [the earlier pressure calculation](WILSON_SECOND_PRICE_WINDOWS.md#1-uniform-second-coefficient-and-pressure), the estimates become
$$
   -f'_\pm(b)=a/b+c/b^2+O(b^{-5/2}),\qquad
             f(b)=-a\log b+C_0+c/b+O(b^{-3/2}).
$$
Indeed the first estimate is the ordinary mean in the new expansion at the top scale after division by $b$ and summation over six orientations. Use finite-volume derivatives, integration and secants as there, then integrate the summable derivative error for the pressure. For the positive measure $df'$ and every interval $J\subset[b/2,2b]$ we obtain
$$
 \begin{aligned}
   \left|\int_J t^2\,df'(t)-\int_J(a+2c/t)\,dt\right|&\le C b^{-1/2},\\
       \|t^2\,df'(t)-a\,dt\|_{\mathrm{TV}(J)}
                                     &\le C b^{-1/2}(1+|J|).
 \end{aligned}                                                       \tag{2}
$$
For the first, integrate by parts against $t^2$, using the one-sided bounds also on the endpoints. For the second, the row error of §1 gives the lower measure bound $t^2\,df'(t)\ge(a-Cb^{-1/2})dt$ by the [constant-weight comparison](WILSON_PREDICTION_REMAINDER.md#2-pressure-response). Control negative variation by this inequality and signed mass by the first line, including $2c/t$. The same interval estimates hold for sufficiently large even periodic rectangles satisfying the larger period requirements throughout the interval.

For example, on intervals of length $b^{-\gamma}$ with $0\le\gamma<1/2$, the mean absolute error per unit length tends to zero. One may select coefficients in such intervals with $\kappa(b)\le a+O(b^{-1/2+\gamma})$ by differentiation as in the earlier calculation, using the interval's actual variable for $\kappa$. Thus [the uniform covariance comparison (7)](WILSON_BULK_NEUTRAL_RATES.md#4-if-the-scalar-pressure-has-finite-curvature) holds with error $O(b^{-1/2+\gamma})$ at these selected coefficients. This does not bound the curvature at every prescribed coefficient.

