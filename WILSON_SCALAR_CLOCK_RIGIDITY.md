# Rotational rigidity for a pointlike scalar two-point function

29 December 2026 · Proof for review · [Conditional plane correlations](WILSON_SCALAR_CLOCK_SLICES.md) · [Angular coefficients](WILSON_SCALAR_CLOCK_HARMONICS.md) · [Mass inversion](WILSON_SCALAR_MASS_INVERSION.md)

## 1. Result

Use the hypotheses in [§1 of the plane comparison](WILSON_SCALAR_CLOCK_SLICES.md#1-a-point-limit-with-lattice-symmetries). Thus the individual real mark has support shrinking to a point in the new units, is invariant under signed coordinate permutations about its center and has bounded two-point functions at every fixed positive axial separation along the mesh sequence. Take a common subsequential limit in the whole-lattice setting there. Suppose its axial two-point function satisfies
$$
                   \boxed{\displaystyle
                 \lim_{t\downarrow0} t^{10} C(t,0,0)=0.}           \tag{1}
$$
Then the positive-energy axial spectrum of the mark has the scalar form
$$
          \boxed{\displaystyle
             d\nu=\frac{d^3p}{\sqrt{m^2+|p|^2}}\,d\zeta(m),\qquad
                  E=\sqrt{m^2+|p|^2},\quad m\ge0 ,}                \tag{2}
$$
where $\zeta$ is a positive locally finite measure. Our normalization has no factors of two or $2\pi$ in the spatial measure. There can also be weight at the energy-zero origin. The entire two-point function at separated points, including this constant, is invariant under the continuous Euclidean rotation group. No assertion about contact terms or higher-point functions is made.

## 2. Why the order-eight term is absent

By [the line calculation (4)](WILSON_SCALAR_CLOCK_HARMONICS.md#3-a-degree-bound-along-the-full-real-line), in
$$
                         d\nu=H_m(p)\,d^3p\,d\tau(m)/E_m(p)
$$
we know that $H_m$ on almost every line parallel to each coordinate axis is either constant or a polynomial of degree exactly eight. This is a conclusion about the **undamped** density in the indicated normalization. For almost every fixed mass the analytic function $H_m$ on $E_m(p)>0$ therefore satisfies $\partial_i^9 H_m=0$ for $i=1,2,3$. Indeed the derivative is zero on the conull set of the indicated lines and is continuous. On any small open box in the domain the Taylor series is a polynomial of degree at most eight in each variable. The domain is connected even when $m=0$, so the polynomial at any one interior point agrees with $H_m$ everywhere by analyticity. It extends nonnegatively by continuity to the possible missing origin. The total degree at this stage could be as large as 24.

If this polynomial is nonconstant, its total degree $n$ is at least eight. Otherwise the alternatives along each line would force constancy on almost every line and then everywhere. Its top homogeneous part $J$ is nonnegative, since $R^{-n}H_m(Rp)\to J(p)$ and $H_m\ge0$. It is positive on some open set of the annulus $1<|p|<2$. Substitution $p=v/t$ on this annulus gives
$$
 \liminf_{t\downarrow0} t^{10}\int
          e^{-tE_m(p)}H_m(p)\frac{d^3p}{E_m(p)}>0
$$
for every such nonconstant polynomial. Indeed the factor from the measure is $t^{-2}$, and $t^n H_m(v/t)$ tends uniformly to $J(v)$ on the closed annulus. The lower limit may be infinite.

Apply Fatou in $m$ against $\tau$, using (1). The set of these nonconstant polynomials is null. Thus $H_m$ is constant in momentum almost everywhere, giving (2) with this nonnegative constant times $d\tau(m)$. A positive time tilt integrated over $1<|p|<2$ proves local finiteness of $\zeta$ on every compact mass interval.

## 3. Rotation invariance and the sign at one energy

For $t>0$ and $E>0$ use the elementary Gaussian integral
$$
          e^{-tE}/E=\pi^{-1/2}\int_0^\infty
                          v^{-1/2} e^{-v E^2-t^2/(4v)}\,dv .
$$
For example the integral solves the one-dimensional equation $g''=E^2 g$ by integration by parts, decays at infinity and gives $1/E$ at zero after the indicated normalization. Fourier transformation of the spatial Gaussian in (2) yields, with $c_0$ the removed origin weight,
$$
      C(t,x)-c_0=\pi \int d\zeta(m)\int_0^\infty
                      e^{-vm^2-(t^2+|x|^2)/(4v)}\,\frac{dv}{v^2}. \tag{3}
$$
Fubini is justified by the finite value at $(t,0)$. Every separated point can use some nonzero coordinate as time by symmetry. This proves rotational invariance off coincidence.

The continuous positive-energy density is
$$
                 \rho(E)=4\pi E\int_{[0,E)}
                         \sqrt{E^2-m^2}\,d\zeta(m).                 \tag{4}
$$
Thus a zero at **one** $E=M>0$ for this single scalar is equivalent to absence of all its positive weight below $M$. No cancellation by zeros of the form factor is possible under these hypotheses. In contrast [a mark of nonzero physical size](WILSON_ONE_READING_THRESHOLD.md#3-which-zeros-would-force-a-gap) can have an isolated zero above its threshold. Formula (4) still permits $\zeta$ with arbitrarily small positive masses or weight at zero mass. It does not show a mass gap even for this single scalar unless the vanishing or another sufficient input is proved.

## 4. Sharpness of the exponent in the reflection class

Consider the four-dimensional real Gaussian lattice field of covariance $(-\Delta+m_0^2/D^2)^{-1}$ with fixed $m_0>0$, the positive operator $-\Delta$ being the nearest-neighbor Laplacian. It has the required reflection symmetries and positivity. For a site or diagonal mirror the nearest-neighbor precision separates the two sides given the mirror vertices. For an axial bond mirror the crossing factors $e^{uv}$ have a positive expansion $\sum u^nv^n/n!$ between reflected variables, with identical half weights. This argument can be made first in symmetric finite boxes with zero exterior data and then in the massive infinite-volume limit by the convergent killed walk expansion of the covariance.

Take the scalar
$$
           A_D=D^5\sum_{j=0}^3\Delta_j^2\phi(0),\qquad
         \Delta_j\phi(x)=\phi(x+e_j)+\phi(x-e_j)-2\phi(x).
$$
Its support is within two steps and it has all the stated point symmetries. The time-momentum transform of the scalar covariance at separation $n$ is $e^{-|n|\epsilon}/(2\sinh\epsilon)$ where
$$
                 4\sinh^2(\epsilon/2)=m_0^2/D^2+
                                   4\sum_{i=1}^3\sin^2(k_i/2).
$$
This follows by solving the geometric recurrence away from $n=0$ and matching the unit source. For $n>4$ the two insertions multiply the covariance by
$$
            D^{10}\left(16\sinh^4(\epsilon/2)
                               +16\sum_i\sin^4(k_i/2)\right)^2.
$$
Put $p=Dk$, $n/D\to t>0$ and use spatial measure $d^3k/(2\pi)^3$. The limiting positive measure at mass $m_0$ is
$$
          \frac{(E^4+\sum_i p_i^4)^2}{2(2\pi)^3}\frac{d^3p}{E}.
$$
Dominated convergence follows from $D\epsilon\ge c\sqrt{m_0^2+|p|^2}$ on the Brillouin zone for large $D$, and the polynomial bound on the multiplier by $C D^2(m_0^2+|p|^2)^4$. This is nonconstant in momentum even at fixed energy, and the axial two-point function has a strictly positive finite limit after multiplying by $t^{10}$ at zero by scaling $p$ by $1/t$. Thus a mere big-oh bound at exponent ten would not suffice in this reflection class. The example concerns a free field.

