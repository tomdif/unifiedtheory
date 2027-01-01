# Shrinking pressure windows and the covariance outside a local patch

29 December 2026 · Deductions for review · [Interior expansion](WILSON_INTERIOR_SECOND_PRICE.md) · [Earlier intervals](WILSON_SHORT_COUPLING_INTERVALS.md) · [Wilson records](WILSON_WEIGHTED_RECORD_GRAPHS.md)

## 1. Uniform second coefficient and pressure

Let $a=9/2$, $c=6c_2$ with $c_2$ from [the conditional expansion](WILSON_INTERIOR_SECOND_PRICE.md#1-result). For the infinite-volume Wilson pressure per lattice site $f$ with density proportional to $\exp(-b\sum_f(1-\operatorname{Re}U_f))$, one obtains
$$
 \begin{aligned}
   -f'_\pm(b)&=a/b+c/b^2+O(b^{-7/3}),\\
     f(b)&=-a\log b+C_0+c/b+O(b^{-4/3}).                         \tag{1}
 \end{aligned}
$$
Indeed at $R=\lfloor b^{1/3}\rfloor$ the expansion gives the first estimate for the derivative of every sufficiently large even periodic cube, uniformly on fixed intervals around $b$ with the same constants. Integrate first, take the thermodynamic limit, then take the two one-sided derivatives by secants. The second formula follows by integrating the summable derivative error. The existence of the pressure and the lower curvature estimate used below are as in [the earlier interval argument](WILSON_SHORT_COUPLING_INTERVALS.md#1-short-intervals).

Let $\mu=f''$ as a positive measure. For every interval $J\subset[b/2,2b]$,
$$
 \left|\int_J t^2\,d\mu(t)-\int_J(a+2c/t)\,dt\right|
                                      \le C b^{-1/3}.              \tag{2}
$$
In fact the cumulative mass difference before multiplication by $t^2$ is at most $C b^{-7/3}$ on every subinterval, by the first formula of (1) applied at its endpoints. This includes endpoint atoms by using the two one-sided derivatives. Summation by parts against $t^2$ costs at most $C b^2$. No derivative of a remainder is taken.

The [earlier lower estimate](WILSON_BULK_SUSCEPTIBILITY.md#2-how-much-of-the-pressure-is-available) gives $t^2 d\mu(t)\ge(a-Cb^{-1/29})dt$ in this range. Consequently
$$
           \|t^2 d\mu(t)-a\,dt\|_{\rm TV(J)}
                          \le C\big(b^{-1/29}|J|+b^{-1/3}\big).     \tag{3}
$$
Here TV is total variation mass. The signed integral is bounded by (2) with the integral of $2c/t$ included, and the negative variation is at most $C b^{-1/29}|J|$. This proves (3), including possible singular pressure response. For example the mean absolute deviation, divided by interval length, tends to zero uniformly on windows with $b^{1/3}|J|\to\infty$. The formulas through (3) also hold for sufficiently large even periodic cubes with period at least $4b$ (for the second line of (1) take the thermodynamic limit before integration to infinity).

For $0<\alpha<1/87$ and $0\le\gamma<1/3-\alpha$, there is a $t$ in every interval of length $b^{-\gamma}$ within this range for which
$$
    \sup_{\nu,w}
    \frac{\left|\operatorname{Var}_\nu \sum_f w_f t(1-\operatorname{Re}U_f)
                         -\tfrac32\|\Pi\operatorname{diag}(w)\Pi\|_{\rm HS}^2
                    \right|}{\|w\|_2^2}
                       \le C_\alpha b^{-\alpha}.                   \tag{4}
$$
The supremum is over periodic Gibbs states and nonzero finitely supported weights, with $\Pi$ the infinite-volume curl projection. At almost every point the symmetric second pressure difference divided by the squared increment tends to the density of the absolutely continuous part of $\mu$, by triangular differentiation. Thus the mean positive excess above $a$ after multiplication by $t^2$ is $O(b^{-1/29}+b^{\gamma-1/3})$ on this interval. Choose a point attaining at most twice that bound and apply [the bulk comparison (2)](WILSON_BULK_SUSCEPTIBILITY.md#1-results). A common choice for any fixed finite list of prescribed bounded additive shifts follows by averaging the sum of their excesses. The exponent condition allows the exceptional relative length for (4) to tend to zero by Markov's inequality. This improves the size of the guaranteed coupling window. It leaves open a comparison at every prescribed coupling.

## 2. An operator decomposition valid at the prescribed coefficient

On the finite even tori of [the interior theorem](WILSON_INTERIOR_SECOND_PRICE.md), take $R\le b^{1/3}$ with periods sufficiently large there. For $X_f=b(1-\operatorname{Re}U_f)$ let $Y_f$ be its prediction from all links outside the cube of radius $C_1 R+3$ about $f$ (enlarging constants for edge endpoints). Write $C_X,C_Y$ for the two covariance matrices. Then
$$
 \begin{aligned}
      C_X&=C_Y+D_R,\qquad C_Y\succeq0,\qquad
                           (C_Y)_{ff}\le C R^{-8},\\
      (D_R)_{fh}&=0\quad\text{if }\operatorname{dist}(f,h)>C_2 R,\\
      \|D_R-C_X^{\rm near}\|_{\rm op}&\le C R^{-4},                 \tag{5}
 \end{aligned}
$$
where $C_X^{\rm near}$ keeps exactly the entries through distance $C_2 R$, without periodic double counting. Indeed for separated supports, condition on all links except the two patch interiors. By plaquette factorization the two interiors are independent, and the conditional law of each is determined by its collar, giving exactly the same conditional means. Thus the separated covariance equals $(C_Y)_{fh}$. Each entry of $C_Y$ is bounded by $C R^{-8}$ by (1) of the interior theorem and Cauchy–Schwarz. Removing these entries in a row through distance $C_2 R$ costs at most $C R^4 R^{-8}$ in absolute row sum. This proves (5).

In particular
$$
       C_X\succeq C_X^{\rm near}-C R^{-4} I,\qquad
       |(C_X)_{fh}|\le C\big((1+\operatorname{dist}(f,h))^{-8}
                                                  +b^{-8/3}\big)    \tag{6}
$$
in the second estimate assuming the period bound at the largest scale. Use the largest allowed smaller radius with disjoint patches for that estimate, and single-face moments for bounded distances. The first assertion has no factor for the number of weights being tested. For a translation-invariant sequence the long-distance positive term is the covariance of the *same* local prediction process on the whole lattice. Its trace per lattice site is $O(R^{-8})$ but its operator norm is not bounded by that argument.

## 3. Shorter paths for the exchange observations

In [the subdivided record proof](WILSON_WEIGHTED_RECORD_GRAPHS.md#3-the-cost-of-the-exterior-and-the-observations), use
$$
                   c_e=4-3/b-4c_2/b^2 .
$$
Now (1) there holds for $R\le b^{1/3}$ under the corresponding period and pin assumptions by [the extended interior estimate](WILSON_INTERIOR_SECOND_PRICE.md#1-result). In particular, for $N$ spatial sites with $b\asymp\log N$ and these margins at $R=\lfloor b^{1/3}\rfloor$,
$$
                   N\,2^{-2m}=o(b^{14/3})
                           \quad\Longrightarrow\quad
                     \sup_{|F|\le1}d(F)\to0                        \tag{7}
$$
on the invariant readings of that theorem. Indeed $b^2R^8\asymp b^{14/3}$, and the remaining terms decay faster than any power of $b$. Thus [the even sum test](WILSON_SUBDIVIDED_EXCHANGE.md#3-the-exact-remaining-inequality-on-this-route) can use these shorter subdivisions, without a change of coefficient in its open inequality.

Equations (4)–(7) permit spectral weight tending to zero at arbitrarily small positive energies. None excludes that possibility after the field normalization needed for a continuum observable.
