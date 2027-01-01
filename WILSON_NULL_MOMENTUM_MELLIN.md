# A bound on the Mellin transform of a lightlike momentum

29 December 2026 · Proof for review · [Mass windows](WILSON_CLOCK_MASS_WINDOWS.md) · [Single reading](WILSON_READING_SHELL_DENSITY.md)

## 1. Exact identity after positive time

Use a single positive axial spectral limit $\nu$ of local marks under [the reflected norm assumptions](WILSON_CLOCK_CONE_LIMITS.md#1-measures-and-assumptions). Remove the energy-zero atom. Use a common sufficiently large positive time $l$ so
$$
                    d\mu=e^{-l E}\,d\nu
$$
is finite with an exponential tail in $E$. Take a further common subsequence for the three diagonal comparisons in [the passage to the limit](WILSON_CLOCK_CONE_LIMITS.md#2-an-inequality-on-the-actual-limiting-supports). We can increase the constant there for all three directions at once. This does not change $\nu$. Denote the resulting finite complex measures, also with the zero atom removed, by $\sigma_i$.

Fix an axis $i$. Use $p=p_i$, spectators $s=(p_j)_{j\ne i}$, $V=E-ip$ and the other clock's $X=D$, $Y=q$ as in the first row. Define
$$
             L=E+p,\qquad U=(X-Y)/\sqrt2,\qquad \theta=\pi/4.
$$
Both $L,U$ are nonnegative, by the component cones. They may vanish at positive energy. The common invariant variables are $(m,s)$ with
$$
        m^2=E^2-p^2-|s|^2=(X^2-Y^2)/2-|s|^2
$$
on the respective sides. The diagonal inequality $X^2-Y^2\ge 2|s|^2$ follows by [spectator insertion](WILSON_SPECTATOR_MASS.md#1-the-cost-of-keeping-one-momentum), using the two spectator components in the axial bound first, and taking the limit. In particular $m\ge0$ is well defined on either support.

For every Borel restriction $B$ of the common variables,
$$
        \int_B L^n\,d\mu=e^{in\theta}\int_B U^n\,d\sigma_i
                   \qquad(n=0,1,2,\ldots).                         \tag{1}
$$
Indeed $((1+i)V+(1-i)\bar V)/2=L$, and the same expression on $X,-iY$ equals $e^{i\theta}U$. Apply [the localized polynomial identity](WILSON_CLOCK_MASS_WINDOWS.md#2-equality-on-every-borel-window) by the same truncations as there, or first insert these powers when taking the moments in $R$ and then perform the square-root lift. The fixed polynomial factors preserve exponential integrability with a slightly smaller exponent.

## 2. From integer powers to imaginary powers

We claim that for every real $\xi$
$$
 \boxed{\displaystyle
       \int_{B,L>0} e^{i\xi\log L}\,d\mu
           =e^{-\theta\xi}\int_{B,U>0}e^{i\xi\log U}\,d\sigma_i .}  \tag{2}
$$
By exponential tails, (1) gives equality near zero of the Laplace transforms in $z$ with integrands $e^{-z L}$ and $e^{-z e^{i\theta} U}$. Continue on $\Re z>0,\Re(ze^{i\theta})>0$, the intersection of two half-planes containing the positive real axis. Evaluate at $z=t>0$, differentiate with a minus sign, multiply by $t^{-i\xi}$ and integrate over $0<t<\infty$.

Integration of absolute values in $t$ first costs at most one per unit of the first measure and $\sec\theta$ per unit of the variation of the second. Zero arguments give zero derivatives. At a nonzero argument $v$ on either ray, the integral is
$$
         \int_0^\infty t^{-i\xi}v e^{-tv}\,dt
                    =\Gamma(1-i\xi)v^{i\xi}.
$$
Use the usual real formula and analytic continuation in $\Re v>0$. The gamma factor is nonzero. Taking the principal log gives (2). This is not an interpolation assumption on the moments. The exponential tails and the signs of the two rays are both used.

In particular the Fourier transform in $\log L$ satisfies
$$
      \left|\int_{B,L>0} e^{i\xi\log L}\,d\mu\right|
                          \le e^{-\theta|\xi|}\,|\sigma_i|(B).      \tag{3}
$$
Use (2) for nonnegative $\xi$ and reality of the first measure for the other sign. One may replace $|\sigma_i|(B)$ by its restriction to $U>0$.

## 3. A density in rapidity on each conditional line

Disintegrate the first measure and the variation of the second over $(m,s)$ using a common dominating finite measure, for example the sum of their pushforwards. Include the polar phase in the complex conditional measures. These are ordinary finite measures on Euclidean Borel spaces. Since (2) holds for every restriction, it holds for almost every resulting pair of conditional measures at all rational $\xi$ simultaneously and then for every real $\xi$ by continuity. Denote by $\beta$ the pushforward of that conditional complex measure on $U>0$ under $\log U$. The corresponding first measure on $L>0$ has density $h$ in $r=\log L$. Its Fourier transform is integrable by (3). Inversion on the two half-lines gives
$$
           h(r)=\frac1\pi\Re\int\frac{d\beta(u)}{\theta+i(r-u)} .   \tag{4}
$$
It is nonnegative on the real line and extends holomorphically to $|\Im r|<\theta$ by (3). It is either zero everywhere or positive except at isolated zeros. In particular,
$$
  \sup_r |h^{(j)}(r)|\le
                   \frac{j!}{\pi\theta^{j+1}}\|\beta\|_{\rm TV},
 \qquad
     \int_{\mathbb R}|h^{(j)}(r)|\,dr
         \le j!\theta^{-j}\|\beta\|_{\rm TV}\qquad(j\ge1).          \tag{5}
$$
For the second estimate integrate the absolute derivative kernel, using $\int_{\mathbb R}(1+t^2)^{-(j+1)/2}dt\le\pi$. For $j=0$ the mass of the positive measure is at most $\|\beta\|_{\rm TV}$ by (2) at zero.

For $m^2+|s|^2>0$ the coordinate $r$ runs through the whole real line and $dr=dp/E$. Thus every nonzero such conditional measure charges every nonempty momentum interval and has analytic density relative to $dp/E$. The case $L=0$ in the unconditioned positive-energy measure has mass zero. In fact it requires $m=0$, $p_i=-E$ and both transverse components zero. Disintegrate instead in a transverse direction, with $p_i\ne0$ now a spectator. Its conditional line has strictly positive $m^2+|s|^2$ and cannot charge zero momentum in the new direction. This also excludes all the exceptional positive-energy axial rays, for either sign. The zero-energy atom remains outside this calculation.

The identity extends the [support result for a family](WILSON_ALL_MASS_SHELLS.md) in a different direction. The positive measure of one fixed reading has quantitative regularity on almost every momentum line. The [joint argument](WILSON_ANALYTIC_SHELL_DENSITY.md) below turns these line estimates into regularity in all three momenta at fixed invariant mass.

